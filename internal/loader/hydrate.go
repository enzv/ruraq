// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loader

import (
	"context"
	"fmt"
	"go/ast"
	"go/build"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"log/slog"
	"os"
	pathpkg "path"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strconv"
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
func isKernelSeqProducerSSA(call *ssa.Call, ruraqPackagePath string) bool {
	if call == nil || call.Call.Value == nil {
		return false
	}
	prod, ok := call.Call.Value.(*ssa.Call)
	if !ok {
		return false
	}
	callee := prod.Call.StaticCallee()
	if callee == nil || callee.Pkg == nil || callee.Pkg.Pkg == nil || callee.Pkg.Pkg.Path() != ruraqPackagePath {
		return false
	}
	switch callee.Name() {
	case "Tasks", "Threads", "VMAs", "Descendants", "Bits", "KmemCaches", "DMABufs":
		return true
	}
	return false
}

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

type pendingStdlibPkg struct {
	cp     *packages.Package
	ssaPkg *ssa.Package
}

// HydrationState maintains a single shared ssa.Program and type universe for
// on-demand hydration of export-data-only packages (Go stdlib or cached
// modules) during one reachableModuleIR invocation.
type HydrationState struct {
	fset          *token.FileSet
	roots         []*packages.Package
	program       *ssa.Program
	typePkgs      map[string]*types.Package
	ssaPkgs       map[string]*ssa.Package
	sources       map[string]*SourcePackage
	extraSources  map[*types.Package]*SourcePackage
	pendingStdlib map[string]*pendingStdlibPkg
	instSeq       int
	gorootSrc     string
	targetArch    string
	buildTags     []string
	linknames     map[[2]string][2]string
	resolveCall   CallResolver
	ruraqPkgPath  string
	sourceCache   *stdlibSourceCache
}

func deriveGorootSrc(roots []*packages.Package) string {
	var preferred string
	var fallback string
	packages.Visit(roots, func(pkg *packages.Package) bool {
		if pkg == nil || pkg.PkgPath == "" || len(pkg.CompiledGoFiles) == 0 {
			return true
		}
		if pkg.Module != nil {
			return true
		}
		dir := filepath.Dir(pkg.CompiledGoFiles[0])
		slashDir := filepath.ToSlash(filepath.Clean(dir))
		suffix := "/" + pkg.PkgPath
		if !strings.HasSuffix(slashDir, suffix) {
			return true
		}
		candidate := filepath.Clean(filepath.FromSlash(strings.TrimSuffix(slashDir, suffix)))
		if candidate == "" {
			return true
		}
		if pkg.PkgPath == "runtime" || pkg.PkgPath == "errors" {
			preferred = candidate
		} else if fallback == "" {
			fallback = candidate
		}
		return true
	}, nil)
	if preferred != "" {
		return preferred
	}
	if fallback != "" {
		return fallback
	}
	if build.Default.GOROOT != "" {
		return filepath.Join(build.Default.GOROOT, "src")
	}
	return ""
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
	targetArch := build.Default.GOARCH
	if targetArch == "" {
		targetArch = runtime.GOARCH
	}
	return &HydrationState{
		fset:          fset,
		roots:         roots,
		program:       ssa.NewProgram(fset, ssa.InstantiateGenerics),
		typePkgs:      typePkgs,
		ssaPkgs:       make(map[string]*ssa.Package),
		sources:       make(map[string]*SourcePackage),
		extraSources:  make(map[*types.Package]*SourcePackage),
		pendingStdlib: make(map[string]*pendingStdlibPkg),
		gorootSrc:     deriveGorootSrc(roots),
		targetArch:    targetArch,
		linknames:     make(map[[2]string][2]string),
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

func isUnderDir(path, root string) bool {
	if path == "" || root == "" {
		return false
	}
	cleanPath := filepath.Clean(path)
	cleanRoot := filepath.Clean(root)
	if rel, err := filepath.Rel(cleanRoot, cleanPath); err == nil &&
		rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
		return true
	}
	resolvedPath, errP := filepath.EvalSymlinks(cleanPath)
	resolvedRoot, errR := filepath.EvalSymlinks(cleanRoot)
	if errP == nil && errR == nil {
		if rel, err := filepath.Rel(resolvedRoot, resolvedPath); err == nil &&
			rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
			return true
		}
	}
	return false
}

func dirExists(dir string) bool {
	if dir == "" {
		return false
	}
	info, err := os.Stat(dir)
	return err == nil && info.IsDir()
}

func (h *HydrationState) isEligibleStdlib(pkgPath string, orig *packages.Package) (string, bool) {
	if h.gorootSrc == "" || pkgPath == "" || pkgPath == "C" || pkgPath == "unsafe" {
		return "", false
	}
	if orig == nil {
		pkgDir := filepath.Join(h.gorootSrc, filepath.FromSlash(pkgPath))
		if dirExists(pkgDir) {
			return pkgDir, true
		}
		return "", false
	}
	pkgDir := orig.Dir
	if len(orig.CompiledGoFiles) > 0 {
		pkgDir = filepath.Dir(orig.CompiledGoFiles[0])
	}
	if pkgDir != "" && isUnderDir(pkgDir, h.gorootSrc) {
		return pkgDir, true
	}
	return "", false
}

func (h *HydrationState) defaultTypesSizes() types.Sizes {
	for _, root := range h.roots {
		if root != nil && root.TypesSizes != nil {
			return root.TypesSizes
		}
	}
	arch := h.targetArch
	if arch == "" {
		arch = runtime.GOARCH
	}
	if sz := types.SizesFor("gc", arch); sz != nil {
		return sz
	}
	return types.SizesFor("gc", runtime.GOARCH)
}

func (h *HydrationState) readSourceFile(filename string) ([]byte, error) {
	if h != nil && h.sourceCache != nil && h.gorootSrc != "" && isUnderDir(filename, h.gorootSrc) {
		return h.sourceCache.readFile(filename)
	}
	return os.ReadFile(filename) //nolint:gosec // filename originates from package compilation inputs
}

func (h *HydrationState) selectPortableStdlibFiles(pkgDir, goarch string) ([]string, bool, error) {
	tags := make([]string, 0, len(h.buildTags)+2)
	tags = append(tags, h.buildTags...)
	tags = append(tags, "purego", "math_big_pure_go")
	normalizedTags := NormalizeBuildTags(tags)

	load := func() ([]string, bool, error) {
		bctx := build.Default
		bctx.GOOS = "linux"
		bctx.GOARCH = goarch
		bctx.CgoEnabled = false
		bctx.ReleaseTags = append([]string(nil), build.Default.ReleaseTags...)
		if h.gorootSrc != "" {
			bctx.GOROOT = filepath.Dir(h.gorootSrc)
		}
		bctx.BuildTags = normalizedTags
		bpkg, err := bctx.ImportDir(pkgDir, 0)
		if err != nil {
			return nil, false, err
		}
		files := make([]string, 0, len(bpkg.GoFiles))
		for _, name := range bpkg.GoFiles {
			files = append(files, filepath.Join(pkgDir, name))
		}
		sort.Strings(files)
		return files, len(bpkg.SFiles) > 0, nil
	}
	if h.sourceCache != nil {
		key := stdlibDirKey{
			pkgDir:  filepath.Clean(pkgDir),
			goarch:  goarch,
			tagsKey: strings.Join(normalizedTags, "\x00"),
		}
		return h.sourceCache.selectFiles(key, load)
	}
	return load()
}

func equalFileLists(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	ac := make([]string, len(a))
	bc := make([]string, len(b))
	for i := range a {
		ac[i] = filepath.Clean(a[i])
		bc[i] = filepath.Clean(b[i])
	}
	sort.Strings(ac)
	sort.Strings(bc)
	return slices.Equal(ac, bc)
}

func (h *HydrationState) parseSelectedImports(files []string) ([]string, error) {
	seen := make(map[string]bool)
	fset := token.NewFileSet()
	for _, filename := range files {
		src, err := h.readSourceFile(filename)
		if err != nil {
			return nil, err
		}
		file, err := parser.ParseFile(fset, filename, src, parser.ImportsOnly)
		if err != nil {
			return nil, err
		}
		for _, imp := range file.Imports {
			if imp == nil || imp.Path == nil {
				continue
			}
			impPath, err := strconv.Unquote(imp.Path.Value)
			if err != nil || impPath == "" {
				continue
			}
			seen[impPath] = true
		}
	}
	result := make([]string, 0, len(seen))
	for p := range seen {
		result = append(result, p)
	}
	sort.Strings(result)
	return result, nil
}

func isDeniedLinknameTargetPkg(targetPkg string) bool {
	return targetPkg == "runtime" ||
		strings.HasPrefix(targetPkg, "runtime/") ||
		targetPkg == "syscall" ||
		strings.HasPrefix(targetPkg, "internal/syscall/")
}

func parseLinknameComment(text string) (localName, targetPkg, targetName string, ok bool) {
	if !strings.HasPrefix(text, "//go:linkname") {
		return "", "", "", false
	}
	rest := text[len("//go:linkname"):]
	if rest == "" || (rest[0] != ' ' && rest[0] != '\t') {
		return "", "", "", false
	}
	fields := strings.Fields(rest)
	if len(fields) != 2 {
		return "", "", "", false
	}
	localName = fields[0]
	target := fields[1]
	lastDot := strings.LastIndexByte(target, '.')
	if lastDot <= 0 || lastDot >= len(target)-1 {
		return "", "", "", false
	}
	targetPkg = target[:lastDot]
	targetName = target[lastDot+1:]
	if localName == "" || targetPkg == "" || targetName == "" {
		return "", "", "", false
	}
	return localName, targetPkg, targetName, true
}

func (h *HydrationState) scanLinknames(pkgPath string, files []*ast.File) {
	if pkgPath == "" || len(files) == 0 {
		return
	}
	if h.linknames == nil {
		h.linknames = make(map[[2]string][2]string)
	}
	for _, file := range files {
		if file == nil {
			continue
		}
		for _, cg := range file.Comments {
			if cg == nil {
				continue
			}
			for _, c := range cg.List {
				if c == nil {
					continue
				}
				localName, targetPkg, targetName, ok := parseLinknameComment(c.Text)
				if !ok || isDeniedLinknameTargetPkg(targetPkg) {
					continue
				}
				h.linknames[[2]string{pkgPath, localName}] = [2]string{targetPkg, targetName}
			}
		}
	}
}

func collectLinknamedLocals(files []*ast.File) map[string]bool {
	locals := make(map[string]bool)
	for _, file := range files {
		if file == nil {
			continue
		}
		for _, cg := range file.Comments {
			if cg == nil {
				continue
			}
			for _, c := range cg.List {
				if c == nil {
					continue
				}
				if localName, _, _, ok := parseLinknameComment(c.Text); ok {
					locals[localName] = true
				}
			}
		}
	}
	return locals
}

func (h *HydrationState) hasUnhandledBodylessFunc(pkgPath string, cp *packages.Package) bool {
	if cp == nil || len(cp.Syntax) == 0 {
		return false
	}
	linknamed := collectLinknamedLocals(cp.Syntax)
	for _, file := range cp.Syntax {
		if file == nil {
			continue
		}
		for _, decl := range file.Decls {
			fnDecl, ok := decl.(*ast.FuncDecl)
			if !ok || fnDecl.Body != nil || fnDecl.Name == nil {
				continue
			}
			if linknamed[fnDecl.Name.Name] {
				continue
			}
			var fnObj *types.Func
			var sig *types.Signature
			if cp.TypesInfo != nil {
				if obj, ok := cp.TypesInfo.Defs[fnDecl.Name].(*types.Func); ok && obj != nil {
					fnObj = obj
					sig, _ = obj.Type().(*types.Signature)
				}
			}
			if mir.IsEnvTelemetrySignature(pkgPath, sig) {
				continue
			}
			if h.resolveCall != nil {
				ext := &mir.ExternalFunc{
					PkgPath:   pkgPath,
					Name:      fnDecl.Name.Name,
					Signature: sig,
					Object:    fnObj,
				}
				res := h.resolveCall(ext, h.ruraqPkgPath, false)
				if res.Kind != mir.CallResolveUnavailableExternal && !res.VisitsBody() {
					continue
				}
			}
			return true
		}
	}
	return false
}

// verifyHydratedLayout enforces fail-closed API and memory layout equivalence
// between the export-data package origTypes and a portable re-selected candidate
// candTypes. Any missing exported symbol, type mismatch, constant divergence,
// or struct size/align/field-offset mismatch rejects the candidate.
func verifyHydratedLayout(origTypes, candTypes *types.Package, sizes types.Sizes) error {
	if origTypes == nil {
		return nil
	}
	if candTypes == nil {
		return diag.Errorf("ruraq: hydrated candidate for %s has nil types", origTypes.Path())
	}
	if sizes == nil {
		sizes = types.SizesFor("gc", runtime.GOARCH)
	}
	origScope := origTypes.Scope()
	candScope := candTypes.Scope()
	if origScope == nil || candScope == nil {
		return diag.Errorf("ruraq: hydrated candidate for %s has incomplete scope", origTypes.Path())
	}
	for _, name := range origScope.Names() {
		if !token.IsExported(name) {
			continue
		}
		origObj := origScope.Lookup(name)
		candObj := candScope.Lookup(name)
		if candObj == nil {
			return diag.Errorf("ruraq: hydrated %s missing exported symbol %s", origTypes.Path(), name)
		}
		if !mir.SameHydratedType(origObj.Type(), candObj.Type(), make(map[[2]types.Type]bool)) {
			return diag.Errorf("ruraq: hydrated %s symbol %s type diverged (%s vs %s)", origTypes.Path(), name, origObj.Type(), candObj.Type())
		}
		switch oo := origObj.(type) {
		case *types.Const:
			co, ok := candObj.(*types.Const)
			if !ok {
				return diag.Errorf("ruraq: hydrated %s symbol %s changed object kind", origTypes.Path(), name)
			}
			if oo.Val() != nil && co.Val() != nil {
				if oo.Val().Kind() != co.Val().Kind() || !constant.Compare(oo.Val(), token.EQL, co.Val()) {
					return diag.Errorf("ruraq: hydrated %s const %s value diverged (%v vs %v)", origTypes.Path(), name, oo.Val(), co.Val())
				}
			}
		case *types.Var:
			if _, ok := candObj.(*types.Var); !ok {
				return diag.Errorf("ruraq: hydrated %s symbol %s changed object kind", origTypes.Path(), name)
			}
		case *types.Func:
			if _, ok := candObj.(*types.Func); !ok {
				return diag.Errorf("ruraq: hydrated %s symbol %s changed object kind", origTypes.Path(), name)
			}
		case *types.TypeName:
			if _, ok := candObj.(*types.TypeName); !ok {
				return diag.Errorf("ruraq: hydrated %s symbol %s changed object kind", origTypes.Path(), name)
			}
			origT := oo.Type()
			candT := candObj.Type()
			if mir.TypeContainsTypeParam(origT, make(map[types.Type]bool)) ||
				mir.TypeContainsTypeParam(candT, make(map[types.Type]bool)) {
				continue
			}
			if sizes.Sizeof(origT) != sizes.Sizeof(candT) {
				return diag.Errorf("ruraq: hydrated %s type %s size diverged (%d vs %d)", origTypes.Path(), name, sizes.Sizeof(origT), sizes.Sizeof(candT))
			}
			if sizes.Alignof(origT) != sizes.Alignof(candT) {
				return diag.Errorf("ruraq: hydrated %s type %s alignment diverged (%d vs %d)", origTypes.Path(), name, sizes.Alignof(origT), sizes.Alignof(candT))
			}
			origSt, isOrigStruct := types.Unalias(origT).Underlying().(*types.Struct)
			candSt, isCandStruct := types.Unalias(candT).Underlying().(*types.Struct)
			if isOrigStruct != isCandStruct {
				return diag.Errorf("ruraq: hydrated %s type %s structness diverged", origTypes.Path(), name)
			}
			if isOrigStruct {
				if origSt.NumFields() != candSt.NumFields() {
					return diag.Errorf("ruraq: hydrated %s struct %s field count diverged (%d vs %d)", origTypes.Path(), name, origSt.NumFields(), candSt.NumFields())
				}
				origFields := make([]*types.Var, origSt.NumFields())
				candFields := make([]*types.Var, candSt.NumFields())
				for i := range origSt.NumFields() {
					origFields[i] = origSt.Field(i)
					candFields[i] = candSt.Field(i)
					if origFields[i].Name() != candFields[i].Name() ||
						origFields[i].Embedded() != candFields[i].Embedded() ||
						origSt.Tag(i) != candSt.Tag(i) {
						return diag.Errorf("ruraq: hydrated %s struct %s field %d diverged", origTypes.Path(), name, i)
					}
				}
				if !slices.Equal(sizes.Offsetsof(origFields), sizes.Offsetsof(candFields)) {
					return diag.Errorf("ruraq: hydrated %s struct %s field offsets diverged", origTypes.Path(), name)
				}
			}
		}
	}
	return nil
}

func (h *HydrationState) ensureStdlibTypes(impPath string, visiting map[string]bool) (*types.Package, error) {
	if impPath == "unsafe" {
		return types.Unsafe, nil
	}
	if existing := h.typePkgs[impPath]; existing != nil && existing.Complete() {
		return existing, nil
	}
	if visiting[impPath] {
		return nil, diag.Errorf("ruraq: stdlib import cycle involving %q", impPath)
	}
	pkgDir := filepath.Join(h.gorootSrc, filepath.FromSlash(impPath))
	if h.gorootSrc == "" || !dirExists(pkgDir) {
		return nil, diag.Errorf("ruraq: stdlib package %q unavailable under %s", impPath, h.gorootSrc)
	}
	visiting[impPath] = true
	defer delete(visiting, impPath)
	cp, err := h.selectAndTypecheckStdlib(impPath, nil, pkgDir, visiting)
	if err != nil || cp == nil || cp.Types == nil {
		if err != nil {
			return nil, err
		}
		return nil, diag.Errorf("ruraq: failed to load stdlib types for %s", impPath)
	}
	h.typePkgs[impPath] = cp.Types
	h.scanLinknames(impPath, cp.Syntax)
	visited := map[*types.Package]bool{cp.Types: true}
	for _, imp := range cp.Types.Imports() {
		h.addDepStubs(imp, visited)
	}
	ssaPkg := h.program.CreatePackage(cp.Types, cp.Syntax, cp.TypesInfo, true)
	h.pendingStdlib[impPath] = &pendingStdlibPkg{cp: cp, ssaPkg: ssaPkg}
	return cp.Types, nil
}

func (h *HydrationState) tryTypecheckFiles(pkgPath string, orig *packages.Package, files []string, visiting map[string]bool) (*packages.Package, error) {
	if len(files) == 0 {
		return nil, diag.Errorf("ruraq: no Go files selected for %s", pkgPath)
	}
	imports, err := h.parseSelectedImports(files)
	if err != nil {
		return nil, err
	}
	mergedImports := make(map[string]*packages.Package)
	if orig != nil {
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
	}
	for _, impPath := range imports {
		if impPath == "C" || impPath == "unsafe" {
			continue
		}
		if cur := mergedImports[impPath]; cur != nil && cur.Types != nil && cur.Types.Complete() {
			continue
		}
		if shared := h.typePkgs[impPath]; shared != nil && shared.Complete() {
			mergedImports[impPath] = &packages.Package{PkgPath: impPath, Types: shared}
			continue
		}
		if h.gorootSrc != "" && dirExists(filepath.Join(h.gorootSrc, filepath.FromSlash(impPath))) {
			impTypes, err := h.ensureStdlibTypes(impPath, visiting)
			if err != nil {
				return nil, err
			}
			mergedImports[impPath] = &packages.Package{PkgPath: impPath, Types: impTypes}
		}
	}
	var cp packages.Package
	if orig != nil {
		cp = *orig
	} else {
		cp.PkgPath = pkgPath
		cp.Dir = filepath.Dir(files[0])
	}
	cp.Fset = h.fset
	cp.CompiledGoFiles = append([]string(nil), files...)
	cp.Imports = mergedImports
	if cp.TypesSizes == nil {
		cp.TypesSizes = h.defaultTypesSizes()
	}
	if err := typecheckLoadedRootWithReader(&cp, nil, h.readSourceFile); err != nil {
		return nil, err
	}
	if cp.IllTyped || cp.Types == nil {
		return nil, diag.Errorf("ruraq: hydrate %s failed typecheck: %v", pkgPath, cp.Errors)
	}
	if cp.Name == "" {
		cp.Name = cp.Types.Name()
	}
	return &cp, nil
}

func (h *HydrationState) selectAndTypecheckStdlib(pkgPath string, orig *packages.Package, pkgDir string, visiting map[string]bool) (*packages.Package, error) {
	arch := h.targetArch
	if arch == "" {
		arch = runtime.GOARCH
	}
	var origFiles []string
	var origTypes *types.Package
	sizes := h.defaultTypesSizes()
	if orig != nil {
		origFiles = orig.CompiledGoFiles
		origTypes = orig.Types
		if orig.TypesSizes != nil {
			sizes = orig.TypesSizes
		}
	}

	// Attempt 1: Target Arch + upstream portable tags (purego, math_big_pure_go).
	var cp1 *packages.Package
	var lastErr error
	files1, hasSFiles1, err1 := h.selectPortableStdlibFiles(pkgDir, arch)
	if err1 != nil {
		lastErr = err1
	} else if len(files1) > 0 {
		cand1, tcErr := h.tryTypecheckFiles(pkgPath, orig, files1, visiting)
		if tcErr != nil {
			lastErr = tcErr
		} else if origTypes == nil || equalFileLists(files1, origFiles) || verifyHydratedLayout(origTypes, cand1.Types, sizes) == nil {
			cp1 = cand1
		} else {
			lastErr = verifyHydratedLayout(origTypes, cand1.Types, sizes)
		}
	}

	// Attempt 2: GOARCH="generic" fallback only if Attempt 1 still has assembly
	// files, failed, or left an unhandled bodyless declaration.
	needGeneric := cp1 == nil || hasSFiles1 || h.hasUnhandledBodylessFunc(pkgPath, cp1)
	if needGeneric {
		files2, _, err2 := h.selectPortableStdlibFiles(pkgDir, "generic")
		if err2 == nil && len(files2) > 0 && !equalFileLists(files2, files1) {
			cand2, tcErr2 := h.tryTypecheckFiles(pkgPath, orig, files2, visiting)
			if tcErr2 == nil && cand2 != nil {
				if origTypes == nil || equalFileLists(files2, origFiles) || verifyHydratedLayout(origTypes, cand2.Types, sizes) == nil {
					return cand2, nil
				}
			}
		}
	}

	if cp1 != nil {
		return cp1, nil
	}
	// Fail-closed fallback to orig.CompiledGoFiles if portable candidates failed
	// type-checking or layout equivalence.
	if orig != nil && len(orig.CompiledGoFiles) > 0 {
		return h.tryTypecheckFiles(pkgPath, orig, orig.CompiledGoFiles, visiting)
	}
	if lastErr != nil {
		return nil, lastErr
	}
	return nil, diag.Errorf("ruraq: source files for %s are unavailable", pkgPath)
}

func (h *HydrationState) hydratePackage(pkgPath string) (*SourcePackage, *ssa.Package, error) {
	if ssaPkg, ok := h.ssaPkgs[pkgPath]; ok {
		return h.sources[pkgPath], ssaPkg, nil
	}
	if pending, ok := h.pendingStdlib[pkgPath]; ok && pending != nil {
		delete(h.pendingStdlib, pkgPath)
		pending.ssaPkg.Build()
		srcPkg := &SourcePackage{
			Package:      pending.cp,
			FileVersions: pending.cp.TypesInfo.FileVersions,
		}
		if pending.cp.Module != nil {
			srcPkg.ModuleGoVersion = pending.cp.Module.GoVersion
		}
		h.ssaPkgs[pkgPath] = pending.ssaPkg
		h.sources[pkgPath] = srcPkg
		return srcPkg, pending.ssaPkg, nil
	}
	orig := FindPackageByPath(h.roots, pkgPath)
	pkgDir, eligibleStdlib := h.isEligibleStdlib(pkgPath, orig)
	var cp *packages.Package
	if eligibleStdlib {
		var err error
		cp, err = h.selectAndTypecheckStdlib(pkgPath, orig, pkgDir, map[string]bool{pkgPath: true})
		if err != nil || cp == nil || cp.Types == nil {
			h.ssaPkgs[pkgPath] = nil
			if err != nil {
				return nil, nil, err
			}
			return nil, nil, diag.Errorf("ruraq: source files for %s are unavailable", pkgPath)
		}
		h.scanLinknames(pkgPath, cp.Syntax)
		if orig == nil {
			h.typePkgs[pkgPath] = cp.Types
		}
	} else {
		if orig == nil || len(orig.CompiledGoFiles) == 0 {
			h.ssaPkgs[pkgPath] = nil
			return nil, nil, diag.Errorf("ruraq: source files for %s are unavailable", pkgPath)
		}
		cpCopy := *orig
		cpCopy.Fset = h.fset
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
		cpCopy.Imports = mergedImports
		if err := typecheckLoadedRootWithReader(&cpCopy, nil, h.readSourceFile); err != nil {
			h.ssaPkgs[pkgPath] = nil
			return nil, nil, err
		}
		if cpCopy.IllTyped {
			h.ssaPkgs[pkgPath] = nil
			return nil, nil, diag.Errorf("ruraq: hydrate %s failed typecheck: %v", pkgPath, cpCopy.Errors)
		}
		cp = &cpCopy
	}
	visited := map[*types.Package]bool{cp.Types: true}
	for _, imp := range cp.Types.Imports() {
		h.addDepStubs(imp, visited)
	}
	ssaPkg := h.program.CreatePackage(cp.Types, cp.Syntax, cp.TypesInfo, true)
	ssaPkg.Build()
	srcPkg := &SourcePackage{
		Package:      cp,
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

func needsSamePackageInstantiation(originName, pkgPath string, typeArgs []types.Type) bool {
	if !token.IsExported(originName) {
		return true
	}
	seen := make(map[types.Type]bool)
	var walk func(types.Type) bool
	walk = func(t types.Type) bool {
		if t == nil {
			return false
		}
		t = types.Unalias(t)
		if seen[t] {
			return false
		}
		seen[t] = true
		switch u := t.(type) {
		case *types.Named:
			if u.Obj() != nil && u.Obj().Pkg() != nil && !token.IsExported(u.Obj().Name()) {
				return true
			}
			if targs := u.TypeArgs(); targs != nil {
				for i := range targs.Len() {
					if walk(targs.At(i)) {
						return true
					}
				}
			}
		case *types.Slice:
			return walk(u.Elem())
		case *types.Array:
			return walk(u.Elem())
		case *types.Pointer:
			return walk(u.Elem())
		case *types.Map:
			return walk(u.Key()) || walk(u.Elem())
		case *types.Chan:
			return walk(u.Elem())
		case *types.Signature:
			for i := range u.Params().Len() {
				if walk(u.Params().At(i).Type()) {
					return true
				}
			}
			for i := range u.Results().Len() {
				if walk(u.Results().At(i).Type()) {
					return true
				}
			}
		case *types.Struct:
			for i := range u.NumFields() {
				if !token.IsExported(u.Field(i).Name()) && u.Field(i).Pkg() != nil && u.Field(i).Pkg().Path() == pkgPath {
					return true
				}
				if walk(u.Field(i).Type()) {
					return true
				}
			}
		case *types.Interface:
			for i := range u.NumExplicitMethods() {
				if walk(u.ExplicitMethod(i).Type()) {
					return true
				}
			}
			for i := range u.NumEmbeddeds() {
				et := u.EmbeddedType(i)
				if union, ok := et.(*types.Union); ok {
					for j := range union.Len() {
						if walk(union.Term(j).Type()) {
							return true
						}
					}
				} else if walk(et) {
					return true
				}
			}
		}
		return false
	}
	for _, ta := range typeArgs {
		if walk(ta) {
			return true
		}
	}
	return false
}

func formatGenericTypeExpr(t types.Type, samePkgPath string, imports map[string]string, pkgObjs map[string]*types.Package, impCounter *int) (string, bool) {
	if t == nil {
		return "", false
	}
	seen, ok, usesUnsafe := map[types.Type]bool{}, true, false
	var check func(types.Type)
	check = func(typ types.Type) {
		if !ok || typ == nil {
			ok = false
			return
		}
		typ = types.Unalias(typ)
		if seen[typ] {
			return
		}
		seen[typ] = true
		switch u := typ.(type) {
		case *types.Basic:
			if u.Kind() == types.UnsafePointer {
				usesUnsafe = true
			} else if u.Kind() == types.Invalid || u.Info()&types.IsUntyped != 0 {
				ok = false
			}
		case *types.Slice:
			check(u.Elem())
		case *types.Array:
			check(u.Elem())
		case *types.Pointer:
			check(u.Elem())
		case *types.Chan:
			check(u.Elem())
		case *types.Map:
			check(u.Key())
			check(u.Elem())
		case *types.Signature:
			for i := range u.Params().Len() {
				check(u.Params().At(i).Type())
			}
			for i := range u.Results().Len() {
				check(u.Results().At(i).Type())
			}
		case *types.Struct:
			for i := range u.NumFields() {
				check(u.Field(i).Type())
			}
		case *types.Interface:
			for i := range u.NumExplicitMethods() {
				check(u.ExplicitMethod(i).Type())
			}
			for i := range u.NumEmbeddeds() {
				if union, isU := u.EmbeddedType(i).(*types.Union); isU {
					for j := range union.Len() {
						check(union.Term(j).Type())
					}
				} else {
					check(u.EmbeddedType(i))
				}
			}
		case *types.Named:
			if u.Obj() == nil {
				ok = false
				return
			}
			if u.Obj().Pkg() != nil && !token.IsExported(u.Obj().Name()) && u.Obj().Pkg().Path() != samePkgPath {
				ok = false
				return
			}
			if targs := u.TypeArgs(); targs != nil {
				for i := range targs.Len() {
					check(targs.At(i))
				}
			}
		default:
			ok = false
		}
	}
	check(t)
	if !ok {
		return "", false
	}
	aliasFor := func(p *types.Package) string {
		if p == nil || p.Path() == samePkgPath {
			return ""
		}
		alias, exists := imports[p.Path()]
		if !exists {
			*impCounter++
			alias = fmt.Sprintf("_ruraq_p%d", *impCounter)
			imports[p.Path()] = alias
		}
		if pkgObjs != nil && pkgObjs[p.Path()] == nil {
			pkgObjs[p.Path()] = p
		}
		return alias
	}
	s := types.TypeString(types.Unalias(t), aliasFor)
	if usesUnsafe {
		alias, exists := imports["unsafe"]
		if !exists {
			*impCounter++
			alias = fmt.Sprintf("_ruraq_p%d", *impCounter)
			imports["unsafe"] = alias
		}
		s = strings.ReplaceAll(s, "unsafe.Pointer", alias+".Pointer")
	}
	return s, true
}

func extractInstantiatedFuncFromInit(prog *ssa.Program, initFn *ssa.Function, varName, originName string, targetSig *types.Signature) *ssa.Function {
	if initFn == nil {
		return nil
	}
	unwrapFn := func(v ssa.Value) *ssa.Function {
		for steps := 0; steps < 4 && v != nil; steps++ {
			switch x := v.(type) {
			case *ssa.Function:
				return x
			case *ssa.ChangeType:
				v = x.X
			case *ssa.MakeClosure:
				v = x.Fn
			default:
				return nil
			}
		}
		return nil
	}
	// Prefer the exact synthetic variable store when present.
	if varName != "" {
		for _, blk := range initFn.Blocks {
			for _, inst := range blk.Instrs {
				st, ok := inst.(*ssa.Store)
				if !ok {
					continue
				}
				g, ok := st.Addr.(*ssa.Global)
				if !ok || g.Name() != varName {
					continue
				}
				if fn := unwrapFn(st.Val); fn != nil && fn.Origin() != nil && fn.Origin().Name() == originName {
					if len(fn.Blocks) == 0 {
						prog.Build()
					}
					if len(fn.Blocks) > 0 && identicalParamAndResultTypes(fn.Signature, targetSig) {
						return fn
					}
				}
			}
		}
	}
	for _, blk := range initFn.Blocks {
		for _, inst := range blk.Instrs {
			for _, op := range inst.Operands(nil) {
				if op == nil || *op == nil {
					continue
				}
				if fn, ok := (*op).(*ssa.Function); ok && fn.Origin() != nil && fn.Origin().Name() == originName {
					if len(fn.Blocks) == 0 {
						prog.Build()
					}
					if len(fn.Blocks) > 0 && identicalParamAndResultTypes(fn.Signature, targetSig) {
						return fn
					}
				}
			}
		}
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
	pkgPath := ssaPkg.Pkg.Path()
	samePkg := needsSamePackageInstantiation(originName, pkgPath, target.TypeArgs())
	var srcPkg *SourcePackage
	if samePkg {
		srcPkg = h.sources[pkgPath]
		if srcPkg == nil || len(srcPkg.Syntax) == 0 {
			return nil
		}
	}

	h.instSeq++
	imports, pkgObjs := map[string]string{}, map[string]*types.Package{}
	samePkgPath, pkgName, varName, fnPrefix, synthName, checkPath := "", fmt.Sprintf("ruraq_inst_%d", h.instSeq), "_fn", "_target.", "", ""
	if samePkg {
		samePkgPath = pkgPath
		pkgName = ssaPkg.Pkg.Name()
		varName = fmt.Sprintf("_ruraq_inst_%d", h.instSeq)
		fnPrefix = ""
		synthName = fmt.Sprintf("%s_ruraq_inst_%d.go", pkgName, h.instSeq)
		checkPath = pkgPath
	} else {
		imports[pkgPath] = "_target"
		synthName = pkgName + ".go"
		checkPath = pkgName
	}

	var impCounter int
	argStrs := make([]string, len(target.TypeArgs()))
	for i, ta := range target.TypeArgs() {
		s, ok := formatGenericTypeExpr(ta, samePkgPath, imports, pkgObjs, &impCounter)
		if !ok {
			return nil
		}
		argStrs[i] = s
	}
	impPaths := make([]string, 0, len(imports))
	for p := range imports {
		impPaths = append(impPaths, p)
	}
	sort.Strings(impPaths)
	var src strings.Builder
	fmt.Fprintf(&src, "package %s\n", pkgName)
	for _, p := range impPaths {
		fmt.Fprintf(&src, "import %s %q\n", imports[p], p)
	}
	fmt.Fprintf(&src, "var %s = %s%s[%s]\n", varName, fnPrefix, originName, strings.Join(argStrs, ", "))

	synthFile, err := parser.ParseFile(h.fset, synthName, src.String(), parser.SkipObjectResolution)
	if err != nil {
		return nil
	}
	files := []*ast.File{synthFile}
	impMap := make(map[string]*types.Package, len(imports))
	if samePkg {
		files = append(slices.Clone(srcPkg.Syntax), synthFile)
		for p, impPkg := range srcPkg.Imports {
			if impPkg != nil && impPkg.Types != nil {
				impMap[p] = impPkg.Types
			}
			if shared := h.typePkgs[p]; shared != nil {
				impMap[p] = shared
			}
		}
	}
	for p := range imports {
		switch {
		case p == "unsafe":
			impMap[p] = types.Unsafe
		case !samePkg && p == pkgPath:
			impMap[p] = ssaPkg.Pkg
		case h.typePkgs[p] != nil:
			impMap[p] = h.typePkgs[p]
		case pkgObjs[p] != nil:
			impMap[p] = pkgObjs[p]
		}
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
	sizes := h.defaultTypesSizes()
	if samePkg && srcPkg.TypesSizes != nil {
		sizes = srcPkg.TypesSizes
	}
	conf := &types.Config{Importer: hydrationImporter(impMap), Sizes: sizes}
	if samePkg && srcPkg.Module != nil && srcPkg.Module.GoVersion != "" {
		conf.GoVersion = "go" + srcPkg.Module.GoVersion
	}
	instTypes, err := conf.Check(checkPath, h.fset, files, info)
	if err != nil || instTypes == nil {
		return nil
	}
	visited := map[*types.Package]bool{instTypes: true}
	for _, imp := range instTypes.Imports() {
		h.addDepStubs(imp, visited)
	}
	instSSA := h.program.CreatePackage(instTypes, files, info, true)
	instSSA.Build()
	fn := extractInstantiatedFuncFromInit(h.program, instSSA.Func("init"), varName, originName, target.Signature)
	if fn != nil && samePkg {
		clonePkg := *srcPkg.Package
		clonePkg.Types, clonePkg.Syntax, clonePkg.TypesInfo, clonePkg.TypesSizes = instTypes, files, info, sizes
		h.extraSources[instTypes] = &SourcePackage{
			Package:         &clonePkg,
			ModuleGoVersion: srcPkg.ModuleGoVersion,
			FileVersions:    info.FileVersions,
		}
	}
	return fn
}

type hydrationImporter map[string]*types.Package

func (m hydrationImporter) Import(path string) (*types.Package, error) {
	if path == "unsafe" {
		return types.Unsafe, nil
	}
	if pkg, ok := m[path]; ok && pkg != nil {
		return pkg, nil
	}
	return nil, fmt.Errorf("hydration importer: package %q not in loaded universe", path)
}

func (h *HydrationState) resolveLinkname(pkgPath, funcName string, wantSig *types.Signature, seen map[[2]string]bool) *ssa.Function {
	key := [2]string{pkgPath, funcName}
	if seen[key] {
		return nil
	}
	seen[key] = true
	target, ok := h.linknames[key]
	if !ok || isDeniedLinknameTargetPkg(target[0]) {
		return nil
	}
	_, targetSSA, err := h.hydratePackage(target[0])
	if err != nil || targetSSA == nil {
		return nil
	}
	targetFn := targetSSA.Func(target[1])
	if targetFn == nil {
		return nil
	}
	if len(targetFn.Blocks) == 0 {
		return h.resolveLinkname(target[0], target[1], wantSig, seen)
	}
	if !identicalParamAndResultTypes(targetFn.Signature, wantSig) {
		return nil
	}
	return targetFn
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
	var resolved *ssa.Function
	wantSig := target.Signature
	if target.Signature != nil && target.Signature.Recv() == nil {
		if fn := ssaPkg.Func(target.Name()); fn != nil && sameHydratedSignature(fn.Signature, target.Signature) {
			resolved = fn
		}
	}
	if resolved == nil {
		if obj, ok := target.Object().(*types.Func); ok && obj.Type() != nil {
			if sig, ok := obj.Type().(*types.Signature); ok && sig.Recv() == nil {
				if fn := ssaPkg.Func(obj.Name()); fn != nil && sameHydratedSignature(fn.Signature, sig) {
					resolved = fn
					wantSig = sig
				}
			}
		}
	}
	if resolved != nil && len(resolved.Blocks) == 0 && ssaPkg.Pkg != nil {
		if linked := h.resolveLinkname(ssaPkg.Pkg.Path(), resolved.Name(), wantSig, make(map[[2]string]bool)); linked != nil {
			return linked
		}
	}
	return resolved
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
	hydration.buildTags = loaded.BuildTags
	hydration.resolveCall = hooks.Build.ResolveCall
	hydration.ruraqPkgPath = ruraqPackagePath
	hydration.sourceCache = loaded.sourceCache
	hydratedAliases := make(map[*ssa.Function]*ssa.Function)
	activeBuild := func(fn *ssa.Function) error {
		if fn != nil && fn.Prog == hydration.program {
			return nil
		}
		return loaded.EnsureFunctionBuilt(fn)
	}
	syncHydratedSources := func() {
		for _, sp := range hydration.sources {
			if sp != nil && sp.Types != nil {
				activeSources[sp.Types] = sp
				sources[sp.Types] = sp
			}
		}
		for pkg, sp := range hydration.extraSources {
			if pkg != nil && sp != nil {
				activeSources[pkg] = sp
				sources[pkg] = sp
			}
		}
	}
	planning := FrontendPlanningState{
		foldedConds:         make(map[*ssa.If]bool),
		boundedRecursion:    make(map[*ssa.Call]mir.BoundedRecursiveCall),
		interfaceParamTypes: make(map[*ssa.Parameter]types.Type),
		hydratedAliases:     hydratedAliases,
		packageSources:      activeSources,
	}
	hydrate := func(callee *ssa.Function) (*ssa.Function, bool) {
		depPath := SSAFunctionPackagePath(callee)
		if depPath == "" || depPath == ruraqPackagePath || depPath == "ruraq.dev" {
			return nil, false
		}
		_, ssaPkg, err := hydration.hydratePackage(depPath)
		if err != nil || ssaPkg == nil {
			return nil, false
		}
		syncHydratedSources()
		resolved := hydration.resolveFunction(ssaPkg, callee)
		syncHydratedSources()
		if resolved == nil || len(resolved.Blocks) == 0 {
			return nil, false
		}
		hydratedAliases[callee] = resolved
		return resolved, true
	}
	planning.hydrate = hydrate
	reachable, sourcePaths, err := ReachableFunctionsWithPlanning(frontendEntry, ruraqPackagePath, activeSources, &planning, activeBuild, hydrate, hooks)
	if err != nil {
		return nil, nil, nil, err
	}
	if logger.Enabled(context.Background(), slog.LevelDebug) {
		logger.Debug("reachable resolved", "entry", entry.Name(), "funcs", len(reachable), "duration_ms", time.Since(started).Milliseconds())
	}
	module, builder, err := BuildModuleIRFrontendWithPlanning(reachable, activeSources, ruraqPackagePath, &planning, hooks.Build)
	if err != nil {
		return nil, nil, nil, err
	}
	if err := bindFrontendModulePlansIR(module, builder, &planning, hooks); err != nil {
		return nil, nil, nil, err
	}
	bindStaticReaderAtParameterTypesIR(module, hooks)
	if hooks.BindXDPFragmentReadAtCalls != nil {
		hooks.BindXDPFragmentReadAtCalls(module)
	}
	if hooks.BindDynamicObjectInterfaceCalls != nil {
		hooks.BindDynamicObjectInterfaceCalls(module)
	}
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
	return module.Verify()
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
	module, builder, err := BuildModuleIRFrontendWithPlanning(functions, packageSources, ruraqPackagePath, planning, hooks.Build)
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
		source, ok := builder.SourceInstructionForIR(instruction.Block.Function, instruction).(*ssa.Call)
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

const (
	sccpTop uint8 = iota
	sccpConst
	sccpBottom
)

type sccpVal struct {
	state uint8
	val   constant.Value
}

type immGlobalEval struct {
	known bool
	val   constant.Value
}

type purePredEval struct {
	known bool
	val   constant.Value
}

// FrontendPlanningState holds source identities only while packages.go walks
// the frontend call graph. reachableModuleIR translates its completed plans
// onto mir.Module before returning to compilation.
type FrontendPlanningState struct {
	poolFactories       map[*ssa.CallCommon]*ssa.Function
	poolPuts            map[*ssa.CallCommon]bool
	blocks              map[*ssa.Function][]*ssa.BasicBlock
	foldedConds         map[*ssa.If]bool
	boundedRecursion    map[*ssa.Call]mir.BoundedRecursiveCall
	interfaceParamTypes map[*ssa.Parameter]types.Type
	hydratedAliases     map[*ssa.Function]*ssa.Function
	packageSources      SourcePackageMap
	buildFunction       func(*ssa.Function) error
	hydrate             func(*ssa.Function) (*ssa.Function, bool)
	immGlobals          map[*types.Var]immGlobalEval
	purePreds           map[*ssa.Function]purePredEval
	purePredVisiting    map[*ssa.Function]bool
}

// specializePool replaces a cache lookup with a fresh invocation-local value.
// A Pool may discard cached values at any time; its New callback must be static.
func (planning *FrontendPlanningState) specializePool(call *ssa.CallCommon) (*ssa.Function, bool, error) {
	method := call.StaticCallee()
	if method == nil || method.Signature.Recv() == nil || SSAFunctionPackagePath(method) != "sync" || len(call.Args) == 0 {
		return nil, false, nil
	}
	ptr, ok := method.Signature.Recv().Type().(*types.Pointer)
	if !ok {
		return nil, false, nil
	}
	named, ok := ptr.Elem().(*types.Named)
	if !ok || named.Obj().Name() != "Pool" || method.Name() != "Get" && method.Name() != "Put" {
		return nil, false, nil
	}
	g, ok := call.Args[0].(*ssa.Global)
	if !ok || g.Pkg == nil {
		return nil, true, diag.Errorf("sync.Pool requires a static package-level pool with an immutable New callback")
	}
	init := g.Pkg.Func("init")
	if err := planning.buildFunction(init); err != nil {
		return nil, true, err
	}
	var uses []ssa.Instruction
	for _, member := range g.Pkg.Members {
		fn, ok := member.(*ssa.Function)
		if !ok {
			continue
		}
		if err := planning.buildFunction(fn); err != nil {
			return nil, true, err
		}
		for _, block := range fn.Blocks {
			for _, in := range block.Instrs {
				for _, operand := range in.Operands(nil) {
					if operand != nil && *operand == g {
						uses = append(uses, in)
						break
					}
				}
			}
		}
	}
	var factory *ssa.Function
	for _, use := range uses {
		switch use := use.(type) {
		case *ssa.DebugRef:
		case *ssa.Store:
			load, ok := use.Val.(*ssa.UnOp)
			if use.Parent() != init || use.Addr != g || factory != nil || !ok || load.Op != token.MUL {
				return nil, true, diag.Errorf("sync.Pool must have one static initializer")
			}
			alloc, ok := load.X.(*ssa.Alloc)
			if !ok {
				return nil, true, diag.Errorf("sync.Pool initializer must be a local literal")
			}
			for _, ref := range *alloc.Referrers() {
				field, ok := ref.(*ssa.FieldAddr)
				st, stOK := named.Underlying().(*types.Struct)
				if !ok || !stOK || st.Field(field.Field).Name() != "New" {
					continue
				}
				for _, ref := range *field.Referrers() {
					store, ok := ref.(*ssa.Store)
					if !ok || factory != nil {
						return nil, true, diag.Errorf("sync.Pool.New must have one static initializer")
					}
					factory, ok = store.Val.(*ssa.Function)
					if !ok || len(factory.FreeVars) != 0 {
						return nil, true, diag.Errorf("sync.Pool.New must be a static function without captures")
					}
				}
			}
		case *ssa.Call:
			f := use.Call.StaticCallee()
			if f == nil || SSAFunctionPackagePath(f) != "sync" || f.Name() != "Get" && f.Name() != "Put" {
				return nil, true, diag.Errorf("sync.Pool receiver escapes its static Get/Put sites")
			}
		case *ssa.FieldAddr:
			st, ok := named.Underlying().(*types.Struct)
			if !ok || st.Field(use.Field).Name() != "New" {
				return nil, true, diag.Errorf("sync.Pool internal state cannot be accessed")
			}
			for _, ref := range *use.Referrers() {
				store, ok := ref.(*ssa.Store)
				if !ok || store.Parent() != init || store.Addr != use || factory != nil {
					return nil, true, diag.Errorf("sync.Pool.New must have one immutable static initializer")
				}
				factory, ok = store.Val.(*ssa.Function)
				if !ok || len(factory.FreeVars) != 0 {
					return nil, true, diag.Errorf("sync.Pool.New must be a static function without captures")
				}
			}
		default:
			return nil, true, diag.Errorf("sync.Pool receiver has an unsupported alias %T: %s", use, use)
		}
	}
	if factory == nil {
		return nil, true, diag.Errorf("sync.Pool.New must have a static initializer")
	}
	if err := planning.buildFunction(factory); err != nil {
		return nil, true, err
	}
	for _, block := range factory.Blocks {
		for _, in := range block.Instrs {
			for _, operand := range in.Operands(nil) {
				if operand != nil {
					if _, global := (*operand).(*ssa.Global); global {
						return nil, true, diag.Errorf("sync.Pool.New must not depend on global mutable state")
					}
				}
			}
			switch in := in.(type) {
			case *ssa.Call:
				if _, builtin := in.Call.Value.(*ssa.Builtin); !builtin {
					return nil, true, diag.Errorf("sync.Pool.New must be a pure local allocation factory")
				}
			case *ssa.MapUpdate, *ssa.Send, *ssa.Go, *ssa.Defer, *ssa.Panic:
				return nil, true, diag.Errorf("sync.Pool.New must be a pure local allocation factory")
			}
		}
	}
	if planning.poolFactories == nil {
		planning.poolFactories = make(map[*ssa.CallCommon]*ssa.Function)
		planning.poolPuts = make(map[*ssa.CallCommon]bool)
	}
	if method.Name() == "Put" {
		planning.poolPuts[call] = true
		return nil, true, nil
	}
	planning.poolFactories[call] = factory
	return factory, true, nil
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
	blocks, _ := planning.runSCCP(function, 0, true)
	planning.blocks[function] = blocks
	return blocks
}

func sccpConstantEqual(a, b constant.Value) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.Kind() != b.Kind() || a.Kind() == constant.Unknown {
		return false
	}
	return constant.Compare(a, token.EQL, b)
}

func sccpMeet(a, b sccpVal) sccpVal {
	if a.state == sccpTop {
		return b
	}
	if b.state == sccpTop {
		return a
	}
	if a.state == sccpBottom || b.state == sccpBottom {
		return sccpVal{state: sccpBottom}
	}
	if sccpConstantEqual(a.val, b.val) {
		return a
	}
	return sccpVal{state: sccpBottom}
}

var sccpDefaultSizes = types.SizesFor("gc", "amd64")

func truncateIntConstant(val constant.Value, typ types.Type) (constant.Value, bool) {
	if val == nil || val.Kind() != constant.Int {
		return nil, false
	}
	return NormalizeStaticConstant(val, typ, sccpDefaultSizes), true
}

func evalConstantUnOp(op token.Token, val constant.Value, resultType types.Type) (constant.Value, bool) {
	if val == nil || val.Kind() == constant.Unknown {
		return nil, false
	}
	switch op {
	case token.NOT:
		if val.Kind() == constant.Bool {
			return constant.MakeBool(!constant.BoolVal(val)), true
		}
	case token.ADD:
		if val.Kind() == constant.Int || val.Kind() == constant.Float {
			return val, true
		}
	case token.SUB:
		if val.Kind() == constant.Int {
			return truncateIntConstant(constant.UnaryOp(token.SUB, val, 0), resultType)
		}
		if val.Kind() == constant.Float {
			return constant.UnaryOp(token.SUB, val, 0), true
		}
	case token.XOR:
		if val.Kind() == constant.Int {
			return truncateIntConstant(constant.UnaryOp(token.XOR, val, 0), resultType)
		}
	}
	return nil, false
}

func evalConstantBinOp(op token.Token, x, y constant.Value, resultType types.Type) (constant.Value, bool) {
	if x == nil || y == nil || x.Kind() == constant.Unknown || y.Kind() == constant.Unknown {
		return nil, false
	}
	switch op {
	case token.LAND, token.LOR:
		if x.Kind() != constant.Bool || y.Kind() != constant.Bool {
			return nil, false
		}
		if op == token.LAND {
			return constant.MakeBool(constant.BoolVal(x) && constant.BoolVal(y)), true
		}
		return constant.MakeBool(constant.BoolVal(x) || constant.BoolVal(y)), true
	case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
		if x.Kind() != y.Kind() || (x.Kind() == constant.Bool && op != token.EQL && op != token.NEQ) {
			return nil, false
		}
		return constant.MakeBool(constant.Compare(x, op, y)), true
	case token.SHL, token.SHR:
		if x.Kind() != constant.Int || y.Kind() != constant.Int {
			return nil, false
		}
		if shift, ok := constant.Uint64Val(y); ok && shift >= 64 {
			if op == token.SHR {
				if b, isB := underOf[*types.Basic](resultType); isB && b.Info()&types.IsUnsigned == 0 && constant.Sign(x) < 0 {
					return constant.MakeInt64(-1), true
				}
			}
			return truncateIntConstant(constant.MakeInt64(0), resultType)
		}
	case token.ADD:
		if x.Kind() == constant.String && y.Kind() == constant.String {
			return constant.BinaryOp(x, token.ADD, y), true
		}
		if x.Kind() != constant.Int || y.Kind() != constant.Int {
			return nil, false
		}
	case token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT, token.QUO, token.REM:
		if x.Kind() != constant.Int || y.Kind() != constant.Int {
			return nil, false
		}
	default:
		return nil, false
	}
	v, err := evalBinaryConst(op, x, y, resultType, sccpDefaultSizes)
	return v, err == nil
}

func evalConstantConvert(val constant.Value, dstType types.Type) (constant.Value, bool) {
	if val == nil || val.Kind() == constant.Unknown || dstType == nil {
		return nil, false
	}
	basic, ok := underOf[*types.Basic](dstType)
	if !ok {
		return nil, false
	}
	switch {
	case basic.Kind() == types.Bool && val.Kind() == constant.Bool,
		basic.Kind() == types.String && val.Kind() == constant.String:
		return val, true
	case basic.Kind() == types.String && val.Kind() == constant.Int:
		if r, ok := constant.Int64Val(val); ok {
			return constant.MakeString(string(rune(r))), true
		}
	case basic.Info()&types.IsInteger != 0 && val.Kind() == constant.Int:
		return truncateIntConstant(val, dstType)
	}
	return nil, false
}

func isSCCPBoolType(typ types.Type) bool { return mir.IsBool(typ) }

func isSCCPScalarOrStringType(typ types.Type) bool { return mir.IsScalar(typ) || mir.IsStringType(typ) }

func isZeroEnabledEnvPackage(pkgPath string) bool {
	return slices.Contains([]string{"internal/race", "internal/asan", "internal/msan", "crypto/internal/fips140"}, pkgPath)
}

func (planning *FrontendPlanningState) findSourcePackageForVar(v *types.Var) (*SourcePackage, *types.Var) {
	if planning == nil || v == nil || v.Pkg() == nil || len(planning.packageSources) == 0 {
		return nil, nil
	}
	if src := planning.packageSources[v.Pkg()]; src != nil && src.TypesInfo != nil && len(src.Syntax) > 0 {
		return src, v
	}
	targetPath := v.Pkg().Path()
	for pkg, src := range planning.packageSources {
		if pkg == nil || src == nil || src.TypesInfo == nil || len(src.Syntax) == 0 || pkg.Path() != targetPath {
			continue
		}
		if matched, ok := pkg.Scope().Lookup(v.Name()).(*types.Var); ok && matched != nil {
			return src, matched
		}
	}
	return nil, nil
}

func astExprRefersToVar(expr ast.Expr, info *types.Info, target *types.Var) bool {
	expr = unparen(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		return info.Uses[e] == target || info.Defs[e] == target
	case *ast.SelectorExpr:
		return info.Uses[e.Sel] == target
	default:
		return false
	}
}

func packageMutatesVar(src *SourcePackage, target *types.Var) bool {
	if src == nil || src.TypesInfo == nil || target == nil {
		return true
	}
	mutated := false
	for _, file := range src.Syntax {
		if file == nil || mutated {
			continue
		}
		ast.Inspect(file, func(n ast.Node) bool {
			if mutated || n == nil {
				return false
			}
			switch node := n.(type) {
			case *ast.AssignStmt:
				for _, lhs := range node.Lhs {
					if astExprRefersToVar(lhs, src.TypesInfo, target) {
						mutated = true
						return false
					}
				}
			case *ast.IncDecStmt:
				if astExprRefersToVar(node.X, src.TypesInfo, target) {
					mutated = true
					return false
				}
			case *ast.UnaryExpr:
				if node.Op == token.AND && astExprRefersToVar(node.X, src.TypesInfo, target) {
					mutated = true
					return false
				}
			}
			return true
		})
	}
	return mutated
}

func findVarValueSpecInit(src *SourcePackage, target *types.Var) (expr ast.Expr, found bool) {
	if src == nil || src.TypesInfo == nil || target == nil {
		return nil, false
	}
	for _, file := range src.Syntax {
		if file == nil {
			continue
		}
		for _, decl := range file.Decls {
			gen, ok := decl.(*ast.GenDecl)
			if !ok || gen.Tok != token.VAR {
				continue
			}
			for _, spec := range gen.Specs {
				vs, ok := spec.(*ast.ValueSpec)
				if !ok {
					continue
				}
				for idx, name := range vs.Names {
					if src.TypesInfo.Defs[name] != target {
						continue
					}
					if len(vs.Values) == 0 {
						return nil, true
					}
					if idx < len(vs.Values) && len(vs.Values) == len(vs.Names) {
						return vs.Values[idx], true
					}
					return nil, false
				}
			}
		}
	}
	return nil, false
}

func selectorRootPkg(expr ast.Expr, info *types.Info) *types.Package {
	cur := unparen(expr)
	for steps := 0; steps < 8 && cur != nil; steps++ {
		switch e := cur.(type) {
		case *ast.Ident:
			if obj := info.Uses[e]; obj != nil {
				if pkgName, ok := obj.(*types.PkgName); ok {
					return pkgName.Imported()
				}
				return obj.Pkg()
			}
			return nil
		case *ast.SelectorExpr:
			if obj := info.Uses[e.Sel]; obj != nil && obj.Pkg() != nil {
				return obj.Pkg()
			}
			cur = unparen(e.X)
		default:
			return nil
		}
	}
	return nil
}

func (planning *FrontendPlanningState) evalImmutableInitExpr(expr ast.Expr, src *SourcePackage, visiting map[*types.Var]bool) (constant.Value, bool) {
	if expr == nil || src == nil || src.TypesInfo == nil {
		return nil, false
	}
	expr = unparen(expr)
	if tv, ok := src.TypesInfo.Types[expr]; ok && tv.Value != nil {
		return tv.Value, true
	}
	exprType := src.TypesInfo.TypeOf(expr)
	switch e := expr.(type) {
	case *ast.Ident:
		if obj, ok := src.TypesInfo.Uses[e].(*types.Var); ok && obj != nil && !obj.IsField() {
			return planning.evalImmutableScalarGlobalRec(obj, visiting)
		}
	case *ast.SelectorExpr:
		if isSCCPBoolType(exprType) {
			if rootPkg := selectorRootPkg(e, src.TypesInfo); rootPkg != nil {
				if rootPkg.Path() == "internal/cpu" {
					return constant.MakeBool(false), true
				}
				if isZeroEnabledEnvPackage(rootPkg.Path()) && e.Sel.Name == "Enabled" {
					return constant.MakeBool(false), true
				}
			}
		}
		if obj, ok := src.TypesInfo.Uses[e.Sel].(*types.Var); ok && obj != nil && !obj.IsField() {
			return planning.evalImmutableScalarGlobalRec(obj, visiting)
		}
	case *ast.UnaryExpr:
		x, ok := planning.evalImmutableInitExpr(e.X, src, visiting)
		if !ok {
			return nil, false
		}
		return evalConstantUnOp(e.Op, x, exprType)
	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			x, ok := planning.evalImmutableInitExpr(e.X, src, visiting)
			if ok && x.Kind() == constant.Bool {
				bv := constant.BoolVal(x)
				if (e.Op == token.LAND && !bv) || (e.Op == token.LOR && bv) {
					return x, true
				}
				y, yOK := planning.evalImmutableInitExpr(e.Y, src, visiting)
				if yOK && y.Kind() == constant.Bool {
					return y, true
				}
			}
			return nil, false
		}
		x, xOK := planning.evalImmutableInitExpr(e.X, src, visiting)
		y, yOK := planning.evalImmutableInitExpr(e.Y, src, visiting)
		if !xOK || !yOK {
			return nil, false
		}
		return evalConstantBinOp(e.Op, x, y, exprType)
	case *ast.CallExpr:
		if tv, ok := src.TypesInfo.Types[e.Fun]; ok && tv.IsType() && len(e.Args) == 1 {
			x, ok := planning.evalImmutableInitExpr(e.Args[0], src, visiting)
			if !ok {
				return nil, false
			}
			return evalConstantConvert(x, exprType)
		}
		if sel, ok := unparen(e.Fun).(*ast.SelectorExpr); ok {
			if fnObj, ok := src.TypesInfo.Uses[sel.Sel].(*types.Func); ok && fnObj != nil && fnObj.Pkg() != nil {
				pkgPath := fnObj.Pkg().Path()
				if mir.IsEnvTelemetryPackage(pkgPath) {
					if isSCCPBoolType(exprType) {
						return constant.MakeBool(false), true
					}
					if pkgPath == "internal/godebug" {
						if basic, ok := types.Unalias(exprType).Underlying().(*types.Basic); ok && basic.Kind() == types.String {
							return constant.MakeString(""), true
						}
					}
				}
			}
		}
	}
	return nil, false
}

func (planning *FrontendPlanningState) evalImmutableScalarGlobal(v *types.Var) (constant.Value, bool) {
	return planning.evalImmutableScalarGlobalRec(v, make(map[*types.Var]bool))
}

func (planning *FrontendPlanningState) evalImmutableScalarGlobalRec(v *types.Var, visiting map[*types.Var]bool) (constant.Value, bool) {
	if planning == nil || v == nil || v.Pkg() == nil || !isSCCPScalarOrStringType(v.Type()) {
		return nil, false
	}
	if planning.immGlobals == nil {
		planning.immGlobals = make(map[*types.Var]immGlobalEval)
	}
	if cached, ok := planning.immGlobals[v]; ok {
		return cached.val, cached.known
	}
	if visiting[v] {
		return nil, false
	}
	visiting[v] = true
	defer delete(visiting, v)

	src, matchedVar := planning.findSourcePackageForVar(v)
	if src == nil || matchedVar == nil {
		planning.immGlobals[v] = immGlobalEval{}
		return nil, false
	}
	// Exported scalar variables in the compiled root package are load-time
	// configurable (.rodata/.bss) for external BPF loaders and must not be
	// constant-folded during frontend SCCP.
	if src.Root && matchedVar.Exported() && mir.IsScalar(matchedVar.Type()) {
		planning.immGlobals[v] = immGlobalEval{}
		return nil, false
	}
	if packageMutatesVar(src, matchedVar) {
		planning.immGlobals[v] = immGlobalEval{}
		return nil, false
	}
	if token.IsExported(matchedVar.Name()) {
		for _, otherSrc := range planning.packageSources {
			if otherSrc == nil || otherSrc == src {
				continue
			}
			if packageMutatesVar(otherSrc, v) || (matchedVar != v && packageMutatesVar(otherSrc, matchedVar)) {
				planning.immGlobals[v] = immGlobalEval{}
				return nil, false
			}
		}
	}
	initExpr, found := findVarValueSpecInit(src, matchedVar)
	if !found {
		planning.immGlobals[v] = immGlobalEval{}
		return nil, false
	}
	var val constant.Value
	var ok bool
	if initExpr == nil {
		basic, isBasic := types.Unalias(matchedVar.Type()).Underlying().(*types.Basic)
		if !isBasic {
			planning.immGlobals[v] = immGlobalEval{}
			return nil, false
		}
		switch {
		case basic.Kind() == types.Bool:
			val, ok = constant.MakeBool(false), true
		case basic.Kind() == types.String:
			val, ok = constant.MakeString(""), true
		case basic.Info()&types.IsInteger != 0:
			val, ok = constant.MakeInt64(0), true
		}
	} else {
		val, ok = planning.evalImmutableInitExpr(initExpr, src, visiting)
	}
	if !ok || val == nil {
		planning.immGlobals[v] = immGlobalEval{}
		return nil, false
	}
	planning.immGlobals[v] = immGlobalEval{known: true, val: val}
	return val, true
}

func (planning *FrontendPlanningState) evalTargetLoadAxiom(unop *ssa.UnOp) (constant.Value, bool) {
	if unop == nil || unop.Op != token.MUL {
		return nil, false
	}
	cur := unop.X
	sawFieldAddr := false
	for steps := 0; steps < 8 && cur != nil; steps++ {
		switch x := cur.(type) {
		case *ssa.FieldAddr:
			sawFieldAddr = true
			cur = x.X
		case *ssa.ChangeType:
			cur = x.X
		case *ssa.Convert:
			cur = x.X
		case *ssa.Global:
			pkgPath := ""
			if x.Pkg != nil && x.Pkg.Pkg != nil {
				pkgPath = x.Pkg.Pkg.Path()
			} else if v, ok := x.Object().(*types.Var); ok && v.Pkg() != nil {
				pkgPath = v.Pkg().Path()
			}
			if pkgPath == "internal/cpu" && isSCCPBoolType(unop.Type()) {
				return constant.MakeBool(false), true
			}
			if !sawFieldAddr && isSCCPBoolType(unop.Type()) && x.Name() == "Enabled" && isZeroEnabledEnvPackage(pkgPath) {
				return constant.MakeBool(false), true
			}
			if !sawFieldAddr {
				if v, ok := x.Object().(*types.Var); ok && v != nil {
					if c, ok := planning.evalImmutableScalarGlobal(v); ok {
						return c, true
					}
				}
			}
			return nil, false
		default:
			return nil, false
		}
	}
	return nil, false
}

func isPureZeroArgPredicateBody(fn *ssa.Function) bool {
	if fn == nil || len(fn.Blocks) == 0 {
		return false
	}
	const maxInstrBudget = 512
	count := 0
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instrs {
			count++
			if count > maxInstrBudget {
				return false
			}
			switch inst.(type) {
			case *ssa.Store, *ssa.MapUpdate, *ssa.Send, *ssa.Go, *ssa.Defer:
				return false
			}
		}
	}
	return true
}

func (planning *FrontendPlanningState) evalTargetCallAxiom(call *ssa.Call, depth int) (constant.Value, bool) {
	if call == nil || call.Call.IsInvoke() {
		return nil, false
	}
	callee := staticCallTarget(&call.Call)
	if callee == nil || callee.Signature == nil {
		return nil, false
	}
	pkgPath := SSAFunctionPackagePath(callee)
	if mir.IsEnvTelemetryPackage(pkgPath) && callee.Signature.Results().Len() == 1 {
		resType := types.Unalias(callee.Signature.Results().At(0).Type())
		if isSCCPBoolType(resType) {
			return constant.MakeBool(false), true
		}
		if pkgPath == "internal/godebug" {
			if basic, ok := resType.Underlying().(*types.Basic); ok && basic.Kind() == types.String {
				return constant.MakeString(""), true
			}
		}
	}
	const maxPredicateDepth = 3
	if depth >= maxPredicateDepth || len(call.Call.Args) != 0 || len(callee.FreeVars) != 0 ||
		callee.Signature.Recv() != nil || callee.Signature.Params().Len() != 0 ||
		callee.Signature.Results().Len() != 1 || !isSCCPScalarOrStringType(callee.Signature.Results().At(0).Type()) {
		return nil, false
	}
	if planning == nil {
		return nil, false
	}
	if len(callee.Blocks) == 0 && planning.buildFunction != nil {
		_ = planning.buildFunction(callee)
	}
	if len(callee.Blocks) == 0 {
		if alias := planning.hydratedAliases[callee]; alias != nil && len(alias.Blocks) > 0 {
			callee = alias
		} else if planning.hydrate != nil {
			if hydrated, ok := planning.hydrate(callee); ok && hydrated != nil && len(hydrated.Blocks) > 0 {
				callee = hydrated
			}
		}
	}
	if !isPureZeroArgPredicateBody(callee) {
		return nil, false
	}
	if planning.purePreds == nil {
		planning.purePreds = make(map[*ssa.Function]purePredEval)
	}
	if cached, ok := planning.purePreds[callee]; ok {
		return cached.val, cached.known
	}
	if planning.purePredVisiting == nil {
		planning.purePredVisiting = make(map[*ssa.Function]bool)
	}
	if planning.purePredVisiting[callee] {
		return nil, false
	}
	planning.purePredVisiting[callee] = true
	defer delete(planning.purePredVisiting, callee)

	blocks, lat := planning.runSCCP(callee, depth+1, false)
	var result constant.Value
	foundRet := false
	for _, blk := range blocks {
		for _, inst := range blk.Instrs {
			ret, ok := inst.(*ssa.Return)
			if !ok {
				continue
			}
			if len(ret.Results) != 1 {
				planning.purePreds[callee] = purePredEval{}
				return nil, false
			}
			rv := evalSCCPValue(ret.Results[0], lat)
			if rv.state != sccpConst || rv.val == nil {
				planning.purePreds[callee] = purePredEval{}
				return nil, false
			}
			if !foundRet {
				result = rv.val
				foundRet = true
			} else if !sccpConstantEqual(result, rv.val) {
				planning.purePreds[callee] = purePredEval{}
				return nil, false
			}
		}
	}
	if !foundRet {
		planning.purePreds[callee] = purePredEval{}
		return nil, false
	}
	planning.purePreds[callee] = purePredEval{known: true, val: result}
	return result, true
}

func evalSCCPValue(v ssa.Value, lat map[ssa.Value]sccpVal) sccpVal {
	if v == nil {
		return sccpVal{state: sccpBottom}
	}
	switch x := v.(type) {
	case *ssa.Const:
		if x.Value != nil {
			return sccpVal{state: sccpConst, val: x.Value}
		}
		return sccpVal{state: sccpBottom}
	case *ssa.Parameter, *ssa.FreeVar, *ssa.Global, *ssa.Function, *ssa.Builtin:
		return sccpVal{state: sccpBottom}
	default:
		if cur, ok := lat[v]; ok {
			return cur
		}
		return sccpVal{state: sccpTop}
	}
}

func (planning *FrontendPlanningState) evalTargetSSAConst(inst ssa.Instruction, lat map[ssa.Value]sccpVal, depth int) sccpVal {
	switch x := inst.(type) {
	case *ssa.UnOp:
		if x.Op == token.MUL {
			if c, ok := planning.evalTargetLoadAxiom(x); ok {
				return sccpVal{state: sccpConst, val: c}
			}
			return sccpVal{state: sccpBottom}
		}
		op := evalSCCPValue(x.X, lat)
		if op.state != sccpConst {
			return op
		}
		if c, ok := evalConstantUnOp(x.Op, op.val, x.Type()); ok {
			return sccpVal{state: sccpConst, val: c}
		}
		return sccpVal{state: sccpBottom}
	case *ssa.BinOp:
		lx := evalSCCPValue(x.X, lat)
		ly := evalSCCPValue(x.Y, lat)
		if x.Op == token.LAND || x.Op == token.LOR {
			if lx.state == sccpConst && lx.val != nil && lx.val.Kind() == constant.Bool {
				bv := constant.BoolVal(lx.val)
				if (x.Op == token.LAND && !bv) || (x.Op == token.LOR && bv) {
					return lx
				}
			}
			if ly.state == sccpConst && ly.val != nil && ly.val.Kind() == constant.Bool {
				bv := constant.BoolVal(ly.val)
				if (x.Op == token.LAND && !bv) || (x.Op == token.LOR && bv) {
					return ly
				}
			}
		}
		if lx.state == sccpBottom || ly.state == sccpBottom {
			return sccpVal{state: sccpBottom}
		}
		if lx.state == sccpTop || ly.state == sccpTop {
			return sccpVal{state: sccpTop}
		}
		if c, ok := evalConstantBinOp(x.Op, lx.val, ly.val, x.Type()); ok {
			return sccpVal{state: sccpConst, val: c}
		}
		return sccpVal{state: sccpBottom}
	case *ssa.Convert:
		op := evalSCCPValue(x.X, lat)
		if op.state != sccpConst {
			return op
		}
		if c, ok := evalConstantConvert(op.val, x.Type()); ok {
			return sccpVal{state: sccpConst, val: c}
		}
		return sccpVal{state: sccpBottom}
	case *ssa.Call:
		if c, ok := planning.evalTargetCallAxiom(x, depth); ok {
			return sccpVal{state: sccpConst, val: c}
		}
		return sccpVal{state: sccpBottom}
	default:
		return sccpVal{state: sccpBottom}
	}
}

func (planning *FrontendPlanningState) runSCCP(function *ssa.Function, depth int, recordFolded bool) ([]*ssa.BasicBlock, map[ssa.Value]sccpVal) {
	if function == nil || len(function.Blocks) == 0 {
		return nil, nil
	}
	type cfgEdge struct {
		from *ssa.BasicBlock
		to   *ssa.BasicBlock
	}
	execEdges := make(map[[2]int]bool)
	execBlocks := make(map[*ssa.BasicBlock]bool, len(function.Blocks))
	lat := make(map[ssa.Value]sccpVal)
	cfgWorklist := []cfgEdge{{from: nil, to: function.Blocks[0]}}
	var ssaWorklist []ssa.Instruction

	updateVal := func(v ssa.Value, next sccpVal) {
		prev := lat[v]
		merged := sccpMeet(prev, next)
		if merged.state == prev.state && (merged.state != sccpConst || sccpConstantEqual(merged.val, prev.val)) {
			return
		}
		lat[v] = merged
		if refs := v.Referrers(); refs != nil {
			for _, ref := range *refs {
				if ref != nil && execBlocks[ref.Block()] {
					ssaWorklist = append(ssaWorklist, ref)
				}
			}
		}
	}

	visitPhi := func(phi *ssa.Phi) {
		blk := phi.Block()
		var acc sccpVal
		for i, pred := range blk.Preds {
			if i >= len(phi.Edges) || pred == nil {
				continue
			}
			if !execEdges[[2]int{pred.Index, blk.Index}] {
				continue
			}
			acc = sccpMeet(acc, evalSCCPValue(phi.Edges[i], lat))
			if acc.state == sccpBottom {
				break
			}
		}
		updateVal(phi, acc)
	}

	visitInst := func(inst ssa.Instruction) {
		switch x := inst.(type) {
		case *ssa.Phi:
			visitPhi(x)
		case *ssa.If:
			blk := x.Block()
			if len(blk.Succs) != 2 {
				for _, succ := range blk.Succs {
					cfgWorklist = append(cfgWorklist, cfgEdge{from: blk, to: succ})
				}
				return
			}
			if isEmptyRangeLoop(blk) {
				cfgWorklist = append(cfgWorklist, cfgEdge{from: blk, to: blk.Succs[1]})
				return
			}
			cond := evalSCCPValue(x.Cond, lat)
			if cond.state == sccpTop {
				return
			}
			if cond.state == sccpConst && cond.val != nil && cond.val.Kind() == constant.Bool {
				if constant.BoolVal(cond.val) {
					cfgWorklist = append(cfgWorklist, cfgEdge{from: blk, to: blk.Succs[0]})
				} else {
					cfgWorklist = append(cfgWorklist, cfgEdge{from: blk, to: blk.Succs[1]})
				}
				return
			}
			cfgWorklist = append(cfgWorklist, cfgEdge{from: blk, to: blk.Succs[0]})
			cfgWorklist = append(cfgWorklist, cfgEdge{from: blk, to: blk.Succs[1]})
		case *ssa.Jump:
			blk := x.Block()
			for _, succ := range blk.Succs {
				cfgWorklist = append(cfgWorklist, cfgEdge{from: blk, to: succ})
			}
		default:
			if val, ok := inst.(ssa.Value); ok {
				updateVal(val, planning.evalTargetSSAConst(inst, lat, depth))
			}
		}
	}

	for len(cfgWorklist) > 0 || len(ssaWorklist) > 0 {
		for len(cfgWorklist) > 0 {
			edge := cfgWorklist[0]
			cfgWorklist = cfgWorklist[1:]
			if edge.to == nil {
				continue
			}
			if edge.from != nil {
				key := [2]int{edge.from.Index, edge.to.Index}
				if execEdges[key] {
					continue
				}
				execEdges[key] = true
			}
			if !execBlocks[edge.to] {
				execBlocks[edge.to] = true
				for _, inst := range edge.to.Instrs {
					visitInst(inst)
				}
			} else {
				for _, inst := range edge.to.Instrs {
					phi, ok := inst.(*ssa.Phi)
					if !ok {
						break
					}
					visitPhi(phi)
				}
			}
		}
		for len(ssaWorklist) > 0 {
			inst := ssaWorklist[0]
			ssaWorklist = ssaWorklist[1:]
			if inst == nil || !execBlocks[inst.Block()] {
				continue
			}
			visitInst(inst)
		}
	}

	blocks := make([]*ssa.BasicBlock, 0, len(execBlocks))
	for _, blk := range function.Blocks {
		if !execBlocks[blk] {
			continue
		}
		blocks = append(blocks, blk)
		if recordFolded && planning != nil && len(blk.Instrs) > 0 && len(blk.Succs) == 2 {
			if ifInst, ok := blk.Instrs[len(blk.Instrs)-1].(*ssa.If); ok {
				if isEmptyRangeLoop(blk) {
					if planning.foldedConds == nil {
						planning.foldedConds = make(map[*ssa.If]bool)
					}
					planning.foldedConds[ifInst] = false
					continue
				}
				cond := evalSCCPValue(ifInst.Cond, lat)
				if cond.state == sccpConst && cond.val != nil && cond.val.Kind() == constant.Bool {
					if planning.foldedConds == nil {
						planning.foldedConds = make(map[*ssa.If]bool)
					}
					planning.foldedConds[ifInst] = constant.BoolVal(cond.val)
				}
			}
		}
	}
	return blocks, lat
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
	concreteType, directReceiver, payloadInSlot, ok := staticInterfaceConcreteValueWithAliases(call.Call.Value, paramTypes, aliases, make(map[ssa.Value]bool), make(map[ssa.Value]staticInterfaceConcreteResult))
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
	alternatives, ok := staticInterfaceAlternatives(phi, make(map[ssa.Value]bool), make(map[ssa.Value]staticInterfaceAlternativesResult))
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

type staticInterfaceAlternativesResult struct {
	alternatives []*ssa.MakeInterface
	ok           bool
}

func staticInterfaceAlternatives(value ssa.Value, visiting map[ssa.Value]bool, memo map[ssa.Value]staticInterfaceAlternativesResult) ([]*ssa.MakeInterface, bool) {
	if value == nil {
		return nil, false
	}
	if cached, ok := memo[value]; ok {
		return cached.alternatives, cached.ok
	}
	if visiting[value] {
		return nil, false
	}
	switch value := value.(type) {
	case *ssa.MakeInterface:
		if !supportedStaticInterfaceConcreteValue(value.X.Type()) {
			memo[value] = staticInterfaceAlternativesResult{}
			return nil, false
		}
		res := staticInterfaceAlternativesResult{alternatives: []*ssa.MakeInterface{value}, ok: true}
		memo[value] = res
		return res.alternatives, res.ok
	case *ssa.Phi:
		if _, ok := types.Unalias(value.Type()).Underlying().(*types.Interface); !ok || len(value.Edges) == 0 {
			memo[value] = staticInterfaceAlternativesResult{}
			return nil, false
		}
		visiting[value] = true
		var alternatives []*ssa.MakeInterface
		ok := true
		for _, edge := range value.Edges {
			edgeAlternatives, edgeOK := staticInterfaceAlternatives(edge, visiting, memo)
			if !edgeOK {
				ok = false
				break
			}
			alternatives = append(alternatives, edgeAlternatives...)
		}
		delete(visiting, value)
		res := staticInterfaceAlternativesResult{}
		if ok && len(alternatives) != 0 {
			res = staticInterfaceAlternativesResult{alternatives: alternatives, ok: true}
		}
		memo[value] = res
		return res.alternatives, res.ok
	default:
		memo[value] = staticInterfaceAlternativesResult{}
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
	alternatives, ok := staticInterfaceAlternatives(phi, make(map[ssa.Value]bool), make(map[ssa.Value]staticInterfaceAlternativesResult))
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

type staticInterfaceConcreteResult struct {
	concreteType  types.Type
	receiver      ssa.Value
	payloadInSlot bool
	ok            bool
}

func staticInterfaceConcreteValueWithAliases(value ssa.Value, paramTypes map[*ssa.Parameter]types.Type, aliases map[*ssa.Function]*ssa.Function, visiting map[ssa.Value]bool, memo map[ssa.Value]staticInterfaceConcreteResult) (types.Type, ssa.Value, bool, bool) {
	if value == nil {
		return nil, nil, false, false
	}
	if cached, ok := memo[value]; ok {
		return cached.concreteType, cached.receiver, cached.payloadInSlot, cached.ok
	}
	if visiting[value] {
		return nil, nil, false, false
	}
	visiting[value] = true
	res := computeStaticInterfaceConcreteValueWithAliases(value, paramTypes, aliases, visiting, memo)
	delete(visiting, value)
	memo[value] = res
	return res.concreteType, res.receiver, res.payloadInSlot, res.ok
}

func computeStaticInterfaceConcreteValueWithAliases(value ssa.Value, paramTypes map[*ssa.Parameter]types.Type, aliases map[*ssa.Function]*ssa.Function, visiting map[ssa.Value]bool, memo map[ssa.Value]staticInterfaceConcreteResult) staticInterfaceConcreteResult {
	switch value := value.(type) {
	case *ssa.MakeInterface:
		if !supportedStaticInterfaceConcreteValue(value.X.Type()) {
			return staticInterfaceConcreteResult{}
		}
		// MakeInterface stores a copy of X at the conversion point. Keep X as
		// the typed receiver for analysis, while callers use the interface
		// payload slot to preserve that copy.
		return staticInterfaceConcreteResult{concreteType: value.X.Type(), receiver: value.X, payloadInSlot: true, ok: true}
	case *ssa.UnOp:
		// An interface local is commonly lowered to an Alloc/Store followed by
		// an UnOp load. Resolve it only when every store to that exact slot has
		// the same statically known concrete type; the call still reads the
		// interface payload from the loaded slot so reassignment semantics are
		// preserved.
		if value.Op != token.MUL {
			return staticInterfaceConcreteResult{}
		}
		allocation, ok := value.X.(*ssa.Alloc)
		if !ok || allocation.Referrers() == nil {
			return staticInterfaceConcreteResult{}
		}
		var concreteType types.Type
		foundStore := false
		for _, referrer := range *allocation.Referrers() {
			switch referrer := referrer.(type) {
			case *ssa.DebugRef:
				continue
			case *ssa.Store:
				if referrer.Addr != allocation {
					return staticInterfaceConcreteResult{}
				}
				storedType, _, _, resolved := staticInterfaceConcreteValueWithAliases(referrer.Val, paramTypes, aliases, visiting, memo)
				if !resolved || storedType == nil || !supportedStaticInterfaceConcreteValue(storedType) {
					return staticInterfaceConcreteResult{}
				}
				if concreteType != nil && !mir.SameHydratedType(concreteType, storedType, make(map[[2]types.Type]bool)) {
					return staticInterfaceConcreteResult{}
				}
				concreteType = storedType
				foundStore = true
			case *ssa.UnOp:
				if referrer.Op != token.MUL || referrer.X != allocation {
					return staticInterfaceConcreteResult{}
				}
			default:
				return staticInterfaceConcreteResult{}
			}
		}
		if foundStore {
			return staticInterfaceConcreteResult{concreteType: concreteType, payloadInSlot: true, ok: true}
		}
		return staticInterfaceConcreteResult{}
	case *ssa.ChangeInterface:
		ct, recv, slot, ok := staticInterfaceConcreteValueWithAliases(value.X, paramTypes, aliases, visiting, memo)
		return staticInterfaceConcreteResult{concreteType: ct, receiver: recv, payloadInSlot: slot, ok: ok}
	case *ssa.ChangeType:
		if _, interfaceType := types.Unalias(value.Type()).Underlying().(*types.Interface); interfaceType {
			ct, recv, slot, ok := staticInterfaceConcreteValueWithAliases(value.X, paramTypes, aliases, visiting, memo)
			return staticInterfaceConcreteResult{concreteType: ct, receiver: recv, payloadInSlot: slot, ok: ok}
		}
		return staticInterfaceConcreteResult{}
	case *ssa.Convert:
		if _, interfaceType := types.Unalias(value.Type()).Underlying().(*types.Interface); interfaceType {
			ct, recv, slot, ok := staticInterfaceConcreteValueWithAliases(value.X, paramTypes, aliases, visiting, memo)
			return staticInterfaceConcreteResult{concreteType: ct, receiver: recv, payloadInSlot: slot, ok: ok}
		}
		return staticInterfaceConcreteResult{}
	case *ssa.Call:
		if !value.Call.IsInvoke() {
			callee := value.Call.StaticCallee()
			if concreteType, ok := isBinaryParametersFileFunction(ExternalFunctionIR(callee)); ok {
				return staticInterfaceConcreteResult{concreteType: concreteType, receiver: value, payloadInSlot: true, ok: true}
			}
			if callee != nil {
				if len(callee.Blocks) == 0 && aliases != nil && aliases[callee] != nil {
					callee = aliases[callee]
				}
				if len(callee.Blocks) > 0 {
					if retType, ok := staticCalleeInterfaceReturnType(callee, paramTypes, aliases, visiting, memo); ok {
						return staticInterfaceConcreteResult{concreteType: retType, receiver: value, payloadInSlot: true, ok: true}
					}
				}
			}
		}
		return staticInterfaceConcreteResult{}
	case *ssa.Parameter:
		if paramTypes != nil {
			if concreteType, ok := paramTypes[value]; ok && concreteType != nil {
				return staticInterfaceConcreteResult{concreteType: concreteType, receiver: value, payloadInSlot: true, ok: true}
			}
		}
		return staticInterfaceConcreteResult{}
	case *ssa.Phi:
		if _, ok := types.Unalias(value.Type()).Underlying().(*types.Interface); !ok || len(value.Edges) == 0 {
			return staticInterfaceConcreteResult{}
		}
		var concreteType types.Type
		for _, edge := range value.Edges {
			if c, isConst := edge.(*ssa.Const); isConst && c.IsNil() {
				continue
			}
			edgeType, _, _, ok := staticInterfaceConcreteValueWithAliases(edge, paramTypes, aliases, visiting, memo)
			if !ok || (!mir.IsScalar(edgeType) && !isPointerType(edgeType)) {
				return staticInterfaceConcreteResult{}
			}
			if concreteType == nil {
				concreteType = edgeType
			} else if !mir.SameHydratedType(concreteType, edgeType, make(map[[2]types.Type]bool)) {
				return staticInterfaceConcreteResult{}
			}
		}
		return staticInterfaceConcreteResult{concreteType: concreteType, payloadInSlot: true, ok: concreteType != nil}
	default:
		return staticInterfaceConcreteResult{}
	}
}

func staticCalleeInterfaceReturnType(callee *ssa.Function, paramTypes map[*ssa.Parameter]types.Type, aliases map[*ssa.Function]*ssa.Function, visiting map[ssa.Value]bool, memo map[ssa.Value]staticInterfaceConcreteResult) (types.Type, bool) {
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
			rt, _, _, ok := staticInterfaceConcreteValueWithAliases(rv, paramTypes, aliases, visiting, memo)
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

func sessionReturnSSAFunction(v ssa.Value) *ssa.Function {
	switch x := v.(type) {
	case *ssa.Function:
		return x
	case *ssa.MakeClosure:
		if fn, ok := x.Fn.(*ssa.Function); ok {
			return fn
		}
	case *ssa.UnOp:
		if x.Op == token.MUL {
			if alloc, ok := x.X.(*ssa.Alloc); ok && alloc.Referrers() != nil {
				for _, ref := range *alloc.Referrers() {
					if st, ok := ref.(*ssa.Store); ok && st.Addr == alloc {
						if fn := sessionReturnSSAFunction(st.Val); fn != nil {
							return fn
						}
					}
				}
			}
		}
	}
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

type forwardedFuncTargetsResult struct {
	targets []*ssa.Function
	ok      bool
}

func resolveFunctionParameterCallTargets(call *ssa.Call, function *ssa.Function, edges []CallEdge, allowAnyCapture bool) ([]*ssa.Function, bool) {
	if call == nil || function == nil {
		return nil, false
	}
	parameter, ok := call.Call.Value.(*ssa.Parameter)
	if !ok || parameter.Parent() != function {
		return nil, false
	}
	return resolveForwardedFunctionParameters(parameter, function, edges, allowAnyCapture, make(map[*ssa.Parameter]bool), make(map[*ssa.Parameter]forwardedFuncTargetsResult))
}

func resolveForwardedFunctionParameters(parameter *ssa.Parameter, function *ssa.Function, edges []CallEdge, allowAnyCapture bool, visiting map[*ssa.Parameter]bool, memo map[*ssa.Parameter]forwardedFuncTargetsResult) ([]*ssa.Function, bool) {
	if parameter == nil || function == nil {
		return nil, false
	}
	if cached, ok := memo[parameter]; ok {
		return cached.targets, cached.ok
	}
	if visiting[parameter] {
		return nil, false
	}
	visiting[parameter] = true
	res := computeForwardedFunctionParameters(parameter, function, edges, allowAnyCapture, visiting, memo)
	delete(visiting, parameter)
	memo[parameter] = res
	return res.targets, res.ok
}

func computeForwardedFunctionParameters(parameter *ssa.Parameter, function *ssa.Function, edges []CallEdge, allowAnyCapture bool, visiting map[*ssa.Parameter]bool, memo map[*ssa.Parameter]forwardedFuncTargetsResult) forwardedFuncTargetsResult {
	parameterIndex := -1
	for index, candidate := range function.Params {
		if candidate == parameter {
			parameterIndex = index
			break
		}
	}
	if parameterIndex < 0 {
		return forwardedFuncTargetsResult{}
	}
	paramSig, _ := types.Unalias(parameter.Type()).Underlying().(*types.Signature)
	var targets []*ssa.Function
	for _, edge := range edges {
		if edge.callee != function || edge.call == nil || parameterIndex >= len(edge.call.Call.Args) {
			continue
		}
		arg := edge.call.Call.Args[parameterIndex]
		if forwarded, isParam := arg.(*ssa.Parameter); isParam && forwarded.Parent() == edge.caller {
			subTargets, resolved := resolveForwardedFunctionParameters(forwarded, edge.caller, edges, allowAnyCapture, visiting, memo)
			if !resolved {
				return forwardedFuncTargetsResult{}
			}
			for _, candidate := range subTargets {
				if !slices.Contains(targets, candidate) {
					targets = append(targets, candidate)
				}
			}
			continue
		}
		candidate, captures, resolved := resolveStaticFunctionArgument(arg)
		if !resolved {
			return forwardedFuncTargetsResult{}
		}
		if !allowAnyCapture && !callbackTargetHasSafeCaptureLayout(candidate, captures) {
			return forwardedFuncTargetsResult{}
		}
		if paramSig != nil && !sameHydratedSignature(candidate.Signature, paramSig) {
			return forwardedFuncTargetsResult{}
		}
		if !slices.Contains(targets, candidate) {
			targets = append(targets, candidate)
		}
	}
	if len(targets) == 0 {
		return forwardedFuncTargetsResult{}
	}
	return forwardedFuncTargetsResult{targets: targets, ok: true}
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

type staticFunctionTargetsResult struct {
	targets []*ssa.Function
	ok      bool
}

// resolveStaticFunctionCallTargets proves that a function-value call has a
// finite set of ordinary, capture-free function targets. The returned order is
// stable and follows the first occurrence of each target in the SSA value.
func resolveStaticFunctionCallTargets(call *ssa.Call) ([]*ssa.Function, bool) {
	if call == nil || call.Call.IsInvoke() || call.Call.Value == nil ||
		!mir.IdenticalFunctionTypes(call.Call.Value.Type(), call.Call.Signature()) {
		return nil, false
	}
	targets, ok := staticFunctionValueTargets(call.Call.Value, make(map[ssa.Value]bool), make(map[ssa.Value]staticFunctionTargetsResult))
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

func resolveRangeOverFuncTargets(call *ssa.Call) ([]*ssa.Function, bool) {
	if call == nil || call.Call.IsInvoke() || call.Call.Value == nil {
		return nil, false
	}
	hasYield := false
	for _, arg := range call.Call.Args {
		cur := arg
		for {
			ct, ok := cur.(*ssa.ChangeType)
			if !ok {
				break
			}
			cur = ct.X
		}
		if mc, ok := cur.(*ssa.MakeClosure); ok {
			if fn, ok := mc.Fn.(*ssa.Function); ok && fn != nil && fn.Synthetic == "range-over-func yield" {
				hasYield = true
				break
			}
		}
	}
	if !hasYield {
		return nil, false
	}
	unwrap := func(v ssa.Value) ssa.Value {
		for {
			ct, ok := v.(*ssa.ChangeType)
			if !ok {
				return v
			}
			v = ct.X
		}
	}
	targetVal := unwrap(call.Call.Value)
	if mc, ok := targetVal.(*ssa.MakeClosure); ok {
		if fn, ok := mc.Fn.(*ssa.Function); ok && fn != nil && fn.Signature != nil && len(mc.Bindings) == len(fn.FreeVars) {
			return []*ssa.Function{fn}, true
		}
		return nil, false
	}
	factoryCall, ok := targetVal.(*ssa.Call)
	if !ok || factoryCall.Call.IsInvoke() {
		return nil, false
	}
	factory := factoryCall.Call.StaticCallee()
	if factory == nil || len(factory.FreeVars) != 0 || len(factory.Blocks) == 0 {
		return nil, false
	}
	var targets []*ssa.Function
	for _, block := range factory.Blocks {
		if len(block.Instrs) == 0 {
			continue
		}
		ret, ok := block.Instrs[len(block.Instrs)-1].(*ssa.Return)
		if !ok {
			continue
		}
		if len(ret.Results) != 1 {
			return nil, false
		}
		mc, ok := unwrap(ret.Results[0]).(*ssa.MakeClosure)
		if !ok {
			return nil, false
		}
		fn, ok := mc.Fn.(*ssa.Function)
		if !ok || fn == nil || fn.Signature == nil || len(mc.Bindings) != len(fn.FreeVars) {
			return nil, false
		}
		if !slices.Contains(targets, fn) {
			targets = append(targets, fn)
		}
	}
	return targets, len(targets) > 0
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

func staticFunctionValueTargets(value ssa.Value, visiting map[ssa.Value]bool, memo map[ssa.Value]staticFunctionTargetsResult) ([]*ssa.Function, bool) {
	if value == nil {
		return nil, false
	}
	if cached, ok := memo[value]; ok {
		return cached.targets, cached.ok
	}
	if visiting[value] {
		return nil, false
	}
	if _, ok := types.Unalias(value.Type()).Underlying().(*types.Signature); !ok {
		memo[value] = staticFunctionTargetsResult{}
		return nil, false
	}
	visiting[value] = true
	res := computeStaticFunctionValueTargets(value, visiting, memo)
	delete(visiting, value)
	memo[value] = res
	return res.targets, res.ok
}

func computeStaticFunctionValueTargets(value ssa.Value, visiting map[ssa.Value]bool, memo map[ssa.Value]staticFunctionTargetsResult) staticFunctionTargetsResult {
	switch value := value.(type) {
	case *ssa.Function:
		if value.Signature == nil || len(value.FreeVars) != 0 ||
			!mir.IdenticalFunctionTypes(value.Type(), value.Signature) {
			return staticFunctionTargetsResult{}
		}
		return staticFunctionTargetsResult{targets: []*ssa.Function{value}, ok: true}
	case *ssa.MakeClosure:
		function, ok := value.Fn.(*ssa.Function)
		if !ok || function == nil || len(function.FreeVars) != 0 || len(value.Bindings) != 0 ||
			!mir.IdenticalFunctionTypes(value.Type(), function.Signature) {
			return staticFunctionTargetsResult{}
		}
		return staticFunctionTargetsResult{targets: []*ssa.Function{function}, ok: true}
	case *ssa.ChangeType:
		if !mir.IdenticalFunctionTypes(value.Type(), value.X.Type()) {
			return staticFunctionTargetsResult{}
		}
		targets, ok := staticFunctionValueTargets(value.X, visiting, memo)
		return staticFunctionTargetsResult{targets: targets, ok: ok}
	case *ssa.Phi:
		if len(value.Edges) == 0 {
			return staticFunctionTargetsResult{}
		}
		var targets []*ssa.Function
		for _, edge := range value.Edges {
			if !mir.IdenticalFunctionTypes(value.Type(), edge.Type()) {
				return staticFunctionTargetsResult{}
			}
			edgeTargets, ok := staticFunctionValueTargets(edge, visiting, memo)
			if !ok {
				return staticFunctionTargetsResult{}
			}
			for _, target := range edgeTargets {
				if !slices.Contains(targets, target) {
					targets = append(targets, target)
				}
			}
		}
		return staticFunctionTargetsResult{targets: targets, ok: len(targets) != 0}
	default:
		return staticFunctionTargetsResult{}
	}
}

func staticFunctionPhiNeedsTag(phi *ssa.Phi) bool {
	if phi == nil || len(phi.Edges) < 2 {
		return false
	}
	visiting := make(map[ssa.Value]bool)
	memo := make(map[ssa.Value]staticFunctionTargetsResult)
	var targets []*ssa.Function
	for _, edge := range phi.Edges {
		edgeTargets, ok := staticFunctionValueTargets(edge, visiting, memo)
		if !ok || len(edgeTargets) != 1 {
			return false
		}
		if !slices.Contains(targets, edgeTargets[0]) {
			targets = append(targets, edgeTargets[0])
		}
	}
	return len(targets) > 1
}

// isPacketReadAtIntrinsic recognizes ReadAt invoked on *ruraq.XDP or
// *ruraq.Netfilter. The compiler lowers those calls as packet-read intrinsics,
// so their Go method bodies are not BPF subprograms.
func isPacketReadAtIntrinsic(callee *ssa.Function, packagePath string) bool {
	if callee == nil || callee.Name() != "ReadAt" || callee.Signature == nil ||
		callee.Signature.Recv() == nil || callee.Signature.Params().Len() != 2 || callee.Signature.Results().Len() != 2 {
		return false
	}
	recv := callee.Signature.Recv().Type()
	if !mir.IsContextType(recv, packagePath, "XDP") && !mir.IsContextType(recv, packagePath, "Netfilter") {
		return false
	}
	buffer, ok := types.Unalias(callee.Signature.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buffer.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(callee.Signature.Params().At(1).Type()), types.Typ[types.Int64]) &&
		types.Identical(types.Unalias(callee.Signature.Results().At(0).Type()), types.Typ[types.Int]) &&
		mir.IsErrorType(callee.Signature.Results().At(1).Type())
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
	fn := ExternalFunctionIR(function)
	return fn != nil && fn.PkgPath == "time" && fn.Name == "AfterFunc"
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
	if planning.foldedConds == nil {
		planning.foldedConds = make(map[*ssa.If]bool)
	}
	if planning.packageSources == nil {
		planning.packageSources = packageSources
	}
	if planning.buildFunction == nil {
		planning.buildFunction = buildFunction
	}
	if planning.hydrate == nil {
		planning.hydrate = hydrate
	}
	planning.interfaceParamTypes = make(map[*ssa.Parameter]types.Type)
	functions := []*ssa.Function{entry}
	callPaths := map[*ssa.Function][]*ssa.Function{entry: {entry}}
	state := make(map[*ssa.Function]uint8)
	var edges []CallEdge
	var referenced []*ssa.Function
	seenRefs := make(map[*ssa.Function]bool)
	var boxedValues []*ssa.MakeInterface
	seenBoxes := make(map[types.Type]bool)
	neededMethods := make(map[string]bool)
	reference := func(fn *ssa.Function) {
		if fn != nil && !seenRefs[fn] && resolveCallWithHooks(hooks.Build.ResolveCall, ExternalFunctionIR(fn), ruraqPackagePath, true).VisitsBody() {
			seenRefs[fn] = true
			referenced = append(referenced, fn)
		}
	}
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
				var directCallVal ssa.Value
				switch inst := instruction.(type) {
				case *ssa.Call:
					if !inst.Call.IsInvoke() {
						directCallVal = inst.Call.Value
					}
				case *ssa.Defer:
					if !inst.Call.IsInvoke() {
						directCallVal = inst.Call.Value
					}
				case *ssa.Go:
					if !inst.Call.IsInvoke() {
						directCallVal = inst.Call.Value
					}
				}
				for _, operand := range instruction.Operands(nil) {
					if operand != nil && *operand != directCallVal {
						if fn, ok := (*operand).(*ssa.Function); ok {
							reference(fn)
						}
					}
				}
				if box, ok := instruction.(*ssa.MakeInterface); ok {
					if !seenBoxes[box.X.Type()] {
						seenBoxes[box.X.Type()] = true
						boxedValues = append(boxedValues, box)
					}
				}
				var common *ssa.CallCommon
				var call *ssa.Call
				var asynchronous bool
				var timerCallback bool
				position := instruction.Pos()
				switch instruction := instruction.(type) {
				case *ssa.Return:
					if function == entry && len(instruction.Results) == 1 {
						if targetFn := sessionReturnSSAFunction(instruction.Results[0]); targetFn != nil && state[targetFn] == 0 {
							if err := buildFunction(targetFn); err != nil {
								return err
							}
							state[targetFn] = 1
							functions = append(functions, targetFn)
							callPaths[targetFn] = append(append([]*ssa.Function(nil), callPaths[function]...), targetFn)
							if err := visit(targetFn); err != nil {
								return err
							}
						}
					}
					continue
				case *ssa.Call:
					if _, specialized := planning.boundedRecursion[instruction]; specialized {
						continue
					}
					call = instruction
					common = &instruction.Call
					if common.IsInvoke() && common.Method != nil {
						neededMethods[common.Method.Name()] = true
					}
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
				} else if factory, pool, err := planning.specializePool(common); pool && err == nil {
					if factory == nil {
						continue
					}
					callees = append(callees, factory)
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
						// Specialization may expose the concrete receiver or erase this path.
						continue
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
					if isKernelSeqProducerSSA(call, ruraqPackagePath) {
						if len(call.Call.Args) == 1 {
							switch yieldArg := call.Call.Args[0].(type) {
							case *ssa.MakeClosure:
								if yieldFn, ok := yieldArg.Fn.(*ssa.Function); ok && yieldFn != nil {
									callees = append(callees, yieldFn)
								}
							case *ssa.Function:
								callees = append(callees, yieldArg)
							}
						}
					} else if targets, resolved := resolveStaticFunctionCallTargets(call); resolved {
						callees = append(callees, targets...)
					} else if rangeTargets, rangeResolved := resolveRangeOverFuncTargets(call); rangeResolved {
						callees = append(callees, rangeTargets...)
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
						continue
					}
				} else {
					return proofErrorReject(functionPackage.Fset, position, rejectProofPlaceholder, "call target is not statically resolvable")
				}
				for _, callee := range callees {
					if isPacketReadAtIntrinsic(callee, ruraqPackagePath) {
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
							concreteType, _, _, ok := staticInterfaceConcreteValueWithAliases(arg, planning.interfaceParamTypes, planning.hydratedAliases, make(map[ssa.Value]bool), make(map[ssa.Value]staticInterfaceConcreteResult))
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
	for i := 0; ; i++ {
		for _, box := range boxedValues {
			methods := types.NewMethodSet(box.X.Type())
			for j := range methods.Len() {
				method := methods.At(j)
				if neededMethods[method.Obj().Name()] {
					reference(box.Parent().Prog.MethodValue(method))
				}
			}
		}
		if i >= len(referenced) {
			break
		}
		fn := referenced[i]
		if state[fn] != 0 {
			continue
		}
		if err := buildFunction(fn); err != nil {
			return nil, nil, err
		}
		if len(fn.Blocks) == 0 && hydrate != nil {
			if hydrated, ok := hydrate(fn); ok {
				fn = hydrated
			}
		}
		if state[fn] != 0 || len(fn.Blocks) == 0 {
			continue
		}
		state[fn] = 1
		functions = append(functions, fn)
		callPaths[fn] = []*ssa.Function{entry, fn}
		if err := visit(fn); err != nil {
			return nil, nil, err
		}
		state[fn] = 2
	}
	callPaths = shortestCallPaths(entry, functions, edges)
	if cycle := recursiveCallCycle(functions, edges); len(cycle) != 0 {
		// The IR planner specializes every finite call site entering the
		// recursive component, including calls with constant arguments. Keep the
		// frontend SSA graph immutable and rerun reachability with those IR-derived
		// plans so the final module excludes the recursive component.
		if planBoundedRecursiveCalls(functions, cycle, packageSources, planning, ruraqPackagePath, hooks) > 0 {
			return ReachableFunctionsWithPlanning(entry, ruraqPackagePath, packageSources, planning, buildFunction, hydrate, hooks)
		}
		// A cycle in a dead branch is removed by closed-world specialization.
	}
	return functions, callPaths, nil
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

func isStaticMethodExpressionThunk(function *ssa.Function) bool {
	return isMethodThunk(function, false)
}

func isBoundMethodThunk(function *ssa.Function) bool {
	return isMethodThunk(function, true)
}

func isMethodThunk(function *ssa.Function, bound bool) bool {
	prefix, wantFree := "thunk for func ", 0
	if bound {
		prefix, wantFree = "bound method wrapper for func ", 1
	}
	if function == nil || function.Signature == nil || !strings.HasPrefix(function.Synthetic, prefix) ||
		function.Signature.Recv() != nil || len(function.TypeArgs()) != 0 ||
		len(function.FreeVars) != wantFree || len(function.Blocks) != 1 {
		return false
	}
	block := function.Blocks[0]
	if block == nil || len(block.Instrs) != 2 {
		return false
	}
	call, ok := block.Instrs[0].(*ssa.Call)
	if !ok || call.Call.IsInvoke() {
		return false
	}
	callee := call.Call.StaticCallee()
	if callee == nil || callee.Signature == nil || callee.Signature.Recv() == nil ||
		callee.Signature.TypeParams() != nil || len(callee.TypeArgs()) != 0 ||
		len(callee.FreeVars) != 0 || function.Signature.Results().Len() != callee.Signature.Results().Len() {
		return false
	}
	if bound {
		freevar := function.FreeVars[0]
		if pointer, ok := underOf[*types.Pointer](freevar.Type()); ok {
			if !mir.IsMemoryType(pointer.Elem()) {
				return false
			}
		} else if !mir.IsScalar(types.Unalias(freevar.Type())) {
			return false
		}
		if len(call.Call.Args) != len(function.Params)+1 || call.Call.Args[0] != freevar ||
			function.Signature.Params().Len() != callee.Signature.Params().Len() ||
			!types.AssignableTo(freevar.Type(), callee.Signature.Recv().Type()) ||
			SSAFunctionPackagePath(function) != SSAFunctionPackagePath(callee) {
			return false
		}
		for i, param := range function.Params {
			want := callee.Signature.Params().At(i).Type()
			if call.Call.Args[i+1] != param || !types.AssignableTo(param.Type(), want) ||
				!types.Identical(types.Unalias(function.Signature.Params().At(i).Type()), types.Unalias(want)) {
				return false
			}
		}
	} else {
		if len(call.Call.Args) != len(function.Params) || len(function.Params) != callee.Signature.Params().Len()+1 {
			return false
		}
		for i, arg := range call.Call.Args {
			if arg != function.Params[i] {
				return false
			}
			want := callee.Signature.Recv().Type()
			if i > 0 {
				want = callee.Signature.Params().At(i - 1).Type()
			}
			if !types.AssignableTo(function.Params[i].Type(), want) {
				return false
			}
		}
	}
	for i := range function.Signature.Results().Len() {
		if !types.Identical(types.Unalias(function.Signature.Results().At(i).Type()), types.Unalias(callee.Signature.Results().At(i).Type())) {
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

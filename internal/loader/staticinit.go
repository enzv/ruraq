// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Global variables and initialization
//
// Package-level mutable globals are supported for booleans, integers, fixed arrays, and
// fixed structs composed of those scalar types. Initializers may reference compile-time
// constants, earlier scalar package values, and fixed composite literals. Immutable
// initialized scalars and fixed arrays are placed in .rodata; configure them by Go
// variable name with CollectionSpec.Variables[name].Set(value) before loading the
// collection. BTF describes these sections for userspace inspection and load-time
// constant rewriting.
//
// Direct reads and writes lower to compiler-generated .data maps (nonzero initial
// bytes) and .bss maps (zero-initialized bytes). Package-level sync/atomic values
// lower to BPF atomic operations. Straight-line init bodies that assign package-level
// boolean or integer scalars or apply ++ and -- are folded at compile time; Go
// initialization code never runs in the kernel.
//
// Implementation restriction: entries referencing ordinary package globals must be
// compiled with CompileCollection or CompileObject; CompileFile rejects them. Pointers,
// strings, floating-point globals, dynamic initializers, and control flow or calls
// inside init are rejected.
package loader

import (
	"encoding/binary"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"hash/fnv"
	"math/big"
	"sort"
	"strings"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
)

// GlobalPlanHooks supplies map-descriptor and netip initializer callbacks
// needed during static global freezing without importing sibling packages.
type GlobalPlanHooks struct {
	IsMapDescriptor       func(global *mir.Global, ruraqPackagePath string) bool
	IsMapDescriptorObject func(object *types.Var, pkg *SourcePackage, ruraqPackagePath string) bool
	ResolveNetipInit      func(layout *mir.GlobalLayout, global *mir.Global) (any, error)
	IsBPFArrayGlobal      func(global *mir.Global, ruraqPackagePath string) bool
}

func (h GlobalPlanHooks) isMapDescriptor(global *mir.Global, ruraqPackagePath string) bool {
	return h.IsMapDescriptor != nil && h.IsMapDescriptor(global, ruraqPackagePath)
}

func (h GlobalPlanHooks) isMapDescriptorObject(object *types.Var, pkg *SourcePackage, ruraqPackagePath string) bool {
	return h.IsMapDescriptorObject != nil && h.IsMapDescriptorObject(object, pkg, ruraqPackagePath)
}

func (h GlobalPlanHooks) resolveNetipInit(layout *mir.GlobalLayout, global *mir.Global) (any, error) {
	if h.ResolveNetipInit == nil {
		return nil, diag.Errorf("netip global requires a constant MustParse initializer")
	}
	return h.ResolveNetipInit(layout, global)
}


func (h GlobalPlanHooks) isBPFArrayGlobal(global *mir.Global, ruraqPackagePath string) bool {
	return h.IsBPFArrayGlobal != nil && h.IsBPFArrayGlobal(global, ruraqPackagePath)
}

func unparen(expr ast.Expr) ast.Expr {
	for {
		p, ok := expr.(*ast.ParenExpr)
		if !ok {
			return expr
		}
		expr = p.X
	}
}

func isByteType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && (basic.Kind() == types.Byte || basic.Kind() == types.Uint8)
}

func isSyncAtomicWriteObject(object *types.Func) bool {
	if object == nil || object.Pkg() == nil || object.Pkg().Path() != "sync/atomic" {
		return false
	}
	sig, ok := object.Type().(*types.Signature)
	if !ok {
		return false
	}
	name := object.Name()
	if recv := sig.Recv(); recv != nil {
		typ := types.Unalias(recv.Type())
		if ptr, ok := typ.(*types.Pointer); ok {
			typ = types.Unalias(ptr.Elem())
		}
		named, ok := typ.(*types.Named)
		if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync/atomic" || named.Obj().Name() == "Pointer" {
			return false
		}
		switch name {
		case "Add", "And", "CompareAndSwap", "Or", "Store", "Swap":
			return true
		default:
			return false
		}
	}
	for _, prefix := range []string{"CompareAndSwap", "Add", "And", "Or", "Store", "Swap"} {
		if strings.HasPrefix(name, prefix) {
			switch name[len(prefix):] {
			case "Int32", "Int64", "Uint32", "Uint64", "Uintptr", "Pointer":
				return true
			}
		}
	}
	return false
}

func alignTo(value, alignment int) int {
	if alignment <= 1 {
		return value
	}
	remainder := value % alignment
	if remainder == 0 {
		return value
	}
	return value + (alignment - remainder)
}

type rodataStructPtrInit struct {
	structType   *types.Struct
	scalarFields map[int]constant.Value
	sliceData    map[int][]byte
	sliceLengths map[int]int64
	sliceElems   map[int]types.Type
}


type rodataPtrAlloc struct {
	elemType  types.Type
	data      []byte
	align     int
	structPtr *rodataStructPtrInit
}


type rodataStructValInit struct {
	structType   *types.Struct
	scalarFields map[int]constant.Value
	stringFields map[int]string
	ptrFields    map[int]*rodataPtrAlloc
	nestedFields map[int]*rodataStructValInit
	memFields    map[int][]byte
	memTypes     map[int]types.Type
}


type rodataUniqueHandleInit struct {
	elemType     types.Type
	isNil        bool
	zeroSized    bool
	canonicalKey string
	data         []byte
	align        int
	structVal    *rodataStructValInit
}



type globalInitializer struct {
	global                *mir.Global
	object                *types.Var
	data                  []byte
	size                  int
	align                 int
	zeroSized             bool
	explicitlyInitialized bool
	isSlice               bool
	sliceElemType         types.Type
	sliceLength           int64
	sliceStride           int64
	structPtrInit         *rodataStructPtrInit
	structPtrSliceInit    []*rodataStructPtrInit
	structPtrSliceElem    types.Type
	stringSliceInit       []string
	structValInit         *rodataStructValInit
	uniqueHandleInit      *rodataUniqueHandleInit
	stringMapInit         *mir.RodataStringMapInfo
	embedPlan             *EmbedVarPlan
	embedMutated          bool
	errorSentinelMsg      string
	hasErrorSentinel      bool
	memPtrInit            *rodataPtrAlloc
	hydratedFuncExpr      ast.Expr
	godebugSetting        bool
	foldedOnceFunc        bool
}


// PlanGlobalDataFromModuleIR consumes the compilation module directly. It
// finds other package entry points that may mutate globals from the loaded
// source package, without requiring the caller to project reachable MIR
// functions back to frontend SSA functions.
func PlanGlobalDataFromModuleIR(sources SourcePackageMap, module *mir.Module, packageModified map[*types.Var]bool, ruraqPackagePath string, hooks GlobalPlanHooks) (*mir.GlobalLayout, error) {
	layout := mir.NewGlobalLayout()
	var root *SourcePackage
	for _, source := range sources {
		if source.Root {
			root = source
			break
		}
	}
	if root == nil || root.Types == nil || root.TypesInfo == nil || root.TypesSizes == nil {
		layout.BindModuleGlobals(module)
		for global := range ReferencedPackageGlobalsIR(module) {
			layout.MarkUsed(global)
		}
		if len(layout.UsedIR) != 0 {
			return nil, diag.Errorf("ruraq: package global layout is unavailable")
		}
		return layout, nil
	}

	layout.BindModuleGlobals(module)
	layout.UsedIR = ReferencedPackageGlobalsIR(module)
	for global := range layout.UsedIR {
		layout.MarkUsed(global)
	}
	return PlanGlobalDataIR(layout, module, packageModified, sources, root, ruraqPackagePath, hooks)
}

func PlanGlobalDataIR(layout *mir.GlobalLayout, module *mir.Module, packageModified map[*types.Var]bool, sources SourcePackageMap, root *SourcePackage, ruraqPackagePath string, hooks GlobalPlanHooks) (*mir.GlobalLayout, error) {
	if layout == nil {
		layout = mir.NewGlobalLayout()
	}
	if len(layout.UsedIR) == 0 {
		return layout, nil
	}
	// Include the module being compiled in the mutation scan. The broader
	// package fact covers other entry points; a selected entry can be supplied
	// by a compile plan (for example, a struct_ops callback) without appearing
	// in that discovery set. Its writes still determine the section.
	var functions []*mir.Func
	if module != nil {
		functions = module.Functions
	}
	syncOnceTargets := FindSyncOnceDoTargetsIR(functions, layout.UsedIR)
	nonOnceFunctions := functions
	if len(syncOnceTargets) > 0 {
		onceSet := make(map[*mir.Func]bool, len(syncOnceTargets))
		for _, cb := range syncOnceTargets {
			if cb != nil {
				onceSet[cb] = true
			}
		}
		nonOnceFunctions = make([]*mir.Func, 0, len(functions))
		for _, fn := range functions {
			if !onceSet[fn] {
				nonOnceFunctions = append(nonOnceFunctions, fn)
			}
		}
	}
	modified := ModifiedPackageGlobalsIR(nonOnceFunctions)
	for object, changed := range packageModified {
		if !changed || object == nil {
			continue
		}
		if global := layout.GlobalForObject(object); global != nil {
			modified[global] = true
		}
	}

	embedPlansByPkg := make(map[*types.Package]map[*types.Var]*EmbedVarPlan)
	getPackageEmbeds := func(pkg *types.Package) (map[*types.Var]*EmbedVarPlan, error) {
		if pkg == nil {
			return nil, nil
		}
		if cached, ok := embedPlansByPkg[pkg]; ok {
			return cached, nil
		}
		src := sources[pkg]
		if src == nil {
			embedPlansByPkg[pkg] = nil
			return nil, nil
		}
		parsed, err := parsePackageEmbeds(src)
		if err != nil {
			return nil, err
		}
		embedPlansByPkg[pkg] = parsed
		return parsed, nil
	}

	usedByPackage := make(map[*types.Package]map[*types.Var]bool)
	neededPackages := map[*types.Package]bool{root.Types: true}
	for global := range layout.UsedIR {
		// Zero-sized struct marker globals (e.g. stateless endian markers) consume
		// no runtime storage or .bss map.
		if global.Object != nil && IsZeroSizedStructType(global.Object.Type()) {
			layout.SetAddress(global, mir.GlobalAddress{})
			continue
		}

		object := global.Object
		if object == nil || hooks.isMapDescriptor(global, ruraqPackagePath) || mir.IsChannelType(object.Type()) {
			continue
		}
		if _, isSentinel := SentinelErrorCodeObject(object, ruraqPackagePath); isSentinel && !modified[global] {
			if src := sources[object.Pkg()]; src != nil && src.TypesInfo != nil && src.TypesSizes != nil {
				neededPackages[object.Pkg()] = true
				if usedByPackage[object.Pkg()] == nil {
					usedByPackage[object.Pkg()] = make(map[*types.Var]bool)
				}
				usedByPackage[object.Pkg()][object] = true
			}
			continue
		}
		if mir.IsNetipType(object.Type()) {
			v, err := hooks.resolveNetipInit(layout, global)
			if err != nil {
				return nil, globalSourceErrorIR(sources, global, err.Error())
			}
			layout.NetipValuesIR[global] = v
			layout.SetAddress(global, mir.GlobalAddress{})
			continue
		}
		if mir.IsErrorType(object.Type()) {
			return nil, globalSourceErrorIR(sources, global, fmt.Sprintf("ordinary package variable %s has unsupported global storage type %s", global.Name, object.Type()))
		}
		if isPointerType(object.Type()) {
			if function, instruction := storedBPFArrayElementPointerIR(module, global, ruraqPackagePath, hooks); instruction != nil {
				const message = "BPF array element address cannot escape"
				if function != nil && function.Source != nil && function.Source.Fset != nil {
					return nil, directiveSourceError(function.Source.Fset, instruction.Position, message)
				}
				functionName := "BPF entry point"
				if function != nil && function.RelName != "" {
					functionName = function.RelName
				}
				return nil, diag.Errorf("%s: %s", functionName, message)
			}
		}
		source := sources[object.Pkg()]
		if source == nil || source.TypesInfo == nil || source.TypesSizes == nil {
			if mir.IsScalar(object.Type()) && !modified[global] {
				// Unhydrated immutable scalar global (e.g. purego zero-initialized scalar):
				// zero-initialize in .rodata using root's TypesSizes.
				sz := root.TypesSizes.Sizeof(object.Type())
				al := int(root.TypesSizes.Alignof(object.Type()))
				if sz > 0 && al > 0 && al <= 8 {
					continue
				}
			}
			return nil, globalSourceErrorIR(sources, global, fmt.Sprintf("ordinary package variable %s has no source and SSA metadata for package initialization", global.Name))
		}
		neededPackages[object.Pkg()] = true
		if usedByPackage[object.Pkg()] == nil {
			usedByPackage[object.Pkg()] = make(map[*types.Var]bool)
		}
		usedByPackage[object.Pkg()][object] = true
		pkgEmbeds, err := getPackageEmbeds(object.Pkg())
		if err != nil {
			return nil, err
		}
		ep := pkgEmbeds[object]
		isEmbedCandidate := ep != nil && (ep.Kind == EmbedBytes || !modified[global])
		isROSliceCandidate := isReadOnlySliceGlobalType(object.Type()) && !modified[global] && !rodataSliceElementModifiedIR(nonOnceFunctions, global)
		isROStringSliceCandidate := isReadOnlyStringSliceGlobalType(object.Type()) && !modified[global] && !rodataSliceElementModifiedIR(nonOnceFunctions, global)
		isROStructPtrCandidate := IsReadOnlyStructPointerGlobalType(object.Type()) && !modified[global] && !rodataStructPtrModifiedIR(nonOnceFunctions, global)
		isROStructPtrSliceCandidate := isReadOnlyStructPtrSliceGlobalType(object.Type()) && !modified[global] && !rodataStructPtrSliceModifiedIR(nonOnceFunctions, global)
		isROStructValCandidate := isReadOnlyStructValGlobalType(object.Type()) && !modified[global] && !rodataStructValModifiedIR(nonOnceFunctions, global)
		isROStringMapCandidate := IsReadOnlyStringMapGlobalType(object.Type()) && !modified[global] && !RodataStringMapModifiedIR(nonOnceFunctions, global)
		isROMemPtrCandidate := isReadOnlyMemPtrGlobalType(object.Type()) && !modified[global]
		_, isUniqueHandle := IsUniqueHandleType(object.Type())
		isUniqueHandleCandidate := isUniqueHandle && !modified[global]
		isGodebugCandidate := isGodebugSettingPtrType(object.Type()) && !modified[global]
		isSyncOnceCandidate := IsSyncOnceType(object.Type()) && (syncOnceTargets[global] != nil || !modified[global])
		isOnceFuncCandidate := isSyncOnceFuncType(object.Type()) && !modified[global]
		isHydratedFuncCandidate := isHydratedFuncGlobalType(object.Type()) && !modified[global]
		if !mir.IsMemoryType(object.Type()) && !isEmbedCandidate && !isROSliceCandidate && !isROStringSliceCandidate && !isROStructPtrCandidate && !isROStructPtrSliceCandidate && !isROStructValCandidate && !isROStringMapCandidate && !isROMemPtrCandidate && !isUniqueHandleCandidate && !isGodebugCandidate && !isSyncOnceCandidate && !isOnceFuncCandidate && !isHydratedFuncCandidate {
			message := fmt.Sprintf("ordinary package variable %s has unsupported global storage type %s", global.Name, object.Type())
			if _, pointer := types.Unalias(object.Type()).Underlying().(*types.Pointer); pointer {
				message += "; pointer retention would require unsupported heap allocation"
			}
			return nil, globalSourceErrorIR(sources, global, message)
		}
	}
	var pending []*types.Package
	for pkg := range neededPackages {
		pending = append(pending, pkg)
	}
	visitedPackages := make(map[*types.Package]bool)
	for len(pending) != 0 {
		pkg := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if visitedPackages[pkg] {
			continue
		}
		visitedPackages[pkg] = true
		source := sources[pkg]
		if source == nil {
			continue
		}
		for _, dependency := range packageGlobalInitializationDependencies(source) {
			if !neededPackages[dependency] {
				neededPackages[dependency] = true
			}
			pending = append(pending, dependency)
		}
	}
	orderedPackages := orderedGlobalInitializationPackages(root.Types, neededPackages, sources)
	shared := newInitSharedState(sources)
	initPlans := make(map[*types.Package]*initPlan, len(orderedPackages))
	for _, pkg := range orderedPackages {
		source := sources[pkg]
		if source == nil {
			continue
		}
		var initFilter map[*types.Var]bool
		if pkg != root.Types {
			initFilter = usedByPackage[pkg]
		}
		initPlans[pkg] = planPackageInitializersWithState(source, shared, initFilter)
	}
	// Fold pure lazy sync.Once.Do(initFn) callbacks discovered in the module.
	foldedOnceCallbacks := make(map[*mir.Func]bool)
	for onceGlobal, cbFn := range syncOnceTargets {
		if onceGlobal == nil || onceGlobal.Object == nil || cbFn == nil {
			continue
		}
		pkg := onceGlobal.Object.Pkg()
		plan := initPlans[pkg]
		if plan == nil {
			continue
		}
		if evalPureOnceFuncIR(plan, cbFn, shared) == nil {
			layout.FoldedSyncOnceIR[onceGlobal] = true
			layout.SetAddress(onceGlobal, mir.GlobalAddress{})
			foldedOnceCallbacks[cbFn] = true
		}
	}
	// Also mark any sync.Once folded during package init().
	for _, pkg := range orderedPackages {
		plan := initPlans[pkg]
		if plan == nil {
			continue
		}
		for onceVar := range plan.foldedSyncOnce {
			if g := layout.GlobalForObject(onceVar); g != nil {
				layout.FoldedSyncOnceIR[g] = true
				layout.SetAddress(g, mir.GlobalAddress{})
			}
		}
	}
	// Reject any used sync.Once global that could not be folded (e.g. host-OS init).
	for global := range layout.UsedIR {
		if global == nil || global.Object == nil || !IsSyncOnceType(global.Object.Type()) {
			continue
		}
		if !layout.FoldedSyncOnceIR[global] {
			return nil, globalSourceErrorIR(sources, global, fmt.Sprintf("ordinary package variable %s has unsupported global storage type %s", global.Name, global.Object.Type()))
		}
	}
	// Recompute runtime mutation set excluding folded sync.Once callbacks so
	// tables populated exclusively by folded once-init land in .rodata.
	if len(foldedOnceCallbacks) > 0 {
		filtered := make([]*mir.Func, 0, len(functions))
		for _, fn := range functions {
			if !foldedOnceCallbacks[fn] {
				filtered = append(filtered, fn)
			}
		}
		modified = ModifiedPackageGlobalsIR(filtered)
		for object, changed := range packageModified {
			if !changed || object == nil {
				continue
			}
			if global := layout.GlobalForObject(object); global != nil {
				modified[global] = true
			}
		}
	}
	for _, pkg := range orderedPackages {
		plan := initPlans[pkg]
		if plan == nil {
			continue
		}
		for variable := range usedByPackage[pkg] {
			if reason := plan.unsupported[variable]; reason != "" {
				return nil, globalSourceErrorIR(sources, layout.GlobalForObject(variable), fmt.Sprintf("package variable %s initializer is not reproducible: %s", variable.Name(), reason))
			}
		}
		if plan.unsupportedInit != "" {
			message := fmt.Sprintf("package init function for %s cannot be reproduced before attachment: %s", pkg.Path(), plan.unsupportedInit)
			if source := sources[pkg]; source != nil && plan.unsupportedInitPos.IsValid() {
				return nil, directiveSourceError(source.Fset, plan.unsupportedInitPos, message)
			}
			return nil, globalSourceErrorIR(sources, FirstUsedAnyGlobalIR(layout.UsedIR, ruraqPackagePath, hooks), message)
		}
	}

	var initializers []globalInitializer
	for _, pkg := range orderedPackages {
		if !neededPackages[pkg] {
			continue
		}
		source := sources[pkg]
		if source == nil || source.Types == nil || source.TypesInfo == nil || source.TypesSizes == nil {
			continue
		}
		initPlan := initPlans[pkg]
		pkgEmbeds, err := getPackageEmbeds(pkg)
		if err != nil {
			return nil, err
		}
		for _, name := range source.Types.Scope().Names() {
			object, ok := source.Types.Scope().Lookup(name).(*types.Var)
			if !ok || object.IsField() {
				continue
			}
			irGlobal := layout.GlobalForObject(object)
			if IsZeroSizedStructType(object.Type()) || layout.FoldedSyncOnceIR[irGlobal] {
				continue
			}
			if ep := pkgEmbeds[object]; ep != nil {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				embedMut := ep.Kind == EmbedBytes && (modified[irGlobal] || rodataSliceElementModifiedIR(nonOnceFunctions, irGlobal))
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					embedPlan:             ep,
					embedMutated:          embedMut,
				})
				continue
			}
			if msg, isErrSentinel := initPlan.errorSentinels[object]; isErrSentinel && !modified[irGlobal] {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					errorSentinelMsg:      msg,
					hasErrorSentinel:      true,
				})
				continue
			}
			isROSlice := isReadOnlySliceGlobalType(object.Type()) && !modified[irGlobal] && !rodataSliceElementModifiedIR(nonOnceFunctions, irGlobal)
			isROStringSlice := isReadOnlyStringSliceGlobalType(object.Type()) && !modified[irGlobal] && !rodataSliceElementModifiedIR(nonOnceFunctions, irGlobal)
			isROStructPtr := IsReadOnlyStructPointerGlobalType(object.Type()) && !modified[irGlobal] && !rodataStructPtrModifiedIR(nonOnceFunctions, irGlobal)
			isROStructPtrSlice := isReadOnlyStructPtrSliceGlobalType(object.Type()) && !modified[irGlobal] && !rodataStructPtrSliceModifiedIR(nonOnceFunctions, irGlobal)
			isROStructVal := isReadOnlyStructValGlobalType(object.Type()) && !modified[irGlobal] && !rodataStructValModifiedIR(nonOnceFunctions, irGlobal)
			isROStringMap := IsReadOnlyStringMapGlobalType(object.Type()) && !modified[irGlobal] && !RodataStringMapModifiedIR(nonOnceFunctions, irGlobal)
			isROMemPtr := isReadOnlyMemPtrGlobalType(object.Type()) && !modified[irGlobal]
			uniqueElem, isUniqueHandle := IsUniqueHandleType(object.Type())
			isUniqueHandle = isUniqueHandle && !modified[irGlobal]
			isGodebug := isGodebugSettingPtrType(object.Type()) && !modified[irGlobal]
			isOnceFunc := isSyncOnceFuncType(object.Type()) && !modified[irGlobal]
			isHydratedFunc := isHydratedFuncGlobalType(object.Type()) && !modified[irGlobal] && initPlan.hydratedFuncGlobals[object] != nil
			if hooks.isMapDescriptor(irGlobal, ruraqPackagePath) || (!isROStringMap && hooks.isMapDescriptorObject(object, source, ruraqPackagePath)) || mir.IsChannelType(object.Type()) || mir.IsErrorType(object.Type()) || mir.IsNetipType(object.Type()) || (!mir.IsMemoryType(object.Type()) && !isROSlice && !isROStringSlice && !isROStructPtr && !isROStructPtrSlice && !isROStructVal && !isROStringMap && !isROMemPtr && !isUniqueHandle && !isGodebug && !isOnceFunc && !isHydratedFunc) {
				continue
			}
			if _, isSentinel := SentinelErrorCodeObject(object, ruraqPackagePath); isSentinel && !modified[irGlobal] {
				continue
			}
			if isHydratedFunc {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					hydratedFuncExpr:      initPlan.hydratedFuncGlobals[object],
				})
				continue
			}
			if isROMemPtr {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				pa := initPlan.memPtrs[object]
				if pa == nil {
					reason := initPlan.unsupported[object]
					if reason == "" {
						reason = "pointer global initializer is not a reproducible constant value"
					}
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("package variable %s initializer is not reproducible: %s", name, reason))
				}
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					memPtrInit:            pa,
				})
				continue
			}
			if isGodebug {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				if !initPlan.godebugSettings[object] {
					reason := initPlan.unsupported[object]
					if reason == "" {
						reason = "godebug.Setting initializer is not reproducible"
					}
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("package variable %s initializer is not reproducible: %s", name, reason))
				}
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					godebugSetting:        true,
				})
				continue
			}
			if isOnceFunc {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				if !initPlan.foldedOnceFuncs[object] {
					reason := initPlan.unsupported[object]
					if reason == "" {
						reason = "sync.OnceFunc initializer is not a pure compile-time foldable function"
					}
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("package variable %s initializer is not reproducible: %s", name, reason))
				}
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					foldedOnceFunc:        true,
				})
				continue
			}
			if isUniqueHandle {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				uhInit := initPlan.uniqueHandles[object]
				if uhInit == nil {
					if reason := initPlan.unsupported[object]; reason != "" {
						return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("package variable %s initializer is not reproducible: %s", name, reason))
					}
					uhInit = &rodataUniqueHandleInit{elemType: uniqueElem, isNil: true}
				}
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					uniqueHandleInit:      uhInit,
				})
				continue
			}
			if isROStructVal {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				svInit := initPlan.structVals[object]
				if svInit == nil {
					reason := initPlan.unsupported[object]
					if reason == "" {
						reason = "struct value initializer is not a reproducible constant literal"
					}
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("package variable %s initializer is not reproducible: %s", name, reason))
				}
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					structValInit:         svInit,
				})
				continue
			}
			if isROStructPtrSlice {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				spsInit := initPlan.structPtrSlices[object]
				if len(spsInit) == 0 {
					reason := initPlan.unsupported[object]
					if reason == "" {
						reason = "struct pointer slice initializer is not a non-empty constant composite literal"
					}
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("package variable %s initializer is not reproducible: %s", name, reason))
				}
				slType, _ := types.Unalias(object.Type()).Underlying().(*types.Slice)
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					structPtrSliceInit:    spsInit,
					structPtrSliceElem:    slType.Elem(),
				})
				continue
			}
			if isROStringSlice {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				ssInit := initPlan.stringSlices[object]
				if len(ssInit) == 0 {
					reason := initPlan.unsupported[object]
					if reason == "" {
						reason = "string slice initializer is not a non-empty constant composite literal"
					}
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("package variable %s initializer is not reproducible: %s", name, reason))
				}
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					stringSliceInit:       ssInit,
				})
				continue
			}
			if isROStringMap {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				smInit := initPlan.stringMaps[object]
				if smInit == nil || len(smInit.Entries) == 0 {
					reason := initPlan.unsupported[object]
					if reason == "" {
						reason = "string map initializer is not a reproducible constant map"
					}
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("package variable %s initializer is not reproducible: %s", name, reason))
				}
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					stringMapInit:         smInit,
				})
				continue
			}
			if isROStructPtr {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				spInit := initPlan.structPtrs[object]
				if spInit == nil {
					reason := initPlan.unsupported[object]
					if reason == "" {
						reason = "struct pointer initializer is not a constant composite literal"
					}
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("package variable %s initializer is not reproducible: %s", name, reason))
				}
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					explicitlyInitialized: true,
					structPtrInit:         spInit,
				})
				continue
			}
			if isROSlice {
				if !layout.IsUsed(irGlobal) {
					continue
				}
				initial, explicitlyInitialized := initPlan.values[object]
				sliceLen := initPlan.sliceLengths[object]
				if !explicitlyInitialized || sliceLen <= 0 {
					reason := initPlan.unsupported[object]
					if reason == "" {
						reason = "slice initializer is not a non-empty constant composite literal"
					}
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("package variable %s initializer is not reproducible: %s", name, reason))
				}
				sliceType, ok := types.Unalias(object.Type()).Underlying().(*types.Slice)
				if !ok {
					continue
				}
				elemType := sliceType.Elem()
				stride := source.TypesSizes.Sizeof(elemType)
				alignment := int(source.TypesSizes.Alignof(elemType))
				if stride <= 0 || alignment <= 0 || alignment > 8 {
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("global %s has unsupported slice element size %d or alignment %d", name, stride, alignment))
				}
				initializers = append(initializers, globalInitializer{
					global:                irGlobal,
					object:                object,
					data:                  append([]byte(nil), initial...),
					size:                  len(initial),
					align:                 alignment,
					explicitlyInitialized: true,
					isSlice:               true,
					sliceElemType:         elemType,
					sliceLength:           sliceLen,
					sliceStride:           stride,
				})
				continue
			}
			size := source.TypesSizes.Sizeof(object.Type())
			alignment := int(source.TypesSizes.Alignof(object.Type()))
			zeroSized := size == 0 && mir.IsMemoryType(object.Type())
			if size < 0 || size > int64(^uint(0)>>1) || alignment <= 0 || alignment > 8 || size == 0 && !zeroSized {
				if layout.IsUsed(irGlobal) {
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("global %s has unsupported size %d or alignment %d", name, size, alignment))
				}
				continue
			}
			initial, explicitlyInitialized := initPlan.values[object]
			if !explicitlyInitialized {
				if reason := initPlan.unsupported[object]; reason != "" {
					if layout.IsUsed(irGlobal) {
						return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("package variable %s initializer is not reproducible: %s", name, reason))
					}
					continue
				}
				initial = make([]byte, int(size))
			}
			if len(initial) != int(size) {
				return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("initializer for global %s has size %d; want %d", name, len(initial), size))
			}
			initializers = append(initializers, globalInitializer{
				global:                irGlobal,
				object:                object,
				data:                  append([]byte(nil), initial...),
				size:                  int(size),
				align:                 alignment,
				zeroSized:             zeroSized,
				explicitlyInitialized: explicitlyInitialized,
			})
		}
	}
	for global := range layout.UsedIR {
		if global == nil || global.Object == nil || !mir.IsScalar(global.Object.Type()) || modified[global] {
			continue
		}
		if _, hasLoc := layout.Locations[global]; hasLoc {
			continue
		}
		if source := sources[global.Object.Pkg()]; source != nil && source.TypesInfo != nil && source.TypesSizes != nil {
			continue
		}
		sz := root.TypesSizes.Sizeof(global.Object.Type())
		al := int(root.TypesSizes.Alignof(global.Object.Type()))
		if sz > 0 && al > 0 && al <= 8 {
			initializers = append(initializers, globalInitializer{
				global:                global,
				object:                global.Object,
				data:                  make([]byte, int(sz)),
				size:                  int(sz),
				align:                 al,
				explicitlyInitialized: true,
			})
		}
	}
	sort.Slice(initializers, func(i, j int) bool {
		leftSource := sources[initializers[i].object.Pkg()]
		rightSource := sources[initializers[j].object.Pkg()]
		if leftSource == nil || leftSource.Fset == nil || rightSource == nil || rightSource.Fset == nil {
			if initializers[i].object.Pkg().Path() != initializers[j].object.Pkg().Path() {
				return initializers[i].object.Pkg().Path() < initializers[j].object.Pkg().Path()
			}
			return initializers[i].object.Name() < initializers[j].object.Name()
		}
		left := leftSource.Fset.Position(initializers[i].object.Pos())
		right := rightSource.Fset.Position(initializers[j].object.Pos())
		if left.Filename != right.Filename {
			return left.Filename < right.Filename
		}
		if left.Offset != right.Offset {
			return left.Offset < right.Offset
		}
		return initializers[i].object.Name() < initializers[j].object.Name()
	})

	var rodata, data, bss []byte
	var rodataVariables, dataVariables, bssVariables []obj.DataVariable
	rodataAlign, dataAlign, bssAlign := 1, 1, 1
	rodataDedup := make(map[mir.RodataKey]int64)
	ptrAllocOffsets := make(map[*rodataPtrAlloc]int64)
	uniqueHandleDedup := make(map[string]int64)
	uniqueZeroWordOff := int64(-1)
	for _, item := range initializers {
		if item.embedPlan != nil {
			ep := item.embedPlan
			switch ep.Kind {
			case EmbedString:
				entry := internRodataString(string(ep.Entries[0].Data), &rodata, &rodataAlign, rodataDedup)
				if len(rodata) == 0 {
					rodata = append(rodata, 0)
				}
				layout.RodataStringsIR[item.global] = entry
				layout.SetAddress(item.global, mir.GlobalAddress{
					Section:   ".rodata",
					Offset:    entry.Offset,
					Size:      entry.Length,
					Alignment: 1,
				})
			case EmbedBytes:
				raw := append([]byte(nil), ep.Entries[0].Data...)
				if !item.embedMutated {
					var off int64
					if len(raw) > 0 {
						key := mir.RodataKey{Align: 1, Data: string(raw)}
						var exists bool
						off, exists = rodataDedup[key]
						if !exists {
							off = int64(len(rodata))
							rodata = append(rodata, raw...)
							rodataDedup[key] = off
						}
					} else if len(rodata) == 0 {
						rodata = append(rodata, 0)
					}
					layout.RodataSlicesIR[item.global] = mir.RodataSliceInfo{
						ElemType: types.Typ[types.Byte],
						Length:   int64(len(raw)),
						Stride:   1,
						Align:    1,
						Offset:   off,
						Raw:      raw,
					}
					layout.SetAddress(item.global, mir.GlobalAddress{
						Section:   ".rodata",
						Offset:    off,
						Size:      int64(len(raw)),
						Alignment: 1,
					})
				} else {
					off := int64(len(data))
					if len(raw) > 0 {
						data = append(data, raw...)
					} else {
						data = append(data, 0)
					}
					layout.DataSlicesIR[item.global] = mir.RodataSliceInfo{
						ElemType: types.Typ[types.Byte],
						Length:   int64(len(raw)),
						Stride:   1,
						Align:    1,
						Offset:   off,
						Raw:      raw,
					}
					layout.SetAddress(item.global, mir.GlobalAddress{
						Section:   ".data",
						Offset:    off,
						Size:      int64(len(raw)),
						Alignment: 1,
					})
				}
			case EmbedFS:
				fsInfo := freezeEmbedFS(ep.Entries, &rodata, &rodataAlign, rodataDedup)
				if len(rodata) == 0 {
					rodata = append(rodata, 0)
				}
				layout.RodataEmbedFSIR[item.global] = fsInfo
				layout.SetAddress(item.global, mir.GlobalAddress{
					Section:   ".rodata",
					Offset:    fsInfo.FilesSliceOffset,
					Size:      24,
					Alignment: 8,
				})
			}
			continue
		}
		if item.hasErrorSentinel {
			strEntry := internRodataString(item.errorSentinelMsg, &rodata, &rodataAlign, rodataDedup)
			rodata = append(rodata, make([]byte, alignTo(len(rodata), 8)-len(rodata))...)
			objOff := int64(len(rodata))
			buf := make([]byte, 16)
			binary.LittleEndian.PutUint64(buf[0:8], uint64(strEntry.Offset))
			binary.LittleEndian.PutUint64(buf[8:16], uint64(strEntry.Length))
			rodata = append(rodata, buf...)
			rodataAlign = max(rodataAlign, 8)
			layout.RodataErrorSentinelsIR[item.global] = mir.RodataErrorSentinelInfo{
				Message:   item.errorSentinelMsg,
				StrOffset: strEntry.Offset,
				StrLen:    strEntry.Length,
				ObjOffset: objOff,
			}
			layout.SetAddress(item.global, mir.GlobalAddress{
				Section:   ".rodata",
				Offset:    objOff,
				Size:      16,
				Alignment: 8,
			})
			continue
		}
		if item.hydratedFuncExpr != nil {
			layout.HydratedFuncGlobalsIR[item.global] = item.hydratedFuncExpr
			layout.SetAddress(item.global, mir.GlobalAddress{})
			continue
		}
		if item.memPtrInit != nil {
			pa := item.memPtrInit
			al := max(1, pa.align)
			var off int64
			if len(pa.data) > 0 {
				key := mir.RodataKey{Align: al, Data: string(pa.data)}
				var exists bool
				off, exists = rodataDedup[key]
				if !exists {
					rodata = append(rodata, make([]byte, alignTo(len(rodata), al)-len(rodata))...)
					off = int64(len(rodata))
					rodata = append(rodata, pa.data...)
					rodataAlign = max(rodataAlign, al)
					rodataDedup[key] = off
				}
			} else if len(rodata) == 0 {
				rodata = append(rodata, 0)
			}
			layout.RodataMemPtrsIR[item.global] = mir.RodataMemFieldInfo{
				Type:    pa.elemType,
				Offset: off,
				Size:   int64(len(pa.data)),
				Raw:    pa.data,
			}
			layout.SetAddress(item.global, mir.GlobalAddress{
				Section:   ".rodata",
				Offset:    off,
				Size:      int64(len(pa.data)),
				Alignment: al,
			})
			continue
		}
		if item.godebugSetting {
			layout.SetAddress(item.global, mir.GlobalAddress{})
			continue
		}
		if item.foldedOnceFunc {
			layout.FoldedOnceFuncsIR[item.global] = true
			layout.SetAddress(item.global, mir.GlobalAddress{})
			continue
		}
		if item.stringMapInit != nil {
			sm := *item.stringMapInit
			if mir.IsStringType(sm.ValType) {
				entries := make([]mir.RodataStringMapEntry, len(sm.Entries))
				for i, e := range sm.Entries {
					se := internRodataString(e.StrValue, &rodata, &rodataAlign, rodataDedup)
					e.StrOffset = se.Offset
					entries[i] = e
				}
				sm.Entries = entries
				if len(rodata) == 0 {
					rodata = append(rodata, 0)
				}
			}
			layout.RodataStringMapsIR[item.global] = sm
			layout.SetAddress(item.global, mir.GlobalAddress{})
			continue
		}
		if item.structPtrInit != nil {
			source := sources[item.object.Pkg()]
			info := serializeRodataStructPtrInit(item.structPtrInit, source, &rodata, &rodataAlign, rodataDedup)
			if len(rodata) == 0 {
				rodata = append(rodata, 0)
			}
			layout.RodataStructPtrsIR[item.global] = info
			layout.SetAddress(item.global, mir.GlobalAddress{Section: ".rodata"})
			continue
		}
		if item.structPtrSliceInit != nil {
			source := sources[item.object.Pkg()]
			elems := make([]mir.RodataStructPtrInfo, len(item.structPtrSliceInit))
			for i, sp := range item.structPtrSliceInit {
				elems[i] = serializeRodataStructPtrInit(sp, source, &rodata, &rodataAlign, rodataDedup)
			}
			if len(rodata) == 0 {
				rodata = append(rodata, 0)
			}
			layout.RodataStructPtrSlicesIR[item.global] = mir.RodataStructPtrSliceInfo{
				ElemType: item.structPtrSliceElem,
				Elems:    elems,
			}
			layout.SetAddress(item.global, mir.GlobalAddress{Section: ".rodata"})
			continue
		}
		if item.stringSliceInit != nil {
			entries := make([]mir.RodataStringEntry, len(item.stringSliceInit))
			for i, s := range item.stringSliceInit {
				entries[i] = internRodataString(s, &rodata, &rodataAlign, rodataDedup)
			}
			if len(rodata) == 0 {
				rodata = append(rodata, 0)
			}
			layout.RodataStringSlicesIR[item.global] = mir.RodataStringSliceInfo{
				ElemType: types.Typ[types.String],
				Elems:    entries,
			}
			layout.SetAddress(item.global, mir.GlobalAddress{Section: ".rodata"})
			continue
		}
		if item.structValInit != nil {
			source := sources[item.object.Pkg()]
			info := serializeRodataStructValInit(item.structValInit, source, &rodata, &rodataAlign, rodataDedup, ptrAllocOffsets)
			if len(rodata) == 0 {
				rodata = append(rodata, 0)
			}
			layout.RodataStructValsIR[item.global] = info
			layout.SetAddress(item.global, mir.GlobalAddress{Section: ".rodata"})
			continue
		}
		if item.uniqueHandleInit != nil {
			uh := item.uniqueHandleInit
			if uh.isNil {
				layout.RodataUniqueHandlesIR[item.global] = mir.RodataUniqueHandleInfo{
					ElemType: uh.elemType,
					IsNil:    true,
				}
				layout.SetAddress(item.global, mir.GlobalAddress{})
				continue
			}
			var off int64
			if uh.zeroSized {
				if uniqueZeroWordOff < 0 {
					rodata = append(rodata, make([]byte, alignTo(len(rodata), 8)-len(rodata))...)
					uniqueZeroWordOff = int64(len(rodata))
					rodata = append(rodata, make([]byte, 8)...)
					rodataAlign = max(rodataAlign, 8)
				}
				off = uniqueZeroWordOff
			} else {
				var exists bool
				off, exists = uniqueHandleDedup[uh.canonicalKey]
				if !exists {
					al := max(1, uh.align)
					rodata = append(rodata, make([]byte, alignTo(len(rodata), al)-len(rodata))...)
					off = int64(len(rodata))
					if len(uh.data) > 0 {
						rodata = append(rodata, uh.data...)
					} else {
						rodata = append(rodata, 0)
					}
					rodataAlign = max(rodataAlign, al)
					uniqueHandleDedup[uh.canonicalKey] = off
				}
			}
			var svInfo *mir.RodataStructValInfo
			if uh.structVal != nil {
				source := sources[item.object.Pkg()]
				v := serializeRodataStructValInit(uh.structVal, source, &rodata, &rodataAlign, rodataDedup, ptrAllocOffsets)
				svInfo = &v
			}
			layout.RodataUniqueHandlesIR[item.global] = mir.RodataUniqueHandleInfo{
				ElemType:     uh.elemType,
				IsNil:        false,
				Offset:       off,
				Size:         int64(len(uh.data)),
				CanonicalKey: uh.canonicalKey,
				StructVal:    svInfo,
			}
			layout.SetAddress(item.global, mir.GlobalAddress{Section: ".rodata", Offset: off, Size: int64(len(uh.data)), Alignment: max(1, uh.align)})
			continue
		}
		section := ".bss"
		if !allZero(item.data) {
			section = ".data"
		}
		if item.explicitlyInitialized && !modified[item.global] {
			section = ".rodata"
		}
		var storage *[]byte
		var alignment *int
		var variables *[]obj.DataVariable
		switch section {
		case ".rodata":
			storage, alignment, variables = &rodata, &rodataAlign, &rodataVariables
		case ".data":
			storage, alignment, variables = &data, &dataAlign, &dataVariables
		default:
			storage, alignment, variables = &bss, &bssAlign, &bssVariables
		}
		*storage = append(*storage, make([]byte, alignTo(len(*storage), item.align)-len(*storage))...)
		offset := len(*storage)
		if item.zeroSized {
			// Go permits distinct zero-sized variables to share an address. Give
			// each one a stable byte of backing storage so its address is a valid
			// BPF map-value pointer even though no byte is part of its Go value.
			*storage = append(*storage, 0)
		} else {
			*storage = append(*storage, item.data...)
		}
		*alignment = max(*alignment, item.align)
		source := sources[item.object.Pkg()]
		variableType, err := obj.BTFTypeForGo(item.object.Type(), ruraqPackagePath, source.TypesSizes)
		if err != nil {
			return nil, globalSourceErrorIR(sources, item.global, err.Error())
		}
		*variables = append(*variables, obj.DataVariable{
			Name:     GlobalDataSymbolName(item.object, root.Types.Path()),
			Offset:   uint32(offset),
			Size:     uint32(item.size),
			TypeName: types.TypeString(item.object.Type(), func(pkg *types.Package) string { return pkg.Path() }),
			Type:     variableType,
		})
		if item.isSlice {
			layout.RodataSlicesIR[item.global] = mir.RodataSliceInfo{
				ElemType: item.sliceElemType,
				Length:   item.sliceLength,
				Stride:   item.sliceStride,
				Align:    item.align,
				Offset:   int64(offset),
				Raw:      item.data,
			}
		}
		layout.SetAddress(item.global, mir.GlobalAddress{
			Section:   section,
			Offset:    int64(offset),
			Size:      int64(item.size),
			Alignment: item.align,
		})
	}
	if len(rodata) != 0 {
		layout.Sections = append(layout.Sections, obj.DataSection{
			Name: ".rodata", Data: rodata, Size: uint64(len(rodata)), Align: uint64(rodataAlign), Variables: rodataVariables,
		})
	}
	if len(data) != 0 {
		layout.Sections = append(layout.Sections, obj.DataSection{
			Name: ".data", Data: data, Size: uint64(len(data)), Writable: true, Align: uint64(dataAlign), Variables: dataVariables,
		})
	}
	if len(bss) != 0 {
		layout.Sections = append(layout.Sections, obj.DataSection{
			Name: ".bss", Size: uint64(len(bss)), Writable: true, NoBits: true, Align: uint64(bssAlign), Variables: bssVariables,
		})
	}
	return layout, nil
}

func HasOrdinaryPackageGlobalsIR(module *mir.Module, ruraqPackagePath string, hooks GlobalPlanHooks) bool {
	for global := range ReferencedPackageGlobalsIR(module) {
		if IsOrdinaryPackageGlobalIR(global, ruraqPackagePath, hooks) {
			return true
		}
	}
	return false
}

func IsZeroSizedStructType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	st, ok := types.Unalias(typ).Underlying().(*types.Struct)
	return ok && st.NumFields() == 0
}

func IsOrdinaryPackageGlobalIR(global *mir.Global, ruraqPackagePath string, hooks GlobalPlanHooks) bool {
	if global == nil || global.Object == nil {
		return false
	}
	if IsZeroSizedStructType(global.Object.Type()) {
		return false
	}
	if hooks.isMapDescriptor(global, ruraqPackagePath) || mir.IsChannelType(global.Object.Type()) {
		return false
	}
	if _, sentinel := SentinelErrorCodeObject(global.Object, ruraqPackagePath); sentinel {
		return false
	}
	return true
}

// storedBPFArrayElementPointerIR finds a package-global store that is the
// specific unsupported escape of a BPF array value address. This lets global
// planning report the use-site proof failure before the general unsupported
// pointer-global diagnostic, while leaving unrelated pointer globals rejected
// by the ordinary storage checks below.
func storedBPFArrayElementPointerIR(module *mir.Module, target *mir.Global, packagePath string, hooks GlobalPlanHooks) (*mir.Func, *mir.Inst) {
	if module == nil || target == nil {
		return nil, nil
	}
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			if block == nil {
				continue
			}
			for _, instruction := range block.Instructions {
				if instruction == nil || instruction.Operation != mir.OpStore || len(instruction.Args) < 2 {
					continue
				}
				storedGlobal, _, ok := GlobalOrParameterRootIR(function, instruction.Args[0], make(map[mir.ValueID]bool))
				if !ok || storedGlobal != target {
					continue
				}
				if isBPFArrayElementAddressIR(function, instruction.Args[1], packagePath, hooks, make(map[mir.ValueID]bool)) {
					return function, instruction
				}
			}
		}
	}
	return nil, nil
}

func isBPFArrayElementAddressIR(function *mir.Func, id mir.ValueID, packagePath string, hooks GlobalPlanHooks, visiting map[mir.ValueID]bool) bool {
	if function == nil || id == mir.NoValue || visiting[id] {
		return false
	}
	value := function.Value(id)
	if value == nil || value.Kind != mir.ValInstr || value.Def == nil {
		return false
	}
	visiting[id] = true
	defer delete(visiting, id)
	instruction := value.Def
	switch instruction.Operation {
	case mir.OpIndexAddr:
		if len(instruction.Args) < 2 {
			return false
		}
		if global, _, ok := GlobalOrParameterRootIR(function, instruction.Args[0], make(map[mir.ValueID]bool)); ok && global != nil {
			if hooks.isBPFArrayGlobal(global, packagePath) {
				return true
			}
		}
		return isBPFArrayElementAddressIR(function, instruction.Args[0], packagePath, hooks, visiting)
	case mir.OpFieldAddr, mir.OpChangeType, mir.OpConvert:
		return len(instruction.Args) != 0 && isBPFArrayElementAddressIR(function, instruction.Args[0], packagePath, hooks, visiting)
	case mir.OpPhi:
		if len(instruction.PhiEdges) == 0 {
			return false
		}
		for _, edge := range instruction.PhiEdges {
			if edge.Value == mir.NoValue || !isBPFArrayElementAddressIR(function, edge.Value, packagePath, hooks, visiting) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func GlobalDataSymbolName(variable *types.Var, rootPackagePath string) string {
	if variable.Pkg() == nil || variable.Pkg().Path() == rootPackagePath {
		return variable.Name()
	}
	packageName := strings.NewReplacer("/", "_", ".", "_").Replace(variable.Pkg().Path())
	return packageName + "_" + variable.Name()
}

func ReferencedPackageGlobalsIR(module *mir.Module) map[*mir.Global]bool {
	used := make(map[*mir.Global]bool)
	if module == nil {
		return used
	}
	for _, global := range module.Globals {
		if global != nil {
			used[global] = true
		}
	}
	return used
}

func ModifiedPackageGlobalsIR(functions []*mir.Func) map[*mir.Global]bool {
	modified := make(map[*mir.Global]bool)
	functionSet := make(map[*mir.Func]bool, len(functions))
	writesParameters := make(map[*mir.Func]map[mir.ValueID]bool, len(functions))
	for _, function := range functions {
		functionSet[function] = true
		writesParameters[function] = make(map[mir.ValueID]bool)
	}
	markRoot := func(owner *mir.Func, value mir.ValueID) bool {
		global, parameter, ok := GlobalOrParameterRootIR(owner, value, make(map[mir.ValueID]bool))
		if !ok {
			return false
		}
		if global != nil && !modified[global] {
			modified[global] = true
			return true
		}
		if parameter != mir.NoValue && !writesParameters[owner][parameter] {
			writesParameters[owner][parameter] = true
			return true
		}
		return false
	}
	changed := true
	for changed {
		changed = false
		for _, function := range functions {
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					switch instruction.Operation {
					case mir.OpStore:
						if len(instruction.Args) != 0 && markRoot(function, instruction.Args[0]) {
							changed = true
						}
					case mir.OpCall:
						call := instruction.Call
						if call == nil {
							continue
						}
						object := irCallObject(call)
						if isSyncAtomicWriteObject(object) {
							if len(call.Args) != 0 && markRoot(function, call.Args[0]) {
								changed = true
							}
							continue
						}
						if callee := call.StaticCallee; callee != nil && functionSet[callee] {
							for index, parameter := range callee.Params {
								if index >= len(call.Args) || !writesParameters[callee][parameter] {
									continue
								}
								if markRoot(function, call.Args[index]) {
									changed = true
								}
							}
							continue
						}
						for _, argument := range call.Args {
							value := function.Value(argument)
							if value != nil && isPointerType(value.Type) && markRoot(function, argument) {
								changed = true
							}
						}
					}
				}
			}
		}
	}
	return modified
}

func irCallObject(call *mir.CallCommon) *types.Func {
	if call == nil {
		return nil
	}
	if call.StaticExt != nil {
		return call.StaticExt.Object
	}
	if call.StaticCallee != nil {
		return call.StaticCallee.Object
	}
	return nil
}

func isPointerType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	return ok
}

func GlobalOrParameterRootIR(function *mir.Func, id mir.ValueID, visiting map[mir.ValueID]bool) (*mir.Global, mir.ValueID, bool) {
	if function == nil || id == mir.NoValue || visiting[id] {
		return nil, mir.NoValue, false
	}
	value := function.Value(id)
	if value == nil {
		return nil, mir.NoValue, false
	}
	switch value.Kind {
	case mir.ValGlobal:
		return value.Global, mir.NoValue, value.Global != nil
	case mir.ValParam:
		return nil, id, true
	case mir.ValInstr:
		if value.Def == nil {
			return nil, mir.NoValue, false
		}
		instruction := value.Def
		visiting[id] = true
		defer delete(visiting, id)
		switch instruction.Operation {
		case mir.OpFieldAddr, mir.OpIndexAddr, mir.OpSlice, mir.OpChangeType, mir.OpConvert:
			if len(instruction.Args) != 0 {
				return GlobalOrParameterRootIR(function, instruction.Args[0], visiting)
			}
		case mir.OpUnOp:
			if instruction.Token == token.MUL && len(instruction.Args) != 0 {
				return GlobalOrParameterRootIR(function, instruction.Args[0], visiting)
			}
		case mir.OpPhi:
			var rootGlobal *mir.Global
			var rootParameter mir.ValueID
			found := false
			for _, edge := range instruction.PhiEdges {
				global, parameter, ok := GlobalOrParameterRootIR(function, edge.Value, visiting)
				if !ok {
					continue
				}
				if found && (rootGlobal != global || rootParameter != parameter) {
					return nil, mir.NoValue, false
				}
				rootGlobal, rootParameter, found = global, parameter, true
			}
			return rootGlobal, rootParameter, found
		}
	}
	return nil, mir.NoValue, false
}

func FirstUsedAnyGlobalIR(used map[*mir.Global]bool, ruraqPackagePath string, hooks GlobalPlanHooks) *mir.Global {
	var candidates []*mir.Global
	for global := range used {
		object := global.Object
		if object == nil || object.Pkg() == nil || mir.IsChannelType(object.Type()) || hooks.isMapDescriptor(global, ruraqPackagePath) {
			continue
		}
		candidates = append(candidates, global)
	}
	sort.Slice(candidates, func(i, j int) bool {
		left, right := candidates[i].Object, candidates[j].Object
		if left.Pkg().Path() != right.Pkg().Path() {
			return left.Pkg().Path() < right.Pkg().Path()
		}
		if left.Pos() != right.Pos() {
			return left.Pos() < right.Pos()
		}
		return left.Name() < right.Name()
	})
	if len(candidates) == 0 {
		return nil
	}
	return candidates[0]
}

func SentinelErrorCodeObject(object *types.Var, ruraqPackagePath string) (uint64, bool) {
	if object == nil || object.Pkg() == nil {
		return 0, false
	}
	switch {
	case object.Pkg().Path() == ruraqPackagePath && object.Name() == "ErrEmpty":
		return mir.BPFSentinelErrEmpty, true
	case object.Pkg().Path() == ruraqPackagePath && object.Name() == "ErrUnavailable":
		return mir.BPFSentinelErrUnavailable, true
	case object.Pkg().Path() == "io" && object.Name() == "ErrShortWrite":
		return mir.BPFSentinelErrShortWrite, true
	case object.Pkg().Path() == "io" && object.Name() == "EOF":
		return mir.BPFSentinelErrEOF, true
	default:
		if !mir.IsErrorType(object.Type()) {
			return 0, false
		}
		h := fnv.New32a()
		_, _ = h.Write([]byte(object.Pkg().Path()))
		_, _ = h.Write([]byte{'.'})
		_, _ = h.Write([]byte(object.Name()))
		id := h.Sum32()
		if id < 100 {
			id += 100
		}
		return mir.BPFErrorTagSentinel | uint64(id), true
	}
}

func isReadOnlySliceGlobalType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	slice, ok := types.Unalias(typ).Underlying().(*types.Slice)
	if !ok {
		return false
	}
	return mir.IsMemoryType(slice.Elem())
}

func isReadOnlyStringSliceGlobalType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	slice, ok := types.Unalias(typ).Underlying().(*types.Slice)
	if !ok {
		return false
	}
	return mir.IsStringType(slice.Elem())
}

func isReadOnlyStructPtrSliceGlobalType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	slice, ok := types.Unalias(typ).Underlying().(*types.Slice)
	if !ok {
		return false
	}
	return IsReadOnlyStructPointerGlobalType(slice.Elem())
}

func IsUniqueHandleType(typ types.Type) (types.Type, bool) {
	if typ == nil {
		return nil, false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return nil, false
	}
	if named.Obj().Pkg().Path() != "unique" || named.Obj().Name() != "Handle" {
		return nil, false
	}
	if ta := named.TypeArgs(); ta != nil && ta.Len() == 1 {
		return ta.At(0), true
	}
	if st, ok := named.Underlying().(*types.Struct); ok && st.NumFields() == 1 {
		if ptr, ok := types.Unalias(st.Field(0).Type()).Underlying().(*types.Pointer); ok {
			return ptr.Elem(), true
		}
	}
	return nil, false
}

func IsSyncOnceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "sync" && named.Obj().Name() == "Once"
}

func isGodebugSettingPtrType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	ptr, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "internal/godebug" && named.Obj().Name() == "Setting"
}

func isZeroSizedArrayType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	arr, ok := types.Unalias(typ).Underlying().(*types.Array)
	return ok && arr.Len() == 0
}


func isReadOnlyMemPtrGlobalType(typ types.Type) bool {
	if typ == nil || isGodebugSettingPtrType(typ) || IsReadOnlyStructPointerGlobalType(typ) {
		return false
	}
	ptr, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	return mir.IsMemoryType(ptr.Elem())
}

func isHydratedFuncGlobalType(typ types.Type) bool {
	if typ == nil || isSyncOnceFuncType(typ) {
		return false
	}
	sig, ok := types.Unalias(typ).Underlying().(*types.Signature)
	return ok && sig.Recv() == nil
}

func isSyncOnceFuncType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	sig, ok := types.Unalias(typ).Underlying().(*types.Signature)
	return ok && sig.Recv() == nil && sig.Params().Len() == 0 && sig.Results().Len() == 0
}

func isReadOnlyStructValGlobalType(typ types.Type) bool {
	if typ == nil || mir.IsMemoryType(typ) || mir.IsNetipType(typ) || IsSyncOnceType(typ) {
		return false
	}
	if _, ok := IsUniqueHandleType(typ); ok {
		return false
	}
	return isReadOnlyStructValTypeSeen(typ, make(map[types.Type]bool))
}

func isReadOnlyStructValTypeSeen(typ types.Type, seen map[types.Type]bool) bool {
	if typ == nil {
		return false
	}
	u := types.Unalias(typ)
	if seen[u] {
		return false
	}
	st, ok := u.Underlying().(*types.Struct)
	if !ok || st.NumFields() == 0 {
		return false
	}
	seen[u] = true
	defer delete(seen, u)
	hasNonMem := false
	for i := 0; i < st.NumFields(); i++ {
		ft := st.Field(i).Type()
		if isZeroSizedArrayType(ft) || IsZeroSizedStructType(ft) {
			if !mir.IsMemoryType(ft) {
				hasNonMem = true
			}
			continue
		}
		if mir.IsMemoryType(ft) {
			continue
		}
		if mir.IsStringType(ft) {
			hasNonMem = true
			continue
		}
		if _, isPtr := types.Unalias(ft).Underlying().(*types.Pointer); isPtr {
			hasNonMem = true
			continue
		}
		if isReadOnlyStructValTypeSeen(ft, seen) {
			hasNonMem = true
			continue
		}
		return false
	}
	return hasNonMem
}

func serializeRodataStructPtrInit(sp *rodataStructPtrInit, source *SourcePackage, rodata *[]byte, rodataAlign *int, rodataDedup map[mir.RodataKey]int64) mir.RodataStructPtrInfo {
	info := mir.RodataStructPtrInfo{
		StructType:   sp.structType,
		ScalarFields: sp.scalarFields,
		SliceFields:  make(map[int]mir.RodataSliceInfo, len(sp.sliceElems)),
	}
	for fieldIdx, elemType := range sp.sliceElems {
		stride := source.TypesSizes.Sizeof(elemType)
		alignment := int(source.TypesSizes.Alignof(elemType))
		length := sp.sliceLengths[fieldIdx]
		raw := sp.sliceData[fieldIdx]
		if length <= 0 || len(raw) == 0 {
			info.SliceFields[fieldIdx] = mir.RodataSliceInfo{
				ElemType: elemType,
				Length:   0,
				Stride:   stride,
				Align:    max(1, alignment),
				Offset:   0,
			}
			continue
		}
		key := mir.RodataKey{Align: alignment, Data: string(raw)}
		off, exists := rodataDedup[key]
		if !exists {
			*rodata = append(*rodata, make([]byte, alignTo(len(*rodata), alignment)-len(*rodata))...)
			off = int64(len(*rodata))
			*rodata = append(*rodata, raw...)
			*rodataAlign = max(*rodataAlign, alignment)
			rodataDedup[key] = off
		}
		info.SliceFields[fieldIdx] = mir.RodataSliceInfo{
			ElemType: elemType,
			Length:   length,
			Stride:   stride,
			Align:    alignment,
			Offset:   off,
			Raw:      raw,
		}
	}
	return info
}

func internRodataString(s string, rodata *[]byte, rodataAlign *int, rodataDedup map[mir.RodataKey]int64) mir.RodataStringEntry {
	if len(s) == 0 {
		return mir.RodataStringEntry{Value: "", Offset: 0, Length: 0}
	}
	key := mir.RodataKey{Align: 1, Data: s}
	off, exists := rodataDedup[key]
	if !exists {
		off = int64(len(*rodata))
		*rodata = append(*rodata, s...)
		*rodataAlign = max(*rodataAlign, 1)
		rodataDedup[key] = off
	}
	return mir.RodataStringEntry{Value: s, Offset: off, Length: int64(len(s))}
}

func serializeRodataStructValInit(sv *rodataStructValInit, source *SourcePackage, rodata *[]byte, rodataAlign *int, rodataDedup map[mir.RodataKey]int64, ptrAllocOffsets map[*rodataPtrAlloc]int64) mir.RodataStructValInfo {
	info := mir.RodataStructValInfo{
		StructType:   sv.structType,
		ScalarFields: sv.scalarFields,
		StringFields: make(map[int]mir.RodataStringEntry, len(sv.stringFields)),
		PtrFields:    make(map[int]mir.RodataStructPtrFieldInfo, len(sv.ptrFields)),
		NestedFields: make(map[int]mir.RodataStructValInfo, len(sv.nestedFields)),
		MemFields:    make(map[int]mir.RodataMemFieldInfo, len(sv.memFields)),
	}
	for idx, s := range sv.stringFields {
		info.StringFields[idx] = internRodataString(s, rodata, rodataAlign, rodataDedup)
	}
	for idx, pa := range sv.ptrFields {
		if pa == nil {
			ft := sv.structType.Field(idx).Type()
			var elem types.Type
			if p, ok := types.Unalias(ft).Underlying().(*types.Pointer); ok {
				elem = p.Elem()
			}
			info.PtrFields[idx] = mir.RodataStructPtrFieldInfo{ElemType: elem, IsNil: true}
			continue
		}
		// Preserve Go pointer identity: each distinct *rodataPtrAlloc receives a
		// distinct, canonical .rodata offset without content deduplication.
		off, exists := ptrAllocOffsets[pa]
		if !exists {
			al := max(1, pa.align)
			*rodata = append(*rodata, make([]byte, alignTo(len(*rodata), al)-len(*rodata))...)
			off = int64(len(*rodata))
			if len(pa.data) > 0 {
				*rodata = append(*rodata, pa.data...)
			} else {
				*rodata = append(*rodata, 0)
			}
			*rodataAlign = max(*rodataAlign, al)
			ptrAllocOffsets[pa] = off
		}
		var spInfo *mir.RodataStructPtrInfo
		if pa.structPtr != nil {
			v := serializeRodataStructPtrInit(pa.structPtr, source, rodata, rodataAlign, rodataDedup)
			spInfo = &v
		}
		info.PtrFields[idx] = mir.RodataStructPtrFieldInfo{
			ElemType:  pa.elemType,
			IsNil:     false,
			Offset:    off,
			Size:      int64(len(pa.data)),
			StructPtr: spInfo,
		}
	}
	for idx, raw := range sv.memFields {
		ft := sv.memTypes[idx]
		al := 1
		if source != nil && source.TypesSizes != nil && ft != nil {
			if a := int(source.TypesSizes.Alignof(ft)); a > 0 && a <= 8 {
				al = a
			}
		}
		key := mir.RodataKey{Align: al, Data: string(raw)}
		off, exists := rodataDedup[key]
		if !exists && len(raw) > 0 {
			*rodata = append(*rodata, make([]byte, alignTo(len(*rodata), al)-len(*rodata))...)
			off = int64(len(*rodata))
			*rodata = append(*rodata, raw...)
			*rodataAlign = max(*rodataAlign, al)
			rodataDedup[key] = off
		}
		info.MemFields[idx] = mir.RodataMemFieldInfo{
			Type:    ft,
			Offset: off,
			Size:   int64(len(raw)),
			Raw:    raw,
		}
	}
	for idx, nested := range sv.nestedFields {
		info.NestedFields[idx] = serializeRodataStructValInit(nested, source, rodata, rodataAlign, rodataDedup, ptrAllocOffsets)
	}
	return info
}

func IsReadOnlyStringMapGlobalType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	m, ok := types.Unalias(typ).Underlying().(*types.Map)
	if !ok {
		return false
	}
	return mir.IsStringType(m.Key()) && (mir.IsScalar(m.Elem()) || mir.IsStringType(m.Elem()))
}

func RodataStringMapModifiedIR(functions []*mir.Func, target *mir.Global) bool {
	if target == nil {
		return false
	}
	for _, fn := range functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpUnOp || inst.Token != token.MUL || len(inst.Args) != 1 {
					continue
				}
				op := fn.Value(inst.Args[0])
				if op == nil || op.Kind != mir.ValGlobal || op.Global != target {
					continue
				}
				v := fn.Value(inst.ID)
				if v == nil {
					continue
				}
				for _, u := range v.Users {
					if u == nil {
						continue
					}
					if u.Operation == mir.OpLookup && len(u.Args) >= 1 && u.Args[0] == inst.ID {
						continue
					}
					if u.Operation == mir.OpCall && u.Call != nil && u.Call.Builtin == "len" {
						continue
					}
					return true
				}
			}
		}
	}
	return false
}

func IsReadOnlyStructPointerGlobalType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	ptr, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct)
	if !ok || st.NumFields() == 0 {
		return false
	}
	hasSlice := false
	for i := 0; i < st.NumFields(); i++ {
		ft := st.Field(i).Type()
		if isZeroSizedArrayType(ft) || IsZeroSizedStructType(ft) {
			continue
		}
		if mir.IsScalar(ft) {
			continue
		}
		if isReadOnlySliceGlobalType(ft) {
			hasSlice = true
			continue
		}
		return false
	}
	return hasSlice
}

type rodataParamKey struct {
	fn *mir.Func
	id mir.ValueID
}

func rodataStructPtrValueModifiedIR(fn *mir.Func, id mir.ValueID, seen map[rodataParamKey]bool) bool {
	if fn == nil || id == mir.NoValue {
		return false
	}
	key := rodataParamKey{fn: fn, id: id}
	if seen[key] {
		return false
	}
	seen[key] = true
	v := fn.Value(id)
	if v == nil {
		return false
	}
	for _, u := range v.Users {
		if u == nil {
			continue
		}
		switch u.Operation {
		case mir.OpFieldAddr:
			fv := fn.Value(u.ID)
			if fv == nil {
				continue
			}
			for _, fu := range fv.Users {
				if fu == nil {
					continue
				}
				if fu.Operation == mir.OpUnOp && fu.Token == token.MUL && len(fu.Args) == 1 && fu.Args[0] == u.ID {
					continue
				}
				return true
			}
		case mir.OpBinOp:
			if u.Token == token.EQL || u.Token == token.NEQ {
				continue
			}
			return true
		case mir.OpPhi:
			if rodataStructPtrValueModifiedIR(fn, u.ID, seen) {
				return true
			}
		case mir.OpCall:
			if u.Call != nil && u.Call.StaticCallee != nil && !u.Call.IsInvoke {
				callee := u.Call.StaticCallee
				for i, argID := range u.Call.Args {
					if argID == id {
						if i >= len(callee.Params) || rodataStructPtrValueModifiedIR(callee, callee.Params[i], seen) {
							return true
						}
					}
				}
				continue
			}
			return true
		default:
			return true
		}
	}
	return false
}

func rodataStructPtrModifiedIR(functions []*mir.Func, target *mir.Global) bool {
	if target == nil {
		return false
	}
	seen := make(map[rodataParamKey]bool)
	for _, fn := range functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpUnOp || inst.Token != token.MUL || len(inst.Args) != 1 {
					continue
				}
				op := fn.Value(inst.Args[0])
				if op == nil || op.Kind != mir.ValGlobal || op.Global != target {
					continue
				}
				if rodataStructPtrValueModifiedIR(fn, inst.ID, seen) {
					return true
				}
			}
		}
	}
	return false
}

func rodataStructPtrSliceModifiedIR(functions []*mir.Func, target *mir.Global) bool {
	if target == nil {
		return false
	}
	seen := make(map[rodataParamKey]bool)
	ptrSeen := make(map[rodataParamKey]bool)
	var sliceMod func(fn *mir.Func, id mir.ValueID) bool
	sliceMod = func(fn *mir.Func, id mir.ValueID) bool {
		if fn == nil || id == mir.NoValue {
			return false
		}
		key := rodataParamKey{fn: fn, id: id}
		if seen[key] {
			return false
		}
		seen[key] = true
		v := fn.Value(id)
		if v == nil {
			return false
		}
		for _, u := range v.Users {
			if u == nil {
				continue
			}
			switch u.Operation {
			case mir.OpCall:
				if u.Call == nil {
					return true
				}
				if u.Call.Builtin == "len" || u.Call.Builtin == "cap" {
					continue
				}
				if u.Call.StaticCallee != nil && !u.Call.IsInvoke {
					callee := u.Call.StaticCallee
					for i, argID := range u.Call.Args {
						if argID == id {
							if i >= len(callee.Params) || sliceMod(callee, callee.Params[i]) {
								return true
							}
						}
					}
					continue
				}
				return true
			case mir.OpSlice:
				if len(u.Args) >= 1 && u.Args[0] == id {
					if sliceMod(fn, u.ID) {
						return true
					}
					continue
				}
				return true
			case mir.OpPhi:
				if sliceMod(fn, u.ID) {
					return true
				}
			case mir.OpIndexAddr:
				if len(u.Args) != 2 || u.Args[0] != id {
					return true
				}
				av := fn.Value(u.ID)
				if av == nil {
					continue
				}
				for _, au := range av.Users {
					if au == nil {
						continue
					}
					if au.Operation == mir.OpUnOp && au.Token == token.MUL && len(au.Args) == 1 && au.Args[0] == u.ID {
						if rodataStructPtrValueModifiedIR(fn, au.ID, ptrSeen) {
							return true
						}
						continue
					}
					return true
				}
			default:
				return true
			}
		}
		return false
	}
	for _, fn := range functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst != nil && inst.Operation == mir.OpUnOp && inst.Token == token.MUL && len(inst.Args) == 1 {
					if op := fn.Value(inst.Args[0]); op != nil && op.Kind == mir.ValGlobal && op.Global == target {
						if sliceMod(fn, inst.ID) {
							return true
						}
					}
				}
			}
		}
	}
	return false
}

func rodataStructValModifiedIR(functions []*mir.Func, target *mir.Global) bool {
	if target == nil {
		return false
	}
	for _, fn := range functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpFieldAddr || len(inst.Args) != 1 {
					continue
				}
				op := fn.Value(inst.Args[0])
				if op == nil || op.Kind != mir.ValGlobal || op.Global != target {
					continue
				}
				fv := fn.Value(inst.ID)
				if fv == nil {
					continue
				}
				for _, fu := range fv.Users {
					if fu == nil {
						continue
					}
					if fu.Operation == mir.OpUnOp && fu.Token == token.MUL && len(fu.Args) == 1 && fu.Args[0] == inst.ID {
						if isPointerType(fu.Type) && addrHasWriteUserIR(functions, fn, fu.ID, make(map[mir.ValueID]bool)) {
							return true
						}
						continue
					}
					return true
				}
			}
		}
	}
	return false
}

// FindSyncOnceDoTargetsIR finds sync.Once package globals whose every use in
// the module is a (*sync.Once).Do(fn) call with a single static callback fn.
func FindSyncOnceDoTargetsIR(functions []*mir.Func, used map[*mir.Global]bool) map[*mir.Global]*mir.Func {
	targets := make(map[*mir.Global]*mir.Func)
	invalid := make(map[*mir.Global]bool)
	for _, fn := range functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil {
					continue
				}
				for _, argID := range inst.Args {
					v := fn.Value(argID)
					if v == nil || v.Kind != mir.ValGlobal || v.Global == nil || !used[v.Global] {
						continue
					}
					if v.Global.Object == nil || !IsSyncOnceType(v.Global.Object.Type()) {
						continue
					}
					if inst.Operation != mir.OpCall || inst.Call == nil || len(inst.Call.Args) != 2 || inst.Call.Args[0] != argID {
						invalid[v.Global] = true
						continue
					}
					obj := irCallObject(inst.Call)
					if obj == nil || obj.Pkg() == nil || obj.Pkg().Path() != "sync" || obj.Name() != "Do" {
						invalid[v.Global] = true
						continue
					}
					cb := resolveStaticFuncValueIR(fn, inst.Call.Args[1])
					if cb == nil {
						invalid[v.Global] = true
						continue
					}
					if prev, exists := targets[v.Global]; exists && prev != cb {
						invalid[v.Global] = true
						continue
					}
					targets[v.Global] = cb
				}
			}
		}
	}
	for g := range invalid {
		delete(targets, g)
	}
	return targets
}

func resolveStaticFuncValueIR(fn *mir.Func, id mir.ValueID) *mir.Func {
	if fn == nil || id == mir.NoValue {
		return nil
	}
	v := fn.Value(id)
	if v == nil {
		return nil
	}
	if v.Kind == mir.ValFunc && v.Callee != nil {
		return v.Callee
	}
	if v.Def != nil && v.Def.Operation == mir.OpMakeClosure && len(v.Def.Args) == 1 {
		if fv := fn.Value(v.Def.Args[0]); fv != nil && fv.Kind == mir.ValFunc && fv.Callee != nil {
			return fv.Callee
		}
	}
	return nil
}

// rodataSliceElementModifiedIR reports whether any reachable function writes
// through an element address of global's slice or passes it to a call that may
// mutate it (recursively following static callees).
func rodataSliceElementModifiedIR(functions []*mir.Func, target *mir.Global) bool {
	if target == nil {
		return false
	}
	type paramKey struct {
		fn *mir.Func
		id mir.ValueID
	}
	seen := make(map[paramKey]bool)
	var sliceValueModified func(fn *mir.Func, id mir.ValueID) bool
	sliceValueModified = func(fn *mir.Func, id mir.ValueID) bool {
		if fn == nil || id == mir.NoValue {
			return false
		}
		key := paramKey{fn: fn, id: id}
		if seen[key] {
			return false
		}
		seen[key] = true
		v := fn.Value(id)
		if v == nil {
			return false
		}
		for _, u := range v.Users {
			if u == nil {
				continue
			}
			switch u.Operation {
			case mir.OpCall:
				if u.Call == nil {
					return true
				}
				if u.Call.Builtin == "len" || u.Call.Builtin == "cap" {
					continue
				}
				if u.Call.Builtin == "copy" && len(u.Call.Args) == 2 && u.Call.Args[1] == id && u.Call.Args[0] != id {
					continue
				}
				if u.Call.StaticCallee != nil && !u.Call.IsInvoke {
					callee := u.Call.StaticCallee
					for i, argID := range u.Call.Args {
						if argID == id {
							if i >= len(callee.Params) || sliceValueModified(callee, callee.Params[i]) {
								return true
							}
						}
					}
					continue
				}
				return true
			case mir.OpConvert:
				if mir.IsStringType(u.Type) && len(u.Args) == 1 && u.Args[0] == id {
					continue
				}
				return true
			case mir.OpIndex:
				if len(u.Args) == 2 && u.Args[0] == id {
					continue
				}
				return true
			case mir.OpSlice:
				if len(u.Args) >= 1 && u.Args[0] == id {
					if sliceValueModified(fn, u.ID) {
						return true
					}
					continue
				}
				return true
			case mir.OpPhi:
				if sliceValueModified(fn, u.ID) {
					return true
				}
			case mir.OpReturn:
				retIdx := -1
				for i, a := range u.Args {
					if a == id {
						retIdx = i
						break
					}
				}
				if retIdx < 0 {
					return true
				}
				for _, caller := range functions {
					if caller == nil {
						continue
					}
					for _, blk := range caller.Blocks {
						if blk == nil {
							continue
						}
						for _, inst := range blk.Instructions {
							if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil {
								continue
							}
							matchesCallee := inst.Call.StaticCallee == fn
							for _, st := range inst.Call.StaticTargets {
								if st == fn {
									matchesCallee = true
									break
								}
							}
							if !matchesCallee {
								continue
							}
							if len(u.Args) == 1 {
								if sliceValueModified(caller, inst.ID) {
									return true
								}
								continue
							}
							callVal := caller.Value(inst.ID)
							if callVal == nil {
								continue
							}
							for _, cu := range callVal.Users {
								if cu != nil && cu.Operation == mir.OpExtract && cu.FieldIdx == retIdx {
									if sliceValueModified(caller, cu.ID) {
										return true
									}
								}
							}
						}
					}
				}
			case mir.OpIndexAddr:
				if len(u.Args) != 2 || u.Args[0] != id {
					return true
				}
				if addrHasWriteUserIR(functions, fn, u.ID, make(map[mir.ValueID]bool)) {
					return true
				}
			default:
				return true
			}
		}
		return false
	}
	for _, fn := range functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst != nil && inst.Operation == mir.OpUnOp && inst.Token == token.MUL && len(inst.Args) == 1 {
					if op := fn.Value(inst.Args[0]); op != nil && op.Kind == mir.ValGlobal && op.Global == target {
						if sliceValueModified(fn, inst.ID) {
							return true
						}
					}
				}
			}
		}
	}
	return false
}

func addrHasWriteUserIR(functions []*mir.Func, fn *mir.Func, addrID mir.ValueID, seen map[mir.ValueID]bool) bool {
	if addrID == mir.NoValue || seen[addrID] {
		return false
	}
	seen[addrID] = true
	v := fn.Value(addrID)
	if v == nil {
		return false
	}
	for _, u := range v.Users {
		if u == nil {
			continue
		}
		switch u.Operation {
		case mir.OpUnOp:
			if u.Token == token.MUL && len(u.Args) == 1 && u.Args[0] == addrID {
				continue
			}
			return true
		case mir.OpFieldAddr, mir.OpIndexAddr:
			if len(u.Args) >= 1 && u.Args[0] == addrID {
				if addrHasWriteUserIR(functions, fn, u.ID, seen) {
					return true
				}
				continue
			}
			return true
		case mir.OpBinOp:
			if u.Token == token.EQL || u.Token == token.NEQ {
				continue
			}
			return true
		case mir.OpCall:
			if u.Call != nil && u.Call.StaticCallee != nil && !u.Call.IsInvoke {
				callee := u.Call.StaticCallee
				for i, argID := range u.Call.Args {
					if argID == addrID {
						if i >= len(callee.Params) || addrHasWriteUserIR(functions, callee, callee.Params[i], make(map[mir.ValueID]bool)) {
							return true
						}
					}
				}
				continue
			}
			return true
		case mir.OpPhi:
			if addrHasWriteUserIR(functions, fn, u.ID, seen) {
				return true
			}
		case mir.OpReturn:
			retIdx := -1
			for i, a := range u.Args {
				if a == addrID {
					retIdx = i
					break
				}
			}
			if retIdx < 0 {
				return true
			}
			for _, caller := range functions {
				if caller == nil {
					continue
				}
				for _, blk := range caller.Blocks {
					if blk == nil {
						continue
					}
					for _, inst := range blk.Instructions {
						if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil {
							continue
						}
						matchesCallee := inst.Call.StaticCallee == fn
						for _, st := range inst.Call.StaticTargets {
							if st == fn {
								matchesCallee = true
								break
							}
						}
						if !matchesCallee {
							continue
						}
						if len(u.Args) == 1 {
							if addrHasWriteUserIR(functions, caller, inst.ID, make(map[mir.ValueID]bool)) {
								return true
							}
							continue
						}
						callVal := caller.Value(inst.ID)
						if callVal == nil {
							continue
						}
						for _, cu := range callVal.Users {
							if cu != nil && cu.Operation == mir.OpExtract && cu.FieldIdx == retIdx {
								if addrHasWriteUserIR(functions, caller, cu.ID, make(map[mir.ValueID]bool)) {
									return true
								}
							}
						}
					}
				}
			}
		default:
			return true
		}
	}
	return false
}

func orderedGlobalInitializationPackages(root *types.Package, needed map[*types.Package]bool, sources SourcePackageMap) []*types.Package {
	packages := make([]*types.Package, 0, len(needed))
	for pkg := range needed {
		packages = append(packages, pkg)
	}
	sort.Slice(packages, func(i, j int) bool { return packages[i].Path() < packages[j].Path() })
	if root != nil {
		for index, pkg := range packages {
			if pkg == root {
				packages[0], packages[index] = packages[index], packages[0]
				break
			}
		}
	}

	state := make(map[*types.Package]uint8, len(packages))
	ordered := make([]*types.Package, 0, len(packages))
	var visit func(*types.Package)
	visit = func(pkg *types.Package) {
		if pkg == nil || !needed[pkg] || state[pkg] != 0 {
			return
		}
		state[pkg] = 1
		if source := sources[pkg]; source != nil {
			for _, dependency := range packageGlobalInitializationDependencies(source) {
				visit(dependency)
			}
		}
		state[pkg] = 2
		ordered = append(ordered, pkg)
	}
	for _, pkg := range packages {
		visit(pkg)
	}
	return ordered
}

func globalSourceErrorIR(sources SourcePackageMap, global *mir.Global, message string) error {
	formatted := diag.Errorf("%s", message)
	if global == nil || global.Object == nil {
		return formatted
	}
	if source := sources[global.Object.Pkg()]; source != nil {
		return wrapDirectiveSourceError(source.Fset, global.Pos, formatted)
	}
	return formatted
}


func allZero(data []byte) bool {
	for _, value := range data {
		if value != 0 {
			return false
		}
	}
	return true
}


type initSharedState struct {
	sources         SourcePackageMap
	constants       map[*types.Var]constant.Value
	sliceValues     map[*types.Var][]byte
	sliceLengths    map[*types.Var]int64
	structPtrs      map[*types.Var]*rodataStructPtrInit
	structPtrSlices map[*types.Var][]*rodataStructPtrInit
	stringSlices    map[*types.Var][]string
	structVals      map[*types.Var]*rodataStructValInit
	ptrAllocs       map[*types.Var]*rodataPtrAlloc
	uniqueHandles   map[*types.Var]*rodataUniqueHandleInit
}

func newInitSharedState(sources SourcePackageMap) *initSharedState {
	return &initSharedState{
		sources:         sources,
		constants:       make(map[*types.Var]constant.Value),
		sliceValues:     make(map[*types.Var][]byte),
		sliceLengths:    make(map[*types.Var]int64),
		structPtrs:      make(map[*types.Var]*rodataStructPtrInit),
		structPtrSlices: make(map[*types.Var][]*rodataStructPtrInit),
		stringSlices:    make(map[*types.Var][]string),
		structVals:      make(map[*types.Var]*rodataStructValInit),
		ptrAllocs:       make(map[*types.Var]*rodataPtrAlloc),
		uniqueHandles:   make(map[*types.Var]*rodataUniqueHandleInit),
	}
}

// initPlan records package variables whose initial values can be reproduced
// from Go's typed syntax without running user code.
type initPlan struct {
	shared              *initSharedState
	values              map[*types.Var][]byte
	sliceLengths        map[*types.Var]int64
	structPtrs          map[*types.Var]*rodataStructPtrInit
	structPtrSlices     map[*types.Var][]*rodataStructPtrInit
	stringSlices        map[*types.Var][]string
	structVals          map[*types.Var]*rodataStructValInit
	ptrAllocs           map[*types.Var]*rodataPtrAlloc
	memPtrs             map[*types.Var]*rodataPtrAlloc
	uniqueHandles       map[*types.Var]*rodataUniqueHandleInit
	stringMaps          map[*types.Var]*mir.RodataStringMapInfo
	stringArrays        map[*types.Var][]string
	errorSentinels      map[*types.Var]string
	hydratedFuncGlobals map[*types.Var]ast.Expr
	godebugSettings     map[*types.Var]bool
	foldedSyncOnce      map[*types.Var]bool
	foldedOnceFuncs     map[*types.Var]bool
	unsupported         map[*types.Var]string
	constants           map[*types.Var]constant.Value
	order               []*types.Var
	unsupportedInit     string
	unsupportedInitPos  token.Pos
}

func planPackageInitializersWithState(source *SourcePackage, shared *initSharedState, usedVars map[*types.Var]bool) *initPlan {
	if shared == nil {
		shared = newInitSharedState(nil)
	}
	plan := &initPlan{
		shared:              shared,
		values:              make(map[*types.Var][]byte),
		sliceLengths:        make(map[*types.Var]int64),
		structPtrs:          make(map[*types.Var]*rodataStructPtrInit),
		structPtrSlices:     make(map[*types.Var][]*rodataStructPtrInit),
		stringSlices:        make(map[*types.Var][]string),
		structVals:          make(map[*types.Var]*rodataStructValInit),
		ptrAllocs:           make(map[*types.Var]*rodataPtrAlloc),
		memPtrs:             make(map[*types.Var]*rodataPtrAlloc),
		uniqueHandles:       make(map[*types.Var]*rodataUniqueHandleInit),
		stringMaps:          make(map[*types.Var]*mir.RodataStringMapInfo),
		stringArrays:        make(map[*types.Var][]string),
		errorSentinels:      make(map[*types.Var]string),
		hydratedFuncGlobals: make(map[*types.Var]ast.Expr),
		godebugSettings:     make(map[*types.Var]bool),
		foldedSyncOnce:      make(map[*types.Var]bool),
		foldedOnceFuncs:     make(map[*types.Var]bool),
		unsupported:         make(map[*types.Var]string),
		constants:           shared.constants,
	}
	if source == nil || source.Types == nil || source.TypesInfo == nil || source.TypesSizes == nil {
		return plan
	}

	seen := make(map[*types.Var]bool)
	for _, initializer := range source.TypesInfo.InitOrder {
		if len(initializer.Lhs) != 1 {
			for _, variable := range initializer.Lhs {
				plan.unsupported[variable] = "initializer produces multiple values"
				if !seen[variable] {
					plan.order = append(plan.order, variable)
					seen[variable] = true
				}
			}
			continue
		}
		variable := initializer.Lhs[0]
		if !seen[variable] {
			plan.order = append(plan.order, variable)
			seen[variable] = true
		}
		if err := planVariableInitializer(plan, variable, initializer.Rhs, source); err != nil {
			plan.unsupported[variable] = err.Error()
		}
	}
	for _, name := range source.Types.Scope().Names() {
		variable, ok := source.Types.Scope().Lookup(name).(*types.Var)
		if !ok || variable.IsField() || !mir.IsScalar(variable.Type()) || plan.unsupported[variable] != "" {
			continue
		}
		if _, initialized := plan.constants[variable]; !initialized {
			plan.constants[variable] = zeroStaticConstant(variable.Type())
		}
	}
	planInitFunctions(plan, source, usedVars)

	return plan
}

func initFuncWritesUsedVar(body *ast.BlockStmt, info *types.Info, usedVars map[*types.Var]bool) bool {
	if body == nil || info == nil || len(usedVars) == 0 {
		return false
	}
	writes := false
	ast.Inspect(body, func(n ast.Node) bool {
		if writes {
			return false
		}
		switch s := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range s.Lhs {
				if id, ok := rootIdentOfExpr(lhs); ok {
					if v, ok := info.Uses[id].(*types.Var); ok && usedVars[v] {
						writes = true
						return false
					}
				}
			}
		case *ast.IncDecStmt:
			if id, ok := rootIdentOfExpr(s.X); ok {
				if v, ok := info.Uses[id].(*types.Var); ok && usedVars[v] {
					writes = true
					return false
				}
			}
		}
		return true
	})
	return writes
}

func rootIdentOfExpr(expr ast.Expr) (*ast.Ident, bool) {
	for expr != nil {
		expr = unparen(expr)
		switch e := expr.(type) {
		case *ast.Ident:
			return e, true
		case *ast.IndexExpr:
			expr = e.X
		case *ast.SelectorExpr:
			expr = e.X
		case *ast.SliceExpr:
			expr = e.X
		default:
			return nil, false
		}
	}
	return nil, false
}

func planInitFunctions(plan *initPlan, source *SourcePackage, usedVars map[*types.Var]bool) {
	for _, file := range orderedPackageSyntax(source) {
		for _, declaration := range file.Decls {
			function, ok := declaration.(*ast.FuncDecl)
			if !ok || function.Recv != nil || function.Name.Name != "init" || function.Body == nil {
				continue
			}
			if usedVars != nil && !initFuncWritesUsedVar(function.Body, source.TypesInfo, usedVars) {
				continue
			}
			for _, statement := range function.Body.List {
				if err := applyInitStatement(plan, statement, source); err != nil {
					plan.unsupportedInit = err.Error()
					plan.unsupportedInitPos = statement.Pos()
					return
				}
			}
		}
	}
}

func orderedPackageSyntax(source *SourcePackage) []*ast.File {
	files := append([]*ast.File(nil), source.Syntax...)
	if source.Fset == nil {
		return files
	}
	sort.SliceStable(files, func(i, j int) bool {
		left := source.Fset.Position(files[i].Pos())
		right := source.Fset.Position(files[j].Pos())
		if left.Filename != right.Filename {
			return left.Filename < right.Filename
		}
		return left.Offset < right.Offset
	})
	return files
}

func packageGlobalInitializationDependencies(source *SourcePackage) []*types.Package {
	if source == nil || source.Types == nil || source.TypesInfo == nil {
		return nil
	}
	dependencies := make(map[*types.Package]bool)
	inspect := func(node ast.Node) {
		ast.Inspect(node, func(node ast.Node) bool {
			identifier, ok := node.(*ast.Ident)
			if !ok {
				return true
			}
			variable, ok := source.TypesInfo.Uses[identifier].(*types.Var)
			if ok && variable.Pkg() != nil && variable.Pkg() != source.Types {
				dependencies[variable.Pkg()] = true
			}
			return true
		})
	}
	for _, initializer := range source.TypesInfo.InitOrder {
		inspect(initializer.Rhs)
	}
	for _, file := range orderedPackageSyntax(source) {
		for _, declaration := range file.Decls {
			function, ok := declaration.(*ast.FuncDecl)
			if ok && function.Recv == nil && function.Name.Name == "init" && function.Body != nil {
				inspect(function.Body)
			}
		}
	}
	result := make([]*types.Package, 0, len(dependencies))
	for dependency := range dependencies {
		result = append(result, dependency)
	}
	sort.Slice(result, func(i, j int) bool { return result[i].Path() < result[j].Path() })
	return result
}

func applyInitStatement(plan *initPlan, statement ast.Stmt, source *SourcePackage) error {
	switch statement := statement.(type) {
	case *ast.AssignStmt:
		if statement.Tok != token.ASSIGN || len(statement.Lhs) != len(statement.Rhs) {
			return diag.Errorf("init assignment must be a one-to-one assignment to package globals")
		}
		if len(statement.Lhs) == 1 {
			if identifier, ok := unparen(statement.Lhs[0]).(*ast.Ident); ok {
				if variable, ok := source.TypesInfo.Uses[identifier].(*types.Var); ok && variable.Pkg() == source.Types && mir.IsChannelType(variable.Type()) {
					// Channel initialization has its own lowering and validation path.
					return nil
				}
				if variable, ok := source.TypesInfo.Uses[identifier].(*types.Var); ok && variable.Pkg() == source.Types && IsReadOnlyStringMapGlobalType(variable.Type()) {
					if call, ok := unparen(statement.Rhs[0]).(*ast.CallExpr); ok {
						if fnID, ok := unparen(call.Fun).(*ast.Ident); ok && fnID.Name == "make" {
							if m, ok := types.Unalias(variable.Type()).Underlying().(*types.Map); ok {
								plan.stringMaps[variable] = &mir.RodataStringMapInfo{ValType: m.Elem()}
								delete(plan.unsupported, variable)
								return nil
							}
						}
					}
				}
			}
		}
		variables := make([]*types.Var, len(statement.Lhs))
		values := make([]constant.Value, len(statement.Rhs))
		for index, left := range statement.Lhs {
			identifier, ok := unparen(left).(*ast.Ident)
			if !ok {
				return diag.Errorf("init assignment target must be a package-level scalar variable")
			}
			variable, ok := source.TypesInfo.Uses[identifier].(*types.Var)
			if !ok || variable.Pkg() != source.Types || variable.IsField() || !mir.IsScalar(variable.Type()) {
				return diag.Errorf("init assignment target %s is not a supported package-level scalar", identifier.Name)
			}
			if plan.unsupported[variable] != "" {
				return diag.Errorf("init assignment depends on unsupported initializer for %s", variable.Name())
			}
			variables[index] = variable
			value, err := EvalStaticInitializer(statement.Rhs[index], source.TypesInfo, plan.constants)
			if err != nil {
				return diag.Wrap(fmt.Sprintf("init assignment to %s", variable.Name()), err)
			}
			values[index] = NormalizeStaticConstant(value, variable.Type(), source.TypesSizes)
		}
		for index, variable := range variables {
			plan.constants[variable] = values[index]
			data := make([]byte, source.TypesSizes.Sizeof(variable.Type()))
			if err := WriteGlobalScalar(data, 0, variable.Type(), values[index], source.TypesSizes); err != nil {
				return diag.Wrap(fmt.Sprintf("init assignment to %s", variable.Name()), err)
			}
			plan.values[variable] = data
		}
		return nil
	case *ast.IncDecStmt:
		identifier, ok := unparen(statement.X).(*ast.Ident)
		if !ok {
			return diag.Errorf("init increment target must be a package-level integer variable")
		}
		variable, ok := source.TypesInfo.Uses[identifier].(*types.Var)
		if !ok || variable.Pkg() != source.Types || variable.IsField() || !mir.IsInteger(variable.Type()) {
			return diag.Errorf("init increment target %s is not a supported package-level integer", identifier.Name)
		}
		current, ok := plan.constants[variable]
		if !ok || current.Kind() != constant.Int {
			return diag.Errorf("init increment target %s has no statically known value", variable.Name())
		}
		delta := constant.MakeInt64(1)
		operator := token.ADD
		if statement.Tok == token.DEC {
			operator = token.SUB
		}
		value := NormalizeStaticConstant(constant.BinaryOp(current, operator, delta), variable.Type(), source.TypesSizes)
		plan.constants[variable] = value
		data := make([]byte, source.TypesSizes.Sizeof(variable.Type()))
		if err := WriteGlobalScalar(data, 0, variable.Type(), value, source.TypesSizes); err != nil {
			return diag.Wrap(fmt.Sprintf("init increment of %s", variable.Name()), err)
		}
		plan.values[variable] = data
		return nil
	case *ast.IfStmt:
		if statement.Init == nil {
			condVal, err := EvalStaticInitializer(statement.Cond, source.TypesInfo, plan.constants)
			if err == nil && condVal != nil && condVal.Kind() == constant.Bool {
				if constant.BoolVal(condVal) {
					if statement.Body != nil {
						for _, s := range statement.Body.List {
							if err := applyInitStatement(plan, s, source); err != nil {
								return err
							}
						}
					}
					return nil
				}
				if statement.Else != nil {
					if blk, ok := statement.Else.(*ast.BlockStmt); ok {
						for _, s := range blk.List {
							if err := applyInitStatement(plan, s, source); err != nil {
								return err
							}
						}
						return nil
					}
					return applyInitStatement(plan, statement.Else, source)
				}
				return nil
			}
		}
		return diag.Errorf("init statement %T is not a statically reproducible global assignment", statement)
	case *ast.ExprStmt:
		if err := applyInitSyncOnceDo(plan, statement.X, source); err == nil {
			return nil
		}
		return diag.Errorf("init statement %T is not a statically reproducible global assignment", statement)
	case *ast.ForStmt:
		if err := applyInitStringMapForLoop(plan, statement, source); err == nil {
			return nil
		}
		return diag.Errorf("init statement %T is not a statically reproducible global assignment", statement)
	default:
		return diag.Errorf("init statement %T is not a statically reproducible global assignment", statement)
	}
}

func applyInitStringMapForLoop(plan *initPlan, loop *ast.ForStmt, source *SourcePackage) error {
	if loop == nil || loop.Init == nil || loop.Cond == nil || loop.Post == nil || loop.Body == nil || len(loop.Body.List) != 1 {
		return diag.Errorf("unsupported init for-loop")
	}
	initAssign, ok := loop.Init.(*ast.AssignStmt)
	if !ok || initAssign.Tok != token.DEFINE || len(initAssign.Lhs) != 1 || len(initAssign.Rhs) != 1 {
		return diag.Errorf("unsupported init for-loop header")
	}
	iterID, ok := initAssign.Lhs[0].(*ast.Ident)
	if !ok {
		return diag.Errorf("unsupported init for-loop variable")
	}
	iterVar, ok := source.TypesInfo.Defs[iterID].(*types.Var)
	if !ok {
		return diag.Errorf("unsupported init for-loop variable def")
	}
	startVal, err := EvalStaticInitializer(initAssign.Rhs[0], source.TypesInfo, plan.constants)
	if err != nil || startVal.Kind() != constant.Int {
		return diag.Errorf("non-constant init for-loop start")
	}
	startIdx, ok := constant.Int64Val(startVal)
	if !ok {
		return diag.Errorf("non-int64 init for-loop start")
	}
	condBin, ok := unparen(loop.Cond).(*ast.BinaryExpr)
	if !ok || (condBin.Op != token.LSS && condBin.Op != token.LEQ) {
		return diag.Errorf("unsupported init for-loop condition")
	}
	condLeft, ok := unparen(condBin.X).(*ast.Ident)
	if !ok || source.TypesInfo.Uses[condLeft] != iterVar {
		return diag.Errorf("unsupported init for-loop condition variable")
	}
	endVal, err := EvalStaticInitializer(condBin.Y, source.TypesInfo, plan.constants)
	if err != nil || endVal.Kind() != constant.Int {
		return diag.Errorf("non-constant init for-loop bound")
	}
	endIdx, ok := constant.Int64Val(endVal)
	if !ok {
		return diag.Errorf("non-int64 init for-loop bound")
	}
	if condBin.Op == token.LEQ {
		endIdx++
	}
	if endIdx < startIdx || endIdx-startIdx > 256 {
		return diag.Errorf("init for-loop bound out of range")
	}
	postInc, ok := loop.Post.(*ast.IncDecStmt)
	if !ok || postInc.Tok != token.INC {
		return diag.Errorf("unsupported init for-loop post")
	}
	postID, ok := unparen(postInc.X).(*ast.Ident)
	if !ok || source.TypesInfo.Uses[postID] != iterVar {
		return diag.Errorf("unsupported init for-loop post variable")
	}
	bodyAssign, ok := loop.Body.List[0].(*ast.AssignStmt)
	if !ok || bodyAssign.Tok != token.ASSIGN || len(bodyAssign.Lhs) != 1 || len(bodyAssign.Rhs) != 1 {
		return diag.Errorf("unsupported init for-loop body")
	}
	lhsIdx, ok := unparen(bodyAssign.Lhs[0]).(*ast.IndexExpr)
	if !ok {
		return diag.Errorf("unsupported init for-loop map update")
	}
	mapID, ok := unparen(lhsIdx.X).(*ast.Ident)
	if !ok {
		return diag.Errorf("unsupported init for-loop map target")
	}
	mapVar, ok := source.TypesInfo.Uses[mapID].(*types.Var)
	if !ok || plan.stringMaps[mapVar] == nil {
		return diag.Errorf("init for-loop target is not a planned string map")
	}
	keyIdx, ok := unparen(lhsIdx.Index).(*ast.IndexExpr)
	if !ok {
		return diag.Errorf("unsupported init for-loop key expression")
	}
	arrID, ok := unparen(keyIdx.X).(*ast.Ident)
	if !ok {
		return diag.Errorf("unsupported init for-loop string array")
	}
	arrVar, ok := source.TypesInfo.Uses[arrID].(*types.Var)
	if !ok || len(plan.stringArrays[arrVar]) == 0 {
		return diag.Errorf("init for-loop key source is not a constant string array")
	}
	keySubID, ok := unparen(keyIdx.Index).(*ast.Ident)
	if !ok || source.TypesInfo.Uses[keySubID] != iterVar {
		return diag.Errorf("unsupported init for-loop key index")
	}
	arr := plan.stringArrays[arrVar]
	sm := plan.stringMaps[mapVar]
	origConst, hadOrig := plan.constants[iterVar]
	defer func() {
		if hadOrig {
			plan.constants[iterVar] = origConst
		} else {
			delete(plan.constants, iterVar)
		}
	}()
	for i := startIdx; i < endIdx; i++ {
		if i < 0 || int(i) >= len(arr) {
			return diag.Errorf("init for-loop index %d out of range", i)
		}
		plan.constants[iterVar] = constant.MakeInt64(i)
		valConst, err := EvalStaticInitializer(bodyAssign.Rhs[0], source.TypesInfo, plan.constants)
		if err != nil {
			return err
		}
		bits, err := scalarConstantBits(valConst, sm.ValType, source.TypesSizes)
		if err != nil {
			return err
		}
		sm.Entries = append(sm.Entries, mir.RodataStringMapEntry{Key: arr[i], Value: bits})
	}
	return nil
}

func zeroStaticConstant(typ types.Type) constant.Value {
	if mir.IsBool(typ) {
		return constant.MakeBool(false)
	}
	return constant.MakeInt64(0)
}

func planVariableInitializer(plan *initPlan, variable *types.Var, expression ast.Expr, source *SourcePackage) error {
	if mir.IsErrorType(variable.Type()) {
		if msg, ok := evalErrorsNewExpr(expression, source.TypesInfo, plan.constants); ok {
			plan.errorSentinels[variable] = msg
			return nil
		}
		return diag.Errorf("error global initializer is not a constant errors.New call")
	}
	if isGodebugSettingPtrType(variable.Type()) {
		return planGodebugSettingInitializer(plan, variable, expression, source)
	}
	if isSyncOnceFuncType(variable.Type()) {
		return planSyncOnceFuncInitializer(plan, variable, expression, source)
	}
	if elemType, ok := IsUniqueHandleType(variable.Type()); ok {
		return planUniqueHandleInitializer(plan, variable, elemType, expression, source)
	}
	if isReadOnlyMemPtrGlobalType(variable.Type()) {
		return planReadOnlyMemPtrInitializer(plan, variable, expression, source)
	}
	if arr, ok := types.Unalias(variable.Type()).Underlying().(*types.Array); ok && mir.IsStringType(arr.Elem()) {
		return planReadOnlyStringArrayInitializer(plan, variable, arr, expression, source)
	}
	if IsReadOnlyStringMapGlobalType(variable.Type()) {
		return planReadOnlyStringMapInitializer(plan, variable, expression, source)
	}
	if isReadOnlyStringSliceGlobalType(variable.Type()) {
		return planReadOnlyStringSliceInitializer(plan, variable, expression, source)
	}
	if isReadOnlyStructPtrSliceGlobalType(variable.Type()) {
		if slice, ok := types.Unalias(variable.Type()).Underlying().(*types.Slice); ok {
			return planReadOnlyStructPtrSliceInitializer(plan, variable, slice.Elem(), expression, source)
		}
	}
	if slice, ok := types.Unalias(variable.Type()).Underlying().(*types.Slice); ok && mir.IsMemoryType(slice.Elem()) {
		return planReadOnlySliceInitializer(plan, variable, slice.Elem(), expression, source)
	}
	if IsReadOnlyStructPointerGlobalType(variable.Type()) {
		if ptr, ok := types.Unalias(variable.Type()).Underlying().(*types.Pointer); ok {
			if st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct); ok {
				return planReadOnlyStructPtrInitializer(plan, variable, st, expression, source)
			}
		}
	}
	if isReadOnlyStructValGlobalType(variable.Type()) {
		if st, ok := types.Unalias(variable.Type()).Underlying().(*types.Struct); ok {
			return planReadOnlyStructValInitializer(plan, variable, st, expression, source)
		}
	}
	size := source.TypesSizes.Sizeof(variable.Type())
	if size <= 0 || size > int64(^uint(0)>>1) {
		return diag.Errorf("initializer has unsupported size %d", size)
	}
	data := make([]byte, int(size))
	if err := encodeGlobalValue(data, 0, variable.Type(), expression, source.TypesInfo, source.TypesSizes, plan.constants); err != nil {
		return err
	}
	plan.values[variable] = data
	if mir.IsScalar(variable.Type()) {
		value, err := EvalStaticInitializer(expression, source.TypesInfo, plan.constants)
		if err == nil {
			plan.constants[variable] = NormalizeStaticConstant(value, variable.Type(), source.TypesSizes)
		}
	}
	return nil
}

func planReadOnlyStringArrayInitializer(plan *initPlan, variable *types.Var, arr *types.Array, expression ast.Expr, source *SourcePackage) error {
	lit, ok := unparen(expression).(*ast.CompositeLit)
	if !ok || arr.Len() <= 0 || arr.Len() > 4096 {
		return diag.Errorf("string array initializer must be a bounded composite literal")
	}
	elems := make([]string, arr.Len())
	var nextIdx int64
	for _, elt := range lit.Elts {
		idx := nextIdx
		valExpr := elt
		if kv, ok := elt.(*ast.KeyValueExpr); ok {
			var err error
			idx, err = staticArrayIndex(kv.Key, source.TypesInfo, plan.constants)
			if err != nil {
				return err
			}
			valExpr = kv.Value
		}
		if idx < 0 || idx >= arr.Len() {
			return diag.Errorf("string array index %d out of range", idx)
		}
		tv, ok := source.TypesInfo.Types[unparen(valExpr)]
		if !ok || tv.Value == nil || tv.Value.Kind() != constant.String {
			return diag.Errorf("string array element %d is not a constant string", idx)
		}
		elems[idx] = constant.StringVal(tv.Value)
		nextIdx = idx + 1
	}
	plan.stringArrays[variable] = elems
	return nil
}

func planReadOnlyStringMapInitializer(plan *initPlan, variable *types.Var, expression ast.Expr, source *SourcePackage) error {
	lit, ok := unparen(expression).(*ast.CompositeLit)
	if !ok {
		return diag.Errorf("string map initializer must be a composite literal")
	}
	m, ok := types.Unalias(variable.Type()).Underlying().(*types.Map)
	if !ok {
		return diag.Errorf("string map initializer has non-map type")
	}
	if len(lit.Elts) == 0 || len(lit.Elts) > 256 {
		return diag.Errorf("string map initializer size %d is unsupported", len(lit.Elts))
	}
	sm := &mir.RodataStringMapInfo{ValType: m.Elem(), Entries: make([]mir.RodataStringMapEntry, 0, len(lit.Elts))}
	for _, elt := range lit.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			return diag.Errorf("string map literal element must be Key: value")
		}
		ktv, ok := source.TypesInfo.Types[unparen(kv.Key)]
		if !ok || ktv.Value == nil || ktv.Value.Kind() != constant.String {
			return diag.Errorf("string map key is not a constant string")
		}
		vConst, err := EvalStaticInitializer(kv.Value, source.TypesInfo, plan.constants)
		if err != nil {
			return err
		}
		bits, err := scalarConstantBits(vConst, m.Elem(), source.TypesSizes)
		if err != nil {
			return err
		}
		sm.Entries = append(sm.Entries, mir.RodataStringMapEntry{Key: constant.StringVal(ktv.Value), Value: bits})
	}
	plan.stringMaps[variable] = sm
	return nil
}

func scalarConstantBits(value constant.Value, typ types.Type, sizes types.Sizes) (uint64, error) {
	value = NormalizeStaticConstant(value, typ, sizes)
	typ = types.Unalias(typ)
	basic, ok := typ.Underlying().(*types.Basic)
	if !ok {
		return 0, diag.Errorf("scalar initializer has non-basic type %s", typ)
	}
	if basic.Info()&types.IsBoolean != 0 {
		if value.Kind() != constant.Bool {
			return 0, diag.Errorf("boolean initializer has non-boolean value %s", value)
		}
		if constant.BoolVal(value) {
			return 1, nil
		}
		return 0, nil
	}
	if basic.Info()&types.IsUnsigned != 0 {
		bits, ok := constant.Uint64Val(constant.ToInt(value))
		if !ok {
			return 0, diag.Errorf("unsigned initializer %s is not representable as uint64", value)
		}
		return bits, nil
	}
	iv, ok := constant.Int64Val(constant.ToInt(value))
	if !ok {
		return 0, diag.Errorf("signed initializer %s is not representable as int64", value)
	}
	return uint64(iv), nil
}

func lookupVarRef(expr ast.Expr, info *types.Info) (*types.Var, bool) {
	if expr == nil || info == nil {
		return nil, false
	}
	switch e := unparen(expr).(type) {
	case *ast.Ident:
		v, ok := info.Uses[e].(*types.Var)
		return v, ok
	case *ast.SelectorExpr:
		v, ok := info.Uses[e.Sel].(*types.Var)
		return v, ok
	default:
		return nil, false
	}
}

func planReadOnlySliceInitializer(plan *initPlan, variable *types.Var, elemType types.Type, expression ast.Expr, source *SourcePackage) error {
	expr := unparen(expression)
	if refVar, ok := lookupVarRef(expr, source.TypesInfo); ok {
		if data, hasData := plan.values[refVar]; hasData && plan.sliceLengths[refVar] > 0 {
			cp := append([]byte(nil), data...)
			plan.values[variable] = cp
			plan.sliceLengths[variable] = plan.sliceLengths[refVar]
			if plan.shared != nil {
				plan.shared.sliceValues[variable] = cp
				plan.shared.sliceLengths[variable] = plan.sliceLengths[refVar]
			}
			return nil
		}
		if plan.shared != nil {
			if data, hasData := plan.shared.sliceValues[refVar]; hasData && plan.shared.sliceLengths[refVar] > 0 {
				cp := append([]byte(nil), data...)
				plan.values[variable] = cp
				plan.sliceLengths[variable] = plan.shared.sliceLengths[refVar]
				plan.shared.sliceValues[variable] = cp
				plan.shared.sliceLengths[variable] = plan.shared.sliceLengths[refVar]
				return nil
			}
		}
	}
	// Handle []byte(constString) and []byte(string(constRune)) (e.g. bufio.errorRune).
	if isByteType(elemType) {
		if call, ok := expr.(*ast.CallExpr); ok && len(call.Args) == 1 {
			if tv, ok := source.TypesInfo.Types[call.Args[0]]; ok && tv.Value != nil && tv.Value.Kind() == constant.String {
				s := constant.StringVal(tv.Value)
				if len(s) > 0 {
					b := []byte(s)
					plan.values[variable] = b
					plan.sliceLengths[variable] = int64(len(s))
					if plan.shared != nil {
						plan.shared.sliceValues[variable] = b
						plan.shared.sliceLengths[variable] = int64(len(s))
					}
					return nil
				}
			}
			if inner, ok := unparen(call.Args[0]).(*ast.CallExpr); ok && len(inner.Args) == 1 {
				if mir.IsStringType(source.TypesInfo.TypeOf(inner)) {
					if iv, ok := source.TypesInfo.Types[inner.Args[0]]; ok && iv.Value != nil && iv.Value.Kind() == constant.Int {
						if r, ok := constant.Int64Val(iv.Value); ok {
							s := string(rune(r))
							if len(s) > 0 {
								b := []byte(s)
								plan.values[variable] = b
								plan.sliceLengths[variable] = int64(len(s))
								if plan.shared != nil {
									plan.shared.sliceValues[variable] = b
									plan.shared.sliceLengths[variable] = int64(len(s))
								}
								return nil
							}
						}
					}
				}
			}
		}
	}
	data, length, err := evalReadOnlySliceLiteral(elemType, expr, source, plan.constants, false)
	if err != nil {
		return err
	}
	plan.values[variable] = data
	plan.sliceLengths[variable] = length
	if plan.shared != nil {
		plan.shared.sliceValues[variable] = data
		plan.shared.sliceLengths[variable] = length
	}
	return nil
}

func evalReadOnlyStructPtrExpr(plan *initPlan, st *types.Struct, expression ast.Expr, source *SourcePackage) (*rodataStructPtrInit, error) {
	expr := unparen(expression)
	if refVar, ok := lookupVarRef(expr, source.TypesInfo); ok {
		if refInit := plan.structPtrs[refVar]; refInit != nil {
			return refInit, nil
		}
		if plan.shared != nil {
			if refInit := plan.shared.structPtrs[refVar]; refInit != nil {
				return refInit, nil
			}
		}
	}
	unary, ok := expr.(*ast.UnaryExpr)
	if !ok || unary.Op != token.AND {
		return nil, diag.Errorf("struct pointer initializer must be &StructLit{...} or an alias")
	}
	literal, ok := unparen(unary.X).(*ast.CompositeLit)
	if !ok {
		return nil, diag.Errorf("struct pointer initializer must be &StructLit{...}")
	}
	sp := &rodataStructPtrInit{
		structType:   st,
		scalarFields: make(map[int]constant.Value),
		sliceData:    make(map[int][]byte),
		sliceLengths: make(map[int]int64),
		sliceElems:   make(map[int]types.Type),
	}
	for i := 0; i < st.NumFields(); i++ {
		ft := st.Field(i).Type()
		if mir.IsScalar(ft) {
			sp.scalarFields[i] = zeroStaticConstant(ft)
		} else if sl, ok := types.Unalias(ft).Underlying().(*types.Slice); ok {
			sp.sliceElems[i] = sl.Elem()
			sp.sliceLengths[i] = 0
		}
	}
	fieldPos := 0
	for _, elt := range literal.Elts {
		idx := fieldPos
		valExpr := elt
		if kv, ok := elt.(*ast.KeyValueExpr); ok {
			var err error
			idx, err = staticStructFieldIndex(kv.Key, st, source.TypesInfo)
			if err != nil {
				return nil, err
			}
			valExpr = kv.Value
		} else {
			fieldPos++
		}
		if idx < 0 || idx >= st.NumFields() {
			return nil, diag.Errorf("struct field index %d is out of range", idx)
		}
		ft := st.Field(idx).Type()
		if mir.IsScalar(ft) {
			cv, err := EvalStaticInitializer(valExpr, source.TypesInfo, plan.constants)
			if err != nil {
				return nil, diag.Wrap(fmt.Sprintf("field %s", st.Field(idx).Name()), err)
			}
			sp.scalarFields[idx] = NormalizeStaticConstant(cv, ft, source.TypesSizes)
		} else if sl, ok := types.Unalias(ft).Underlying().(*types.Slice); ok {
			data, length, err := evalReadOnlySliceLiteral(sl.Elem(), valExpr, source, plan.constants, true)
			if err != nil {
				return nil, diag.Wrap(fmt.Sprintf("field %s", st.Field(idx).Name()), err)
			}
			sp.sliceData[idx] = data
			sp.sliceLengths[idx] = length
			sp.sliceElems[idx] = sl.Elem()
		}
	}
	return sp, nil
}

func planReadOnlyStructPtrInitializer(plan *initPlan, variable *types.Var, st *types.Struct, expression ast.Expr, source *SourcePackage) error {
	sp, err := evalReadOnlyStructPtrExpr(plan, st, expression, source)
	if err != nil {
		return err
	}
	plan.structPtrs[variable] = sp
	if plan.shared != nil {
		plan.shared.structPtrs[variable] = sp
	}
	return nil
}

func planReadOnlyStructPtrSliceInitializer(plan *initPlan, variable *types.Var, elemType types.Type, expression ast.Expr, source *SourcePackage) error {
	expr := unparen(expression)
	if refVar, ok := lookupVarRef(expr, source.TypesInfo); ok {
		if ref := plan.structPtrSlices[refVar]; len(ref) > 0 {
			cp := append([]*rodataStructPtrInit(nil), ref...)
			plan.structPtrSlices[variable] = cp
			if plan.shared != nil {
				plan.shared.structPtrSlices[variable] = cp
			}
			return nil
		}
		if plan.shared != nil {
			if ref := plan.shared.structPtrSlices[refVar]; len(ref) > 0 {
				cp := append([]*rodataStructPtrInit(nil), ref...)
				plan.structPtrSlices[variable] = cp
				plan.shared.structPtrSlices[variable] = cp
				return nil
			}
		}
	}
	ptr, ok := types.Unalias(elemType).Underlying().(*types.Pointer)
	if !ok {
		return diag.Errorf("struct pointer slice element is not a pointer")
	}
	st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct)
	if !ok {
		return diag.Errorf("struct pointer slice element is not a struct pointer")
	}
	lit, ok := expr.(*ast.CompositeLit)
	if !ok || len(lit.Elts) == 0 || len(lit.Elts) > 1024 {
		return diag.Errorf("struct pointer slice initializer must be a non-empty bounded composite literal")
	}
	type indexedPtr struct {
		idx int64
		sp  *rodataStructPtrInit
	}
	var nextIdx, maxIdx int64
	items := make([]indexedPtr, 0, len(lit.Elts))
	for _, elt := range lit.Elts {
		idx := nextIdx
		valExpr := elt
		if kv, ok := elt.(*ast.KeyValueExpr); ok {
			var err error
			idx, err = staticArrayIndex(kv.Key, source.TypesInfo, plan.constants)
			if err != nil {
				return err
			}
			valExpr = kv.Value
		}
		if idx < 0 || idx >= 1024 {
			return diag.Errorf("struct pointer slice index %d out of range", idx)
		}
		sp, err := evalReadOnlyStructPtrExpr(plan, st, valExpr, source)
		if err != nil {
			return diag.Wrap(fmt.Sprintf("slice element %d", idx), err)
		}
		if idx > maxIdx {
			maxIdx = idx
		}
		nextIdx = idx + 1
		items = append(items, indexedPtr{idx: idx, sp: sp})
	}
	elems := make([]*rodataStructPtrInit, int(maxIdx+1))
	for _, it := range items {
		elems[it.idx] = it.sp
	}
	for i, sp := range elems {
		if sp == nil {
			return diag.Errorf("struct pointer slice element %d is nil", i)
		}
	}
	plan.structPtrSlices[variable] = elems
	if plan.shared != nil {
		plan.shared.structPtrSlices[variable] = elems
	}
	return nil
}

func planReadOnlyStringSliceInitializer(plan *initPlan, variable *types.Var, expression ast.Expr, source *SourcePackage) error {
	expr := unparen(expression)
	if refVar, ok := lookupVarRef(expr, source.TypesInfo); ok {
		if ref := plan.stringSlices[refVar]; len(ref) > 0 {
			cp := append([]string(nil), ref...)
			plan.stringSlices[variable] = cp
			if plan.shared != nil {
				plan.shared.stringSlices[variable] = cp
			}
			return nil
		}
		if plan.shared != nil {
			if ref := plan.shared.stringSlices[refVar]; len(ref) > 0 {
				cp := append([]string(nil), ref...)
				plan.stringSlices[variable] = cp
				plan.shared.stringSlices[variable] = cp
				return nil
			}
		}
	}
	lit, ok := expr.(*ast.CompositeLit)
	if !ok || len(lit.Elts) == 0 || len(lit.Elts) > 4096 {
		return diag.Errorf("string slice initializer must be a non-empty bounded composite literal")
	}
	type indexedStr struct {
		idx int64
		val string
	}
	var nextIdx, maxIdx int64
	items := make([]indexedStr, 0, len(lit.Elts))
	for _, elt := range lit.Elts {
		idx := nextIdx
		valExpr := elt
		if kv, ok := elt.(*ast.KeyValueExpr); ok {
			var err error
			idx, err = staticArrayIndex(kv.Key, source.TypesInfo, plan.constants)
			if err != nil {
				return err
			}
			valExpr = kv.Value
		}
		if idx < 0 || idx >= 4096 {
			return diag.Errorf("string slice index %d out of range", idx)
		}
		cv, err := EvalStaticInitializer(valExpr, source.TypesInfo, plan.constants)
		if err != nil || cv == nil || cv.Kind() != constant.String {
			return diag.Errorf("string slice element %d is not a constant string", idx)
		}
		if idx > maxIdx {
			maxIdx = idx
		}
		nextIdx = idx + 1
		items = append(items, indexedStr{idx: idx, val: constant.StringVal(cv)})
	}
	elems := make([]string, int(maxIdx+1))
	for _, it := range items {
		elems[it.idx] = it.val
	}
	plan.stringSlices[variable] = elems
	if plan.shared != nil {
		plan.shared.stringSlices[variable] = elems
	}
	return nil
}

func evalReadOnlyPtrAllocExpr(plan *initPlan, elemType types.Type, expression ast.Expr, source *SourcePackage) (*rodataPtrAlloc, error) {
	expr := unparen(expression)
	if id, ok := expr.(*ast.Ident); ok && id.Name == "nil" {
		return nil, nil
	}
	if refVar, ok := lookupVarRef(expr, source.TypesInfo); ok {
		if pa, ok := plan.ptrAllocs[refVar]; ok {
			return pa, nil
		}
		if plan.shared != nil {
			if pa, ok := plan.shared.ptrAllocs[refVar]; ok {
				return pa, nil
			}
		}
	}
	unary, ok := expr.(*ast.UnaryExpr)
	if !ok || unary.Op != token.AND {
		return nil, diag.Errorf("pointer field initializer must be &T{...}, nil, or a known constant pointer")
	}
	inner := unparen(unary.X)
	if mir.IsMemoryType(elemType) {
		sz := source.TypesSizes.Sizeof(elemType)
		al := int(source.TypesSizes.Alignof(elemType))
		if sz < 0 || sz > 64*1024 || al <= 0 || al > 8 {
			return nil, diag.Errorf("pointer target %s has unsupported size %d or align %d", elemType, sz, al)
		}
		data := make([]byte, int(sz))
		if sz > 0 {
			if err := encodeGlobalValue(data, 0, elemType, inner, source.TypesInfo, source.TypesSizes, plan.constants); err != nil {
				return nil, err
			}
		}
		return &rodataPtrAlloc{elemType: elemType, data: data, align: al}, nil
	}
	if st, ok := types.Unalias(elemType).Underlying().(*types.Struct); ok {
		if IsReadOnlyStructPointerGlobalType(types.NewPointer(elemType)) {
			sp, err := evalReadOnlyStructPtrExpr(plan, st, expr, source)
			if err != nil {
				return nil, err
			}
			return &rodataPtrAlloc{elemType: elemType, align: 1, structPtr: sp}, nil
		}
		// Any immutable &StructLit{} (e.g. &decodeBuffer{} with empty or default fields)
		// allocates a distinct canonical .rodata slot for Go pointer identity.
		lit, ok := inner.(*ast.CompositeLit)
		if !ok {
			return nil, diag.Errorf("pointer target initializer must be a composite literal")
		}
		if len(lit.Elts) == 0 {
			return &rodataPtrAlloc{elemType: elemType, align: 1}, nil
		}
		if isReadOnlyStructValGlobalType(elemType) {
			if _, err := evalReadOnlyStructValExpr(plan, st, lit, source); err != nil {
				return nil, err
			}
			return &rodataPtrAlloc{elemType: elemType, align: 1}, nil
		}
	}
	return nil, diag.Errorf("pointer field target %s is not a transitively immutable literal", elemType)
}

func evalReadOnlyStructValExpr(plan *initPlan, st *types.Struct, expression ast.Expr, source *SourcePackage) (*rodataStructValInit, error) {
	expr := unparen(expression)
	if refVar, ok := lookupVarRef(expr, source.TypesInfo); ok {
		if ref := plan.structVals[refVar]; ref != nil {
			return ref, nil
		}
		if plan.shared != nil {
			if ref := plan.shared.structVals[refVar]; ref != nil {
				return ref, nil
			}
		}
	}
	lit, ok := expr.(*ast.CompositeLit)
	if !ok {
		return nil, diag.Errorf("struct value initializer must be a composite literal")
	}
	sv := &rodataStructValInit{
		structType:   st,
		scalarFields: make(map[int]constant.Value),
		stringFields: make(map[int]string),
		ptrFields:    make(map[int]*rodataPtrAlloc),
		nestedFields: make(map[int]*rodataStructValInit),
		memFields:    make(map[int][]byte),
		memTypes:     make(map[int]types.Type),
	}
	for i := 0; i < st.NumFields(); i++ {
		ft := st.Field(i).Type()
		switch {
		case isZeroSizedArrayType(ft) || IsZeroSizedStructType(ft):
			continue
		case mir.IsScalar(ft):
			sv.scalarFields[i] = zeroStaticConstant(ft)
		case mir.IsStringType(ft):
			sv.stringFields[i] = ""
		case isPointerType(ft):
			sv.ptrFields[i] = nil
		case mir.IsMemoryType(ft):
			sz := source.TypesSizes.Sizeof(ft)
			if sz > 0 && sz <= mir.MaxRodataBlobBytes {
				sv.memFields[i] = make([]byte, int(sz))
				sv.memTypes[i] = ft
			}
		case isReadOnlyStructValGlobalType(ft):
			if nst, ok := types.Unalias(ft).Underlying().(*types.Struct); ok {
				nested, err := evalReadOnlyStructValExpr(plan, nst, &ast.CompositeLit{}, source)
				if err == nil {
					sv.nestedFields[i] = nested
				}
			}
		}
	}
	fieldPos := 0
	for _, elt := range lit.Elts {
		idx := fieldPos
		valExpr := elt
		if kv, ok := elt.(*ast.KeyValueExpr); ok {
			var err error
			idx, err = staticStructFieldIndex(kv.Key, st, source.TypesInfo)
			if err != nil {
				return nil, err
			}
			valExpr = kv.Value
		} else {
			fieldPos++
		}
		if idx < 0 || idx >= st.NumFields() {
			return nil, diag.Errorf("struct field index %d out of range", idx)
		}
		ft := st.Field(idx).Type()
		switch {
		case isZeroSizedArrayType(ft) || IsZeroSizedStructType(ft):
			continue
		case mir.IsScalar(ft):
			cv, err := EvalStaticInitializer(valExpr, source.TypesInfo, plan.constants)
			if err != nil {
				return nil, diag.Wrap(fmt.Sprintf("field %s", st.Field(idx).Name()), err)
			}
			sv.scalarFields[idx] = NormalizeStaticConstant(cv, ft, source.TypesSizes)
		case mir.IsStringType(ft):
			cv, err := EvalStaticInitializer(valExpr, source.TypesInfo, plan.constants)
			if err != nil || cv == nil || cv.Kind() != constant.String {
				return nil, diag.Errorf("field %s is not a constant string", st.Field(idx).Name())
			}
			sv.stringFields[idx] = constant.StringVal(cv)
		case isPointerType(ft):
			ptr, ok := types.Unalias(ft).Underlying().(*types.Pointer)
			if !ok {
				return nil, diag.Errorf("field %s has non-pointer type %s", st.Field(idx).Name(), ft)
			}
			pa, err := evalReadOnlyPtrAllocExpr(plan, ptr.Elem(), valExpr, source)
			if err != nil {
				return nil, diag.Wrap(fmt.Sprintf("field %s", st.Field(idx).Name()), err)
			}
			sv.ptrFields[idx] = pa
		case mir.IsMemoryType(ft):
			sz := source.TypesSizes.Sizeof(ft)
			if sz < 0 || sz > mir.MaxRodataBlobBytes {
				return nil, diag.Errorf("field %s has unsupported size %d", st.Field(idx).Name(), sz)
			}
			buf := make([]byte, int(sz))
			if err := encodeGlobalValue(buf, 0, ft, valExpr, source.TypesInfo, source.TypesSizes, plan.constants); err != nil {
				return nil, diag.Wrap(fmt.Sprintf("field %s", st.Field(idx).Name()), err)
			}
			sv.memFields[idx] = buf
			sv.memTypes[idx] = ft
		case isReadOnlyStructValGlobalType(ft):
			nst, ok := types.Unalias(ft).Underlying().(*types.Struct)
			if !ok {
				return nil, diag.Errorf("field %s has non-struct type %s", st.Field(idx).Name(), ft)
			}
			nested, err := evalReadOnlyStructValExpr(plan, nst, valExpr, source)
			if err != nil {
				return nil, diag.Wrap(fmt.Sprintf("field %s", st.Field(idx).Name()), err)
			}
			sv.nestedFields[idx] = nested
		default:
			return nil, diag.Errorf("field %s has unsupported type %s", st.Field(idx).Name(), ft)
		}
	}
	return sv, nil
}

func planReadOnlyStructValInitializer(plan *initPlan, variable *types.Var, st *types.Struct, expression ast.Expr, source *SourcePackage) error {
	sv, err := evalReadOnlyStructValExpr(plan, st, expression, source)
	if err != nil {
		return err
	}
	plan.structVals[variable] = sv
	if plan.shared != nil {
		plan.shared.structVals[variable] = sv
	}
	return nil
}

func canonicalTypeKey(typ types.Type) string {
	return types.TypeString(types.Unalias(typ), func(pkg *types.Package) string { return pkg.Path() })
}

// canonicalValueBytes extracts the canonical value bytes of a memory-typed
// value, recursively copying only live scalar/array/struct field bytes while
// skipping struct padding bytes and zero-sized fields.
func canonicalValueBytes(typ types.Type, raw []byte, sizes types.Sizes) []byte {
	var out []byte
	var walk func(t types.Type, base int)
	walk = func(t types.Type, base int) {
		if t == nil || isZeroSizedArrayType(t) || IsZeroSizedStructType(t) {
			return
		}
		t = types.Unalias(t)
		switch u := t.Underlying().(type) {
		case *types.Basic:
			sz := int(sizes.Sizeof(t))
			if sz > 0 && base >= 0 && base+sz <= len(raw) {
				out = append(out, raw[base:base+sz]...)
			}
		case *types.Array:
			if u.Len() <= 0 {
				return
			}
			stride := int(sizes.Sizeof(u.Elem()))
			for i := int64(0); i < u.Len(); i++ {
				walk(u.Elem(), base+int(i)*stride)
			}
		case *types.Struct:
			if u.NumFields() == 0 {
				return
			}
			offsets := sizes.Offsetsof(mir.StructFields(u))
			for i := 0; i < u.NumFields(); i++ {
				walk(u.Field(i).Type(), base+int(offsets[i]))
			}
		default:
			sz := int(sizes.Sizeof(t))
			if sz > 0 && base >= 0 && base+sz <= len(raw) {
				out = append(out, raw[base:base+sz]...)
			}
		}
	}
	walk(typ, 0)
	return out
}

func canonicalStructValKey(elemType types.Type, sv *rodataStructValInit, sizes types.Sizes) string {
	var b strings.Builder
	b.WriteString(canonicalTypeKey(elemType))
	b.WriteByte('{')
	for i := 0; i < sv.structType.NumFields(); i++ {
		if i > 0 {
			b.WriteByte(',')
		}
		ft := sv.structType.Field(i).Type()
		switch {
		case isZeroSizedArrayType(ft) || IsZeroSizedStructType(ft):
			continue
		case mir.IsScalar(ft):
			if cv := sv.scalarFields[i]; cv != nil {
				bits, err := scalarConstantBits(cv, ft, sizes)
				if err == nil {
					fmt.Fprintf(&b, "%d:%x", i, bits)
				}
			}
		case mir.IsStringType(ft):
			s := sv.stringFields[i]
			fmt.Fprintf(&b, "%d:s%d:%s", i, len(s), s)
		case mir.IsMemoryType(ft):
			raw := canonicalValueBytes(ft, sv.memFields[i], sizes)
			fmt.Fprintf(&b, "%d:m%d:%x", i, len(raw), raw)
		case sv.nestedFields[i] != nil:
			fmt.Fprintf(&b, "%d:%s", i, canonicalStructValKey(ft, sv.nestedFields[i], sizes))
		}
	}
	b.WriteByte('}')
	return b.String()
}

func isUniqueMakeCall(call *ast.CallExpr, info *types.Info) bool {
	if call == nil || info == nil || len(call.Args) != 1 {
		return false
	}
	fun := unparen(call.Fun)
	switch f := fun.(type) {
	case *ast.IndexExpr:
		fun = unparen(f.X)
	case *ast.IndexListExpr:
		fun = unparen(f.X)
	}
	var id *ast.Ident
	switch f := fun.(type) {
	case *ast.SelectorExpr:
		id = f.Sel
	case *ast.Ident:
		id = f
	default:
		return false
	}
	fn, ok := info.Uses[id].(*types.Func)
	return ok && fn.Pkg() != nil && fn.Pkg().Path() == "unique" && fn.Name() == "Make"
}

func planUniqueHandleInitializer(plan *initPlan, variable *types.Var, elemType types.Type, expression ast.Expr, source *SourcePackage) error {
	expr := unparen(expression)
	if refVar, ok := lookupVarRef(expr, source.TypesInfo); ok {
		if uh := plan.uniqueHandles[refVar]; uh != nil {
			plan.uniqueHandles[variable] = uh
			if plan.shared != nil {
				plan.shared.uniqueHandles[variable] = uh
			}
			return nil
		}
		if plan.shared != nil {
			if uh := plan.shared.uniqueHandles[refVar]; uh != nil {
				plan.uniqueHandles[variable] = uh
				plan.shared.uniqueHandles[variable] = uh
				return nil
			}
		}
	}
	if lit, ok := expr.(*ast.CompositeLit); ok && len(lit.Elts) == 0 {
		uh := &rodataUniqueHandleInit{elemType: elemType, isNil: true}
		plan.uniqueHandles[variable] = uh
		if plan.shared != nil {
			plan.shared.uniqueHandles[variable] = uh
		}
		return nil
	}
	call, ok := expr.(*ast.CallExpr)
	if !ok || !isUniqueMakeCall(call, source.TypesInfo) {
		return diag.Errorf("unique.Handle initializer must be unique.Make(constValue) or zero value")
	}
	arg := call.Args[0]
	typeName := canonicalTypeKey(elemType)
	var uh *rodataUniqueHandleInit
	switch {
	case isZeroSizedArrayType(elemType) || IsZeroSizedStructType(elemType):
		uh = &rodataUniqueHandleInit{
			elemType:     elemType,
			zeroSized:    true,
			canonicalKey: typeName + ":zero",
			align:        8,
		}
	case mir.IsMemoryType(elemType):
		sz := source.TypesSizes.Sizeof(elemType)
		al := int(source.TypesSizes.Alignof(elemType))
		if sz < 0 || sz > mir.MaxRodataBlobBytes || al <= 0 || al > 8 {
			return diag.Errorf("unique.Make element %s has unsupported size %d", elemType, sz)
		}
		if sz == 0 {
			uh = &rodataUniqueHandleInit{
				elemType:     elemType,
				zeroSized:    true,
				canonicalKey: typeName + ":zero",
				align:        8,
			}
			break
		}
		data := make([]byte, int(sz))
		if err := encodeGlobalValue(data, 0, elemType, arg, source.TypesInfo, source.TypesSizes, plan.constants); err != nil {
			return err
		}
		canonBytes := canonicalValueBytes(elemType, data, source.TypesSizes)
		uh = &rodataUniqueHandleInit{
			elemType:     elemType,
			canonicalKey: fmt.Sprintf("%s:mem:%x", typeName, canonBytes),
			data:         data,
			align:        al,
		}
	case mir.IsStringType(elemType):
		cv, err := EvalStaticInitializer(arg, source.TypesInfo, plan.constants)
		if err != nil || cv == nil || cv.Kind() != constant.String {
			return diag.Errorf("unique.Make string argument is not constant")
		}
		s := constant.StringVal(cv)
		uh = &rodataUniqueHandleInit{
			elemType:     elemType,
			canonicalKey: fmt.Sprintf("%s:str:%d:%s", typeName, len(s), s),
			data:         []byte(s),
			align:        1,
		}
	case isReadOnlyStructValGlobalType(elemType):
		st, ok := types.Unalias(elemType).Underlying().(*types.Struct)
		if !ok {
			return diag.Errorf("unique.Make element has non-struct type %s", elemType)
		}
		sv, err := evalReadOnlyStructValExpr(plan, st, arg, source)
		if err != nil {
			return err
		}
		uh = &rodataUniqueHandleInit{
			elemType:     elemType,
			canonicalKey: canonicalStructValKey(elemType, sv, source.TypesSizes),
			align:        1,
			structVal:    sv,
		}
	default:
		return diag.Errorf("unique.Make element type %s is not supported", elemType)
	}
	plan.uniqueHandles[variable] = uh
	if plan.shared != nil {
		plan.shared.uniqueHandles[variable] = uh
	}
	return nil
}

func isGodebugSettingValueCall(call *ast.CallExpr, info *types.Info) bool {
	if call == nil || info == nil || len(call.Args) != 0 {
		return false
	}
	sel, ok := unparen(call.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Value" {
		return false
	}
	if fn, ok := info.Uses[sel.Sel].(*types.Func); ok && fn.Pkg() != nil && fn.Pkg().Path() == "internal/godebug" {
		return true
	}
	return isGodebugSettingPtrType(info.TypeOf(sel.X))
}

func planGodebugSettingInitializer(plan *initPlan, variable *types.Var, expression ast.Expr, source *SourcePackage) error {
	call, ok := unparen(expression).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return diag.Errorf("godebug.Setting initializer must be godebug.New(name)")
	}
	sel, ok := unparen(call.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "New" {
		return diag.Errorf("godebug.Setting initializer must be godebug.New(name)")
	}
	fn, ok := source.TypesInfo.Uses[sel.Sel].(*types.Func)
	if !ok || fn.Pkg() == nil || fn.Pkg().Path() != "internal/godebug" {
		return diag.Errorf("godebug.Setting initializer must call internal/godebug.New")
	}
	plan.godebugSettings[variable] = true
	return nil
}

func evalReadOnlySliceLiteral(elemType types.Type, expr ast.Expr, source *SourcePackage, constants map[*types.Var]constant.Value, allowEmpty bool) ([]byte, int64, error) {
	expr = unparen(expr)
	if id, ok := expr.(*ast.Ident); ok && id.Name == "nil" && allowEmpty {
		return nil, 0, nil
	}
	literal, ok := expr.(*ast.CompositeLit)
	if !ok {
		return nil, 0, diag.Errorf("slice initializer must be a composite literal")
	}
	stride := source.TypesSizes.Sizeof(elemType)
	if stride <= 0 {
		return nil, 0, diag.Errorf("slice element has unsupported size %d", stride)
	}
	var nextIdx, maxIdx int64
	hasElems := false
	type indexedElem struct {
		idx  int64
		expr ast.Expr
	}
	elems := make([]indexedElem, 0, len(literal.Elts))
	for _, elt := range literal.Elts {
		idx := nextIdx
		valExpr := elt
		if kv, ok := elt.(*ast.KeyValueExpr); ok {
			var err error
			idx, err = staticArrayIndex(kv.Key, source.TypesInfo, constants)
			if err != nil {
				return nil, 0, err
			}
			valExpr = kv.Value
		}
		if idx < 0 {
			return nil, 0, diag.Errorf("slice initializer index %d is negative", idx)
		}
		if !hasElems || idx > maxIdx {
			maxIdx = idx
			hasElems = true
		}
		nextIdx = idx + 1
		elems = append(elems, indexedElem{idx: idx, expr: valExpr})
	}
	if !hasElems {
		if allowEmpty {
			return nil, 0, nil
		}
		return nil, 0, diag.Errorf("empty slice literal is not supported as a .rodata table")
	}
	length := maxIdx + 1
	const maxRodataSliceBytes = 1 << 20
	if length > maxRodataSliceBytes/stride {
		return nil, 0, diag.Errorf("slice initializer size %d exceeds 1 MiB .rodata limit", length*stride)
	}
	data := make([]byte, int(length*stride))
	for _, e := range elems {
		if err := encodeGlobalValue(data, int(e.idx*stride), elemType, e.expr, source.TypesInfo, source.TypesSizes, constants); err != nil {
			return nil, 0, diag.Wrap(fmt.Sprintf("slice element %d", e.idx), err)
		}
	}
	return data, length, nil
}

func encodeGlobalValue(data []byte, base int, typ types.Type, expression ast.Expr, info *types.Info, sizes types.Sizes, globals map[*types.Var]constant.Value) error {
	typ = types.Unalias(typ)
	if base < 0 || base > len(data) {
		return diag.Errorf("initializer offset %d is outside its global", base)
	}
	if expression == nil {
		return nil
	}
	expression = unparen(expression)
	switch underlying := typ.Underlying().(type) {
	case *types.Basic:
		if underlying.Info()&(types.IsBoolean|types.IsInteger) == 0 {
			return diag.Errorf("initializer type %s is not a supported boolean or integer", typ)
		}
		value, err := EvalStaticInitializer(expression, info, globals)
		if err != nil {
			return err
		}
		return WriteGlobalScalar(data, base, typ, value, sizes)
	case *types.Array:
		if underlying.Len() == 0 {
			return nil
		}
		literal, ok := expression.(*ast.CompositeLit)
		if !ok {
			return diag.Errorf("array initializer must be a composite literal")
		}
		stride := sizes.Sizeof(underlying.Elem())
		if stride < 0 || underlying.Len() > int64(len(data))/max(int64(1), stride) {
			return diag.Errorf("array initializer exceeds its global storage")
		}
		for position, element := range literal.Elts {
			index := int64(position)
			if keyed, ok := element.(*ast.KeyValueExpr); ok {
				var err error
				index, err = staticArrayIndex(keyed.Key, info, globals)
				if err != nil {
					return err
				}
				element = keyed.Value
			}
			if index < 0 || index >= underlying.Len() {
				return diag.Errorf("array initializer index %d is outside [0, %d)", index, underlying.Len())
			}
			if err := encodeGlobalValue(data, base+int(index*stride), underlying.Elem(), element, info, sizes, globals); err != nil {
				return diag.Wrap(fmt.Sprintf("array element %d", index), err)
			}
		}
		return nil
	case *types.Struct:
		literal, ok := expression.(*ast.CompositeLit)
		if !ok {
			return diag.Errorf("struct initializer must be a composite literal")
		}
		offsets := sizes.Offsetsof(mir.StructFields(underlying))
		fieldPosition := 0
		for _, element := range literal.Elts {
			index := fieldPosition
			if keyed, ok := element.(*ast.KeyValueExpr); ok {
				var err error
				index, err = staticStructFieldIndex(keyed.Key, underlying, info)
				if err != nil {
					return err
				}
				element = keyed.Value
			} else {
				fieldPosition++
			}
			if index < 0 || index >= underlying.NumFields() {
				return diag.Errorf("struct initializer field index %d is outside [0, %d)", index, underlying.NumFields())
			}
			field := underlying.Field(index)
			if isZeroSizedArrayType(field.Type()) || IsZeroSizedStructType(field.Type()) {
				continue
			}
			if err := encodeGlobalValue(data, base+int(offsets[index]), field.Type(), element, info, sizes, globals); err != nil {
				return diag.Wrap(fmt.Sprintf("field %s", field.Name()), err)
			}
		}
		return nil
	default:
		return diag.Errorf("initializer type %s is not a fixed scalar, array, or struct", typ)
	}
}

func staticArrayIndex(expression ast.Expr, info *types.Info, globals map[*types.Var]constant.Value) (int64, error) {
	value, err := EvalStaticInitializer(expression, info, globals)
	if err != nil {
		return 0, diag.Wrap("array literal index", err)
	}
	index, ok := constant.Int64Val(constant.ToInt(value))
	if !ok {
		return 0, diag.Errorf("array literal index is not representable as int64")
	}
	return index, nil
}

func staticStructFieldIndex(expression ast.Expr, structure *types.Struct, info *types.Info) (int, error) {
	identifier, ok := unparen(expression).(*ast.Ident)
	if !ok {
		return 0, diag.Errorf("struct literal keys must name a direct field")
	}
	field, ok := info.Uses[identifier].(*types.Var)
	if !ok {
		return 0, diag.Errorf("struct literal key %q does not resolve to a field", identifier.Name)
	}
	for index := 0; index < structure.NumFields(); index++ {
		if structure.Field(index) == field {
			return index, nil
		}
	}
	return 0, diag.Errorf("struct literal key %q is not a field of %s", identifier.Name, structure)
}

func EvalStaticInitializer(expression ast.Expr, info *types.Info, globals map[*types.Var]constant.Value) (constant.Value, error) {
	expression = unparen(expression)
	if value, ok := info.Types[expression]; ok && value.Value != nil {
		return value.Value, nil
	}
	switch expression := expression.(type) {
	case *ast.Ident:
		switch object := info.Uses[expression].(type) {
		case *types.Const:
			return object.Val(), nil
		case *types.Var:
			if value, ok := globals[object]; ok {
				return value, nil
			}
		}
	case *ast.SelectorExpr:
		if object, ok := info.Uses[expression.Sel].(*types.Var); ok {
			if value, found := globals[object]; found {
				return value, nil
			}
		}
	case *ast.ParenExpr:
		return EvalStaticInitializer(expression.X, info, globals)
	case *ast.UnaryExpr:
		value, err := EvalStaticInitializer(expression.X, info, globals)
		if err != nil {
			return nil, err
		}
		if expression.Op == token.ADD || expression.Op == token.SUB || expression.Op == token.NOT || expression.Op == token.XOR {
			return normalizeExpressionConstant(constant.UnaryOp(expression.Op, value, 0), expression, info), nil
		}
	case *ast.BinaryExpr:
		left, err := EvalStaticInitializer(expression.X, info, globals)
		if err != nil {
			return nil, err
		}
		right, err := EvalStaticInitializer(expression.Y, info, globals)
		if err != nil {
			return nil, err
		}
		switch expression.Op {
		case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			return constant.MakeBool(constant.Compare(left, expression.Op, right)), nil
		case token.LAND:
			if left.Kind() == constant.Bool && right.Kind() == constant.Bool {
				return constant.MakeBool(constant.BoolVal(left) && constant.BoolVal(right)), nil
			}
			return nil, diag.Errorf("logical && operands must be boolean")
		case token.LOR:
			if left.Kind() == constant.Bool && right.Kind() == constant.Bool {
				return constant.MakeBool(constant.BoolVal(left) || constant.BoolVal(right)), nil
			}
			return nil, diag.Errorf("logical || operands must be boolean")
		}
		var value constant.Value
		if expression.Op == token.SHL || expression.Op == token.SHR {
			shift, ok := constant.Uint64Val(constant.ToInt(right))
			if !ok {
				return nil, diag.Errorf("shift count is not representable as uint64")
			}
			value = constant.Shift(left, expression.Op, uint(shift))
		} else {
			value = constant.BinaryOp(left, expression.Op, right)
		}
		return normalizeExpressionConstant(value, expression, info), nil
	case *ast.CallExpr:
		if isGodebugSettingValueCall(expression, info) {
			return constant.MakeString(""), nil
		}
		if len(expression.Args) == 1 {
			if id, ok := unparen(expression.Fun).(*ast.Ident); ok && info.Uses[id] == types.Universe.Lookup("len") {
				arg, err := EvalStaticInitializer(expression.Args[0], info, globals)
				if err == nil && arg != nil && arg.Kind() == constant.String {
					return constant.MakeInt64(int64(len(constant.StringVal(arg)))), nil
				}
			}
			if function := info.Types[expression.Fun]; function.IsType() {
				value, err := EvalStaticInitializer(expression.Args[0], info, globals)
				if err != nil {
					return nil, err
				}
				return normalizeExpressionConstant(value, expression, info), nil
			}
		}
	}
	return nil, diag.Errorf("initializer expression %T is not a reproducible constant expression", expression)
}

func normalizeExpressionConstant(value constant.Value, expression ast.Expr, info *types.Info) constant.Value {
	if typed, ok := info.Types[expression]; ok {
		return NormalizeStaticConstant(value, typed.Type, nil)
	}
	return value
}

func NormalizeStaticConstant(value constant.Value, typ types.Type, sizes types.Sizes) constant.Value {
	typ = types.Unalias(typ)
	basic, ok := typ.Underlying().(*types.Basic)
	if !ok || basic.Info()&types.IsUntyped != 0 || basic.Info()&types.IsInteger == 0 || value.Kind() != constant.Int {
		return value
	}
	width := 0
	switch basic.Kind() {
	case types.Int8, types.Uint8:
		width = 8
	case types.Int16, types.Uint16:
		width = 16
	case types.Int32, types.Uint32:
		width = 32
	case types.Int64, types.Uint64:
		width = 64
	case types.Int, types.Uint, types.Uintptr:
		if sizes == nil {
			return value
		}
		width = int(sizes.Sizeof(typ) * 8)
	default:
		return value
	}
	integer := constant.ToInt(value)
	if integer.Kind() != constant.Int || width <= 0 {
		return value
	}
	n := staticBigInt(integer)
	if n == nil {
		return value
	}
	modulus := new(big.Int).Lsh(big.NewInt(1), uint(width))
	n.Mod(n, modulus)
	if basic.Info()&types.IsUnsigned == 0 {
		signBit := new(big.Int).Rsh(new(big.Int).Set(modulus), 1)
		if n.Cmp(signBit) >= 0 {
			n.Sub(n, modulus)
		}
	}
	return constant.Make(n)
}

func staticBigInt(value constant.Value) *big.Int {
	switch value := constant.Val(value).(type) {
	case int64:
		return big.NewInt(value)
	case *big.Int:
		return new(big.Int).Set(value)
	default:
		return nil
	}
}

func WriteGlobalScalar(data []byte, offset int, typ types.Type, value constant.Value, sizes types.Sizes) error {
	size := sizes.Sizeof(typ)
	if size <= 0 || size > 8 || offset < 0 || offset+int(size) > len(data) {
		return diag.Errorf("scalar initializer has unsupported size %d", size)
	}
	typ = types.Unalias(typ)
	basic, ok := typ.Underlying().(*types.Basic)
	if !ok {
		return diag.Errorf("scalar initializer has non-basic type %s", typ)
	}
	var bits uint64
	if basic.Info()&types.IsBoolean != 0 {
		if value.Kind() != constant.Bool {
			return diag.Errorf("boolean initializer has non-boolean value %s", value)
		}
		if constant.BoolVal(value) {
			bits = 1
		}
	} else if basic.Info()&types.IsUnsigned != 0 {
		var ok bool
		bits, ok = constant.Uint64Val(constant.ToInt(value))
		if !ok {
			return diag.Errorf("unsigned initializer %s is not representable as uint64", value)
		}
	} else {
		integer, ok := constant.Int64Val(constant.ToInt(value))
		if !ok {
			return diag.Errorf("signed initializer %s is not representable as int64", value)
		}
		bits = uint64(integer)
	}
	switch size {
	case 1:
		data[offset] = byte(bits)
	case 2:
		binary.LittleEndian.PutUint16(data[offset:], uint16(bits))
	case 4:
		binary.LittleEndian.PutUint32(data[offset:], uint32(bits))
	case 8:
		binary.LittleEndian.PutUint64(data[offset:], bits)
	default:
		return diag.Errorf("scalar initializer has unsupported size %d", size)
	}
	return nil
}

const (
	maxFoldedOnceTableBytes = mir.MaxRodataBlobBytes
	maxPureEvalSteps        = 500000
	maxPureCallDepth        = 8
)

func planSyncOnceFuncInitializer(plan *initPlan, variable *types.Var, expression ast.Expr, source *SourcePackage) error {
	call, ok := unparen(expression).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return diag.Errorf("func() initializer must be sync.OnceFunc(fn)")
	}
	sel, ok := unparen(call.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "OnceFunc" {
		return diag.Errorf("func() initializer must be sync.OnceFunc(fn)")
	}
	fnObj, ok := source.TypesInfo.Uses[sel.Sel].(*types.Func)
	if !ok || fnObj.Pkg() == nil || fnObj.Pkg().Path() != "sync" {
		return diag.Errorf("func() initializer must call sync.OnceFunc")
	}
	body, fnSrc, err := resolvePureOnceFuncBody(call.Args[0], source, plan.shared)
	if err != nil {
		return err
	}
	if err := evalPureOnceFuncAST(plan, body, fnSrc, plan.shared); err != nil {
		return err
	}
	plan.foldedOnceFuncs[variable] = true
	return nil
}

func applyInitSyncOnceDo(plan *initPlan, expr ast.Expr, source *SourcePackage) error {
	call, ok := unparen(expr).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return diag.Errorf("init call is not sync.Once.Do")
	}
	sel, ok := unparen(call.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Do" {
		return diag.Errorf("init call is not sync.Once.Do")
	}
	fnObj, ok := source.TypesInfo.Uses[sel.Sel].(*types.Func)
	if !ok || fnObj.Pkg() == nil || fnObj.Pkg().Path() != "sync" {
		return diag.Errorf("init call is not (*sync.Once).Do")
	}
	onceVar, ok := lookupVarRef(sel.X, source.TypesInfo)
	if !ok || onceVar.Pkg() != source.Types || !IsSyncOnceType(onceVar.Type()) {
		return diag.Errorf("sync.Once.Do receiver must be a package-level sync.Once")
	}
	body, fnSrc, err := resolvePureOnceFuncBody(call.Args[0], source, plan.shared)
	if err != nil {
		return err
	}
	if err := evalPureOnceFuncAST(plan, body, fnSrc, plan.shared); err != nil {
		return err
	}
	plan.foldedSyncOnce[onceVar] = true
	return nil
}

func evalPureOnceFuncIR(plan *initPlan, cb *mir.Func, shared *initSharedState) error {
	if plan == nil || cb == nil || cb.Source == nil || cb.Syntax == nil {
		return diag.Errorf("sync.Once callback has no source AST")
	}
	var body *ast.BlockStmt
	switch s := cb.Syntax.(type) {
	case *ast.FuncDecl:
		if s.Type != nil && (s.Type.Params != nil && len(s.Type.Params.List) > 0 || s.Type.Results != nil && len(s.Type.Results.List) > 0) {
			return diag.Errorf("sync.Once callback must take no parameters and return no values")
		}
		body = s.Body
	case *ast.FuncLit:
		body = s.Body
	default:
		return diag.Errorf("sync.Once callback has unsupported syntax %T", cb.Syntax)
	}
	if body == nil {
		return diag.Errorf("sync.Once callback has no body")
	}
	var cbSrc *SourcePackage
	if cb.Source != nil && cb.Source.Types != nil && shared != nil {
		cbSrc = shared.sources[cb.Source.Types]
	}
	return evalPureOnceFuncAST(plan, body, cbSrc, shared)
}

func resolvePureOnceFuncBody(arg ast.Expr, src *SourcePackage, shared *initSharedState) (*ast.BlockStmt, *SourcePackage, error) {
	arg = unparen(arg)
	if lit, ok := arg.(*ast.FuncLit); ok && lit.Body != nil {
		return lit.Body, src, nil
	}
	var fnObj *types.Func
	switch e := arg.(type) {
	case *ast.Ident:
		fnObj, _ = src.TypesInfo.Uses[e].(*types.Func)
	case *ast.SelectorExpr:
		fnObj, _ = src.TypesInfo.Uses[e.Sel].(*types.Func)
	}
	if fnObj == nil {
		return nil, nil, diag.Errorf("sync.Once callback must be a static function or function literal")
	}
	decl, fnSrc := findFuncDeclInSources(fnObj, src, shared)
	if decl == nil || decl.Body == nil {
		return nil, nil, diag.Errorf("sync.Once callback %s has no inspectable source body", fnObj.Name())
	}
	return decl.Body, fnSrc, nil
}

func findFuncDeclInSources(fnObj *types.Func, cur *SourcePackage, shared *initSharedState) (*ast.FuncDecl, *SourcePackage) {
	if fnObj == nil {
		return nil, nil
	}
	targetSrc := cur
	if fnObj.Pkg() != nil && (cur == nil || cur.Types != fnObj.Pkg()) {
		if shared != nil && shared.sources != nil {
			targetSrc = shared.sources[fnObj.Pkg()]
		} else {
			targetSrc = nil
		}
	}
	if targetSrc == nil || targetSrc.TypesInfo == nil {
		return nil, nil
	}
	for _, f := range targetSrc.Syntax {
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if ok && targetSrc.TypesInfo.Defs[fd.Name] == fnObj {
				return fd, targetSrc
			}
		}
	}
	return nil, nil
}

type pureValKind uint8

const (
	pureValScalar pureValKind = iota
	pureValMem
	pureValPtr
	pureValFunc
	pureValStringSlice
	pureValStringMap
)

type pureVal struct {
	kind     pureValKind
	typ      types.Type
	cval     constant.Value
	bytes    []byte
	elemType types.Type
	funcExpr ast.Expr
	strSlice []string
	strMap   *mir.RodataStringMapInfo
}

type pureFlow uint8

const (
	pureFlowNone pureFlow = iota
	pureFlowBreak
	pureFlowContinue
	pureFlowReturn
)

type pureInitEval struct {
	plan     *initPlan
	shared   *initSharedState
	src      *SourcePackage
	steps    int
	depth    int
	scopes   []map[*types.Var]*pureVal
	gBytes   map[*types.Var][]byte
	gConst   map[*types.Var]constant.Value
	gPtrs    map[*types.Var]*rodataPtrAlloc
	gFuncs   map[*types.Var]ast.Expr
	gStrMaps map[*types.Var]*mir.RodataStringMapInfo
	written  map[*types.Var]bool
	retVals  []pureVal
}

func evalPureOnceFuncAST(plan *initPlan, body *ast.BlockStmt, src *SourcePackage, shared *initSharedState) error {
	if plan == nil || body == nil || src == nil || src.TypesInfo == nil || src.TypesSizes == nil {
		return diag.Errorf("pure once evaluator missing package metadata")
	}
	ev := &pureInitEval{
		plan:     plan,
		shared:   shared,
		src:      src,
		gBytes:   make(map[*types.Var][]byte),
		gConst:   make(map[*types.Var]constant.Value),
		gPtrs:    make(map[*types.Var]*rodataPtrAlloc),
		gFuncs:   make(map[*types.Var]ast.Expr),
		gStrMaps: make(map[*types.Var]*mir.RodataStringMapInfo),
		written:  make(map[*types.Var]bool),
	}
	ev.pushScope()
	defer ev.popScope()
	if _, err := ev.execStmts(body.List); err != nil {
		return err
	}
	// Commit staged writes transactionally.
	for v := range ev.written {
		if raw, ok := ev.gBytes[v]; ok {
			plan.values[v] = append([]byte(nil), raw...)
			delete(plan.unsupported, v)
		}
		if cv, ok := ev.gConst[v]; ok {
			plan.constants[v] = cv
			delete(plan.unsupported, v)
		}
		if pa, ok := ev.gPtrs[v]; ok {
			plan.memPtrs[v] = pa
			delete(plan.unsupported, v)
		}
		if fnExpr, ok := ev.gFuncs[v]; ok {
			plan.hydratedFuncGlobals[v] = fnExpr
			delete(plan.unsupported, v)
		}
		if sm, ok := ev.gStrMaps[v]; ok {
			plan.stringMaps[v] = sm
			delete(plan.unsupported, v)
		}
	}
	return nil
}

func (e *pureInitEval) tick() error {
	e.steps++
	if e.steps > maxPureEvalSteps {
		return diag.Errorf("pure sync.Once initializer exceeded %d evaluation steps", maxPureEvalSteps)
	}
	return nil
}

func (e *pureInitEval) pushScope() {
	e.scopes = append(e.scopes, make(map[*types.Var]*pureVal))
}

func (e *pureInitEval) popScope() {
	if len(e.scopes) > 0 {
		e.scopes = e.scopes[:len(e.scopes)-1]
	}
}

func (e *pureInitEval) lookupLocal(v *types.Var) (*pureVal, bool) {
	for i := len(e.scopes) - 1; i >= 0; i-- {
		if pv, ok := e.scopes[i][v]; ok {
			return pv, true
		}
	}
	return nil, false
}

func (e *pureInitEval) defineLocal(v *types.Var, val pureVal) {
	cp := val
	if val.kind == pureValMem && len(val.bytes) > 0 {
		cp.bytes = append([]byte(nil), val.bytes...)
	}
	e.scopes[len(e.scopes)-1][v] = &cp
}

func (e *pureInitEval) zeroVal(typ types.Type) (pureVal, error) {
	if mir.IsScalar(typ) {
		return pureVal{kind: pureValScalar, typ: typ, cval: zeroStaticConstant(typ)}, nil
	}
	if mir.IsStringType(typ) {
		return pureVal{kind: pureValScalar, typ: typ, cval: constant.MakeString("")}, nil
	}
	if mir.IsMemoryType(typ) {
		sz := e.src.TypesSizes.Sizeof(typ)
		if sz < 0 || sz > maxFoldedOnceTableBytes {
			return pureVal{}, diag.Errorf("value of type %s exceeds %d-byte pure init limit", typ, maxFoldedOnceTableBytes)
		}
		return pureVal{kind: pureValMem, typ: typ, bytes: make([]byte, int(sz))}, nil
	}
	return pureVal{}, diag.Errorf("unsupported type %s in pure sync.Once initializer", typ)
}

func (e *pureInitEval) ensureGlobalBytes(v *types.Var) ([]byte, error) {
	if raw, ok := e.gBytes[v]; ok {
		return raw, nil
	}
	if !mir.IsMemoryType(v.Type()) {
		return nil, diag.Errorf("global %s of type %s is not a supported memory type", v.Name(), v.Type())
	}
	sz := e.src.TypesSizes.Sizeof(v.Type())
	if sz <= 0 || sz > maxFoldedOnceTableBytes {
		return nil, diag.Errorf("global %s size %d exceeds %d-byte .rodata folding limit", v.Name(), sz, maxFoldedOnceTableBytes)
	}
	var raw []byte
	if existing, ok := e.plan.values[v]; ok && len(existing) == int(sz) {
		raw = append([]byte(nil), existing...)
	} else {
		raw = make([]byte, int(sz))
	}
	e.gBytes[v] = raw
	return raw, nil
}

func (e *pureInitEval) readMemScalar(raw []byte, off int, typ types.Type) (constant.Value, error) {
	sz := int(e.src.TypesSizes.Sizeof(typ))
	if sz <= 0 || sz > 8 || off < 0 || off+sz > len(raw) {
		return nil, diag.Errorf("scalar read out of bounds")
	}
	var bits uint64
	switch sz {
	case 1:
		bits = uint64(raw[off])
	case 2:
		bits = uint64(binary.LittleEndian.Uint16(raw[off:]))
	case 4:
		bits = uint64(binary.LittleEndian.Uint32(raw[off:]))
	case 8:
		bits = binary.LittleEndian.Uint64(raw[off:])
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return nil, diag.Errorf("non-basic scalar type %s", typ)
	}
	if basic.Info()&types.IsBoolean != 0 {
		return constant.MakeBool(bits != 0), nil
	}
	if basic.Info()&types.IsUnsigned != 0 {
		return constant.MakeUint64(bits), nil
	}
	var iv int64
	switch sz {
	case 1:
		iv = int64(int8(bits))
	case 2:
		iv = int64(int16(bits))
	case 4:
		iv = int64(int32(bits))
	case 8:
		iv = int64(bits)
	}
	return constant.MakeInt64(iv), nil
}

func (e *pureInitEval) execStmts(stmts []ast.Stmt) (pureFlow, error) {
	for _, s := range stmts {
		if err := e.tick(); err != nil {
			return pureFlowNone, err
		}
		flow, err := e.execStmt(s)
		if err != nil || flow != pureFlowNone {
			return flow, err
		}
	}
	return pureFlowNone, nil
}

func (e *pureInitEval) execStmt(stmt ast.Stmt) (pureFlow, error) {
	if stmt == nil {
		return pureFlowNone, nil
	}
	switch s := stmt.(type) {
	case *ast.EmptyStmt:
		return pureFlowNone, nil
	case *ast.BlockStmt:
		e.pushScope()
		defer e.popScope()
		return e.execStmts(s.List)
	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return pureFlowNone, diag.Errorf("unsupported declaration in pure sync.Once")
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for i, name := range vs.Names {
				v, ok := e.src.TypesInfo.Defs[name].(*types.Var)
				if !ok {
					continue
				}
				var val pureVal
				var err error
				if i < len(vs.Values) {
					val, err = e.evalExpr(vs.Values[i])
				} else {
					val, err = e.zeroVal(v.Type())
				}
				if err != nil {
					return pureFlowNone, err
				}
				e.defineLocal(v, val)
			}
		}
		return pureFlowNone, nil
	case *ast.AssignStmt:
		return pureFlowNone, e.execAssign(s)
	case *ast.IncDecStmt:
		val, err := e.evalExpr(s.X)
		if err != nil || val.kind != pureValScalar || val.cval.Kind() != constant.Int {
			return pureFlowNone, diag.Errorf("unsupported inc/dec operand in pure sync.Once")
		}
		op := token.ADD
		if s.Tok == token.DEC {
			op = token.SUB
		}
		next := NormalizeStaticConstant(constant.BinaryOp(val.cval, op, constant.MakeInt64(1)), val.typ, e.src.TypesSizes)
		return pureFlowNone, e.assignTarget(s.X, pureVal{kind: pureValScalar, typ: val.typ, cval: next})
	case *ast.IfStmt:
		e.pushScope()
		defer e.popScope()
		if s.Init != nil {
			if _, err := e.execStmt(s.Init); err != nil {
				return pureFlowNone, err
			}
		}
		cond, err := e.evalExpr(s.Cond)
		if err != nil || cond.kind != pureValScalar || cond.cval.Kind() != constant.Bool {
			return pureFlowNone, diag.Errorf("non-boolean if condition in pure sync.Once")
		}
		if constant.BoolVal(cond.cval) {
			return e.execStmt(s.Body)
		}
		if s.Else != nil {
			return e.execStmt(s.Else)
		}
		return pureFlowNone, nil
	case *ast.ForStmt:
		e.pushScope()
		defer e.popScope()
		if s.Init != nil {
			if _, err := e.execStmt(s.Init); err != nil {
				return pureFlowNone, err
			}
		}
		for {
			if err := e.tick(); err != nil {
				return pureFlowNone, err
			}
			if s.Cond != nil {
				cond, err := e.evalExpr(s.Cond)
				if err != nil || cond.kind != pureValScalar || cond.cval.Kind() != constant.Bool {
					return pureFlowNone, diag.Errorf("non-boolean for condition in pure sync.Once")
				}
				if !constant.BoolVal(cond.cval) {
					break
				}
			}
			flow, err := e.execStmt(s.Body)
			if err != nil {
				return pureFlowNone, err
			}
			if flow == pureFlowReturn {
				return pureFlowReturn, nil
			}
			if flow == pureFlowBreak {
				break
			}
			if s.Post != nil {
				if _, err := e.execStmt(s.Post); err != nil {
					return pureFlowNone, err
				}
			}
		}
		return pureFlowNone, nil
	case *ast.RangeStmt:
		return e.execRange(s)
	case *ast.SwitchStmt:
		return e.execSwitch(s)
	case *ast.BranchStmt:
		if s.Label != nil {
			return pureFlowNone, diag.Errorf("labeled branch not supported in pure sync.Once")
		}
		if s.Tok == token.BREAK {
			return pureFlowBreak, nil
		}
		if s.Tok == token.CONTINUE {
			return pureFlowContinue, nil
		}
		return pureFlowNone, diag.Errorf("unsupported branch %s in pure sync.Once", s.Tok)
	case *ast.ReturnStmt:
		e.retVals = e.retVals[:0]
		for _, r := range s.Results {
			v, err := e.evalExpr(r)
			if err != nil {
				return pureFlowNone, err
			}
			e.retVals = append(e.retVals, v)
		}
		return pureFlowReturn, nil
	case *ast.ExprStmt:
		_, err := e.evalExpr(s.X)
		return pureFlowNone, err
	default:
		return pureFlowNone, diag.Errorf("unsupported statement %T in pure sync.Once", stmt)
	}
}

func (e *pureInitEval) execRange(s *ast.RangeStmt) (pureFlow, error) {
	e.pushScope()
	defer e.popScope()
	xType := e.src.TypesInfo.TypeOf(s.X)
	if xType == nil {
		return pureFlowNone, diag.Errorf("range expression has no type")
	}
	var count int64
	var xVal pureVal
	var isArr, isStr, isStrSlice bool
	switch u := types.Unalias(xType).Underlying().(type) {
	case *types.Array:
		count = u.Len()
		isArr = true
		var err error
		if s.Value != nil {
			xVal, err = e.evalExpr(s.X)
			if err != nil {
				return pureFlowNone, err
			}
		}
	case *types.Slice:
		if !mir.IsStringType(u.Elem()) {
			return pureFlowNone, diag.Errorf("unsupported slice range type %s in pure sync.Once", xType)
		}
		v, err := e.evalExpr(s.X)
		if err != nil || v.kind != pureValStringSlice {
			return pureFlowNone, diag.Errorf("range string slice is not constant")
		}
		xVal = v
		isStrSlice = true
		count = int64(len(v.strSlice))
	case *types.Basic:
		if u.Info()&types.IsInteger != 0 {
			v, err := e.evalExpr(s.X)
			if err != nil || v.kind != pureValScalar {
				return pureFlowNone, diag.Errorf("range integer bound is not constant")
			}
			n, ok := constant.Int64Val(constant.ToInt(v.cval))
			if !ok || n < 0 {
				return pureFlowNone, diag.Errorf("invalid range integer bound")
			}
			count = n
		} else if u.Info()&types.IsString != 0 {
			v, err := e.evalExpr(s.X)
			if err != nil || v.kind != pureValScalar || v.cval.Kind() != constant.String {
				return pureFlowNone, diag.Errorf("range string is not constant")
			}
			xVal = v
			isStr = true
			count = int64(len(constant.StringVal(v.cval)))
		} else {
			return pureFlowNone, diag.Errorf("unsupported range type %s", xType)
		}
	default:
		return pureFlowNone, diag.Errorf("unsupported range type %s in pure sync.Once", xType)
	}
	var keyVar, valVar *types.Var
	if id, ok := s.Key.(*ast.Ident); ok && id.Name != "_" {
		if s.Tok == token.DEFINE {
			keyVar, _ = e.src.TypesInfo.Defs[id].(*types.Var)
		} else {
			keyVar, _ = e.src.TypesInfo.Uses[id].(*types.Var)
		}
	}
	if id, ok := s.Value.(*ast.Ident); ok && id.Name != "_" {
		if s.Tok == token.DEFINE {
			valVar, _ = e.src.TypesInfo.Defs[id].(*types.Var)
		} else {
			valVar, _ = e.src.TypesInfo.Uses[id].(*types.Var)
		}
	}
	for i := int64(0); i < count; i++ {
		if err := e.tick(); err != nil {
			return pureFlowNone, err
		}
		if keyVar != nil {
			kv := pureVal{kind: pureValScalar, typ: keyVar.Type(), cval: NormalizeStaticConstant(constant.MakeInt64(i), keyVar.Type(), e.src.TypesSizes)}
			if s.Tok == token.DEFINE {
				e.defineLocal(keyVar, kv)
			} else if err := e.assignTarget(s.Key, kv); err != nil {
				return pureFlowNone, err
			}
		}
		if valVar != nil {
			var vv pureVal
			if isArr {
				arr, ok := types.Unalias(xType).Underlying().(*types.Array)
				if !ok {
					return pureFlowNone, diag.Errorf("range value has non-array type %s", xType)
				}
				stride := int(e.src.TypesSizes.Sizeof(arr.Elem()))
				off := int(i) * stride
				if mir.IsScalar(arr.Elem()) {
					cv, err := e.readMemScalar(xVal.bytes, off, arr.Elem())
					if err != nil {
						return pureFlowNone, err
					}
					vv = pureVal{kind: pureValScalar, typ: arr.Elem(), cval: cv}
				} else {
					vv = pureVal{kind: pureValMem, typ: arr.Elem(), bytes: append([]byte(nil), xVal.bytes[off:off+stride]...)}
				}
			} else if isStr {
				str := constant.StringVal(xVal.cval)
				vv = pureVal{kind: pureValScalar, typ: types.Typ[types.Rune], cval: constant.MakeInt64(int64(str[i]))}
			} else if isStrSlice {
				vv = pureVal{kind: pureValScalar, typ: types.Typ[types.String], cval: constant.MakeString(xVal.strSlice[i])}
			}
			if s.Tok == token.DEFINE {
				e.defineLocal(valVar, vv)
			} else if err := e.assignTarget(s.Value, vv); err != nil {
				return pureFlowNone, err
			}
		}
		flow, err := e.execStmt(s.Body)
		if err != nil {
			return pureFlowNone, err
		}
		if flow == pureFlowReturn {
			return pureFlowReturn, nil
		}
		if flow == pureFlowBreak {
			break
		}
	}
	return pureFlowNone, nil
}

func (e *pureInitEval) execSwitch(s *ast.SwitchStmt) (pureFlow, error) {
	e.pushScope()
	defer e.popScope()
	if s.Init != nil {
		if _, err := e.execStmt(s.Init); err != nil {
			return pureFlowNone, err
		}
	}
	var tag pureVal
	hasTag := s.Tag != nil
	if hasTag {
		var err error
		tag, err = e.evalExpr(s.Tag)
		if err != nil || tag.kind != pureValScalar {
			return pureFlowNone, diag.Errorf("unsupported switch tag in pure sync.Once")
		}
	}
	var defaultClause *ast.CaseClause
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CaseClause)
		if !ok {
			continue
		}
		if len(cc.List) == 0 {
			defaultClause = cc
			continue
		}
		matched := false
		for _, expr := range cc.List {
			cv, err := e.evalExpr(expr)
			if err != nil || cv.kind != pureValScalar {
				return pureFlowNone, diag.Errorf("unsupported switch case in pure sync.Once")
			}
			if hasTag {
				if constant.Compare(tag.cval, token.EQL, cv.cval) {
					matched = true
					break
				}
			} else if cv.cval.Kind() == constant.Bool && constant.BoolVal(cv.cval) {
				matched = true
				break
			}
		}
		if matched {
			flow, err := e.execStmts(cc.Body)
			if flow == pureFlowBreak {
				return pureFlowNone, err
			}
			return flow, err
		}
	}
	if defaultClause != nil {
		flow, err := e.execStmts(defaultClause.Body)
		if flow == pureFlowBreak {
			return pureFlowNone, err
		}
		return flow, err
	}
	return pureFlowNone, nil
}

func (e *pureInitEval) execAssign(s *ast.AssignStmt) error {
	if len(s.Lhs) != len(s.Rhs) {
		return diag.Errorf("multi-return assignment not supported in pure sync.Once")
	}
	rhsVals := make([]pureVal, len(s.Rhs))
	for i, r := range s.Rhs {
		v, err := e.evalExpr(r)
		if err != nil {
			return err
		}
		rhsVals[i] = v
	}
	if s.Tok == token.DEFINE {
		for i, lhs := range s.Lhs {
			id, ok := unparen(lhs).(*ast.Ident)
			if !ok {
				return diag.Errorf("short var decl target must be identifier")
			}
			if id.Name == "_" {
				continue
			}
			v, ok := e.src.TypesInfo.Defs[id].(*types.Var)
			if !ok {
				v, ok = e.src.TypesInfo.Uses[id].(*types.Var)
			}
			if !ok {
				return diag.Errorf("unresolved var %s", id.Name)
			}
			val := rhsVals[i]
			if mir.IsScalar(v.Type()) && val.kind == pureValScalar {
				val.typ = v.Type()
				val.cval = NormalizeStaticConstant(val.cval, v.Type(), e.src.TypesSizes)
			}
			e.defineLocal(v, val)
		}
		return nil
	}
	if s.Tok != token.ASSIGN {
		op := compoundAssignOp(s.Tok)
		if op == token.ILLEGAL || len(s.Lhs) != 1 {
			return diag.Errorf("unsupported compound assignment %s", s.Tok)
		}
		cur, err := e.evalExpr(s.Lhs[0])
		if err != nil || cur.kind != pureValScalar || rhsVals[0].kind != pureValScalar {
			return diag.Errorf("compound assignment requires scalar operands")
		}
		res, err := evalPureBinaryOp(op, cur.cval, rhsVals[0].cval, cur.typ, e.src.TypesSizes)
		if err != nil {
			return err
		}
		return e.assignTarget(s.Lhs[0], pureVal{kind: pureValScalar, typ: cur.typ, cval: res})
	}
	for i, lhs := range s.Lhs {
		if id, ok := unparen(lhs).(*ast.Ident); ok && id.Name == "_" {
			continue
		}
		if err := e.assignTarget(lhs, rhsVals[i]); err != nil {
			return err
		}
	}
	return nil
}

func compoundAssignOp(tok token.Token) token.Token {
	switch tok {
	case token.ADD_ASSIGN:
		return token.ADD
	case token.SUB_ASSIGN:
		return token.SUB
	case token.MUL_ASSIGN:
		return token.MUL
	case token.QUO_ASSIGN:
		return token.QUO
	case token.REM_ASSIGN:
		return token.REM
	case token.AND_ASSIGN:
		return token.AND
	case token.OR_ASSIGN:
		return token.OR
	case token.XOR_ASSIGN:
		return token.XOR
	case token.SHL_ASSIGN:
		return token.SHL
	case token.SHR_ASSIGN:
		return token.SHR
	case token.AND_NOT_ASSIGN:
		return token.AND_NOT
	default:
		return token.ILLEGAL
	}
}

func (e *pureInitEval) resolveLValue(expr ast.Expr) (buf []byte, off int, typ types.Type, globalVar *types.Var, localVar *types.Var, err error) {
	expr = unparen(expr)
	switch x := expr.(type) {
	case *ast.Ident:
		v, ok := e.src.TypesInfo.Uses[x].(*types.Var)
		if !ok {
			return nil, 0, nil, nil, nil, diag.Errorf("unresolved assignment target %s", x.Name)
		}
		if pv, ok := e.lookupLocal(v); ok {
			if pv.kind == pureValMem {
				return pv.bytes, 0, v.Type(), nil, v, nil
			}
			if pv.kind == pureValPtr && pv.bytes != nil {
				return pv.bytes, 0, pv.elemType, nil, v, nil
			}
			return nil, 0, v.Type(), nil, v, nil
		}
		if v.Pkg() != e.src.Types || v.IsField() {
			return nil, 0, nil, nil, nil, diag.Errorf("cannot write to external variable %s in pure sync.Once", v.Name())
		}
		if isReadOnlyMemPtrGlobalType(v.Type()) {
			if pa, ok := e.gPtrs[v]; ok && pa != nil && pa.data != nil {
				return pa.data, 0, pa.elemType, v, nil, nil
			}
			return nil, 0, v.Type(), v, nil, nil
		}
		if isHydratedFuncGlobalType(v.Type()) || IsReadOnlyStringMapGlobalType(v.Type()) {
			return nil, 0, v.Type(), v, nil, nil
		}
		raw, err := e.ensureGlobalBytes(v)
		if err != nil {
			return nil, 0, nil, nil, nil, err
		}
		return raw, 0, v.Type(), v, nil, nil
	case *ast.StarExpr:
		baseBuf, baseOff, baseTyp, gv, lv, err := e.resolveLValue(x.X)
		if err != nil || baseBuf == nil {
			return nil, 0, nil, nil, nil, diag.Errorf("dereferenced target is not addressable memory")
		}
		return baseBuf, baseOff, baseTyp, gv, lv, nil
	case *ast.IndexExpr:
		baseBuf, baseOff, baseTyp, gv, lv, err := e.resolveLValue(x.X)
		if err != nil || baseBuf == nil {
			return nil, 0, nil, nil, nil, diag.Errorf("indexed target is not addressable memory")
		}
		arr, ok := types.Unalias(baseTyp).Underlying().(*types.Array)
		if !ok {
			return nil, 0, nil, nil, nil, diag.Errorf("indexed target type %s is not a fixed array", baseTyp)
		}
		idxVal, err := e.evalExpr(x.Index)
		if err != nil || idxVal.kind != pureValScalar {
			return nil, 0, nil, nil, nil, diag.Errorf("array index is not a scalar")
		}
		idx, ok := constant.Int64Val(constant.ToInt(idxVal.cval))
		if !ok || idx < 0 || idx >= arr.Len() {
			return nil, 0, nil, nil, nil, diag.Errorf("array index %d out of bounds [0, %d)", idx, arr.Len())
		}
		stride := int(e.src.TypesSizes.Sizeof(arr.Elem()))
		return baseBuf, baseOff + int(idx)*stride, arr.Elem(), gv, lv, nil
	case *ast.SelectorExpr:
		baseBuf, baseOff, baseTyp, gv, lv, err := e.resolveLValue(x.X)
		if err != nil || baseBuf == nil {
			return nil, 0, nil, nil, nil, diag.Errorf("selector target is not addressable memory")
		}
		st, ok := types.Unalias(baseTyp).Underlying().(*types.Struct)
		if !ok {
			return nil, 0, nil, nil, nil, diag.Errorf("selector target type %s is not a struct", baseTyp)
		}
		idx, err := staticStructFieldIndex(x.Sel, st, e.src.TypesInfo)
		if err != nil {
			return nil, 0, nil, nil, nil, err
		}
		offsets := e.src.TypesSizes.Offsetsof(mir.StructFields(st))
		return baseBuf, baseOff + int(offsets[idx]), st.Field(idx).Type(), gv, lv, nil
	default:
		return nil, 0, nil, nil, nil, diag.Errorf("unsupported assignment target %T in pure sync.Once", expr)
	}
}

func (e *pureInitEval) assignTarget(lhs ast.Expr, val pureVal) error {
	if idxExpr, ok := unparen(lhs).(*ast.IndexExpr); ok {
		if id, ok := unparen(idxExpr.X).(*ast.Ident); ok {
			if mapVar, ok := e.src.TypesInfo.Uses[id].(*types.Var); ok && mapVar.Pkg() == e.src.Types && IsReadOnlyStringMapGlobalType(mapVar.Type()) {
				sm := e.gStrMaps[mapVar]
				if sm == nil {
					sm = e.plan.stringMaps[mapVar]
				}
				if sm == nil {
					return diag.Errorf("map %s not initialized in pure sync.Once", mapVar.Name())
				}
				keyVal, err := e.evalExpr(idxExpr.Index)
				if err != nil || keyVal.kind != pureValScalar || keyVal.cval.Kind() != constant.String {
					return diag.Errorf("map key in pure sync.Once must be a constant string")
				}
				keyStr := constant.StringVal(keyVal.cval)
				if val.kind != pureValScalar {
					return diag.Errorf("map value in pure sync.Once must be a scalar or string")
				}
				var entry mir.RodataStringMapEntry
				entry.Key = keyStr
				if mir.IsStringType(sm.ValType) {
					if val.cval.Kind() != constant.String {
						return diag.Errorf("string map value is not a string")
					}
					entry.StrValue = constant.StringVal(val.cval)
				} else {
					bits, err := scalarConstantBits(val.cval, sm.ValType, e.src.TypesSizes)
					if err != nil {
						return err
					}
					entry.Value = bits
				}
				replaced := false
				for i := range sm.Entries {
					if sm.Entries[i].Key == keyStr {
						sm.Entries[i] = entry
						replaced = true
						break
					}
				}
				if !replaced {
					sm.Entries = append(sm.Entries, entry)
				}
				e.gStrMaps[mapVar] = sm
				e.written[mapVar] = true
				return nil
			}
		}
	}
	if id, ok := unparen(lhs).(*ast.Ident); ok {
		if v, ok := e.src.TypesInfo.Uses[id].(*types.Var); ok && v.Pkg() == e.src.Types && !v.IsField() {
			if val.kind == pureValPtr && isReadOnlyMemPtrGlobalType(v.Type()) {
				al := int(e.src.TypesSizes.Alignof(val.elemType))
				if al <= 0 || al > 8 {
					al = 1
				}
				e.gPtrs[v] = &rodataPtrAlloc{
					elemType: val.elemType,
					data:     append([]byte(nil), val.bytes...),
					align:    al,
				}
				e.written[v] = true
				return nil
			}
			if val.kind == pureValFunc && isHydratedFuncGlobalType(v.Type()) {
				e.gFuncs[v] = val.funcExpr
				e.written[v] = true
				return nil
			}
			if val.kind == pureValStringMap && IsReadOnlyStringMapGlobalType(v.Type()) {
				e.gStrMaps[v] = val.strMap
				e.written[v] = true
				return nil
			}
		}
	}
	buf, off, typ, gv, lv, err := e.resolveLValue(lhs)
	if err != nil {
		return err
	}
	if lv != nil && buf == nil {
		pv, _ := e.lookupLocal(lv)
		if mir.IsScalar(typ) && val.kind == pureValScalar {
			pv.cval = NormalizeStaticConstant(val.cval, typ, e.src.TypesSizes)
			pv.typ = typ
			return nil
		}
		if val.kind == pureValPtr {
			*pv = val
			return nil
		}
		return diag.Errorf("cannot assign non-scalar to local scalar %s", lv.Name())
	}
	if mir.IsScalar(typ) {
		if val.kind != pureValScalar {
			return diag.Errorf("cannot assign non-scalar to scalar target")
		}
		norm := NormalizeStaticConstant(val.cval, typ, e.src.TypesSizes)
		if err := WriteGlobalScalar(buf, off, typ, norm, e.src.TypesSizes); err != nil {
			return err
		}
		if gv != nil {
			e.written[gv] = true
			if off == 0 && mir.IsScalar(gv.Type()) {
				e.gConst[gv] = norm
			}
		}
		return nil
	}
	if val.kind != pureValMem {
		return diag.Errorf("cannot assign scalar to aggregate target")
	}
	sz := int(e.src.TypesSizes.Sizeof(typ))
	if len(val.bytes) != sz || off < 0 || off+sz > len(buf) {
		return diag.Errorf("aggregate assignment size mismatch")
	}
	copy(buf[off:off+sz], val.bytes)
	if gv != nil {
		e.written[gv] = true
	}
	return nil
}

func (e *pureInitEval) evalExpr(expr ast.Expr) (pureVal, error) {
	if err := e.tick(); err != nil {
		return pureVal{}, err
	}
	expr = unparen(expr)
	if tv, ok := e.src.TypesInfo.Types[expr]; ok && tv.Value != nil {
		return pureVal{kind: pureValScalar, typ: tv.Type, cval: NormalizeStaticConstant(tv.Value, tv.Type, e.src.TypesSizes)}, nil
	}
	switch x := expr.(type) {
	case *ast.FuncLit:
		return pureVal{kind: pureValFunc, typ: e.src.TypesInfo.TypeOf(x), funcExpr: x}, nil
	case *ast.Ident:
		switch obj := e.src.TypesInfo.Uses[x].(type) {
		case *types.Func:
			return pureVal{kind: pureValFunc, typ: obj.Type(), funcExpr: x}, nil
		case *types.Const:
			return pureVal{kind: pureValScalar, typ: obj.Type(), cval: obj.Val()}, nil
		case *types.Var:
			if pv, ok := e.lookupLocal(obj); ok {
				return *pv, nil
			}
			if pa, ok := e.gPtrs[obj]; ok && pa != nil {
				return pureVal{kind: pureValPtr, typ: obj.Type(), elemType: pa.elemType, bytes: pa.data}, nil
			}
			if pa, ok := e.plan.memPtrs[obj]; ok && pa != nil {
				return pureVal{kind: pureValPtr, typ: obj.Type(), elemType: pa.elemType, bytes: pa.data}, nil
			}
			if cv, ok := e.gConst[obj]; ok {
				return pureVal{kind: pureValScalar, typ: obj.Type(), cval: cv}, nil
			}
			if raw, ok := e.gBytes[obj]; ok {
				if mir.IsScalar(obj.Type()) {
					cv, err := e.readMemScalar(raw, 0, obj.Type())
					if err != nil {
						return pureVal{}, err
					}
					return pureVal{kind: pureValScalar, typ: obj.Type(), cval: cv}, nil
				}
				return pureVal{kind: pureValMem, typ: obj.Type(), bytes: raw}, nil
			}
			if cv, ok := e.plan.constants[obj]; ok {
				return pureVal{kind: pureValScalar, typ: obj.Type(), cval: cv}, nil
			}
			if raw, ok := e.plan.values[obj]; ok {
				if mir.IsScalar(obj.Type()) {
					cv, err := e.readMemScalar(raw, 0, obj.Type())
					if err != nil {
						return pureVal{}, err
					}
					return pureVal{kind: pureValScalar, typ: obj.Type(), cval: cv}, nil
				}
				return pureVal{kind: pureValMem, typ: obj.Type(), bytes: raw}, nil
			}
			if obj.Pkg() == e.src.Types && mir.IsMemoryType(obj.Type()) {
				raw, err := e.ensureGlobalBytes(obj)
				if err != nil {
					return pureVal{}, err
				}
				if mir.IsScalar(obj.Type()) {
					cv, err := e.readMemScalar(raw, 0, obj.Type())
					if err != nil {
						return pureVal{}, err
					}
					return pureVal{kind: pureValScalar, typ: obj.Type(), cval: cv}, nil
				}
				return pureVal{kind: pureValMem, typ: obj.Type(), bytes: raw}, nil
			}
		}
		return pureVal{}, diag.Errorf("unresolved identifier %s in pure sync.Once", x.Name)
	case *ast.SelectorExpr:
		if obj, ok := e.src.TypesInfo.Uses[x.Sel].(*types.Func); ok {
			return pureVal{kind: pureValFunc, typ: obj.Type(), funcExpr: x}, nil
		}
		if obj, ok := e.src.TypesInfo.Uses[x.Sel].(*types.Const); ok {
			return pureVal{kind: pureValScalar, typ: obj.Type(), cval: obj.Val()}, nil
		}
		if obj, ok := e.src.TypesInfo.Uses[x.Sel].(*types.Var); ok && !obj.IsField() {
			if cv, ok := e.plan.constants[obj]; ok {
				return pureVal{kind: pureValScalar, typ: obj.Type(), cval: cv}, nil
			}
			if obj.Pkg() != nil && obj.Pkg().Path() == "internal/cpu" && mir.IsBool(obj.Type()) {
				return pureVal{kind: pureValScalar, typ: obj.Type(), cval: constant.MakeBool(false)}, nil
			}
		}
		if ft := e.src.TypesInfo.TypeOf(x); ft != nil && mir.IsBool(ft) {
			if baseTyp := e.src.TypesInfo.TypeOf(x.X); baseTyp != nil {
				if named, ok := types.Unalias(baseTyp).(*types.Named); ok && named.Obj() != nil && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "internal/cpu" {
					return pureVal{kind: pureValScalar, typ: ft, cval: constant.MakeBool(false)}, nil
				}
			}
		}
		base, err := e.evalExpr(x.X)
		if err != nil || (base.kind != pureValMem && base.kind != pureValPtr) {
			return pureVal{}, diag.Errorf("unsupported selector %s in pure sync.Once", x.Sel.Name)
		}
		baseTyp := base.typ
		if base.kind == pureValPtr {
			baseTyp = base.elemType
		}
		st, ok := types.Unalias(baseTyp).Underlying().(*types.Struct)
		if !ok {
			return pureVal{}, diag.Errorf("selector base %s is not a struct", base.typ)
		}
		idx, err := staticStructFieldIndex(x.Sel, st, e.src.TypesInfo)
		if err != nil {
			return pureVal{}, err
		}
		offsets := e.src.TypesSizes.Offsetsof(mir.StructFields(st))
		ft := st.Field(idx).Type()
		off := int(offsets[idx])
		if mir.IsScalar(ft) {
			cv, err := e.readMemScalar(base.bytes, off, ft)
			if err != nil {
				return pureVal{}, err
			}
			return pureVal{kind: pureValScalar, typ: ft, cval: cv}, nil
		}
		sz := int(e.src.TypesSizes.Sizeof(ft))
		return pureVal{kind: pureValMem, typ: ft, bytes: base.bytes[off : off+sz]}, nil
	case *ast.IndexExpr:
		base, err := e.evalExpr(x.X)
		if err != nil {
			return pureVal{}, err
		}
		idxVal, err := e.evalExpr(x.Index)
		if err != nil || idxVal.kind != pureValScalar {
			return pureVal{}, diag.Errorf("index is not scalar")
		}
		idx, ok := constant.Int64Val(constant.ToInt(idxVal.cval))
		if !ok || idx < 0 {
			return pureVal{}, diag.Errorf("invalid index %d", idx)
		}
		if base.kind == pureValScalar && base.cval.Kind() == constant.String {
			s := constant.StringVal(base.cval)
			if int(idx) >= len(s) {
				return pureVal{}, diag.Errorf("string index %d out of bounds", idx)
			}
			return pureVal{kind: pureValScalar, typ: types.Typ[types.Byte], cval: constant.MakeUint64(uint64(s[idx]))}, nil
		}
		baseTyp := base.typ
		if base.kind == pureValPtr {
			baseTyp = base.elemType
		}
		arr, ok := types.Unalias(baseTyp).Underlying().(*types.Array)
		if !ok || (base.kind != pureValMem && base.kind != pureValPtr) || idx >= arr.Len() {
			return pureVal{}, diag.Errorf("array index %d out of bounds", idx)
		}
		stride := int(e.src.TypesSizes.Sizeof(arr.Elem()))
		off := int(idx) * stride
		if mir.IsScalar(arr.Elem()) {
			cv, err := e.readMemScalar(base.bytes, off, arr.Elem())
			if err != nil {
				return pureVal{}, err
			}
			return pureVal{kind: pureValScalar, typ: arr.Elem(), cval: cv}, nil
		}
		return pureVal{kind: pureValMem, typ: arr.Elem(), bytes: base.bytes[off : off+stride]}, nil
	case *ast.StarExpr:
		v, err := e.evalExpr(x.X)
		if err != nil || v.kind != pureValPtr || v.bytes == nil {
			return pureVal{}, diag.Errorf("unsupported pointer deref in pure sync.Once")
		}
		if mir.IsScalar(v.elemType) {
			cv, err := e.readMemScalar(v.bytes, 0, v.elemType)
			if err != nil {
				return pureVal{}, err
			}
			return pureVal{kind: pureValScalar, typ: v.elemType, cval: cv}, nil
		}
		return pureVal{kind: pureValMem, typ: v.elemType, bytes: append([]byte(nil), v.bytes...)}, nil
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			buf, off, typ, _, _, err := e.resolveLValue(x.X)
			if err != nil || buf == nil {
				return pureVal{}, diag.Errorf("unsupported address-of in pure sync.Once")
			}
			sz := int(e.src.TypesSizes.Sizeof(typ))
			if sz < 0 || off < 0 || off+sz > len(buf) {
				return pureVal{}, diag.Errorf("address-of out of bounds in pure sync.Once")
			}
			return pureVal{kind: pureValPtr, typ: types.NewPointer(typ), elemType: typ, bytes: buf[off : off+sz]}, nil
		}
		v, err := e.evalExpr(x.X)
		if err != nil || v.kind != pureValScalar {
			return pureVal{}, diag.Errorf("unsupported unary op %s in pure sync.Once", x.Op)
		}
		if x.Op == token.ADD || x.Op == token.SUB || x.Op == token.NOT || x.Op == token.XOR {
			res := NormalizeStaticConstant(constant.UnaryOp(x.Op, v.cval, 0), e.src.TypesInfo.TypeOf(x), e.src.TypesSizes)
			return pureVal{kind: pureValScalar, typ: e.src.TypesInfo.TypeOf(x), cval: res}, nil
		}
		return pureVal{}, diag.Errorf("unsupported unary op %s in pure sync.Once", x.Op)
	case *ast.BinaryExpr:
		if x.Op == token.LAND || x.Op == token.LOR {
			l, err := e.evalExpr(x.X)
			if err != nil || l.kind != pureValScalar || l.cval.Kind() != constant.Bool {
				return pureVal{}, diag.Errorf("logical op requires bool")
			}
			lb := constant.BoolVal(l.cval)
			if x.Op == token.LAND && !lb {
				return pureVal{kind: pureValScalar, typ: types.Typ[types.Bool], cval: constant.MakeBool(false)}, nil
			}
			if x.Op == token.LOR && lb {
				return pureVal{kind: pureValScalar, typ: types.Typ[types.Bool], cval: constant.MakeBool(true)}, nil
			}
			r, err := e.evalExpr(x.Y)
			if err != nil || r.kind != pureValScalar || r.cval.Kind() != constant.Bool {
				return pureVal{}, diag.Errorf("logical op requires bool")
			}
			return pureVal{kind: pureValScalar, typ: types.Typ[types.Bool], cval: r.cval}, nil
		}
		l, err := e.evalExpr(x.X)
		if err != nil || l.kind != pureValScalar {
			return pureVal{}, diag.Errorf("binary op left operand is not scalar")
		}
		r, err := e.evalExpr(x.Y)
		if err != nil || r.kind != pureValScalar {
			return pureVal{}, diag.Errorf("binary op right operand is not scalar")
		}
		resTyp := e.src.TypesInfo.TypeOf(x)
		res, err := evalPureBinaryOp(x.Op, l.cval, r.cval, resTyp, e.src.TypesSizes)
		if err != nil {
			return pureVal{}, err
		}
		return pureVal{kind: pureValScalar, typ: resTyp, cval: res}, nil
	case *ast.CompositeLit:
		typ := e.src.TypesInfo.TypeOf(x)
		if typ == nil {
			return pureVal{}, diag.Errorf("composite literal has no type in pure sync.Once")
		}
		if sl, ok := types.Unalias(typ).Underlying().(*types.Slice); ok && mir.IsStringType(sl.Elem()) {
			elems := make([]string, 0, len(x.Elts))
			for _, elt := range x.Elts {
				ev, err := e.evalExpr(elt)
				if err != nil || ev.kind != pureValScalar || ev.cval.Kind() != constant.String {
					return pureVal{}, diag.Errorf("string slice literal element is not constant")
				}
				elems = append(elems, constant.StringVal(ev.cval))
			}
			return pureVal{kind: pureValStringSlice, typ: typ, strSlice: elems}, nil
		}
		if !mir.IsMemoryType(typ) {
			return pureVal{}, diag.Errorf("unsupported composite literal %s in pure sync.Once", typ)
		}
		sz := e.src.TypesSizes.Sizeof(typ)
		if sz < 0 || sz > maxFoldedOnceTableBytes {
			return pureVal{}, diag.Errorf("composite literal size %d exceeds limit", sz)
		}
		buf := make([]byte, int(sz))
		if len(x.Elts) > 0 {
			if err := encodeGlobalValue(buf, 0, typ, x, e.src.TypesInfo, e.src.TypesSizes, e.plan.constants); err != nil {
				return pureVal{}, err
			}
		}
		return pureVal{kind: pureValMem, typ: typ, bytes: buf}, nil
	case *ast.CallExpr:
		return e.evalCall(x)
	default:
		return pureVal{}, diag.Errorf("unsupported expression %T in pure sync.Once", expr)
	}
}

func (e *pureInitEval) evalCall(call *ast.CallExpr) (pureVal, error) {
	if isGodebugSettingValueCall(call, e.src.TypesInfo) {
		return pureVal{kind: pureValScalar, typ: types.Typ[types.String], cval: constant.MakeString("")}, nil
	}
	if len(call.Args) == 1 {
		if tv := e.src.TypesInfo.Types[call.Fun]; tv.IsType() {
			v, err := e.evalExpr(call.Args[0])
			if err != nil || v.kind != pureValScalar {
				return pureVal{}, diag.Errorf("unsupported type conversion in pure sync.Once")
			}
			return pureVal{kind: pureValScalar, typ: tv.Type, cval: NormalizeStaticConstant(v.cval, tv.Type, e.src.TypesSizes)}, nil
		}
		if id, ok := unparen(call.Fun).(*ast.Ident); ok {
			if e.src.TypesInfo.Uses[id] == types.Universe.Lookup("new") {
				argTyp := e.src.TypesInfo.TypeOf(call.Args[0])
				if argTyp == nil || !mir.IsMemoryType(argTyp) {
					return pureVal{}, diag.Errorf("new(%s) is not a supported memory type in pure sync.Once", argTyp)
				}
				sz := e.src.TypesSizes.Sizeof(argTyp)
				if sz < 0 || sz > maxFoldedOnceTableBytes {
					return pureVal{}, diag.Errorf("new(%s) size %d exceeds %d-byte limit", argTyp, sz, maxFoldedOnceTableBytes)
				}
				return pureVal{
					kind:     pureValPtr,
					typ:      types.NewPointer(argTyp),
					elemType: argTyp,
					bytes:    make([]byte, int(sz)),
				}, nil
			}
			if e.src.TypesInfo.Uses[id] == types.Universe.Lookup("make") {
				argTyp := e.src.TypesInfo.TypeOf(call.Args[0])
				if m, ok := types.Unalias(argTyp).Underlying().(*types.Map); ok && IsReadOnlyStringMapGlobalType(argTyp) {
					return pureVal{
						kind:   pureValStringMap,
						typ:    argTyp,
						strMap: &mir.RodataStringMapInfo{ValType: m.Elem()},
					}, nil
				}
			}
			if e.src.TypesInfo.Uses[id] == types.Universe.Lookup("len") || e.src.TypesInfo.Uses[id] == types.Universe.Lookup("cap") {
				argTyp := e.src.TypesInfo.TypeOf(call.Args[0])
				if arr, ok := types.Unalias(argTyp).Underlying().(*types.Array); ok {
					return pureVal{kind: pureValScalar, typ: types.Typ[types.Int], cval: constant.MakeInt64(arr.Len())}, nil
				}
				if ptr, ok := types.Unalias(argTyp).Underlying().(*types.Pointer); ok {
					if arr, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Array); ok {
						return pureVal{kind: pureValScalar, typ: types.Typ[types.Int], cval: constant.MakeInt64(arr.Len())}, nil
					}
				}
				v, err := e.evalExpr(call.Args[0])
				if err == nil && v.kind == pureValScalar && v.cval.Kind() == constant.String {
					return pureVal{kind: pureValScalar, typ: types.Typ[types.Int], cval: constant.MakeInt64(int64(len(constant.StringVal(v.cval))))}, nil
				}
			}
		}
	}
	if len(call.Args) == 2 {
		if id, ok := unparen(call.Fun).(*ast.Ident); ok && e.src.TypesInfo.Uses[id] == types.Universe.Lookup("make") {
			argTyp := e.src.TypesInfo.TypeOf(call.Args[0])
			if m, ok := types.Unalias(argTyp).Underlying().(*types.Map); ok && IsReadOnlyStringMapGlobalType(argTyp) {
				return pureVal{
					kind:   pureValStringMap,
					typ:    argTyp,
					strMap: &mir.RodataStringMapInfo{ValType: m.Elem()},
				}, nil
			}
		}
	}
	if sel, ok := unparen(call.Fun).(*ast.SelectorExpr); ok && sel.Sel.Name == "Store" && len(call.Args) == 1 {
		if fnObj, ok := e.src.TypesInfo.Uses[sel.Sel].(*types.Func); ok && fnObj.Pkg() != nil && fnObj.Pkg().Path() == "sync/atomic" {
			if recvVar, ok := lookupVarRef(sel.X, e.src.TypesInfo); ok && recvVar.Pkg() == e.src.Types {
				val, err := e.evalExpr(call.Args[0])
				if err != nil || val.kind != pureValScalar {
					return pureVal{}, diag.Errorf("atomic.Store value is not a constant scalar")
				}
				if raw, err := e.ensureGlobalBytes(recvVar); err == nil {
					if err := WriteGlobalScalar(raw, 0, val.typ, val.cval, e.src.TypesSizes); err == nil {
						e.written[recvVar] = true
						return pureVal{}, nil
					}
				}
			}
		}
	}
	if e.depth >= maxPureCallDepth {
		return pureVal{}, diag.Errorf("pure sync.Once exceeded call depth limit %d", maxPureCallDepth)
	}
	var fnObj *types.Func
	switch f := unparen(call.Fun).(type) {
	case *ast.Ident:
		fnObj, _ = e.src.TypesInfo.Uses[f].(*types.Func)
	case *ast.SelectorExpr:
		fnObj, _ = e.src.TypesInfo.Uses[f.Sel].(*types.Func)
	}
	if fnObj == nil {
		return pureVal{}, diag.Errorf("impure or dynamic call not allowed in pure sync.Once")
	}
	if strings.HasPrefix(fnObj.Name(), "archAvailable") && len(call.Args) == 0 {
		if sig, ok := fnObj.Type().(*types.Signature); ok && sig.Results().Len() == 1 && mir.IsBool(sig.Results().At(0).Type()) {
			return pureVal{kind: pureValScalar, typ: sig.Results().At(0).Type(), cval: constant.MakeBool(false)}, nil
		}
	}
	decl, fnSrc := findFuncDeclInSources(fnObj, e.src, e.shared)
	if decl == nil || decl.Body == nil || decl.Recv != nil {
		return pureVal{}, diag.Errorf("external call %s not allowed in pure sync.Once", fnObj.FullName())
	}
	args := make([]pureVal, len(call.Args))
	for i, a := range call.Args {
		v, err := e.evalExpr(a)
		if err != nil {
			return pureVal{}, err
		}
		args[i] = v
	}
	callee := &pureInitEval{
		plan:     e.plan,
		shared:   e.shared,
		src:      fnSrc,
		steps:    e.steps,
		depth:    e.depth + 1,
		gBytes:   e.gBytes,
		gConst:   e.gConst,
		gPtrs:    e.gPtrs,
		gFuncs:   e.gFuncs,
		gStrMaps: e.gStrMaps,
		written:  e.written,
	}
	callee.pushScope()
	argIdx := 0
	if decl.Type != nil && decl.Type.Params != nil {
		for _, field := range decl.Type.Params.List {
			for _, name := range field.Names {
				if argIdx >= len(args) {
					return pureVal{}, diag.Errorf("call argument count mismatch")
				}
				if v, ok := fnSrc.TypesInfo.Defs[name].(*types.Var); ok {
					callee.defineLocal(v, args[argIdx])
				}
				argIdx++
			}
		}
	}
	if _, err := callee.execStmts(decl.Body.List); err != nil {
		return pureVal{}, err
	}
	e.steps = callee.steps
	if len(callee.retVals) == 0 {
		return pureVal{}, nil
	}
	if len(callee.retVals) == 1 {
		return callee.retVals[0], nil
	}
	return pureVal{}, diag.Errorf("multi-value return not supported in pure sync.Once")
}

func evalPureBinaryOp(op token.Token, l, r constant.Value, typ types.Type, sizes types.Sizes) (constant.Value, error) {
	switch op {
	case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
		return constant.MakeBool(constant.Compare(l, op, r)), nil
	case token.SHL, token.SHR:
		sh, ok := constant.Uint64Val(constant.ToInt(r))
		if !ok || sh > 64 {
			return nil, diag.Errorf("invalid shift count")
		}
		return NormalizeStaticConstant(constant.Shift(l, op, uint(sh)), typ, sizes), nil
	case token.QUO, token.REM:
		if r.Kind() == constant.Int && constant.Sign(r) == 0 {
			return nil, diag.Errorf("division by zero in pure sync.Once")
		}
		if op == token.QUO && l.Kind() == constant.Int && r.Kind() == constant.Int {
			li, lok := constant.Int64Val(l)
			ri, rok := constant.Int64Val(r)
			if lok && rok && ri != 0 {
				return NormalizeStaticConstant(constant.MakeInt64(li/ri), typ, sizes), nil
			}
			lu, luok := constant.Uint64Val(l)
			ru, ruok := constant.Uint64Val(r)
			if luok && ruok && ru != 0 {
				return NormalizeStaticConstant(constant.MakeUint64(lu/ru), typ, sizes), nil
			}
			return nil, diag.Errorf("unsupported integer division in pure sync.Once")
		}
		return NormalizeStaticConstant(constant.BinaryOp(l, op, r), typ, sizes), nil
	case token.AND_NOT:
		lu, lok := constant.Uint64Val(constant.ToInt(l))
		ru, rok := constant.Uint64Val(constant.ToInt(r))
		if lok && rok {
			return NormalizeStaticConstant(constant.MakeUint64(lu&^ru), typ, sizes), nil
		}
		li, lok := constant.Int64Val(constant.ToInt(l))
		ri, rok := constant.Int64Val(constant.ToInt(r))
		if lok && rok {
			return NormalizeStaticConstant(constant.MakeInt64(li&^ri), typ, sizes), nil
		}
		return nil, diag.Errorf("unsupported &^ operand in pure sync.Once")
	default:
		return NormalizeStaticConstant(constant.BinaryOp(l, op, r), typ, sizes), nil
	}
}

func evalErrorsNewExpr(expression ast.Expr, info *types.Info, constants map[*types.Var]constant.Value) (string, bool) {
	if expression == nil || info == nil {
		return "", false
	}
	expr := unparen(expression)
	if call, ok := expr.(*ast.CallExpr); ok && len(call.Args) == 1 {
		var id *ast.Ident
		switch f := unparen(call.Fun).(type) {
		case *ast.SelectorExpr:
			id = f.Sel
		case *ast.Ident:
			id = f
		}
		if id != nil {
			if fn, ok := info.Uses[id].(*types.Func); ok && fn.Pkg() != nil && fn.Pkg().Path() == "errors" && fn.Name() == "New" {
				cv, err := EvalStaticInitializer(call.Args[0], info, constants)
				if err == nil && cv != nil && cv.Kind() == constant.String {
					return constant.StringVal(cv), true
				}
			}
		}
	}
	if unary, ok := expr.(*ast.UnaryExpr); ok && unary.Op == token.AND {
		if lit, ok := unparen(unary.X).(*ast.CompositeLit); ok && len(lit.Elts) == 1 {
			if typ := info.TypeOf(lit); typ != nil {
				if named, ok := types.Unalias(typ).(*types.Named); ok && named.Obj() != nil && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "errors" && named.Obj().Name() == "errorString" {
					valExpr := lit.Elts[0]
					if kv, ok := valExpr.(*ast.KeyValueExpr); ok {
						valExpr = kv.Value
					}
					cv, err := EvalStaticInitializer(valExpr, info, constants)
					if err == nil && cv != nil && cv.Kind() == constant.String {
						return constant.StringVal(cv), true
					}
				}
			}
		}
	}
	return "", false
}

func planReadOnlyMemPtrInitializer(plan *initPlan, variable *types.Var, expression ast.Expr, source *SourcePackage) error {
	ptr, ok := types.Unalias(variable.Type()).Underlying().(*types.Pointer)
	if !ok {
		return diag.Errorf("memory pointer initializer has non-pointer type %s", variable.Type())
	}
	ev := &pureInitEval{
		plan:     plan,
		shared:   plan.shared,
		src:      source,
		gBytes:   make(map[*types.Var][]byte),
		gConst:   make(map[*types.Var]constant.Value),
		gPtrs:    make(map[*types.Var]*rodataPtrAlloc),
		gFuncs:   make(map[*types.Var]ast.Expr),
		gStrMaps: make(map[*types.Var]*mir.RodataStringMapInfo),
		written:  make(map[*types.Var]bool),
	}
	ev.pushScope()
	defer ev.popScope()
	val, err := ev.evalExpr(expression)
	if err != nil {
		return err
	}
	if val.kind != pureValPtr || val.bytes == nil {
		return diag.Errorf("pointer global initializer did not evaluate to a constant pointer")
	}
	al := int(source.TypesSizes.Alignof(ptr.Elem()))
	if al <= 0 || al > 8 {
		al = 1
	}
	plan.memPtrs[variable] = &rodataPtrAlloc{
		elemType: ptr.Elem(),
		data:     append([]byte(nil), val.bytes...),
		align:    al,
	}
	return nil
}

// parsePackageEmbeds extracts per-*types.Var //go:embed directives from a
// package's ASTs, enforcing Go specification rules and resolving matched files
// directly from the package directory.
func parsePackageEmbeds(source *SourcePackage) (map[*types.Var]*EmbedVarPlan, error) {
	if source == nil || len(source.Syntax) == 0 || source.Fset == nil || source.TypesInfo == nil {
		return nil, nil
	}
	plans, err := ParsePackageEmbeds(source.Syntax, source.Fset, source.TypesInfo)
	if err != nil || len(plans) == 0 {
		return nil, err
	}
	out := make(map[*types.Var]*EmbedVarPlan, len(plans))
	for k, v := range plans {
		cp := v
		out[k] = &cp
	}
	return out, nil
}

// splitEmbedPath splits an embed.FS path into directory, element, and isDir,
// matching upstream src/embed/embed.go's split().
func freezeEmbedFS(entries []EmbedEntry, rodata *[]byte, rodataAlign *int, rodataDedup map[mir.RodataKey]int64) mir.RodataEmbedFSInfo {
	const embedFileSize = 48
	const sliceHeaderSize = 24

	type encodedEntry struct {
		name mir.RodataStringEntry
		data mir.RodataStringEntry
		hash [16]byte
	}
	encoded := make([]encodedEntry, len(entries))
	var maxFileLen int64
	for i, e := range entries {
		nameEntry := internRodataString(e.Name, rodata, rodataAlign, rodataDedup)
		var dataEntry mir.RodataStringEntry
		if len(e.Data) > 0 {
			dataEntry = internRodataString(string(e.Data), rodata, rodataAlign, rodataDedup)
			if int64(len(e.Data)) > maxFileLen {
				maxFileLen = int64(len(e.Data))
			}
		}
		encoded[i] = encodedEntry{
			name: nameEntry,
			data: dataEntry,
			hash: e.Hash,
		}
	}

	*rodata = append(*rodata, make([]byte, alignTo(len(*rodata), 8)-len(*rodata))...)
	arrayOff := int64(len(*rodata))
	arrBuf := make([]byte, len(encoded)*embedFileSize)
	for i, e := range encoded {
		base := i * embedFileSize
		binary.LittleEndian.PutUint64(arrBuf[base+0:base+8], uint64(e.name.Offset))
		binary.LittleEndian.PutUint64(arrBuf[base+8:base+16], uint64(e.name.Length))
		binary.LittleEndian.PutUint64(arrBuf[base+16:base+24], uint64(e.data.Offset))
		binary.LittleEndian.PutUint64(arrBuf[base+24:base+32], uint64(e.data.Length))
		copy(arrBuf[base+32:base+48], e.hash[:])
	}
	*rodata = append(*rodata, arrBuf...)

	*rodata = append(*rodata, make([]byte, alignTo(len(*rodata), 8)-len(*rodata))...)
	sliceOff := int64(len(*rodata))
	hdr := make([]byte, sliceHeaderSize)
	binary.LittleEndian.PutUint64(hdr[0:8], uint64(arrayOff))
	binary.LittleEndian.PutUint64(hdr[8:16], uint64(len(encoded)))
	binary.LittleEndian.PutUint64(hdr[16:24], uint64(len(encoded)))
	*rodata = append(*rodata, hdr...)
	*rodataAlign = max(*rodataAlign, 8)

	return mir.RodataEmbedFSInfo{
		FilesSliceOffset: sliceOff,
		FilesArrayOffset: arrayOff,
		Count:            int64(len(encoded)),
		MaxFileLen:       maxFileLen,
		Entries:          entries,
	}
}

// RodataStringGlobalForValueIR returns the global and .rodata string entry when


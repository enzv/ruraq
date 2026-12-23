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
package internal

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

	"github.com/cilium/ebpf"
)

type globalAddress struct {
	section   string
	offset    int64
	size      int64
	alignment int
}

type rodataSliceInfo struct {
	elemType types.Type
	length   int64
	stride   int64
	align    int
	offset   int64
	raw      []byte
}

type rodataStructPtrInfo struct {
	structType   *types.Struct
	scalarFields map[int]constant.Value
	sliceFields  map[int]rodataSliceInfo
}

type rodataStructPtrInit struct {
	structType   *types.Struct
	scalarFields map[int]constant.Value
	sliceData    map[int][]byte
	sliceLengths map[int]int64
	sliceElems   map[int]types.Type
}

type rodataStringMapEntry struct {
	key   string
	value uint64
}

type rodataStringMapInfo struct {
	valType types.Type
	entries []rodataStringMapEntry
}

type globalLayout struct {
	module *ModuleIR

	netipValuesIR      map[*GlobalIR]any
	rodataSlicesIR     map[*GlobalIR]rodataSliceInfo
	rodataStructPtrsIR map[*GlobalIR]rodataStructPtrInfo
	rodataStringMapsIR map[*GlobalIR]rodataStringMapInfo
	locations          map[*GlobalIR]globalAddress
	usedIR             map[*GlobalIR]bool

	globalByObject map[*types.Var]*GlobalIR

	sections []objectDataSection
}

type globalInitializer struct {
	global                *GlobalIR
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
	stringMapInit         *rodataStringMapInfo
}

func newGlobalLayout() *globalLayout {
	return &globalLayout{
		netipValuesIR:      make(map[*GlobalIR]any),
		rodataSlicesIR:     make(map[*GlobalIR]rodataSliceInfo),
		rodataStructPtrsIR: make(map[*GlobalIR]rodataStructPtrInfo),
		rodataStringMapsIR: make(map[*GlobalIR]rodataStringMapInfo),
		locations:          make(map[*GlobalIR]globalAddress),
		usedIR:             make(map[*GlobalIR]bool),
		globalByObject:     make(map[*types.Var]*GlobalIR),
	}
}

func (layout *globalLayout) bindModuleGlobals(module *ModuleIR) {
	if layout == nil {
		return
	}
	layout.module = module
	if module != nil {
		for index, global := range module.Globals {
			module.Globals[index] = layout.internGlobal(global)
		}
		for _, function := range module.Functions {
			for _, value := range function.Values {
				if value != nil && value.Kind == ValGlobal {
					value.Global = layout.internGlobal(value.Global)
				}
			}
		}
	}
}

func (layout *globalLayout) internGlobal(global *GlobalIR) *GlobalIR {
	if layout == nil || global == nil {
		return nil
	}
	if global.Object != nil {
		if current := layout.globalByObject[global.Object]; current != nil {
			return current
		}
		layout.globalByObject[global.Object] = global
	}
	return global
}

func (layout *globalLayout) globalForObject(object *types.Var) *GlobalIR {
	if layout == nil || object == nil {
		return nil
	}
	if global := layout.globalByObject[object]; global != nil {
		return global
	}
	pkgPath := ""
	if object.Pkg() != nil {
		pkgPath = object.Pkg().Path()
	}
	global := &GlobalIR{Name: object.Name(), PkgPath: pkgPath, Type: object.Type(), Object: object, Pos: object.Pos()}
	layout.globalByObject[object] = global
	return global
}

func (layout *globalLayout) markUsed(global *GlobalIR) {
	if layout == nil || global == nil {
		return
	}
	layout.usedIR[global] = true
}

func (layout *globalLayout) setAddress(global *GlobalIR, address globalAddress) {
	if layout == nil || global == nil {
		return
	}
	layout.locations[global] = address
}

func (layout *globalLayout) isUsed(global *GlobalIR) bool {
	return layout != nil && global != nil && layout.usedIR[global]
}

func planGlobalDataIR(layout *globalLayout, module *ModuleIR, packageModified map[*types.Var]bool, sources sourcePackageMap, root *sourcePackage, ruraqPackagePath string) (*globalLayout, error) {
	if layout == nil {
		layout = newGlobalLayout()
	}
	if len(layout.usedIR) == 0 {
		return layout, nil
	}
	// Include the module being compiled in the mutation scan. The broader
	// package fact covers other entry points; a selected entry can be supplied
	// by a compile plan (for example, a struct_ops callback) without appearing
	// in that discovery set. Its writes still determine the section.
	var functions []*FunctionIR
	if module != nil {
		functions = module.Functions
	}
	modified := modifiedPackageGlobalsIR(functions)
	for object, changed := range packageModified {
		if !changed || object == nil {
			continue
		}
		if global := layout.globalForObject(object); global != nil {
			modified[global] = true
		}
	}

	usedByPackage := make(map[*types.Package]map[*types.Var]bool)
	neededPackages := map[*types.Package]bool{root.Types: true}
	for global := range layout.usedIR {
		// Zero-sized struct marker globals (e.g. stateless endian markers) consume
		// no runtime storage or .bss map.
		if global.Object != nil && isZeroSizedStructType(global.Object.Type()) {
			layout.setAddress(global, globalAddress{})
			continue
		}

		object := global.Object
		if object == nil || isMapDescriptorIR(global, ruraqPackagePath) || isChannelType(object.Type()) {
			continue
		}
		if _, isSentinel := sentinelErrorCodeObject(object, ruraqPackagePath); isSentinel && !modified[global] {
			continue
		}
		if isNetipType(object.Type()) {
			v, err := layout.resolveNetipInitializer(global)
			if err != nil {
				return nil, globalSourceErrorIR(sources, global, err.Error())
			}
			layout.netipValuesIR[global] = v
			layout.setAddress(global, globalAddress{})
			continue
		}
		if isErrorType(object.Type()) {
			return nil, globalSourceErrorIR(sources, global, fmt.Sprintf("ordinary package variable %s has unsupported global storage type %s", global.Name, object.Type()))
		}
		if isPointerType(object.Type()) {
			if function, instruction := storedBPFArrayElementPointerIR(module, global, ruraqPackagePath); instruction != nil {
				const message = "BPF array element address cannot escape"
				if function != nil && function.Source != nil && function.Source.Fset != nil {
					return nil, sourceError(function.Source.Fset, instruction.Position, message)
				}
				functionName := "BPF entry point"
				if function != nil && function.RelName != "" {
					functionName = function.RelName
				}
				return nil, FormatError("%s: %s", functionName, message)
			}
		}
		source := sources[object.Pkg()]
		if source == nil || source.TypesInfo == nil || source.TypesSizes == nil {
			if isScalar(object.Type()) && !modified[global] {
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
		isROSliceCandidate := isReadOnlySliceGlobalType(object.Type()) && !modified[global] && !rodataSliceElementModifiedIR(functions, global)
		isROStructPtrCandidate := isReadOnlyStructPointerGlobalType(object.Type()) && !modified[global] && !rodataStructPtrModifiedIR(functions, global)
		isROStringMapCandidate := isReadOnlyStringMapGlobalType(object.Type()) && !modified[global] && !rodataStringMapModifiedIR(functions, global)
		if !isMemoryType(object.Type()) && !isROSliceCandidate && !isROStructPtrCandidate && !isROStringMapCandidate {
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
	constants := make(map[*types.Var]constant.Value)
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
		initPlans[pkg] = planPackageInitializersWithFilter(source, constants, initFilter)
	}
	for _, pkg := range orderedPackages {
		plan := initPlans[pkg]
		if plan == nil {
			continue
		}
		for variable := range usedByPackage[pkg] {
			if reason := plan.unsupported[variable]; reason != "" {
				return nil, globalSourceErrorIR(sources, layout.globalForObject(variable), fmt.Sprintf("package variable %s initializer is not reproducible: %s", variable.Name(), reason))
			}
		}
		if plan.unsupportedInit != "" {
			message := fmt.Sprintf("package init function for %s cannot be reproduced before attachment: %s", pkg.Path(), plan.unsupportedInit)
			if source := sources[pkg]; source != nil && plan.unsupportedInitPos.IsValid() {
				return nil, sourceError(source.Fset, plan.unsupportedInitPos, message)
			}
			return nil, globalSourceErrorIR(sources, firstUsedAnyGlobalIR(layout.usedIR, ruraqPackagePath), message)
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
		for _, name := range source.Types.Scope().Names() {
			object, ok := source.Types.Scope().Lookup(name).(*types.Var)
			if !ok || object.IsField() {
				continue
			}
			irGlobal := layout.globalForObject(object)
			if isZeroSizedStructType(object.Type()) {
				continue
			}
			isROSlice := isReadOnlySliceGlobalType(object.Type()) && !modified[irGlobal] && !rodataSliceElementModifiedIR(functions, irGlobal)
			isROStructPtr := isReadOnlyStructPointerGlobalType(object.Type()) && !modified[irGlobal] && !rodataStructPtrModifiedIR(functions, irGlobal)
			isROStringMap := isReadOnlyStringMapGlobalType(object.Type()) && !modified[irGlobal] && !rodataStringMapModifiedIR(functions, irGlobal)
			if isMapDescriptorIR(irGlobal, ruraqPackagePath) || (!isROStringMap && isMapDescriptorObject(object, source, ruraqPackagePath)) || isChannelType(object.Type()) || isErrorType(object.Type()) || isNetipType(object.Type()) || (!isMemoryType(object.Type()) && !isROSlice && !isROStructPtr && !isROStringMap) {
				continue
			}
			if _, isSentinel := sentinelErrorCodeObject(object, ruraqPackagePath); isSentinel && !modified[irGlobal] {
				continue
			}
			if isROStringMap {
				if !layout.isUsed(irGlobal) {
					continue
				}
				smInit := initPlan.stringMaps[object]
				if smInit == nil || len(smInit.entries) == 0 {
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
				if !layout.isUsed(irGlobal) {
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
				if !layout.isUsed(irGlobal) {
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
			zeroSized := size == 0 && isMemoryType(object.Type())
			if size < 0 || size > int64(^uint(0)>>1) || alignment <= 0 || alignment > 8 || size == 0 && !zeroSized {
				if layout.isUsed(irGlobal) {
					return nil, globalSourceErrorIR(sources, irGlobal, fmt.Sprintf("global %s has unsupported size %d or alignment %d", name, size, alignment))
				}
				continue
			}
			initial, explicitlyInitialized := initPlan.values[object]
			if !explicitlyInitialized {
				if reason := initPlan.unsupported[object]; reason != "" {
					if layout.isUsed(irGlobal) {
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
	for global := range layout.usedIR {
		if global == nil || global.Object == nil || !isScalar(global.Object.Type()) || modified[global] {
			continue
		}
		if _, hasLoc := layout.locations[global]; hasLoc {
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
	var rodataVariables, dataVariables, bssVariables []objectDataVariable
	rodataAlign, dataAlign, bssAlign := 1, 1, 1
	rodataDedup := make(map[rodataKey]int64)
	for _, item := range initializers {
		if item.stringMapInit != nil {
			layout.rodataStringMapsIR[item.global] = *item.stringMapInit
			layout.setAddress(item.global, globalAddress{})
			continue
		}
		if item.structPtrInit != nil {
			source := sources[item.object.Pkg()]
			sp := item.structPtrInit
			info := rodataStructPtrInfo{
				structType:   sp.structType,
				scalarFields: sp.scalarFields,
				sliceFields:  make(map[int]rodataSliceInfo, len(sp.sliceElems)),
			}
			for fieldIdx, elemType := range sp.sliceElems {
				stride := source.TypesSizes.Sizeof(elemType)
				alignment := int(source.TypesSizes.Alignof(elemType))
				length := sp.sliceLengths[fieldIdx]
				raw := sp.sliceData[fieldIdx]
				if length <= 0 || len(raw) == 0 {
					info.sliceFields[fieldIdx] = rodataSliceInfo{
						elemType: elemType,
						length:   0,
						stride:   stride,
						align:    max(1, alignment),
						offset:   0,
					}
					continue
				}
				key := rodataKey{align: uint8(alignment), bytes: string(raw)}
				off, exists := rodataDedup[key]
				if !exists {
					rodata = append(rodata, make([]byte, alignTo(len(rodata), alignment)-len(rodata))...)
					off = int64(len(rodata))
					rodata = append(rodata, raw...)
					rodataAlign = max(rodataAlign, alignment)
					rodataDedup[key] = off
				}
				info.sliceFields[fieldIdx] = rodataSliceInfo{
					elemType: elemType,
					length:   length,
					stride:   stride,
					align:    alignment,
					offset:   off,
					raw:      raw,
				}
			}
			if len(rodata) == 0 {
				rodata = append(rodata, 0)
			}
			layout.rodataStructPtrsIR[item.global] = info
			layout.setAddress(item.global, globalAddress{section: ".rodata"})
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
		var variables *[]objectDataVariable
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
		variableType, err := btfTypeForGo(item.object.Type(), ruraqPackagePath, source.TypesSizes)
		if err != nil {
			return nil, globalSourceErrorIR(sources, item.global, err.Error())
		}
		*variables = append(*variables, objectDataVariable{
			name:     globalDataSymbolName(item.object, root.Types.Path()),
			offset:   uint32(offset),
			size:     uint32(item.size),
			typeName: types.TypeString(item.object.Type(), func(pkg *types.Package) string { return pkg.Path() }),
			typ:      variableType,
		})
		if item.isSlice {
			layout.rodataSlicesIR[item.global] = rodataSliceInfo{
				elemType: item.sliceElemType,
				length:   item.sliceLength,
				stride:   item.sliceStride,
				align:    item.align,
				offset:   int64(offset),
				raw:      item.data,
			}
		}
		layout.setAddress(item.global, globalAddress{
			section:   section,
			offset:    int64(offset),
			size:      int64(item.size),
			alignment: item.align,
		})
	}
	if len(rodata) != 0 {
		layout.sections = append(layout.sections, objectDataSection{
			name: ".rodata", data: rodata, size: uint64(len(rodata)), align: uint64(rodataAlign), variables: rodataVariables,
		})
	}
	if len(data) != 0 {
		layout.sections = append(layout.sections, objectDataSection{
			name: ".data", data: data, size: uint64(len(data)), writable: true, align: uint64(dataAlign), variables: dataVariables,
		})
	}
	if len(bss) != 0 {
		layout.sections = append(layout.sections, objectDataSection{
			name: ".bss", size: uint64(len(bss)), writable: true, noBits: true, align: uint64(bssAlign), variables: bssVariables,
		})
	}
	return layout, nil
}

func hasOrdinaryPackageGlobalsIR(module *ModuleIR, ruraqPackagePath string) bool {
	for global := range referencedPackageGlobalsIR(module) {
		if isOrdinaryPackageGlobalIR(global, ruraqPackagePath) {
			return true
		}
	}
	return false
}

func isZeroSizedStructType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	st, ok := types.Unalias(typ).Underlying().(*types.Struct)
	return ok && st.NumFields() == 0
}

func isOrdinaryPackageGlobalIR(global *GlobalIR, ruraqPackagePath string) bool {
	if global == nil || global.Object == nil {
		return false
	}
	if isZeroSizedStructType(global.Object.Type()) {
		return false
	}
	if isMapDescriptorIR(global, ruraqPackagePath) || isChannelType(global.Object.Type()) {
		return false
	}
	if _, sentinel := sentinelErrorCodeObject(global.Object, ruraqPackagePath); sentinel {
		return false
	}
	return true
}

// storedBPFArrayElementPointerIR finds a package-global store that is the
// specific unsupported escape of a BPF array value address. This lets global
// planning report the use-site proof failure before the general unsupported
// pointer-global diagnostic, while leaving unrelated pointer globals rejected
// by the ordinary storage checks below.
func storedBPFArrayElementPointerIR(module *ModuleIR, target *GlobalIR, packagePath string) (*FunctionIR, *InstructionIR) {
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
				if instruction == nil || instruction.Operation != IROpStore || len(instruction.Args) < 2 {
					continue
				}
				storedGlobal, _, ok := globalOrParameterRootIR(function, instruction.Args[0], make(map[ValueID]bool))
				if !ok || storedGlobal != target {
					continue
				}
				if isBPFArrayElementAddressIR(function, instruction.Args[1], packagePath, make(map[ValueID]bool)) {
					return function, instruction
				}
			}
		}
	}
	return nil, nil
}

func isBPFArrayElementAddressIR(function *FunctionIR, id ValueID, packagePath string, visiting map[ValueID]bool) bool {
	if function == nil || id == NoValue || visiting[id] {
		return false
	}
	value := function.Value(id)
	if value == nil || value.Kind != ValInstr || value.Def == nil {
		return false
	}
	visiting[id] = true
	defer delete(visiting, id)
	instruction := value.Def
	switch instruction.Operation {
	case IROpIndexAddr:
		if len(instruction.Args) < 2 {
			return false
		}
		if global, _, ok := globalOrParameterRootIR(function, instruction.Args[0], make(map[ValueID]bool)); ok && global != nil {
			if kind, ok := mapResourceTypeForGlobal(global, packagePath); ok && kind.kind == ebpf.Array {
				return true
			}
		}
		return isBPFArrayElementAddressIR(function, instruction.Args[0], packagePath, visiting)
	case IROpFieldAddr, IROpChangeType, IROpConvert:
		return len(instruction.Args) != 0 && isBPFArrayElementAddressIR(function, instruction.Args[0], packagePath, visiting)
	case IROpPhi:
		if len(instruction.PhiEdges) == 0 {
			return false
		}
		for _, edge := range instruction.PhiEdges {
			if edge.Value == NoValue || !isBPFArrayElementAddressIR(function, edge.Value, packagePath, visiting) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func globalDataSymbolName(variable *types.Var, rootPackagePath string) string {
	if variable.Pkg() == nil || variable.Pkg().Path() == rootPackagePath {
		return variable.Name()
	}
	packageName := strings.NewReplacer("/", "_", ".", "_").Replace(variable.Pkg().Path())
	return packageName + "_" + variable.Name()
}

func referencedPackageGlobalsIR(module *ModuleIR) map[*GlobalIR]bool {
	used := make(map[*GlobalIR]bool)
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

func modifiedPackageGlobalsIR(functions []*FunctionIR) map[*GlobalIR]bool {
	modified := make(map[*GlobalIR]bool)
	functionSet := make(map[*FunctionIR]bool, len(functions))
	writesParameters := make(map[*FunctionIR]map[ValueID]bool, len(functions))
	for _, function := range functions {
		functionSet[function] = true
		writesParameters[function] = make(map[ValueID]bool)
	}
	markRoot := func(owner *FunctionIR, value ValueID) bool {
		global, parameter, ok := globalOrParameterRootIR(owner, value, make(map[ValueID]bool))
		if !ok {
			return false
		}
		if global != nil && !modified[global] {
			modified[global] = true
			return true
		}
		if parameter != NoValue && !writesParameters[owner][parameter] {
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
					case IROpStore:
						if len(instruction.Args) != 0 && markRoot(function, instruction.Args[0]) {
							changed = true
						}
					case IROpCall:
						call := instruction.Call
						if call == nil {
							continue
						}
						object := irCallObject(call)
						if operation, atomic := syncAtomicOperationObject(object); atomic {
							if atomicOperationWrites(operation) && len(call.Args) != 0 && markRoot(function, call.Args[0]) {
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

func irCallObject(call *CallCommonIR) *types.Func {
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

func globalOrParameterRootIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool) (*GlobalIR, ValueID, bool) {
	if function == nil || id == NoValue || visiting[id] {
		return nil, NoValue, false
	}
	value := function.Value(id)
	if value == nil {
		return nil, NoValue, false
	}
	switch value.Kind {
	case ValGlobal:
		return value.Global, NoValue, value.Global != nil
	case ValParam:
		return nil, id, true
	case ValInstr:
		if value.Def == nil {
			return nil, NoValue, false
		}
		instruction := value.Def
		visiting[id] = true
		defer delete(visiting, id)
		switch instruction.Operation {
		case IROpFieldAddr, IROpIndexAddr, IROpSlice, IROpChangeType, IROpConvert:
			if len(instruction.Args) != 0 {
				return globalOrParameterRootIR(function, instruction.Args[0], visiting)
			}
		case IROpUnOp:
			if instruction.Token == token.MUL && len(instruction.Args) != 0 {
				return globalOrParameterRootIR(function, instruction.Args[0], visiting)
			}
		case IROpPhi:
			var rootGlobal *GlobalIR
			var rootParameter ValueID
			found := false
			for _, edge := range instruction.PhiEdges {
				global, parameter, ok := globalOrParameterRootIR(function, edge.Value, visiting)
				if !ok {
					continue
				}
				if found && (rootGlobal != global || rootParameter != parameter) {
					return nil, NoValue, false
				}
				rootGlobal, rootParameter, found = global, parameter, true
			}
			return rootGlobal, rootParameter, found
		}
	}
	return nil, NoValue, false
}

func firstUsedAnyGlobalIR(used map[*GlobalIR]bool, ruraqPackagePath string) *GlobalIR {
	var candidates []*GlobalIR
	for global := range used {
		object := global.Object
		if object == nil || object.Pkg() == nil || isChannelType(object.Type()) || isMapDescriptorIR(global, ruraqPackagePath) {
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

func sentinelErrorCodeObject(object *types.Var, ruraqPackagePath string) (uint64, bool) {
	if object == nil || object.Pkg() == nil {
		return 0, false
	}
	switch {
	case object.Pkg().Path() == ruraqPackagePath && object.Name() == "ErrEmpty":
		return bpfSentinelErrEmpty, true
	case object.Pkg().Path() == ruraqPackagePath && object.Name() == "ErrUnavailable":
		return bpfSentinelErrUnavailable, true
	case object.Pkg().Path() == "io" && object.Name() == "ErrShortWrite":
		return bpfSentinelErrShortWrite, true
	case object.Pkg().Path() == "io" && object.Name() == "EOF":
		return bpfSentinelErrEOF, true
	default:
		if !isErrorType(object.Type()) {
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
		return bpfErrorTagSentinel | uint64(id), true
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
	return isMemoryType(slice.Elem())
}

func isReadOnlyStringMapGlobalType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	m, ok := types.Unalias(typ).Underlying().(*types.Map)
	if !ok {
		return false
	}
	return isStringType(m.Key()) && isScalar(m.Elem())
}

func rodataStringMapModifiedIR(functions []*FunctionIR, target *GlobalIR) bool {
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
				if inst == nil || inst.Operation != IROpUnOp || inst.Token != token.MUL || len(inst.Args) != 1 {
					continue
				}
				op := fn.Value(inst.Args[0])
				if op == nil || op.Kind != ValGlobal || op.Global != target {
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
					if u.Operation == IROpLookup && len(u.Args) >= 1 && u.Args[0] == inst.ID {
						continue
					}
					if u.Operation == IROpCall && u.Call != nil && u.Call.Builtin == "len" {
						continue
					}
					return true
				}
			}
		}
	}
	return false
}

func isReadOnlyStructPointerGlobalType(typ types.Type) bool {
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
		if isScalar(ft) {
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

func rodataStructPtrModifiedIR(functions []*FunctionIR, target *GlobalIR) bool {
	if target == nil {
		return false
	}
	type paramKey struct {
		fn *FunctionIR
		id ValueID
	}
	seen := make(map[paramKey]bool)
	var ptrValueModified func(fn *FunctionIR, id ValueID) bool
	ptrValueModified = func(fn *FunctionIR, id ValueID) bool {
		if fn == nil || id == NoValue {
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
			case IROpFieldAddr:
				fv := fn.Value(u.ID)
				if fv == nil {
					continue
				}
				for _, fu := range fv.Users {
					if fu == nil {
						continue
					}
					if fu.Operation == IROpUnOp && fu.Token == token.MUL && len(fu.Args) == 1 && fu.Args[0] == u.ID {
						continue
					}
					return true
				}
			case IROpBinOp:
				if u.Token == token.EQL || u.Token == token.NEQ {
					continue
				}
				return true
			case IROpPhi:
				if ptrValueModified(fn, u.ID) {
					return true
				}
			case IROpCall:
				if u.Call != nil && u.Call.StaticCallee != nil && !u.Call.IsInvoke {
					callee := u.Call.StaticCallee
					for i, argID := range u.Call.Args {
						if argID == id {
							if i >= len(callee.Params) || ptrValueModified(callee, callee.Params[i]) {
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
	for _, fn := range functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpUnOp || inst.Token != token.MUL || len(inst.Args) != 1 {
					continue
				}
				op := fn.Value(inst.Args[0])
				if op == nil || op.Kind != ValGlobal || op.Global != target {
					continue
				}
				if ptrValueModified(fn, inst.ID) {
					return true
				}
			}
		}
	}
	return false
}

// rodataSliceElementModifiedIR reports whether any reachable function writes
// through an element address of global's slice or passes it to a call that may
// mutate it (recursively following static callees).
func rodataSliceElementModifiedIR(functions []*FunctionIR, target *GlobalIR) bool {
	if target == nil {
		return false
	}
	type paramKey struct {
		fn *FunctionIR
		id ValueID
	}
	seen := make(map[paramKey]bool)
	var sliceValueModified func(fn *FunctionIR, id ValueID) bool
	sliceValueModified = func(fn *FunctionIR, id ValueID) bool {
		if fn == nil || id == NoValue {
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
			case IROpCall:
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
							if i >= len(callee.Params) || sliceValueModified(callee, callee.Params[i]) {
								return true
							}
						}
					}
					continue
				}
				return true
			case IROpSlice:
				if len(u.Args) >= 1 && u.Args[0] == id {
					if sliceValueModified(fn, u.ID) {
						return true
					}
					continue
				}
				return true
			case IROpPhi:
				if sliceValueModified(fn, u.ID) {
					return true
				}
			case IROpReturn:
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
							if inst == nil || inst.Operation != IROpCall || inst.Call == nil {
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
								if cu != nil && cu.Operation == IROpExtract && cu.FieldIdx == retIdx {
									if sliceValueModified(caller, cu.ID) {
										return true
									}
								}
							}
						}
					}
				}
			case IROpIndexAddr:
				if len(u.Args) != 2 || u.Args[0] != id {
					return true
				}
				if addrHasWriteUserIR(functions, fn, u.ID, make(map[ValueID]bool)) {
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
				if inst != nil && inst.Operation == IROpUnOp && inst.Token == token.MUL && len(inst.Args) == 1 {
					if op := fn.Value(inst.Args[0]); op != nil && op.Kind == ValGlobal && op.Global == target {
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

func addrHasWriteUserIR(functions []*FunctionIR, fn *FunctionIR, addrID ValueID, seen map[ValueID]bool) bool {
	if addrID == NoValue || seen[addrID] {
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
		case IROpUnOp:
			if u.Token == token.MUL && len(u.Args) == 1 && u.Args[0] == addrID {
				continue
			}
			return true
		case IROpFieldAddr, IROpIndexAddr:
			if len(u.Args) >= 1 && u.Args[0] == addrID {
				if addrHasWriteUserIR(functions, fn, u.ID, seen) {
					return true
				}
				continue
			}
			return true
		case IROpBinOp:
			if u.Token == token.EQL || u.Token == token.NEQ {
				continue
			}
			return true
		case IROpCall:
			if u.Call != nil && u.Call.StaticCallee != nil && !u.Call.IsInvoke {
				callee := u.Call.StaticCallee
				for i, argID := range u.Call.Args {
					if argID == addrID {
						if i >= len(callee.Params) || addrHasWriteUserIR(functions, callee, callee.Params[i], make(map[ValueID]bool)) {
							return true
						}
					}
				}
				continue
			}
			return true
		case IROpPhi:
			if addrHasWriteUserIR(functions, fn, u.ID, seen) {
				return true
			}
		case IROpReturn:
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
						if inst == nil || inst.Operation != IROpCall || inst.Call == nil {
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
							if addrHasWriteUserIR(functions, caller, inst.ID, make(map[ValueID]bool)) {
								return true
							}
							continue
						}
						callVal := caller.Value(inst.ID)
						if callVal == nil {
							continue
						}
						for _, cu := range callVal.Users {
							if cu != nil && cu.Operation == IROpExtract && cu.FieldIdx == retIdx {
								if addrHasWriteUserIR(functions, caller, cu.ID, make(map[ValueID]bool)) {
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

func orderedGlobalInitializationPackages(root *types.Package, needed map[*types.Package]bool, sources sourcePackageMap) []*types.Package {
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

func globalSourceErrorIR(sources sourcePackageMap, global *GlobalIR, message string) error {
	formatted := FormatError("%s", message)
	if global == nil || global.Object == nil {
		return formatted
	}
	if source := sources[global.Object.Pkg()]; source != nil {
		return wrapSourceError(source.Fset, global.Pos, formatted)
	}
	return formatted
}

func (layout *globalLayout) sectionsForUsedGlobals() []objectDataSection {
	if layout == nil || len(layout.usedIR) == 0 {
		return nil
	}
	usedSections := make(map[string]bool)
	for global := range layout.usedIR {
		if location, ok := layout.locations[global]; ok {
			usedSections[location.section] = true
		}
	}
	var sections []objectDataSection
	for _, section := range layout.sections {
		if usedSections[section.name] {
			sections = append(sections, section)
		}
	}
	return sections
}

func (layout *globalLayout) hasUsedGlobals() bool {
	if layout == nil {
		return false
	}
	for global := range layout.usedIR {
		if location, ok := layout.locations[global]; ok && location.section != "" {
			return true
		}
	}
	return false
}

func (layout *globalLayout) addressIR(global *GlobalIR) (globalAddress, bool) {
	if layout == nil || global == nil {
		return globalAddress{}, false
	}
	address, ok := layout.locations[global]
	return address, ok
}

func (layout *globalLayout) addMaps(specs map[string]*ebpf.MapSpec, resources map[string]mapResource, sources []objectDataSection) error {
	for _, section := range sources {
		if err := addObjectDataSectionMap(specs, resources, section); err != nil {
			return err
		}
	}
	return nil
}

func allZero(data []byte) bool {
	for _, value := range data {
		if value != 0 {
			return false
		}
	}
	return true
}

func isGlobalDataSection(name string) bool {
	return name == ".data" || name == ".bss" || strings.HasPrefix(name, ".rodata") || strings.HasPrefix(name, ".bss.")
}

// initPlan records package variables whose initial values can be reproduced
// from Go's typed syntax without running user code.
type initPlan struct {
	values             map[*types.Var][]byte
	sliceLengths       map[*types.Var]int64
	structPtrs         map[*types.Var]*rodataStructPtrInit
	stringMaps         map[*types.Var]*rodataStringMapInfo
	stringArrays       map[*types.Var][]string
	unsupported        map[*types.Var]string
	constants          map[*types.Var]constant.Value
	order              []*types.Var
	unsupportedInit    string
	unsupportedInitPos token.Pos
}

func planPackageInitializersWithFilter(source *sourcePackage, sharedConstants map[*types.Var]constant.Value, usedVars map[*types.Var]bool) *initPlan {
	constants := make(map[*types.Var]constant.Value)
	if sharedConstants != nil {
		constants = sharedConstants
	}
	plan := &initPlan{
		values:       make(map[*types.Var][]byte),
		sliceLengths: make(map[*types.Var]int64),
		structPtrs:   make(map[*types.Var]*rodataStructPtrInit),
		stringMaps:   make(map[*types.Var]*rodataStringMapInfo),
		stringArrays: make(map[*types.Var][]string),
		unsupported:  make(map[*types.Var]string),
		constants:    constants,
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
		if !ok || variable.IsField() || !isScalar(variable.Type()) || plan.unsupported[variable] != "" {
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

func planInitFunctions(plan *initPlan, source *sourcePackage, usedVars map[*types.Var]bool) {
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

func orderedPackageSyntax(source *sourcePackage) []*ast.File {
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

func packageGlobalInitializationDependencies(source *sourcePackage) []*types.Package {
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

func applyInitStatement(plan *initPlan, statement ast.Stmt, source *sourcePackage) error {
	switch statement := statement.(type) {
	case *ast.AssignStmt:
		if statement.Tok != token.ASSIGN || len(statement.Lhs) != len(statement.Rhs) {
			return FormatError("init assignment must be a one-to-one assignment to package globals")
		}
		if len(statement.Lhs) == 1 {
			if identifier, ok := unparen(statement.Lhs[0]).(*ast.Ident); ok {
				if variable, ok := source.TypesInfo.Uses[identifier].(*types.Var); ok && variable.Pkg() == source.Types && isChannelType(variable.Type()) {
					// Channel initialization has its own lowering and validation path.
					return nil
				}
				if variable, ok := source.TypesInfo.Uses[identifier].(*types.Var); ok && variable.Pkg() == source.Types && isReadOnlyStringMapGlobalType(variable.Type()) {
					if call, ok := unparen(statement.Rhs[0]).(*ast.CallExpr); ok {
						if fnID, ok := unparen(call.Fun).(*ast.Ident); ok && fnID.Name == "make" {
							if m, ok := types.Unalias(variable.Type()).Underlying().(*types.Map); ok {
								plan.stringMaps[variable] = &rodataStringMapInfo{valType: m.Elem()}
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
				return FormatError("init assignment target must be a package-level scalar variable")
			}
			variable, ok := source.TypesInfo.Uses[identifier].(*types.Var)
			if !ok || variable.Pkg() != source.Types || variable.IsField() || !isScalar(variable.Type()) {
				return FormatError("init assignment target %s is not a supported package-level scalar", identifier.Name)
			}
			if plan.unsupported[variable] != "" {
				return FormatError("init assignment depends on unsupported initializer for %s", variable.Name())
			}
			variables[index] = variable
			value, err := evalStaticInitializer(statement.Rhs[index], source.TypesInfo, plan.constants)
			if err != nil {
				return WrapError(fmt.Sprintf("init assignment to %s", variable.Name()), err)
			}
			values[index] = normalizeStaticConstant(value, variable.Type(), source.TypesSizes)
		}
		for index, variable := range variables {
			plan.constants[variable] = values[index]
			data := make([]byte, source.TypesSizes.Sizeof(variable.Type()))
			if err := writeGlobalScalar(data, 0, variable.Type(), values[index], source.TypesSizes); err != nil {
				return WrapError(fmt.Sprintf("init assignment to %s", variable.Name()), err)
			}
			plan.values[variable] = data
		}
		return nil
	case *ast.IncDecStmt:
		identifier, ok := unparen(statement.X).(*ast.Ident)
		if !ok {
			return FormatError("init increment target must be a package-level integer variable")
		}
		variable, ok := source.TypesInfo.Uses[identifier].(*types.Var)
		if !ok || variable.Pkg() != source.Types || variable.IsField() || !isInteger(variable.Type()) {
			return FormatError("init increment target %s is not a supported package-level integer", identifier.Name)
		}
		current, ok := plan.constants[variable]
		if !ok || current.Kind() != constant.Int {
			return FormatError("init increment target %s has no statically known value", variable.Name())
		}
		delta := constant.MakeInt64(1)
		operator := token.ADD
		if statement.Tok == token.DEC {
			operator = token.SUB
		}
		value := normalizeStaticConstant(constant.BinaryOp(current, operator, delta), variable.Type(), source.TypesSizes)
		plan.constants[variable] = value
		data := make([]byte, source.TypesSizes.Sizeof(variable.Type()))
		if err := writeGlobalScalar(data, 0, variable.Type(), value, source.TypesSizes); err != nil {
			return WrapError(fmt.Sprintf("init increment of %s", variable.Name()), err)
		}
		plan.values[variable] = data
		return nil
	case *ast.ForStmt:
		if err := applyInitStringMapForLoop(plan, statement, source); err == nil {
			return nil
		}
		return FormatError("init statement %T is not a statically reproducible global assignment", statement)
	default:
		return FormatError("init statement %T is not a statically reproducible global assignment", statement)
	}
}

func applyInitStringMapForLoop(plan *initPlan, loop *ast.ForStmt, source *sourcePackage) error {
	if loop == nil || loop.Init == nil || loop.Cond == nil || loop.Post == nil || loop.Body == nil || len(loop.Body.List) != 1 {
		return FormatError("unsupported init for-loop")
	}
	initAssign, ok := loop.Init.(*ast.AssignStmt)
	if !ok || initAssign.Tok != token.DEFINE || len(initAssign.Lhs) != 1 || len(initAssign.Rhs) != 1 {
		return FormatError("unsupported init for-loop header")
	}
	iterID, ok := initAssign.Lhs[0].(*ast.Ident)
	if !ok {
		return FormatError("unsupported init for-loop variable")
	}
	iterVar, ok := source.TypesInfo.Defs[iterID].(*types.Var)
	if !ok {
		return FormatError("unsupported init for-loop variable def")
	}
	startVal, err := evalStaticInitializer(initAssign.Rhs[0], source.TypesInfo, plan.constants)
	if err != nil || startVal.Kind() != constant.Int {
		return FormatError("non-constant init for-loop start")
	}
	startIdx, ok := constant.Int64Val(startVal)
	if !ok {
		return FormatError("non-int64 init for-loop start")
	}
	condBin, ok := unparen(loop.Cond).(*ast.BinaryExpr)
	if !ok || (condBin.Op != token.LSS && condBin.Op != token.LEQ) {
		return FormatError("unsupported init for-loop condition")
	}
	condLeft, ok := unparen(condBin.X).(*ast.Ident)
	if !ok || source.TypesInfo.Uses[condLeft] != iterVar {
		return FormatError("unsupported init for-loop condition variable")
	}
	endVal, err := evalStaticInitializer(condBin.Y, source.TypesInfo, plan.constants)
	if err != nil || endVal.Kind() != constant.Int {
		return FormatError("non-constant init for-loop bound")
	}
	endIdx, ok := constant.Int64Val(endVal)
	if !ok {
		return FormatError("non-int64 init for-loop bound")
	}
	if condBin.Op == token.LEQ {
		endIdx++
	}
	if endIdx < startIdx || endIdx-startIdx > 256 {
		return FormatError("init for-loop bound out of range")
	}
	postInc, ok := loop.Post.(*ast.IncDecStmt)
	if !ok || postInc.Tok != token.INC {
		return FormatError("unsupported init for-loop post")
	}
	postID, ok := unparen(postInc.X).(*ast.Ident)
	if !ok || source.TypesInfo.Uses[postID] != iterVar {
		return FormatError("unsupported init for-loop post variable")
	}
	bodyAssign, ok := loop.Body.List[0].(*ast.AssignStmt)
	if !ok || bodyAssign.Tok != token.ASSIGN || len(bodyAssign.Lhs) != 1 || len(bodyAssign.Rhs) != 1 {
		return FormatError("unsupported init for-loop body")
	}
	lhsIdx, ok := unparen(bodyAssign.Lhs[0]).(*ast.IndexExpr)
	if !ok {
		return FormatError("unsupported init for-loop map update")
	}
	mapID, ok := unparen(lhsIdx.X).(*ast.Ident)
	if !ok {
		return FormatError("unsupported init for-loop map target")
	}
	mapVar, ok := source.TypesInfo.Uses[mapID].(*types.Var)
	if !ok || plan.stringMaps[mapVar] == nil {
		return FormatError("init for-loop target is not a planned string map")
	}
	keyIdx, ok := unparen(lhsIdx.Index).(*ast.IndexExpr)
	if !ok {
		return FormatError("unsupported init for-loop key expression")
	}
	arrID, ok := unparen(keyIdx.X).(*ast.Ident)
	if !ok {
		return FormatError("unsupported init for-loop string array")
	}
	arrVar, ok := source.TypesInfo.Uses[arrID].(*types.Var)
	if !ok || len(plan.stringArrays[arrVar]) == 0 {
		return FormatError("init for-loop key source is not a constant string array")
	}
	keySubID, ok := unparen(keyIdx.Index).(*ast.Ident)
	if !ok || source.TypesInfo.Uses[keySubID] != iterVar {
		return FormatError("unsupported init for-loop key index")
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
			return FormatError("init for-loop index %d out of range", i)
		}
		plan.constants[iterVar] = constant.MakeInt64(i)
		valConst, err := evalStaticInitializer(bodyAssign.Rhs[0], source.TypesInfo, plan.constants)
		if err != nil {
			return err
		}
		bits, err := scalarConstantBits(valConst, sm.valType, source.TypesSizes)
		if err != nil {
			return err
		}
		sm.entries = append(sm.entries, rodataStringMapEntry{key: arr[i], value: bits})
	}
	return nil
}

func zeroStaticConstant(typ types.Type) constant.Value {
	if isBool(typ) {
		return constant.MakeBool(false)
	}
	return constant.MakeInt64(0)
}

func planVariableInitializer(plan *initPlan, variable *types.Var, expression ast.Expr, source *sourcePackage) error {
	if arr, ok := types.Unalias(variable.Type()).Underlying().(*types.Array); ok && isStringType(arr.Elem()) {
		return planReadOnlyStringArrayInitializer(plan, variable, arr, expression, source)
	}
	if isReadOnlyStringMapGlobalType(variable.Type()) {
		return planReadOnlyStringMapInitializer(plan, variable, expression, source)
	}
	if slice, ok := types.Unalias(variable.Type()).Underlying().(*types.Slice); ok && isMemoryType(slice.Elem()) {
		return planReadOnlySliceInitializer(plan, variable, slice.Elem(), expression, source)
	}
	if isReadOnlyStructPointerGlobalType(variable.Type()) {
		if ptr, ok := types.Unalias(variable.Type()).Underlying().(*types.Pointer); ok {
			if st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct); ok {
				return planReadOnlyStructPtrInitializer(plan, variable, st, expression, source)
			}
		}
	}
	size := source.TypesSizes.Sizeof(variable.Type())
	if size <= 0 || size > int64(^uint(0)>>1) {
		return FormatError("initializer has unsupported size %d", size)
	}
	data := make([]byte, int(size))
	if err := encodeGlobalValue(data, 0, variable.Type(), expression, source.TypesInfo, source.TypesSizes, plan.constants); err != nil {
		return err
	}
	plan.values[variable] = data
	if isScalar(variable.Type()) {
		value, err := evalStaticInitializer(expression, source.TypesInfo, plan.constants)
		if err == nil {
			plan.constants[variable] = normalizeStaticConstant(value, variable.Type(), source.TypesSizes)
		}
	}
	return nil
}

func planReadOnlyStringArrayInitializer(plan *initPlan, variable *types.Var, arr *types.Array, expression ast.Expr, source *sourcePackage) error {
	lit, ok := unparen(expression).(*ast.CompositeLit)
	if !ok || arr.Len() <= 0 || arr.Len() > 4096 {
		return FormatError("string array initializer must be a bounded composite literal")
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
			return FormatError("string array index %d out of range", idx)
		}
		tv, ok := source.TypesInfo.Types[unparen(valExpr)]
		if !ok || tv.Value == nil || tv.Value.Kind() != constant.String {
			return FormatError("string array element %d is not a constant string", idx)
		}
		elems[idx] = constant.StringVal(tv.Value)
		nextIdx = idx + 1
	}
	plan.stringArrays[variable] = elems
	return nil
}

func planReadOnlyStringMapInitializer(plan *initPlan, variable *types.Var, expression ast.Expr, source *sourcePackage) error {
	lit, ok := unparen(expression).(*ast.CompositeLit)
	if !ok {
		return FormatError("string map initializer must be a composite literal")
	}
	m, ok := types.Unalias(variable.Type()).Underlying().(*types.Map)
	if !ok {
		return FormatError("string map initializer has non-map type")
	}
	if len(lit.Elts) == 0 || len(lit.Elts) > 256 {
		return FormatError("string map initializer size %d is unsupported", len(lit.Elts))
	}
	sm := &rodataStringMapInfo{valType: m.Elem(), entries: make([]rodataStringMapEntry, 0, len(lit.Elts))}
	for _, elt := range lit.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			return FormatError("string map literal element must be key: value")
		}
		ktv, ok := source.TypesInfo.Types[unparen(kv.Key)]
		if !ok || ktv.Value == nil || ktv.Value.Kind() != constant.String {
			return FormatError("string map key is not a constant string")
		}
		vConst, err := evalStaticInitializer(kv.Value, source.TypesInfo, plan.constants)
		if err != nil {
			return err
		}
		bits, err := scalarConstantBits(vConst, m.Elem(), source.TypesSizes)
		if err != nil {
			return err
		}
		sm.entries = append(sm.entries, rodataStringMapEntry{key: constant.StringVal(ktv.Value), value: bits})
	}
	plan.stringMaps[variable] = sm
	return nil
}

func scalarConstantBits(value constant.Value, typ types.Type, sizes types.Sizes) (uint64, error) {
	value = normalizeStaticConstant(value, typ, sizes)
	typ = types.Unalias(typ)
	basic, ok := typ.Underlying().(*types.Basic)
	if !ok {
		return 0, FormatError("scalar initializer has non-basic type %s", typ)
	}
	if basic.Info()&types.IsBoolean != 0 {
		if value.Kind() != constant.Bool {
			return 0, FormatError("boolean initializer has non-boolean value %s", value)
		}
		if constant.BoolVal(value) {
			return 1, nil
		}
		return 0, nil
	}
	if basic.Info()&types.IsUnsigned != 0 {
		bits, ok := constant.Uint64Val(constant.ToInt(value))
		if !ok {
			return 0, FormatError("unsigned initializer %s is not representable as uint64", value)
		}
		return bits, nil
	}
	iv, ok := constant.Int64Val(constant.ToInt(value))
	if !ok {
		return 0, FormatError("signed initializer %s is not representable as int64", value)
	}
	return uint64(iv), nil
}

func planReadOnlySliceInitializer(plan *initPlan, variable *types.Var, elemType types.Type, expression ast.Expr, source *sourcePackage) error {
	expr := unparen(expression)
	if id, ok := expr.(*ast.Ident); ok {
		if refVar, ok := source.TypesInfo.Uses[id].(*types.Var); ok {
			if data, hasData := plan.values[refVar]; hasData && plan.sliceLengths[refVar] > 0 {
				plan.values[variable] = append([]byte(nil), data...)
				plan.sliceLengths[variable] = plan.sliceLengths[refVar]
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
					plan.values[variable] = []byte(s)
					plan.sliceLengths[variable] = int64(len(s))
					return nil
				}
			}
			if inner, ok := unparen(call.Args[0]).(*ast.CallExpr); ok && len(inner.Args) == 1 {
				if isStringType(source.TypesInfo.TypeOf(inner)) {
					if iv, ok := source.TypesInfo.Types[inner.Args[0]]; ok && iv.Value != nil && iv.Value.Kind() == constant.Int {
						if r, ok := constant.Int64Val(iv.Value); ok {
							s := string(rune(r))
							if len(s) > 0 {
								plan.values[variable] = []byte(s)
								plan.sliceLengths[variable] = int64(len(s))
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
	return nil
}

func planReadOnlyStructPtrInitializer(plan *initPlan, variable *types.Var, st *types.Struct, expression ast.Expr, source *sourcePackage) error {
	expr := unparen(expression)
	if id, ok := expr.(*ast.Ident); ok {
		if refVar, ok := source.TypesInfo.Uses[id].(*types.Var); ok {
			if refInit := plan.structPtrs[refVar]; refInit != nil {
				plan.structPtrs[variable] = refInit
				return nil
			}
		}
	}
	unary, ok := expr.(*ast.UnaryExpr)
	if !ok || unary.Op != token.AND {
		return FormatError("struct pointer initializer must be &StructLit{...} or an alias")
	}
	literal, ok := unparen(unary.X).(*ast.CompositeLit)
	if !ok {
		return FormatError("struct pointer initializer must be &StructLit{...}")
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
		if isScalar(ft) {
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
				return err
			}
			valExpr = kv.Value
		} else {
			fieldPos++
		}
		if idx < 0 || idx >= st.NumFields() {
			return FormatError("struct field index %d is out of range", idx)
		}
		ft := st.Field(idx).Type()
		if isScalar(ft) {
			cv, err := evalStaticInitializer(valExpr, source.TypesInfo, plan.constants)
			if err != nil {
				return WrapError(fmt.Sprintf("field %s", st.Field(idx).Name()), err)
			}
			sp.scalarFields[idx] = normalizeStaticConstant(cv, ft, source.TypesSizes)
		} else if sl, ok := types.Unalias(ft).Underlying().(*types.Slice); ok {
			data, length, err := evalReadOnlySliceLiteral(sl.Elem(), valExpr, source, plan.constants, true)
			if err != nil {
				return WrapError(fmt.Sprintf("field %s", st.Field(idx).Name()), err)
			}
			sp.sliceData[idx] = data
			sp.sliceLengths[idx] = length
			sp.sliceElems[idx] = sl.Elem()
		}
	}
	plan.structPtrs[variable] = sp
	return nil
}

func evalReadOnlySliceLiteral(elemType types.Type, expr ast.Expr, source *sourcePackage, constants map[*types.Var]constant.Value, allowEmpty bool) ([]byte, int64, error) {
	expr = unparen(expr)
	if id, ok := expr.(*ast.Ident); ok && id.Name == "nil" && allowEmpty {
		return nil, 0, nil
	}
	literal, ok := expr.(*ast.CompositeLit)
	if !ok {
		return nil, 0, FormatError("slice initializer must be a composite literal")
	}
	stride := source.TypesSizes.Sizeof(elemType)
	if stride <= 0 {
		return nil, 0, FormatError("slice element has unsupported size %d", stride)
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
			return nil, 0, FormatError("slice initializer index %d is negative", idx)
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
		return nil, 0, FormatError("empty slice literal is not supported as a .rodata table")
	}
	length := maxIdx + 1
	const maxRodataSliceBytes = 1 << 20
	if length > maxRodataSliceBytes/stride {
		return nil, 0, FormatError("slice initializer size %d exceeds 1 MiB .rodata limit", length*stride)
	}
	data := make([]byte, int(length*stride))
	for _, e := range elems {
		if err := encodeGlobalValue(data, int(e.idx*stride), elemType, e.expr, source.TypesInfo, source.TypesSizes, constants); err != nil {
			return nil, 0, WrapError(fmt.Sprintf("slice element %d", e.idx), err)
		}
	}
	return data, length, nil
}

func encodeGlobalValue(data []byte, base int, typ types.Type, expression ast.Expr, info *types.Info, sizes types.Sizes, globals map[*types.Var]constant.Value) error {
	typ = types.Unalias(typ)
	if base < 0 || base > len(data) {
		return FormatError("initializer offset %d is outside its global", base)
	}
	if expression == nil {
		return nil
	}
	expression = unparen(expression)
	switch underlying := typ.Underlying().(type) {
	case *types.Basic:
		if underlying.Info()&(types.IsBoolean|types.IsInteger) == 0 {
			return FormatError("initializer type %s is not a supported boolean or integer", typ)
		}
		value, err := evalStaticInitializer(expression, info, globals)
		if err != nil {
			return err
		}
		return writeGlobalScalar(data, base, typ, value, sizes)
	case *types.Array:
		literal, ok := expression.(*ast.CompositeLit)
		if !ok {
			return FormatError("array initializer must be a composite literal")
		}
		stride := sizes.Sizeof(underlying.Elem())
		if stride < 0 || underlying.Len() > int64(len(data))/max(int64(1), stride) {
			return FormatError("array initializer exceeds its global storage")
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
				return FormatError("array initializer index %d is outside [0, %d)", index, underlying.Len())
			}
			if err := encodeGlobalValue(data, base+int(index*stride), underlying.Elem(), element, info, sizes, globals); err != nil {
				return WrapError(fmt.Sprintf("array element %d", index), err)
			}
		}
		return nil
	case *types.Struct:
		literal, ok := expression.(*ast.CompositeLit)
		if !ok {
			return FormatError("struct initializer must be a composite literal")
		}
		offsets := sizes.Offsetsof(structFields(underlying))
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
				return FormatError("struct initializer field index %d is outside [0, %d)", index, underlying.NumFields())
			}
			field := underlying.Field(index)
			if err := encodeGlobalValue(data, base+int(offsets[index]), field.Type(), element, info, sizes, globals); err != nil {
				return WrapError(fmt.Sprintf("field %s", field.Name()), err)
			}
		}
		return nil
	default:
		return FormatError("initializer type %s is not a fixed scalar, array, or struct", typ)
	}
}

func staticArrayIndex(expression ast.Expr, info *types.Info, globals map[*types.Var]constant.Value) (int64, error) {
	value, err := evalStaticInitializer(expression, info, globals)
	if err != nil {
		return 0, WrapError("array literal index", err)
	}
	index, ok := constant.Int64Val(constant.ToInt(value))
	if !ok {
		return 0, FormatError("array literal index is not representable as int64")
	}
	return index, nil
}

func staticStructFieldIndex(expression ast.Expr, structure *types.Struct, info *types.Info) (int, error) {
	identifier, ok := unparen(expression).(*ast.Ident)
	if !ok {
		return 0, FormatError("struct literal keys must name a direct field")
	}
	field, ok := info.Uses[identifier].(*types.Var)
	if !ok {
		return 0, FormatError("struct literal key %q does not resolve to a field", identifier.Name)
	}
	for index := 0; index < structure.NumFields(); index++ {
		if structure.Field(index) == field {
			return index, nil
		}
	}
	return 0, FormatError("struct literal key %q is not a field of %s", identifier.Name, structure)
}

func evalStaticInitializer(expression ast.Expr, info *types.Info, globals map[*types.Var]constant.Value) (constant.Value, error) {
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
		return evalStaticInitializer(expression.X, info, globals)
	case *ast.UnaryExpr:
		value, err := evalStaticInitializer(expression.X, info, globals)
		if err != nil {
			return nil, err
		}
		if expression.Op == token.ADD || expression.Op == token.SUB || expression.Op == token.NOT || expression.Op == token.XOR {
			return normalizeExpressionConstant(constant.UnaryOp(expression.Op, value, 0), expression, info), nil
		}
	case *ast.BinaryExpr:
		left, err := evalStaticInitializer(expression.X, info, globals)
		if err != nil {
			return nil, err
		}
		right, err := evalStaticInitializer(expression.Y, info, globals)
		if err != nil {
			return nil, err
		}
		var value constant.Value
		if expression.Op == token.SHL || expression.Op == token.SHR {
			shift, ok := constant.Uint64Val(constant.ToInt(right))
			if !ok {
				return nil, FormatError("shift count is not representable as uint64")
			}
			value = constant.Shift(left, expression.Op, uint(shift))
		} else {
			value = constant.BinaryOp(left, expression.Op, right)
		}
		return normalizeExpressionConstant(value, expression, info), nil
	case *ast.CallExpr:
		if len(expression.Args) == 1 {
			if function := info.Types[expression.Fun]; function.IsType() {
				value, err := evalStaticInitializer(expression.Args[0], info, globals)
				if err != nil {
					return nil, err
				}
				return normalizeExpressionConstant(value, expression, info), nil
			}
		}
	}
	return nil, FormatError("initializer expression %T is not a reproducible constant expression", expression)
}

func normalizeExpressionConstant(value constant.Value, expression ast.Expr, info *types.Info) constant.Value {
	if typed, ok := info.Types[expression]; ok {
		return normalizeStaticConstant(value, typed.Type, nil)
	}
	return value
}

func normalizeStaticConstant(value constant.Value, typ types.Type, sizes types.Sizes) constant.Value {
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

func writeGlobalScalar(data []byte, offset int, typ types.Type, value constant.Value, sizes types.Sizes) error {
	size := sizes.Sizeof(typ)
	if size <= 0 || size > 8 || offset < 0 || offset+int(size) > len(data) {
		return FormatError("scalar initializer has unsupported size %d", size)
	}
	typ = types.Unalias(typ)
	basic, ok := typ.Underlying().(*types.Basic)
	if !ok {
		return FormatError("scalar initializer has non-basic type %s", typ)
	}
	var bits uint64
	if basic.Info()&types.IsBoolean != 0 {
		if value.Kind() != constant.Bool {
			return FormatError("boolean initializer has non-boolean value %s", value)
		}
		if constant.BoolVal(value) {
			bits = 1
		}
	} else if basic.Info()&types.IsUnsigned != 0 {
		var ok bool
		bits, ok = constant.Uint64Val(constant.ToInt(value))
		if !ok {
			return FormatError("unsigned initializer %s is not representable as uint64", value)
		}
	} else {
		integer, ok := constant.Int64Val(constant.ToInt(value))
		if !ok {
			return FormatError("signed initializer %s is not representable as int64", value)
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
		return FormatError("scalar initializer has unsupported size %d", size)
	}
	return nil
}

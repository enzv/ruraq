// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"hash/fnv"
	"math"
	"net/netip"
	"reflect"
	"sort"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
)

const (
	bpfFlagNoPrealloc        uint32 = 1 << 0
	bpfFlagMMapable          uint32 = 1 << 10
	bpfFlagCurrentCPU        int64  = 0xffffffff
	maxArenaPages            uint64 = 1 << 16
	portableArenaPageSize    uint64 = 64 << 10
	uniqueCanonMapMaxEntries uint32 = 1024
	slogRingBufMapName              = ".ruraq.slog"
	slogRingBufDefaultBytes  uint32 = 256 << 10
)

const (
	mapOpNone                   = mir.MapOpNone
	mapOpLookup                 = mir.MapOpLookup
	mapOpUpdate                 = mir.MapOpUpdate
	mapOpDelete                 = mir.MapOpDelete
	mapOpPerfOutput             = mir.MapOpPerfOutput
	mapOpAllocPages             = mir.MapOpAllocPages
	mapOpFreePages              = mir.MapOpFreePages
	mapOpRedirect               = mir.MapOpRedirect
	mapOpPush                   = mir.MapOpPush
	mapOpPop                    = mir.MapOpPop
	mapOpPeek                   = mir.MapOpPeek
	mapOpBloomInsert            = mir.MapOpBloomInsert
	mapOpBloomContains          = mir.MapOpBloomContains
	mapOpStackCapture           = mir.MapOpStackCapture
	mapOpSockRedirectSKB        = mir.MapOpSockRedirectSKB
	mapOpSockRedirectMsg        = mir.MapOpSockRedirectMsg
	mapOpTaskStorageLookup      = mir.MapOpTaskStorageLookup
	mapOpTaskStorageLoadOrStore = mir.MapOpTaskStorageLoadOrStore
	mapOpTaskStorageDelete      = mir.MapOpTaskStorageDelete
)

type mapKindContract = mir.MapKindContract

type mapOperationContract = mir.MapOperationContract

type mapKindMeta struct {
	name     string
	capField string
}

var nativeMapKindMeta = map[ebpf.MapType]mapKindMeta{
	ebpf.Hash:           {"map", "MaxEntries"},
	ebpf.PerCPUHash:     {"percpu map", "MaxEntries"},
	ebpf.LRUHash:        {"lru map", "MaxEntries"},
	ebpf.LRUCPUHash:     {"lru,percpu map", "MaxEntries"},
	ebpf.Array:          {"array", ""},
	ebpf.PerCPUArray:    {"percpu array", ""},
	ebpf.RingBuf:        {"chan<-", "Size"},
	ebpf.UserRingbuf:    {"<-chan", "Size"},
	ebpf.Queue:          {"chan", "MaxEntries"},
	ebpf.Stack:          {"stack", "MaxEntries"},
	ebpf.LPMTrie:        {"LPMTrie", "MaxEntries"},
	ebpf.BloomFilter:    {"bloom", "MaxEntries"},
	ebpf.PerfEventArray: {"perf", "MaxEntries"},
	ebpf.DevMap:         {"devmap", ""},
	ebpf.DevMapHash:     {"devmap hash", "MaxEntries"},
	ebpf.SockMap:        {"sockmap", ""},
	ebpf.SockHash:       {"sockhash", "MaxEntries"},
	ebpf.ProgramArray:   {"program array", ""},
	ebpf.ArrayOfMaps:    {"array of maps", ""},
	ebpf.HashOfMaps:     {"map of maps", "MaxEntries"},
	ebpf.TaskStorage:    {"task storage", ""},
	ebpf.CgroupStorage:  {"cgroup storage", ""},
}

func mapKindContractFromSpec(spec mir.MapSpec, name, capField string) mapKindContract {
	return mapKindContract{
		Name:           name,
		Kind:           spec.KernelKind,
		CapacityField:  capField,
		DefaultFlags:   spec.DefaultFlags,
		Keyless:        spec.Traits.Has(mir.MapTraitKeyless),
		FixedUint32Key: spec.Traits.Has(mir.MapTraitFixedU32Key),
		OmitBTFKey:     spec.Traits.Has(mir.MapTraitOmitBTFKey),
		OmitBTFValue:   spec.Traits.Has(mir.MapTraitOmitBTFVal),
		OmitMaxEntries: spec.Traits.Has(mir.MapTraitOmitMaxEntries),
		AllowKptr:      spec.Traits.Has(mir.MapTraitAllowKptr),
		AllowDelete:    spec.Traits.Has(mir.MapTraitAllowDelete),
		NoCapacity:     spec.Traits.Has(mir.MapTraitNoCap),
	}
}

var mapKindContracts = func() map[string]mapKindContract {
	out := make(map[string]mapKindContract, 3)
	for _, item := range []struct {
		name     string
		kind     ebpf.MapType
		capField string
	}{
		{"CPUMap", ebpf.CPUMap, "MaxEntries"},
		{"XSKMap", ebpf.XSKMap, "MaxEntries"},
		{"Arena", ebpf.Arena, "MaxPages"},
	} {
		if spec, ok := mir.LookupMapSpec(item.kind); ok {
			out[item.name] = mapKindContractFromSpec(spec, item.name, item.capField)
		}
	}
	return out
}()

func nativeMapKindContract(kind ebpf.MapType) (mapKindContract, bool) {
	meta, ok := nativeMapKindMeta[kind]
	if !ok {
		return mapKindContract{}, false
	}
	spec, ok := mir.LookupMapSpec(kind)
	if !ok {
		return mapKindContract{}, false
	}
	return mapKindContractFromSpec(spec, meta.name, meta.capField), true
}

func isNetInterfaceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net" && named.Obj().Name() == "Interface"
}

func isNetConnType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	unaliased := types.Unalias(typ)
	if ptr, ok := unaliased.(*types.Pointer); ok {
		named, ok := types.Unalias(ptr.Elem()).(*types.Named)
		if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "net" {
			return false
		}
		switch named.Obj().Name() {
		case "TCPConn", "UDPConn", "UnixConn":
			return true
		}
		return false
	}
	named, ok := unaliased.(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net" && named.Obj().Name() == "Conn"
}

func isKernelTaskPointerType(typ types.Type, ruraqPackagePath string) bool {
	if typ == nil {
		return false
	}
	ptr, ok := types.Unalias(typ).(*types.Pointer)
	if !ok {
		return false
	}
	return isRURAQType(ptr.Elem(), ruraqPackagePath, "Task")
}

func isKernelCgroupPointerType(typ types.Type, ruraqPackagePath string) bool {
	if typ == nil {
		return false
	}
	ptr, ok := types.Unalias(typ).(*types.Pointer)
	if !ok {
		return false
	}
	return isRURAQType(ptr.Elem(), ruraqPackagePath, "Cgroup")
}

func resolveMapKind(named *types.Named, ruraqPackagePath string) (mapKindContract, bool) {
	if named == nil || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != ruraqPackagePath {
		return mapKindContract{}, false
	}
	contract, ok := mapKindContracts[named.Obj().Name()]
	return contract, ok
}

// resolveMapOperationIR resolves a map method from the compiler's canonical
// external function description. Map planning and lowering can use it without
// retaining an SSA function identity.
func resolveMapOperationIR(function *ExternalFunc, packagePath string) (mapOperationContract, bool) {
	if function == nil || function.PkgPath != packagePath || function.Signature == nil {
		return mapOperationContract{}, false
	}
	return resolveMapOperationSignature(function.Name, function.Signature, packagePath)
}

func resolveMapOperationSignature(functionName string, signature *types.Signature, packagePath string) (mapOperationContract, bool) {
	receiver := signature.Recv()
	if receiver == nil {
		return mapOperationContract{}, false
	}
	typ := types.Unalias(receiver.Type())
	if pointer, ok := typ.(*types.Pointer); ok {
		typ = types.Unalias(pointer.Elem())
	}
	named, ok := typ.(*types.Named)
	if !ok {
		return mapOperationContract{}, false
	}
	kindContract, ok := resolveMapKind(named, packagePath)
	if !ok {
		return mapOperationContract{}, false
	}
	name := functionName
	if bracket := strings.IndexByte(name, '['); bracket >= 0 {
		name = name[:bracket]
	}
	switch kindContract.Name {
	case "CPUMap", "XSKMap":
		if name == "Redirect" {
			return mapOperationContract{Kind: kindContract, Op: mapOpRedirect, ReadsMap: true, Helper: asm.FnRedirectMap}, true
		}
	case "Arena":
		switch name {
		case "Alloc":
			return mapOperationContract{Kind: kindContract, Op: mapOpAllocPages, WritesMap: true}, true
		case "Free":
			return mapOperationContract{Kind: kindContract, Op: mapOpFreePages, WritesMap: true}, true
		}
	}
	return mapOperationContract{}, false
}

type mapResource = mir.MapResource

func isSyncMutexType(typ types.Type) bool {
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "sync" && named.Obj().Name() == "Mutex"
}

func syncMutexFieldCount(typ types.Type, seen map[types.Type]bool) int {
	if typ == nil {
		return 0
	}
	typ = types.Unalias(typ)
	if isSyncMutexType(typ) {
		return 1
	}
	if seen[typ] {
		return 0
	}
	seen[typ] = true
	defer delete(seen, typ)
	switch underlying := typ.Underlying().(type) {
	case *types.Array:
		return syncMutexFieldCount(underlying.Elem(), seen) * int(underlying.Len())
	case *types.Struct:
		count := 0
		for index := range underlying.NumFields() {
			count += syncMutexFieldCount(underlying.Field(index).Type(), seen)
		}
		return count
	default:
		return 0
	}
}

func syncMutexFieldOffsets(typ types.Type, sizes types.Sizes) []int64 {
	var walk func(types.Type, int64) []int64
	walk = func(current types.Type, base int64) []int64 {
		current = types.Unalias(current)
		if isSyncMutexType(current) {
			return []int64{base}
		}
		switch underlying := current.Underlying().(type) {
		case *types.Array:
			stride := sizes.Sizeof(underlying.Elem())
			var offsets []int64
			for index := range int(underlying.Len()) {
				offsets = append(offsets, walk(underlying.Elem(), base+int64(index)*stride)...)
			}
			return offsets
		case *types.Struct:
			fields := structFields(underlying)
			fieldOffsets := sizes.Offsetsof(fields)
			var offsets []int64
			for index, field := range fields {
				offsets = append(offsets, walk(field.Type(), base+fieldOffsets[index])...)
			}
			return offsets
		default:
			return nil
		}
	}
	return walk(typ, 0)
}

func mapOperationFunctionIR(call *CallCommonIR) *ExternalFunc {
	if call == nil {
		return nil
	}
	return call.ExternalFunction()
}

func varHasMakeMapInit(obj *types.Var, pkg *sourcePackage) bool {
	if obj == nil || pkg == nil || pkg.TypesInfo == nil {
		return false
	}
	for _, init := range pkg.TypesInfo.InitOrder {
		if len(init.Lhs) == 1 && init.Lhs[0] == obj {
			call, ok := unparen(init.Rhs).(*ast.CallExpr)
			if !ok {
				return false
			}
			id, ok := unparen(call.Fun).(*ast.Ident)
			return ok && id.Name == "make"
		}
	}
	return false
}

func isMapDescriptorIR(global *GlobalIR, packagePath string) bool {
	if global == nil {
		return false
	}
	if global.NativeMapKind != ebpf.UnspecifiedMap {
		return true
	}
	if _, ok := globalKptrSlotType(global.Type, packagePath); ok {
		return true
	}
	typ := types.Unalias(global.Type)
	if pointer, ok := typ.(*types.Pointer); ok {
		typ = types.Unalias(pointer.Elem())
	}
	named, ok := typ.(*types.Named)
	if !ok {
		return false
	}
	_, ok = resolveMapKind(named, packagePath)
	return ok
}

func isMapDescriptorObject(object *types.Var, pkg *sourcePackage, packagePath string) bool {
	if object == nil {
		return false
	}
	if _, ok := globalKptrSlotType(object.Type(), packagePath); ok {
		return true
	}
	typ := types.Unalias(object.Type())
	if named, ok := typ.(*types.Named); ok {
		if _, ok := resolveMapKind(named, packagePath); ok {
			return true
		}
	}
	switch u := typ.(type) {
	case *types.Map, *types.Chan:
		return true
	case *types.Slice:
		return pkg != nil && varHasMakeSliceZeroLen(object, pkg)
	case *types.Array:
		if u.Len() <= 0 {
			return false
		}
		elem := types.Unalias(u.Elem())
		if isNetInterfaceType(elem) || isNetConnType(elem) {
			return true
		}
		if sig, ok := elem.(*types.Signature); ok && supportedProgramArraySignature(sig, packagePath) {
			return true
		}
		if _, ok := elem.(*types.Map); ok {
			return true
		}
		if pkg != nil && !varHasInitializer(object, pkg) {
			return true
		}
		if pkg != nil {
			if dirs, err := collectPackageMapDirectives(pkg, packagePath); err == nil {
				if _, hasDir := dirs[object]; hasDir {
					return true
				}
			}
		}
	}
	return false
}

func varHasMakeSliceZeroLen(object *types.Var, pkg *sourcePackage) bool {
	if object == nil || pkg == nil {
		return false
	}
	for _, file := range pkg.Syntax {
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
					if pkg.TypesInfo.Defs[name] != object || idx >= len(vs.Values) {
						continue
					}
					call, ok := ast.Unparen(vs.Values[idx]).(*ast.CallExpr)
					if !ok || len(call.Args) != 3 {
						return false
					}
					id, ok := call.Fun.(*ast.Ident)
					if !ok || pkg.TypesInfo.Uses[id] != types.Universe.Lookup("make") {
						return false
					}
					lenVal := pkg.TypesInfo.Types[call.Args[1]].Value
					capVal := pkg.TypesInfo.Types[call.Args[2]].Value
					if lenVal == nil || lenVal.Kind() != constant.Int || capVal == nil || capVal.Kind() != constant.Int {
						return false
					}
					l, lok := constant.Uint64Val(lenVal)
					c, cok := constant.Uint64Val(capVal)
					return lok && l == 0 && cok && c > 0 && c <= uint64(^uint32(0))
				}
			}
		}
	}
	return false
}

func varHasInitializer(object *types.Var, pkg *sourcePackage) bool {
	if object == nil || pkg == nil {
		return false
	}
	for _, file := range pkg.Syntax {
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
				for _, name := range vs.Names {
					if pkg.TypesInfo.Defs[name] == object {
						return len(vs.Values) != 0
					}
				}
			}
		}
	}
	return false
}

func channelQualifiesForBPFQueue(module *ModuleIR, global *GlobalIR, pkg *sourcePackage) bool {
	if global == nil || global.Object == nil || pkg == nil {
		return false
	}
	name := global.Name
	if name == "" || len(name) > 15 || !validMapName(name) {
		return false
	}
	// If the channel variable is nil, unbuffered, mutated in init, or aliased by
	// another package variable, leave it to the spin-locked channel planner.
	if !varHasInitializer(global.Object, pkg) {
		return false
	}
	for _, file := range pkg.Syntax {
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
				for idx, ident := range vs.Names {
					if pkg.TypesInfo.Defs[ident] == global.Object {
						if len(vs.Values) == 1 {
							if _, hasCap := resourceCapacity(vs.Values[0], pkg); !hasCap {
								return false
							}
						}
					} else if idx < len(vs.Values) {
						if id, ok := ast.Unparen(vs.Values[idx]).(*ast.Ident); ok && pkg.TypesInfo.Uses[id] == global.Object {
							return false
						}
					}
				}
			}
		}
	}
	// Check the full package AST so every entry in the same package agrees on
	// whether this channel is a BPF_MAP_TYPE_QUEUE or a spin-locked channel.
	varUsesGlobal := func(expr ast.Expr) bool {
		if expr == nil {
			return false
		}
		id, ok := ast.Unparen(expr).(*ast.Ident)
		return ok && pkg.TypesInfo.Uses[id] == global.Object
	}
	for _, file := range pkg.Syntax {
		qualifies := true
		ast.Inspect(file, func(n ast.Node) bool {
			if !qualifies || n == nil {
				return false
			}
			switch node := n.(type) {
			case *ast.SelectStmt:
				if node.Body == nil {
					return true
				}
				usesThis := false
				hasDefault := false
				commCases := 0
				for _, stmt := range node.Body.List {
					cc, ok := stmt.(*ast.CommClause)
					if !ok {
						continue
					}
					if cc.Comm == nil {
						hasDefault = true
						continue
					}
					commCases++
					switch c := cc.Comm.(type) {
					case *ast.SendStmt:
						if varUsesGlobal(c.Chan) {
							usesThis = true
						}
					case *ast.ExprStmt:
						if u, ok := c.X.(*ast.UnaryExpr); ok && u.Op == token.ARROW && varUsesGlobal(u.X) {
							usesThis = true
						}
					case *ast.AssignStmt:
						if len(c.Rhs) == 1 {
							if u, ok := c.Rhs[0].(*ast.UnaryExpr); ok && u.Op == token.ARROW && varUsesGlobal(u.X) {
								usesThis = true
							}
						}
					}
				}
				if usesThis && (commCases > 1 || !hasDefault) {
					qualifies = false
					return false
				}
			case *ast.CallExpr:
				if len(node.Args) == 1 && varUsesGlobal(node.Args[0]) {
					if id, ok := node.Fun.(*ast.Ident); ok && (id.Name == "len" || id.Name == "cap" || id.Name == "close") {
						qualifies = false
						return false
					}
				}
			}
			return true
		})
		if !qualifies {
			return false
		}
	}
	// Check if any reachable IR uses multi-case/blocking select or len/cap/close on it.
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst == nil {
					continue
				}
				switch inst.Operation {
				case IROpSelect:
					if inst.Select != nil && (len(inst.Select.States) > 1 || inst.Select.Blocking) {
						for _, st := range inst.Select.States {
							if g := resourceGlobalFromValueIR(fn, st.Chan, make(map[ValueID]bool)); g == global {
								return false
							}
						}
					}
				case IROpCall:
					if inst.Call != nil && (inst.Call.Builtin == "len" || inst.Call.Builtin == "cap" || inst.Call.Builtin == "close") && len(inst.Call.Args) == 1 {
						if g := resourceGlobalFromValueIR(fn, inst.Call.Args[0], make(map[ValueID]bool)); g == global {
							return false
						}
					}
				}
			}
		}
	}
	return true
}

func annotateGlobalMapDescriptorsIR(module *ModuleIR, sources sourcePackageMap, ruraqPackagePath string) error {
	if module == nil {
		return nil
	}
	onceTargets := findSyncOnceDoTargetsIR(module.Functions, referencedPackageGlobalsIR(module))
	var nonOnceFunctions []*FunctionIR
	if len(onceTargets) > 0 {
		onceCallbacks := make(map[*FunctionIR]bool, len(onceTargets))
		for _, cb := range onceTargets {
			if cb != nil {
				onceCallbacks[cb] = true
			}
		}
		nonOnceFunctions = make([]*FunctionIR, 0, len(module.Functions))
		for _, fn := range module.Functions {
			if !onceCallbacks[fn] {
				nonOnceFunctions = append(nonOnceFunctions, fn)
			}
		}
	} else {
		nonOnceFunctions = module.Functions
	}
	directivesByPkg := make(map[*types.Package]map[*types.Var]mapDirectiveBinding)
	for _, global := range module.Globals {
		if global == nil || global.Object == nil {
			continue
		}
		pkg := sources[global.Object.Pkg()]
		if pkg != nil {
			if _, loaded := directivesByPkg[global.Object.Pkg()]; !loaded {
				dirs, err := collectPackageMapDirectives(pkg, ruraqPackagePath)
				if err != nil {
					return err
				}
				directivesByPkg[global.Object.Pkg()] = dirs
			}
			if dir, ok := directivesByPkg[global.Object.Pkg()][global.Object]; ok {
				copyDir := dir
				global.MapDirective = &copyDir
			}
		}
		typ := types.Unalias(global.Object.Type())
		switch u := typ.(type) {
		case *types.Map:
			if global.MapDirective == nil && isReadOnlyStringMapGlobalType(u) && !varHasMakeMapInit(global.Object, pkg) && !rodataStringMapModifiedIR(nonOnceFunctions, global) {
				continue
			}
			switch {
			case isKernelTaskPointerType(u.Key(), ruraqPackagePath):
				global.NativeMapKind = ebpf.TaskStorage
			case isKernelCgroupPointerType(u.Key(), ruraqPackagePath):
				global.NativeMapKind = ebpf.CgroupStorage
			case isNetipPrefixType(u.Key()):
				global.NativeMapKind = ebpf.LPMTrie
			case isNetInterfaceType(u.Elem()):
				global.NativeMapKind = ebpf.DevMapHash
			case isNetConnType(u.Elem()):
				global.NativeMapKind = ebpf.SockHash
			case global.MapDirective != nil && global.MapDirective.Bloom:
				global.NativeMapKind = ebpf.BloomFilter
			case func() bool { _, ok := types.Unalias(u.Elem()).(*types.Map); return ok }():
				global.NativeMapKind = ebpf.HashOfMaps
			case global.MapDirective != nil && global.MapDirective.LRU && global.MapDirective.PerCPU:
				global.NativeMapKind = ebpf.LRUCPUHash
			case global.MapDirective != nil && global.MapDirective.LRU:
				global.NativeMapKind = ebpf.LRUHash
			case global.MapDirective != nil && global.MapDirective.PerCPU:
				global.NativeMapKind = ebpf.PerCPUHash
			default:
				global.NativeMapKind = ebpf.Hash
			}
		case *types.Slice:
			if pkg != nil && varHasMakeSliceZeroLen(global.Object, pkg) {
				global.NativeMapKind = ebpf.Stack
			}
		case *types.Array:
			if u.Len() <= 0 {
				continue
			}
			elem := types.Unalias(u.Elem())
			if isNetInterfaceType(elem) {
				global.NativeMapKind = ebpf.DevMap
			} else if isNetConnType(elem) {
				global.NativeMapKind = ebpf.SockMap
			} else if sig, ok := elem.(*types.Signature); ok && supportedProgramArraySignature(sig, ruraqPackagePath) {
				global.NativeMapKind = ebpf.ProgramArray
			} else if _, ok := elem.(*types.Map); ok {
				global.NativeMapKind = ebpf.ArrayOfMaps
			} else if global.MapDirective != nil {
				if global.MapDirective.PerCPU {
					global.NativeMapKind = ebpf.PerCPUArray
				} else {
					global.NativeMapKind = ebpf.Array
				}
			} else if pkg != nil && !varHasInitializer(global.Object, pkg) {
				global.NativeMapKind = ebpf.Array
			}
		case *types.Chan:
			if global.MapDirective != nil && global.MapDirective.Perf {
				global.NativeMapKind = ebpf.PerfEventArray
			} else if global.MapDirective != nil && global.MapDirective.Queue {
				global.NativeMapKind = ebpf.Queue
			} else if u.Dir() == types.SendOnly {
				global.NativeMapKind = ebpf.RingBuf
			} else if u.Dir() == types.RecvOnly {
				global.NativeMapKind = ebpf.UserRingbuf
			} else if u.Dir() == types.SendRecv && channelQualifiesForBPFQueue(module, global, pkg) {
				// Also check if another package in sources aliases this channel.
				aliased := false
				for _, otherPkg := range sources {
					if otherPkg == nil || otherPkg == pkg {
						continue
					}
					for _, file := range otherPkg.Syntax {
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
								for _, val := range vs.Values {
									if sel, ok := ast.Unparen(val).(*ast.SelectorExpr); ok && otherPkg.TypesInfo.Uses[sel.Sel] == global.Object {
										aliased = true
									}
								}
							}
						}
					}
				}
				if !aliased {
					global.NativeMapKind = ebpf.Queue
				}
			}
		}
		if global.MapDirective != nil && global.MapDirective.Pin && !isMapDescriptorIR(global, ruraqPackagePath) {
			if pkg != nil {
				return sourceError(pkg.Fset, global.MapDirective.Pos, fmt.Sprintf("ruraq:map pin cannot be applied to %s because it does not compile to a named BPF map", global.Name))
			}
			return FormatError("ruraq:map pin cannot be applied to %s because it does not compile to a named BPF map", global.Name)
		}
	}
	return nil
}

func netipValueProvenIPv4IR(fn *FunctionIR, id ValueID) bool {
	return mir.EvalValue(fn, id, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if v.Def == nil || v.Def.Operation != IROpCall || v.Def.Call == nil {
			return false
		}
		call := v.Def.Call
		op, ok := resolveNetipOperationIR(mapOperationFunctionIR(call))
		if !ok {
			return false
		}
		switch op {
		case netipOpParse:
			if len(call.Args) != 1 {
				return false
			}
			arg := fn.Value(call.Args[0])
			callee := mapOperationFunctionIR(call)
			if arg == nil || arg.Const == nil || arg.Const.Kind() != constant.String || callee == nil || callee.Object == nil {
				return false
			}
			lit := constant.StringVal(arg.Const)
			switch callee.Object.Name() {
			case "MustParseAddr":
				a, err := netip.ParseAddr(lit)
				return err == nil && a.Is4()
			case "MustParseAddrPort":
				a, err := netip.ParseAddrPort(lit)
				return err == nil && a.Addr().Is4()
			case "MustParsePrefix":
				p, err := netip.ParsePrefix(lit)
				return err == nil && p.Addr().Is4()
			}
		case netipOpAddrPortAddr, netipOpAddrPortFrom, netipOpPrefixFrom:
			return len(call.Args) != 0 && rec(call.Args[0])
		case netipOpAddrFrom4:
			return true
		case netipOpAddrUnmap:
			return len(call.Args) == 1 && rec(call.Args[0])
		}
		return false
	})
}

func DiscoverMapsIR(module *ModuleIR, packageSources sourcePackageMap, ruraqPackagePath string) (map[string]mapResource, map[string]*ebpf.MapSpec, error) {
	// Reject unsupported operations on native map-shaped values before map
	// declarations are materialized. This keeps operation diagnostics stable
	// even when a referenced global would fail an unrelated ELF map-name check.
	for _, function := range module.Functions {
		if function == nil || function.Source == nil {
			continue
		}
		for _, block := range function.Blocks {
			if block == nil {
				continue
			}
			for _, instruction := range block.Instructions {
				if instruction == nil {
					continue
				}
				reject := func(format string, args ...any) error {
					message := FormatError(format, args...).Error()
					return sourceError(function.Source.Fset, instruction.Position, message)
				}
				switch instruction.Operation {
				case IROpMakeMap, IROpMakeSlice, IROpMakeChan:
					if _, isResource := mapResourceType(instruction.Type, ruraqPackagePath); isResource {
						return nil, nil, reject("ruraq: BPF resources must be allocated at package-level")
					}
				case IROpSlice:
					if _, isResource := mapResourceType(instruction.Type, ruraqPackagePath); isResource &&
						(len(instruction.Args) == 0 || globalIRFromValue(function, instruction.Args[0], make(map[ValueID]bool)) == nil) {
						return nil, nil, reject("ruraq: BPF resources must be allocated at package-level")
					}
				case IROpCall:
					if instruction.Call == nil || instruction.Call.Builtin != "append" || len(instruction.Call.Args) == 0 {
						continue
					}
					global := globalIRFromValue(function, instruction.Call.Args[0], make(map[ValueID]bool))
					if isMapDescriptorIR(global, ruraqPackagePath) && global.NativeMapKind != ebpf.Stack {
						return nil, nil, reject("ruraq: append is unsupported for persistent BPF resources")
					}
				case IROpUnOp:
					if instruction.Token != token.ARROW || len(instruction.Args) == 0 {
						continue
					}
					global := globalIRFromValue(function, instruction.Args[0], make(map[ValueID]bool))
					if !isMapDescriptorIR(global, ruraqPackagePath) {
						continue
					}
					if kind, ok := mapResourceTypeForGlobal(global, ruraqPackagePath); ok && kind.Kind == ebpf.RingBuf {
						return nil, nil, reject("ruraq: cannot receive from a BPF ring buffer")
					}
					if kind, ok := mapResourceTypeForGlobal(global, ruraqPackagePath); ok && kind.Kind == ebpf.PerfEventArray {
						return nil, nil, reject("ruraq: cannot receive from a perf event channel in BPF")
					}
				}
			}
		}
	}

	wideLPM := make(map[*GlobalIR]bool)
	globals := make(map[*GlobalIR]struct{})
	for _, function := range module.Functions {
		functionPackage := function.Source
		if functionPackage == nil {
			return nil, nil, FormatError("ruraq: source package for %s is unavailable", function.RelName)
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				for _, id := range instruction.Args {
					value := function.Value(id)
					if value != nil && value.Global != nil && isMapDescriptorIR(value.Global, ruraqPackagePath) {
						globals[value.Global] = struct{}{}
					}
				}
				if instruction.Operation == IROpLookup || instruction.Operation == IROpMapUpdate ||
					(instruction.Operation == IROpCall && instruction.Call != nil && instruction.Call.Builtin == "delete") {
					if len(instruction.Args) >= 2 {
						if g := globalIRFromValue(function, instruction.Args[0], make(map[ValueID]bool)); g != nil && g.NativeMapKind == ebpf.LPMTrie {
							if !netipValueProvenIPv4IR(function, instruction.Args[1]) {
								wideLPM[g] = true
							}
						}
					}
				}
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				op, isRes := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), ruraqPackagePath)
				if !isRes {
					continue
				}
				if len(instruction.Call.Args) == 0 {
					return nil, nil, sourceError(functionPackage.Fset, instruction.Position, "map operations require a package-level map declaration")
				}
				global := globalIRFromValue(function, instruction.Call.Args[0], make(map[ValueID]bool))
				if global == nil {
					return nil, nil, sourceError(functionPackage.Fset, instruction.Position, "map receivers must be static package-level declarations")
				}
				if op.Kind.Kind == ebpf.LPMTrie && (len(instruction.Call.Args) < 2 || !netipValueProvenIPv4IR(function, instruction.Call.Args[1])) {
					wideLPM[global] = true
				}
				globals[global] = struct{}{}
			}
		}
	}

	resources := make(map[string]mapResource, len(globals))
	mapSpecs := make(map[string]*ebpf.MapSpec, len(globals))
	orderedGlobals := make([]*GlobalIR, 0, len(globals))
	for global := range globals {
		orderedGlobals = append(orderedGlobals, global)
	}
	sort.Slice(orderedGlobals, func(i, j int) bool {
		if orderedGlobals[i].Name != orderedGlobals[j].Name {
			return orderedGlobals[i].Name < orderedGlobals[j].Name
		}
		return orderedGlobals[i].Pos < orderedGlobals[j].Pos
	})
	for _, global := range orderedGlobals {
		resource, err := describeMap(global, packageSources, ruraqPackagePath)
		if err != nil {
			return nil, nil, err
		}
		if resource.Kind == ebpf.LPMTrie && !wideLPM[global] {
			resource.KeyType = lpmKeyType(4)
			resource.KeySize = 8
			resource.LPMMaxPrefixBits = 32
		}
		if _, exists := resources[resource.Name]; exists {
			pkg := packageSources[global.Object.Pkg()]
			return nil, nil, sourceError(pkg.Fset, global.Pos, fmt.Sprintf("ruraq: map name %q is declared in more than one package", resource.Name))
		}
		resources[resource.Name] = resource
		keySize, valueSize := uint32(resource.KeySize), uint32(resource.ValueSize)
		if resource.Kind == ebpf.RingBuf || resource.Kind == ebpf.UserRingbuf {
			keySize, valueSize = 0, 0
		}
		var innerSpec *ebpf.MapSpec
		if resource.InnerMap != nil {
			innerSpec = &ebpf.MapSpec{
				Name:       resource.InnerMap.Name,
				Type:       resource.InnerMap.Kind,
				KeySize:    uint32(resource.InnerMap.KeySize),
				ValueSize:  uint32(resource.InnerMap.ValueSize),
				MaxEntries: resource.InnerMap.MaxEntries,
				Flags:      resource.InnerMap.MapFlags,
			}
		}
		var pinning ebpf.PinType
		if global.MapDirective != nil && global.MapDirective.Pin {
			pinning = ebpf.PinByName
		}
		mapSpecs[resource.Name] = &ebpf.MapSpec{
			Name:       resource.Name,
			Type:       resource.Kind,
			KeySize:    keySize,
			ValueSize:  valueSize,
			MaxEntries: resource.MaxEntries,
			Flags:      resource.MapFlags,
			MapExtra:   resource.MapExtra,
			Pinning:    pinning,
			Key:        resource.KeyBTF,
			Value:      resource.ValueBTF,
			InnerMap:   innerSpec,
		}
	}
	return resources, mapSpecs, nil
}

func programArrayInvocationIR(call *InstructionIR, packagePath string) (*GlobalIR, ValueID, *types.Signature, bool) {
	if call == nil || call.Call == nil || call.Call.IsInvoke || call.Block == nil || call.Block.Function == nil {
		return nil, NoValue, nil, false
	}
	function := call.Block.Function
	global, index, ok := programArrayElementIR(function, call.Call.Value, packagePath)
	signature := call.Call.Signature()
	if signature == nil {
		signature = call.Call.CallSignature
	}
	if !ok || global == nil || !supportedProgramArraySignature(signature, packagePath) {
		return nil, NoValue, nil, false
	}
	return global, index, signature, true
}

func programArrayElementIR(function *FunctionIR, id ValueID, packagePath string) (*GlobalIR, ValueID, bool) {
	seen := make(map[ValueID]bool)
	for id != NoValue && !seen[id] {
		seen[id] = true
		value := function.Value(id)
		if value == nil || value.Def == nil {
			return nil, NoValue, false
		}
		instruction := value.Def
		switch instruction.Operation {
		case IROpChangeType, IROpConvert, IROpMultiConvert:
			if len(instruction.Args) == 0 {
				return nil, NoValue, false
			}
			id = instruction.Args[0]
		case IROpUnOp:
			if instruction.Token != token.MUL || len(instruction.Args) == 0 {
				return nil, NoValue, false
			}
			id = instruction.Args[0]
		case IROpIndexAddr, IROpIndex:
			if len(instruction.Args) < 2 {
				return nil, NoValue, false
			}
			base := function.Value(instruction.Args[0])
			if base == nil || !isProgramArrayType(base.Type, packagePath) {
				return nil, NoValue, false
			}
			global := globalIRFromValue(function, instruction.Args[0], make(map[ValueID]bool))
			return global, instruction.Args[1], global != nil
		default:
			return nil, NoValue, false
		}
	}
	return nil, NoValue, false
}

func programArrayNonNilGuardIR(operation *InstructionIR, packagePath string) bool {
	if operation == nil || operation.Operation != IROpBinOp || operation.Token != token.NEQ ||
		operation.Block == nil || operation.Block.Function == nil || len(operation.Args) != 2 {
		return false
	}
	function := operation.Block.Function
	var elementID ValueID
	switch {
	case isNilableValueIR(function, operation.Args[0]) && isNilProgramArrayGuardValueIR(function, operation.Args[0]):
		elementID = operation.Args[1]
	case isNilableValueIR(function, operation.Args[1]) && isNilProgramArrayGuardValueIR(function, operation.Args[1]):
		elementID = operation.Args[0]
	default:
		return false
	}
	elementGlobal, elementIndex, ok := programArrayElementIR(function, elementID, packagePath)
	condition := function.Value(operation.ID)
	if !ok || condition == nil || len(condition.Users) != 1 {
		return false
	}
	branch := condition.Users[0]
	if branch.Operation != IROpIf || branch.Block == nil || len(branch.Block.Successors) != 2 ||
		len(branch.Args) == 0 || branch.Args[0] != operation.ID {
		return false
	}
	nonNil := branch.Block.Successors[0]
	callSeen := false
	for _, instruction := range nonNil.Instructions {
		if instruction == nil {
			continue
		}
		switch instruction.Operation {
		case IROpCall:
			global, index, _, invocation := programArrayInvocationIR(instruction, packagePath)
			if !invocation || global != elementGlobal || index != elementIndex || callSeen {
				return false
			}
			callSeen = true
		case IROpStore, IROpMapUpdate, IROpSend, IROpDefer, IROpGo, IROpPanic:
			return false
		case IROpReturn:
			if !callSeen {
				return false
			}
		case IROpIf:
			return false
		}
	}
	return callSeen
}

// validMapRedirectFallbackIR reports whether id is a constant XDP fallback verdict.
func validMapRedirectFallbackIR(fn *FunctionIR, id ValueID) bool {
	return mir.EvalValue(fn, id, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if v.Kind == ValConst && v.Const != nil {
			if n, ok := constant.Int64Val(v.Const); ok {
				return n == verdictAborted || n == verdictDrop || n == verdictPass || n == verdictTx
			}
			if n, ok := constant.Uint64Val(v.Const); ok {
				return n == uint64(verdictAborted) || n == uint64(verdictDrop) || n == uint64(verdictPass) || n == uint64(verdictTx)
			}
			return false
		}
		if v.Def == nil {
			return false
		}
		switch v.Def.Operation {
		case IROpChangeType, IROpConvert, IROpMultiConvert:
			return len(v.Def.Args) == 1 && rec(v.Def.Args[0])
		case IROpPhi:
			for _, c := range v.Def.Args {
				if !rec(c) {
					if cv := fn.Value(c); cv != nil && cv.Kind != ValConst && cv.Def == nil {
						continue
					}
					return false
				}
			}
			return true
		default:
			return true
		}
	})
}

// taskStorageKeyIR extracts the key operand from a task-storage access.
func taskStorageKeyIR(instruction *InstructionIR) ValueID {
	if instruction == nil {
		return NoValue
	}
	switch instruction.Operation {
	case IROpLookup, IROpIndexAddr:
		if len(instruction.Args) >= 2 {
			return instruction.Args[1]
		}
	case IROpMapUpdate:
		if len(instruction.Args) >= 2 {
			return instruction.Args[1]
		}
	case IROpStore:
		if len(instruction.Args) >= 1 && instruction.Block != nil && instruction.Block.Function != nil {
			address := instruction.Block.Function.Value(instruction.Args[0])
			if address != nil && address.Def != nil && address.Def.Operation == IROpIndexAddr && len(address.Def.Args) >= 2 {
				return address.Def.Args[1]
			}
		}
	}
	return NoValue
}

// staticallyNilResourceKeyIR identifies a key known to be nil through type-only conversions.
func staticallyNilResourceKeyIR(fn *FunctionIR, id ValueID, _ map[ValueID]bool) bool {
	return mir.EvalValue(fn, id, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if v.Kind == ValConst {
			return v.IsNil()
		}
		if v.Def == nil {
			return false
		}
		switch v.Def.Operation {
		case IROpChangeType, IROpConvert, IROpMultiConvert:
			return len(v.Def.Args) == 1 && rec(v.Def.Args[0])
		case IROpPhi:
			if len(v.Def.Args) == 0 {
				return false
			}
			for _, c := range v.Def.Args {
				if !rec(c) {
					return false
				}
			}
			return true
		}
		return false
	})
}

func isNilProgramArrayGuardValueIR(function *FunctionIR, id ValueID) bool {
	value := function.Value(id)
	return value != nil && value.IsNil()
}

func isProgramArrayType(typ types.Type, packagePath string) bool {
	typ = types.Unalias(typ)
	if pointer, ok := typ.Underlying().(*types.Pointer); ok {
		typ = types.Unalias(pointer.Elem())
	}
	arr, ok := typ.(*types.Array)
	if !ok || arr.Len() <= 0 {
		return false
	}
	sig, ok := types.Unalias(arr.Elem()).(*types.Signature)
	return ok && supportedProgramArraySignature(sig, packagePath)
}

func supportedProgramArraySignature(signature *types.Signature, packagePath string) bool {
	if signature == nil || signature.Recv() != nil || signature.Params().Len() != 1 || signature.Variadic() ||
		signature.Results().Len() > 1 || !isContextMarkerType(signature.Params().At(0).Type(), packagePath) {
		return false
	}
	if signature.Results().Len() == 0 {
		return true
	}
	result := types.Unalias(signature.Results().At(0).Type()).Underlying()
	if basic, ok := result.(*types.Basic); ok {
		return basic.Kind() == types.Bool || basic.Kind() == types.Int || basic.Kind() == types.Int32 || basic.Kind() == types.Uint32 || basic.Kind() == types.Uint8
	}
	named, ok := types.Unalias(signature.Results().At(0).Type()).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != packagePath {
		return false
	}
	if basic, ok := named.Underlying().(*types.Basic); ok {
		return basic.Kind() == types.Int32 || basic.Kind() == types.Uint32 || basic.Kind() == types.Uint8
	}
	return false
}

func isContextMarkerType(typ types.Type, packagePath string) bool {
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(pointer.Elem()).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != packagePath {
		return false
	}
	name := named.Obj().Name()
	for _, spec := range mir.ContractSpecs() {
		if spec.ContextName == name {
			return true
		}
	}
	return false
}

func globalKptrSlotType(globalType types.Type, ruraqPackagePath string) (types.Type, bool) {
	typ := types.Unalias(globalType)
	if pointer, ok := typ.(*types.Pointer); ok {
		typ = types.Unalias(pointer.Elem())
	}
	return kptrElementType(typ, ruraqPackagePath)
}

func validateZeroInitializedGlobalKptr(object *types.Var, pkg *sourcePackage) error {
	if object == nil || pkg == nil {
		return nil
	}
	for _, file := range pkg.Syntax {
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
				for _, name := range vs.Names {
					if pkg.TypesInfo.Defs[name] == object {
						if len(vs.Values) != 0 {
							return sourceError(pkg.Fset, object.Pos(), fmt.Sprintf("ruraq: global Kptr %q must be zero-initialized", object.Name()))
						}
						return nil
					}
				}
			}
		}
	}
	return nil
}

func describeMap(global *GlobalIR, packageSources sourcePackageMap, ruraqPackagePath string) (mapResource, error) {
	object := global.Object
	if object == nil {
		return mapResource{}, FormatError("ruraq: map %q is not a package-level variable", global.Name)
	}
	pkg := packageSources[object.Pkg()]
	if pkg == nil {
		return mapResource{}, FormatError("ruraq: map %q is not declared in the loaded package", global.Name)
	}
	mapError := func(format string, args ...any) error {
		return sourceError(pkg.Fset, object.Pos(), FormatError(format, args...).Error())
	}
	if elemType, ok := globalKptrSlotType(global.Type, ruraqPackagePath); ok {
		if err := validateZeroInitializedGlobalKptr(object, pkg); err != nil {
			return mapResource{}, err
		}
		if res, isKernel := resolveKernelResourceType(elemType, ruraqPackagePath); isKernel {
			if !res.KptrSupported {
				return mapResource{}, mapError("ruraq: Kptr[%s] is not supported for persistent map storage", elemType)
			}
		} else {
			objType, err := dynamicObjectType(types.NewPointer(elemType))
			if err != nil || !dynamicObjectFieldsSupported(objType, make(map[types.Type]bool)) {
				return mapResource{}, mapError("ruraq: Kptr[%s] target type is not supported for persistent map storage", elemType)
			}
		}
		valStruct := types.NewStruct([]*types.Var{
			types.NewField(token.NoPos, object.Pkg(), "ref", object.Type(), false),
		}, nil)
		return mapResource{
			Name:         global.Name,
			Sizes:        pkg.TypesSizes,
			Kind:         ebpf.Array,
			KeyType:      types.Typ[types.Uint32],
			ValueType:    valStruct,
			KeySize:      4,
			ValueSize:    8,
			MaxEntries:   1,
			HasKptr:      true,
			IsGlobalKptr: true,
			KptrElemType: elemType,
		}, nil
	}
	var contract mapKindContract
	var named *types.Named
	isNative := global.NativeMapKind != ebpf.UnspecifiedMap
	if isNative {
		var ok bool
		contract, ok = nativeMapKindContract(global.NativeMapKind)
		if !ok {
			return mapResource{}, mapError("ruraq: global %q is not a supported native eBPF map", global.Name)
		}
	} else {
		var ok bool
		named, ok = types.Unalias(object.Type()).(*types.Named)
		if !ok {
			return mapResource{}, mapError("ruraq: global %q is not a supported map declaration", global.Name)
		}
		contract, ok = resolveMapKind(named, ruraqPackagePath)
		if !ok {
			return mapResource{}, mapError("ruraq: global %q is not a supported eBPF map", global.Name)
		}
		if named.TypeArgs().Len() != contract.TypeArgs {
			return mapResource{}, mapError("ruraq: %s %q requires %d type arguments", contract.Name, global.Name, contract.TypeArgs)
		}
	}
	resource := mapResource{
		Name:           global.Name,
		Sizes:          pkg.TypesSizes,
		Kind:           contract.Kind,
		MapFlags:       contract.DefaultFlags,
		OmitBTFKey:     contract.OmitBTFKey,
		OmitBTFValue:   contract.OmitBTFValue,
		OmitMaxEntries: contract.OmitMaxEntries,
	}
	if global.MapDirective != nil && global.MapDirective.Overwrite && resource.Kind == ebpf.RingBuf {
		resource.MapFlags |= mir.BPFFlagRBOverwrite
	}
	if isNative {
		typ := types.Unalias(object.Type())
		switch contract.Kind {
		case ebpf.Hash, ebpf.PerCPUHash, ebpf.LRUHash, ebpf.LRUCPUHash:
			m, ok := typ.(*types.Map)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a map", global.Name)
			}
			resource.KeyType = m.Key()
			resource.ValueType = m.Elem()
		case ebpf.Array, ebpf.PerCPUArray:
			a, ok := typ.(*types.Array)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not an array", global.Name)
			}
			resource.KeyType = types.Typ[types.Uint32]
			resource.ValueType = a.Elem()
			resource.MaxEntries = uint32(a.Len())
		case ebpf.ProgramArray:
			a, ok := typ.(*types.Array)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a program array", global.Name)
			}
			sig, ok := types.Unalias(a.Elem()).(*types.Signature)
			if !ok || !supportedProgramArraySignature(sig, ruraqPackagePath) {
				return mapResource{}, mapError("ruraq: program array requires a supported ruraq entry-point function signature")
			}
			resource.KeyType = types.Typ[types.Uint32]
			resource.ValueType = types.Typ[types.Uint32]
			resource.MaxEntries = uint32(a.Len())
		case ebpf.ArrayOfMaps, ebpf.HashOfMaps:
			var innerMap *types.Map
			if contract.Kind == ebpf.ArrayOfMaps {
				a, ok := typ.(*types.Array)
				if !ok {
					return mapResource{}, mapError("ruraq: global %q is not an array-of-maps", global.Name)
				}
				resource.KeyType = types.Typ[types.Uint32]
				resource.MaxEntries = uint32(a.Len())
				innerMap, ok = types.Unalias(a.Elem()).(*types.Map)
				if !ok {
					return mapResource{}, mapError("ruraq: global %q inner element is not a map", global.Name)
				}
			} else {
				m, ok := typ.(*types.Map)
				if !ok {
					return mapResource{}, mapError("ruraq: global %q is not a hash-of-maps", global.Name)
				}
				resource.KeyType = m.Key()
				innerMap, ok = types.Unalias(m.Elem()).(*types.Map)
				if !ok {
					return mapResource{}, mapError("ruraq: global %q inner element is not a map", global.Name)
				}
			}
			resource.ValueType = types.Typ[types.Uint32]
			innerKeyType := innerMap.Key()
			innerValType := innerMap.Elem()
			innerPtrVal := false
			if ptr, ok := types.Unalias(innerValType).(*types.Pointer); ok {
				innerPtrVal = true
				innerValType = ptr.Elem()
			}
			if !isFixedLayoutBPFType(innerKeyType, make(map[types.Type]bool)) || !isFixedLayoutBPFType(innerValType, make(map[types.Type]bool)) {
				return mapResource{}, mapError("ruraq: map-in-map %q inner map requires fixed-layout keys and values", global.Name)
			}
			innerKeySize := int(pkg.TypesSizes.Sizeof(innerKeyType))
			innerValSize := int(pkg.TypesSizes.Sizeof(innerValType))
			if innerKeySize <= 0 || innerKeySize > maxStackBytes || innerValSize <= 0 || innerValSize > maxStackBytes {
				return mapResource{}, mapError("ruraq: map-in-map %q inner layout must be non-empty and fit in the %d-byte BPF stack", global.Name, maxStackBytes)
			}
			innerMax, err := innerMapCapacity(object, pkg)
			if err != nil {
				return mapResource{}, err
			}
			resource.InnerMap = &mapResource{
				Name:         global.Name + "_inner",
				Kind:         ebpf.Hash,
				Sizes:        pkg.TypesSizes,
				KeyType:      innerKeyType,
				ValueType:    innerValType,
				KeySize:      innerKeySize,
				ValueSize:    innerValSize,
				MaxEntries:   innerMax,
				PointerValue: innerPtrVal,
			}
		case ebpf.TaskStorage, ebpf.CgroupStorage:
			if err := validateTaskStorageCapacity(object, pkg); err != nil {
				return mapResource{}, err
			}
			m, ok := typ.(*types.Map)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a local storage map", global.Name)
			}
			resource.KeyType = types.Typ[types.Int32]
			resource.ValueType = m.Elem()
		case ebpf.RingBuf, ebpf.UserRingbuf, ebpf.Queue:
			c, ok := typ.(*types.Chan)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a channel", global.Name)
			}
			resource.ValueType = c.Elem()
		case ebpf.PerfEventArray:
			c, ok := typ.(*types.Chan)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a channel", global.Name)
			}
			resource.KeyType = types.Typ[types.Uint32]
			resource.ValueType = types.Typ[types.Uint32]
			resource.EventType = c.Elem()
		case ebpf.Stack:
			s, ok := typ.(*types.Slice)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a slice", global.Name)
			}
			resource.ValueType = s.Elem()
		case ebpf.LPMTrie:
			m, ok := typ.(*types.Map)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not an LPM trie map", global.Name)
			}
			resource.KeyType = lpmKeyType(16)
			resource.ValueType = m.Elem()
		case ebpf.BloomFilter:
			m, ok := typ.(*types.Map)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a Bloom filter set", global.Name)
			}
			resource.ValueType = m.Key()
		case ebpf.DevMap, ebpf.SockMap:
			a, ok := typ.(*types.Array)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a redirection array", global.Name)
			}
			resource.KeyType = types.Typ[types.Uint32]
			resource.ValueType = types.Typ[types.Uint32]
			resource.MaxEntries = uint32(a.Len())
		case ebpf.DevMapHash:
			m, ok := typ.(*types.Map)
			if !ok || !types.Identical(types.Unalias(m.Key()), types.Typ[types.Uint32]) {
				return mapResource{}, mapError("ruraq: devmap hash %q requires map[uint32]net.Interface", global.Name)
			}
			resource.KeyType = types.Typ[types.Uint32]
			resource.ValueType = types.Typ[types.Uint32]
		case ebpf.SockHash:
			m, ok := typ.(*types.Map)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a sockhash map", global.Name)
			}
			resource.KeyType = m.Key()
			resource.ValueType = types.Typ[types.Uint32]
		}
	} else if contract.Kind == ebpf.CPUMap || contract.Kind == ebpf.XSKMap {
		resource.KeyType = types.Typ[types.Uint32]
		resource.ValueType = types.Typ[types.Uint32]
	}
	if resource.ValueType != nil {
		mutexType := resource.ValueType
		if pointer, ok := types.Unalias(mutexType).Underlying().(*types.Pointer); ok {
			mutexType = pointer.Elem()
		}
		if syncMutexFieldCount(mutexType, make(map[types.Type]bool)) != 0 &&
			resource.Kind != ebpf.Hash && resource.Kind != ebpf.Array {
			return mapResource{}, mapError("ruraq: sync.Mutex is not supported by %s map values", contract.Name)
		}
	}
	if resource.ValueType != nil {
		if pointer, ok := types.Unalias(resource.ValueType).Underlying().(*types.Pointer); ok &&
			(resource.Kind == ebpf.Hash || resource.Kind == ebpf.LRUHash ||
				resource.Kind == ebpf.PerCPUHash || resource.Kind == ebpf.LRUCPUHash ||
				resource.Kind == ebpf.TaskStorage || resource.Kind == ebpf.CgroupStorage) {
			resource.PointerValue = true
			resource.ValueType = pointer.Elem()
		}
	}
	if (resource.Kind == ebpf.Hash || resource.Kind == ebpf.LRUHash || resource.Kind == ebpf.TaskStorage || resource.Kind == ebpf.CgroupStorage) && isTimeTimeType(resource.ValueType) {
		resource.TimeValue = true
		resource.ValueType = types.Typ[types.Uint64]
	}
	mutexFields := syncMutexFieldCount(resource.ValueType, make(map[types.Type]bool))
	if mutexFields > 1 {
		return mapResource{}, mapError("ruraq: map %q value contains %d sync.Mutex fields; BPF map values support at most one bpf_spin_lock", global.Name, mutexFields)
	}
	if mutexFields != 0 {
		if resource.Kind != ebpf.Hash && resource.Kind != ebpf.Array {
			return mapResource{}, mapError("ruraq: sync.Mutex is not supported by %s map values", contract.Name)
		}
		if resource.Kind == ebpf.Hash && !resource.PointerValue {
			return mapResource{}, mapError("ruraq: %s values containing sync.Mutex require pointer values (%s[*V])", contract.Name, contract.Name)
		}
	}

	switch {
	case resource.Kind == ebpf.RingBuf || resource.Kind == ebpf.UserRingbuf:
		if !isFixedLayoutBPFType(resource.ValueType, make(map[types.Type]bool)) {
			return mapResource{}, diag.WrapCode(diag.CodeTypeLayout, mapError("ruraq: ring buffer %q requires an event composed of fixed-size scalar fields", global.Name))
		}
		eventSize := pkg.TypesSizes.Sizeof(resource.ValueType)
		if eventSize <= 0 || eventSize > maxStackBytes {
			return mapResource{}, mapError("ruraq: ring buffer event %q must fit in the %d-byte eBPF stack", global.Name, maxStackBytes)
		}
		resource.ValueSize = int(eventSize)
	case resource.Kind == ebpf.PerfEventArray:
		if !isFixedLayoutBPFType(resource.EventType, make(map[types.Type]bool)) {
			return mapResource{}, diag.WrapCode(diag.CodeTypeLayout, mapError("ruraq: perf event array %q requires an event composed of fixed-size scalar fields", global.Name))
		}
		eventSize := pkg.TypesSizes.Sizeof(resource.EventType)
		if eventSize <= 0 || eventSize > maxStackBytes {
			return mapResource{}, mapError("ruraq: perf event %q must fit in the %d-byte eBPF stack", global.Name, maxStackBytes)
		}
		resource.KeySize = 4
		resource.ValueSize = 4
		resource.EventSize = int(eventSize)
	case contract.Keyless:
		if !isFixedLayoutBPFType(resource.ValueType, make(map[types.Type]bool)) {
			return mapResource{}, mapError("ruraq: map %q requires fixed-layout values composed of fixed-width scalar fields", global.Name)
		}
		resource.KeySize = 0
		resource.ValueSize = int(pkg.TypesSizes.Sizeof(resource.ValueType))
		if resource.ValueSize <= 0 || resource.ValueSize > maxStackBytes {
			return mapResource{}, mapError("ruraq: map %q value layout must be non-empty and fit in the %d-byte BPF stack", global.Name, maxStackBytes)
		}
	case resource.Kind != ebpf.Arena:
		if resource.Kind == ebpf.LPMTrie {
			maxBits, err := validateLPMKeyLayout(resource.KeyType, pkg.TypesSizes)
			if err != nil {
				return mapResource{}, mapError("ruraq: LPMTrie %q key: %v", global.Name, err)
			}
			resource.LPMMaxPrefixBits = maxBits
		}
		keyOK := isFixedLayoutBPFType(resource.KeyType, make(map[types.Type]bool))
		valueSupported, hasKptr := bpfMapValueTypeSupported(resource.ValueType, ruraqPackagePath, contract.AllowKptr, make(map[types.Type]bool))
		if !keyOK || !valueSupported {
			return mapResource{}, mapError("ruraq: map %q requires fixed-layout keys and values composed of fixed-width scalar fields", global.Name)
		}
		resource.HasKptr = hasKptr
		resource.KeySize = int(typeSizeof(resource.KeyType, pkg.TypesSizes))
		resource.ValueSize = int(typeSizeof(resource.ValueType, pkg.TypesSizes))
		if resource.KeySize <= 0 || resource.KeySize > maxStackBytes {
			return mapResource{}, mapError("ruraq: map %q key layout must be non-empty and fit in the %d-byte BPF stack", global.Name, maxStackBytes)
		}
		maxValueSize := maxStackBytes
		if resource.Kind == ebpf.CGroupStorage || resource.Kind == ebpf.PerCPUCGroupStorage {
			maxValueSize = 65535
		}
		if resource.Kind != ebpf.StackTrace && (resource.ValueSize <= 0 || resource.ValueSize > maxValueSize) {
			return mapResource{}, mapError("ruraq: map %q value layout must be non-empty and fit in the %d-byte BPF limit", global.Name, maxValueSize)
		}
	}

	if !contract.NoCapacity {
		maxEntries, err := mapCapacity(object, pkg, contract.CapacityField)
		if err != nil {
			return mapResource{}, err
		}
		if resource.Kind == ebpf.Arena && uint64(maxEntries) > maxArenaPages {
			return mapResource{}, mapError("ruraq: Arena MaxPages must not exceed %d to keep the arena within the 4 GiB virtual range for supported page sizes", maxArenaPages)
		}
		if resource.Kind == ebpf.RingBuf || resource.Kind == ebpf.UserRingbuf {
			required := uint64(maxEntries) * uint64(resource.ValueSize+8)
			size := uint64(4096)
			for size < required {
				size *= 2
			}
			if size > uint64(^uint32(0)) {
				return mapResource{}, mapError("ring buffer capacity exceeds the BPF map size limit")
			}
			maxEntries = uint32(size)
		}
		resource.MaxEntries = maxEntries
	}
	if resource.Kind == ebpf.Arena {
		var err error
		resource.MapExtra, err = mapExtra(object, pkg, resource.MaxEntries)
		if err != nil {
			return mapResource{}, err
		}
	}
	if resource.Name == "" || len(resource.Name) > 15 || !validMapName(resource.Name) {
		return mapResource{}, mapError("ruraq: map name %q must be 1 to 15 ASCII letters, digits, or underscores", resource.Name)
	}
	return resource, nil
}

// isFixedWidthBPFScalar reports whether typ is a fixed-width integer or bool
// suitable for BPF map boundaries (excluding architecture-dependent int/uint/uintptr,
// floats, and complex numbers).
func isFixedWidthBPFScalar(typ types.Type) bool {
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	switch basic.Kind() {
	case types.Bool,
		types.Int8, types.Int16, types.Int32, types.Int64,
		types.Uint8, types.Uint16, types.Uint32, types.Uint64:
		return true
	default:
		return false
	}
}

// isFixedLayoutBPFType reports whether typ is a fixed-width scalar, fixed array,
// or struct recursively composed of fixed-width scalars without pointers.
func isFixedLayoutBPFType(typ types.Type, seen map[types.Type]bool) bool {
	typ = types.Unalias(typ)
	if isSyncMutexType(typ) {
		return false
	}
	if seen[typ] {
		return false
	}
	if isFixedWidthBPFScalar(typ) {
		return true
	}
	seen[typ] = true
	defer delete(seen, typ)
	switch underlying := typ.Underlying().(type) {
	case *types.Array:
		if underlying.Len() == 0 {
			return true
		}
		return isFixedLayoutBPFType(underlying.Elem(), seen)
	case *types.Struct:
		for index := range underlying.NumFields() {
			field := underlying.Field(index)
			if isHostLayoutMarkerType(field.Type()) || (field.Name() == "_" && isZeroSizedMarkerField(field.Type(), nil)) {
				continue
			}
			if !isFixedLayoutBPFType(field.Type(), seen) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func bpfMapValueTypeSupported(typ types.Type, packagePath string, allowKptr bool, seen map[types.Type]bool) (bool, bool) {
	typ = types.Unalias(typ)
	if isSyncMutexType(typ) {
		return true, false
	}
	if seen[typ] {
		return false, false
	}
	if element, ok := kptrElementType(typ, packagePath); ok {
		if !allowKptr {
			return false, false
		}
		if res, isKernel := resolveKernelResourceType(element, packagePath); isKernel {
			return res.KptrSupported, true
		}
		objectType, err := dynamicObjectType(types.NewPointer(element))
		return err == nil && dynamicObjectFieldsSupported(objectType, make(map[types.Type]bool)), true
	}
	if isFixedWidthBPFScalar(typ) {
		return true, false
	}
	seen[typ] = true
	defer delete(seen, typ)
	switch underlying := typ.Underlying().(type) {
	case *types.Array:
		if underlying.Len() == 0 {
			return true, false
		}
		return bpfMapValueTypeSupported(underlying.Elem(), packagePath, allowKptr, seen)
	case *types.Struct:
		hasKptr := false
		for index := range underlying.NumFields() {
			field := underlying.Field(index)
			if isHostLayoutMarkerType(field.Type()) || (field.Name() == "_" && isZeroSizedMarkerField(field.Type(), nil)) {
				continue
			}
			fieldSupported, fieldHasKptr := bpfMapValueTypeSupported(field.Type(), packagePath, allowKptr, seen)
			if !fieldSupported {
				return false, false
			}
			hasKptr = hasKptr || fieldHasKptr
		}
		return true, hasKptr
	default:
		return false, false
	}
}

func mapExtra(object *types.Var, pkg *sourcePackage, maxPages uint32) (uint64, error) {
	for _, file := range pkg.Syntax {
		for _, declaration := range file.Decls {
			group, ok := declaration.(*ast.GenDecl)
			if !ok || group.Tok != token.VAR {
				continue
			}
			for _, specification := range group.Specs {
				valueSpec, ok := specification.(*ast.ValueSpec)
				if !ok {
					continue
				}
				for _, name := range valueSpec.Names {
					if pkg.TypesInfo.Defs[name] != object {
						continue
					}
					if len(valueSpec.Names) != 1 || len(valueSpec.Values) != 1 {
						return 0, sourceError(pkg.Fset, object.Pos(), "ruraq: Arena MapExtra requires a single static composite literal")
					}
					literal, ok := valueSpec.Values[0].(*ast.CompositeLit)
					if !ok {
						return 0, sourceError(pkg.Fset, object.Pos(), "ruraq: Arena MapExtra requires a static composite literal")
					}
					for _, element := range literal.Elts {
						field, ok := element.(*ast.KeyValueExpr)
						if !ok {
							continue
						}
						fieldName, ok := field.Key.(*ast.Ident)
						if !ok || fieldName.Name != "MapExtra" {
							continue
						}
						value := pkg.TypesInfo.Types[field.Value].Value
						if value == nil || value.Kind() != constant.Int {
							return 0, sourceError(pkg.Fset, field.Pos(), "ruraq: Arena MapExtra must be a non-negative compile-time constant")
						}
						address, ok := constant.Uint64Val(value)
						if !ok || address%portableArenaPageSize != 0 {
							return 0, sourceError(pkg.Fset, field.Pos(), "ruraq: Arena MapExtra must be zero or an unsigned address aligned to 64 KiB")
						}
						if address != 0 {
							rangeBytes := uint64(maxPages) * portableArenaPageSize
							if address > ^uint64(0)-(rangeBytes-1) || address>>32 != (address+rangeBytes-1)>>32 {
								return 0, sourceError(pkg.Fset, field.Pos(), "ruraq: Arena MapExtra and MaxPages range must remain within one 4 GiB address window")
							}
						}
						return address, nil
					}
					return 0, nil
				}
			}
		}
	}
	return 0, sourceError(pkg.Fset, object.Pos(), "ruraq: Arena declaration must have a static composite literal")
}

func mapCapacity(object *types.Var, pkg *sourcePackage, capacityField string) (uint32, error) {
	for _, file := range pkg.Syntax {
		for _, declaration := range file.Decls {
			group, ok := declaration.(*ast.GenDecl)
			if !ok || group.Tok != token.VAR {
				continue
			}
			for _, specification := range group.Specs {
				valueSpec, ok := specification.(*ast.ValueSpec)
				if !ok {
					continue
				}
				for _, name := range valueSpec.Names {
					if pkg.TypesInfo.Defs[name] != object {
						continue
					}
					if len(valueSpec.Names) != 1 || len(valueSpec.Values) != 1 {
						break
					}
					switch object.Type().Underlying().(type) {
					case *types.Map, *types.Slice, *types.Chan:
						if n, ok := resourceCapacity(valueSpec.Values[0], pkg); ok {
							return n, nil
						}
						return 0, sourceError(pkg.Fset, object.Pos(), fmt.Sprintf("ruraq: map %q requires a positive constant %s in make", object.Name(), capacityField))
					}
					literal, ok := valueSpec.Values[0].(*ast.CompositeLit)
					if !ok {
						break
					}
					for _, element := range literal.Elts {
						field, ok := element.(*ast.KeyValueExpr)
						if !ok {
							continue
						}
						fieldName, ok := field.Key.(*ast.Ident)
						if !ok || fieldName.Name != capacityField {
							continue
						}
						value := pkg.TypesInfo.Types[field.Value].Value
						if value == nil || value.Kind() != constant.Int {
							break
						}
						entries, ok := constant.Uint64Val(value)
						if !ok || entries == 0 || entries > uint64(^uint32(0)) {
							break
						}
						return uint32(entries), nil
					}
					return 0, sourceError(pkg.Fset, object.Pos(), fmt.Sprintf("ruraq: map %q requires a positive constant %s", object.Name(), capacityField))
				}
			}
		}
	}
	return 0, sourceError(pkg.Fset, object.Pos(), fmt.Sprintf("ruraq: map %q must have a static composite literal initializer with %s", object.Name(), capacityField))
}

func validMapName(name string) bool {
	for _, character := range name {
		if (character < 'a' || character > 'z') && (character < 'A' || character > 'Z') &&
			(character < '0' || character > '9') && character != '_' {
			return false
		}
	}
	return true
}

func validateLPMKeyLayout(keyType types.Type, sizes types.Sizes) (uint32, error) {
	st, ok := types.Unalias(keyType).Underlying().(*types.Struct)
	if !ok || st.NumFields() != 2 {
		return 0, FormatError("must be a 2-field struct (uint32 prefix length + [4]byte or [16]byte address)")
	}
	fields := structFields(st)
	offsets := sizes.Offsetsof(fields)
	if offsets[0] != 0 || !types.Identical(types.Unalias(fields[0].Type()), types.Typ[types.Uint32]) {
		return 0, FormatError("first field must be uint32 prefix length at offset 0")
	}
	if offsets[1] != 4 {
		return 0, FormatError("address field must begin at offset 4 with no intervening padding")
	}
	arr, ok := types.Unalias(fields[1].Type()).Underlying().(*types.Array)
	if !ok || !types.Identical(types.Unalias(arr.Elem()), types.Typ[types.Uint8]) {
		return 0, FormatError("second field must be [4]byte or [16]byte")
	}
	total := sizes.Sizeof(keyType)
	switch arr.Len() {
	case 4:
		if total != 8 {
			return 0, FormatError("IPv4 LPM key must be exactly 8 bytes with no trailing padding")
		}
		return 32, nil
	case 16:
		if total != 20 {
			return 0, FormatError("IPv6 LPM key must be exactly 20 bytes with no trailing padding")
		}
		return 128, nil
	default:
		return 0, FormatError("address array must be [4]byte (IPv4) or [16]byte (IPv6)")
	}
}

func innerMapCapacity(object *types.Var, pkg *sourcePackage) (uint32, error) {
	if object == nil || pkg == nil {
		return 0, FormatError("ruraq: map-in-map declaration has no source metadata")
	}
	return 1, nil
}

func resourceCapacity(expr ast.Expr, pkg *sourcePackage) (uint32, bool) {
	call, ok := ast.Unparen(expr).(*ast.CallExpr)
	if !ok || (len(call.Args) != 2 && len(call.Args) != 3) {
		return 0, false
	}
	id, ok := call.Fun.(*ast.Ident)
	if !ok || pkg.TypesInfo.Uses[id] != types.Universe.Lookup("make") {
		return 0, false
	}
	if len(call.Args) == 3 {
		lenVal := pkg.TypesInfo.Types[call.Args[1]].Value
		if lenVal == nil || lenVal.Kind() != constant.Int {
			return 0, false
		}
		if l, ok := constant.Uint64Val(lenVal); !ok || l != 0 {
			return 0, false
		}
		v := pkg.TypesInfo.Types[call.Args[2]].Value
		if v == nil || v.Kind() != constant.Int {
			return 0, false
		}
		n, ok := constant.Uint64Val(v)
		return uint32(n), ok && n > 0 && n <= uint64(^uint32(0))
	}
	v := pkg.TypesInfo.Types[call.Args[1]].Value
	if v == nil || v.Kind() != constant.Int {
		return 0, false
	}
	n, ok := constant.Uint64Val(v)
	return uint32(n), ok && n > 0 && n <= uint64(^uint32(0))
}

func validateTaskStorageCapacity(object *types.Var, pkg *sourcePackage) error {
	for _, file := range pkg.Syntax {
		for _, declaration := range file.Decls {
			group, ok := declaration.(*ast.GenDecl)
			if !ok || group.Tok != token.VAR {
				continue
			}
			for _, specification := range group.Specs {
				valueSpec, ok := specification.(*ast.ValueSpec)
				if !ok {
					continue
				}
				for nameIndex, name := range valueSpec.Names {
					if pkg.TypesInfo.Defs[name] != object {
						continue
					}
					if len(valueSpec.Names) != 1 || nameIndex != 0 || len(valueSpec.Values) != 1 {
						return sourceError(pkg.Fset, name.Pos(), FormatError("TaskStorage must be initialized with make and no capacity hint").Error())
					}
					call, ok := ast.Unparen(valueSpec.Values[0]).(*ast.CallExpr)
					if !ok || len(call.Args) == 0 {
						return sourceError(pkg.Fset, valueSpec.Values[0].Pos(), FormatError("TaskStorage must be initialized with make and no capacity hint").Error())
					}
					makeName, ok := call.Fun.(*ast.Ident)
					if !ok || pkg.TypesInfo.Uses[makeName] != types.Universe.Lookup("make") {
						return sourceError(pkg.Fset, call.Pos(), FormatError("TaskStorage must be initialized with make and no capacity hint").Error())
					}
					if len(call.Args) == 1 {
						return nil
					}
					capacity := pkg.TypesInfo.Types[call.Args[1]].Value
					if len(call.Args) == 2 && capacity != nil && capacity.Kind() == constant.Int && constant.Sign(capacity) == 0 {
						return nil
					}
					return sourceError(pkg.Fset, call.Args[1].Pos(), FormatError("TaskStorage requires max_entries == 0; omit its capacity hint").Error())
				}
			}
		}
	}
	return sourceError(pkg.Fset, object.Pos(), FormatError("TaskStorage must be initialized with make and no capacity hint").Error())
}

type stackPushPlan = mir.StackPushPlan

type stackPopPeekPlan = mir.StackPopPeekPlan

type redirectFusionPlan = mir.RedirectFusionPlan

type persistentResourcePlan = mir.PersistentResourcePlan

type outerOriginResult struct {
	global *GlobalIR
	lookup *InstructionIR
}

type persistentPlanner struct {
	*persistentResourcePlan
	outerOrigins map[*ValueIR]outerOriginResult
	visitingOrig map[*ValueIR]bool
}

// PersistentHandlesIR reports whether i belongs to a persistent map operation.
func PersistentHandlesIR(p *persistentResourcePlan, i *InstructionIR) bool {
	if p == nil {
		return false
	}
	return (&persistentPlanner{persistentResourcePlan: p}).HandlesIR(i)
}

// PersistentGlobalForInstructionIR returns the persistent map global for i.
func PersistentGlobalForInstructionIR(p *persistentResourcePlan, i *InstructionIR) *GlobalIR {
	if p == nil {
		return nil
	}
	return (&persistentPlanner{persistentResourcePlan: p}).GlobalForInstructionIR(i)
}

// PersistentGlobalForValueIR returns the persistent map global for value id.
func PersistentGlobalForValueIR(p *persistentResourcePlan, fn *FunctionIR, id ValueID) *GlobalIR {
	if p == nil {
		return nil
	}
	return (&persistentPlanner{persistentResourcePlan: p}).GlobalForValueIR(fn, id)
}

func outerMapOriginCandidateType(t types.Type, path string) bool {
	if t == nil {
		return false
	}
	t = types.Unalias(t)
	if pointer, ok := t.(*types.Pointer); ok {
		t = types.Unalias(pointer.Elem())
	}
	if tuple, ok := t.(*types.Tuple); ok && tuple.Len() > 0 {
		t = types.Unalias(tuple.At(0).Type())
	}
	if _, ok := t.Underlying().(*types.Map); ok {
		return true
	}
	return nativeResourceType(t, path)
}

func nativeResourceType(t types.Type, path string) bool {
	t = types.Unalias(t)
	if pointer, ok := t.(*types.Pointer); ok {
		t = types.Unalias(pointer.Elem())
	}
	named, _ := t.(*types.Named)
	if _, ok := resolveMapKind(named, path); !ok {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Map, *types.Slice, *types.Chan:
		return true
	}
	return false
}

func mapResourceType(t types.Type, path string) (mapKindContract, bool) {
	t = types.Unalias(t)
	if pointer, ok := t.(*types.Pointer); ok {
		t = types.Unalias(pointer.Elem())
	}
	if named, ok := t.(*types.Named); ok {
		if contract, ok := resolveMapKind(named, path); ok {
			return contract, true
		}
	}
	switch u := t.(type) {
	case *types.Map:
		if isKernelTaskPointerType(u.Key(), path) {
			return nativeMapKindContract(ebpf.TaskStorage)
		}
		if isKernelCgroupPointerType(u.Key(), path) {
			return nativeMapKindContract(ebpf.CgroupStorage)
		}
		if _, isInner := types.Unalias(u.Elem()).(*types.Map); isInner {
			return nativeMapKindContract(ebpf.HashOfMaps)
		}
	case *types.Array:
		if u.Len() > 0 {
			elem := types.Unalias(u.Elem())
			if sig, ok := elem.(*types.Signature); ok && supportedProgramArraySignature(sig, path) {
				return nativeMapKindContract(ebpf.ProgramArray)
			}
			if _, ok := elem.(*types.Map); ok {
				return nativeMapKindContract(ebpf.ArrayOfMaps)
			}
		}
	case *types.Chan:
		if u.Dir() == types.SendOnly {
			return nativeMapKindContract(ebpf.RingBuf)
		}
		if u.Dir() == types.RecvOnly {
			return nativeMapKindContract(ebpf.UserRingbuf)
		}
	}
	return mapKindContract{}, false
}

func mapResourceTypeForGlobal(global *GlobalIR, path string) (mapKindContract, bool) {
	if global == nil {
		return mapKindContract{}, false
	}
	if global.NativeMapKind != ebpf.UnspecifiedMap {
		return nativeMapKindContract(global.NativeMapKind)
	}
	return mapResourceType(global.Type, path)
}

func isMapPointerValueGlobal(global *GlobalIR, path string) bool {
	if global == nil || global.Object == nil {
		return false
	}
	m, ok := types.Unalias(global.Object.Type()).(*types.Map)
	if !ok {
		return false
	}
	if _, isInner := types.Unalias(m.Elem()).(*types.Map); isInner {
		return false
	}
	_, isPtr := types.Unalias(m.Elem()).(*types.Pointer)
	return isPtr
}

func isLocalStackValuePointerIR(fn *FunctionIR, id ValueID, _ map[ValueID]bool) bool {
	return mir.EvalValue(fn, id, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if v.Def == nil {
			return false
		}
		switch v.Def.Operation {
		case IROpAlloc:
			return true
		case IROpChangeType, IROpConvert, IROpMultiConvert:
			return len(v.Def.Args) == 1 && rec(v.Def.Args[0])
		case IROpPhi:
			if len(v.Def.Args) == 0 {
				return false
			}
			for _, arg := range v.Def.Args {
				if !rec(arg) {
					return false
				}
			}
			return true
		}
		return false
	})
}

func planResourcesIR(module *ModuleIR, sources sourcePackageMap, path string) (*persistentResourcePlan, error) {
	if module == nil {
		return nil, FormatError("ruraq: cannot plan persistent resources without compiler IR")
	}
	plan := &persistentPlanner{
		persistentResourcePlan: &persistentResourcePlan{
			PackagePath:     path,
			IdentitiesIR:    make(map[*ValueIR]*GlobalIR),
			ParameterIR:     make(map[*ValueIR]*GlobalIR),
			AmbiguousIR:     make(map[*ValueIR]bool),
			OperationsIR:    make(map[*InstructionIR]*GlobalIR),
			OmittedIR:       make(map[*InstructionIR]bool),
			InnerIR:         make(map[*InstructionIR]*InstructionIR),
			DeltasIR:        make(map[*InstructionIR]*InstructionIR),
			FusedLPMLookups: module.FusedLPMLookups,
			StackPushes:     make(map[*InstructionIR]stackPushPlan),
			StackPopPeeks:   make(map[*InstructionIR]stackPopPeekPlan),
			StackElemLoads:  make(map[*InstructionIR]*InstructionIR),
			RedirectFusions: make(map[*InstructionIR]redirectFusionPlan),
		},
		outerOrigins: make(map[*ValueIR]outerOriginResult),
		visitingOrig: make(map[*ValueIR]bool),
	}
	for _, global := range module.Globals {
		if kind, ok := mapResourceTypeForGlobal(global, path); ok &&
			(kind.Kind == ebpf.ArrayOfMaps || kind.Kind == ebpf.HashOfMaps) {
			plan.HasOuterMaps = true
			break
		}
	}
	// Resource globals are identity tokens at run time. Record their canonical
	// ValueIR keys up front so downstream loads never need the source-side map.
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, value := range function.Values {
			if value != nil && value.Kind == ValGlobal && isMapDescriptorIR(value.Global, path) {
				plan.IdentitiesIR[value] = value.Global
				if !plan.HasOuterMaps {
					if kind, ok := mapResourceTypeForGlobal(value.Global, path); ok &&
						(kind.Kind == ebpf.ArrayOfMaps || kind.Kind == ebpf.HashOfMaps) {
						plan.HasOuterMaps = true
					}
				}
			}
		}
		for _, value := range function.Values {
			if value == nil || plan.IdentitiesIR[value] != nil {
				continue
			}
			if global := resourceGlobalFromValueIR(function, value.ID, nil); global != nil && isMapDescriptorIR(global, path) {
				plan.IdentitiesIR[value] = global
			}
		}
	}
	plan.propagateParameterIdentitiesIR(module)
	if err := plan.planStackOpsIR(module); err != nil {
		return nil, err
	}
	if err := plan.planRedirectMapOpsIR(module, path); err != nil {
		return nil, err
	}
	resourceFor := func(fn *FunctionIR, id ValueID) *GlobalIR {
		global := plan.GlobalForValueIR(fn, id)
		if global == nil || !isMapDescriptorIR(global, path) {
			return nil
		}
		return global
	}
	reject := func(fn *FunctionIR, instruction *InstructionIR, message string) error {
		if fn != nil && fn.Source != nil && fn.Source.Fset != nil {
			return sourceError(fn.Source.Fset, instruction.Position, message)
		}
		return FormatError("%s: %s", fn.RelName, message)
	}
	for _, fn := range module.Functions {
		if fn == nil {
			return nil, FormatError("ruraq: persistent resource planning found a nil IR function")
		}
		for _, block := range fn.Blocks {
			for _, instruction := range block.Instructions {
				if instruction == nil || plan.OmittedIR[instruction] || plan.OperationsIR[instruction] != nil {
					continue
				}
				switch instruction.Operation {
				case IROpMakeMap, IROpMakeChan, IROpMakeSlice:
					if instruction.Type != nil && nativeResourceType(instruction.Type, path) {
						return nil, reject(fn, instruction, "BPF resource allocation must be package-level")
					}
				case IROpChangeType, IROpConvert, IROpMultiConvert:
					if len(instruction.Args) != 0 {
						if global := resourceFor(fn, instruction.Args[0]); global != nil && resourceAssignableToParameterIR(global, instruction.Type) {
							// Persistent map handles have no runtime representation. Go's
							// assignability conversion is only a type-level adaptation.
							plan.OmittedIR[instruction] = true
						}
					}
				case IROpStore:
					if len(instruction.Args) >= 2 {
						address := fn.Value(instruction.Args[0])
						if address != nil && address.Kind == ValGlobal && isMapDescriptorIR(address.Global, path) {
							return nil, reject(fn, instruction, "cannot reassign a package-level BPF resource")
						}
						if address != nil && address.Def != nil && address.Def.Operation == IROpIndexAddr {
							if global := resourceFor(fn, firstIRArg(address.Def)); global != nil {
								plan.OperationsIR[instruction] = global
								plan.markInnerOperationIR(fn, instruction, firstIRArg(address.Def), global)
								plan.planMapDeltaIR(fn, instruction, global)
							}
						}
					}
				case IROpRange:
					if len(instruction.Args) != 0 && resourceFor(fn, instruction.Args[0]) != nil {
						return nil, reject(fn, instruction, "range over a BPF map is unsupported")
					}
				case IROpCall:
					if instruction.Call == nil || len(instruction.Call.Args) == 0 {
						continue
					}
					if op, isMapOperation := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), path); isMapOperation {
						global := resourceFor(fn, instruction.Call.Args[0])
						if global == nil {
							return nil, reject(fn, instruction, "map receivers must be static package-level declarations")
						}
						plan.OperationsIR[instruction] = global
						plan.markInnerOperationIR(fn, instruction, instruction.Call.Args[0], global)
						if op.Kind.Kind == ebpf.ArrayOfMaps || op.Kind.Kind == ebpf.HashOfMaps {
							for _, argument := range instruction.Call.Args[1:] {
								if value := fn.Value(argument); value != nil && value.Kind == ValGlobal && value.Global == nil {
									return nil, reject(fn, instruction, "outer map must be a package-level declaration")
								}
							}
						}
						continue
					}
					if instruction.Call.Builtin == "len" && len(instruction.Call.Args) == 1 {
						if global := resourceFor(fn, instruction.Call.Args[0]); global != nil {
							if kind, ok := mapResourceTypeForGlobal(global, path); ok {
								if kind.Kind == ebpf.Stack {
									return nil, reject(fn, instruction, "standalone len is unsupported for BPF_MAP_TYPE_STACK; use the LIFO idiom (if len(s) > 0 { v := s[len(s)-1]; ... }) or [N]V for indexed storage")
								}
								switch kind.Kind {
								case ebpf.Array, ebpf.PerCPUArray, ebpf.ProgramArray:
								case ebpf.Hash, ebpf.LRUHash, ebpf.PerCPUHash, ebpf.LRUCPUHash:
									plan.OperationsIR[instruction] = global
								default:
									return nil, reject(fn, instruction, "len is unsupported for persistent BPF maps")
								}
							}
						}
						continue
					}
					if instruction.Call.Builtin == "delete" {
						if global := resourceFor(fn, instruction.Call.Args[0]); global != nil {
							if kind, ok := mapResourceTypeForGlobal(global, path); ok && kind.Kind == ebpf.BloomFilter {
								return nil, reject(fn, instruction, "delete is unsupported for BloomFilter maps")
							}
							if mapInstructionBaseIsOuterIR(fn, instruction, path) {
								return nil, reject(fn, instruction, "map-of-maps outer entries can only be updated from userspace")
							}
							plan.OperationsIR[instruction] = global
							plan.markInnerOperationIR(fn, instruction, instruction.Call.Args[0], global)
						}
						continue
					}
					if operation, ok := syncAtomicOperationObject(atomicCallObject(instruction.Call)); ok && operation == atomicAdd {
						if len(instruction.Call.Args) != 0 {
							if address := mapIndexAddressIR(fn, instruction.Call.Args[0]); address != nil && len(address.Args) != 0 {
								if global := resourceFor(fn, address.Args[0]); global != nil {
									plan.OperationsIR[instruction] = global
								}
							}
						}
					}
				case IROpLookup, IROpMapUpdate, IROpIndexAddr, IROpSend, IROpSelect, IROpUnOp:
					if instruction.Operation == IROpUnOp {
						if instruction.Token != token.MUL || len(instruction.Args) == 0 {
							continue
						}
						addrVal := fn.Value(instruction.Args[0])
						if addrVal == nil {
							continue
						}
						// Only claim pointer dereferences of a package-level map global
						// itself or of a persistent array IndexAddr (not *p on a map[K]*V
						// lookup result, which lowers as a normal map-value pointer load).
						isGlobalMapLoad := addrVal.Kind == ValGlobal && isMapDescriptorIR(addrVal.Global, path)
						isArrayIndexLoad := addrVal.Def != nil && addrVal.Def.Operation == IROpIndexAddr && len(addrVal.Def.Args) > 0 && resourceFor(fn, addrVal.Def.Args[0]) != nil
						if !isGlobalMapLoad && !isArrayIndexLoad {
							continue
						}
					}
					base := mapInstructionBaseIR(fn, instruction)
					if persistentMapPhiHasDistinctIdentitiesIR(fn, base, path) {
						return nil, reject(fn, instruction, "map operation combines distinct identities across phi values")
					}
					global := plan.GlobalForInstructionIR(instruction)
					if !isMapDescriptorIR(global, path) {
						continue
					}
					if kind, ok := mapResourceTypeForGlobal(global, path); ok && kind.Kind == ebpf.Stack {
						if instruction.Operation == IROpUnOp && instruction.Token == token.MUL {
							if addrVal := fn.Value(instruction.Args[0]); addrVal != nil && addrVal.Kind == ValGlobal {
								continue
							}
						}
						return nil, reject(fn, instruction, "BPF_MAP_TYPE_STACK only supports LIFO push (s = append(s, v)), pop (if len(s) > 0 { v := s[len(s)-1]; s = s[:len(s)-1] }), and peek; use [N]V for indexed storage")
					}
					if kind, ok := mapResourceTypeForGlobal(global, path); ok && kind.Kind == ebpf.LPMTrie && instruction.Operation == IROpLookup {
						if !plan.FusedLPMLookups[instruction] {
							return nil, reject(fn, instruction, "direct lookup on map[netip.Prefix]V is not supported; use the canonical descending prefix-walk loop (for bits := addr.BitLen(); bits >= 0; bits-- { ... }) for longest-prefix match")
						}
					}
					if kind, ok := mapResourceTypeForGlobal(global, path); ok && kind.Kind == ebpf.PerfEventArray {
						if instruction.Operation == IROpUnOp && instruction.Token == token.ARROW {
							return nil, reject(fn, instruction, "receiving from a perf event channel is unsupported in BPF")
						}
						if instruction.Operation == IROpSelect && instruction.Select != nil {
							for _, st := range instruction.Select.States {
								if st.Dir != types.SendOnly {
									return nil, reject(fn, instruction, "receiving from a perf event channel is unsupported in BPF")
								}
							}
						}
					}
					if kind, ok := mapResourceTypeForGlobal(global, path); ok && (kind.Kind == ebpf.ArrayOfMaps || kind.Kind == ebpf.HashOfMaps) {
						if mapInstructionBaseIsOuterIR(fn, instruction, path) && (instruction.Operation == IROpMapUpdate || instruction.Operation == IROpStore) {
							return nil, reject(fn, instruction, "map-of-maps outer entries can only be updated from userspace")
						}
					}
					if kind, ok := mapResourceTypeForGlobal(global, path); ok && (kind.Kind == ebpf.TaskStorage || kind.Kind == ebpf.CgroupStorage) {
						if key := taskStorageKeyIR(instruction); key != NoValue && staticallyNilResourceKeyIR(fn, key, make(map[ValueID]bool)) {
							if kind.Kind == ebpf.CgroupStorage {
								return nil, reject(fn, instruction, "CgroupStorage key must be a trusted, non-nil *Cgroup")
							}
							return nil, reject(fn, instruction, "TaskStorage key must be a trusted, non-nil *Task")
						}
					}
					if instruction.Operation == IROpMapUpdate && len(instruction.Args) >= 3 && isMapPointerValueGlobal(global, path) {
						valArg := instruction.Args[2]
						if staticallyNilResourceKeyIR(fn, valArg, make(map[ValueID]bool)) {
							return nil, reject(fn, instruction, "cannot store nil into BPF map pointer value; use delete(m, k)")
						}
						if !isLocalStackValuePointerIR(fn, valArg, make(map[ValueID]bool)) {
							return nil, reject(fn, instruction, "BPF map pointer value update requires a local value address (&V{...}); cannot store map, global, or non-stack pointers")
						}
					}
					plan.OperationsIR[instruction] = global
					if instruction.Operation != IROpSelect {
						plan.markInnerOperationIR(fn, instruction, mapInstructionBaseIR(fn, instruction), global)
					}
					plan.planMapDeltaIR(fn, instruction, global)
				}
			}
		}
	}
	if plan.HasOuterMaps {
		for _, fn := range module.Functions {
			if fn == nil {
				continue
			}
			for _, val := range fn.Values {
				if val == nil || val.Type == nil || !outerMapOriginCandidateType(val.Type, path) {
					continue
				}
				if plan.IdentitiesIR[val] == nil && !plan.AmbiguousIR[val] {
					if origGlobal, _ := plan.outerMapLookupOriginIR(fn, val.ID); origGlobal != nil {
						plan.IdentitiesIR[val] = origGlobal
					}
				}
			}
		}
	}
	return plan.persistentResourcePlan, nil
}

func (p *persistentPlanner) planMapDeltaIR(function *FunctionIR, update *InstructionIR, global *GlobalIR) {
	if p == nil || function == nil || update == nil || global == nil {
		return
	}
	var mapID, keyID, valueID ValueID
	switch update.Operation {
	case IROpMapUpdate:
		if len(update.Args) < 3 {
			return
		}
		mapID, keyID, valueID = update.Args[0], update.Args[1], update.Args[2]
	case IROpStore:
		if len(update.Args) < 2 {
			return
		}
		address := function.Value(update.Args[0])
		if address == nil || address.Def == nil || address.Def.Operation != IROpIndexAddr || len(address.Def.Args) < 2 {
			return
		}
		mapID, keyID, valueID = address.Def.Args[0], address.Def.Args[1], update.Args[1]
	default:
		return
	}
	if p.GlobalForValueIR(function, mapID) != global {
		return
	}
	value := function.Value(valueID)
	if value == nil || value.Def == nil || value.Def.Operation != IROpBinOp || value.Def.Token != token.ADD && value.Def.Token != token.SUB || len(value.Def.Args) < 2 {
		return
	}
	read := function.Value(value.Def.Args[0])
	var readMapID, readKeyID ValueID
	if read != nil && read.Def != nil {
		switch read.Def.Operation {
		case IROpLookup:
			if !read.Def.CommaOk && len(read.Def.Args) >= 2 {
				readMapID, readKeyID = read.Def.Args[0], read.Def.Args[1]
			}
		case IROpUnOp:
			if read.Def.Token == token.MUL && len(read.Def.Args) == 1 {
				address := function.Value(read.Def.Args[0])
				if address != nil && address.Def != nil && address.Def.Operation == IROpIndexAddr && len(address.Def.Args) >= 2 {
					readMapID, readKeyID = address.Def.Args[0], address.Def.Args[1]
				}
			}
		}
	}
	if readMapID == NoValue || p.GlobalForValueIR(function, readMapID) != global || readKeyID != keyID {
		return
	}
	p.DeltasIR[update] = value.Def
}

func (p *persistentPlanner) propagateParameterIdentitiesIR(module *ModuleIR) {
	if p == nil || module == nil {
		return
	}
	for changed := true; changed; {
		changed = false
		for _, edge := range module.CallEdges {
			if edge == nil || edge.Caller == nil || edge.Callee == nil {
				continue
			}
			for index, parameterID := range edge.Callee.Params {
				if index >= len(edge.Arguments) {
					break
				}
				parameter := edge.Callee.Value(parameterID)
				if parameter == nil || p.AmbiguousIR[parameter] {
					continue
				}
				global := p.GlobalForValueIR(edge.Caller, edge.Arguments[index])
				if !isMapDescriptorIR(global, p.PackagePath) || !resourceAssignableToParameterIR(global, parameter.Type) {
					continue
				}
				if previous := p.ParameterIR[parameter]; previous != nil {
					if previous != global {
						delete(p.ParameterIR, parameter)
						p.AmbiguousIR[parameter] = true
						changed = true
					}
					continue
				}
				p.ParameterIR[parameter] = global
				changed = true
			}
		}
		if changed && p.HasOuterMaps && p.outerOrigins != nil {
			clear(p.outerOrigins)
		}
	}
}

func resourceAssignableToParameterIR(global *GlobalIR, parameter types.Type) bool {
	if global == nil || parameter == nil {
		return false
	}
	globalType := types.Unalias(global.Type)
	if pointer, ok := globalType.(*types.Pointer); ok {
		globalType = types.Unalias(pointer.Elem())
	}
	parameter = types.Unalias(parameter)
	return types.AssignableTo(globalType, parameter) ||
		types.Identical(types.Unalias(globalType).Underlying(), types.Unalias(parameter).Underlying())
}

func (p *persistentPlanner) markInnerOperationIR(function *FunctionIR, instruction *InstructionIR, base ValueID, global *GlobalIR) {
	if p == nil || function == nil || instruction == nil || base == NoValue || global == nil {
		return
	}
	outer, ok := mapResourceTypeForGlobal(global, p.PackagePath)
	if !ok || (outer.Kind != ebpf.ArrayOfMaps && outer.Kind != ebpf.HashOfMaps) {
		return
	}
	baseValue := function.Value(base)
	if baseValue == nil {
		return
	}
	if baseKind, ok := mapResourceType(baseValue.Type, p.PackagePath); ok &&
		(baseKind.Kind == ebpf.ArrayOfMaps || baseKind.Kind == ebpf.HashOfMaps) {
		return
	}
	originGlobal, origin := p.outerMapLookupOriginIR(function, base)
	if originGlobal == global && origin != nil {
		p.InnerIR[instruction] = origin
	}
}

func mapInstructionBaseIR(function *FunctionIR, instruction *InstructionIR) ValueID {
	if function == nil || instruction == nil {
		return NoValue
	}
	switch instruction.Operation {
	case IROpLookup, IROpMapUpdate, IROpIndexAddr:
		return firstIRArg(instruction)
	case IROpCall:
		if instruction.Call != nil && len(instruction.Call.Args) != 0 {
			return instruction.Call.Args[0]
		}
	case IROpStore:
		if len(instruction.Args) >= 1 {
			address := function.Value(instruction.Args[0])
			if address != nil && address.Def != nil && address.Def.Operation == IROpIndexAddr {
				return firstIRArg(address.Def)
			}
		}
	case IROpUnOp:
		if instruction.Token == token.MUL {
			return instruction.ID
		}
	}
	return NoValue
}

func mapInstructionBaseIsOuterIR(function *FunctionIR, instruction *InstructionIR, packagePath string) bool {
	if function == nil || instruction == nil {
		return false
	}
	base := function.Value(mapInstructionBaseIR(function, instruction))
	if base == nil {
		return false
	}
	kind, ok := mapResourceType(base.Type, packagePath)
	return ok && (kind.Kind == ebpf.ArrayOfMaps || kind.Kind == ebpf.HashOfMaps)
}

func (p *persistentPlanner) outerMapLookupOriginIR(function *FunctionIR, id ValueID) (*GlobalIR, *InstructionIR) {
	if p == nil || !p.HasOuterMaps || p.outerOrigins == nil || function == nil || id == NoValue {
		return nil, nil
	}
	value := function.Value(id)
	if value == nil || value.Def == nil {
		return nil, nil
	}
	if res, ok := p.outerOrigins[value]; ok {
		return res.global, res.lookup
	}
	if p.visitingOrig[value] {
		return nil, nil
	}
	p.visitingOrig[value] = true
	res := p.computeOuterMapLookupOriginIR(function, value)
	delete(p.visitingOrig, value)
	p.outerOrigins[value] = res
	return res.global, res.lookup
}

func (p *persistentPlanner) computeOuterMapLookupOriginIR(function *FunctionIR, value *ValueIR) outerOriginResult {
	instruction := value.Def
	switch instruction.Operation {
	case IROpLookup, IROpIndexAddr:
		baseID := firstIRArg(instruction)
		baseValue := function.Value(baseID)
		if baseValue != nil {
			if kind, ok := mapResourceType(baseValue.Type, p.PackagePath); ok &&
				(kind.Kind == ebpf.ArrayOfMaps || kind.Kind == ebpf.HashOfMaps) {
				global := p.GlobalForValueIR(function, baseID)
				if global != nil {
					return outerOriginResult{global: global, lookup: instruction}
				}
			}
		}
		global, lookup := p.outerMapLookupOriginIR(function, baseID)
		return outerOriginResult{global: global, lookup: lookup}
	case IROpExtract:
		if len(instruction.Args) != 0 {
			global, lookup := p.outerMapLookupOriginIR(function, instruction.Args[0])
			return outerOriginResult{global: global, lookup: lookup}
		}
	case IROpChangeType, IROpConvert, IROpMultiConvert, IROpPhi:
		var foundGlobal *GlobalIR
		var foundLookup *InstructionIR
		for _, candidate := range instruction.Args {
			global, lookup := p.outerMapLookupOriginIR(function, candidate)
			if global == nil || lookup == nil {
				continue
			}
			if foundGlobal != nil && (foundGlobal != global || foundLookup != lookup) {
				return outerOriginResult{}
			}
			foundGlobal, foundLookup = global, lookup
		}
		return outerOriginResult{global: foundGlobal, lookup: foundLookup}
	case IROpUnOp:
		if instruction.Token != token.MUL || len(instruction.Args) == 0 {
			return outerOriginResult{}
		}
		addressID := instruction.Args[0]
		// A map-of-maps index is an address in MIR and its load is the
		// actual outer lookup result. Preserve that origin so subsequent
		// accesses through a local inner-map variable can use the inner map
		// template instead of trying to lower the load as another outer op.
		if global, lookup := p.outerMapLookupOriginIR(function, addressID); global != nil && lookup != nil {
			return outerOriginResult{global: global, lookup: lookup}
		}
		address := function.Value(addressID)
		if address == nil {
			return outerOriginResult{}
		}
		for _, block := range function.Blocks {
			if block == nil {
				continue
			}
			for _, user := range block.Instructions {
				if user != nil && user.Operation == IROpStore && len(user.Args) >= 2 && user.Args[0] == addressID {
					if global, lookup := p.outerMapLookupOriginIR(function, user.Args[1]); global != nil {
						return outerOriginResult{global: global, lookup: lookup}
					}
				}
			}
		}
	}
	return outerOriginResult{}
}

// handlesIR reports whether a MIR instruction belongs to a persistent map
// operation. IDs are resolved in the instruction's owning function.
func (p *persistentPlanner) HandlesIR(i *InstructionIR) bool {
	if p == nil || i == nil || i.Block == nil || i.Block.Function == nil {
		return false
	}
	if p.OmittedIR[i] || p.OperationsIR[i] != nil {
		return true
	}
	fn := i.Block.Function
	resource := func(id ValueID) bool {
		global := p.GlobalForValueIR(fn, id)
		if global == nil {
			return false
		}
		_, ok := mapResourceTypeForGlobal(global, p.PackagePath)
		return ok
	}
	switch i.Operation {
	case IROpLookup, IROpMapUpdate:
		return len(i.Args) != 0 && resource(i.Args[0])
	case IROpSelect:
		if i.Select != nil {
			for _, state := range i.Select.States {
				if resource(state.Chan) {
					return true
				}
			}
		}
	case IROpCall:
		if i.Call == nil || len(i.Call.Args) == 0 {
			return false
		}
		if i.Call.Builtin == "delete" && len(i.Call.Args) == 2 {
			return resource(i.Call.Args[0])
		}
		_, mapOperation := resolveMapOperationIR(mapOperationFunctionIR(i.Call), p.PackagePath)
		if mapOperation && resource(i.Call.Args[0]) {
			return true
		}
		operation, atomic := syncAtomicOperationObject(atomicCallObject(i.Call))
		if !atomic || operation != atomicAdd {
			return false
		}
		index := mapIndexAddressIR(fn, i.Call.Args[0])
		return index != nil && len(index.Args) != 0 && resource(index.Args[0])
	}
	return false
}

// lowerResourceInstructionIR lowers persistent map syntax using only MIR
// instructions and ValueIDs.
func (p *persistentPlanner) GlobalForInstructionIR(instruction *InstructionIR) *GlobalIR {
	if p == nil || instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return nil
	}
	if global := p.OperationsIR[instruction]; global != nil {
		return global
	}
	function := instruction.Block.Function
	resource := func(id ValueID) *GlobalIR {
		return p.GlobalForValueIR(function, id)
	}
	switch instruction.Operation {
	case IROpLookup, IROpMapUpdate:
		if len(instruction.Args) != 0 {
			return resource(instruction.Args[0])
		}
	case IROpIndexAddr:
		if len(instruction.Args) != 0 {
			return resource(instruction.Args[0])
		}
	case IROpUnOp:
		if instruction.Token == token.MUL && len(instruction.Args) != 0 {
			if global := p.GlobalForValueIR(function, instruction.ID); global != nil {
				return global
			}
			return p.GlobalForValueIR(function, instruction.Args[0])
		}
	case IROpStore:
		if len(instruction.Args) != 0 {
			return p.GlobalForValueIR(function, instruction.Args[0])
		}
	case IROpCall:
		if instruction.Call != nil {
			if instruction.Call.Builtin == "delete" && len(instruction.Call.Args) == 2 {
				return resource(instruction.Call.Args[0])
			}
			if _, ok := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), p.PackagePath); ok && len(instruction.Call.Args) != 0 {
				return resource(instruction.Call.Args[0])
			}
		}
	case IROpSelect:
		if instruction.Select != nil {
			for _, state := range instruction.Select.States {
				if global := resource(state.Chan); global != nil {
					return global
				}
			}
		}
	}
	return nil
}

func (p *persistentPlanner) GlobalForValueIR(function *FunctionIR, id ValueID) *GlobalIR {
	if p == nil || function == nil || id == NoValue {
		return nil
	}
	value := function.Value(id)
	if value == nil {
		return nil
	}
	if value.Global != nil {
		return value.Global
	}
	if p.AmbiguousIR[value] {
		return nil
	}
	if global := p.ParameterIR[value]; global != nil {
		return global
	}
	if global := p.IdentitiesIR[value]; global != nil {
		return global
	}
	if p.HasOuterMaps && p.outerOrigins != nil && value.Type != nil && outerMapOriginCandidateType(value.Type, p.PackagePath) {
		global, _ := p.outerMapLookupOriginIR(function, id)
		return global
	}
	return nil
}

func resourceGlobalFromValueIR(fn *FunctionIR, id ValueID, _ map[ValueID]bool) *GlobalIR {
	return mir.EvalValue(fn, id, (*GlobalIR)(nil), func(v *ValueIR, rec func(ValueID) *GlobalIR) *GlobalIR {
		if v.Global != nil {
			return v.Global
		}
		if v.Def == nil {
			return nil
		}
		switch v.Def.Operation {
		case IROpChangeType, IROpConvert, IROpMultiConvert, IROpUnOp, IROpIndexAddr, IROpLookup, IROpMapUpdate, IROpExtract:
			return rec(firstIRArg(v.Def))
		case IROpPhi:
			var id *GlobalIR
			for _, arg := range v.Def.Args {
				g := rec(arg)
				if g == nil || (id != nil && id != g) {
					return nil
				}
				id = g
			}
			return id
		}
		return nil
	})
}

func persistentMapPhiHasDistinctIdentitiesIR(function *FunctionIR, id ValueID, packagePath string) bool {
	identities := make(map[*GlobalIR]struct{})
	hasNonGlobal := false
	seen := make(map[ValueID]bool)
	var visit func(ValueID)
	visit = func(current ValueID) {
		if function == nil || current == NoValue || seen[current] {
			return
		}
		seen[current] = true
		value := function.Value(current)
		if value == nil {
			return
		}
		if value.Kind == ValGlobal {
			if isMapDescriptorIR(value.Global, packagePath) {
				identities[value.Global] = struct{}{}
			}
			return
		}
		if value.Def == nil {
			return
		}
		switch value.Def.Operation {
		case IROpMakeMap:
			hasNonGlobal = true
		case IROpPhi:
			for _, argument := range value.Def.Args {
				visit(argument)
			}
		case IROpChangeType, IROpConvert, IROpMultiConvert, IROpUnOp:
			if len(value.Def.Args) != 0 {
				visit(value.Def.Args[0])
			}
		}
	}
	visit(id)
	return len(identities) > 1 || (len(identities) == 1 && hasNonGlobal)
}

func mapParameterType(typ types.Type) bool {
	_, ok := types.Unalias(typ).Underlying().(*types.Map)
	return ok
}

func isNilableValueIR(function *FunctionIR, id ValueID) bool {
	if function == nil || id == NoValue {
		return false
	}
	value := function.Value(id)
	if value == nil || !value.IsNil() {
		return false
	}
	switch types.Unalias(value.Type).Underlying().(type) {
	case *types.Pointer, *types.Map, *types.Slice, *types.Chan, *types.Interface, *types.Signature:
		return true
	default:
		return false
	}
}

func lpmKeyType(width int64) types.Type {
	return types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, nil, "PrefixLen", types.Typ[types.Uint32], false),
		types.NewField(token.NoPos, nil, "Data", types.NewArray(types.Typ[types.Byte], width), false),
	}, nil)
}

// fuseCanonicalLPMLoopsIR recognizes canonical descending prefix-walk loops
// over package-level map[netip.Prefix]V declarations and fuses each loop into
// a single O(1) IROpLookup keyed by the netip.Addr.
func fuseCanonicalLPMLoopsIR(module *ModuleIR, path string) {
	if module == nil {
		return
	}
	for _, fn := range module.Functions {
		if fn == nil || len(fn.Blocks) == 0 {
			continue
		}
		changed := false
		for _, header := range fn.Blocks {
			if fuseCanonicalLPMLoopAtHeader(module, fn, header, path) {
				changed = true
			}
		}
		if changed {
			// Prune blocks unreachable from entry after loop fusion.
			reachable := make(map[*BlockIR]bool, len(fn.Blocks))
			queue := []*BlockIR{fn.Blocks[0]}
			reachable[fn.Blocks[0]] = true
			for len(queue) > 0 {
				cur := queue[0]
				queue = queue[1:]
				for _, succ := range cur.Successors {
					if succ != nil && !reachable[succ] {
						reachable[succ] = true
						queue = append(queue, succ)
					}
				}
			}
			kept := make([]*BlockIR, 0, len(fn.Blocks))
			for _, blk := range fn.Blocks {
				if reachable[blk] {
					kept = append(kept, blk)
				}
			}
			fn.Blocks = kept
			liveInstrs := make(map[*InstructionIR]bool)
			for _, blk := range fn.Blocks {
				for _, inst := range blk.Instructions {
					liveInstrs[inst] = true
				}
			}
			for _, v := range fn.Values {
				if v != nil && v.Kind == ValInstr && !liveInstrs[v.Def] {
					v.Kind = ValConst
					v.Const = nil
					v.Def = nil
					v.Users = nil
				}
			}
			keptCalls := fn.Calls[:0]
			for _, edge := range fn.Calls {
				if edge != nil && liveInstrs[edge.CallSite] {
					keptCalls = append(keptCalls, edge)
				}
			}
			fn.Calls = keptCalls
			keptModCalls := module.CallEdges[:0]
			for _, edge := range module.CallEdges {
				if edge == nil || edge.Caller != fn || liveInstrs[edge.CallSite] {
					keptModCalls = append(keptModCalls, edge)
				}
			}
			module.CallEdges = keptModCalls
			for _, blk := range fn.Blocks {
				for _, inst := range blk.Instructions {
					if inst.Operation != IROpPhi {
						break
					}
					filtered := inst.PhiEdges[:0]
					filteredArgs := inst.Args[:0]
					for _, edge := range inst.PhiEdges {
						if reachable[edge.Pred] {
							filtered = append(filtered, edge)
							filteredArgs = append(filteredArgs, edge.Value)
						}
					}
					inst.PhiEdges = filtered
					inst.Args = filteredArgs
				}
			}
			rebuildCFGAndDomIR(fn)
			rebuildValueUsersIR(fn)
		}
	}
}

func fuseCanonicalLPMLoopAtHeader(module *ModuleIR, fn *FunctionIR, header *BlockIR, _ string) bool {
	if header == nil || len(header.Instructions) < 2 || len(header.Successors) != 2 {
		return false
	}
	term := header.Instructions[len(header.Instructions)-1]
	if term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
		return false
	}
	condVal := fn.Value(term.Args[0])
	if condVal == nil || condVal.Def == nil || condVal.Def.Operation != IROpBinOp || len(condVal.Def.Args) != 2 {
		return false
	}
	// Expect bits >= 0 (or 0 <= bits).
	var bitsID ValueID
	switch condVal.Def.Token {
	case token.GEQ:
		if c, ok := constantInt64IR(fn, condVal.Def.Args[1]); ok && c == 0 {
			bitsID = condVal.Def.Args[0]
		}
	case token.LEQ:
		if c, ok := constantInt64IR(fn, condVal.Def.Args[0]); ok && c == 0 {
			bitsID = condVal.Def.Args[1]
		}
	}
	if bitsID == NoValue {
		return false
	}
	bitsVal := fn.Value(bitsID)
	if bitsVal == nil || bitsVal.Def == nil || bitsVal.Def.Operation != IROpPhi || bitsVal.Def.Block != header || len(bitsVal.Def.PhiEdges) != 2 {
		return false
	}
	bodyBlock := term.Targets[0]
	exitBlock := term.Targets[1]
	if bodyBlock == nil || exitBlock == nil || bodyBlock == exitBlock {
		return false
	}
	// Identify entry edge vs latch edge on bitsPhi.
	var startID ValueID
	var latchBlock *BlockIR
	for _, edge := range bitsVal.Def.PhiEdges {
		v := fn.Value(edge.Value)
		if v != nil && v.Def != nil && v.Def.Operation == IROpBinOp && v.Def.Token == token.SUB && len(v.Def.Args) == 2 && v.Def.Args[0] == bitsID {
			if c, ok := constantInt64IR(fn, v.Def.Args[1]); ok && c == 1 {
				latchBlock = edge.Pred
				continue
			}
		}
		startID = edge.Value
	}
	if latchBlock == nil || startID == NoValue {
		return false
	}
	// Walk straight-line bodyBlock (and optional err == nil check block) to find
	// addr.Prefix(bits) and routes[p].
	jumpsTo := func(b, target *BlockIR) bool {
		if b == target {
			return true
		}
		return b != nil && len(b.Instructions) == 1 && b.Instructions[0].Operation == IROpJump && len(b.Successors) == 1 && b.Successors[0] == target
	}
	var prefixCall *InstructionIR
	var addrID ValueID
	var prefixValID ValueID
	var errBreakBlock *BlockIR
	cur := bodyBlock
	for _, inst := range cur.Instructions {
		if inst.Operation == IROpCall && inst.Call != nil {
			if op, ok := resolveNetipOperationIR(inst.Call.ExternalFunction()); ok && op == netipOpAddrPrefix && len(inst.Call.Args) == 2 && inst.Call.Args[1] == bitsID {
				prefixCall = inst
				addrID = inst.Call.Args[0]
			}
		}
		if prefixCall != nil && inst.Operation == IROpExtract && inst.FieldIdx == 0 && len(inst.Args) == 1 && inst.Args[0] == prefixCall.ID {
			prefixValID = inst.ID
		}
	}
	if prefixCall != nil && prefixValID != NoValue {
		// Check if cur ends with `if err != nil { break }` -> next block is lookupBlock.
		cTerm := cur.Instructions[len(cur.Instructions)-1]
		if cTerm.Operation == IROpIf && len(cTerm.Targets) == 2 {
			if jumpsTo(cTerm.Targets[0], exitBlock) {
				errBreakBlock = cTerm.Targets[0]
				cur = cTerm.Targets[1]
			} else if jumpsTo(cTerm.Targets[1], exitBlock) {
				errBreakBlock = cTerm.Targets[1]
				cur = cTerm.Targets[0]
			}
		}
	}
	if prefixCall == nil || addrID == NoValue || prefixValID == NoValue || cur == nil {
		return false
	}
	// Verify startID is addr.BitLen() or constant 32 or 128.
	startOK := false
	if c, ok := constantInt64IR(fn, startID); ok && (c == 32 || c == 128) {
		startOK = true
	} else if sv := fn.Value(startID); sv != nil && sv.Def != nil && sv.Def.Operation == IROpCall && sv.Def.Call != nil {
		if op, ok := resolveNetipOperationIR(sv.Def.Call.ExternalFunction()); ok && op == netipOpAddrBitLen && len(sv.Def.Call.Args) == 1 && sv.Def.Call.Args[0] == addrID {
			startOK = true
		}
	}
	if !startOK {
		return false
	}
	// Find IROpLookup(routes, prefixValID) in cur.
	var lookupInst, valExtract, foundExtract *InstructionIR
	for _, inst := range cur.Instructions {
		if inst.Operation == IROpLookup && inst.CommaOk && len(inst.Args) >= 2 && inst.Args[1] == prefixValID {
			if g := globalIRFromValue(fn, inst.Args[0], make(map[ValueID]bool)); g != nil && g.NativeMapKind == ebpf.LPMTrie {
				lookupInst = inst
			}
		}
		if lookupInst != nil && inst.Operation == IROpExtract && len(inst.Args) == 1 && inst.Args[0] == lookupInst.ID {
			if inst.FieldIdx == 0 {
				valExtract = inst
			} else if inst.FieldIdx == 1 {
				foundExtract = inst
			}
		}
	}
	if lookupInst == nil || foundExtract == nil {
		return false
	}
	lookupTerm := cur.Instructions[len(cur.Instructions)-1]
	if lookupTerm.Operation != IROpIf || len(lookupTerm.Args) != 1 || lookupTerm.Args[0] != foundExtract.ID || len(lookupTerm.Targets) != 2 {
		return false
	}
	foundBlock := lookupTerm.Targets[0]
	missBlock := lookupTerm.Targets[1]
	if !jumpsTo(missBlock, latchBlock) {
		return false
	}
	// Verify latchBlock jumps back to header.
	if len(latchBlock.Successors) != 1 || latchBlock.Successors[0] != header {
		return false
	}
	// Rewrite header into a single O(1) LPM lookup keyed by addrID.
	lookupInst.Args[1] = addrID
	lookupInst.Block = header
	if valExtract != nil {
		valExtract.Block = header
	}
	foundExtract.Block = header
	fusedIf := &InstructionIR{
		Operation: IROpIf,
		Args:      []ValueID{foundExtract.ID},
		Position:  lookupInst.Position,
		Block:     header,
		Targets:   []*BlockIR{foundBlock, exitBlock},
	}
	// Preserve any non-loop-counter Phi nodes in header (e.g., none in canonical loop),
	// dropping the loop counter bitsPhi and condition.
	var keptHeader []*InstructionIR
	for _, inst := range header.Instructions {
		if inst.Operation == IROpPhi && inst.ID != bitsID {
			// Keep only the entry predecessor edge on non-counter phis.
			var entryEdges []PhiEdgeIR
			var entryArgs []ValueID
			for _, edge := range inst.PhiEdges {
				if edge.Pred != latchBlock {
					entryEdges = append(entryEdges, edge)
					entryArgs = append(entryArgs, edge.Value)
				}
			}
			inst.PhiEdges = entryEdges
			inst.Args = entryArgs
			keptHeader = append(keptHeader, inst)
		}
	}
	// Keep the global map pointer load if it was in cur before lookupInst.
	if mapVal := fn.Value(lookupInst.Args[0]); mapVal != nil && mapVal.Def != nil && mapVal.Def.Block == cur {
		mapVal.Def.Block = header
		keptHeader = append(keptHeader, mapVal.Def)
	}
	keptHeader = append(keptHeader, lookupInst)
	if valExtract != nil {
		keptHeader = append(keptHeader, valExtract)
	}
	keptHeader = append(keptHeader, foundExtract, fusedIf)
	header.Instructions = keptHeader
	header.Successors = []*BlockIR{foundBlock, exitBlock}
	// Remap Phi edges in foundBlock from cur -> header, and drop errCheckBlock edges in exitBlock.
	for _, inst := range foundBlock.Instructions {
		if inst.Operation != IROpPhi {
			break
		}
		for i := range inst.PhiEdges {
			if inst.PhiEdges[i].Pred == cur {
				inst.PhiEdges[i].Pred = header
			}
		}
	}
	if errBreakBlock != nil {
		for _, inst := range exitBlock.Instructions {
			if inst.Operation != IROpPhi {
				break
			}
			filtered := inst.PhiEdges[:0]
			filteredArgs := inst.Args[:0]
			for _, edge := range inst.PhiEdges {
				if edge.Pred != errBreakBlock && edge.Pred != bodyBlock {
					filtered = append(filtered, edge)
					filteredArgs = append(filteredArgs, edge.Value)
				}
			}
			inst.PhiEdges = filtered
			inst.Args = filteredArgs
		}
	}
	if module.FusedLPMLookups == nil {
		module.FusedLPMLookups = make(map[*InstructionIR]bool)
	}
	module.FusedLPMLookups[lookupInst] = true
	return true
}

func (p *persistentPlanner) planStackOpsIR(module *ModuleIR) error {
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		stackGlobalOf := func(id ValueID) *GlobalIR {
			g := p.GlobalForValueIR(fn, id)
			if g == nil {
				g = globalIRFromValue(fn, id, make(map[ValueID]bool))
			}
			if g != nil && g.NativeMapKind == ebpf.Stack {
				return g
			}
			return nil
		}
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst == nil || p.OmittedIR[inst] {
					continue
				}
				// Push: *s = append(*s, v)
				if inst.Operation == IROpStore && len(inst.Args) == 2 {
					g := stackGlobalOf(inst.Args[0])
					if g == nil {
						continue
					}
					rhs := fn.Value(inst.Args[1])
					if rhs != nil && rhs.Def != nil && rhs.Def.Operation == IROpCall && rhs.Def.Call != nil && rhs.Def.Call.Builtin == "append" && len(rhs.Def.Call.Args) == 2 {
						appendCall := rhs.Def
						if stackGlobalOf(appendCall.Call.Args[0]) == g {
							elemVal, tempInstrs, ok := extractSingleAppendElementIR(fn, appendCall.Call.Args[1])
							if ok {
								p.StackPushes[inst] = stackPushPlan{Global: g, Value: elemVal}
								p.OperationsIR[inst] = g
								p.OmittedIR[appendCall] = true
								if lv := fn.Value(appendCall.Call.Args[0]); lv != nil && lv.Def != nil {
									p.OmittedIR[lv.Def] = true
								}
								for _, ti := range tempInstrs {
									p.OmittedIR[ti] = true
								}
							}
						}
					}
					continue
				}
				// Pop / Peek: if len(s) > 0 { v := s[len(s)-1]; [s = s[:len(s)-1]] }
				if inst.Operation == IROpIf && len(inst.Args) == 1 && len(inst.Targets) == 2 {
					g, condInstrs := matchStackLenPositiveIR(fn, inst.Args[0], stackGlobalOf)
					if g == nil {
						continue
					}
					trueBlk := inst.Targets[0]
					elemLoad, loadInstrs := matchStackTopElementLoadIR(fn, trueBlk, g, stackGlobalOf)
					if elemLoad == nil {
						continue
					}
					popInstrs, isPop := matchStackPopResliceIR(fn, trueBlk, g, stackGlobalOf)
					p.StackPopPeeks[inst] = stackPopPeekPlan{Global: g, IsPop: isPop, ElemLoad: elemLoad}
					p.StackElemLoads[elemLoad] = inst
					p.OperationsIR[inst] = g
					p.OperationsIR[elemLoad] = g
					for _, ci := range condInstrs {
						p.OmittedIR[ci] = true
					}
					for _, li := range loadInstrs {
						p.OmittedIR[li] = true
					}
					for _, pi := range popInstrs {
						p.OmittedIR[pi] = true
					}
				}
			}
		}
	}
	return nil
}

func extractSingleAppendElementIR(fn *FunctionIR, sliceID ValueID) (ValueID, []*InstructionIR, bool) {
	sv := fn.Value(sliceID)
	if sv == nil || sv.Def == nil || sv.Def.Operation != IROpSlice || len(sv.Def.Args) == 0 {
		return NoValue, nil, false
	}
	allocVal := fn.Value(sv.Def.Args[0])
	if allocVal == nil || allocVal.Def == nil || allocVal.Def.Operation != IROpAlloc {
		return NoValue, nil, false
	}
	var idxInst, storeInst *InstructionIR
	for _, u := range allocVal.Users {
		if u.Operation == IROpIndexAddr && len(u.Args) == 2 {
			if c, ok := constantInt64IR(fn, u.Args[1]); ok && c == 0 {
				idxInst = u
			}
		}
	}
	if idxInst == nil {
		return NoValue, nil, false
	}
	if iv := fn.Value(idxInst.ID); iv != nil {
		for _, u := range iv.Users {
			if u.Operation == IROpStore && len(u.Args) == 2 && u.Args[0] == idxInst.ID {
				storeInst = u
			}
		}
	}
	if storeInst == nil {
		return NoValue, nil, false
	}
	return storeInst.Args[1], []*InstructionIR{sv.Def, allocVal.Def, idxInst, storeInst}, true
}

func matchStackLenPositiveIR(fn *FunctionIR, condID ValueID, stackGlobalOf func(ValueID) *GlobalIR) (*GlobalIR, []*InstructionIR) {
	cv := fn.Value(condID)
	if cv == nil || cv.Def == nil || cv.Def.Operation != IROpBinOp || len(cv.Def.Args) != 2 {
		return nil, nil
	}
	var lenID ValueID
	switch cv.Def.Token {
	case token.GTR, token.NEQ:
		if c, ok := constantInt64IR(fn, cv.Def.Args[1]); ok && c == 0 {
			lenID = cv.Def.Args[0]
		}
	case token.LSS:
		if c, ok := constantInt64IR(fn, cv.Def.Args[0]); ok && c == 0 {
			lenID = cv.Def.Args[1]
		}
	}
	if lenID == NoValue {
		return nil, nil
	}
	lv := fn.Value(lenID)
	if lv == nil || lv.Def == nil || lv.Def.Operation != IROpCall || lv.Def.Call == nil || lv.Def.Call.Builtin != "len" || len(lv.Def.Call.Args) != 1 {
		return nil, nil
	}
	g := stackGlobalOf(lv.Def.Call.Args[0])
	if g == nil {
		return nil, nil
	}
	omitted := []*InstructionIR{cv.Def, lv.Def}
	if sv := fn.Value(lv.Def.Call.Args[0]); sv != nil && sv.Def != nil && sv.Def.Operation == IROpUnOp && sv.Def.Token == token.MUL {
		omitted = append(omitted, sv.Def)
	}
	return g, omitted
}

func matchStackTopElementLoadIR(fn *FunctionIR, blk *BlockIR, g *GlobalIR, stackGlobalOf func(ValueID) *GlobalIR) (*InstructionIR, []*InstructionIR) {
	if blk == nil {
		return nil, nil
	}
	for _, inst := range blk.Instructions {
		if inst.Operation != IROpUnOp || inst.Token != token.MUL || len(inst.Args) != 1 {
			continue
		}
		addrVal := fn.Value(inst.Args[0])
		if addrVal == nil || addrVal.Def == nil || addrVal.Def.Operation != IROpIndexAddr || len(addrVal.Def.Args) != 2 {
			continue
		}
		idxInst := addrVal.Def
		if stackGlobalOf(idxInst.Args[0]) != g {
			continue
		}
		subVal := fn.Value(idxInst.Args[1])
		if subVal == nil || subVal.Def == nil || subVal.Def.Operation != IROpBinOp || subVal.Def.Token != token.SUB || len(subVal.Def.Args) != 2 {
			continue
		}
		if c, ok := constantInt64IR(fn, subVal.Def.Args[1]); !ok || c != 1 {
			continue
		}
		lenVal := fn.Value(subVal.Def.Args[0])
		if lenVal == nil || lenVal.Def == nil || lenVal.Def.Operation != IROpCall || lenVal.Def.Call == nil || lenVal.Def.Call.Builtin != "len" || len(lenVal.Def.Call.Args) != 1 {
			continue
		}
		if stackGlobalOf(lenVal.Def.Call.Args[0]) != g {
			continue
		}
		omitted := []*InstructionIR{idxInst, subVal.Def, lenVal.Def}
		if sv := fn.Value(idxInst.Args[0]); sv != nil && sv.Def != nil && sv.Def.Operation == IROpUnOp && sv.Def.Token == token.MUL {
			omitted = append(omitted, sv.Def)
		}
		if sv := fn.Value(lenVal.Def.Call.Args[0]); sv != nil && sv.Def != nil && sv.Def.Operation == IROpUnOp && sv.Def.Token == token.MUL {
			omitted = append(omitted, sv.Def)
		}
		return inst, omitted
	}
	return nil, nil
}

func matchStackPopResliceIR(fn *FunctionIR, blk *BlockIR, g *GlobalIR, stackGlobalOf func(ValueID) *GlobalIR) ([]*InstructionIR, bool) {
	if blk == nil {
		return nil, false
	}
	for _, inst := range blk.Instructions {
		if inst.Operation != IROpStore || len(inst.Args) != 2 || stackGlobalOf(inst.Args[0]) != g {
			continue
		}
		slVal := fn.Value(inst.Args[1])
		if slVal == nil || slVal.Def == nil || slVal.Def.Operation != IROpSlice || len(slVal.Def.Args) < 3 {
			continue
		}
		if stackGlobalOf(slVal.Def.Args[0]) != g || slVal.Def.Args[1] != NoValue {
			continue
		}
		subVal := fn.Value(slVal.Def.Args[2])
		if subVal == nil || subVal.Def == nil || subVal.Def.Operation != IROpBinOp || subVal.Def.Token != token.SUB || len(subVal.Def.Args) != 2 {
			continue
		}
		if c, ok := constantInt64IR(fn, subVal.Def.Args[1]); !ok || c != 1 {
			continue
		}
		lenVal := fn.Value(subVal.Def.Args[0])
		if lenVal == nil || lenVal.Def == nil || lenVal.Def.Operation != IROpCall || lenVal.Def.Call == nil || lenVal.Def.Call.Builtin != "len" || len(lenVal.Def.Call.Args) != 1 {
			continue
		}
		if stackGlobalOf(lenVal.Def.Call.Args[0]) != g {
			continue
		}
		omitted := []*InstructionIR{inst, slVal.Def, subVal.Def, lenVal.Def}
		if sv := fn.Value(slVal.Def.Args[0]); sv != nil && sv.Def != nil && sv.Def.Operation == IROpUnOp && sv.Def.Token == token.MUL {
			omitted = append(omitted, sv.Def)
		}
		if sv := fn.Value(lenVal.Def.Call.Args[0]); sv != nil && sv.Def != nil && sv.Def.Operation == IROpUnOp && sv.Def.Token == token.MUL {
			omitted = append(omitted, sv.Def)
		}
		return omitted, true
	}
	return nil, false
}

func (p *persistentPlanner) planRedirectMapOpsIR(module *ModuleIR, path string) error {
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if len(blk.Instructions) == 0 {
				continue
			}
			ifInst := blk.Instructions[len(blk.Instructions)-1]
			if ifInst == nil || ifInst.Operation != IROpIf || len(ifInst.Args) != 1 || len(ifInst.Targets) != 2 {
				continue
			}
			trueBlk := ifInst.Targets[0]
			falseBlk := ifInst.Targets[1]
			if trueBlk == nil || falseBlk == nil {
				continue
			}
			// Find a Redirect call in trueBlk: x.Redirect(dev) or s.Redirect(c, ingress).
			var redirCall *InstructionIR
			var isDev, isMsg bool
			for _, ti := range trueBlk.Instructions {
				if ti.Operation == IROpCall && ti.Call != nil {
					ext := ti.Call.ExternalFunction()
					if isXDPContextRedirect(ext, path) {
						redirCall = ti
						isDev = true
						break
					}
					if isSKContextRedirect(ext, path) {
						redirCall = ti
						isMsg = ext.Signature.Recv() != nil && isContextType(ext.Signature.Recv().Type(), path, "SocketMessage")
						break
					}
				}
			}
			if redirCall == nil || len(redirCall.Call.Args) < 2 {
				continue
			}
			targetValID := redirCall.Call.Args[1]
			g, keyID, lookupOmitted := p.matchRedirectLookupIR(fn, targetValID, ifInst.Args[0], isDev)
			if g == nil || keyID == NoValue {
				continue
			}
			plan := redirectFusionPlan{
				Global:    g,
				Key:       keyID,
				IsDev:     isDev,
				IsMsg:     isMsg,
				RedirCall: redirCall,
			}
			if isDev {
				// Extract fallback Verdict from falseBlk's return instruction.
				if len(falseBlk.Instructions) == 0 {
					continue
				}
				fTerm := falseBlk.Instructions[len(falseBlk.Instructions)-1]
				if fTerm.Operation != IROpReturn || len(fTerm.Args) != 1 {
					continue
				}
				if !validMapRedirectFallbackIR(fn, fTerm.Args[0]) {
					if fn.Source != nil && fn.Source.Fset != nil {
						return sourceError(fn.Source.Fset, fTerm.Position, "Redirect fallback must be one of Aborted, Drop, Pass, or Tx")
					}
					return FormatError("Redirect fallback must be one of Aborted, Drop, Pass, or Tx")
				}
				plan.Fallback = fTerm.Args[0]
			} else {
				plan.Ingress = redirCall.Call.Args[2]
				if len(falseBlk.Instructions) == 1 && falseBlk.Instructions[0].Operation == IROpReturn && len(falseBlk.Instructions[0].Args) == 1 {
					if c, ok := constantInt64IR(fn, falseBlk.Instructions[0].Args[0]); ok && c == verdictDrop {
						plan.FalseDrop = true
					}
				}
			}
			p.RedirectFusions[ifInst] = plan
			p.OperationsIR[ifInst] = g
			p.OmittedIR[redirCall] = true
			if len(trueBlk.Instructions) > 0 {
				if tRet := trueBlk.Instructions[len(trueBlk.Instructions)-1]; tRet.Operation == IROpReturn && len(tRet.Args) == 1 && tRet.Args[0] == redirCall.ID {
					p.OmittedIR[tRet] = true
				}
			}
			for _, oi := range lookupOmitted {
				p.OmittedIR[oi] = true
			}
		}
	}
	return nil
}

func (p *persistentPlanner) matchRedirectLookupIR(fn *FunctionIR, valID, condID ValueID, isDev bool) (*GlobalIR, ValueID, []*InstructionIR) {
	v := fn.Value(valID)
	if v == nil || v.Def == nil {
		return nil, NoValue, nil
	}
	var ifaceOmitted []*InstructionIR
	if v.Def.Operation == IROpMakeInterface && len(v.Def.Args) == 1 {
		ifaceOmitted = append(ifaceOmitted, v.Def)
		v = fn.Value(v.Def.Args[0])
		if v == nil || v.Def == nil {
			return nil, NoValue, nil
		}
	}
	wantArrayKind := ebpf.SockMap
	wantMapKind := ebpf.SockHash
	if isDev {
		wantArrayKind = ebpf.DevMap
		wantMapKind = ebpf.DevMapHash
	}
	// Map form: v = Extract(Lookup(g, key), 0), cond = Extract(Lookup(g, key), 1).
	if v.Def.Operation == IROpExtract && v.Def.FieldIdx == 0 && len(v.Def.Args) == 1 {
		lkVal := fn.Value(v.Def.Args[0])
		if lkVal != nil && lkVal.Def != nil && lkVal.Def.Operation == IROpLookup && lkVal.Def.CommaOk && len(lkVal.Def.Args) >= 2 {
			g := p.GlobalForValueIR(fn, lkVal.Def.Args[0])
			if g != nil && g.NativeMapKind == wantMapKind {
				cv := fn.Value(condID)
				if cv != nil && cv.Def != nil && cv.Def.Operation == IROpExtract && cv.Def.FieldIdx == 1 && len(cv.Def.Args) == 1 && cv.Def.Args[0] == lkVal.ID {
					ifaceOmitted = append(ifaceOmitted, v.Def, lkVal.Def, cv.Def)
					if mv := fn.Value(lkVal.Def.Args[0]); mv != nil && mv.Def != nil && mv.Def.Operation == IROpUnOp && mv.Def.Token == token.MUL {
						ifaceOmitted = append(ifaceOmitted, mv.Def)
					}
					return g, lkVal.Def.Args[1], ifaceOmitted
				}
			}
		}
	}
	// Array form: v = *(&g[key]), or copied through a local alloc for structs like net.Interface.
	if v.Def.Operation == IROpUnOp && v.Def.Token == token.MUL && len(v.Def.Args) == 1 {
		extraOmitted := ifaceOmitted
		addrVal := fn.Value(v.Def.Args[0])
		// Unwrap local copy alloc: alloc = new T; *alloc = *(&g[key]); v = *alloc.
		if addrVal != nil && addrVal.Def != nil && addrVal.Def.Operation == IROpAlloc {
			for _, u := range addrVal.Users {
				if u.Operation == IROpStore && len(u.Args) == 2 && u.Args[0] == addrVal.ID {
					if srcVal := fn.Value(u.Args[1]); srcVal != nil && srcVal.Def != nil && srcVal.Def.Operation == IROpUnOp && srcVal.Def.Token == token.MUL && len(srcVal.Def.Args) == 1 {
						extraOmitted = append(extraOmitted, addrVal.Def, u, srcVal.Def)
						addrVal = fn.Value(srcVal.Def.Args[0])
						break
					}
				}
			}
		}
		if addrVal != nil && addrVal.Def != nil && addrVal.Def.Operation == IROpIndexAddr && len(addrVal.Def.Args) == 2 {
			g := p.GlobalForValueIR(fn, addrVal.Def.Args[0])
			if g == nil {
				g = globalIRFromValue(fn, addrVal.Def.Args[0], make(map[ValueID]bool))
			}
			if g != nil && g.NativeMapKind == wantArrayKind {
				cv := fn.Value(condID)
				if cv != nil && cv.Def != nil && cv.Def.Operation == IROpBinOp && cv.Def.Token == token.NEQ && len(cv.Def.Args) == 2 {
					omitted := append([]*InstructionIR{v.Def, addrVal.Def, cv.Def}, extraOmitted...)
					if isDev {
						// dev.Index != 0
						if fv := fn.Value(cv.Def.Args[0]); fv != nil && fv.Def != nil && (fv.Def.Operation == IROpField || fv.Def.Operation == IROpUnOp) {
							omitted = append(omitted, fv.Def)
							if fv.Def.Operation == IROpUnOp && len(fv.Def.Args) == 1 {
								if fav := fn.Value(fv.Def.Args[0]); fav != nil && fav.Def != nil && fav.Def.Operation == IROpFieldAddr {
									omitted = append(omitted, fav.Def)
								}
							}
						}
					}
					return g, addrVal.Def.Args[1], omitted
				}
			}
		}
	}
	return nil, NoValue, nil
}

func UniqueCanonicalMapName(typeID string) string {
	var b strings.Builder
	for i := 0; i < len(typeID); i++ {
		c := typeID[i]
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' {
			b.WriteByte(c)
		}
	}
	clean := b.String()
	if clean == "" || len(".unique."+clean) > 15 {
		h := fnv.New32a()
		_, _ = h.Write([]byte(typeID))
		return fmt.Sprintf(".unique.%07x", h.Sum32()&0x0fffffff)
	}
	return ".unique." + clean
}

// NewUniqueCanonicalMapDescriptor builds a non-evicting BPF_MAP_TYPE_HASH
// descriptor (max_entries = 1024, never LRU) for dynamic unique.Make[T] values.
func NewUniqueCanonicalMapDescriptor(typeID string, elemType types.Type, keySize, valueSize int, sizes types.Sizes) (mapResource, *ebpf.MapSpec, error) {
	if keySize <= 0 || valueSize <= 0 {
		return mapResource{}, nil, FormatError("unique canonical map %q requires positive key (%d) and value (%d) sizes", typeID, keySize, valueSize)
	}
	name := UniqueCanonicalMapName(typeID)
	res := mapResource{
		Name:            name,
		Kind:            ebpf.Hash,
		Sizes:           sizes,
		KeyType:         elemType,
		ValueType:       elemType,
		KeySize:         keySize,
		ValueSize:       valueSize,
		MaxEntries:      uniqueCanonMapMaxEntries,
		CompilerManaged: true,
		OmitBTFKey:      true,
		OmitBTFValue:    true,
	}
	spec := &ebpf.MapSpec{
		Name:       name,
		Type:       ebpf.Hash,
		KeySize:    uint32(keySize),
		ValueSize:  uint32(valueSize),
		MaxEntries: uniqueCanonMapMaxEntries,
	}
	return res, spec, nil
}

// RegisterUniqueCanonicalMap idempotently registers a non-evicting
// .unique.<typeID> BPF_MAP_TYPE_HASH map in resources and specs.
func RegisterUniqueCanonicalMap(resources map[string]mapResource, specs map[string]*ebpf.MapSpec, typeID string, elemType types.Type, keySize, valueSize int, sizes types.Sizes) (string, error) {
	res, spec, err := NewUniqueCanonicalMapDescriptor(typeID, elemType, keySize, valueSize, sizes)
	if err != nil {
		return "", err
	}
	if existing, ok := specs[res.Name]; ok {
		if existing.Type != ebpf.Hash || existing.KeySize != spec.KeySize || existing.ValueSize != spec.ValueSize {
			return "", FormatError("unique canonical map name %q conflicts with an existing map", res.Name)
		}
		return res.Name, nil
	}
	resources[res.Name] = res
	specs[res.Name] = spec
	return res.Name, nil
}

// NewSlogRingBufMapDescriptor builds the compiler-managed .ruraq.slog
// BPF_MAP_TYPE_RINGBUF sink descriptor.
func NewSlogRingBufMapDescriptor(sizeBytes uint32) (mapResource, *ebpf.MapSpec) {
	if sizeBytes == 0 {
		sizeBytes = slogRingBufDefaultBytes
	}
	res := mapResource{
		Name:            slogRingBufMapName,
		Kind:            ebpf.RingBuf,
		MaxEntries:      sizeBytes,
		CompilerManaged: true,
		OmitBTFKey:      true,
		OmitBTFValue:    true,
	}
	spec := &ebpf.MapSpec{
		Name:       slogRingBufMapName,
		Type:       ebpf.RingBuf,
		MaxEntries: sizeBytes,
	}
	return res, spec
}

// RegisterSlogRingBufMap idempotently registers the .ruraq.slog ringbuf sink
// map in resources and specs.
func RegisterSlogRingBufMap(resources map[string]mapResource, specs map[string]*ebpf.MapSpec, sizeBytes uint32) error {
	res, spec := NewSlogRingBufMapDescriptor(sizeBytes)
	if existing, ok := specs[res.Name]; ok {
		if existing.Type != ebpf.RingBuf {
			return FormatError("slog transport map name %q conflicts with a declared map", res.Name)
		}
		return nil
	}
	resources[res.Name] = res
	specs[res.Name] = spec
	return nil
}

// Exported map planning API for root package internal.
type (
	MapResource          = mapResource
	MapKindContract      = mapKindContract
	MapOperationContract = mapOperationContract
	StackPushPlan        = stackPushPlan
	StackPopPeekPlan     = stackPopPeekPlan
	RedirectFusionPlan   = redirectFusionPlan
)

const (
	MapOpLookup                 = mapOpLookup
	MapOpUpdate                 = mapOpUpdate
	MapOpDelete                 = mapOpDelete
	MapOpPush                   = mapOpPush
	MapOpPop                    = mapOpPop
	MapOpPeek                   = mapOpPeek
	MapOpBloomInsert            = mapOpBloomInsert
	MapOpBloomContains          = mapOpBloomContains
	MapOpPerfOutput             = mapOpPerfOutput
	MapOpStackCapture           = mapOpStackCapture
	MapOpSockRedirectSKB        = mapOpSockRedirectSKB
	MapOpSockRedirectMsg        = mapOpSockRedirectMsg
	MapOpRedirect               = mapOpRedirect
	MapOpTaskStorageLookup      = mapOpTaskStorageLookup
	MapOpTaskStorageLoadOrStore = mapOpTaskStorageLoadOrStore
	MapOpTaskStorageDelete      = mapOpTaskStorageDelete
	MapOpAllocPages             = mapOpAllocPages
	MapOpFreePages              = mapOpFreePages
	BPFFlagCurrentCPU           = bpfFlagCurrentCPU
	BPFFlagNoPrealloc           = bpfFlagNoPrealloc
	BPFFlagMMapable             = bpfFlagMMapable
)

func PlanResourcesIR(module *ModuleIR, sources sourcePackageMap, path string) (*persistentResourcePlan, error) {
	return planResourcesIR(module, sources, path)
}

func ResolveMapOperationIR(function *ExternalFunc, packagePath string) (mapOperationContract, bool) {
	return resolveMapOperationIR(function, packagePath)
}

func ResolveMapKind(named *types.Named, packagePath string) (mapKindContract, bool) {
	return resolveMapKind(named, packagePath)
}

func MapOperationFunctionIR(call *CallCommonIR) *ExternalFunc {
	return mapOperationFunctionIR(call)
}

func MapResourceType(t types.Type, path string) (mapKindContract, bool) {
	return mapResourceType(t, path)
}

func MapResourceTypeForGlobal(global *GlobalIR, path string) (mapKindContract, bool) {
	return mapResourceTypeForGlobal(global, path)
}

func NativeResourceType(t types.Type, path string) bool { return nativeResourceType(t, path) }

func IsMapDescriptorIR(global *GlobalIR, packagePath string) bool {
	return isMapDescriptorIR(global, packagePath)
}

func IsMapDescriptorObject(object *types.Var, pkg *sourcePackage, packagePath string) bool {
	return isMapDescriptorObject(object, pkg, packagePath)
}

func IsProgramArrayType(t types.Type, packagePath string) bool {
	return isProgramArrayType(t, packagePath)
}

func IsNetInterfaceType(t types.Type) bool { return isNetInterfaceType(t) }

// IsNetConnType reports whether t is net.Conn.
func IsNetConnType(t types.Type) bool { return isNetConnType(t) }

func MapParameterType(typ types.Type) bool { return mapParameterType(typ) }

func IsNilableValueIR(function *FunctionIR, id ValueID) bool {
	return isNilableValueIR(function, id)
}

func ResourceGlobalFromValueIR(function *FunctionIR, id ValueID, seen map[ValueID]bool) *GlobalIR {
	return resourceGlobalFromValueIR(function, id, seen)
}

func SupportedProgramArraySignature(sig *types.Signature, packagePath string) bool {
	return supportedProgramArraySignature(sig, packagePath)
}

func ProgramArrayElementIR(fn *FunctionIR, id ValueID, packagePath string) (*GlobalIR, ValueID, bool) {
	return programArrayElementIR(fn, id, packagePath)
}

func ProgramArrayInvocationIR(call *InstructionIR, packagePath string) (*GlobalIR, ValueID, *types.Signature, bool) {
	return programArrayInvocationIR(call, packagePath)
}

func ProgramArrayNonNilGuardIR(operation *InstructionIR, packagePath string) bool {
	return programArrayNonNilGuardIR(operation, packagePath)
}

func ValidMapRedirectFallbackIR(fn *FunctionIR, id ValueID) bool {
	return validMapRedirectFallbackIR(fn, id)
}

func AnnotateGlobalMapDescriptorsIR(module *ModuleIR, sources sourcePackageMap, packagePath string) error {
	return annotateGlobalMapDescriptorsIR(module, sources, packagePath)
}

func FuseCanonicalLPMLoopsIR(module *ModuleIR, path string) { fuseCanonicalLPMLoopsIR(module, path) }

// PopulateMapFacts populates dense MapGlobals and MapOps on plan.Facts when plan.Facts != nil.
func PopulateMapFacts(plan *FunctionPlan, persistent *persistentResourcePlan, resources map[string]mapResource, pkgPath string) {
	if plan == nil || plan.Facts == nil || plan.Function == nil {
		return
	}
	fn := plan.Function
	facts := plan.Facts
	if maxID := int(fn.MaxValueID()) + 1; len(facts.MapGlobals) < maxID {
		grown := make([]*GlobalIR, maxID)
		copy(grown, facts.MapGlobals)
		facts.MapGlobals = grown
	}
	if facts.MapOps == nil {
		facts.MapOps = make(map[*InstructionIR]*mir.MapOpPlan)
	}
	for _, v := range fn.Values {
		if v == nil || v.ID == NoValue {
			continue
		}
		var g *GlobalIR
		if persistent != nil {
			g = PersistentGlobalForValueIR(persistent, fn, v.ID)
		}
		if g == nil {
			g = resourceGlobalFromValueIR(fn, v.ID, nil)
		}
		if g != nil && isMapDescriptorIR(g, pkgPath) {
			facts.MapGlobals[v.ID] = g
		}
	}
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			var g *GlobalIR
			if persistent != nil {
				g = PersistentGlobalForInstructionIR(persistent, inst)
			}
			var contract mapOperationContract
			if inst.Operation == IROpCall && inst.Call != nil {
				if c, ok := resolveMapOperationIR(mapOperationFunctionIR(inst.Call), pkgPath); ok {
					contract = c
					if g == nil && len(inst.Call.Args) != 0 && int(inst.Call.Args[0]) < len(facts.MapGlobals) {
						g = facts.MapGlobals[inst.Call.Args[0]]
					}
				}
			}
			if g == nil && contract.Op == mapOpNone {
				continue
			}
			var resPtr *mapResource
			if g != nil && resources != nil {
				if r, ok := resources[g.Name]; ok {
					resCopy := r
					resPtr = &resCopy
				}
			}
			facts.MapOps[inst] = &mir.MapOpPlan{Resource: resPtr, Contract: contract, Global: g}
		}
	}
}

const bpfFlagSleepable uint32 = 0x10

type AtomicOperationName string

const (
	AtomicAdd            AtomicOperationName = "Add"
	AtomicAnd            AtomicOperationName = "And"
	AtomicOr             AtomicOperationName = "Or"
	AtomicCompareAndSwap AtomicOperationName = "CompareAndSwap"
	AtomicLoad           AtomicOperationName = "Load"
	AtomicStore          AtomicOperationName = "Store"
	AtomicSwap           AtomicOperationName = "Swap"
)

type AtomicOpSpec struct {
	WantArgs   int
	HasResult  bool
	BoolResult bool
	LocalALU   asm.ALUOp
	ReturnsOld bool
	SharedOp   asm.AtomicOp
}

var AtomicOpTable = map[AtomicOperationName]AtomicOpSpec{
	AtomicLoad:           {WantArgs: 0, HasResult: true},
	AtomicStore:          {WantArgs: 1, HasResult: false},
	AtomicAdd:            {WantArgs: 1, HasResult: true, LocalALU: asm.Add, SharedOp: asm.FetchAdd},
	AtomicAnd:            {WantArgs: 1, HasResult: true, LocalALU: asm.And, ReturnsOld: true, SharedOp: asm.FetchAnd},
	AtomicOr:             {WantArgs: 1, HasResult: true, LocalALU: asm.Or, ReturnsOld: true, SharedOp: asm.FetchOr},
	AtomicSwap:           {WantArgs: 1, HasResult: true, ReturnsOld: true, SharedOp: asm.Xchg},
	AtomicCompareAndSwap: {WantArgs: 2, HasResult: true, BoolResult: true},
}

var atomicFunctionTypes = map[string]struct{}{
	"Int32": {}, "Int64": {}, "Uint32": {}, "Uint64": {}, "Uintptr": {}, "Pointer": {},
}

type AtomicCallPlan struct {
	Operation    AtomicOperationName
	Address      ValueID
	AddressDelta int64
	StorageType  types.Type
	ValueType    types.Type
	Arguments    []ValueID
	Width        int
	Shared       bool
}

func PlanAtomicCallIR(call *InstructionIR, analysis *functionAnalysis) (AtomicCallPlan, error) {
	if call == nil || call.Call == nil || analysis == nil || analysis.IrFunction == nil {
		return AtomicCallPlan{}, FormatError("atomic operation has no call-site analysis")
	}
	callee := AtomicCallObject(call.Call)
	operation, ok := SyncAtomicOperationObject(callee)
	if !ok {
		return AtomicCallPlan{}, FormatError("call is not a recognized sync/atomic operation")
	}
	arguments := call.Call.Args
	if len(arguments) == 0 {
		return AtomicCallPlan{}, FormatError("sync/atomic.%s has no storage operand", operation)
	}
	address := analysis.IrFunction.Value(arguments[0])
	if address == nil {
		return AtomicCallPlan{}, FormatError("sync/atomic.%s storage operand is missing from IR", operation)
	}
	storageType, valueType, addressDelta, err := AtomicStorageIR(callee, address.Type, analysis.Sizes)
	if err != nil {
		return AtomicCallPlan{}, err
	}
	width := int(analysis.Sizes.Sizeof(storageType))
	if width != 4 && width != 8 {
		return AtomicCallPlan{}, FormatError("sync/atomic.%s supports only 32-bit and 64-bit scalar storage in the local subset", operation)
	}
	if !isInteger(storageType) && !(isBool(valueType) && types.Identical(storageType, types.Typ[types.Uint32])) {
		return AtomicCallPlan{}, FormatError("sync/atomic.%s requires integer storage or atomic.Bool local storage (storage %s, value %s)", operation, storageType, valueType)
	}
	if addressDelta < 0 || addressDelta > math.MaxInt16 || addressDelta+int64(width) > math.MaxInt16 {
		return AtomicCallPlan{}, FormatError("sync/atomic.%s storage offset is outside the BPF stack addressing range", operation)
	}
	pointer, ok := analysis.PointerAtIR(address, call)
	isArena := ok && pointer.Kind == pointerArena
	shared := analysis.HasGlobalPointerIR(address, call, addressDelta+int64(width)) || isArena
	if !shared && !analysis.HasStackPointerIR(address, call, addressDelta+int64(width)) {
		return AtomicCallPlan{}, FormatError("sync/atomic.%s requires a proven stack or package-global storage location", operation)
	}
	if !ok || (!isArena && !AtomicAddressAligned(pointer, storageType, analysis.Sizes)) {
		return AtomicCallPlan{}, FormatError("sync/atomic.%s requires a fixed, correctly aligned storage address", operation)
	}
	if shared && !isArena {
		if !isTypedSyncAtomicMethodObject(callee) {
			return AtomicCallPlan{}, FormatError("sync/atomic.%s shared package storage requires a sync/atomic typed value", operation)
		}
		location, found := analysis.Globals.Address(pointer.Global)
		if !found || location.Section == ".rodata" {
			return AtomicCallPlan{}, FormatError("sync/atomic.%s requires writable package-global storage", operation)
		}
	}
	signature, ok := callee.Type().(*types.Signature)
	if !ok {
		return AtomicCallPlan{}, FormatError("sync/atomic.%s has no checked function signature", operation)
	}
	if err := validateAtomicArgumentsIR(operation, analysis.IrFunction, arguments, valueType, signature.Results()); err != nil {
		return AtomicCallPlan{}, err
	}
	return AtomicCallPlan{
		Operation: operation, Address: address.ID, AddressDelta: addressDelta,
		StorageType: storageType, ValueType: valueType,
		Arguments: append([]ValueID(nil), arguments[1:]...), Width: width, Shared: shared,
	}, nil
}

func planAtomicCallIR(call *InstructionIR, analysis *functionAnalysis) (AtomicCallPlan, error) {
	return PlanAtomicCallIR(call, analysis)
}

func AtomicCallObject(call *CallCommonIR) *types.Func {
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

func atomicCallObject(call *CallCommonIR) *types.Func { return AtomicCallObject(call) }

func SyncAtomicOperationObject(object *types.Func) (AtomicOperationName, bool) {
	if object == nil || object.Pkg() == nil || object.Pkg().Path() != "sync/atomic" {
		return "", false
	}
	signature, ok := object.Type().(*types.Signature)
	if !ok {
		return "", false
	}
	if receiver := signature.Recv(); receiver != nil {
		typ := types.Unalias(receiver.Type())
		if pointer, ok := typ.(*types.Pointer); ok {
			typ = types.Unalias(pointer.Elem())
		}
		named, ok := typ.(*types.Named)
		if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync/atomic" || named.Obj().Name() == "Pointer" {
			return "", false
		}
		op := AtomicOperationName(object.Name())
		_, found := AtomicOpTable[op]
		return op, found
	}
	name := object.Name()
	for op := range AtomicOpTable {
		if len(name) >= len(op) && name[:len(op)] == string(op) {
			if _, ok := atomicFunctionTypes[name[len(op):]]; ok {
				return op, true
			}
		}
	}
	return "", false
}

func syncAtomicOperationObject(object *types.Func) (string, bool) {
	op, ok := SyncAtomicOperationObject(object)
	return string(op), ok
}

func isTypedSyncAtomicMethodObject(callee *types.Func) bool {
	if callee == nil {
		return false
	}
	signature, ok := callee.Type().(*types.Signature)
	if !ok || signature.Recv() == nil {
		return false
	}
	receiver := types.Unalias(signature.Recv().Type())
	if pointer, ok := receiver.(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	named, ok := receiver.(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync/atomic" {
		return false
	}
	switch named.Obj().Name() {
	case "Int32", "Int64", "Uint32", "Uint64", "Bool":
		return true
	}
	return false
}

func AtomicAddressAligned(pointer pointerFactIR, storageType types.Type, sizes types.Sizes) bool {
	if storageType == nil || sizes == nil || !pointer.Offset.IsExact() {
		return false
	}
	required := sizes.Alignof(storageType)
	return required > 0 && pointer.Alignment >= int(required)
}

func AtomicStorageIR(callee *types.Func, addressType types.Type, sizes types.Sizes) (storageType, valueType types.Type, delta int64, err error) {
	if callee == nil || addressType == nil || sizes == nil {
		return nil, nil, 0, FormatError("sync/atomic operation has no typed storage")
	}
	pointer, ok := types.Unalias(addressType).Underlying().(*types.Pointer)
	if !ok {
		return nil, nil, 0, FormatError("sync/atomic.%s requires a pointer to scalar storage", callee.Name())
	}
	element := types.Unalias(pointer.Elem())
	named, ok := element.(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync/atomic" {
		return element, element, 0, nil
	}
	switch named.Obj().Name() {
	case "Bool", "Int32", "Int64", "Uint32", "Uint64", "Uintptr":
	default:
		return nil, nil, 0, FormatError("sync/atomic.%s receiver %s is outside the scalar local subset", callee.Name(), named.Obj().Name())
	}
	structure, ok := named.Underlying().(*types.Struct)
	if !ok {
		return nil, nil, 0, FormatError("sync/atomic.%s receiver has no scalar representation", callee.Name())
	}
	fields := structFields(structure)
	for index, field := range fields {
		if field.Name() != "v" {
			continue
		}
		storageType = types.Unalias(field.Type())
		delta = sizes.Offsetsof(fields)[index]
		valueType = storageType
		if named.Obj().Name() == "Bool" {
			valueType = types.Typ[types.Bool]
		}
		return storageType, valueType, delta, nil
	}
	return nil, nil, 0, FormatError("sync/atomic.%s receiver has no recognized value field", callee.Name())
}

func validateAtomicArgumentsIR(operation AtomicOperationName, function *FunctionIR, arguments []ValueID, valueType types.Type, results *types.Tuple) error {
	spec, ok := AtomicOpTable[operation]
	if !ok {
		return FormatError("sync/atomic.%s has no local scalar lowering", operation)
	}
	if len(arguments)-1 != spec.WantArgs {
		return FormatError("sync/atomic.%s has %d value operands; local lowering requires %d", operation, len(arguments)-1, spec.WantArgs)
	}
	for index, argumentID := range arguments[1:] {
		argument := function.Value(argumentID)
		if argument == nil || !types.AssignableTo(argument.Type, valueType) {
			var actual types.Type
			if argument != nil {
				actual = argument.Type
			}
			return FormatError("sync/atomic.%s operand %d has type %s; want %s", operation, index+1, actual, valueType)
		}
	}
	if !spec.HasResult {
		if results != nil && results.Len() != 0 {
			return FormatError("sync/atomic.Store must not return a value")
		}
		return nil
	}
	if results == nil {
		return FormatError("sync/atomic.%s has no result signature", operation)
	}
	if results.Len() != 1 {
		return FormatError("sync/atomic.%s must return exactly one value", operation)
	}
	resultType := results.At(0).Type()
	if spec.BoolResult {
		if !isBool(resultType) {
			return FormatError("sync/atomic.CompareAndSwap result must be bool")
		}
		return nil
	}
	if !types.Identical(types.Unalias(resultType), types.Unalias(valueType)) {
		return FormatError("sync/atomic.%s result type %s does not match storage type %s", operation, resultType, valueType)
	}
	return nil
}

func isIntrinsicExternal(function *ExternalFunc, packagePath, name string) bool {
	if function == nil {
		return false
	}
	origin := function
	if function.Origin != nil {
		origin = function.Origin
	}
	return origin.Name == name && origin.PkgPath == packagePath
}

func isCanonicalFunctionIntrinsic(function *ExternalFunc, packagePath, name string) bool {
	if function == nil {
		return false
	}
	origin := function.Origin
	if origin == nil {
		origin = function
	}
	return origin.Name == name && origin.PkgPath == packagePath &&
		origin.Signature != nil && origin.Signature.Recv() == nil
}

func lookupKernelCallSpecByGoName(receiver, name string) (mir.KernelCallSpec, bool) {
	for _, spec := range mir.KernelCallSpecs() {
		if spec.GoReceiver == receiver && spec.GoName == name {
			return spec, true
		}
	}
	return mir.KernelCallSpec{}, false
}

func lookupKernelResourceContract(goTypeName string) (KernelResourceContract, bool) {
	return mir.LookupKernelResourceContract(goTypeName)
}

func lookupKernelOperationContract(symbol string) (KernelOperationContract, bool) {
	for _, spec := range mir.KernelCallSpecs() {
		if spec.BTFSymbol == symbol {
			return spec.Operation, true
		}
	}
	return KernelOperationContract{}, false
}

func resolveKernelResourceType(typ types.Type, packagePath string) (KernelResourceContract, bool) {
	if typ == nil {
		return KernelResourceContract{}, false
	}
	unaliased := types.Unalias(typ)
	if ptr, ok := unaliased.Underlying().(*types.Pointer); ok {
		unaliased = types.Unalias(ptr.Elem())
	}
	named, ok := unaliased.(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return KernelResourceContract{}, false
	}
	if named.Obj().Pkg().Path() == "net" && (named.Obj().Name() == "UDPConn" || named.Obj().Name() == "conn") {
		return lookupKernelResourceContract("KernelSocket")
	}
	if named.Obj().Pkg().Path() != packagePath {
		return KernelResourceContract{}, false
	}
	if named.Obj().Name() == "kernelSocket" {
		return lookupKernelResourceContract("KernelSocket")
	}
	return lookupKernelResourceContract(named.Obj().Name())
}

func validateKfuncExecutionContract(op KernelOperationContract, prog Contract, entryName string) error {
	policy := op.Execution
	if len(policy.AllowedKinds) != 0 {
		allowed := false
		for _, kind := range policy.AllowedKinds {
			if prog.Kind == kind {
				allowed = true
				break
			}
		}
		if !allowed {
			return diag.WrapCode(diag.CodeCapability, FormatError("%s: requires an admitted execution contract; reached from %s (%s)", op.Symbol, entryName, prog.Kind))
		}
	}
	if policy.RequireSleepable && prog.Kind != ebpf.Syscall && prog.Flags&bpfFlagSleepable == 0 {
		return diag.WrapCode(diag.CodeCapability, FormatError("%s: requires an admitted sleepable execution contract; reached from %s (%s)", op.Symbol, entryName, prog.Section))
	}
	if len(policy.AllowedHooks) != 0 {
		hookAllowed := false
		for _, allowed := range policy.AllowedHooks {
			if prog.AttachTo == allowed || prog.TargetName == allowed {
				hookAllowed = true
				break
			}
		}
		if !hookAllowed {
			return diag.WrapCode(diag.CodeCapability, FormatError("%s: hook %q is not in the admitted hook set (%s)", op.Symbol, prog.AttachTo, strings.Join(policy.AllowedHooks, ", ")))
		}
	}
	for _, forbidden := range policy.ForbiddenHooks {
		if prog.AttachTo == forbidden || prog.TargetName == forbidden {
			return diag.WrapCode(diag.CodeCapability, FormatError("%s: socket kfunc set is not permitted for LSM hook %s", op.Symbol, forbidden))
		}
	}
	return nil
}

func effectKernelCallIR(function *ExternalFunc, packagePath string) (mir.KernelCallSpec, bool) {
	if function == nil || function.PkgPath != packagePath || function.Signature == nil {
		return mir.KernelCallSpec{}, false
	}
	receiverName := ""
	if receiver := function.Signature.Recv(); receiver != nil {
		typ := types.Unalias(receiver.Type())
		if pointer, ok := typ.Underlying().(*types.Pointer); ok {
			typ = types.Unalias(pointer.Elem())
		}
		named, ok := typ.(*types.Named)
		if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != packagePath {
			return mir.KernelCallSpec{}, false
		}
		receiverName = named.Obj().Name()
	}
	name := function.Name
	if bracket := strings.IndexByte(name, '['); bracket >= 0 {
		name = name[:bracket]
	}
	return lookupKernelCallSpecByGoName(receiverName, name)
}

func kernelOperationForExternal(function *ExternalFunc, packagePath string) (KernelOperation, bool) {
	if function == nil || function.Signature == nil || function.PkgPath != packagePath ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 {
		return KernelOperation{}, false
	}
	result := function.Signature.Results().At(0).Type()
	receiver := function.Signature.Recv()
	switch {
	case function.Name == "CurrentTask" && receiver == nil && taskProjection.Identifies(result, packagePath):
		return KernelOperation{Result: &taskProjection, Trusted: true}, true
	case function.Name == "Registers" && receiver != nil && taskProjection.Identifies(receiver.Type(), packagePath) &&
		registersProjection.Identifies(result, packagePath):
		return KernelOperation{Receiver: &taskProjection, Result: &registersProjection, Trusted: true}, true
	case function.Name == "Registers" && receiver != nil &&
		(isContextType(receiver.Type(), packagePath, "Probe") || isContextType(receiver.Type(), packagePath, "RetProbe")) &&
		registersProjection.Identifies(result, packagePath):
		return KernelOperation{Result: &registersProjection, Trusted: true, ContextReceiver: true}, true
	default:
		return KernelOperation{}, false
	}
}

func resolveTaskIdentityCallIR(function *ExternalFunc) (struct{ name string }, bool) {
	if function == nil || function.Signature == nil || function.Signature.Recv() != nil ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 ||
		!types.Identical(types.Unalias(function.Signature.Results().At(0).Type()), types.Typ[types.Int]) {
		return struct{ name string }{}, false
	}
	sym := function.PkgPath + "." + function.Name
	if op, ok := mir.LookupOpSpec(sym); ok && (op.Helper == asm.FnGetCurrentPidTgid || op.Helper == asm.FnGetCurrentUidGid) {
		name := sym
		if function.PkgPath == "golang.org/x/sys/unix" {
			name = "unix." + function.Name
		}
		return struct{ name string }{name: name}, true
	}
	return struct{ name string }{}, false
}

func TaskIdentityAdmittedInContract(contract Contract) bool {
	switch contract.Kind {
	case ebpf.XDP, ebpf.SchedCLS, ebpf.SchedACT, ebpf.Netfilter, ebpf.FlowDissector,
		ebpf.SkLookup, ebpf.LircMode2, ebpf.SocketFilter, ebpf.SkSKB, ebpf.SkReuseport,
		ebpf.SockOps, ebpf.LWTIn, ebpf.LWTOut, ebpf.LWTXmit, ebpf.LWTSeg6Local:
		return false
	default:
		return true
	}
}

// TaskIdentityAdmittedForTarget reports whether os.Getpid/unix.Gettid are
// admitted for contract under target. Targets with HasUniversalPidTgid admit
// task identity helpers in every program type.
func TaskIdentityAdmittedForTarget(contract Contract, target *isa.Target) bool {
	if target != nil && target.HasUniversalPidTgid {
		return true
	}
	return TaskIdentityAdmittedInContract(contract)
}

// IsNullableBTFParamName reports whether a kernel BTF parameter name carries
// the __nullable suffix requiring a nil guard before dereference.
func IsNullableBTFParamName(name string) bool {
	return strings.HasSuffix(name, "__nullable")
}

func taskIdentityAdmittedInContract(contract Contract) bool {
	return TaskIdentityAdmittedInContract(contract)
}

func isEmbeddedContextMixin(typ types.Type, packagePath string) bool {
	return isContextType(typ, packagePath, "Probe")
}

func lowerFirst(name string) string {
	if name == "" {
		return name
	}
	return strings.ToLower(name[:1]) + name[1:]
}

func uapiContextMatchesProgram(context, fieldPath string) bool {
	root, _, ok := strings.Cut(fieldPath, ".")
	if !ok || context == "" {
		return false
	}
	for _, spec := range mir.ContractSpecs() {
		if spec.ContextName == context && spec.ContextBTF != "" && spec.ContextBTF == root {
			return true
		}
	}
	return false
}

func taggedUAPIContextFieldPath(function *ExternalFunc, packagePath string) (string, bool) {
	if function == nil || function.Signature == nil || function.Signature.Recv() == nil ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 {
		return "", false
	}
	receiver := types.Unalias(function.Signature.Recv().Type())
	if pointer, ok := receiver.Underlying().(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	named, ok := receiver.(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != packagePath {
		return "", false
	}
	structure, ok := named.Underlying().(*types.Struct)
	if !ok {
		return "", false
	}
	fieldName := lowerFirst(function.Name)
	for index := 0; index < structure.NumFields(); index++ {
		field := structure.Field(index)
		if field.Name() != fieldName && !(function.Name == "Type" && field.Name() == "socketType") {
			continue
		}
		path, ok := reflect.StructTag(structure.Tag(index)).Lookup("btf")
		if !ok {
			return "", false
		}
		if _, _, _, ok := obj.UAPIContextFieldLayout(path); !ok {
			return "", false
		}
		return path, true
	}
	return "", false
}

func contractContextReadKnown(contract Contract, function *ExternalFunc, packagePath string) bool {
	if path, ok := taggedUAPIContextFieldPath(function, packagePath); ok &&
		uapiContextMatchesProgram(contract.Context, path) {
		return true
	}
	for _, field := range contract.ContextFields {
		if function.Name == field.Method &&
			(isContextType(function.Signature.Recv().Type(), packagePath, contract.Context) ||
				isEmbeddedContextMixin(function.Signature.Recv().Type(), packagePath)) {
			return true
		}
	}
	return false
}

func contextFieldReadIntrinsic(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.PkgPath != packagePath ||
		function.Signature == nil || function.Signature.Recv() == nil {
		return false
	}
	for _, spec := range mir.ContractSpecs() {
		if contractContextReadKnown(Contract{Context: spec.ContextName, ContextFields: spec.Fields}, function, packagePath) {
			return true
		}
	}
	return false
}

func isCommMethod(fn *ExternalFunc, path string) bool {
	if fn == nil || fn.Signature.Recv() == nil || fn.PkgPath != path {
		return false
	}
	recv := types.Unalias(fn.Signature.Recv().Type())
	if fn.Name == "Bytes" {
		return isContextType(recv, path, "Comm")
	}
	named, ok := recv.(*types.Named)
	return fn.Name == "String" && ok && named.Obj().Name() == "Comm" && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == path
}

func isCommType(typ types.Type) bool {
	arr, ok := types.Unalias(typ).(*types.Array)
	if !ok || arr.Len() != 16 {
		return false
	}
	basic, ok := types.Unalias(arr.Elem()).(*types.Basic)
	return ok && basic.Kind() == types.Uint8
}

func isCurrentCommIntrinsic(function *ExternalFunc, packagePath string) bool {
	return function != nil && function.PkgPath == packagePath && function.Signature != nil &&
		function.Name == "Comm" && function.Signature.Recv() != nil && function.Signature.Params().Len() == 0 &&
		function.Signature.Results().Len() == 2 && taskProjection.Identifies(function.Signature.Recv().Type(), packagePath) &&
		isCommType(function.Signature.Results().At(0).Type()) && isErrorType(function.Signature.Results().At(1).Type())
}

func isPacketData(fn *ExternalFunc, path string) bool {
	if fn == nil || fn.Name != "Bytes" || fn.Signature.Recv() == nil || fn.PkgPath != path {
		return false
	}
	return mir.PacketRegion(fn.Signature.Recv().Type(), path) != RegionUnknown
}

func isFieldExistsIntrinsic(function *ExternalFunc, packagePath string) bool {
	if function == nil {
		return false
	}
	origin := function.Origin
	if origin == nil {
		origin = function
	}
	return origin.Name == "FieldExists" && origin.PkgPath == packagePath &&
		function.Signature != nil && function.Signature.Recv() == nil && function.Signature.Params().Len() == 1 &&
		function.Signature.Results().Len() == 1 && isBool(function.Signature.Results().At(0).Type()) && len(function.TypeArgs) == 1
}

func isTypeMatchesIntrinsic(function *ExternalFunc, packagePath string) bool {
	if function == nil {
		return false
	}
	origin := function.Origin
	if origin == nil {
		origin = function
	}
	return origin.Name == "TypeMatches" && origin.PkgPath == packagePath &&
		function.Signature != nil && function.Signature.Recv() == nil && function.Signature.Params().Len() == 0 &&
		function.Signature.Results().Len() == 1 && isBool(function.Signature.Results().At(0).Type()) && len(function.TypeArgs) == 1
}

func isScalarHelperIntrinsic(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.Signature == nil || function.Signature.Recv() != nil || function.PkgPath != packagePath {
		return false
	}
	if function.Name == "TAITime" && function.Signature.Recv() == nil && function.Signature.Params().Len() == 0 && function.Signature.Results().Len() == 1 {
		if named, ok := types.Unalias(function.Signature.Results().At(0).Type()).(*types.Named); ok && named.Obj() != nil &&
			named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "time" && named.Obj().Name() == "Duration" {
			return true
		}
	}
	if function.Name == "FuncArgCount" && function.Signature.Recv() != nil && function.Signature.Params().Len() == 0 && function.Signature.Results().Len() == 1 {
		if isContextType(function.Signature.Recv().Type(), packagePath, "Tracing") &&
			types.Identical(types.Unalias(function.Signature.Results().At(0).Type()), types.Typ[types.Uint32]) {
			return true
		}
	}
	descriptor, ok := lookupKernelCallSpecByGoName("", function.Name)
	if !ok || descriptor.Kind != mir.KernelCallHelper || descriptor.ResultKind == types.Invalid ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 {
		return false
	}
	resultType := types.Unalias(function.Signature.Results().At(0).Type())
	return types.Identical(resultType, types.Typ[descriptor.ResultKind])
}

func isSyncMutex(function *ExternalFunc) bool {
	if function == nil || function.PkgPath != "sync" || function.Signature == nil || function.Signature.Recv() == nil ||
		function.Name != "Lock" && function.Name != "Unlock" {
		return false
	}
	receiver := types.Unalias(function.Signature.Recv().Type())
	if pointer, ok := receiver.(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	return isSyncMutexType(receiver)
}

func isReadAtSignature(sig *types.Signature) bool {
	if sig == nil || sig.Params().Len() != 2 || sig.Results().Len() != 2 {
		return false
	}
	buf, ok := types.Unalias(sig.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buf.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(sig.Params().At(1).Type()), types.Typ[types.Int64]) &&
		types.Identical(types.Unalias(sig.Results().At(0).Type()), types.Typ[types.Int]) &&
		isErrorType(sig.Results().At(1).Type())
}

func isXDPReadAtExternal(fn *ExternalFunc, path string) bool {
	return fn != nil && fn.PkgPath == path && fn.Name == "ReadAt" && fn.Signature != nil &&
		fn.Signature.Recv() != nil && isContextType(fn.Signature.Recv().Type(), path, "XDP") &&
		isReadAtSignature(fn.Signature)
}

func isBinaryParametersFileExternal(fn *ExternalFunc, path string) bool {
	if fn == nil || fn.Signature == nil || fn.Signature.Recv() == nil || fn.PkgPath != path ||
		fn.Object == nil || fn.Object.Pkg() == nil || fn.Object.Name() != "File" {
		return false
	}
	recv, ok := types.Unalias(fn.Signature.Recv().Type()).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(recv.Elem()).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() == fn.Object.Pkg() &&
		named.Obj().Name() == "BinaryParameters" && fn.Signature.Params().Len() == 0 &&
		fn.Signature.Results().Len() == 1 && isIOReaderAtType(fn.Signature.Results().At(0).Type()) &&
		fn.Object.Pkg().Scope().Lookup("kernelFile") != nil
}

func isFileReaderIntrinsic(fn *ExternalFunc, path string) bool {
	if isBinaryParametersFileExternal(fn, path) || isXDPReadAtExternal(fn, path) {
		return true
	}
	return fn != nil && fn.Name == "ReadAt" && fn.PkgPath == path && fn.Signature != nil &&
		fn.Signature.Recv() != nil && isKernelFilePointerType(fn.Signature.Recv().Type(), path) &&
		isReadAtSignature(fn.Signature)
}

func isXDPAdjustIntrinsic(fn *ExternalFunc, path string) bool {
	if fn == nil || fn.PkgPath != path || fn.Signature == nil || fn.Signature.Recv() == nil {
		return false
	}
	call, ok := effectKernelCallIR(fn, path)
	return ok && call.Kind == mir.KernelCallHelper && call.Flags&mir.CallInvalidatesPacket != 0
}

func isXDPContextRedirect(fn *ExternalFunc, path string) bool {
	return isIntrinsicExternal(fn, path, "Redirect") && fn.Signature != nil &&
		fn.Signature.Recv() != nil && isContextType(fn.Signature.Recv().Type(), path, "XDP") &&
		fn.Signature.Params().Len() == 1 && isNetInterfaceType(fn.Signature.Params().At(0).Type()) &&
		fn.Signature.Results().Len() == 1 && isRURAQType(fn.Signature.Results().At(0).Type(), path, "Verdict")
}

func isSKContextRedirect(fn *ExternalFunc, path string) bool {
	if !isIntrinsicExternal(fn, path, "Redirect") || fn.Signature == nil || fn.Signature.Recv() == nil {
		return false
	}
	recv := fn.Signature.Recv().Type()
	return (isContextType(recv, path, "SKSKB") || isContextType(recv, path, "SocketMessage")) &&
		fn.Signature.Params().Len() == 2 && isNetConnType(fn.Signature.Params().At(0).Type()) &&
		isBool(fn.Signature.Params().At(1).Type()) && fn.Signature.Results().Len() == 1 &&
		isRURAQType(fn.Signature.Results().At(0).Type(), path, "Verdict")
}

func isContextMethodIntrinsic(fn *ExternalFunc, path string) bool {
	if fn == nil || fn.PkgPath != path || fn.Signature == nil || fn.Signature.Recv() == nil {
		return false
	}
	sig, recv := fn.Signature, fn.Signature.Recv().Type()
	np, nr := sig.Params().Len(), sig.Results().Len()
	switch fn.Name {
	case "AddrPort":
		return np == 0 && nr == 1 && isNetipAddrPortType(sig.Results().At(0).Type()) &&
			(isContextType(recv, path, "SockAddr") || isContextType(recv, path, "sockAddr4") ||
				isContextType(recv, path, "sockAddr6") || isContextType(recv, path, "SocketLookup"))
	case "LocalPort":
		return np == 0 && nr == 1 && isContextType(recv, path, "SockOps") &&
			types.Identical(types.Unalias(sig.Results().At(0).Type()), types.Typ[types.Uint16])
	case "SetAddrPort":
		return np == 1 && nr == 1 && isContextType(recv, path, "SockAddr") &&
			isNetipAddrPortType(sig.Params().At(0).Type()) && isErrorType(sig.Results().At(0).Type())
	case "SetBytes":
		if np != 1 || nr != 1 || !isContextType(recv, path, "SockOpt") || !isErrorType(sig.Results().At(0).Type()) {
			return false
		}
		slice, ok := types.Unalias(sig.Params().At(0).Type()).Underlying().(*types.Slice)
		return ok && types.Identical(types.Unalias(slice.Elem()), types.Typ[types.Byte])
	case "SetRetVal":
		return np == 1 && nr == 1 && isContextType(recv, path, "SockOpt") &&
			isInteger(sig.Params().At(0).Type()) && isErrorType(sig.Results().At(0).Type())
	case "ReportCongestion":
		return np == 0 && nr == 0 && isContextType(recv, path, "CgroupSKB")
	case "BypassCap":
		return np == 0 && nr == 0 && isContextType(recv, path, "SockAddr")
	case "ReadAt":
		return isContextType(recv, path, "Netfilter") && isReadAtSignature(sig)
	case "Redirect":
		for _, spec := range mir.ContractSpecs() {
			if (spec.ProgType == ebpf.SchedCLS || spec.ProgType == ebpf.SchedACT) &&
				spec.ContextName != "" && isContextType(recv, path, spec.ContextName) {
				return true
			}
		}
		return isXDPContextRedirect(fn, path) || isSKContextRedirect(fn, path)
	case "Arg":
		return np == 1 && nr == 1 && isContextType(recv, path, "RawTracepoint") &&
			types.Identical(types.Unalias(sig.Params().At(0).Type()), types.Typ[types.Int]) &&
			types.Identical(types.Unalias(sig.Results().At(0).Type()), types.Typ[types.Uint64])
	case "SetFlow":
		return isContextType(recv, path, "FlowDissector")
	case "Cookie":
		return np == 0 && nr == 1 && types.Identical(types.Unalias(sig.Results().At(0).Type()), types.Typ[types.Uint64]) &&
			(isContextType(recv, path, "Probe") || isContextType(recv, path, "RetProbe") ||
				isContextType(recv, path, "Tracepoint") || isContextType(recv, path, "RawTracepoint") ||
				isContextType(recv, path, "PerfEvent"))
	case "FuncIP":
		return np == 0 && nr == 1 && types.Identical(types.Unalias(sig.Results().At(0).Type()), types.Typ[types.Uintptr]) &&
			(isContextType(recv, path, "Probe") || isContextType(recv, path, "RetProbe"))
	case "FuncArgCount":
		return np == 0 && nr == 1 && isContextType(recv, path, "Tracing") &&
			types.Identical(types.Unalias(sig.Results().At(0).Type()), types.Typ[types.Uint32])
	case "NetnsCookie":
		return np == 0 && nr == 1 && types.Identical(types.Unalias(sig.Results().At(0).Type()), types.Typ[types.Uint64]) &&
			(isContextType(recv, path, "SocketFilter") || isContextType(recv, path, "CgroupSKB") ||
				isContextType(recv, path, "TC") ||
				isContextType(recv, path, "Sock") || isContextType(recv, path, "SockAddr") ||
				isContextType(recv, path, "SockOps") || isContextType(recv, path, "SockOpt") ||
				isContextType(recv, path, "SocketMessage") || isContextType(recv, path, "SKSKB"))
	case "SockOpt", "SetSockOpt":
		if np != 3 || nr != 1 || !(isContextType(recv, path, "SockOps") || isContextType(recv, path, "SockOpt")) {
			return false
		}
		if !types.Identical(types.Unalias(sig.Params().At(0).Type()), types.Typ[types.Int32]) ||
			!types.Identical(types.Unalias(sig.Params().At(1).Type()), types.Typ[types.Int32]) ||
			!isErrorType(sig.Results().At(0).Type()) {
			return false
		}
		slice, ok := types.Unalias(sig.Params().At(2).Type()).Underlying().(*types.Slice)
		return ok && types.Identical(types.Unalias(slice.Elem()), types.Typ[types.Byte])
	}
	return false
}

func isExtendedIntrinsic(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.Signature == nil || function.PkgPath != packagePath {
		return false
	}
	sig := function.Signature
	np, nr := sig.Params().Len(), sig.Results().Len()
	if recv := sig.Recv(); recv != nil {
		rt := recv.Type()
		switch function.Name {
		case "FuncArg":
			return (isContextType(rt, packagePath, "Tracing") || isContextType(rt, packagePath, "RawTracepoint")) && np == 1 && nr == 2
		case "FuncRet":
			return isContextType(rt, packagePath, "Tracing") && np == 0 && nr == 2
		case "IsReturn", "SessionCookie":
			return (isContextType(rt, packagePath, "Probe") || isContextType(rt, packagePath, "RetProbe")) && np == 0 && nr == 1
		case "RXTimestamp":
			return isContextType(rt, packagePath, "XDP") && np == 0 && nr == 2
		case "RXHash", "RXVLANTag":
			return isContextType(rt, packagePath, "XDP") && np == 0 && nr == 3
		case "Pull":
			return isContextType(rt, packagePath, "XDP") && np == 1 && nr == 1
		case "Shrink":
			return isContextType(rt, packagePath, "XDP") && np == 2 && nr == 1
		case "MetadataBytes":
			return isContextType(rt, packagePath, "TC") && np == 0 && nr == 1
		case "SetUnixPath":
			return isContextType(rt, packagePath, "SockAddr") && np == 1 && nr == 1
		case "ReadUser":
			return isContextType(rt, packagePath, "Task") && np == 2 && nr == 1
		case "UnderCgroup", "Signal", "Schedule":
			return isContextType(rt, packagePath, "Task") && np == 1 && nr == 1
		case "Threads", "VMAs":
			return isContextType(rt, packagePath, "Task") && np == 0 && nr == 1
		case "Tasks", "Descendants":
			return isContextType(rt, packagePath, "Cgroup") && np == 0 && nr == 1
		case "Acquire", "Close":
			return isContextType(rt, packagePath, "Cgroup") && np == 0 && nr == 1
		case "Reserve":
			named, ok := types.Unalias(rt).(*types.Named)
			if !ok {
				if ptr, ok := types.Unalias(rt).(*types.Pointer); ok {
					named, ok = types.Unalias(ptr.Elem()).(*types.Named)
					if !ok {
						return false
					}
				} else {
					return false
				}
			}
			return named.Obj() != nil && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == "Arena" && np == 1 && nr == 1
		}
		return false
	}
	switch function.Name {
	case "TaskFromVPID", "CgroupFromID", "Bits":
		return np == 1 && nr == 1
	case "Tasks", "KmemCaches", "DMABufs":
		return np == 0 && nr == 1
	}
	return false
}

func IsCompilerIntrinsic(function *ExternalFunc, packagePath string) bool {
	_, kernelOperation := kernelOperationForExternal(function, packagePath)
	_, isMapOp := resolveMapOperationIR(function, packagePath)
	return isPacketData(function, packagePath) || isFieldExistsIntrinsic(function, packagePath) || isTypeMatchesIntrinsic(function, packagePath) ||
		isCommMethod(function, packagePath) || isScalarHelperIntrinsic(function, packagePath) ||
		isSyncMutex(function) || isCurrentCommIntrinsic(function, packagePath) ||
		isContextMethodIntrinsic(function, packagePath) ||
		isExtendedIntrinsic(function, packagePath) ||
		isCanonicalFunctionIntrinsic(function, packagePath, "ProbeReadKernel") ||
		isCanonicalFunctionIntrinsic(function, packagePath, "ProbeReadUser") ||
		isXDPAdjustIntrinsic(function, packagePath) ||
		isDynamicObjectIntrinsicIR(objectCalleeFromExternal(function), packagePath) ||
		isFileReaderIntrinsic(function, packagePath) || isMapOp ||
		kernelOperation || contextFieldReadIntrinsic(function, packagePath)
}

func isCompilerIntrinsic(function *ExternalFunc, packagePath string) bool {
	return IsCompilerIntrinsic(function, packagePath)
}

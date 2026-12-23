// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Static BPF maps
//
// Package-level ruraq resource values become ELF map definitions. Their Go types
// determine key and value layouts, while make capacities and resource kinds determine
// map metadata. The compiler specializes map operations and rejects dynamic resource
// identity or operations unsupported by the selected kernel map type.
//
// Persistent resources use native Go 1.27 maps, arrays, slices, and channels at
// package scope. Capacity comes exclusively from Go syntax (make(..., N) or [N]T),
// and the closed //ruraq:map directive allowlist {lru, percpu, queue, perf, bloom}
// selects kernel map variants where Go syntax alone is ambiguous:
//
//   - map[K]V / map[K]*V: BPF_MAP_TYPE_HASH (with optional //ruraq:map lru,percpu)
//   - [N]V: BPF_MAP_TYPE_ARRAY (with optional //ruraq:map percpu)
//   - chan<- T: BPF_MAP_TYPE_RINGBUF; chan T: BPF_MAP_TYPE_QUEUE or //ruraq:map perf
//   - make([]V, 0, N): BPF_MAP_TYPE_STACK (LIFO append/pop/peek idioms)
//   - make(map[netip.Prefix]V, N): BPF_MAP_TYPE_LPM_TRIE (canonical prefix-walk loop)
//   - //ruraq:map bloom + make(map[V]struct{}, N): BPF_MAP_TYPE_BLOOM_FILTER
//   - [N]net.Interface / map[uint32]net.Interface: BPF_MAP_TYPE_DEVMAP / DEVMAP_HASH
//   - [N]net.Conn / map[K]net.Conn: BPF_MAP_TYPE_SOCKMAP / SOCKHASH
//   - [N]func(*Ctx) Ret: BPF_MAP_TYPE_PROG_ARRAY
//   - [N]map[K]V / map[OK]map[K]V: BPF_MAP_TYPE_ARRAY_OF_MAPS / HASH_OF_MAPS
//   - make(map[*ruraq.Task]V): BPF_MAP_TYPE_TASK_STORAGE
//
// Irreducible kernel primitives remain explicit in package ruraq: [ruraq.CPUMap],
// [ruraq.XSKMap], and [ruraq.Arena].
//
// Implementation restriction: map iteration and len on persistent hash maps are not
// supported in BPF.
//
//	var seen = make(map[uint32]uint64, 64)
//
//	func count(key uint32) {
//		seen[key]++
//	}
package internal

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"hash/fnv"
	"net/netip"
	"sort"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
)

const bpfFlagNoPrealloc uint32 = 1 << 0
const bpfFlagMMapable uint32 = 1 << 10
const bpfFlagCurrentCPU int64 = 0xffffffff
const maxArenaPages uint64 = 1 << 16
const portableArenaPageSize uint64 = 64 << 10
const uniqueCanonMapMaxEntries uint32 = 1024
const slogRingBufMapName = ".ruraq.slog"
const slogRingBufDefaultBytes uint32 = 256 << 10

type mapOpKind uint8

const (
	mapOpNone mapOpKind = iota
	mapOpLookup
	mapOpUpdate
	mapOpDelete
	mapOpPerfOutput
	mapOpAllocPages
	mapOpFreePages
	mapOpRedirect
	mapOpPush
	mapOpPop
	mapOpPeek
	mapOpBloomInsert
	mapOpBloomContains
	mapOpStackCapture
	mapOpSockRedirectSKB
	mapOpSockRedirectMsg
	mapOpTaskStorageLookup
	mapOpTaskStorageLoadOrStore
	mapOpTaskStorageDelete
)

type mapKindContract struct {
	name           string
	kind           ebpf.MapType
	typeArgs       int
	capacityField  string
	defaultFlags   uint32
	fixedUint32Key bool
	keyless        bool
	omitBTFKey     bool
	omitBTFValue   bool
	omitMaxEntries bool
	allowKptr      bool
	allowDelete    bool
	noCapacity     bool
}

type mapOperationContract struct {
	kind              mapKindContract
	op                mapOpKind
	readsMap          bool
	writesMap         bool
	needsKeyScratch   bool
	needsValueScratch bool
	helper            asm.BuiltinFunc
}

var mapKindContracts = map[string]mapKindContract{
	"CPUMap": {
		name: "CPUMap", kind: ebpf.CPUMap, typeArgs: 0, capacityField: "MaxEntries",
		fixedUint32Key: true,
	},
	"XSKMap": {
		name: "XSKMap", kind: ebpf.XSKMap, typeArgs: 0, capacityField: "MaxEntries",
		fixedUint32Key: true,
	},
	"Arena": {
		name: "Arena", kind: ebpf.Arena, capacityField: "MaxPages",
		defaultFlags: bpfFlagMMapable, omitBTFKey: true, omitBTFValue: true,
	},
}

func nativeMapKindContract(kind ebpf.MapType) (mapKindContract, bool) {
	switch kind {
	case ebpf.Hash:
		return mapKindContract{name: "map", kind: ebpf.Hash, capacityField: "MaxEntries", allowKptr: true, allowDelete: true}, true
	case ebpf.PerCPUHash:
		return mapKindContract{name: "percpu map", kind: ebpf.PerCPUHash, capacityField: "MaxEntries", allowDelete: true}, true
	case ebpf.LRUHash:
		return mapKindContract{name: "lru map", kind: ebpf.LRUHash, capacityField: "MaxEntries", allowDelete: true}, true
	case ebpf.LRUCPUHash:
		return mapKindContract{name: "lru,percpu map", kind: ebpf.LRUCPUHash, capacityField: "MaxEntries", allowDelete: true}, true
	case ebpf.Array:
		return mapKindContract{name: "array", kind: ebpf.Array, fixedUint32Key: true, allowKptr: true, noCapacity: true}, true
	case ebpf.PerCPUArray:
		return mapKindContract{name: "percpu array", kind: ebpf.PerCPUArray, fixedUint32Key: true, noCapacity: true}, true
	case ebpf.RingBuf:
		return mapKindContract{name: "chan<-", kind: ebpf.RingBuf, capacityField: "Size", keyless: true, omitBTFKey: true, omitBTFValue: true}, true
	case ebpf.Queue:
		return mapKindContract{name: "chan", kind: ebpf.Queue, capacityField: "MaxEntries", keyless: true, omitBTFKey: true}, true
	case ebpf.Stack:
		return mapKindContract{name: "stack", kind: ebpf.Stack, capacityField: "MaxEntries", keyless: true, omitBTFKey: true}, true
	case ebpf.LPMTrie:
		return mapKindContract{name: "LPMTrie", kind: ebpf.LPMTrie, capacityField: "MaxEntries", defaultFlags: bpfFlagNoPrealloc, allowDelete: true}, true
	case ebpf.BloomFilter:
		return mapKindContract{name: "bloom", kind: ebpf.BloomFilter, capacityField: "MaxEntries", keyless: true, omitBTFKey: true}, true
	case ebpf.PerfEventArray:
		return mapKindContract{name: "perf", kind: ebpf.PerfEventArray, capacityField: "MaxEntries", fixedUint32Key: true}, true
	case ebpf.DevMap:
		return mapKindContract{name: "devmap", kind: ebpf.DevMap, fixedUint32Key: true, noCapacity: true}, true
	case ebpf.DevMapHash:
		return mapKindContract{name: "devmap hash", kind: ebpf.DevMapHash, capacityField: "MaxEntries", fixedUint32Key: true}, true
	case ebpf.SockMap:
		return mapKindContract{name: "sockmap", kind: ebpf.SockMap, fixedUint32Key: true, noCapacity: true}, true
	case ebpf.SockHash:
		return mapKindContract{name: "sockhash", kind: ebpf.SockHash, capacityField: "MaxEntries"}, true
	case ebpf.ProgramArray:
		return mapKindContract{name: "program array", kind: ebpf.ProgramArray, fixedUint32Key: true, noCapacity: true}, true
	case ebpf.ArrayOfMaps:
		return mapKindContract{name: "array of maps", kind: ebpf.ArrayOfMaps, fixedUint32Key: true, omitBTFValue: true, noCapacity: true}, true
	case ebpf.HashOfMaps:
		return mapKindContract{name: "map of maps", kind: ebpf.HashOfMaps, capacityField: "MaxEntries", omitBTFValue: true}, true
	case ebpf.TaskStorage:
		return mapKindContract{name: "task storage", kind: ebpf.TaskStorage, defaultFlags: bpfFlagNoPrealloc, omitMaxEntries: true, noCapacity: true}, true
	default:
		return mapKindContract{}, false
	}
}

func isEmptyStructType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	st, ok := types.Unalias(typ).Underlying().(*types.Struct)
	return ok && st.NumFields() == 0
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
	named, ok := types.Unalias(typ).(*types.Named)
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
	switch kindContract.name {
	case "CPUMap", "XSKMap":
		if name == "Redirect" {
			return mapOperationContract{kind: kindContract, op: mapOpRedirect, readsMap: true, helper: asm.FnRedirectMap}, true
		}
	case "Arena":
		switch name {
		case "Alloc", "AllocPages":
			return mapOperationContract{kind: kindContract, op: mapOpAllocPages, writesMap: true}, true
		case "Free":
			return mapOperationContract{kind: kindContract, op: mapOpFreePages, writesMap: true}, true
		}
	}
	return mapOperationContract{}, false
}

type mapResource struct {
	name                   string
	dataSection            bool
	kind                   ebpf.MapType
	channelIdentity        string
	channelDiagnosticSites map[uint32]string
	sizes                  types.Sizes
	keyType                types.Type
	valueType              types.Type
	eventType              types.Type
	keySize                int
	valueSize              int
	eventSize              int
	lpmMaxPrefixBits       uint32
	maxEntries             uint32
	mapExtra               uint64
	mapFlags               uint32
	compilerManaged        bool
	pointerValue           bool
	timeValue              bool
	hasKptr                bool
	isGlobalKptr           bool
	kptrElemType           types.Type
	omitBTFKey             bool
	omitBTFValue           bool
	omitMaxEntries         bool
	innerMap               *mapResource
	keyBTF                 btf.Type
	valueBTF               btf.Type
}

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
			case isNetipPrefixType(u.Key()):
				global.NativeMapKind = ebpf.LPMTrie
			case isNetInterfaceType(u.Elem()):
				global.NativeMapKind = ebpf.DevMapHash
			case isNetConnType(u.Elem()):
				global.NativeMapKind = ebpf.SockHash
			case global.MapDirective != nil && global.MapDirective.bloom:
				global.NativeMapKind = ebpf.BloomFilter
			case func() bool { _, ok := types.Unalias(u.Elem()).(*types.Map); return ok }():
				global.NativeMapKind = ebpf.HashOfMaps
			case global.MapDirective != nil && global.MapDirective.lru && global.MapDirective.perCPU:
				global.NativeMapKind = ebpf.LRUCPUHash
			case global.MapDirective != nil && global.MapDirective.lru:
				global.NativeMapKind = ebpf.LRUHash
			case global.MapDirective != nil && global.MapDirective.perCPU:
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
				if global.MapDirective.perCPU {
					global.NativeMapKind = ebpf.PerCPUArray
				} else {
					global.NativeMapKind = ebpf.Array
				}
			} else if pkg != nil && !varHasInitializer(global.Object, pkg) {
				global.NativeMapKind = ebpf.Array
			}
		case *types.Chan:
			if global.MapDirective != nil && global.MapDirective.perf {
				global.NativeMapKind = ebpf.PerfEventArray
			} else if global.MapDirective != nil && global.MapDirective.queue {
				global.NativeMapKind = ebpf.Queue
			} else if u.Dir() == types.SendOnly {
				global.NativeMapKind = ebpf.RingBuf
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
	}
	return nil
}

func netipValueProvenIPv4IR(function *FunctionIR, id ValueID) bool {
	return netipValueProvenIPv4IRSeen(function, id, make(map[ValueID]bool))
}

func netipValueProvenIPv4IRSeen(function *FunctionIR, id ValueID, seen map[ValueID]bool) bool {
	if function == nil || id == NoValue || seen[id] {
		return false
	}
	seen[id] = true
	defer delete(seen, id)
	value := function.Value(id)
	if value == nil || value.Def == nil || value.Def.Operation != IROpCall || value.Def.Call == nil {
		return false
	}
	call := value.Def.Call
	op, ok := resolveNetipOperationIR(mapOperationFunctionIR(call))
	if !ok {
		return false
	}
	args := call.Args
	switch op {
	case netipOpParse:
		if len(args) != 1 {
			return false
		}
		argument := function.Value(args[0])
		if argument == nil || argument.Const == nil || argument.Const.Kind() != constant.String {
			return false
		}
		literal := constant.StringVal(argument.Const)
		callee := mapOperationFunctionIR(call)
		if callee == nil || callee.Object == nil {
			return false
		}
		switch callee.Object.Name() {
		case "MustParseAddr":
			address, err := netip.ParseAddr(literal)
			return err == nil && address.Is4()
		case "MustParseAddrPort":
			address, err := netip.ParseAddrPort(literal)
			return err == nil && address.Addr().Is4()
		case "MustParsePrefix":
			prefix, err := netip.ParsePrefix(literal)
			return err == nil && prefix.Addr().Is4()
		}
	case netipOpAddrPortAddr, netipOpAddrPortFrom, netipOpPrefixFrom:
		return len(args) != 0 && netipValueProvenIPv4IRSeen(function, args[0], seen)
	case netipOpAddrFrom4:
		return true
	case netipOpAddrUnmap:
		return len(args) == 1 && netipValueProvenIPv4IRSeen(function, args[0], seen)
	}
	return false
}

func (compiler *Compiler) discoverMapsIR(module *ModuleIR, packageSources sourcePackageMap, ruraqPackagePath string) (map[string]mapResource, map[string]*ebpf.MapSpec, error) {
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
					if kind, ok := mapResourceTypeForGlobal(global, ruraqPackagePath); ok && kind.kind == ebpf.RingBuf {
						return nil, nil, reject("ruraq: cannot receive from a BPF ring buffer")
					}
					if kind, ok := mapResourceTypeForGlobal(global, ruraqPackagePath); ok && kind.kind == ebpf.PerfEventArray {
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
				if op.kind.kind == ebpf.LPMTrie && (len(instruction.Call.Args) < 2 || !netipValueProvenIPv4IR(function, instruction.Call.Args[1])) {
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
		if resource.kind == ebpf.LPMTrie && !wideLPM[global] {
			resource.keyType = lpmKeyType(4)
			resource.keySize = 8
			resource.lpmMaxPrefixBits = 32
		}
		if _, exists := resources[resource.name]; exists {
			pkg := packageSources[global.Object.Pkg()]
			return nil, nil, sourceError(pkg.Fset, global.Pos, fmt.Sprintf("ruraq: map name %q is declared in more than one package", resource.name))
		}
		resources[resource.name] = resource
		keySize, valueSize := uint32(resource.keySize), uint32(resource.valueSize)
		if resource.kind == ebpf.RingBuf {
			keySize, valueSize = 0, 0
		}
		var innerSpec *ebpf.MapSpec
		if resource.innerMap != nil {
			innerSpec = &ebpf.MapSpec{
				Name:       resource.innerMap.name,
				Type:       resource.innerMap.kind,
				KeySize:    uint32(resource.innerMap.keySize),
				ValueSize:  uint32(resource.innerMap.valueSize),
				MaxEntries: resource.innerMap.maxEntries,
				Flags:      resource.innerMap.mapFlags,
			}
		}
		mapSpecs[resource.name] = &ebpf.MapSpec{
			Name:       resource.name,
			Type:       resource.kind,
			KeySize:    keySize,
			ValueSize:  valueSize,
			MaxEntries: resource.maxEntries,
			Flags:      resource.mapFlags,
			MapExtra:   resource.mapExtra,
			Key:        resource.keyBTF,
			Value:      resource.valueBTF,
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

// validMapRedirectFallbackIR reports whether id is a constant XDP fallback
// verdict. Redirect-map fallbacks must be one of the four ordinary XDP
// actions; XDPRedirect is not a valid fallback because it would recurse into
// another redirect operation.
func validMapRedirectFallbackIR(function *FunctionIR, id ValueID) bool {
	return validMapRedirectFallbackValueIR(function, id, make(map[ValueID]bool))
}

func validMapRedirectFallbackValueIR(function *FunctionIR, id ValueID, seen map[ValueID]bool) bool {
	if function == nil || id == NoValue || seen[id] {
		return false
	}
	seen[id] = true
	defer delete(seen, id)
	value := function.Value(id)
	if value == nil {
		return false
	}
	if value.Kind == ValConst && value.Const != nil {
		if n, ok := constant.Int64Val(value.Const); ok {
			return n == verdictAborted || n == verdictDrop || n == verdictPass || n == verdictTx
		}
		if n, ok := constant.Uint64Val(value.Const); ok {
			return n == uint64(verdictAborted) || n == uint64(verdictDrop) || n == uint64(verdictPass) || n == uint64(verdictTx)
		}
		return false
	}
	if value.Def == nil {
		return false
	}
	switch value.Def.Operation {
	case IROpChangeType, IROpConvert, IROpMultiConvert:
		return len(value.Def.Args) == 1 && validMapRedirectFallbackValueIR(function, value.Def.Args[0], seen)
	case IROpPhi:
		if len(value.Def.Args) == 0 {
			return true
		}
		for _, candidate := range value.Def.Args {
			if !validMapRedirectFallbackValueIR(function, candidate, seen) {
				// A dynamic branch is not enough evidence to reject a
				// fallback; the helper accepts a runtime XDP action.
				candidateValue := function.Value(candidate)
				if candidateValue != nil && candidateValue.Kind != ValConst && candidateValue.Def == nil {
					continue
				}
				return false
			}
		}
		return true
	default:
		// A non-constant fallback is legal Go and can be a valid runtime XDP
		// action. Its value is still checked by the kernel helper contract.
		return true
	}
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

// staticallyNilResourceKeyIR identifies a key known to be nil through the
// type-only conversions generated for Go map expressions.
func staticallyNilResourceKeyIR(function *FunctionIR, id ValueID, seen map[ValueID]bool) bool {
	if function == nil || id == NoValue || seen[id] {
		return false
	}
	seen[id] = true
	defer delete(seen, id)
	value := function.Value(id)
	if value == nil {
		return false
	}
	if value.Kind == ValConst {
		return value.IsNil()
	}
	if value.Def != nil {
		switch value.Def.Operation {
		case IROpChangeType, IROpConvert, IROpMultiConvert:
			return len(value.Def.Args) == 1 && staticallyNilResourceKeyIR(function, value.Def.Args[0], seen)
		case IROpPhi:
			if len(value.Def.Args) == 0 {
				return false
			}
			for _, candidate := range value.Def.Args {
				if !staticallyNilResourceKeyIR(function, candidate, seen) {
					return false
				}
			}
			return true
		}
	}
	return false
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
	switch named.Obj().Name() {
	case "XDP", "TC", "CgroupSKB", "SocketFilter", "SKSKB", "LWT", "CgroupDevice", "Sysctl", "Sock", "SockAddr", "SockOpt", "SockOps", "SocketLookup", "ReusePort", "SocketMessage", "FlowDissector", "Netfilter", "Tracepoint", "RawTracepoint", "TaskIter", "Probe", "RetProbe", "PerfEvent", "Syscall":
		return true
	default:
		return false
	}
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
			if !res.kptrSupported {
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
			name:         global.Name,
			sizes:        pkg.TypesSizes,
			kind:         ebpf.Array,
			keyType:      types.Typ[types.Uint32],
			valueType:    valStruct,
			keySize:      4,
			valueSize:    8,
			maxEntries:   1,
			hasKptr:      true,
			isGlobalKptr: true,
			kptrElemType: elemType,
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
		if named.TypeArgs().Len() != contract.typeArgs {
			return mapResource{}, mapError("ruraq: %s %q requires %d type arguments", contract.name, global.Name, contract.typeArgs)
		}
	}
	resource := mapResource{
		name:           global.Name,
		sizes:          pkg.TypesSizes,
		kind:           contract.kind,
		mapFlags:       contract.defaultFlags,
		omitBTFKey:     contract.omitBTFKey,
		omitBTFValue:   contract.omitBTFValue,
		omitMaxEntries: contract.omitMaxEntries,
	}
	if isNative {
		typ := types.Unalias(object.Type())
		switch contract.kind {
		case ebpf.Hash, ebpf.PerCPUHash, ebpf.LRUHash, ebpf.LRUCPUHash:
			m, ok := typ.(*types.Map)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a map", global.Name)
			}
			resource.keyType = m.Key()
			resource.valueType = m.Elem()
		case ebpf.Array, ebpf.PerCPUArray:
			a, ok := typ.(*types.Array)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not an array", global.Name)
			}
			resource.keyType = types.Typ[types.Uint32]
			resource.valueType = a.Elem()
			resource.maxEntries = uint32(a.Len())
		case ebpf.ProgramArray:
			a, ok := typ.(*types.Array)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a program array", global.Name)
			}
			sig, ok := types.Unalias(a.Elem()).(*types.Signature)
			if !ok || !supportedProgramArraySignature(sig, ruraqPackagePath) {
				return mapResource{}, mapError("ruraq: program array requires a supported ruraq entry-point function signature")
			}
			resource.keyType = types.Typ[types.Uint32]
			resource.valueType = types.Typ[types.Uint32]
			resource.maxEntries = uint32(a.Len())
		case ebpf.ArrayOfMaps, ebpf.HashOfMaps:
			var innerMap *types.Map
			if contract.kind == ebpf.ArrayOfMaps {
				a, ok := typ.(*types.Array)
				if !ok {
					return mapResource{}, mapError("ruraq: global %q is not an array-of-maps", global.Name)
				}
				resource.keyType = types.Typ[types.Uint32]
				resource.maxEntries = uint32(a.Len())
				innerMap, ok = types.Unalias(a.Elem()).(*types.Map)
				if !ok {
					return mapResource{}, mapError("ruraq: global %q inner element is not a map", global.Name)
				}
			} else {
				m, ok := typ.(*types.Map)
				if !ok {
					return mapResource{}, mapError("ruraq: global %q is not a hash-of-maps", global.Name)
				}
				resource.keyType = m.Key()
				innerMap, ok = types.Unalias(m.Elem()).(*types.Map)
				if !ok {
					return mapResource{}, mapError("ruraq: global %q inner element is not a map", global.Name)
				}
			}
			resource.valueType = types.Typ[types.Uint32]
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
			resource.innerMap = &mapResource{
				name:         global.Name + "_inner",
				kind:         ebpf.Hash,
				sizes:        pkg.TypesSizes,
				keyType:      innerKeyType,
				valueType:    innerValType,
				keySize:      innerKeySize,
				valueSize:    innerValSize,
				maxEntries:   innerMax,
				pointerValue: innerPtrVal,
			}
		case ebpf.TaskStorage:
			if err := validateTaskStorageCapacity(object, pkg); err != nil {
				return mapResource{}, err
			}
			m, ok := typ.(*types.Map)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a task storage map", global.Name)
			}
			resource.keyType = types.Typ[types.Int32]
			resource.valueType = m.Elem()
		case ebpf.RingBuf, ebpf.Queue:
			c, ok := typ.(*types.Chan)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a channel", global.Name)
			}
			resource.valueType = c.Elem()
		case ebpf.PerfEventArray:
			c, ok := typ.(*types.Chan)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a channel", global.Name)
			}
			resource.keyType = types.Typ[types.Uint32]
			resource.valueType = types.Typ[types.Uint32]
			resource.eventType = c.Elem()
		case ebpf.Stack:
			s, ok := typ.(*types.Slice)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a slice", global.Name)
			}
			resource.valueType = s.Elem()
		case ebpf.LPMTrie:
			m, ok := typ.(*types.Map)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not an LPM trie map", global.Name)
			}
			resource.keyType = lpmKeyType(16)
			resource.valueType = m.Elem()
		case ebpf.BloomFilter:
			m, ok := typ.(*types.Map)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a Bloom filter set", global.Name)
			}
			resource.valueType = m.Key()
		case ebpf.DevMap, ebpf.SockMap:
			a, ok := typ.(*types.Array)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a redirection array", global.Name)
			}
			resource.keyType = types.Typ[types.Uint32]
			resource.valueType = types.Typ[types.Uint32]
			resource.maxEntries = uint32(a.Len())
		case ebpf.DevMapHash:
			m, ok := typ.(*types.Map)
			if !ok || !types.Identical(types.Unalias(m.Key()), types.Typ[types.Uint32]) {
				return mapResource{}, mapError("ruraq: devmap hash %q requires map[uint32]net.Interface", global.Name)
			}
			resource.keyType = types.Typ[types.Uint32]
			resource.valueType = types.Typ[types.Uint32]
		case ebpf.SockHash:
			m, ok := typ.(*types.Map)
			if !ok {
				return mapResource{}, mapError("ruraq: global %q is not a sockhash map", global.Name)
			}
			resource.keyType = m.Key()
			resource.valueType = types.Typ[types.Uint32]
		}
	} else if contract.kind == ebpf.CPUMap || contract.kind == ebpf.XSKMap {
		resource.keyType = types.Typ[types.Uint32]
		resource.valueType = types.Typ[types.Uint32]
	}
	if resource.valueType != nil {
		mutexType := resource.valueType
		if pointer, ok := types.Unalias(mutexType).Underlying().(*types.Pointer); ok {
			mutexType = pointer.Elem()
		}
		if syncMutexFieldCount(mutexType, make(map[types.Type]bool)) != 0 &&
			resource.kind != ebpf.Hash && resource.kind != ebpf.Array {
			return mapResource{}, mapError("ruraq: sync.Mutex is not supported by %s map values", contract.name)
		}
	}
	if resource.valueType != nil {
		if pointer, ok := types.Unalias(resource.valueType).Underlying().(*types.Pointer); ok &&
			(resource.kind == ebpf.Hash || resource.kind == ebpf.LRUHash ||
				resource.kind == ebpf.PerCPUHash || resource.kind == ebpf.LRUCPUHash ||
				resource.kind == ebpf.TaskStorage) {
			resource.pointerValue = true
			resource.valueType = pointer.Elem()
		}
	}
	if (resource.kind == ebpf.Hash || resource.kind == ebpf.LRUHash || resource.kind == ebpf.TaskStorage) && isTimeTimeType(resource.valueType) {
		resource.timeValue = true
		resource.valueType = types.Typ[types.Uint64]
	}
	mutexFields := syncMutexFieldCount(resource.valueType, make(map[types.Type]bool))
	if mutexFields > 1 {
		return mapResource{}, mapError("ruraq: map %q value contains %d sync.Mutex fields; BPF map values support at most one bpf_spin_lock", global.Name, mutexFields)
	}
	if mutexFields != 0 {
		if resource.kind != ebpf.Hash && resource.kind != ebpf.Array {
			return mapResource{}, mapError("ruraq: sync.Mutex is not supported by %s map values", contract.name)
		}
		if resource.kind == ebpf.Hash && !resource.pointerValue {
			return mapResource{}, mapError("ruraq: %s values containing sync.Mutex require pointer values (%s[*V])", contract.name, contract.name)
		}
	}

	switch {
	case resource.kind == ebpf.RingBuf:
		if !isFixedLayoutBPFType(resource.valueType, make(map[types.Type]bool)) {
			return mapResource{}, mapError("ruraq: ring buffer %q requires an event composed of fixed-size scalar fields", global.Name)
		}
		eventSize := pkg.TypesSizes.Sizeof(resource.valueType)
		if eventSize <= 0 || eventSize > maxStackBytes {
			return mapResource{}, mapError("ruraq: ring buffer event %q must fit in the %d-byte eBPF stack", global.Name, maxStackBytes)
		}
		resource.valueSize = int(eventSize)
	case resource.kind == ebpf.PerfEventArray:
		if !isFixedLayoutBPFType(resource.eventType, make(map[types.Type]bool)) {
			return mapResource{}, mapError("ruraq: perf event array %q requires an event composed of fixed-size scalar fields", global.Name)
		}
		eventSize := pkg.TypesSizes.Sizeof(resource.eventType)
		if eventSize <= 0 || eventSize > maxStackBytes {
			return mapResource{}, mapError("ruraq: perf event %q must fit in the %d-byte eBPF stack", global.Name, maxStackBytes)
		}
		resource.keySize = 4
		resource.valueSize = 4
		resource.eventSize = int(eventSize)
	case contract.keyless:
		if !isFixedLayoutBPFType(resource.valueType, make(map[types.Type]bool)) {
			return mapResource{}, mapError("ruraq: map %q requires fixed-layout values composed of fixed-width scalar fields", global.Name)
		}
		resource.keySize = 0
		resource.valueSize = int(pkg.TypesSizes.Sizeof(resource.valueType))
		if resource.valueSize <= 0 || resource.valueSize > maxStackBytes {
			return mapResource{}, mapError("ruraq: map %q value layout must be non-empty and fit in the %d-byte BPF stack", global.Name, maxStackBytes)
		}
	case resource.kind != ebpf.Arena:
		if resource.kind == ebpf.LPMTrie {
			maxBits, err := validateLPMKeyLayout(resource.keyType, pkg.TypesSizes)
			if err != nil {
				return mapResource{}, mapError("ruraq: LPMTrie %q key: %v", global.Name, err)
			}
			resource.lpmMaxPrefixBits = maxBits
		}
		keyOK := isFixedLayoutBPFType(resource.keyType, make(map[types.Type]bool))
		valueSupported, hasKptr := bpfMapValueTypeSupported(resource.valueType, ruraqPackagePath, contract.allowKptr, make(map[types.Type]bool))
		if !keyOK || !valueSupported {
			return mapResource{}, mapError("ruraq: map %q requires fixed-layout keys and values composed of fixed-width scalar fields", global.Name)
		}
		resource.hasKptr = hasKptr
		resource.keySize = int(typeSizeof(resource.keyType, pkg.TypesSizes))
		resource.valueSize = int(typeSizeof(resource.valueType, pkg.TypesSizes))
		if resource.keySize <= 0 || resource.keySize > maxStackBytes {
			return mapResource{}, mapError("ruraq: map %q key layout must be non-empty and fit in the %d-byte BPF stack", global.Name, maxStackBytes)
		}
		if resource.kind != ebpf.StackTrace && (resource.valueSize <= 0 || resource.valueSize > maxStackBytes) {
			return mapResource{}, mapError("ruraq: map %q value layout must be non-empty and fit in the %d-byte BPF stack", global.Name, maxStackBytes)
		}
	}

	if !contract.noCapacity {
		maxEntries, err := mapCapacity(object, pkg, contract.capacityField)
		if err != nil {
			return mapResource{}, err
		}
		if resource.kind == ebpf.Arena && uint64(maxEntries) > maxArenaPages {
			return mapResource{}, mapError("ruraq: Arena MaxPages must not exceed %d to keep the arena within the 4 GiB virtual range for supported page sizes", maxArenaPages)
		}
		if resource.kind == ebpf.RingBuf {
			required := uint64(maxEntries) * uint64(resource.valueSize+8)
			size := uint64(4096)
			for size < required {
				size *= 2
			}
			if size > uint64(^uint32(0)) {
				return mapResource{}, mapError("ring buffer capacity exceeds the BPF map size limit")
			}
			maxEntries = uint32(size)
		}
		resource.maxEntries = maxEntries
	}
	if resource.kind == ebpf.Arena {
		var err error
		resource.mapExtra, err = mapExtra(object, pkg, resource.maxEntries)
		if err != nil {
			return mapResource{}, err
		}
	}
	if resource.name == "" || len(resource.name) > 15 || !validMapName(resource.name) {
		return mapResource{}, mapError("ruraq: map name %q must be 1 to 15 ASCII letters, digits, or underscores", resource.name)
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
			return res.kptrSupported, true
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

type mapCallScratch struct {
	key   int16
	value int16
}

func (b *backend) mapScratchSizes() (int, int) {
	var keySize, valueSize int
	for _, block := range b.irFunction.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpCall || instruction.Call == nil {
				continue
			}
			op, ok := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), b.packagePath)
			if !ok || (!op.needsKeyScratch && !op.needsValueScratch) {
				continue
			}
			resource, ok := b.mapResourceForInstructionIR(instruction)
			if !ok {
				continue
			}
			if op.needsKeyScratch && resource.keySize > keySize {
				keySize = resource.keySize
			}
			if op.needsValueScratch {
				valueSize = max(valueSize, resource.valueSize, resource.eventSize)
			}
		}
	}
	return keySize, valueSize
}

func (b *backend) mapResourceForInstructionIR(call *InstructionIR) (mapResource, bool) {
	if b.goMaps == nil || b.goMaps.persistent == nil {
		return mapResource{}, false
	}
	if call == nil {
		return mapResource{}, false
	}
	global := b.goMaps.persistent.globalForInstructionIR(call)
	if global == nil {
		return mapResource{}, false
	}
	resource, ok := b.mapResources[global.Name]
	return resource, ok
}

// lowerMapCallIR lowers map method calls from the canonical MIR operands.
func (b *backend) lowerMapCallIR(call *InstructionIR, scratch mapCallScratch) error {
	if call == nil || call.Call == nil {
		return FormatError("map method call has no MIR call data")
	}
	callee := mapOperationFunctionIR(call.Call)
	op, ok := resolveMapOperationIR(callee, b.packagePath)
	if !ok {
		name := "<unknown>"
		if callee != nil {
			name = callee.Name
		}
		return FormatError("map method %q is not supported", name)
	}
	resource, ok := b.mapResourceForCallIR(call)
	if !ok {
		return FormatError("map declaration was not discovered")
	}
	if op.op == mapOpAllocPages || op.op == mapOpFreePages {
		return b.lowerArenaCall(call, resource)
	}
	if resource.kind == ebpf.LPMTrie {
		return b.lowerLPMIR(call, resource, op, scratch)
	}
	args := call.Call.Args
	signature := call.Call.Signature()
	if signature == nil {
		return FormatError("map method call has no signature")
	}
	if resource.hasKptr && (op.op == mapOpUpdate || op.op == mapOpDelete) {
		return FormatError("map %s cannot modify Kptr fields; use Kptr.Swap to transfer ownership", callee.Name)
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	switch op.op {
	case mapOpRedirect:
		if !b.entry || b.contract.kind != ebpf.XDP {
			return FormatError("Redirect requires an XDP entry contract")
		}
		if len(args) != 3 || signature.Results().Len() != 1 ||
			!isRURAQType(call.Type, b.packagePath, "Verdict") || !types.Identical(call.Type, b.irValue(args[2]).Type) {
			return FormatError("Redirect requires (uint32, Verdict) -> Verdict signature")
		}
		if !validMapRedirectFallbackIR(b.irFunction, args[2]) {
			return FormatError("Redirect fallback must be one of Aborted, Drop, Pass, or Tx")
		}
		registers, err := currentBPF.helper.arguments(3)
		if err != nil {
			return err
		}
		if err := b.loadIR(args[1], registers[1]); err != nil {
			return err
		}
		b.normalize(registers[1], types.Typ[types.Uint32])
		fallbackVal := b.irValue(args[2])
		if err := b.loadIR(args[2], registers[2]); err != nil {
			return err
		}
		b.emitVerdictABITranslation(registers[2], fallbackVal)
		b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.name), kernelHelperInstruction(asm.FnRedirectMap))
		b.normalize(currentBPF.helper.resultRegister, types.Typ[types.Uint32])
		b.abiVerdictValues[call.ID] = true
		return b.storeIR(call.ID, currentBPF.helper.resultRegister)
	case mapOpPush, mapOpPop, mapOpPeek:
		return b.lowerQueueStackOpIR(call, resource, op, scratch)
	case mapOpBloomInsert, mapOpBloomContains:
		return b.lowerBloomOpIR(call, resource, op, scratch)
	case mapOpPerfOutput:
		return b.lowerPerfEventOutputIR(call, resource, scratch)
	case mapOpStackCapture:
		return b.lowerStackCaptureIR(call, resource)
	case mapOpSockRedirectSKB, mapOpSockRedirectMsg:
		return b.lowerSockRedirectIR(call, resource, op, scratch)
	case mapOpTaskStorageLookup, mapOpTaskStorageLoadOrStore, mapOpTaskStorageDelete:
		return b.lowerTaskStorageOpIR(call, resource, op, scratch)
	case mapOpLookup, mapOpUpdate, mapOpDelete:
		return b.lowerSimpleMapCallIR(call, resource, op, scratch)
	default:
		return FormatError("map method %q is not supported", callee.Name)
	}
}

// materializeMapCallOperandIR materializes one explicit map-call argument
// directly from its MIR ValueID. The index includes the receiver, matching
// CallCommonIR.Args and the existing map operation contracts.
func (b *backend) materializeMapCallOperandIR(call *InstructionIR, index int, targetType types.Type, dstOffset int16) error {
	if call == nil || call.Call == nil || index < 0 || index >= len(call.Call.Args) {
		return FormatError("map method call has an invalid MIR operand")
	}
	return b.materializeMapOperandIR(call.Call.Args[index], targetType, dstOffset)
}

func (b *backend) materializePointerMapValueIR(value ValueID, elemType types.Type, elemSize int, dstOffset int16) error {
	b.zeroMemory(dstOffset, elemSize)
	if err := b.loadIR(value, asm.R1); err != nil {
		return err
	}
	if isScalar(elemType) {
		size := asmSize(elemSize)
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, size), asm.StoreMem(asm.R10, dstOffset, asm.R0, size))
		return nil
	}
	return b.copyCanonicalFields(elemType, asm.R1, 0, dstOffset)
}

func (b *backend) mapResourceForCallIR(call *InstructionIR) (mapResource, bool) {
	resource, ok := b.mapResourceForInstructionIR(call)
	if !ok || b.goMaps == nil || b.goMaps.persistent == nil {
		return resource, ok
	}
	if b.goMaps.persistent.innerIR[call] != nil && resource.innerMap != nil {
		return *resource.innerMap, true
	}
	return resource, true
}

func mapCallArgumentsIR(call *InstructionIR, count int) (*types.Signature, []ValueID, error) {
	if call == nil || call.Call == nil {
		return nil, nil, FormatError("map method call has no MIR call data")
	}
	signature := call.Call.Signature()
	if signature == nil || len(call.Call.Args) != count {
		return nil, nil, FormatError("map method call has an invalid argument signature")
	}
	return signature, call.Call.Args, nil
}

func (b *backend) mapCallUsesEntryContextIR(call *InstructionIR, argument int, context string) bool {
	if b == nil || b.irFunction == nil || call == nil || call.Call == nil || argument < 0 || argument >= len(call.Call.Args) || len(b.irFunction.Params) == 0 {
		return false
	}
	value := b.irFunction.Value(call.Call.Args[argument])
	value = unwrapEmbeddedContextArgIR(b.irFunction, value, b.packagePath)
	return value != nil && value.ID == b.irFunction.Params[0] && isContextType(value.Type, b.packagePath, context)
}

func (b *backend) lowerSimpleMapCallIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	want := 2
	if op.op == mapOpUpdate {
		want = 3
	}
	signature, _, err := mapCallArgumentsIR(call, want)
	if err != nil || signature.Results().Len() != 1 {
		return FormatError("map operation has an invalid result signature")
	}
	if op.op == mapOpLookup {
		result, ok := types.Unalias(call.Type).Underlying().(*types.Pointer)
		if !ok || (resource.kind != ebpf.ArrayOfMaps && resource.kind != ebpf.HashOfMaps &&
			!types.Identical(types.Unalias(result.Elem()), types.Unalias(resource.valueType))) {
			return FormatError("map Lookup has an invalid result type")
		}
	} else if !isBool(call.Type) {
		return FormatError("map %s has an invalid result type", mapOperationFunctionIR(call.Call).Name)
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	if err := b.materializeMapCallOperandIR(call, 1, resource.keyType, scratch.key); err != nil {
		return err
	}
	// Materialization may use caller-saved registers, including helper args.
	// Finish all stack operands before loading R1/R2.
	if op.op == mapOpUpdate {
		if err := b.materializeMapCallOperandIR(call, 2, resource.valueType, scratch.value); err != nil {
			return err
		}
	}
	registers, err := currentBPF.helper.arguments(2)
	if err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.name), asm.Mov.Reg(registers[1], asm.R10), asm.Add.Imm(registers[1], int32(scratch.key)))
	switch op.op {
	case mapOpLookup:
		b.emit(kernelHelperInstruction(asm.FnMapLookupElem))
		return b.storeIR(call.ID, currentBPF.helper.resultRegister)
	case mapOpDelete:
		b.emit(kernelHelperInstruction(asm.FnMapDeleteElem))
		b.emitHelperSuccess(call, "delete")
		return nil
	case mapOpUpdate:
		registers, err := currentBPF.helper.arguments(4)
		if err != nil {
			return err
		}
		b.emit(asm.Mov.Reg(registers[2], asm.R10), asm.Add.Imm(registers[2], int32(scratch.value)), asm.Mov.Imm(registers[3], 0), kernelHelperInstruction(asm.FnMapUpdateElem))
		b.emitHelperSuccess(call, "update")
		return nil
	default:
		return FormatError("map operation is not supported")
	}
}

func (b *backend) lowerQueueStackOpIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	if op.op == mapOpPush {
		signature, _, err := mapCallArgumentsIR(call, 2)
		if err != nil || signature.Results().Len() != 1 || !isErrorType(call.Type) {
			return FormatError("map %s has an invalid signature", op.kind.name)
		}
		if err := b.validateCallStorage(currentBPF.helper); err != nil {
			return err
		}
		if err := b.materializeMapCallOperandIR(call, 1, resource.valueType, scratch.value); err != nil {
			return err
		}
		registers, err := currentBPF.helper.arguments(3)
		if err != nil {
			return err
		}
		b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.name), asm.Mov.Reg(registers[1], asm.R10), asm.Add.Imm(registers[1], int32(scratch.value)), asm.Mov.Imm(registers[2], 0), kernelHelperInstruction(asm.FnMapPushElem))
		return b.storeHelperErrorIR(call)
	}
	signature, _, err := mapCallArgumentsIR(call, 1)
	if err != nil || signature.Results().Len() != 2 || !types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Unalias(resource.valueType)) || !isBool(signature.Results().At(1).Type()) {
		return FormatError("map %s has an invalid signature", op.kind.name)
	}
	valueOffset, okOffset, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("map Pop/Peek value slot was not allocated")
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	b.zeroMemory(valueOffset, resource.valueSize)
	registers, err := currentBPF.helper.arguments(2)
	if err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.name), asm.Mov.Reg(registers[1], asm.R10), asm.Add.Imm(registers[1], int32(valueOffset)), kernelHelperInstruction(op.helper))
	failLabel, doneLabel := b.valueLabelIR(call.ID, "pop_fail"), b.valueLabelIR(call.ID, "pop_done")
	b.emit(asm.JNE.Imm(currentBPF.helper.resultRegister, 0, failLabel), asm.StoreImm(asm.R10, okOffset, 1, asm.DWord), asm.Ja.Label(doneLabel))
	b.mark(failLabel)
	b.emit(asm.StoreImm(asm.R10, okOffset, 0, asm.DWord))
	b.zeroMemory(valueOffset, resource.valueSize)
	b.mark(doneLabel)
	return nil
}

func (b *backend) lowerBloomOpIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	signature, _, err := mapCallArgumentsIR(call, 2)
	if err != nil || signature.Results().Len() != 1 || (op.op == mapOpBloomInsert && !isErrorType(call.Type)) || (op.op == mapOpBloomContains && !isBool(call.Type)) {
		return FormatError("BloomFilter.%s has an invalid signature", mapOperationFunctionIR(call.Call).Name)
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	if err := b.materializeMapCallOperandIR(call, 1, resource.valueType, scratch.value); err != nil {
		return err
	}
	argCount := 2
	if op.op == mapOpBloomInsert {
		argCount = 3
	}
	registers, err := currentBPF.helper.arguments(argCount)
	if err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.name), asm.Mov.Reg(registers[1], asm.R10), asm.Add.Imm(registers[1], int32(scratch.value)))
	if op.op == mapOpBloomInsert {
		b.emit(asm.Mov.Imm(registers[2], 0), kernelHelperInstruction(asm.FnMapPushElem))
		return b.storeHelperErrorIR(call)
	}
	b.emit(kernelHelperInstruction(asm.FnMapPeekElem))
	b.emitHelperSuccess(call, "bloom_contains")
	return nil
}

func (b *backend) lowerPerfEventOutputIR(call *InstructionIR, resource mapResource, scratch mapCallScratch) error {
	signature, args, err := mapCallArgumentsIR(call, 3)
	if err != nil || signature.Results().Len() != 1 || !isErrorType(call.Type) || !b.entry || b.contract.kind != ebpf.TracePoint || !b.mapCallUsesEntryContextIR(call, 1, "Tracepoint") {
		return FormatError("PerfEventArray.Output requires the entry Tracepoint and matching event storage")
	}
	event := b.irValue(args[2])
	if event == nil || !types.Identical(event.Type, resource.eventType) {
		return FormatError("PerfEventArray.Output requires matching event storage")
	}
	if err := b.materializeMapCallOperandIR(call, 2, resource.eventType, scratch.value); err != nil {
		return err
	}
	registers, err := currentBPF.helper.arguments(5)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.name), asm.LoadImm(registers[2], bpfFlagCurrentCPU, asm.DWord), asm.Mov.Reg(registers[3], asm.R10), asm.Add.Imm(registers[3], int32(scratch.value)), asm.Mov.Imm(registers[4], int32(resource.eventSize)), kernelHelperInstruction(asm.FnPerfEventOutput))
	return b.storeHelperErrorIR(call)
}

func (b *backend) lowerStackCaptureIR(call *InstructionIR, resource mapResource) error {
	signature, _, err := mapCallArgumentsIR(call, 2)
	if err != nil || signature.Results().Len() != 2 || !types.Identical(signature.Results().At(0).Type(), types.Typ[types.Uint32]) || !isErrorType(signature.Results().At(1).Type()) || !b.entry || b.contract.kind != ebpf.TracePoint || !b.mapCallUsesEntryContextIR(call, 1, "Tracepoint") {
		return FormatError("StackTrace.Capture requires the entry Tracepoint")
	}
	idOffset, errorOffset, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("StackTrace.Capture result slots were not allocated")
	}
	registers, err := currentBPF.helper.arguments(3)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.name), asm.Mov.Imm(registers[2], 0), kernelHelperInstruction(asm.FnGetStackid))
	b.normalize(currentBPF.helper.resultRegister, types.Typ[types.Int32])
	fail, done := b.valueLabelIR(call.ID, "stack_fail"), b.valueLabelIR(call.ID, "stack_done")
	b.emit(asm.JSLT.Imm(asm.R0, 0, fail), asm.StoreMem(asm.R10, idOffset, asm.R0, asm.Word), asm.StoreImm(asm.R10, errorOffset, 0, asm.DWord), asm.Ja.Label(done))
	b.mark(fail)
	b.emitErrnoFromSignedR0(asm.R1, "stack_errno")
	b.emit(asm.StoreImm(asm.R10, idOffset, 0, asm.Word), asm.StoreMem(asm.R10, errorOffset, asm.R1, asm.DWord))
	b.mark(done)
	return nil
}

func (b *backend) lowerSockRedirectIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	signature, args, err := mapCallArgumentsIR(call, 4)
	if err != nil || signature.Results().Len() != 1 || !isRURAQType(call.Type, b.packagePath, "SKAction") {
		return FormatError("socket map Redirect has an invalid signature")
	}
	context := "SKSKB"
	programType := ebpf.SkSKB
	if op.op == mapOpSockRedirectMsg {
		context, programType = "SocketMessage", ebpf.SkMsg
	}
	if !b.entry || b.contract.kind != programType || (programType == ebpf.SkSKB && b.contract.attachType != ebpf.AttachSkSKBStreamVerdict) || !b.mapCallUsesEntryContextIR(call, 1, context) {
		return FormatError("socket map Redirect requires its matching entry context")
	}
	registers, err := currentBPF.helper.arguments(4)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	if resource.kind == ebpf.SockHash {
		if err := b.materializeMapCallOperandIR(call, 2, resource.keyType, scratch.key); err != nil {
			return err
		}
		if err := b.loadIR(args[3], registers[3]); err != nil {
			return err
		}
		b.normalize(registers[3], types.Typ[types.Bool])
		b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.name), asm.Mov.Reg(registers[2], asm.R10), asm.Add.Imm(registers[2], int32(scratch.key)), kernelHelperInstruction(op.helper))
	} else {
		if err := b.loadIR(args[2], registers[2]); err != nil {
			return err
		}
		b.normalize(registers[2], types.Typ[types.Uint32])
		if err := b.loadIR(args[3], registers[3]); err != nil {
			return err
		}
		b.normalize(registers[3], types.Typ[types.Bool])
		b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.name), kernelHelperInstruction(op.helper))
	}
	b.normalize(currentBPF.helper.resultRegister, types.Typ[types.Int32])
	return b.storeIR(call.ID, currentBPF.helper.resultRegister)
}

func (b *backend) lowerTaskStorageOpIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	if resource.kind != ebpf.TaskStorage {
		return FormatError("task storage operation requires a TaskStorage declaration")
	}
	if op.op == mapOpTaskStorageLookup || op.op == mapOpTaskStorageDelete {
		_, args, err := mapCallArgumentsIR(call, 2)
		if err != nil {
			return err
		}
		registers, err := currentBPF.helper.arguments(2)
		if err != nil {
			return err
		}
		if err := b.validateCallStorage(currentBPF.helper); err != nil {
			return err
		}
		if err := b.loadIR(args[1], registers[1]); err != nil {
			return err
		}
		b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.name))
		if op.op == mapOpTaskStorageDelete {
			b.emit(kernelHelperInstruction(asm.FnTaskStorageDelete))
			b.emitHelperSuccess(call, "task_storage_delete")
			return nil
		}
		b.emit(asm.Mov.Imm(asm.R3, 0), asm.Mov.Imm(asm.R4, 0), kernelHelperInstruction(asm.FnTaskStorageGet))
		return b.storeIR(call.ID, currentBPF.helper.resultRegister)
	}
	if op.op != mapOpTaskStorageLoadOrStore {
		return FormatError("unsupported TaskStorage operation")
	}
	_, args, err := mapCallArgumentsIR(call, 3)
	if err != nil {
		return err
	}
	if err := b.materializeMapCallOperandIR(call, 2, resource.valueType, scratch.value); err != nil {
		return err
	}
	registers, err := currentBPF.helper.arguments(4)
	if err != nil {
		return err
	}
	if err := b.loadIR(args[1], registers[1]); err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.name), asm.Mov.Reg(registers[2], asm.R10), asm.Add.Imm(registers[2], int32(scratch.value)), asm.Mov.Imm(registers[3], 1), kernelHelperInstruction(asm.FnTaskStorageGet))
	return b.storeIR(call.ID, currentBPF.helper.resultRegister)
}

func (b *backend) lowerLPMIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	if call == nil || call.Call == nil || len(call.Call.Args) < 2 {
		return FormatError("LPMTrie operation has an invalid call")
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	switch op.op {
	case mapOpUpdate:
		if len(call.Call.Args) != 3 || call.Call.Signature() == nil || call.Call.Signature().Results().Len() != 1 || !isErrorType(call.Type) {
			return FormatError("LPMTrie.Update has an invalid signature")
		}
		if err := b.materializeMapCallOperandIR(call, 2, resource.valueType, scratch.value); err != nil {
			return err
		}
	case mapOpDelete:
		if len(call.Call.Args) != 2 || call.Call.Signature() == nil || call.Call.Signature().Results().Len() != 1 || !isErrorType(call.Type) {
			return FormatError("LPMTrie.Delete has an invalid signature")
		}
	default:
		if call.Call.Signature() == nil || call.Call.Signature().Results().Len() != 2 || !isBool(call.Call.Signature().Results().At(1).Type()) {
			return FormatError("LPMTrie lookup has an invalid signature")
		}
	}
	key := b.irValue(call.Call.Args[1])
	if key == nil {
		return FormatError("LPMTrie key is missing from MIR")
	}
	if err := b.loadAggregateAddress(key, asm.R1); err != nil {
		return err
	}
	invalid, done := b.valueLabelIR(call.ID, "lpm_invalid"), b.valueLabelIR(call.ID, "lpm_done")
	b.emit(asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte), asm.JEq.Imm(asm.R0, netipKindInvalid, invalid))
	if isNetipPrefixType(key.Type) {
		b.emit(asm.LoadMem(asm.R2, asm.R1, netipPrefixOffset, asm.Byte), asm.JEq.Imm(asm.R2, 0, invalid), asm.Sub.Imm(asm.R2, 1))
	} else {
		ready := b.valueLabelIR(call.ID, "address_width")
		b.emit(asm.Mov.Imm(asm.R2, 32), asm.JEq.Imm(asm.R0, netipKindV4, ready), asm.Mov.Imm(asm.R2, 128))
		b.mark(ready)
	}
	if resource.keySize == 8 {
		b.emit(asm.JNE.Imm(asm.R0, netipKindV4, invalid), asm.LoadMem(asm.R3, asm.R1, 0, asm.Word), asm.StoreMem(asm.R10, scratch.key+4, asm.R3, asm.Word))
	} else {
		v6, ready := b.valueLabelIR(call.ID, "route_v6"), b.valueLabelIR(call.ID, "route_ready")
		b.emit(asm.JNE.Imm(asm.R0, netipKindV4, v6), asm.Add.Imm(asm.R2, 96), asm.StoreImm(asm.R10, scratch.key+4, 0, asm.Word), asm.StoreImm(asm.R10, scratch.key+8, 0, asm.Word), asm.StoreImm(asm.R10, scratch.key+12, 0, asm.Half), asm.StoreImm(asm.R10, scratch.key+14, 65535, asm.Half), asm.LoadMem(asm.R3, asm.R1, 0, asm.Word), asm.StoreMem(asm.R10, scratch.key+16, asm.R3, asm.Word), asm.Ja.Label(ready))
		b.mark(v6)
		for offset := int16(0); offset < 16; offset += 4 {
			b.emit(asm.LoadMem(asm.R3, asm.R1, offset, asm.Word), asm.StoreMem(asm.R10, scratch.key+4+offset, asm.R3, asm.Word))
		}
		b.mark(ready)
	}
	b.emit(asm.StoreMem(asm.R10, scratch.key, asm.R2, asm.Word), asm.LoadMapPtr(asm.R1, 0).WithReference(resource.name), asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(scratch.key)))
	if op.op == mapOpUpdate {
		b.emit(asm.Mov.Reg(asm.R3, asm.R10), asm.Add.Imm(asm.R3, int32(scratch.value)), asm.Mov.Imm(asm.R4, 0))
	}
	b.emit(kernelHelperInstruction(op.helper))
	if op.op == mapOpUpdate || op.op == mapOpDelete {
		b.emit(asm.Ja.Label(done))
		b.mark(invalid)
		b.emit(asm.Mov.Imm(asm.R0, -int32(linuxErrnoEINVAL)))
		b.mark(done)
		return b.storeHelperErrorIR(call)
	}
	valueOffset, okOffset, tupleOK := b.tupleSlotsForIR(call)
	if !tupleOK {
		return FormatError("LPMTrie lookup result slots were not allocated")
	}
	b.emit(asm.JEq.Imm(asm.R0, 0, invalid), asm.Mov.Reg(asm.R1, asm.R0))
	if err := b.copyCanonicalFields(resource.valueType, asm.R1, 0, valueOffset); err != nil {
		return err
	}
	b.emit(asm.StoreImm(asm.R10, okOffset, 1, asm.DWord), asm.Ja.Label(done))
	b.mark(invalid)
	b.zeroMemory(valueOffset, resource.valueSize)
	b.emit(asm.StoreImm(asm.R10, okOffset, 0, asm.DWord))
	b.mark(done)
	return nil
}

func (b *backend) lowerProgramArrayInvocationIR(call *InstructionIR, global *GlobalIR, index ValueID, signature *types.Signature) error {
	if call == nil || call.Call == nil || global == nil || signature == nil || b.irFunction == nil ||
		len(call.Call.Args) != 1 || signature.Params().Len() != 1 || signature.Results().Len() > 1 ||
		!b.entry || b.contract.entryABI != nil || len(b.irFunction.Params) == 0 ||
		call.Call.Args[0] != b.irFunction.Params[0] {
		return FormatError("ProgramArray call requires the matching original entry context")
	}
	argument := b.irFunction.Value(call.Call.Args[0])
	indexValue := b.irFunction.Value(index)
	if argument == nil || indexValue == nil ||
		!types.Identical(types.Unalias(argument.Type), types.Unalias(signature.Params().At(0).Type())) ||
		!isContextType(signature.Params().At(0).Type(), b.packagePath, b.contract.context) {
		return FormatError("ProgramArray call requires the matching original entry context")
	}
	if b.contract.observes() {
		if signature.Results().Len() != 0 {
			return FormatError("ProgramArray observation targets must not return a value")
		}
	} else if signature.Results().Len() != 1 || !b.contract.acceptsResult(signature.Results().At(0).Type(), b.packagePath) {
		return FormatError("ProgramArray target return type does not match the entry contract")
	}
	resource, ok := b.mapResources[global.Name]
	if !ok || resource.kind != ebpf.ProgramArray {
		return FormatError("ProgramArray call does not refer to a package-level ProgramArray")
	}
	if !isInteger(indexValue.Type) {
		return FormatError("ProgramArray index must have integer type")
	}
	if scalarWidth(indexValue.Type) > 32 || isSigned(indexValue.Type) {
		bounds := integerRange{}
		if b.analysis != nil {
			bounds = b.analysis.rangeBeforeIR(call, index)
		}
		if bounds.min == nil || bounds.max == nil || bounds.min.Sign() < 0 || !bounds.max.IsUint64() || bounds.max.Uint64() > uint64(^uint32(0)) {
			return FormatError("ProgramArray index must be proven within uint32 range")
		}
	}
	registers, err := currentBPF.helper.arguments(3)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.name))
	if err := b.loadIR(index, registers[2]); err != nil {
		return err
	}
	b.normalize(registers[2], indexValue.Type)
	b.emit(kernelHelperInstruction(asm.FnTailCall))
	if signature.Results().Len() == 1 {
		fallback := int32(0)
		if b.contract.kind == ebpf.XDP {
			fallback = 2
		}
		b.emit(asm.Mov.Imm(asm.R0, fallback))
		b.normalize(asm.R0, signature.Results().At(0).Type())
		return b.storeIR(call.ID, asm.R0)
	}
	return nil
}

// validateLPMKeyLayout verifies that keyType is a struct with a host-order
// uint32 prefix length at offset 0 followed by a contiguous [4]byte (IPv4) or
// [16]byte (IPv6) address at offset 4 with no padding.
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

type stackPushPlan struct {
	global *GlobalIR
	value  ValueID
}

type stackPopPeekPlan struct {
	global   *GlobalIR
	isPop    bool
	elemLoad *InstructionIR
}

type redirectFusionPlan struct {
	global    *GlobalIR
	key       ValueID
	fallback  ValueID
	ingress   ValueID
	isMsg     bool
	isDev     bool
	redirCall *InstructionIR
	falseDrop bool
}

// persistentResourcePlan separates global BPF identities from invocation-local Go maps.
// Descriptors have no runtime representation. Every incoming edge must name
// the same declaration before a parameter or phi can be specialized.
type persistentResourcePlan struct {
	packagePath     string
	identitiesIR    map[*ValueIR]*GlobalIR
	parameterIR     map[*ValueIR]*GlobalIR
	ambiguousIR     map[*ValueIR]bool
	operationsIR    map[*InstructionIR]*GlobalIR
	omittedIR       map[*InstructionIR]bool
	innerIR         map[*InstructionIR]*InstructionIR
	deltasIR        map[*InstructionIR]*InstructionIR
	fusedLPMLookups map[*InstructionIR]bool
	stackPushes     map[*InstructionIR]stackPushPlan
	stackPopPeeks   map[*InstructionIR]stackPopPeekPlan
	stackElemLoads  map[*InstructionIR]*InstructionIR
	redirectFusions map[*InstructionIR]redirectFusionPlan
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

func isLocalStackValuePointerIR(fn *FunctionIR, id ValueID, seen map[ValueID]bool) bool {
	if fn == nil || id == NoValue || seen[id] {
		return false
	}
	seen[id] = true
	defer delete(seen, id)
	val := fn.Value(id)
	if val == nil || val.Def == nil {
		return false
	}
	inst := val.Def
	switch inst.Operation {
	case IROpAlloc:
		return true
	case IROpChangeType, IROpConvert, IROpMultiConvert:
		return len(inst.Args) == 1 && isLocalStackValuePointerIR(fn, inst.Args[0], seen)
	case IROpPhi:
		if len(inst.Args) == 0 {
			return false
		}
		for _, arg := range inst.Args {
			if !isLocalStackValuePointerIR(fn, arg, seen) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func planResourcesIR(module *ModuleIR, sources sourcePackageMap, path string) (*persistentResourcePlan, error) {
	if module == nil {
		return nil, FormatError("ruraq: cannot plan persistent resources without compiler IR")
	}
	plan := &persistentResourcePlan{
		packagePath:     path,
		identitiesIR:    make(map[*ValueIR]*GlobalIR),
		parameterIR:     make(map[*ValueIR]*GlobalIR),
		ambiguousIR:     make(map[*ValueIR]bool),
		operationsIR:    make(map[*InstructionIR]*GlobalIR),
		omittedIR:       make(map[*InstructionIR]bool),
		innerIR:         make(map[*InstructionIR]*InstructionIR),
		deltasIR:        make(map[*InstructionIR]*InstructionIR),
		fusedLPMLookups: module.FusedLPMLookups,
		stackPushes:     make(map[*InstructionIR]stackPushPlan),
		stackPopPeeks:   make(map[*InstructionIR]stackPopPeekPlan),
		stackElemLoads:  make(map[*InstructionIR]*InstructionIR),
		redirectFusions: make(map[*InstructionIR]redirectFusionPlan),
	}
	// Resource globals are identity tokens at run time. Record their canonical
	// ValueIR keys up front so downstream loads never need the source-side map.
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, value := range function.Values {
			if value != nil && value.Kind == ValGlobal && isMapDescriptorIR(value.Global, path) {
				plan.identitiesIR[value] = value.Global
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
		global := plan.globalForValueIR(fn, id)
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
				if instruction == nil || plan.omittedIR[instruction] || plan.operationsIR[instruction] != nil {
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
							plan.omittedIR[instruction] = true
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
								plan.operationsIR[instruction] = global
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
						plan.operationsIR[instruction] = global
						plan.markInnerOperationIR(fn, instruction, instruction.Call.Args[0], global)
						if op.kind.kind == ebpf.ArrayOfMaps || op.kind.kind == ebpf.HashOfMaps {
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
								if kind.kind == ebpf.Stack {
									return nil, reject(fn, instruction, "standalone len is unsupported for BPF_MAP_TYPE_STACK; use the LIFO idiom (if len(s) > 0 { v := s[len(s)-1]; ... }) or [N]V for indexed storage")
								}
								if kind.kind != ebpf.Array && kind.kind != ebpf.PerCPUArray && kind.kind != ebpf.ProgramArray {
									return nil, reject(fn, instruction, "len is unsupported for persistent BPF maps")
								}
							}
						}
						continue
					}
					if instruction.Call.Builtin == "delete" {
						if global := resourceFor(fn, instruction.Call.Args[0]); global != nil {
							if kind, ok := mapResourceTypeForGlobal(global, path); ok && kind.kind == ebpf.BloomFilter {
								return nil, reject(fn, instruction, "delete is unsupported for BloomFilter maps")
							}
							if mapInstructionBaseIsOuterIR(fn, instruction, path) {
								return nil, reject(fn, instruction, "map-of-maps outer entries can only be updated from userspace")
							}
							plan.operationsIR[instruction] = global
							plan.markInnerOperationIR(fn, instruction, instruction.Call.Args[0], global)
						}
						continue
					}
					if operation, ok := syncAtomicOperationObject(atomicCallObject(instruction.Call)); ok && operation == atomicAdd {
						if len(instruction.Call.Args) != 0 {
							if address := mapIndexAddressIR(fn, instruction.Call.Args[0]); address != nil && len(address.Args) != 0 {
								if global := resourceFor(fn, address.Args[0]); global != nil {
									plan.operationsIR[instruction] = global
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
					global := plan.globalForInstructionIR(instruction)
					if !isMapDescriptorIR(global, path) {
						continue
					}
					if kind, ok := mapResourceTypeForGlobal(global, path); ok && kind.kind == ebpf.Stack {
						if instruction.Operation == IROpUnOp && instruction.Token == token.MUL {
							if addrVal := fn.Value(instruction.Args[0]); addrVal != nil && addrVal.Kind == ValGlobal {
								continue
							}
						}
						return nil, reject(fn, instruction, "BPF_MAP_TYPE_STACK only supports LIFO push (s = append(s, v)), pop (if len(s) > 0 { v := s[len(s)-1]; s = s[:len(s)-1] }), and peek; use [N]V for indexed storage")
					}
					if kind, ok := mapResourceTypeForGlobal(global, path); ok && kind.kind == ebpf.LPMTrie && instruction.Operation == IROpLookup {
						if !plan.fusedLPMLookups[instruction] {
							return nil, reject(fn, instruction, "direct lookup on map[netip.Prefix]V is not supported; use the canonical descending prefix-walk loop (for bits := addr.BitLen(); bits >= 0; bits-- { ... }) for longest-prefix match")
						}
					}
					if kind, ok := mapResourceTypeForGlobal(global, path); ok && kind.kind == ebpf.PerfEventArray {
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
					if kind, ok := mapResourceTypeForGlobal(global, path); ok && (kind.kind == ebpf.ArrayOfMaps || kind.kind == ebpf.HashOfMaps) {
						if mapInstructionBaseIsOuterIR(fn, instruction, path) && (instruction.Operation == IROpMapUpdate || instruction.Operation == IROpStore) {
							return nil, reject(fn, instruction, "map-of-maps outer entries can only be updated from userspace")
						}
					}
					if kind, ok := mapResourceTypeForGlobal(global, path); ok && kind.kind == ebpf.TaskStorage {
						if key := taskStorageKeyIR(instruction); key != NoValue && staticallyNilResourceKeyIR(fn, key, make(map[ValueID]bool)) {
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
					plan.operationsIR[instruction] = global
					if instruction.Operation != IROpSelect {
						plan.markInnerOperationIR(fn, instruction, mapInstructionBaseIR(fn, instruction), global)
					}
					plan.planMapDeltaIR(fn, instruction, global)
				}
			}
		}
	}
	return plan, nil
}

func (p *persistentResourcePlan) planMapDeltaIR(function *FunctionIR, update *InstructionIR, global *GlobalIR) {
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
	if p.globalForValueIR(function, mapID) != global {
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
	if readMapID == NoValue || p.globalForValueIR(function, readMapID) != global || readKeyID != keyID {
		return
	}
	p.deltasIR[update] = value.Def
}

func (p *persistentResourcePlan) propagateParameterIdentitiesIR(module *ModuleIR) {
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
				if parameter == nil || p.ambiguousIR[parameter] {
					continue
				}
				global := p.globalForValueIR(edge.Caller, edge.Arguments[index])
				if !isMapDescriptorIR(global, p.packagePath) || !resourceAssignableToParameterIR(global, parameter.Type) {
					continue
				}
				if previous := p.parameterIR[parameter]; previous != nil {
					if previous != global {
						delete(p.parameterIR, parameter)
						p.ambiguousIR[parameter] = true
						changed = true
					}
					continue
				}
				p.parameterIR[parameter] = global
				changed = true
			}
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

func (p *persistentResourcePlan) markInnerOperationIR(function *FunctionIR, instruction *InstructionIR, base ValueID, global *GlobalIR) {
	if p == nil || function == nil || instruction == nil || base == NoValue || global == nil {
		return
	}
	outer, ok := mapResourceTypeForGlobal(global, p.packagePath)
	if !ok || (outer.kind != ebpf.ArrayOfMaps && outer.kind != ebpf.HashOfMaps) {
		return
	}
	baseValue := function.Value(base)
	if baseValue == nil {
		return
	}
	if baseKind, ok := mapResourceType(baseValue.Type, p.packagePath); ok &&
		(baseKind.kind == ebpf.ArrayOfMaps || baseKind.kind == ebpf.HashOfMaps) {
		return
	}
	originGlobal, origin := p.outerMapLookupOriginIR(function, base, make(map[ValueID]bool))
	if originGlobal == global && origin != nil {
		p.innerIR[instruction] = origin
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
	return ok && (kind.kind == ebpf.ArrayOfMaps || kind.kind == ebpf.HashOfMaps)
}

func (p *persistentResourcePlan) outerMapLookupOriginIR(function *FunctionIR, id ValueID, seen map[ValueID]bool) (*GlobalIR, *InstructionIR) {
	if p == nil || function == nil || id == NoValue || seen[id] {
		return nil, nil
	}
	seen[id] = true
	defer delete(seen, id)
	value := function.Value(id)
	if value == nil || value.Def == nil {
		return nil, nil
	}
	instruction := value.Def
	switch instruction.Operation {
	case IROpLookup, IROpIndexAddr:
		baseID := firstIRArg(instruction)
		baseValue := function.Value(baseID)
		if baseValue != nil {
			if kind, ok := mapResourceType(baseValue.Type, p.packagePath); ok &&
				(kind.kind == ebpf.ArrayOfMaps || kind.kind == ebpf.HashOfMaps) {
				global := p.globalForValueIR(function, baseID)
				if global != nil {
					return global, instruction
				}
			}
		}
		return p.outerMapLookupOriginIR(function, baseID, seen)
	case IROpExtract:
		if len(instruction.Args) != 0 {
			return p.outerMapLookupOriginIR(function, instruction.Args[0], seen)
		}
	case IROpChangeType, IROpConvert, IROpMultiConvert, IROpPhi:
		var foundGlobal *GlobalIR
		var foundLookup *InstructionIR
		for _, candidate := range instruction.Args {
			global, lookup := p.outerMapLookupOriginIR(function, candidate, seen)
			if global == nil || lookup == nil {
				continue
			}
			if foundGlobal != nil && (foundGlobal != global || foundLookup != lookup) {
				return nil, nil
			}
			foundGlobal, foundLookup = global, lookup
		}
		return foundGlobal, foundLookup
	case IROpUnOp:
		if instruction.Token != token.MUL || len(instruction.Args) == 0 {
			return nil, nil
		}
		addressID := instruction.Args[0]
		// A map-of-maps index is an address in MIR and its load is the
		// actual outer lookup result. Preserve that origin so subsequent
		// accesses through a local inner-map variable can use the inner map
		// template instead of trying to lower the load as another outer op.
		if global, lookup := p.outerMapLookupOriginIR(function, addressID, seen); global != nil && lookup != nil {
			return global, lookup
		}
		address := function.Value(addressID)
		if address == nil {
			return nil, nil
		}
		for _, block := range function.Blocks {
			if block == nil {
				continue
			}
			for _, user := range block.Instructions {
				if user != nil && user.Operation == IROpStore && len(user.Args) >= 2 && user.Args[0] == addressID {
					if global, lookup := p.outerMapLookupOriginIR(function, user.Args[1], seen); global != nil {
						return global, lookup
					}
				}
			}
		}
	}
	return nil, nil
}

// handlesIR reports whether a MIR instruction belongs to a persistent map
// operation. IDs are resolved in the instruction's owning function.
func (p *persistentResourcePlan) handlesIR(i *InstructionIR) bool {
	if p == nil || i == nil || i.Block == nil || i.Block.Function == nil {
		return false
	}
	if p.omittedIR[i] || p.operationsIR[i] != nil {
		return true
	}
	fn := i.Block.Function
	resource := func(id ValueID) bool {
		global := p.globalForValueIR(fn, id)
		if global == nil {
			return false
		}
		_, ok := mapResourceTypeForGlobal(global, p.packagePath)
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
		_, mapOperation := resolveMapOperationIR(mapOperationFunctionIR(i.Call), p.packagePath)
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
func (b *backend) lowerResourceInstructionIR(instruction *InstructionIR) error {
	p := b.goMaps.persistent
	if p == nil || instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return FormatError("persistent BPF resource instruction has no MIR plan")
	}
	if p.omittedIR[instruction] {
		return nil
	}
	irGlobal := p.globalForInstructionIR(instruction)
	if irGlobal == nil {
		return FormatError("persistent BPF resource instruction %d has no planned global", instruction.Operation)
	}
	r, ok := b.mapResources[irGlobal.Name]
	if !ok {
		return FormatError("missing BPF resource declaration %q", irGlobal.Name)
	}
	if r.kind == ebpf.ProgramArray {
		switch instruction.Operation {
		case IROpIndex, IROpIndexAddr:
			// ProgramArray indices are verifier-side function targets, not
			// runtime map values. A normal lookup is invalid for this map type.
			return nil
		case IROpUnOp:
			if instruction.Token == token.MUL {
				if _, _, element := programArrayElementIR(instruction.Block.Function, instruction.ID, p.packagePath); element {
					return nil
				}
			}
		}
	}
	if r.kind == ebpf.TaskStorage {
		return b.lowerTaskStorageResourceInstructionIR(instruction, r)
	}
	if pushPlan, isPush := p.stackPushes[instruction]; isPush {
		return b.lowerNativeStackPushIR(instruction, r, pushPlan)
	}
	if popPeekPlan, isPopPeek := p.stackPopPeeks[instruction]; isPopPeek {
		return b.lowerNativeStackPopPeekIfIR(instruction, r, popPeekPlan)
	}
	if ifInst, isElemLoad := p.stackElemLoads[instruction]; isElemLoad {
		return b.lowerNativeStackElemLoadIR(instruction, r, ifInst)
	}
	if redirPlan, isRedir := p.redirectFusions[instruction]; isRedir {
		return b.lowerFusedRedirectIR(instruction, r, redirPlan)
	}
	if r.kind == ebpf.LPMTrie && (instruction.Operation == IROpLookup || instruction.Operation == IROpMapUpdate ||
		(instruction.Operation == IROpCall && instruction.Call != nil && instruction.Call.Builtin == "delete")) {
		return b.lowerNativeLPMResourceIR(instruction, r)
	}
	if r.kind == ebpf.BloomFilter && (instruction.Operation == IROpLookup || instruction.Operation == IROpMapUpdate) {
		return b.lowerNativeBloomResourceIR(instruction, r)
	}
	if r.kind == ebpf.PerfEventArray && (instruction.Operation == IROpSend || instruction.Operation == IROpSelect) {
		return b.lowerNativePerfSendIR(instruction, r)
	}
	// A package-level map global is represented in MIR as a pointer load. It
	// has no BPF runtime representation, including when the map is an outer
	// map-of-maps. Handle it before dispatching actual outer lookups below.
	if instruction.Operation == IROpUnOp && instruction.Token == token.MUL && len(instruction.Args) != 0 {
		address := instruction.Block.Function.Value(instruction.Args[0])
		if address != nil && address.Kind == ValGlobal && isMapDescriptorIR(address.Global, p.packagePath) {
			return nil
		}
	}
	innerIR := p.innerIR[instruction]
	if r.innerMap != nil && innerIR != nil && instruction.Operation == IROpUnOp && instruction.Token == token.MUL {
		if instruction.ID != NoValue {
			offset, exists := b.tuplePtrSlotsIR[innerIR]
			if !exists {
				return FormatError("inner map handle has no outer lookup storage")
			}
			b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord))
			return b.storeValueIR(instruction.ID, asm.R0)
		}
	}
	if r.innerMap != nil {
		if innerIR == nil {
			switch instruction.Operation {
			case IROpCall, IROpLookup, IROpIndexAddr:
				return b.lowerOuterLookupIR(instruction, r)
			default:
				return FormatError("unsupported outer map-of-maps lookup")
			}
		}
		r = *r.innerMap
	}
	fn := instruction.Block.Function
	var key, value, result, present ValueID
	var remove, indexAddress bool
	switch instruction.Operation {
	case IROpSelect:
		if instruction.Select == nil || len(instruction.Select.States) != 1 || instruction.Select.Blocking {
			return FormatError("ring buffer requires a single send case with default")
		}
		if instruction.Select.States[0].Dir != types.SendOnly && r.kind != ebpf.Queue {
			return FormatError("cannot receive from a BPF ring buffer")
		}
		if r.kind == ebpf.Queue {
			return b.lowerQueueSelect(instruction, r)
		}
		return b.lowerRingSend(instruction, r)
	case IROpLookup:
		if len(instruction.Args) < 2 {
			return FormatError("map lookup has incomplete MIR operands")
		}
		key = instruction.Args[1]
		if instruction.CommaOk {
			result, present = resourceExtractsIR(fn, instruction)
		} else {
			result = instruction.ID
		}
	case IROpMapUpdate:
		if len(instruction.Args) < 3 {
			return FormatError("map update has incomplete MIR operands")
		}
		key, value = instruction.Args[1], instruction.Args[2]
	case IROpCall:
		if instruction.Call == nil {
			return FormatError("persistent map call has no MIR call data")
		}
		if operation, ok := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), p.packagePath); ok &&
			operation.op == mapOpUpdate && (r.kind == ebpf.Array || r.kind == ebpf.PerCPUArray) {
			return b.lowerSimpleMapCallIR(instruction, r, operation, b.resourceScratch)
		}
		if _, ok := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), p.packagePath); ok {
			return b.lowerMapCallIR(instruction, b.resourceScratch)
		}
		if operation, ok := syncAtomicOperationObject(atomicCallObject(instruction.Call)); ok && operation == atomicAdd {
			return b.lowerArrayAddIR(instruction, r)
		}
		if instruction.Call.Builtin == "len" && len(instruction.Call.Args) == 1 {
			b.emit(asm.LoadImm(asm.R0, int64(r.maxEntries), asm.DWord))
			return b.storeIR(instruction.ID, asm.R0)
		}
		if instruction.Call.Builtin == "delete" && len(instruction.Call.Args) == 2 {
			key, remove = instruction.Call.Args[1], true
		} else {
			return FormatError("unsupported persistent map call")
		}
	case IROpUnOp:
		if instruction.Token != token.MUL || len(instruction.Args) == 0 {
			return FormatError("unsupported persistent map dereference")
		}
		address := fn.Value(instruction.Args[0])
		if address != nil && address.Kind == ValGlobal && isMapDescriptorIR(address.Global, p.packagePath) {
			// A method call on an addressable package-level map can produce a
			// receiver dereference in MIR. The map is a compile-time resource
			// identity, so the receiver load itself has no BPF instruction.
			return nil
		}
		if address == nil || address.Def == nil || address.Def.Operation != IROpIndexAddr || len(address.Def.Args) < 2 {
			return FormatError("map value dereference has no index address")
		}
		key, result = address.Def.Args[1], instruction.ID
	case IROpIndexAddr:
		if len(instruction.Args) < 2 {
			return FormatError("map index address has incomplete MIR operands")
		}
		key, result, indexAddress = instruction.Args[1], instruction.ID, true
	case IROpStore:
		if len(instruction.Args) < 2 {
			return FormatError("map store has incomplete MIR operands")
		}
		address := fn.Value(instruction.Args[0])
		if address == nil || address.Def == nil || address.Def.Operation != IROpIndexAddr || len(address.Def.Args) < 2 {
			return FormatError("map store has no index address")
		}
		key, value = address.Def.Args[1], instruction.Args[1]
	default:
		return FormatError("unsupported BPF resource operation %d", instruction.Operation)
	}
	if r.hasKptr && !indexAddress {
		return FormatError("Kptr map values cannot be copied")
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	s := b.resourceScratch
	if err := b.materializeMapOperandIR(key, r.keyType, s.key); err != nil {
		return err
	}
	args := func() {
		if innerIR == nil {
			b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(r.name))
		} else {
			b.emit(asm.LoadMem(asm.R1, asm.R10, b.tuplePtrSlotsIR[innerIR], asm.DWord))
		}
		b.emit(asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(s.key)))
	}
	update := func(flags int32) {
		args()
		b.emit(asm.Mov.Reg(asm.R3, asm.R10), asm.Add.Imm(asm.R3, int32(s.value)), asm.Mov.Imm(asm.R4, flags), kernelHelperInstruction(asm.FnMapUpdateElem))
	}
	if remove {
		args()
		b.emit(kernelHelperInstruction(asm.FnMapDeleteElem))
		return nil
	}
	if op := p.deltasIR[instruction]; op != nil {
		if r.valueSize != 4 && r.valueSize != 8 {
			return FormatError("atomic BPF map updates require 32-bit or 64-bit integers")
		}
		size := asmSize(r.valueSize)
		if len(op.Args) < 2 {
			return FormatError("planned atomic map update has no delta operand")
		}
		if err := b.loadValueIR(op.Args[1], asm.R0); err != nil {
			return err
		}
		if op.Token == token.SUB {
			b.emit(asm.Neg.Reg(asm.R0, asm.R0))
		}
		b.emit(asm.StoreMem(asm.R10, s.value, asm.R0, size))
		hit, done := b.newLabel("counter_hit"), b.newLabel("counter_done")
		args()
		b.emit(kernelHelperInstruction(asm.FnMapLookupElem), asm.JNE.Imm(asm.R0, 0, hit))
		if r.kind != ebpf.Array && r.kind != ebpf.PerCPUArray {
			// Insert the initial delta only if absent. A competing insertion
			// requires exactly one more lookup to apply our increment.
			update(bpfMapUpdateNoExist)
			b.emit(asm.JNE.Imm(asm.R0, -int32(linuxErrnoEEXIST), done))
			args()
			b.emit(kernelHelperInstruction(asm.FnMapLookupElem))
		}
		b.emit(asm.JEq.Imm(asm.R0, 0, done))
		b.mark(hit)
		b.emit(asm.LoadMem(asm.R1, asm.R10, s.value, size))
		switch r.kind {
		case ebpf.PerCPUArray, ebpf.PerCPUHash, ebpf.LRUCPUHash:
			b.emit(asm.LoadMem(asm.R2, asm.R0, 0, size), asm.Add.Reg(asm.R1, asm.R2), asm.StoreMem(asm.R0, 0, asm.R1, size))
		default:
			b.emit(asm.StoreXAdd(asm.R0, asm.R1, size))
		}
		b.mark(done)
		return nil
	}
	if value != NoValue {
		if r.timeValue {
			if err := b.loadTimeNanos(fn.Value(value), asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R10, s.value, asm.R0, asm.DWord))
		} else if r.pointerValue {
			if err := b.materializePointerMapValueIR(value, r.valueType, r.valueSize, s.value); err != nil {
				return err
			}
		} else {
			if err := b.materializeMapOperandIR(value, r.valueType, s.value); err != nil {
				return err
			}
		}
		update(bpfMapUpdateAny)
		return nil
	}
	args()
	b.emit(kernelHelperInstruction(asm.FnMapLookupElem))
	if indexAddress {
		if b.scratchNilLabel == "" {
			b.scratchNilLabel = b.newLabel("map_array_lookup_failed")
		}
		b.emit(asm.JEq.Imm(asm.R0, 0, b.scratchNilLabel))
		return b.storeValueIR(result, asm.R0)
	}
	miss, done := b.newLabel("map_absent"), b.newLabel("map_result")
	b.emit(asm.JEq.Imm(asm.R0, 0, miss))
	if result != NoValue {
		switch {
		case r.pointerValue:
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		case r.timeValue:
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, asm.DWord))
			if err := b.storeTimeNanos(result, asm.R0); err != nil {
				return err
			}
		case isScalar(r.valueType):
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, asmSize(r.valueSize)))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		default:
			storage, ok := b.aggregateStorageForIR(result)
			if !ok {
				return FormatError("map lookup result has no IR aggregate storage")
			}
			b.emit(asm.Mov.Reg(asm.R1, asm.R0))
			if err := b.copyCanonicalFields(r.valueType, asm.R1, 0, storage.offset); err != nil {
				return err
			}
		}
	}
	if present != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 1))
		if err := b.storeValueIR(present, asm.R0); err != nil {
			return err
		}
	}
	b.emit(asm.Ja.Label(done))
	b.mark(miss)
	if result != NoValue {
		switch {
		case r.pointerValue:
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		case r.timeValue:
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeTimeNanos(result, asm.R0); err != nil {
				return err
			}
		case isScalar(r.valueType):
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		default:
			storage, ok := b.aggregateStorageForIR(result)
			if !ok {
				return FormatError("map lookup result has no IR aggregate storage")
			}
			b.zeroMemory(storage.offset, r.valueSize)
		}
	}
	if present != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		if err := b.storeValueIR(present, asm.R0); err != nil {
			return err
		}
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerTaskStorageResourceInstructionIR(instruction *InstructionIR, resource mapResource) error {
	if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return FormatError("TaskStorage operation has no MIR instruction")
	}
	function := instruction.Block.Function
	var key, value, result, present ValueID
	remove := false
	switch instruction.Operation {
	case IROpLookup:
		if len(instruction.Args) < 2 {
			return FormatError("TaskStorage lookup has incomplete MIR operands")
		}
		key = instruction.Args[1]
		if instruction.CommaOk {
			result, present = resourceExtractsIR(function, instruction)
		} else {
			result = instruction.ID
		}
	case IROpMapUpdate:
		if len(instruction.Args) < 3 {
			return FormatError("TaskStorage update has incomplete MIR operands")
		}
		key, value = instruction.Args[1], instruction.Args[2]
	case IROpCall:
		if instruction.Call == nil || instruction.Call.Builtin != "delete" || len(instruction.Call.Args) != 2 {
			return FormatError("unsupported TaskStorage call")
		}
		key, remove = instruction.Call.Args[1], true
	case IROpUnOp:
		if instruction.Token != token.MUL || len(instruction.Args) == 0 {
			return FormatError("unsupported TaskStorage dereference")
		}
		if global := resourceGlobalFromValueIR(function, instruction.Args[0], make(map[ValueID]bool)); global != nil && global.Name == resource.name {
			// The package-level TaskStorage value is a compile-time map identity.
			return nil
		}
		return FormatError("TaskStorage dereference has no supported map identity")
	default:
		return FormatError("unsupported TaskStorage operation %d", instruction.Operation)
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	if remove {
		if err := b.loadIR(key, asm.R2); err != nil {
			return err
		}
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.name), kernelHelperInstruction(asm.FnTaskStorageDelete))
		return nil
	}
	if value != NoValue {
		if resource.timeValue {
			if err := b.loadTimeNanos(function.Value(value), asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R10, b.resourceScratch.value, asm.R0, asm.DWord))
		} else if resource.pointerValue {
			if err := b.materializePointerMapValueIR(value, resource.valueType, resource.valueSize, b.resourceScratch.value); err != nil {
				return err
			}
		} else if err := b.materializeMapOperandIR(value, resource.valueType, b.resourceScratch.value); err != nil {
			return err
		}
		if err := b.loadIR(key, asm.R2); err != nil {
			return err
		}
		updateDone := b.newLabel("task_storage_update_done")
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.name),
			asm.Mov.Reg(asm.R3, asm.R10), asm.Add.Imm(asm.R3, int32(b.resourceScratch.value)),
			asm.Mov.Imm(asm.R4, bpfLocalStorageGetCreate), kernelHelperInstruction(asm.FnTaskStorageGet),
			asm.JEq.Imm(asm.R0, 0, updateDone))
		if isScalar(resource.valueType) {
			b.emit(asm.LoadMem(asm.R1, asm.R10, b.resourceScratch.value, asmSize(resource.valueSize)), asm.StoreMem(asm.R0, 0, asm.R1, asmSize(resource.valueSize)))
		} else if err := b.copyCanonicalFields(resource.valueType, asm.R10, int(b.resourceScratch.value), 0); err != nil {
			return err
		}
		b.mark(updateDone)
		return nil
	}
	if err := b.loadIR(key, asm.R2); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.name), asm.Mov.Imm(asm.R3, 0), asm.Mov.Imm(asm.R4, 0), kernelHelperInstruction(asm.FnTaskStorageGet))
	miss, done := b.newLabel("task_storage_absent"), b.newLabel("task_storage_result")
	b.emit(asm.JEq.Imm(asm.R0, 0, miss))
	if result != NoValue {
		if resource.pointerValue {
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		} else if resource.timeValue {
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, asm.DWord))
			if err := b.storeTimeNanos(result, asm.R0); err != nil {
				return err
			}
		} else if isScalar(resource.valueType) {
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, asmSize(resource.valueSize)))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		} else if storage, ok := b.aggregateStorageForIR(result); ok {
			b.emit(asm.Mov.Reg(asm.R1, asm.R0))
			if err := b.copyCanonicalFields(resource.valueType, asm.R1, 0, storage.offset); err != nil {
				return err
			}
		}
	}
	if present != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 1))
		if err := b.storeValueIR(present, asm.R0); err != nil {
			return err
		}
	}
	b.emit(asm.Ja.Label(done))
	b.mark(miss)
	if result != NoValue {
		if resource.pointerValue || isScalar(resource.valueType) {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		} else if resource.timeValue {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeTimeNanos(result, asm.R0); err != nil {
				return err
			}
		} else if storage, ok := b.aggregateStorageForIR(result); ok {
			b.zeroMemory(storage.offset, storage.size)
		}
	}
	if present != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		if err := b.storeValueIR(present, asm.R0); err != nil {
			return err
		}
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerOuterLookupIR(instruction *InstructionIR, resource mapResource) error {
	if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return FormatError("outer map lookup has no MIR instruction")
	}
	var key ValueID
	switch instruction.Operation {
	case IROpCall:
		if instruction.Call == nil || len(instruction.Call.Args) < 2 {
			return FormatError("outer map lookup has incomplete call operands")
		}
		key = instruction.Call.Args[1]
	case IROpLookup, IROpIndexAddr:
		if len(instruction.Args) < 2 {
			return FormatError("outer map lookup has incomplete MIR operands")
		}
		key = instruction.Args[1]
	default:
		return FormatError("unsupported outer map lookup operation")
	}
	if err := b.materializeMapOperandIR(key, resource.keyType, b.resourceScratch.key); err != nil {
		return err
	}
	offset, hasPointer := b.tuplePtrSlotsIR[instruction]
	if hasPointer {
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.name), asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.resourceScratch.key)), kernelHelperInstruction(asm.FnMapLookupElem),
			asm.StoreMem(asm.R10, offset, asm.R0, asm.DWord))
	} else {
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.name), asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.resourceScratch.key)), kernelHelperInstruction(asm.FnMapLookupElem))
		if err := b.storeValueIR(instruction.ID, asm.R0); err != nil {
			return err
		}
	}
	_, present := resourceExtractsIR(instruction.Block.Function, instruction)
	if present == NoValue {
		return nil
	}
	miss, done := b.valueLabelIR(instruction.ID, "outer_map_absent"), b.valueLabelIR(instruction.ID, "outer_map_done")
	b.emit(asm.JEq.Imm(asm.R0, 0, miss), asm.Mov.Imm(asm.R0, 1))
	if err := b.storeValueIR(present, asm.R0); err != nil {
		return err
	}
	b.emit(asm.Ja.Label(done))
	b.mark(miss)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	if err := b.storeValueIR(present, asm.R0); err != nil {
		return err
	}
	b.mark(done)
	return nil
}

func resourceExtractsIR(function *FunctionIR, instruction *InstructionIR) (ValueID, ValueID) {
	if function == nil || instruction == nil || instruction.ID == NoValue {
		return NoValue, NoValue
	}
	result := function.Value(instruction.ID)
	if result == nil {
		return NoValue, NoValue
	}
	var value, okValue ValueID
	for _, user := range result.Users {
		if user == nil || user.Operation != IROpExtract {
			continue
		}
		switch user.FieldIdx {
		case 0:
			value = user.ID
		case 1:
			okValue = user.ID
		}
	}
	return value, okValue
}

func mapIndexAddressIR(function *FunctionIR, id ValueID) *InstructionIR {
	seen := make(map[ValueID]bool)
	for id != NoValue && !seen[id] {
		seen[id] = true
		value := function.Value(id)
		if value == nil || value.Def == nil {
			return nil
		}
		instruction := value.Def
		switch instruction.Operation {
		case IROpIndexAddr:
			return instruction
		case IROpChangeType, IROpConvert, IROpMultiConvert, IROpUnOp:
			if len(instruction.Args) == 0 {
				return nil
			}
			id = instruction.Args[0]
		default:
			return nil
		}
	}
	return nil
}

func (b *backend) lowerArrayAddIR(call *InstructionIR, resource mapResource) error {
	if call == nil || call.Call == nil || len(call.Call.Args) != 2 || call.Block == nil || call.Block.Function == nil {
		return FormatError("atomic array Add has invalid MIR operands")
	}
	function := call.Block.Function
	address := function.Value(call.Call.Args[0])
	index := mapIndexAddressIR(function, call.Call.Args[0])
	callee := atomicCallObject(call.Call)
	if address == nil || index == nil || len(index.Args) < 2 || callee == nil {
		return FormatError("atomic array Add requires indexed array storage")
	}
	storage, _, delta, err := atomicStorageIR(callee, address.Type, b.sizes)
	if err != nil {
		return err
	}
	if delta != 0 || b.sizes.Sizeof(storage) != 8 || resource.valueSize != 8 {
		return FormatError("atomic array Add requires an aligned 64-bit integer")
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	if err := b.materializeMapOperandIR(index.Args[1], resource.keyType, b.resourceScratch.key); err != nil {
		return err
	}
	done := b.newLabel("array_add_done")
	b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.name), asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(b.resourceScratch.key)), kernelHelperInstruction(asm.FnMapLookupElem), asm.JEq.Imm(asm.R0, 0, done))
	if err := b.loadIR(call.Call.Args[1], asm.R1); err != nil {
		return err
	}
	if !atomicCallResultUsed(b, call) {
		b.emit(asm.StoreXAdd(asm.R0, asm.R1, asm.DWord))
	} else {
		fetch := asm.FetchAdd.Mem(asm.R0, asm.R1, asm.DWord, 0)
		fetch.Constant = int64(asm.FetchAdd >> 8)
		b.emit(asm.Mov.Reg(asm.R2, asm.R1), fetch, asm.Add.Reg(asm.R1, asm.R2), asm.Mov.Reg(asm.R0, asm.R1))
	}
	b.mark(done)
	if atomicCallResultUsed(b, call) {
		return b.storeValueIR(call.ID, asm.R0)
	}
	return nil
}

func (p *persistentResourcePlan) globalForInstructionIR(instruction *InstructionIR) *GlobalIR {
	if p == nil || instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return nil
	}
	if global := p.operationsIR[instruction]; global != nil {
		return global
	}
	function := instruction.Block.Function
	resource := func(id ValueID) *GlobalIR {
		return p.globalForValueIR(function, id)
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
			if global, _ := p.outerMapLookupOriginIR(function, instruction.ID, make(map[ValueID]bool)); global != nil {
				return global
			}
			return p.globalForValueIR(function, instruction.Args[0])
		}
	case IROpStore:
		if len(instruction.Args) != 0 {
			return p.globalForValueIR(function, instruction.Args[0])
		}
	case IROpCall:
		if instruction.Call != nil {
			if instruction.Call.Builtin == "delete" && len(instruction.Call.Args) == 2 {
				return resource(instruction.Call.Args[0])
			}
			if _, ok := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), p.packagePath); ok && len(instruction.Call.Args) != 0 {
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

func (p *persistentResourcePlan) globalForValueIR(function *FunctionIR, id ValueID) *GlobalIR {
	if p == nil || function == nil || id == NoValue {
		return nil
	}
	if value := function.Value(id); value != nil {
		if value.Global != nil {
			return value.Global
		}
		if p.ambiguousIR[value] {
			return nil
		}
		if global := p.parameterIR[value]; global != nil {
			return global
		}
		if global := p.identitiesIR[value]; global != nil {
			return global
		}
	}
	if global := resourceGlobalFromValueIR(function, id, make(map[ValueID]bool)); global != nil {
		return global
	}
	global, _ := p.outerMapLookupOriginIR(function, id, make(map[ValueID]bool))
	return global
}

func resourceGlobalFromValueIR(function *FunctionIR, id ValueID, seen map[ValueID]bool) *GlobalIR {
	if function == nil || id == NoValue || seen[id] {
		return nil
	}
	seen[id] = true
	defer delete(seen, id)
	value := function.Value(id)
	if value == nil {
		return nil
	}
	if value.Global != nil {
		return value.Global
	}
	if value.Def == nil {
		return nil
	}
	instruction := value.Def
	switch instruction.Operation {
	case IROpChangeType, IROpConvert, IROpMultiConvert, IROpUnOp, IROpIndexAddr, IROpLookup, IROpMapUpdate:
		return resourceGlobalFromValueIR(function, firstIRArg(instruction), seen)
	case IROpExtract:
		return resourceGlobalFromValueIR(function, firstIRArg(instruction), seen)
	case IROpPhi:
		var identity *GlobalIR
		for _, argument := range instruction.Args {
			global := resourceGlobalFromValueIR(function, argument, seen)
			if global == nil || identity != nil && identity != global {
				return nil
			}
			identity = global
		}
		return identity
	}
	return nil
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

func (p *persistentResourcePlan) planStackOpsIR(module *ModuleIR) error {
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		stackGlobalOf := func(id ValueID) *GlobalIR {
			g := p.globalForValueIR(fn, id)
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
				if inst == nil || p.omittedIR[inst] {
					continue
				}
				// 1. Push: *s = append(*s, v)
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
								p.stackPushes[inst] = stackPushPlan{global: g, value: elemVal}
								p.operationsIR[inst] = g
								p.omittedIR[appendCall] = true
								if lv := fn.Value(appendCall.Call.Args[0]); lv != nil && lv.Def != nil {
									p.omittedIR[lv.Def] = true
								}
								for _, ti := range tempInstrs {
									p.omittedIR[ti] = true
								}
							}
						}
					}
					continue
				}
				// 2. Pop / Peek: if len(s) > 0 { v := s[len(s)-1]; [s = s[:len(s)-1]] }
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
					p.stackPopPeeks[inst] = stackPopPeekPlan{global: g, isPop: isPop, elemLoad: elemLoad}
					p.stackElemLoads[elemLoad] = inst
					p.operationsIR[inst] = g
					p.operationsIR[elemLoad] = g
					for _, ci := range condInstrs {
						p.omittedIR[ci] = true
					}
					for _, li := range loadInstrs {
						p.omittedIR[li] = true
					}
					for _, pi := range popInstrs {
						p.omittedIR[pi] = true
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

func (p *persistentResourcePlan) planRedirectMapOpsIR(module *ModuleIR, path string) error {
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
				global:    g,
				key:       keyID,
				isDev:     isDev,
				isMsg:     isMsg,
				redirCall: redirCall,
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
				plan.fallback = fTerm.Args[0]
			} else {
				plan.ingress = redirCall.Call.Args[2]
				if len(falseBlk.Instructions) == 1 && falseBlk.Instructions[0].Operation == IROpReturn && len(falseBlk.Instructions[0].Args) == 1 {
					if c, ok := constantInt64IR(fn, falseBlk.Instructions[0].Args[0]); ok && c == verdictDrop {
						plan.falseDrop = true
					}
				}
			}
			p.redirectFusions[ifInst] = plan
			p.operationsIR[ifInst] = g
			p.omittedIR[redirCall] = true
			if len(trueBlk.Instructions) > 0 {
				if tRet := trueBlk.Instructions[len(trueBlk.Instructions)-1]; tRet.Operation == IROpReturn && len(tRet.Args) == 1 && tRet.Args[0] == redirCall.ID {
					p.omittedIR[tRet] = true
				}
			}
			for _, oi := range lookupOmitted {
				p.omittedIR[oi] = true
			}
		}
	}
	return nil
}

func (p *persistentResourcePlan) matchRedirectLookupIR(fn *FunctionIR, valID, condID ValueID, isDev bool) (*GlobalIR, ValueID, []*InstructionIR) {
	v := fn.Value(valID)
	if v == nil || v.Def == nil {
		return nil, NoValue, nil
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
			g := p.globalForValueIR(fn, lkVal.Def.Args[0])
			if g != nil && g.NativeMapKind == wantMapKind {
				cv := fn.Value(condID)
				if cv != nil && cv.Def != nil && cv.Def.Operation == IROpExtract && cv.Def.FieldIdx == 1 && len(cv.Def.Args) == 1 && cv.Def.Args[0] == lkVal.ID {
					omitted := []*InstructionIR{v.Def, lkVal.Def, cv.Def}
					if mv := fn.Value(lkVal.Def.Args[0]); mv != nil && mv.Def != nil && mv.Def.Operation == IROpUnOp && mv.Def.Token == token.MUL {
						omitted = append(omitted, mv.Def)
					}
					return g, lkVal.Def.Args[1], omitted
				}
			}
		}
	}
	// Array form: v = *(&g[key]), or copied through a local alloc for structs like net.Interface.
	if v.Def.Operation == IROpUnOp && v.Def.Token == token.MUL && len(v.Def.Args) == 1 {
		var extraOmitted []*InstructionIR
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
			g := p.globalForValueIR(fn, addrVal.Def.Args[0])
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

func (b *backend) lowerNativeStackPushIR(_ *InstructionIR, r mapResource, push stackPushPlan) error {
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	s := b.resourceScratch
	if err := b.materializeMapOperandIR(push.value, r.valueType, s.value); err != nil {
		return err
	}
	registers, err := currentBPF.helper.arguments(3)
	if err != nil {
		return err
	}
	b.emit(
		asm.LoadMapPtr(registers[0], 0).WithReference(r.name),
		asm.Mov.Reg(registers[1], asm.R10),
		asm.Add.Imm(registers[1], int32(s.value)),
		asm.Mov.Imm(registers[2], 0),
		kernelHelperInstruction(asm.FnMapPushElem),
	)
	return nil
}

func (b *backend) lowerNativeStackPopPeekIfIR(ifInst *InstructionIR, r mapResource, plan stackPopPeekPlan) error {
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	slot, ok := b.stackPopSlots[ifInst]
	if !ok {
		var err error
		slot, err = b.allocate(r.valueSize)
		if err != nil {
			return err
		}
		b.stackPopSlots[ifInst] = slot
	}
	registers, err := currentBPF.helper.arguments(2)
	if err != nil {
		return err
	}
	helper := asm.FnMapPeekElem
	if plan.isPop {
		helper = asm.FnMapPopElem
	}
	b.emit(
		asm.LoadMapPtr(registers[0], 0).WithReference(r.name),
		asm.Mov.Reg(registers[1], asm.R10),
		asm.Add.Imm(registers[1], int32(slot)),
		kernelHelperInstruction(helper),
		asm.JEq.Imm(currentBPF.helper.resultRegister, 0, b.edgeTargetIR(ifInst.Block, ifInst.Targets[0])),
		asm.Ja.Label(b.edgeTargetIR(ifInst.Block, ifInst.Targets[1])),
	)
	return nil
}

func (b *backend) lowerNativeStackElemLoadIR(elemLoad *InstructionIR, r mapResource, ifInst *InstructionIR) error {
	slot, ok := b.stackPopSlots[ifInst]
	if !ok {
		return FormatError("BPF_MAP_TYPE_STACK pop/peek slot was not allocated")
	}
	if isScalar(r.valueType) {
		b.emit(asm.LoadMem(asm.R0, asm.R10, slot, b.scalarSize(r.valueType)))
		b.normalize(asm.R0, r.valueType)
		return b.storeIR(elemLoad.ID, asm.R0)
	}
	dst, ok := b.aggregateStorageForIR(elemLoad.ID)
	if !ok {
		return FormatError("BPF_MAP_TYPE_STACK aggregate element has no storage")
	}
	b.emit(
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(slot)),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(dst.offset)),
	)
	return b.copyMemory(r.valueType, asm.R1, asm.R2)
}

func (b *backend) lowerFusedRedirectIR(ifInst *InstructionIR, r mapResource, plan redirectFusionPlan) error {
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	if plan.isDev {
		if !b.entry || b.contract.kind != ebpf.XDP {
			return FormatError("XDP.Redirect requires an XDP entry contract")
		}
		registers, err := currentBPF.helper.arguments(3)
		if err != nil {
			return err
		}
		if err := b.loadIR(plan.key, registers[1]); err != nil {
			return err
		}
		b.normalize(registers[1], types.Typ[types.Uint32])
		fallbackVal := b.irValue(plan.fallback)
		if err := b.loadIR(plan.fallback, registers[2]); err != nil {
			return err
		}
		b.emitVerdictABITranslation(registers[2], fallbackVal)
		b.emit(
			asm.LoadMapPtr(registers[0], 0).WithReference(r.name),
			kernelHelperInstruction(asm.FnRedirectMap),
		)
		b.normalize(currentBPF.helper.resultRegister, types.Typ[types.Uint32])
		b.emit(asm.Return())
		return nil
	}
	// SockMap / SockHash redirect for SKSKB or SocketMessage.
	wantKind := ebpf.SkSKB
	helper := asm.FnSkRedirectMap
	if r.kind == ebpf.SockHash {
		helper = asm.FnSkRedirectHash
	}
	if plan.isMsg {
		wantKind = ebpf.SkMsg
		helper = asm.FnMsgRedirectMap
		if r.kind == ebpf.SockHash {
			helper = asm.FnMsgRedirectHash
		}
	}
	if !b.entry || b.contract.kind != wantKind || b.contextSlot == 0 {
		return FormatError("socket Redirect requires the matching SKSKB or SocketMessage entry contract")
	}
	registers, err := currentBPF.helper.arguments(4)
	if err != nil {
		return err
	}
	if r.kind == ebpf.SockHash {
		s := b.resourceScratch
		if err := b.materializeMapOperandIR(plan.key, r.keyType, s.key); err != nil {
			return err
		}
		b.emit(asm.Mov.Reg(registers[2], asm.R10), asm.Add.Imm(registers[2], int32(s.key)))
	} else {
		if err := b.loadIR(plan.key, registers[2]); err != nil {
			return err
		}
		b.normalize(registers[2], types.Typ[types.Uint32])
	}
	if err := b.loadIR(plan.ingress, registers[3]); err != nil {
		return err
	}
	b.normalize(registers[3], types.Typ[types.Bool])
	b.emit(
		asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord),
		asm.LoadMapPtr(registers[1], 0).WithReference(r.name),
		kernelHelperInstruction(helper),
	)
	if plan.falseDrop {
		b.emit(asm.Return())
		return nil
	}
	b.emit(
		asm.JEq.Imm(currentBPF.helper.resultRegister, 0, b.edgeLabelIR(ifInst.Block, ifInst.Targets[1])),
		asm.Return(),
	)
	return nil
}

func (b *backend) lowerNativeLPMResourceIR(instruction *InstructionIR, r mapResource) error {
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	s := b.resourceScratch
	var keyID ValueID
	var helper asm.BuiltinFunc
	isUpdate := false
	isDelete := false
	switch instruction.Operation {
	case IROpLookup:
		keyID = instruction.Args[1]
		helper = asm.FnMapLookupElem
	case IROpMapUpdate:
		keyID = instruction.Args[1]
		helper = asm.FnMapUpdateElem
		isUpdate = true
		if err := b.materializeMapOperandIR(instruction.Args[2], r.valueType, s.value); err != nil {
			return err
		}
	case IROpCall:
		keyID = instruction.Call.Args[1]
		helper = asm.FnMapDeleteElem
		isDelete = true
	default:
		return FormatError("unsupported LPMTrie operation")
	}
	key := b.irValue(keyID)
	if key == nil {
		return FormatError("LPMTrie key is missing from MIR")
	}
	if err := b.loadAggregateAddress(key, asm.R1); err != nil {
		return err
	}
	invalid := b.valueLabelIR(instruction.ID, "lpm_invalid")
	done := b.valueLabelIR(instruction.ID, "lpm_done")
	b.emit(asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte), asm.JEq.Imm(asm.R0, netipKindInvalid, invalid))
	if isNetipPrefixType(key.Type) {
		b.emit(asm.LoadMem(asm.R2, asm.R1, netipPrefixOffset, asm.Byte), asm.JEq.Imm(asm.R2, 0, invalid), asm.Sub.Imm(asm.R2, 1))
	} else {
		ready := b.valueLabelIR(instruction.ID, "lpm_addr_width")
		b.emit(asm.Mov.Imm(asm.R2, 32), asm.JEq.Imm(asm.R0, netipKindV4, ready), asm.Mov.Imm(asm.R2, 128))
		b.mark(ready)
	}
	if r.keySize == 8 {
		b.emit(asm.JNE.Imm(asm.R0, netipKindV4, invalid), asm.LoadMem(asm.R3, asm.R1, 0, asm.Word), asm.StoreMem(asm.R10, s.key+4, asm.R3, asm.Word))
	} else {
		v6, ready := b.valueLabelIR(instruction.ID, "lpm_v6"), b.valueLabelIR(instruction.ID, "lpm_ready")
		b.emit(asm.JNE.Imm(asm.R0, netipKindV4, v6), asm.Add.Imm(asm.R2, 96), asm.StoreImm(asm.R10, s.key+4, 0, asm.Word), asm.StoreImm(asm.R10, s.key+8, 0, asm.Word), asm.StoreImm(asm.R10, s.key+12, 0, asm.Half), asm.StoreImm(asm.R10, s.key+14, 65535, asm.Half), asm.LoadMem(asm.R3, asm.R1, 0, asm.Word), asm.StoreMem(asm.R10, s.key+16, asm.R3, asm.Word), asm.Ja.Label(ready))
		b.mark(v6)
		for offset := int16(0); offset < 16; offset += 4 {
			b.emit(asm.LoadMem(asm.R3, asm.R1, offset, asm.Word), asm.StoreMem(asm.R10, s.key+4+offset, asm.R3, asm.Word))
		}
		b.mark(ready)
	}
	b.emit(asm.StoreMem(asm.R10, s.key, asm.R2, asm.Word), asm.LoadMapPtr(asm.R1, 0).WithReference(r.name), asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(s.key)))
	if isUpdate {
		b.emit(asm.Mov.Reg(asm.R3, asm.R10), asm.Add.Imm(asm.R3, int32(s.value)), asm.Mov.Imm(asm.R4, 0))
	}
	b.emit(kernelHelperInstruction(helper))
	if isUpdate || isDelete {
		b.mark(invalid)
		b.mark(done)
		return nil
	}
	resultID, presentID := resourceExtractsIR(instruction.Block.Function, instruction)
	b.emit(asm.JEq.Imm(asm.R0, 0, invalid), asm.Mov.Reg(asm.R1, asm.R0))
	if resultID != NoValue {
		if isScalar(r.valueType) {
			b.emit(asm.LoadMem(asm.R0, asm.R1, 0, b.scalarSize(r.valueType)))
			b.normalize(asm.R0, r.valueType)
			if err := b.storeIR(resultID, asm.R0); err != nil {
				return err
			}
		} else if dst, ok := b.aggregateStorageForIR(resultID); ok {
			if err := b.copyCanonicalFields(r.valueType, asm.R1, 0, dst.offset); err != nil {
				return err
			}
		}
	}
	if presentID != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 1))
		if err := b.storeIR(presentID, asm.R0); err != nil {
			return err
		}
	}
	b.emit(asm.Ja.Label(done))
	b.mark(invalid)
	if resultID != NoValue {
		if isScalar(r.valueType) {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(resultID, asm.R0); err != nil {
				return err
			}
		} else if dst, ok := b.aggregateStorageForIR(resultID); ok {
			b.zeroMemory(dst.offset, r.valueSize)
		}
	}
	if presentID != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		if err := b.storeIR(presentID, asm.R0); err != nil {
			return err
		}
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerNativeBloomResourceIR(instruction *InstructionIR, r mapResource) error {
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	s := b.resourceScratch
	if err := b.materializeMapOperandIR(instruction.Args[1], r.valueType, s.value); err != nil {
		return err
	}
	if instruction.Operation == IROpMapUpdate {
		registers, err := currentBPF.helper.arguments(3)
		if err != nil {
			return err
		}
		b.emit(
			asm.LoadMapPtr(registers[0], 0).WithReference(r.name),
			asm.Mov.Reg(registers[1], asm.R10),
			asm.Add.Imm(registers[1], int32(s.value)),
			asm.Mov.Imm(registers[2], 0),
			kernelHelperInstruction(asm.FnMapPushElem),
		)
		return nil
	}
	registers, err := currentBPF.helper.arguments(2)
	if err != nil {
		return err
	}
	b.emit(
		asm.LoadMapPtr(registers[0], 0).WithReference(r.name),
		asm.Mov.Reg(registers[1], asm.R10),
		asm.Add.Imm(registers[1], int32(s.value)),
		kernelHelperInstruction(asm.FnMapPeekElem),
	)
	present := b.valueLabelIR(instruction.ID, "bloom_hit")
	done := b.valueLabelIR(instruction.ID, "bloom_done")
	b.emit(
		asm.JEq.Imm(currentBPF.helper.resultRegister, 0, present),
		asm.Mov.Imm(asm.R0, 0),
		asm.Ja.Label(done),
	)
	b.mark(present)
	b.emit(asm.Mov.Imm(asm.R0, 1))
	b.mark(done)
	if instruction.CommaOk {
		_, presentID := resourceExtractsIR(instruction.Block.Function, instruction)
		if presentID != NoValue {
			return b.storeIR(presentID, asm.R0)
		}
		return nil
	}
	return nil
}

func (b *backend) lowerNativePerfSendIR(instruction *InstructionIR, r mapResource) error {
	if !b.entry || b.contextSlot == 0 {
		return FormatError("perf event channel send requires a BPF entry context")
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	var eventVal ValueID
	if instruction.Operation == IROpSend {
		if len(instruction.Args) < 2 {
			return FormatError("perf event send has incomplete operands")
		}
		eventVal = instruction.Args[1]
	} else if instruction.Operation == IROpSelect && instruction.Select != nil && len(instruction.Select.States) == 1 && !instruction.Select.Blocking && instruction.Select.States[0].Dir == types.SendOnly {
		eventVal = instruction.Select.States[0].Send
	} else {
		return FormatError("perf event channel requires a send or single non-blocking send select")
	}
	s := b.resourceScratch
	if err := b.materializeMapOperandIR(eventVal, r.eventType, s.value); err != nil {
		return err
	}
	registers, err := currentBPF.helper.arguments(5)
	if err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord),
		asm.LoadMapPtr(registers[1], 0).WithReference(r.name),
		asm.LoadImm(registers[2], bpfFlagCurrentCPU, asm.DWord),
		asm.Mov.Reg(registers[3], asm.R10),
		asm.Add.Imm(registers[3], int32(s.value)),
		asm.Mov.Imm(registers[4], int32(r.eventSize)),
		kernelHelperInstruction(asm.FnPerfEventOutput),
	)
	if instruction.Operation == IROpSelect {
		sent := b.valueLabelIR(instruction.ID, "perf_sent")
		done := b.valueLabelIR(instruction.ID, "perf_done")
		b.emit(asm.JEq.Imm(currentBPF.helper.resultRegister, 0, sent))
		if err := b.setSelectResult(instruction, -1, 0); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
		b.mark(sent)
		if err := b.setSelectResult(instruction, 0, 0); err != nil {
			return err
		}
		b.mark(done)
	}
	return nil
}

// UniqueCanonicalMapName returns the deterministic ELF map name for a Tier-2
// unique.Make[T] canonical hash map (".unique.<typeID>").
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
		name:            name,
		kind:            ebpf.Hash,
		sizes:           sizes,
		keyType:         elemType,
		valueType:       elemType,
		keySize:         keySize,
		valueSize:       valueSize,
		maxEntries:      uniqueCanonMapMaxEntries,
		compilerManaged: true,
		omitBTFKey:      true,
		omitBTFValue:    true,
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
	if existing, ok := specs[res.name]; ok {
		if existing.Type != ebpf.Hash || existing.KeySize != spec.KeySize || existing.ValueSize != spec.ValueSize {
			return "", FormatError("unique canonical map name %q conflicts with an existing map", res.name)
		}
		return res.name, nil
	}
	resources[res.name] = res
	specs[res.name] = spec
	return res.name, nil
}

// NewSlogRingBufMapDescriptor builds the compiler-managed .ruraq.slog
// BPF_MAP_TYPE_RINGBUF sink descriptor.
func NewSlogRingBufMapDescriptor(sizeBytes uint32) (mapResource, *ebpf.MapSpec) {
	if sizeBytes == 0 {
		sizeBytes = slogRingBufDefaultBytes
	}
	res := mapResource{
		name:            slogRingBufMapName,
		kind:            ebpf.RingBuf,
		maxEntries:      sizeBytes,
		compilerManaged: true,
		omitBTFKey:      true,
		omitBTFValue:    true,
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
	if existing, ok := specs[res.name]; ok {
		if existing.Type != ebpf.RingBuf {
			return FormatError("slog transport map name %q conflicts with a declared map", res.name)
		}
		return nil
	}
	resources[res.name] = res
	specs[res.name] = spec
	return nil
}

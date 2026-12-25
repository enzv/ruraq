// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"math"
	"math/big"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

// goMapCompilation describes ordinary Go maps independently from declared
// ruraq.HashMap resources. The first native representation is a per-invocation
// fixed table whose capacity comes from a proof over reachable MapUpdate
// sites and their statically bounded repetitions, never from make's optional
// capacity hint.
type goMapCompilation struct {
	persistent *persistentResourcePlan
	module     *ModuleIR

	instancesIR          map[*InstructionIR]*goMapInstance
	byOperationIR        map[*InstructionIR]*goMapInstance
	rangeSitesIR         map[*InstructionIR]*goMapInstance
	nilLookupsIR         map[*InstructionIR]bool
	nilCallsIR           map[*InstructionIR]string
	stackBytesIR         map[*FunctionIR]uint64
	directIndexUpdatesIR map[*InstructionIR]bool
}

type goMapInstance struct {
	function    *FunctionIR
	make        *InstructionIR
	mapType     *types.Map
	keyType     types.Type
	valueType   types.Type
	keyParts    []goMapKeyPart
	capacity    int
	keyOffset   int
	valueOffset int
	stride      int
	size        int
	alignment   int
	keySize     int
	valueSize   int
}

// buildGoMapCompilationIR discovers ordinary Go map identities in the sealed
// module and proves a finite upper bound on distinct insertions.
func goMapFunctionOf(instruction *InstructionIR) *FunctionIR {
	if instruction == nil || instruction.Block == nil {
		return nil
	}
	return instruction.Block.Function
}

func buildGoMapCompilationIR(module *ModuleIR, persistent *persistentResourcePlan, path string) (*goMapCompilation, error) {
	result := &goMapCompilation{
		persistent:           persistent,
		module:               module,
		instancesIR:          make(map[*InstructionIR]*goMapInstance),
		byOperationIR:        make(map[*InstructionIR]*goMapInstance),
		rangeSitesIR:         make(map[*InstructionIR]*goMapInstance),
		nilLookupsIR:         make(map[*InstructionIR]bool),
		nilCallsIR:           make(map[*InstructionIR]string),
		stackBytesIR:         make(map[*FunctionIR]uint64),
		directIndexUpdatesIR: make(map[*InstructionIR]bool),
	}
	if module == nil {
		return nil, FormatError("native Go map planning requires a compiler IR module")
	}
	blocksByFunction := make(map[*FunctionIR][]*BlockIR, len(module.Functions))
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		blocksByFunction[function] = function.Blocks
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpMakeMap {
					continue
				}
				if blockHasCycleIR(block, function.Blocks) {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map identity is created in a loop and may outlive the table storage")
				}
				mapType, ok := types.Unalias(instruction.Type).Underlying().(*types.Map)
				if !ok {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, "make expression does not have a map type")
				}
				if !supportedGoMapScalar(mapType.Elem()) {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, fmt.Sprintf("bounded native maps currently require boolean or integer values; got map[%s]%s", mapType.Key(), mapType.Elem()))
				}
				if !types.Comparable(mapType.Key()) {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, "native map key type is not comparable")
				}
				source := function.Source
				if source == nil || source.TypesSizes == nil {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, "native map key has no source type layout")
				}
				keyParts, supported := planGoMapKeyParts(mapType.Key(), source.TypesSizes)
				if !supported {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, fmt.Sprintf("bounded native map keys require boolean or integer fields in a scalar, array, or struct key; got %s", mapType.Key()))
				}
				result.instancesIR[instruction] = &goMapInstance{
					function: function, make: instruction, mapType: mapType,
					keyType: mapType.Key(), valueType: mapType.Elem(), keyParts: keyParts,
				}
			}
		}
	}

	updates := make(map[*InstructionIR]int)
	updateSites := make(map[*InstructionIR][]*InstructionIR)
	for _, function := range module.Functions {
		blocks := blocksByFunction[function]
		for _, block := range blocks {
			for _, instruction := range block.Instructions {
				if instruction == nil || result.persistent != nil && persistentHandlesIR(result.persistent, instruction) {
					continue
				}
				switch instruction.Operation {
				case IROpMapUpdate:
					mapValue, keyValue := function.Value(instruction.Args[0]), function.Value(instruction.Args[1])
					if mapValue == nil || keyValue == nil {
						continue
					}
					if nativeResourceType(mapValue.Type, path) {
						continue
					}
					if mapValue.Def != nil && mapValue.Def.Operation == IROpUnOp && mapValue.Def.Token == token.MUL && len(mapValue.Def.Args) == 1 {
						if op := function.Value(mapValue.Def.Args[0]); op != nil && op.Kind == ValGlobal && op.Global != nil &&
							op.Global.Object != nil && isReadOnlyStringMapGlobalType(op.Global.Object.Type()) &&
							!rodataStringMapModifiedIR(module.Functions, op.Global) {
							continue
						}
					}
					if isNilGoMapValueIR(function, instruction.Args[0]) {
						return nil, goMapSemanticErrorIR(function, instruction.Position, rejectRuntime, "assignment to a nil Go map panics and cannot be represented without panic semantics")
					}
					instance := result.resolveIR(function, instruction.Args[0])
					if instance == nil {
						if goMapPhiMixesPackageAndLocalIdentityIR(function, instruction.Args[0], path, make(map[ValueID]bool)) {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map update combines distinct identities across phi values")
						}
						return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map update has no single local make(map) identity; map parameters, globals, and reassigned map identities are not yet supported")
					}
					repeats := 1
					if blockHasCycleIR(block, blocks) {
						source := function.Source
						var bounded bool
						if isFixedGoMapKeyIR(function, instruction.Args[1]) {
							repeats, bounded = 1, true
						} else if goMapUpdateUsesCurrentRangeKeyIR(instruction, instance, result, source) {
							repeats, bounded = 0, true
						} else {
							repeats, bounded = goMapStaticRepeatCountIR(function, instruction.Position, source)
						}
						if !bounded {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map cardinality is unbounded because this insertion has no statically proven finite loop bound")
						}
					}
					updates[instance.make] += repeats
					updateSites[instance.make] = append(updateSites[instance.make], instruction)
					result.byOperationIR[instruction] = instance

				case IROpLookup:
					mapValue := function.Value(instruction.Args[0])
					if mapValue == nil {
						continue
					}
					if nativeResourceType(mapValue.Type, path) {
						continue
					}
					if mapValue.Def != nil && mapValue.Def.Operation == IROpUnOp && mapValue.Def.Token == token.MUL && len(mapValue.Def.Args) == 1 {
						if op := function.Value(mapValue.Def.Args[0]); op != nil && op.Kind == ValGlobal && op.Global != nil &&
							op.Global.Object != nil && isReadOnlyStringMapGlobalType(op.Global.Object.Type()) &&
							!rodataStringMapModifiedIR(module.Functions, op.Global) {
							continue
						}
					}
					if isNilGoMapValueIR(function, instruction.Args[0]) {
						mapType, ok := types.Unalias(mapValue.Type).Underlying().(*types.Map)
						if !ok || !supportedGoMapScalar(mapType.Elem()) {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, "nil-map lookup currently supports boolean or integer element values")
						}
						result.nilLookupsIR[instruction] = true
						continue
					}
					instance := result.resolveIR(function, instruction.Args[0])
					if instance == nil {
						if goMapPhiMixesPackageAndLocalIdentityIR(function, instruction.Args[0], path, make(map[ValueID]bool)) {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map lookup combines distinct identities across phi values")
						}
						return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map lookup has no single local make(map) identity")
					}
					result.byOperationIR[instruction] = instance

				case IROpRange:
					mapValue := function.Value(instruction.Args[0])
					if mapValue == nil {
						continue
					}
					if _, isMap := types.Unalias(mapValue.Type).Underlying().(*types.Map); !isMap {
						continue
					}
					instance := result.resolveIR(function, instruction.Args[0])
					if instance == nil {
						if goMapPhiMixesPackageAndLocalIdentityIR(function, instruction.Args[0], path, make(map[ValueID]bool)) {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map range combines distinct identities across phi values")
						}
						return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map range has no single local make(map) identity")
					}
					result.byOperationIR[instruction] = instance
					result.rangeSitesIR[instruction] = instance

				case IROpNext:
					if len(instruction.Args) != 0 {
						iter := function.Value(instruction.Args[0])
						if iter != nil && iter.Def != nil && iter.Def.Operation == IROpRange && result.rangeSitesIR[iter.Def] != nil {
							result.byOperationIR[instruction] = result.rangeSitesIR[iter.Def]
						}
					}

				case IROpCall:
					if instruction.Call == nil || instruction.Call.Builtin == "" || len(instruction.Call.Args) == 0 {
						continue
					}
					first := function.Value(instruction.Call.Args[0])
					if first == nil {
						continue
					}
					if nativeResourceType(first.Type, path) {
						continue
					}
					if _, isMap := types.Unalias(first.Type).Underlying().(*types.Map); !isMap {
						continue
					}
					builtin := instruction.Call.Builtin
					if isNilGoMapValueIR(function, instruction.Call.Args[0]) {
						if builtin == "len" && len(instruction.Call.Args) == 1 || builtin == "delete" && len(instruction.Call.Args) == 2 || builtin == "clear" && len(instruction.Call.Args) == 1 {
							result.nilCallsIR[instruction] = builtin
						}
						continue
					}
					instance := result.resolveIR(function, instruction.Call.Args[0])
					if instance == nil {
						if goMapPhiMixesPackageAndLocalIdentityIR(function, instruction.Call.Args[0], path, make(map[ValueID]bool)) {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, fmt.Sprintf("built-in %s combines distinct identities across phi values", builtin))
						}
						return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, fmt.Sprintf("built-in %s has no single local make(map) identity", builtin))
					}
					switch builtin {
					case "len", "delete", "clear":
						result.byOperationIR[instruction] = instance
					}
				}
			}
		}
	}

	for makeMap, instance := range result.instancesIR {
		instance.capacity = updates[makeMap]
		source := instance.function.Source
		if source == nil || source.TypesSizes == nil {
			return nil, goMapSemanticErrorIR(instance.function, makeMap.Position, rejectImplementation, "native map has no source type layout")
		}
		if sites := updateSites[makeMap]; len(sites) == 1 && goMapDirectIndexUpdateIR(sites[0], source, instance.capacity) {
			result.directIndexUpdatesIR[sites[0]] = true
		}
		if err := layoutGoMap(instance, source.TypesSizes); err != nil {
			return nil, goMapSemanticErrorIR(instance.function, makeMap.Position, rejectImplementation, err.Error())
		}
		result.stackBytesIR[instance.function] += uint64(instance.size)
	}
	return result, nil
}

func goMapDirectIndexUpdateIR(update *InstructionIR, source *SourcePackage, capacity int) bool {
	if update == nil || goMapFunctionOf(update) == nil || source == nil || source.TypesInfo == nil || capacity <= 0 {
		return false
	}
	syntax := goMapFunctionOf(update).Syntax
	var body *ast.BlockStmt
	switch syntax := syntax.(type) {
	case *ast.FuncDecl:
		body = syntax.Body
	case *ast.FuncLit:
		body = syntax.Body
	}
	if body == nil {
		return false
	}
	info := source.TypesInfo
	mapValue := goMapFunctionOf(update).Value(update.Args[0])
	if mapValue == nil {
		return false
	}
	proved := false
	ast.Inspect(body, func(node ast.Node) bool {
		loop, ok := node.(*ast.ForStmt)
		if !ok || update.Position < loop.Pos() || update.Position > loop.End() {
			return true
		}
		init, ok := loop.Init.(*ast.AssignStmt)
		if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 1 || len(init.Rhs) != 1 {
			return true
		}
		index, ok := init.Lhs[0].(*ast.Ident)
		if !ok {
			return true
		}
		indexObject := info.Defs[index]
		start, startOK := constantInteger(init.Rhs[0], info)
		condition, conditionOK := loop.Cond.(*ast.BinaryExpr)
		post, postOK := loop.Post.(*ast.IncDecStmt)
		if indexObject == nil || !isInteger(indexObject.Type()) || !startOK || start.Sign() != 0 ||
			!conditionOK || condition.Op != token.LSS && condition.Op != token.LEQ ||
			!postOK || post.Tok != token.INC {
			return true
		}
		conditionIndex, ok := condition.X.(*ast.Ident)
		if !ok || info.Uses[conditionIndex] != indexObject {
			return true
		}
		postIndex, ok := post.X.(*ast.Ident)
		if !ok || info.Uses[postIndex] != indexObject {
			return true
		}
		if _, bounded := planSourceLoop(loop, info, body); !bounded {
			return true
		}
		limit, limitOK := constantInteger(condition.Y, info)
		if !limitOK {
			return true
		}
		if condition.Op == token.LEQ {
			limit = new(big.Int).Add(limit, big.NewInt(1))
		}
		if !limit.IsInt64() || limit.Sign() <= 0 || limit.Int64() > int64(capacity) {
			return true
		}
		keyIsIndex := false
		ast.Inspect(loop.Body, func(node ast.Node) bool {
			assignment, ok := node.(*ast.AssignStmt)
			if !ok || update.Position < assignment.Pos() || update.Position > assignment.End() {
				return true
			}
			for _, left := range assignment.Lhs {
				indexExpr, ok := left.(*ast.IndexExpr)
				if !ok || !types.Identical(types.Unalias(info.TypeOf(indexExpr.X)), types.Unalias(mapValue.Type)) {
					continue
				}
				key, ok := indexExpr.Index.(*ast.Ident)
				if ok && info.Uses[key] == indexObject {
					keyIsIndex = true
					return false
				}
			}
			return true
		})
		if keyIsIndex {
			proved = true
			return false
		}
		return true
	})
	return proved
}

func isFixedGoMapKeyIR(function *FunctionIR, id ValueID) bool {
	value := function.Value(id)
	return value != nil && value.Kind == ValConst && value.Const != nil
}

func goMapUpdateUsesCurrentRangeKeyIR(update *InstructionIR, instance *goMapInstance, compilation *goMapCompilation, source *SourcePackage) bool {
	if update == nil || instance == nil || compilation == nil || source == nil || source.TypesInfo == nil || goMapFunctionOf(update) == nil {
		return false
	}
	syntax := goMapFunctionOf(update).Syntax
	var body *ast.BlockStmt
	switch syntax := syntax.(type) {
	case *ast.FuncDecl:
		body = syntax.Body
	case *ast.FuncLit:
		body = syntax.Body
	}
	if body == nil {
		return false
	}
	info := source.TypesInfo
	var updateMap, updateKey types.Object
	ast.Inspect(body, func(node ast.Node) bool {
		assignment, ok := node.(*ast.AssignStmt)
		if !ok || update.Position < assignment.Pos() || update.Position > assignment.End() {
			return true
		}
		for _, left := range assignment.Lhs {
			index, ok := left.(*ast.IndexExpr)
			if !ok || update.Position < index.Pos() || update.Position > index.End() {
				continue
			}
			mapName, mapOK := index.X.(*ast.Ident)
			keyName, keyOK := index.Index.(*ast.Ident)
			if mapOK && keyOK {
				updateMap, updateKey = info.Uses[mapName], info.Uses[keyName]
				return false
			}
		}
		return true
	})
	if updateMap == nil || updateKey == nil {
		return false
	}
	proved := false
	ast.Inspect(body, func(node ast.Node) bool {
		rangeStmt, ok := node.(*ast.RangeStmt)
		if !ok || update.Position < rangeStmt.Pos() || update.Position > rangeStmt.End() {
			return true
		}
		rangeMap, mapOK := rangeStmt.X.(*ast.Ident)
		rangeKey, keyOK := rangeStmt.Key.(*ast.Ident)
		if !mapOK || !keyOK || info.Uses[rangeMap] != updateMap {
			return true
		}
		rangeKeyObject := info.Defs[rangeKey]
		if rangeKeyObject == nil {
			rangeKeyObject = info.Uses[rangeKey]
		}
		if rangeKeyObject != updateKey {
			return true
		}
		for rangeValue, rangeInstance := range compilation.rangeSitesIR {
			if goMapFunctionOf(rangeValue) == goMapFunctionOf(update) && rangeValue.Position >= rangeStmt.Pos() &&
				rangeValue.Position <= rangeStmt.End() && rangeInstance == instance {
				proved = true
				return false
			}
		}
		return true
	})
	return proved
}

func supportedGoMapScalar(typ types.Type) bool {
	return isInteger(typ) || isBool(typ)
}

func isNilGoMapValueIR(function *FunctionIR, id ValueID) bool {
	return isNilGoMapValueIRMemo(function, id, make(map[ValueID]bool), make(map[ValueID]bool))
}

func isNilGoMapValueIRMemo(function *FunctionIR, id ValueID, visiting, memo map[ValueID]bool) bool {
	if function == nil || id == NoValue {
		return false
	}
	if res, ok := memo[id]; ok {
		return res
	}
	if visiting[id] {
		return false
	}
	visiting[id] = true
	res := evalNilGoMapValueIR(function, id, visiting, memo)
	delete(visiting, id)
	memo[id] = res
	return res
}

func evalNilGoMapValueIR(function *FunctionIR, id ValueID, visiting, memo map[ValueID]bool) bool {
	value := function.Value(id)
	if value == nil {
		return false
	}
	if value.Kind == ValConst {
		return value.IsNil()
	}
	instruction := value.Def
	if instruction == nil {
		return false
	}
	switch instruction.Operation {
	case IROpChangeType, IROpConvert:
		return len(instruction.Args) == 1 && isNilGoMapValueIRMemo(function, instruction.Args[0], visiting, memo)
	case IROpPhi:
		if len(instruction.Args) == 0 {
			return false
		}
		for _, edge := range instruction.Args {
			if !isNilGoMapValueIRMemo(function, edge, visiting, memo) {
				return false
			}
		}
		return true
	case IROpUnOp:
		if instruction.Token != token.MUL || len(instruction.Args) != 1 {
			return false
		}
		allocation := function.Value(instruction.Args[0])
		if allocation == nil || allocation.Def == nil || allocation.Def.Operation != IROpAlloc {
			return false
		}
		for _, block := range function.Blocks {
			for _, candidate := range block.Instructions {
				if candidate.Operation != IROpStore || len(candidate.Args) != 2 || candidate.Args[0] != allocation.ID {
					continue
				}
				if !isNilGoMapValueIRMemo(function, candidate.Args[1], visiting, memo) {
					return false
				}
			}
		}
		return true
	default:
		return false
	}
}

func layoutGoMap(instance *goMapInstance, sizes types.Sizes) error {
	if instance == nil || sizes == nil {
		return FormatError("native map has no source type layout")
	}
	keySize, valueSize := sizes.Sizeof(instance.keyType), sizes.Sizeof(instance.valueType)
	keyAlign, valueAlign := sizes.Alignof(instance.keyType), sizes.Alignof(instance.valueType)
	if keySize <= 0 || valueSize <= 0 || keyAlign <= 0 || valueAlign <= 0 || keyAlign > 8 || valueAlign > 8 {
		return FormatError("native map key or value has an unsupported size or alignment")
	}
	instance.keySize = int(keySize)
	instance.valueSize = int(valueSize)
	instance.alignment = max(1, max(int(keyAlign), int(valueAlign)))
	instance.keyOffset = alignTo(1, int(keyAlign))
	instance.valueOffset = alignTo(instance.keyOffset+instance.keySize, int(valueAlign))
	instance.stride = alignTo(instance.valueOffset+instance.valueSize, instance.alignment)
	if instance.capacity != 0 && instance.stride > maxStackBytes/instance.capacity {
		return FormatError("native map table exceeds the %d-byte stack budget", maxStackBytes)
	}
	instance.size = max(1, instance.capacity*instance.stride)
	return nil
}

func (compilation *goMapCompilation) resolveIR(function *FunctionIR, id ValueID) *goMapInstance {
	makeMap := resolveGoMapMakeIR(function, id, make(map[ValueID]bool))
	if makeMap == nil {
		return nil
	}
	return compilation.instancesIR[makeMap]
}

func resolveGoMapMakeIR(function *FunctionIR, id ValueID, seen map[ValueID]bool) *InstructionIR {
	if seen == nil {
		seen = make(map[ValueID]bool)
	}
	return resolveGoMapMakeMemoIR(function, id, seen, make(map[ValueID]*InstructionIR))
}

func resolveGoMapMakeMemoIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool, memo map[ValueID]*InstructionIR) *InstructionIR {
	if function == nil || id == NoValue {
		return nil
	}
	if res, ok := memo[id]; ok {
		return res
	}
	if visiting[id] {
		return nil
	}
	visiting[id] = true
	res := evalResolveGoMapMakeIR(function, id, visiting, memo)
	delete(visiting, id)
	memo[id] = res
	return res
}

func evalResolveGoMapMakeIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool, memo map[ValueID]*InstructionIR) *InstructionIR {
	value := function.Value(id)
	if value == nil || value.Def == nil {
		return nil
	}
	instruction := value.Def
	switch instruction.Operation {
	case IROpMakeMap:
		return instruction
	case IROpPhi:
		var identity *InstructionIR
		for _, edge := range instruction.Args {
			candidate := resolveGoMapMakeMemoIR(function, edge, visiting, memo)
			if candidate == nil || identity != nil && identity != candidate {
				return nil
			}
			identity = candidate
		}
		return identity
	case IROpChangeType, IROpConvert:
		if len(instruction.Args) == 1 {
			return resolveGoMapMakeMemoIR(function, instruction.Args[0], visiting, memo)
		}
	case IROpUnOp:
		if instruction.Token != token.MUL || len(instruction.Args) != 1 {
			return nil
		}
		allocation := function.Value(instruction.Args[0])
		if allocation == nil || allocation.Def == nil || allocation.Def.Operation != IROpAlloc {
			return nil
		}
		var identity *InstructionIR
		for _, block := range function.Blocks {
			for _, candidate := range block.Instructions {
				if candidate.Operation != IROpStore || len(candidate.Args) != 2 || candidate.Args[0] != allocation.ID {
					continue
				}
				makeCandidate := resolveGoMapMakeMemoIR(function, candidate.Args[1], visiting, memo)
				if makeCandidate == nil || identity != nil && identity != makeCandidate {
					return nil
				}
				identity = makeCandidate
			}
		}
		return identity
	}
	return nil
}

// goMapPhiMixesPackageAndLocalIdentityIR distinguishes a package map selected
// alongside an invocation-local make(map) from other unsupported map values.
// The ordinary resolver intentionally returns nil for both sides of that
// choice; this check preserves that resolver's behavior while improving the
// rejection at the operation site.
func goMapPhiMixesPackageAndLocalIdentityIR(function *FunctionIR, id ValueID, path string, seen map[ValueID]bool) bool {
	if seen == nil {
		seen = make(map[ValueID]bool)
	}
	return goMapPhiMixesPackageAndLocalIdentityMemoIR(function, id, path, seen, make(map[ValueID]bool))
}

func goMapPhiMixesPackageAndLocalIdentityMemoIR(function *FunctionIR, id ValueID, path string, visiting, memo map[ValueID]bool) bool {
	if function == nil || id == NoValue {
		return false
	}
	if res, ok := memo[id]; ok {
		return res
	}
	if visiting[id] {
		return false
	}
	visiting[id] = true
	res := evalGoMapPhiMixesPackageAndLocalIdentityIR(function, id, path, visiting, memo)
	delete(visiting, id)
	memo[id] = res
	return res
}

func evalGoMapPhiMixesPackageAndLocalIdentityIR(function *FunctionIR, id ValueID, path string, visiting, memo map[ValueID]bool) bool {
	value := function.Value(id)
	if value == nil || value.Def == nil {
		return false
	}
	if value.Def.Operation == IROpPhi {
		local, packageMap := false, false
		for _, incoming := range value.Def.Args {
			if resolveGoMapMakeIR(function, incoming, make(map[ValueID]bool)) != nil {
				local = true
				continue
			}
			global := resourceGlobalFromValueIR(function, incoming, make(map[ValueID]bool))
			if global != nil && nativeResourceType(global.Type, path) {
				packageMap = true
				continue
			}
			if goMapPhiMixesPackageAndLocalIdentityMemoIR(function, incoming, path, visiting, memo) {
				return true
			}
		}
		return local && packageMap
	}
	if len(value.Def.Args) == 1 {
		return goMapPhiMixesPackageAndLocalIdentityMemoIR(function, value.Def.Args[0], path, visiting, memo)
	}
	return false
}

func blockHasCycleIR(block *BlockIR, blocks []*BlockIR) bool {
	if block == nil {
		return false
	}
	for _, successor := range block.Successors {
		if basicBlockReachableIR(successor, block, blocks) {
			return true
		}
	}
	return false
}

func goMapStaticRepeatCountIR(function *FunctionIR, position token.Pos, source *SourcePackage) (int, bool) {
	if function == nil || source == nil || source.TypesInfo == nil {
		return 0, false
	}
	var body *ast.BlockStmt
	switch syntax := function.Syntax.(type) {
	case *ast.FuncDecl:
		body = syntax.Body
	case *ast.FuncLit:
		body = syntax.Body
	default:
		return 0, false
	}
	if body == nil {
		return 0, false
	}
	repeatCount := 1
	foundLoop, valid := false, true
	ast.Inspect(body, func(node ast.Node) bool {
		if _, nestedFunction := node.(*ast.FuncLit); nestedFunction {
			return false
		}
		loop, ok := node.(*ast.ForStmt)
		if !ok || position < loop.Pos() || position > loop.End() {
			return true
		}
		foundLoop = true
		plan, bounded := planSourceLoop(loop, source.TypesInfo, body)
		if !bounded || !plan.HasStaticMaximum {
			valid = false
			return false
		}
		iterations := plan.MaximumIterations
		if iterations != 0 && repeatCount > math.MaxInt/iterations {
			valid = false
			return false
		}
		repeatCount *= iterations
		return true
	})
	return repeatCount, foundLoop && valid
}

func basicBlockReachableIR(start, target *BlockIR, blocks []*BlockIR) bool {
	allowed := make(map[*BlockIR]bool, len(blocks))
	for _, block := range blocks {
		allowed[block] = true
	}
	seen := map[*BlockIR]bool{start: true}
	worklist := []*BlockIR{start}
	for len(worklist) != 0 {
		block := worklist[0]
		worklist = worklist[1:]
		if block == target {
			return true
		}
		for _, successor := range block.Successors {
			if allowed[successor] && !seen[successor] {
				seen[successor] = true
				worklist = append(worklist, successor)
			}
		}
	}
	return false
}

func goMapSemanticErrorIR(function *FunctionIR, position token.Pos, reason rejectionReason, message string) error {
	if function != nil && function.Source != nil && function.Source.Fset != nil {
		return semanticError(function.Source.Fset, position, reason, message)
	}
	return FormatError("ruraq: %v: %s", reason, message)
}

func (compilation *goMapCompilation) instanceForIR(instruction *InstructionIR) (*goMapInstance, bool) {
	if compilation == nil || instruction == nil {
		return nil, false
	}
	// A make(map) instruction is the identity-bearing definition of its local
	// table. Operation entries are recorded for lookups, updates, and ranges,
	// but the make instruction itself lives in instancesIR. Semantic validation
	// asks for that definition when checking that the finite table plan exists.
	if instance, ok := compilation.instancesIR[instruction]; ok {
		return instance, true
	}
	if instance, ok := compilation.byOperationIR[instruction]; ok {
		return instance, true
	}
	// Range and Next instructions can appear in a different block order from
	// their source-level relationship. Resolve Next from the completed range
	// plan instead of relying on a one-pass byOperationIR insertion.
	if instruction.Operation == IROpNext && len(instruction.Args) != 0 {
		function := goMapFunctionOf(instruction)
		if function != nil {
			iterator := function.Value(instruction.Args[0])
			if iterator != nil && iterator.Def != nil && iterator.Def.Operation == IROpRange {
				instance, ok := compilation.rangeSitesIR[iterator.Def]
				return instance, ok
			}
		}
	}
	return nil, false
}

func (compilation *goMapCompilation) supportsCallIR(call *InstructionIR) bool {
	if compilation == nil || call == nil {
		return false
	}
	if _, ok := compilation.instanceForIR(call); ok {
		return true
	}
	_, ok := compilation.nilCallsIR[call]
	return ok
}

// goMapKeyPart identifies one comparable scalar leaf in a Go map key. Struct
// and array padding is deliberately absent: Go equality compares fields, not
// the bytes that happen to lie between them.
type goMapKeyPart struct {
	offset int
	size   int
	typ    types.Type
}

func planGoMapKeyParts(typ types.Type, sizes types.Sizes) ([]goMapKeyPart, bool) {
	if typ == nil || sizes == nil || sizes.Sizeof(typ) <= 0 || sizes.Sizeof(typ) > maxStackBytes {
		return nil, false
	}
	var parts []goMapKeyPart
	if !appendGoMapKeyParts(&parts, typ, 0, sizes) || len(parts) == 0 {
		return nil, false
	}
	return parts, true
}

func appendGoMapKeyParts(parts *[]goMapKeyPart, typ types.Type, base int, sizes types.Sizes) bool {
	if typ == nil || base < 0 || base > math.MaxInt16 {
		return false
	}
	switch underlying := types.Unalias(typ).Underlying().(type) {
	case *types.Basic:
		if !isBool(typ) && !isInteger(typ) && !isFloat(typ) {
			return false
		}
		size := int(sizes.Sizeof(typ))
		if size != 1 && size != 2 && size != 4 && size != 8 {
			return false
		}
		if isFloat(typ) && size != scalarWidth(typ)/8 {
			return false
		}
		*parts = append(*parts, goMapKeyPart{offset: base, size: size, typ: typ})
		return true
	case *types.Struct:
		fields := structFields(underlying)
		offsets := sizes.Offsetsof(fields)
		for index := 0; index < underlying.NumFields(); index++ {
			field := underlying.Field(index)
			if field.Name() == "_" || offsets[index] < 0 || offsets[index] > math.MaxInt16 {
				return false
			}
			if !appendGoMapKeyParts(parts, field.Type(), base+int(offsets[index]), sizes) {
				return false
			}
		}
		return true
	case *types.Array:
		elementSize := sizes.Sizeof(underlying.Elem())
		if elementSize <= 0 || underlying.Len() < 0 || underlying.Len() > int64(maxStackBytes) || underlying.Len() != 0 && elementSize > int64(maxStackBytes)/underlying.Len() {
			return false
		}
		for index := int64(0); index < underlying.Len(); index++ {
			offset := int64(base) + index*elementSize
			if offset > math.MaxInt16 || !appendGoMapKeyParts(parts, underlying.Elem(), int(offset), sizes) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

type goMapScratch struct {
	key   int16
	value int16
}

func (b *backend) allocateGoMapScratchIR(instruction *InstructionIR) (goMapScratch, error) {
	scratch := goMapScratch{}
	keyScratchSize := 8
	if instance, ok := b.goMaps.instanceForIR(instruction); ok && isAggregateType(instance.keyType) {
		keyScratchSize = max(keyScratchSize, instance.keySize)
	}
	var err error
	if instruction == nil {
		return goMapScratch{}, FormatError("native map operation is missing its IR instruction")
	}
	switch instruction.Operation {
	case IROpMakeMap:
		// A make(map) instruction owns the table storage but performs no
		// key/value operation, so its finite plan needs no scratch slots.
	case IROpMapUpdate:
		scratch.key, err = b.allocate(keyScratchSize)
		if err != nil {
			return goMapScratch{}, err
		}
		scratch.value, err = b.allocate(8)
	case IROpLookup:
		scratch.key, err = b.allocate(8)
	case IROpCall:
		if instruction.Call == nil || instruction.Call.Builtin == "" {
			return goMapScratch{}, FormatError("native map call has no built-in identity")
		}
		if instruction.Call.Builtin == "delete" {
			scratch.key, err = b.allocate(keyScratchSize)
		}
		// clear and len need no per-operation scratch values.
	default:
		return goMapScratch{}, FormatError("native map operation %v has no scratch layout", instruction.Operation)
	}
	if err != nil {
		return goMapScratch{}, err
	}
	return scratch, nil
}

func (b *backend) lowerGoMapMakeIR(makeMap *InstructionIR, storage localStorage) error {
	if _, ok := b.goMaps.instancesIR[makeMap]; !ok || storage.size == 0 {
		return FormatError("native map has no planned stack table")
	}
	// A make inside a repeated block is rejected by planning. Clear the whole
	// table here so each dynamic execution begins with Go's empty-map state.
	b.zeroMemory(storage.offset, storage.size)
	return nil
}

func (b *backend) lowerGoMapRangeIR(rangeValue *InstructionIR, offset int16) error {
	if _, planned := b.goMaps.instanceForIR(rangeValue); !planned {
		return FormatError("Go map range has no finite table plan")
	}
	b.emit(asm.StoreImm(asm.R10, offset, 0, asm.Word))
	return nil
}

func goMapNextExtracts(next *InstructionIR) [3]*InstructionIR {
	var extracts [3]*InstructionIR
	if next == nil || goMapFunctionOf(next) == nil || next.ID == NoValue {
		return extracts
	}
	value := goMapFunctionOf(next).Value(next.ID)
	if value == nil {
		return extracts
	}
	for _, user := range value.Users {
		if user.Operation == IROpExtract && user.FieldIdx >= 0 && user.FieldIdx < len(extracts) {
			extracts[user.FieldIdx] = user
		}
	}
	return extracts
}

func (b *backend) lowerGoMapNextIR(next *InstructionIR, state int16, scratch int16, needsScratch bool) error {
	instance, ok := b.goMaps.instanceForIR(next)
	if !ok {
		return FormatError("Go map iterator has no finite table plan")
	}
	if next == nil || goMapFunctionOf(next) == nil || len(next.Args) != 1 {
		return FormatError("Go map iterator does not originate from a range expression")
	}
	rangeValue := goMapFunctionOf(next).Value(next.Args[0])
	if rangeValue == nil || rangeValue.Def == nil || rangeValue.Def.Operation != IROpRange {
		return FormatError("Go map iterator does not originate from a range expression")
	}
	extracts := goMapNextExtracts(next)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	for _, extract := range extracts {
		if extract != nil {
			if isAggregateType(extract.Type) {
				storage, ok := b.aggregatesIR[extract.ID]
				if !ok || storage.size == 0 {
					return FormatError("native map range aggregate result has no stack storage")
				}
				b.zeroMemory(storage.offset, storage.size)
				continue
			}
			if err := b.storeIR(extract.ID, asm.R0); err != nil {
				return err
			}
		}
	}
	done := b.newLabel("go_map_range_next_done")
	for index := 0; index < instance.capacity; index++ {
		nextSlot := b.newLabel(fmt.Sprintf("go_map_range_next_%d", index))
		emptySlot := b.newLabel(fmt.Sprintf("go_map_range_empty_%d", index))
		b.emit(asm.LoadMem(asm.R2, asm.R10, state, asm.Word), asm.JNE.Imm(asm.R2, int32(index), nextSlot))
		if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R3, asm.R1, 0, asm.Byte), asm.JEq.Imm(asm.R3, 0, emptySlot))
		b.emit(asm.StoreImm(asm.R10, state, int64(index+1), asm.Word))
		if extracts[0] != nil {
			b.emit(asm.Mov.Imm(asm.R0, 1))
			if err := b.storeIR(extracts[0].ID, asm.R0); err != nil {
				return err
			}
		}
		if extracts[1] != nil {
			if isAggregateType(extracts[1].Type) {
				if needsScratch {
					b.emit(asm.StoreMem(asm.R10, scratch, asm.R1, asm.DWord))
				}
				if err := b.loadIR(extracts[1].ID, asm.R2); err != nil {
					return err
				}
				b.emit(asm.Mov.Reg(asm.R0, asm.R1), asm.Add.Imm(asm.R0, int32(instance.keyOffset)))
				if err := b.copyMemory(instance.keyType, asm.R0, asm.R2); err != nil {
					return err
				}
			} else {
				b.emit(asm.LoadMem(asm.R0, asm.R1, int16(instance.keyOffset), asmSize(instance.keySize)))
				b.normalize(asm.R0, instance.keyType)
				if err := b.storeIR(extracts[1].ID, asm.R0); err != nil {
					return err
				}
			}
		}
		if extracts[2] != nil {
			if needsScratch {
				b.emit(asm.LoadMem(asm.R1, asm.R10, scratch, asm.DWord))
			}
			b.emit(asm.LoadMem(asm.R0, asm.R1, int16(instance.valueOffset), asmSize(instance.valueSize)))
			b.normalize(asm.R0, instance.valueType)
			if err := b.storeIR(extracts[2].ID, asm.R0); err != nil {
				return err
			}
		}
		b.emit(asm.Ja.Label(done))
		b.mark(emptySlot)
		b.emit(asm.StoreImm(asm.R10, state, int64(index+1), asm.Word))
		b.mark(nextSlot)
	}
	b.emit(asm.StoreImm(asm.R10, state, int64(instance.capacity), asm.Word))
	b.mark(done)
	return nil
}

func (b *backend) lowerGoMapUpdateIR(update *InstructionIR, scratch goMapScratch) error {
	instance, ok := b.goMaps.instanceForIR(update)
	if !ok || update == nil || len(update.Args) != 3 {
		return FormatError("native map update has no finite table or scratch plan")
	}
	if err := b.storeGoMapKeyScratchIR(goMapFunctionOf(update), update.Args[1], instance, scratch.key); err != nil {
		return err
	}
	if err := b.loadIR(update.Args[2], asm.R0); err != nil {
		return err
	}
	b.normalize(asm.R0, instance.valueType)
	b.emit(asm.StoreMem(asm.R10, scratch.value, asm.R0, asm.DWord))
	if b.goMaps.directIndexUpdatesIR[update] {
		return b.lowerGoMapDirectIndexUpdate(instance, scratch)
	}

	done := b.newLabel("go_map_update_done")
	for index := 0; index < instance.capacity; index++ {
		next := b.newLabel(fmt.Sprintf("go_map_update_search_%d", index))
		if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R2, asm.R1, 0, asm.Byte), asm.JEq.Imm(asm.R2, 0, next))
		if err := b.branchOnGoMapKeyMismatch(instance, asm.R1, scratch.key, next); err != nil {
			return err
		}
		if err := b.storeGoMapValue(scratch, instance, asm.R1); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
		b.mark(next)
	}
	for index := 0; index < instance.capacity; index++ {
		next := b.newLabel(fmt.Sprintf("go_map_update_empty_%d", index))
		if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R2, asm.R1, 0, asm.Byte), asm.JNE.Imm(asm.R2, 0, next))
		if err := b.storeGoMapKeyEntry(instance, scratch.key, asm.R1); err != nil {
			return err
		}
		if err := b.storeGoMapValue(scratch, instance, asm.R1); err != nil {
			return err
		}
		b.emit(asm.StoreImm(asm.R1, 0, 1, asm.Byte), asm.Ja.Label(done))
		b.mark(next)
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerGoMapDirectIndexUpdate(instance *goMapInstance, scratch goMapScratch) error {
	if instance == nil || instance.capacity <= 0 || instance.capacity > math.MaxInt32 {
		return FormatError("native map direct-index plan has an invalid capacity")
	}
	done := b.newLabel("go_map_direct_update_done")
	b.emit(asm.LoadMem(asm.R2, asm.R10, scratch.key, asm.DWord))
	for index := 0; index < instance.capacity; index++ {
		next := b.newLabel(fmt.Sprintf("go_map_direct_update_%d", index))
		b.emit(asm.JNE.Imm(asm.R2, int32(index), next))
		if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
			return err
		}
		if err := b.storeGoMapKeyEntry(instance, scratch.key, asm.R1); err != nil {
			return err
		}
		if err := b.storeGoMapValue(scratch, instance, asm.R1); err != nil {
			return err
		}
		b.emit(asm.StoreImm(asm.R1, 0, 1, asm.Byte), asm.Ja.Label(done))
		b.mark(next)
	}
	b.mark(done)
	return nil
}

func (b *backend) storeGoMapValue(scratch goMapScratch, instance *goMapInstance, entry asm.Register) error {
	if instance.valueOffset < 0 || instance.valueOffset > math.MaxInt16 {
		return FormatError("native map value offset exceeds the BPF memory addressing range")
	}
	b.emit(
		asm.LoadMem(asm.R3, asm.R10, scratch.value, asm.DWord),
		asm.StoreMem(entry, int16(instance.valueOffset), asm.R3, asmSize(instance.valueSize)),
	)
	return nil
}

func (b *backend) storeGoMapKeyScratchIR(function *FunctionIR, id ValueID, instance *goMapInstance, scratch int16) error {
	if instance == nil || len(instance.keyParts) == 0 {
		return FormatError("native map key has no scalar field plan")
	}
	if !isAggregateType(instance.keyType) {
		if err := b.loadIR(id, asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, instance.keyType)
		b.emit(asm.StoreMem(asm.R10, scratch, asm.R0, asm.DWord))
		return nil
	}
	if err := b.loadIR(id, asm.R0); err != nil {
		return err
	}
	for _, part := range instance.keyParts {
		_, scratchOffset, ok := goMapKeyOffsets(instance, scratch, part)
		if !ok || part.offset < 0 || part.offset > math.MaxInt16 {
			return FormatError("native map key field exceeds the stack addressing range")
		}
		width := asmSize(part.size)
		b.emit(
			asm.LoadMem(asm.R3, asm.R0, int16(part.offset), width),
			asm.StoreMem(asm.R10, scratchOffset, asm.R3, width),
		)
	}
	return nil
}

func (b *backend) storeGoMapKeyEntry(instance *goMapInstance, scratch int16, entry asm.Register) error {
	if instance == nil || len(instance.keyParts) == 0 {
		return FormatError("native map key has no scalar field plan")
	}
	for _, part := range instance.keyParts {
		entryOffset, scratchOffset, ok := goMapKeyOffsets(instance, scratch, part)
		if !ok {
			return FormatError("native map key field exceeds the BPF memory addressing range")
		}
		width := asmSize(part.size)
		b.emit(
			asm.LoadMem(asm.R3, asm.R10, scratchOffset, width),
			asm.StoreMem(entry, entryOffset, asm.R3, width),
		)
	}
	return nil
}

func (b *backend) branchOnGoMapKeyMismatch(instance *goMapInstance, entry asm.Register, scratch int16, mismatch string) error {
	if instance == nil || len(instance.keyParts) == 0 {
		return FormatError("native map key has no scalar field plan")
	}
	for _, part := range instance.keyParts {
		entryOffset, scratchOffset, ok := goMapKeyOffsets(instance, scratch, part)
		if !ok {
			return FormatError("native map key field exceeds the BPF memory addressing range")
		}
		width := asmSize(part.size)
		b.emit(
			asm.LoadMem(asm.R3, entry, entryOffset, width),
			asm.LoadMem(asm.R4, asm.R10, scratchOffset, width),
		)
		if isFloat(part.typ) {
			if err := b.branchOnGoMapFloatKeyMismatch(asm.R3, asm.R4, scalarWidth(part.typ), mismatch); err != nil {
				return err
			}
			continue
		}
		b.emit(asm.JNE.Reg(asm.R3, asm.R4, mismatch))
	}
	return nil
}

func (b *backend) branchOnGoMapFloatKeyMismatch(left, right asm.Register, width int, mismatch string) error {
	var exponentMask, fractionMask, absoluteMask uint64
	switch width {
	case 32:
		exponentMask = 0x7f800000
		fractionMask = 0x007fffff
		absoluteMask = 0x7fffffff
	case 64:
		exponentMask = 0x7ff0000000000000
		fractionMask = 0x000fffffffffffff
		absoluteMask = 0x7fffffffffffffff
	default:
		return FormatError("native map float key has unsupported width %d", width)
	}

	leftNotNaN := b.newLabel("go_map_float_left_not_nan")
	rightNotNaN := b.newLabel("go_map_float_right_not_nan")
	compareBits := b.newLabel("go_map_float_compare_bits")
	equal := b.newLabel("go_map_float_equal")
	b.loadFloatMask(asm.R0, exponentMask, width)
	b.emit(
		asm.Mov.Reg(asm.R5, left),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Reg(asm.R5, asm.R0, leftNotNaN),
	)
	b.loadFloatMask(asm.R0, fractionMask, width)
	b.emit(
		asm.Mov.Reg(asm.R5, left),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Imm(asm.R5, 0, mismatch),
	)
	b.mark(leftNotNaN)
	b.loadFloatMask(asm.R0, exponentMask, width)
	b.emit(
		asm.Mov.Reg(asm.R5, right),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Reg(asm.R5, asm.R0, rightNotNaN),
	)
	b.loadFloatMask(asm.R0, fractionMask, width)
	b.emit(
		asm.Mov.Reg(asm.R5, right),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Imm(asm.R5, 0, mismatch),
	)
	b.mark(rightNotNaN)

	// Go considers the two zero encodings equal. Other non-NaN floating
	// values compare equal exactly when their bit patterns match.
	b.loadFloatMask(asm.R0, absoluteMask, width)
	b.emit(
		asm.Mov.Reg(asm.R5, left),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Imm(asm.R5, 0, compareBits),
		asm.Mov.Reg(asm.R5, right),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Imm(asm.R5, 0, compareBits),
		asm.Ja.Label(equal),
	)
	b.mark(compareBits)
	b.emit(asm.JNE.Reg(left, right, mismatch))
	b.mark(equal)
	return nil
}

func goMapKeyOffsets(instance *goMapInstance, scratch int16, part goMapKeyPart) (entry int16, scratchOffset int16, ok bool) {
	entryValue := instance.keyOffset + part.offset
	scratchValue := int(scratch) + part.offset
	if entryValue < 0 || entryValue > math.MaxInt16 || scratchValue < math.MinInt16 || scratchValue > math.MaxInt16 || part.size <= 0 {
		return 0, 0, false
	}
	return int16(entryValue), int16(scratchValue), true
}

func goMapLookupResults(lookup *InstructionIR) (valueResult, okResult ValueID) {
	if lookup == nil {
		return NoValue, NoValue
	}
	valueResult = lookup.ID
	if !lookup.CommaOk || goMapFunctionOf(lookup) == nil || lookup.ID == NoValue {
		return valueResult, NoValue
	}
	value := goMapFunctionOf(lookup).Value(lookup.ID)
	if value == nil {
		return valueResult, NoValue
	}
	for _, referrer := range value.Users {
		if referrer.Operation != IROpExtract {
			continue
		}
		switch referrer.FieldIdx {
		case 0:
			valueResult = referrer.ID
		case 1:
			okResult = referrer.ID
		}
	}
	return valueResult, okResult
}

func (b *backend) lowerGoMapLookupIR(lookup *InstructionIR, scratch goMapScratch) error {
	if b.goMaps.nilLookupsIR[lookup] {
		valueResult, okResult := goMapLookupResults(lookup)
		b.emit(asm.Mov.Imm(asm.R0, 0))
		if valueResult != NoValue {
			if err := b.storeIR(valueResult, asm.R0); err != nil {
				return err
			}
		}
		if okResult != NoValue {
			if err := b.storeIR(okResult, asm.R0); err != nil {
				return err
			}
		}
		return nil
	}
	instance, ok := b.goMaps.instanceForIR(lookup)
	if !ok || lookup == nil || len(lookup.Args) != 2 {
		return FormatError("native map lookup has no finite table or scratch plan")
	}
	if err := b.storeGoMapKeyScratchIR(goMapFunctionOf(lookup), lookup.Args[1], instance, scratch.key); err != nil {
		return err
	}

	valueResult, okResult := goMapLookupResults(lookup)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	if valueResult != NoValue {
		if err := b.storeIR(valueResult, asm.R0); err != nil {
			return err
		}
	}
	if okResult != NoValue {
		if err := b.storeIR(okResult, asm.R0); err != nil {
			return err
		}
	}
	done := goMapValueLabelIR(b, lookup.ID, "go_map_lookup_done")
	for index := 0; index < instance.capacity; index++ {
		next := goMapValueLabelIR(b, lookup.ID, fmt.Sprintf("go_map_lookup_next_%d", index))
		if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R2, asm.R1, 0, asm.Byte), asm.JEq.Imm(asm.R2, 0, next))
		if err := b.branchOnGoMapKeyMismatch(instance, asm.R1, scratch.key, next); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(instance.valueOffset), asmSize(instance.valueSize)))
		b.normalize(asm.R0, instance.valueType)
		if valueResult != NoValue {
			if err := b.storeIR(valueResult, asm.R0); err != nil {
				return err
			}
		}
		if okResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 1))
			if err := b.storeIR(okResult, asm.R0); err != nil {
				return err
			}
		}
		b.emit(asm.Ja.Label(done))
		b.mark(next)
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerGoMapCallIR(call *InstructionIR, builtin string, scratch goMapScratch) error {
	if nilBuiltin, ok := b.goMaps.nilCallsIR[call]; ok {
		if nilBuiltin != builtin {
			return FormatError("nil-map plan for built-in %s does not match lowering %s", nilBuiltin, builtin)
		}
		switch builtin {
		case "len":
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(call.ID, asm.R0); err != nil {
				return err
			}
		case "clear", "delete":
			// Go defines clear and delete on a nil map as no-ops.
		default:
			return FormatError("built-in %s has no nil-map lowering", builtin)
		}
		return nil
	}
	instance, ok := b.goMaps.instanceForIR(call)
	if !ok || call == nil || call.Call == nil {
		return FormatError("built-in %s has no finite native map plan", builtin)
	}
	args := call.Call.Args
	if len(args) == 0 {
		return FormatError("built-in %s has no map operand", builtin)
	}
	switch builtin {
	case "clear":
		for index := 0; index < instance.capacity; index++ {
			if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
				return err
			}
			b.emit(asm.StoreImm(asm.R1, 0, 0, asm.Byte))
		}
		return nil
	case "delete":
		if len(args) != 2 {
			return FormatError("built-in delete has an invalid argument count")
		}
		if err := b.storeGoMapKeyScratchIR(goMapFunctionOf(call), args[1], instance, scratch.key); err != nil {
			return err
		}
		done := goMapValueLabelIR(b, call.ID, "go_map_delete_done")
		for index := 0; index < instance.capacity; index++ {
			next := goMapValueLabelIR(b, call.ID, fmt.Sprintf("go_map_delete_next_%d", index))
			if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
				return err
			}
			b.emit(asm.LoadMem(asm.R2, asm.R1, 0, asm.Byte), asm.JEq.Imm(asm.R2, 0, next))
			if err := b.branchOnGoMapKeyMismatch(instance, asm.R1, scratch.key, next); err != nil {
				return err
			}
			b.emit(asm.StoreImm(asm.R1, 0, 0, asm.Byte), asm.Ja.Label(done))
			b.mark(next)
		}
		b.mark(done)
		return nil
	case "len":
		b.emit(asm.Mov.Imm(asm.R0, 0))
		for index := 0; index < instance.capacity; index++ {
			next := goMapValueLabelIR(b, call.ID, fmt.Sprintf("go_map_len_next_%d", index))
			if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
				return err
			}
			b.emit(asm.LoadMem(asm.R2, asm.R1, 0, asm.Byte), asm.JEq.Imm(asm.R2, 0, next), asm.Add.Imm(asm.R0, 1))
			b.mark(next)
		}
		return b.storeIR(call.ID, asm.R0)
	default:
		return FormatError("built-in %s has no native map lowering", builtin)
	}
}

func (b *backend) loadGoMapEntryBase(instance *goMapInstance, index int, register asm.Register) error {
	storage, ok := b.goMapStorageForIR(instance)
	if !ok {
		return FormatError("native map has no stack table for its planned identity")
	}
	offset := int(storage.offset) + index*instance.stride
	b.emit(asm.Mov.Reg(register, asm.R10))
	if offset != 0 {
		b.emit(asm.Add.Imm(register, int32(offset)))
	}
	return nil
}

type goMapLowerer struct {
	compilation *goMapCompilation
}

func (l *goMapLowerer) reservedRegs(_ *FunctionIR) []asm.Register { return nil }

func (l *goMapLowerer) reserveStack(_ *backend) error { return nil }

func (l *goMapLowerer) lower(b *backend, _ *BlockIR, inst *InstructionIR) (bool, error) {
	if l.compilation != nil && persistentHandlesIR(l.compilation.persistent, inst) {
		return true, b.lowerResourceInstructionIR(inst)
	}
	return false, nil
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
			if !ok || (!op.NeedsKeyScratch && !op.NeedsValueScratch) {
				continue
			}
			resource, ok := b.mapResourceForInstructionIR(instruction)
			if !ok {
				continue
			}
			if op.NeedsKeyScratch && resource.KeySize > keySize {
				keySize = resource.KeySize
			}
			if op.NeedsValueScratch {
				valueSize = max(valueSize, resource.ValueSize, resource.EventSize)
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
	global := persistentGlobalForInstructionIR(b.goMaps.persistent, call)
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
	if op.Op == mapOpAllocPages || op.Op == mapOpFreePages {
		return b.lowerArenaCall(call, resource)
	}
	if resource.Kind == ebpf.LPMTrie {
		return b.lowerLPMIR(call, resource, op, scratch)
	}
	args := call.Call.Args
	signature := call.Call.Signature()
	if signature == nil {
		return FormatError("map method call has no signature")
	}
	if resource.HasKptr && (op.Op == mapOpUpdate || op.Op == mapOpDelete) {
		return FormatError("map %s cannot modify Kptr fields; use Kptr.Swap to transfer ownership", callee.Name)
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	switch op.Op {
	case mapOpRedirect:
		if !b.entry || b.contract.Kind != ebpf.XDP {
			return FormatError("Redirect requires an XDP entry contract")
		}
		if len(args) != 3 || signature.Results().Len() != 1 ||
			!isRURAQType(call.Type, b.packagePath, "Verdict") || !types.Identical(call.Type, b.irValue(args[2]).Type) {
			return FormatError("Redirect requires (uint32, Verdict) -> Verdict signature")
		}
		if !validMapRedirectFallbackIR(b.irFunction, args[2]) {
			return FormatError("Redirect fallback must be one of Aborted, Drop, Pass, or Tx")
		}
		registers, err := currentBPF.Helper.Arguments(3)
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
		b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.Name), kernelHelperInstruction(asm.FnRedirectMap))
		b.normalize(currentBPF.Helper.ResultRegister, types.Typ[types.Uint32])
		b.abiVerdictValues[call.ID] = true
		return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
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
	if b.goMaps.persistent.InnerIR[call] != nil && resource.InnerMap != nil {
		return *resource.InnerMap, true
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
	if op.Op == mapOpUpdate {
		want = 3
	}
	signature, _, err := mapCallArgumentsIR(call, want)
	if err != nil || signature.Results().Len() != 1 {
		return FormatError("map operation has an invalid result signature")
	}
	if op.Op == mapOpLookup {
		result, ok := types.Unalias(call.Type).Underlying().(*types.Pointer)
		if !ok || (resource.Kind != ebpf.ArrayOfMaps && resource.Kind != ebpf.HashOfMaps &&
			!types.Identical(types.Unalias(result.Elem()), types.Unalias(resource.ValueType))) {
			return FormatError("map Lookup has an invalid result type")
		}
	} else if !isBool(call.Type) {
		return FormatError("map %s has an invalid result type", mapOperationFunctionIR(call.Call).Name)
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if err := b.materializeMapCallOperandIR(call, 1, resource.KeyType, scratch.key); err != nil {
		return err
	}
	// Materialization may use caller-saved registers, including helper args.
	// Finish all stack operands before loading R1/R2.
	if op.Op == mapOpUpdate {
		if err := b.materializeMapCallOperandIR(call, 2, resource.ValueType, scratch.value); err != nil {
			return err
		}
	}
	registers, err := currentBPF.Helper.Arguments(2)
	if err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.Name), asm.Mov.Reg(registers[1], asm.R10), asm.Add.Imm(registers[1], int32(scratch.key)))
	switch op.Op {
	case mapOpLookup:
		b.emit(kernelHelperInstruction(asm.FnMapLookupElem))
		return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
	case mapOpDelete:
		b.emit(kernelHelperInstruction(asm.FnMapDeleteElem))
		b.emitHelperSuccess(call, "delete")
		return nil
	case mapOpUpdate:
		registers, err := currentBPF.Helper.Arguments(4)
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
	if op.Op == mapOpPush {
		signature, _, err := mapCallArgumentsIR(call, 2)
		if err != nil || signature.Results().Len() != 1 || !isErrorType(call.Type) {
			return FormatError("map %s has an invalid signature", op.Kind.Name)
		}
		if err := b.validateCallStorage(currentBPF.Helper); err != nil {
			return err
		}
		if err := b.materializeMapCallOperandIR(call, 1, resource.ValueType, scratch.value); err != nil {
			return err
		}
		registers, err := currentBPF.Helper.Arguments(3)
		if err != nil {
			return err
		}
		b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.Name), asm.Mov.Reg(registers[1], asm.R10), asm.Add.Imm(registers[1], int32(scratch.value)), asm.Mov.Imm(registers[2], 0), kernelHelperInstruction(asm.FnMapPushElem))
		return b.storeHelperErrorIR(call)
	}
	signature, _, err := mapCallArgumentsIR(call, 1)
	if err != nil || signature.Results().Len() != 2 || !types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Unalias(resource.ValueType)) || !isBool(signature.Results().At(1).Type()) {
		return FormatError("map %s has an invalid signature", op.Kind.Name)
	}
	valueOffset, okOffset, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("map Pop/Peek value slot was not allocated")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.zeroMemory(valueOffset, resource.ValueSize)
	registers, err := currentBPF.Helper.Arguments(2)
	if err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.Name), asm.Mov.Reg(registers[1], asm.R10), asm.Add.Imm(registers[1], int32(valueOffset)), kernelHelperInstruction(op.Helper))
	failLabel, doneLabel := b.valueLabelIR(call.ID, "pop_fail"), b.valueLabelIR(call.ID, "pop_done")
	b.emit(asm.JNE.Imm(currentBPF.Helper.ResultRegister, 0, failLabel), asm.StoreImm(asm.R10, okOffset, 1, asm.DWord), asm.Ja.Label(doneLabel))
	b.mark(failLabel)
	b.emit(asm.StoreImm(asm.R10, okOffset, 0, asm.DWord))
	b.zeroMemory(valueOffset, resource.ValueSize)
	b.mark(doneLabel)
	return nil
}

func (b *backend) lowerBloomOpIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	signature, _, err := mapCallArgumentsIR(call, 2)
	if err != nil || signature.Results().Len() != 1 || (op.Op == mapOpBloomInsert && !isErrorType(call.Type)) || (op.Op == mapOpBloomContains && !isBool(call.Type)) {
		return FormatError("BloomFilter.%s has an invalid signature", mapOperationFunctionIR(call.Call).Name)
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if err := b.materializeMapCallOperandIR(call, 1, resource.ValueType, scratch.value); err != nil {
		return err
	}
	argCount := 2
	if op.Op == mapOpBloomInsert {
		argCount = 3
	}
	registers, err := currentBPF.Helper.Arguments(argCount)
	if err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.Name), asm.Mov.Reg(registers[1], asm.R10), asm.Add.Imm(registers[1], int32(scratch.value)))
	if op.Op == mapOpBloomInsert {
		b.emit(asm.Mov.Imm(registers[2], 0), kernelHelperInstruction(asm.FnMapPushElem))
		return b.storeHelperErrorIR(call)
	}
	b.emit(kernelHelperInstruction(asm.FnMapPeekElem))
	b.emitHelperSuccess(call, "bloom_contains")
	return nil
}

func (b *backend) lowerPerfEventOutputIR(call *InstructionIR, resource mapResource, scratch mapCallScratch) error {
	signature, args, err := mapCallArgumentsIR(call, 3)
	if err != nil || signature.Results().Len() != 1 || !isErrorType(call.Type) || !b.entry || b.contract.Kind != ebpf.TracePoint || !b.mapCallUsesEntryContextIR(call, 1, "Tracepoint") {
		return FormatError("PerfEventArray.Output requires the entry Tracepoint and matching event storage")
	}
	event := b.irValue(args[2])
	if event == nil || !types.Identical(event.Type, resource.EventType) {
		return FormatError("PerfEventArray.Output requires matching event storage")
	}
	if err := b.materializeMapCallOperandIR(call, 2, resource.EventType, scratch.value); err != nil {
		return err
	}
	registers, err := currentBPF.Helper.Arguments(5)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.Name), asm.LoadImm(registers[2], bpfFlagCurrentCPU, asm.DWord), asm.Mov.Reg(registers[3], asm.R10), asm.Add.Imm(registers[3], int32(scratch.value)), asm.Mov.Imm(registers[4], int32(resource.EventSize)), kernelHelperInstruction(asm.FnPerfEventOutput))
	return b.storeHelperErrorIR(call)
}

func (b *backend) lowerStackCaptureIR(call *InstructionIR, resource mapResource) error {
	signature, _, err := mapCallArgumentsIR(call, 2)
	if err != nil || signature.Results().Len() != 2 || !types.Identical(signature.Results().At(0).Type(), types.Typ[types.Uint32]) || !isErrorType(signature.Results().At(1).Type()) || !b.entry || b.contract.Kind != ebpf.TracePoint || !b.mapCallUsesEntryContextIR(call, 1, "Tracepoint") {
		return FormatError("StackTrace.Capture requires the entry Tracepoint")
	}
	idOffset, errorOffset, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("StackTrace.Capture result slots were not allocated")
	}
	registers, err := currentBPF.Helper.Arguments(3)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.Name), asm.Mov.Imm(registers[2], 0), kernelHelperInstruction(asm.FnGetStackid))
	b.normalize(currentBPF.Helper.ResultRegister, types.Typ[types.Int32])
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
	if op.Op == mapOpSockRedirectMsg {
		context, programType = "SocketMessage", ebpf.SkMsg
	}
	if !b.entry || b.contract.Kind != programType || (programType == ebpf.SkSKB && b.contract.AttachType != ebpf.AttachSkSKBStreamVerdict) || !b.mapCallUsesEntryContextIR(call, 1, context) {
		return FormatError("socket map Redirect requires its matching entry context")
	}
	registers, err := currentBPF.Helper.Arguments(4)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if resource.Kind == ebpf.SockHash {
		if err := b.materializeMapCallOperandIR(call, 2, resource.KeyType, scratch.key); err != nil {
			return err
		}
		if err := b.loadIR(args[3], registers[3]); err != nil {
			return err
		}
		b.normalize(registers[3], types.Typ[types.Bool])
		b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.Name), asm.Mov.Reg(registers[2], asm.R10), asm.Add.Imm(registers[2], int32(scratch.key)), kernelHelperInstruction(op.Helper))
	} else {
		if err := b.loadIR(args[2], registers[2]); err != nil {
			return err
		}
		b.normalize(registers[2], types.Typ[types.Uint32])
		if err := b.loadIR(args[3], registers[3]); err != nil {
			return err
		}
		b.normalize(registers[3], types.Typ[types.Bool])
		b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.Name), kernelHelperInstruction(op.Helper))
	}
	b.normalize(currentBPF.Helper.ResultRegister, types.Typ[types.Int32])
	return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
}

func (b *backend) lowerTaskStorageOpIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	if resource.Kind != ebpf.TaskStorage {
		return FormatError("task storage operation requires a TaskStorage declaration")
	}
	if op.Op == mapOpTaskStorageLookup || op.Op == mapOpTaskStorageDelete {
		_, args, err := mapCallArgumentsIR(call, 2)
		if err != nil {
			return err
		}
		registers, err := currentBPF.Helper.Arguments(2)
		if err != nil {
			return err
		}
		if err := b.validateCallStorage(currentBPF.Helper); err != nil {
			return err
		}
		if err := b.loadIR(args[1], registers[1]); err != nil {
			return err
		}
		b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.Name))
		if op.Op == mapOpTaskStorageDelete {
			b.emit(kernelHelperInstruction(asm.FnTaskStorageDelete))
			b.emitHelperSuccess(call, "task_storage_delete")
			return nil
		}
		b.emit(asm.Mov.Imm(asm.R3, 0), asm.Mov.Imm(asm.R4, 0), kernelHelperInstruction(asm.FnTaskStorageGet))
		return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
	}
	if op.Op != mapOpTaskStorageLoadOrStore {
		return FormatError("unsupported TaskStorage operation")
	}
	_, args, err := mapCallArgumentsIR(call, 3)
	if err != nil {
		return err
	}
	if err := b.materializeMapCallOperandIR(call, 2, resource.ValueType, scratch.value); err != nil {
		return err
	}
	registers, err := currentBPF.Helper.Arguments(4)
	if err != nil {
		return err
	}
	if err := b.loadIR(args[1], registers[1]); err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.Name), asm.Mov.Reg(registers[2], asm.R10), asm.Add.Imm(registers[2], int32(scratch.value)), asm.Mov.Imm(registers[3], 1), kernelHelperInstruction(asm.FnTaskStorageGet))
	return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
}

func (b *backend) lowerLPMIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	if call == nil || call.Call == nil || len(call.Call.Args) < 2 {
		return FormatError("LPMTrie operation has an invalid call")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	switch op.Op {
	case mapOpUpdate:
		if len(call.Call.Args) != 3 || call.Call.Signature() == nil || call.Call.Signature().Results().Len() != 1 || !isErrorType(call.Type) {
			return FormatError("LPMTrie.Update has an invalid signature")
		}
		if err := b.materializeMapCallOperandIR(call, 2, resource.ValueType, scratch.value); err != nil {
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
	if resource.KeySize == 8 {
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
	b.emit(asm.StoreMem(asm.R10, scratch.key, asm.R2, asm.Word), asm.LoadMapPtr(asm.R1, 0).WithReference(resource.Name), asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(scratch.key)))
	if op.Op == mapOpUpdate {
		b.emit(asm.Mov.Reg(asm.R3, asm.R10), asm.Add.Imm(asm.R3, int32(scratch.value)), asm.Mov.Imm(asm.R4, 0))
	}
	b.emit(kernelHelperInstruction(op.Helper))
	if op.Op == mapOpUpdate || op.Op == mapOpDelete {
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
	if err := b.copyCanonicalFields(resource.ValueType, asm.R1, 0, valueOffset); err != nil {
		return err
	}
	b.emit(asm.StoreImm(asm.R10, okOffset, 1, asm.DWord), asm.Ja.Label(done))
	b.mark(invalid)
	b.zeroMemory(valueOffset, resource.ValueSize)
	b.emit(asm.StoreImm(asm.R10, okOffset, 0, asm.DWord))
	b.mark(done)
	return nil
}

func (b *backend) lowerProgramArrayInvocationIR(call *InstructionIR, global *GlobalIR, index ValueID, signature *types.Signature) error {
	if call == nil || call.Call == nil || global == nil || signature == nil || b.irFunction == nil ||
		len(call.Call.Args) != 1 || signature.Params().Len() != 1 || signature.Results().Len() > 1 ||
		!b.entry || b.contract.EntryABI != nil || len(b.irFunction.Params) == 0 ||
		call.Call.Args[0] != b.irFunction.Params[0] {
		return FormatError("ProgramArray call requires the matching original entry context")
	}
	argument := b.irFunction.Value(call.Call.Args[0])
	indexValue := b.irFunction.Value(index)
	if argument == nil || indexValue == nil ||
		!types.Identical(types.Unalias(argument.Type), types.Unalias(signature.Params().At(0).Type())) ||
		!isContextType(signature.Params().At(0).Type(), b.packagePath, b.contract.Context) {
		return FormatError("ProgramArray call requires the matching original entry context")
	}
	if b.contract.Observes {
		if signature.Results().Len() != 0 {
			return FormatError("ProgramArray observation targets must not return a value")
		}
	} else if signature.Results().Len() != 1 || !host.AcceptsResult(b.contract, signature.Results().At(0).Type(), b.packagePath) {
		return FormatError("ProgramArray target return type does not match the entry contract")
	}
	resource, ok := b.mapResources[global.Name]
	if !ok || resource.Kind != ebpf.ProgramArray {
		return FormatError("ProgramArray call does not refer to a package-level ProgramArray")
	}
	if !isInteger(indexValue.Type) {
		return FormatError("ProgramArray index must have integer type")
	}
	if scalarWidth(indexValue.Type) > 32 || isSigned(indexValue.Type) {
		bounds := integerRange{}
		if b.analysis != nil {
			bounds = b.analysis.RangeBeforeIR(call, index)
		}
		if bounds.Min == nil || bounds.Max == nil || bounds.Min.Sign() < 0 || !bounds.Max.IsUint64() || bounds.Max.Uint64() > uint64(^uint32(0)) {
			return FormatError("ProgramArray index must be proven within uint32 range")
		}
	}
	registers, err := currentBPF.Helper.Arguments(3)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.Name))
	if err := b.loadIR(index, registers[2]); err != nil {
		return err
	}
	b.normalize(registers[2], indexValue.Type)
	b.emit(kernelHelperInstruction(asm.FnTailCall))
	if signature.Results().Len() == 1 {
		fallback := int32(0)
		if b.contract.Kind == ebpf.XDP {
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
func (b *backend) lowerResourceInstructionIR(instruction *InstructionIR) error {
	p := b.goMaps.persistent
	if p == nil || instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return FormatError("persistent BPF resource instruction has no MIR plan")
	}
	if p.OmittedIR[instruction] {
		return nil
	}
	irGlobal := persistentGlobalForInstructionIR(p, instruction)
	if irGlobal == nil {
		return FormatError("persistent BPF resource instruction %d has no planned global", instruction.Operation)
	}
	r, ok := b.mapResources[irGlobal.Name]
	if !ok {
		return FormatError("missing BPF resource declaration %q", irGlobal.Name)
	}
	if r.Kind == ebpf.ProgramArray {
		switch instruction.Operation {
		case IROpIndex, IROpIndexAddr:
			// ProgramArray indices are verifier-side function targets, not
			// runtime map values. A normal lookup is invalid for this map type.
			return nil
		case IROpUnOp:
			if instruction.Token == token.MUL {
				if _, _, element := programArrayElementIR(instruction.Block.Function, instruction.ID, p.PackagePath); element {
					return nil
				}
			}
		}
	}
	if r.Kind == ebpf.TaskStorage {
		return b.lowerTaskStorageResourceInstructionIR(instruction, r)
	}
	if pushPlan, isPush := p.StackPushes[instruction]; isPush {
		return b.lowerNativeStackPushIR(instruction, r, pushPlan)
	}
	if popPeekPlan, isPopPeek := p.StackPopPeeks[instruction]; isPopPeek {
		return b.lowerNativeStackPopPeekIfIR(instruction, r, popPeekPlan)
	}
	if ifInst, isElemLoad := p.StackElemLoads[instruction]; isElemLoad {
		return b.lowerNativeStackElemLoadIR(instruction, r, ifInst)
	}
	if redirPlan, isRedir := p.RedirectFusions[instruction]; isRedir {
		return b.lowerFusedRedirectIR(instruction, r, redirPlan)
	}
	if r.Kind == ebpf.LPMTrie && (instruction.Operation == IROpLookup || instruction.Operation == IROpMapUpdate ||
		(instruction.Operation == IROpCall && instruction.Call != nil && instruction.Call.Builtin == "delete")) {
		return b.lowerNativeLPMResourceIR(instruction, r)
	}
	if r.Kind == ebpf.BloomFilter && (instruction.Operation == IROpLookup || instruction.Operation == IROpMapUpdate) {
		return b.lowerNativeBloomResourceIR(instruction, r)
	}
	if r.Kind == ebpf.PerfEventArray && (instruction.Operation == IROpSend || instruction.Operation == IROpSelect) {
		return b.lowerNativePerfSendIR(instruction, r)
	}
	// A package-level map global is represented in MIR as a pointer load. It
	// has no BPF runtime representation, including when the map is an outer
	// map-of-maps. Handle it before dispatching actual outer lookups below.
	if instruction.Operation == IROpUnOp && instruction.Token == token.MUL && len(instruction.Args) != 0 {
		address := instruction.Block.Function.Value(instruction.Args[0])
		if address != nil && address.Kind == ValGlobal && isMapDescriptorIR(address.Global, p.PackagePath) {
			return nil
		}
	}
	innerIR := p.InnerIR[instruction]
	if r.InnerMap != nil && innerIR != nil && instruction.Operation == IROpUnOp && instruction.Token == token.MUL {
		if instruction.ID != NoValue {
			offset, exists := b.tuplePtrSlotsIR[innerIR]
			if !exists {
				return FormatError("inner map handle has no outer lookup storage")
			}
			b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord))
			return b.storeValueIR(instruction.ID, asm.R0)
		}
	}
	if r.InnerMap != nil {
		if innerIR == nil {
			switch instruction.Operation {
			case IROpCall, IROpLookup, IROpIndexAddr:
				return b.lowerOuterLookupIR(instruction, r)
			default:
				return FormatError("unsupported outer map-of-maps lookup")
			}
		}
		r = *r.InnerMap
	}
	fn := instruction.Block.Function
	var key, value, result, present ValueID
	var remove, indexAddress bool
	switch instruction.Operation {
	case IROpSelect:
		if instruction.Select == nil || len(instruction.Select.States) != 1 || instruction.Select.Blocking {
			return FormatError("ring buffer requires a single send case with default")
		}
		if instruction.Select.States[0].Dir != types.SendOnly && r.Kind != ebpf.Queue {
			return FormatError("cannot receive from a BPF ring buffer")
		}
		if r.Kind == ebpf.Queue {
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
		if operation, ok := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), p.PackagePath); ok &&
			operation.Op == mapOpUpdate && (r.Kind == ebpf.Array || r.Kind == ebpf.PerCPUArray) {
			return b.lowerSimpleMapCallIR(instruction, r, operation, b.resourceScratch)
		}
		if _, ok := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), p.PackagePath); ok {
			return b.lowerMapCallIR(instruction, b.resourceScratch)
		}
		if operation, ok := syncAtomicOperationObject(atomicCallObject(instruction.Call)); ok && operation == atomicAdd {
			return b.lowerArrayAddIR(instruction, r)
		}
		if instruction.Call.Builtin == "len" && len(instruction.Call.Args) == 1 {
			b.emit(asm.LoadImm(asm.R0, int64(r.MaxEntries), asm.DWord))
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
		if address != nil && address.Kind == ValGlobal && isMapDescriptorIR(address.Global, p.PackagePath) {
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
	if r.HasKptr && !indexAddress {
		return FormatError("Kptr map values cannot be copied")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	s := b.resourceScratch
	if err := b.materializeMapOperandIR(key, r.KeyType, s.key); err != nil {
		return err
	}
	args := func() {
		if innerIR == nil {
			b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(r.Name))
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
	if op := p.DeltasIR[instruction]; op != nil {
		if r.ValueSize != 4 && r.ValueSize != 8 {
			return FormatError("atomic BPF map updates require 32-bit or 64-bit integers")
		}
		size := asmSize(r.ValueSize)
		if len(op.Args) < 2 {
			return FormatError("planned atomic map update has no delta operand")
		}
		if err := b.loadValueIR(op.Args[1], asm.R0); err != nil {
			return err
		}
		if op.Token == token.SUB {
			b.emit(asm.Neg.Imm(asm.R0, 0))
		}
		b.emit(asm.StoreMem(asm.R10, s.value, asm.R0, size))
		hit, done := b.newLabel("counter_hit"), b.newLabel("counter_done")
		args()
		b.emit(kernelHelperInstruction(asm.FnMapLookupElem), asm.JNE.Imm(asm.R0, 0, hit))
		if r.Kind != ebpf.Array && r.Kind != ebpf.PerCPUArray {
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
		switch r.Kind {
		case ebpf.PerCPUArray, ebpf.PerCPUHash, ebpf.LRUCPUHash:
			b.emit(asm.LoadMem(asm.R2, asm.R0, 0, size), asm.Add.Reg(asm.R1, asm.R2), asm.StoreMem(asm.R0, 0, asm.R1, size))
		default:
			b.emit(asm.StoreXAdd(asm.R0, asm.R1, size))
		}
		b.mark(done)
		return nil
	}
	if value != NoValue {
		if r.TimeValue {
			if err := b.loadTimeNanos(fn.Value(value), asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R10, s.value, asm.R0, asm.DWord))
		} else if r.PointerValue {
			if err := b.materializePointerMapValueIR(value, r.ValueType, r.ValueSize, s.value); err != nil {
				return err
			}
		} else {
			if err := b.materializeMapOperandIR(value, r.ValueType, s.value); err != nil {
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
		case r.PointerValue:
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		case r.TimeValue:
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, asm.DWord))
			if err := b.storeTimeNanos(result, asm.R0); err != nil {
				return err
			}
		case isScalar(r.ValueType):
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, asmSize(r.ValueSize)))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		default:
			storage, ok := b.aggregateStorageForIR(result)
			if !ok {
				return FormatError("map lookup result has no IR aggregate storage")
			}
			b.emit(asm.Mov.Reg(asm.R1, asm.R0))
			if err := b.copyCanonicalFields(r.ValueType, asm.R1, 0, storage.offset); err != nil {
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
		case r.PointerValue:
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		case r.TimeValue:
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeTimeNanos(result, asm.R0); err != nil {
				return err
			}
		case isScalar(r.ValueType):
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		default:
			storage, ok := b.aggregateStorageForIR(result)
			if !ok {
				return FormatError("map lookup result has no IR aggregate storage")
			}
			b.zeroMemory(storage.offset, r.ValueSize)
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
		if global := resourceGlobalFromValueIR(function, instruction.Args[0], make(map[ValueID]bool)); global != nil && global.Name == resource.Name {
			// The package-level TaskStorage value is a compile-time map identity.
			return nil
		}
		return FormatError("TaskStorage dereference has no supported map identity")
	default:
		return FormatError("unsupported TaskStorage operation %d", instruction.Operation)
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if remove {
		if err := b.loadIR(key, asm.R2); err != nil {
			return err
		}
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.Name), kernelHelperInstruction(asm.FnTaskStorageDelete))
		return nil
	}
	if value != NoValue {
		if resource.TimeValue {
			if err := b.loadTimeNanos(function.Value(value), asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R10, b.resourceScratch.value, asm.R0, asm.DWord))
		} else if resource.PointerValue {
			if err := b.materializePointerMapValueIR(value, resource.ValueType, resource.ValueSize, b.resourceScratch.value); err != nil {
				return err
			}
		} else if err := b.materializeMapOperandIR(value, resource.ValueType, b.resourceScratch.value); err != nil {
			return err
		}
		if err := b.loadIR(key, asm.R2); err != nil {
			return err
		}
		updateDone := b.newLabel("task_storage_update_done")
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.Name),
			asm.Mov.Reg(asm.R3, asm.R10), asm.Add.Imm(asm.R3, int32(b.resourceScratch.value)),
			asm.Mov.Imm(asm.R4, bpfLocalStorageGetCreate), kernelHelperInstruction(asm.FnTaskStorageGet),
			asm.JEq.Imm(asm.R0, 0, updateDone))
		if isScalar(resource.ValueType) {
			b.emit(asm.LoadMem(asm.R1, asm.R10, b.resourceScratch.value, asmSize(resource.ValueSize)), asm.StoreMem(asm.R0, 0, asm.R1, asmSize(resource.ValueSize)))
		} else if err := b.copyCanonicalFields(resource.ValueType, asm.R10, int(b.resourceScratch.value), 0); err != nil {
			return err
		}
		b.mark(updateDone)
		return nil
	}
	if err := b.loadIR(key, asm.R2); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.Name), asm.Mov.Imm(asm.R3, 0), asm.Mov.Imm(asm.R4, 0), kernelHelperInstruction(asm.FnTaskStorageGet))
	miss, done := b.newLabel("task_storage_absent"), b.newLabel("task_storage_result")
	b.emit(asm.JEq.Imm(asm.R0, 0, miss))
	if result != NoValue {
		if resource.PointerValue {
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		} else if resource.TimeValue {
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, asm.DWord))
			if err := b.storeTimeNanos(result, asm.R0); err != nil {
				return err
			}
		} else if isScalar(resource.ValueType) {
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, asmSize(resource.ValueSize)))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		} else if storage, ok := b.aggregateStorageForIR(result); ok {
			b.emit(asm.Mov.Reg(asm.R1, asm.R0))
			if err := b.copyCanonicalFields(resource.ValueType, asm.R1, 0, storage.offset); err != nil {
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
		if resource.PointerValue || isScalar(resource.ValueType) {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		} else if resource.TimeValue {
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
	if err := b.materializeMapOperandIR(key, resource.KeyType, b.resourceScratch.key); err != nil {
		return err
	}
	offset, hasPointer := b.tuplePtrSlotsIR[instruction]
	if hasPointer {
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.Name), asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.resourceScratch.key)), kernelHelperInstruction(asm.FnMapLookupElem),
			asm.StoreMem(asm.R10, offset, asm.R0, asm.DWord))
	} else {
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.Name), asm.Mov.Reg(asm.R2, asm.R10),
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
	if delta != 0 || b.sizes.Sizeof(storage) != 8 || resource.ValueSize != 8 {
		return FormatError("atomic array Add requires an aligned 64-bit integer")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if err := b.materializeMapOperandIR(index.Args[1], resource.KeyType, b.resourceScratch.key); err != nil {
		return err
	}
	done := b.newLabel("array_add_done")
	b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.Name), asm.Mov.Reg(asm.R2, asm.R10),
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

func (b *backend) lowerNativeStackPushIR(_ *InstructionIR, r mapResource, push stackPushPlan) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	s := b.resourceScratch
	if err := b.materializeMapOperandIR(push.Value, r.ValueType, s.value); err != nil {
		return err
	}
	registers, err := currentBPF.Helper.Arguments(3)
	if err != nil {
		return err
	}
	b.emit(
		asm.LoadMapPtr(registers[0], 0).WithReference(r.Name),
		asm.Mov.Reg(registers[1], asm.R10),
		asm.Add.Imm(registers[1], int32(s.value)),
		asm.Mov.Imm(registers[2], 0),
		kernelHelperInstruction(asm.FnMapPushElem),
	)
	return nil
}

func (b *backend) lowerNativeStackPopPeekIfIR(ifInst *InstructionIR, r mapResource, plan stackPopPeekPlan) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	slot, ok := b.stackPopSlots[ifInst]
	if !ok {
		var err error
		slot, err = b.allocate(r.ValueSize)
		if err != nil {
			return err
		}
		b.stackPopSlots[ifInst] = slot
	}
	registers, err := currentBPF.Helper.Arguments(2)
	if err != nil {
		return err
	}
	helper := asm.FnMapPeekElem
	if plan.IsPop {
		helper = asm.FnMapPopElem
	}
	b.emit(
		asm.LoadMapPtr(registers[0], 0).WithReference(r.Name),
		asm.Mov.Reg(registers[1], asm.R10),
		asm.Add.Imm(registers[1], int32(slot)),
		kernelHelperInstruction(helper),
		asm.JEq.Imm(currentBPF.Helper.ResultRegister, 0, b.edgeTargetIR(ifInst.Block, ifInst.Targets[0])),
		asm.Ja.Label(b.edgeTargetIR(ifInst.Block, ifInst.Targets[1])),
	)
	return nil
}

func (b *backend) lowerNativeStackElemLoadIR(elemLoad *InstructionIR, r mapResource, ifInst *InstructionIR) error {
	slot, ok := b.stackPopSlots[ifInst]
	if !ok {
		return FormatError("BPF_MAP_TYPE_STACK pop/peek slot was not allocated")
	}
	if isScalar(r.ValueType) {
		b.emit(asm.LoadMem(asm.R0, asm.R10, slot, b.scalarSize(r.ValueType)))
		b.normalize(asm.R0, r.ValueType)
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
	return b.copyMemory(r.ValueType, asm.R1, asm.R2)
}

func (b *backend) lowerFusedRedirectIR(ifInst *InstructionIR, r mapResource, plan redirectFusionPlan) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if plan.IsDev {
		if !b.entry || b.contract.Kind != ebpf.XDP {
			return FormatError("XDP.Redirect requires an XDP entry contract")
		}
		registers, err := currentBPF.Helper.Arguments(3)
		if err != nil {
			return err
		}
		if err := b.loadIR(plan.Key, registers[1]); err != nil {
			return err
		}
		b.normalize(registers[1], types.Typ[types.Uint32])
		fallbackVal := b.irValue(plan.Fallback)
		if err := b.loadIR(plan.Fallback, registers[2]); err != nil {
			return err
		}
		b.emitVerdictABITranslation(registers[2], fallbackVal)
		b.emit(
			asm.LoadMapPtr(registers[0], 0).WithReference(r.Name),
			kernelHelperInstruction(asm.FnRedirectMap),
		)
		b.normalize(currentBPF.Helper.ResultRegister, types.Typ[types.Uint32])
		b.emit(asm.Return())
		return nil
	}
	// SockMap / SockHash redirect for SKSKB or SocketMessage.
	wantKind := ebpf.SkSKB
	helper := asm.FnSkRedirectMap
	if r.Kind == ebpf.SockHash {
		helper = asm.FnSkRedirectHash
	}
	if plan.IsMsg {
		wantKind = ebpf.SkMsg
		helper = asm.FnMsgRedirectMap
		if r.Kind == ebpf.SockHash {
			helper = asm.FnMsgRedirectHash
		}
	}
	if !b.entry || b.contract.Kind != wantKind || b.contextSlot == 0 {
		return FormatError("socket Redirect requires the matching SKSKB or SocketMessage entry contract")
	}
	registers, err := currentBPF.Helper.Arguments(4)
	if err != nil {
		return err
	}
	if r.Kind == ebpf.SockHash {
		s := b.resourceScratch
		if err := b.materializeMapOperandIR(plan.Key, r.KeyType, s.key); err != nil {
			return err
		}
		b.emit(asm.Mov.Reg(registers[2], asm.R10), asm.Add.Imm(registers[2], int32(s.key)))
	} else {
		if err := b.loadIR(plan.Key, registers[2]); err != nil {
			return err
		}
		b.normalize(registers[2], types.Typ[types.Uint32])
	}
	if err := b.loadIR(plan.Ingress, registers[3]); err != nil {
		return err
	}
	b.normalize(registers[3], types.Typ[types.Bool])
	b.emit(
		asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord),
		asm.LoadMapPtr(registers[1], 0).WithReference(r.Name),
		kernelHelperInstruction(helper),
	)
	if plan.FalseDrop {
		b.emit(asm.Return())
		return nil
	}
	b.emit(
		asm.JEq.Imm(currentBPF.Helper.ResultRegister, 0, b.edgeTargetIR(ifInst.Block, ifInst.Targets[1])),
		asm.Return(),
	)
	return nil
}

func (b *backend) lowerNativeLPMResourceIR(instruction *InstructionIR, r mapResource) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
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
		if err := b.materializeMapOperandIR(instruction.Args[2], r.ValueType, s.value); err != nil {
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
	if r.KeySize == 8 {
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
	b.emit(asm.StoreMem(asm.R10, s.key, asm.R2, asm.Word), asm.LoadMapPtr(asm.R1, 0).WithReference(r.Name), asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(s.key)))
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
		if isScalar(r.ValueType) {
			b.emit(asm.LoadMem(asm.R0, asm.R1, 0, b.scalarSize(r.ValueType)))
			b.normalize(asm.R0, r.ValueType)
			if err := b.storeIR(resultID, asm.R0); err != nil {
				return err
			}
		} else if dst, ok := b.aggregateStorageForIR(resultID); ok {
			if err := b.copyCanonicalFields(r.ValueType, asm.R1, 0, dst.offset); err != nil {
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
		if isScalar(r.ValueType) {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(resultID, asm.R0); err != nil {
				return err
			}
		} else if dst, ok := b.aggregateStorageForIR(resultID); ok {
			b.zeroMemory(dst.offset, r.ValueSize)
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
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	s := b.resourceScratch
	if err := b.materializeMapOperandIR(instruction.Args[1], r.ValueType, s.value); err != nil {
		return err
	}
	if instruction.Operation == IROpMapUpdate {
		registers, err := currentBPF.Helper.Arguments(3)
		if err != nil {
			return err
		}
		b.emit(
			asm.LoadMapPtr(registers[0], 0).WithReference(r.Name),
			asm.Mov.Reg(registers[1], asm.R10),
			asm.Add.Imm(registers[1], int32(s.value)),
			asm.Mov.Imm(registers[2], 0),
			kernelHelperInstruction(asm.FnMapPushElem),
		)
		return nil
	}
	registers, err := currentBPF.Helper.Arguments(2)
	if err != nil {
		return err
	}
	b.emit(
		asm.LoadMapPtr(registers[0], 0).WithReference(r.Name),
		asm.Mov.Reg(registers[1], asm.R10),
		asm.Add.Imm(registers[1], int32(s.value)),
		kernelHelperInstruction(asm.FnMapPeekElem),
	)
	present := b.valueLabelIR(instruction.ID, "bloom_hit")
	done := b.valueLabelIR(instruction.ID, "bloom_done")
	b.emit(
		asm.JEq.Imm(currentBPF.Helper.ResultRegister, 0, present),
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
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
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
	if err := b.materializeMapOperandIR(eventVal, r.EventType, s.value); err != nil {
		return err
	}
	registers, err := currentBPF.Helper.Arguments(5)
	if err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord),
		asm.LoadMapPtr(registers[1], 0).WithReference(r.Name),
		asm.LoadImm(registers[2], bpfFlagCurrentCPU, asm.DWord),
		asm.Mov.Reg(registers[3], asm.R10),
		asm.Add.Imm(registers[3], int32(s.value)),
		asm.Mov.Imm(registers[4], int32(r.EventSize)),
		kernelHelperInstruction(asm.FnPerfEventOutput),
	)
	if instruction.Operation == IROpSelect {
		sent := b.valueLabelIR(instruction.ID, "perf_sent")
		done := b.valueLabelIR(instruction.ID, "perf_done")
		b.emit(asm.JEq.Imm(currentBPF.Helper.ResultRegister, 0, sent))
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

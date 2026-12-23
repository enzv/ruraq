// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Invocation-local Go maps
//
// Ordinary Go maps inside a BPF invocation are represented by bounded local storage, not
// kernel maps. A map is accepted when it resolves to a single local make(map[K]V) with
// boolean or integer scalar keys and values and a finite insertion bound fitting the
// stack budget. Table capacity is derived from reachable insertion sites and bounded
// loop trip counts rather than the optional capacity hint.
//
// Lookup, update, comma-ok, len, delete, clear, nil-map reads, and read-only range
// follow Go map semantics within the invocation. Writes to a nil map and mutation
// during range are rejected.
package internal

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"math"
	"math/big"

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
				if instruction == nil || result.persistent != nil && result.persistent.handlesIR(instruction) {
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

func goMapDirectIndexUpdateIR(update *InstructionIR, source *sourcePackage, capacity int) bool {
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

func goMapUpdateUsesCurrentRangeKeyIR(update *InstructionIR, instance *goMapInstance, compilation *goMapCompilation, source *sourcePackage) bool {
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
	return isNilGoMapValueIRSeen(function, id, make(map[ValueID]bool))
}

func isNilGoMapValueIRSeen(function *FunctionIR, id ValueID, seen map[ValueID]bool) bool {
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
	instruction := value.Def
	if instruction == nil {
		return false
	}
	switch instruction.Operation {
	case IROpChangeType, IROpConvert:
		return len(instruction.Args) == 1 && isNilGoMapValueIRSeen(function, instruction.Args[0], seen)
	case IROpPhi:
		if len(instruction.Args) == 0 {
			return false
		}
		for _, edge := range instruction.Args {
			if !isNilGoMapValueIRSeen(function, edge, seen) {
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
				if !isNilGoMapValueIRSeen(function, candidate.Args[1], seen) {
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
	if function == nil || id == NoValue || seen[id] {
		return nil
	}
	seen[id] = true
	defer delete(seen, id)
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
			candidate := resolveGoMapMakeIR(function, edge, seen)
			if candidate == nil || identity != nil && identity != candidate {
				return nil
			}
			identity = candidate
		}
		return identity
	case IROpChangeType, IROpConvert:
		if len(instruction.Args) == 1 {
			return resolveGoMapMakeIR(function, instruction.Args[0], seen)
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
				makeCandidate := resolveGoMapMakeIR(function, candidate.Args[1], seen)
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
	if function == nil || id == NoValue || seen[id] {
		return false
	}
	seen[id] = true
	defer delete(seen, id)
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
			if goMapPhiMixesPackageAndLocalIdentityIR(function, incoming, path, seen) {
				return true
			}
		}
		return local && packageMap
	}
	if len(value.Def.Args) == 1 {
		return goMapPhiMixesPackageAndLocalIdentityIR(function, value.Def.Args[0], path, seen)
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

func goMapStaticRepeatCountIR(function *FunctionIR, position token.Pos, source *sourcePackage) (int, bool) {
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
		if !bounded || !plan.hasStaticMaximum {
			valid = false
			return false
		}
		iterations := plan.maximumIterations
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
	if l.compilation != nil && l.compilation.persistent.handlesIR(inst) {
		return true, b.lowerResourceInstructionIR(inst)
	}
	return false, nil
}

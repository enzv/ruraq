// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loader

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"
	"testing"

	"golang.org/x/tools/go/ssa"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/mir"
)

// CallResolver classifies static external call targets into ordinary bodies,
// mandatory compiler boundaries, necessary specializations, or unavailable externals.
type CallResolver func(external *mir.ExternalFunc, ruraqPackagePath string, hasBody bool) mir.CallResolution

// BuildHooks supplies MIR-level post-construction passes and external call
// classification without importing sibling compiler packages.
type BuildHooks struct {
	ResolveCall     CallResolver
	PostPreCallback func(module *mir.Module, skipMemoryRefs bool)
	PostBuild       func(module *mir.Module, sources SourcePackageMap, sourcePackagePath string) error
}

// ModuleIRBuilder creates the typed compiler view for the reachable functions.
// Function order is retained because it is also the stable code-generation
// order used by the current backend.
type ModuleIRBuilder struct {
	module              *mir.Module
	functions           map[*ssa.Function]*mir.Func
	sources             map[*mir.Func]*ssa.Function
	values              map[*mir.Func]map[ssa.Value]mir.ValueID
	instructions        map[*mir.Func]map[ssa.Instruction]*mir.Inst
	globals             map[*ssa.Global]*mir.Global
	interfaceParamTypes map[*ssa.Parameter]types.Type
	hydratedAliases     map[*ssa.Function]*ssa.Function
	boundedRecursion    map[*ssa.Call]mir.BoundedRecursiveCall
	planning            *FrontendPlanningState
	resolveCall         CallResolver
}

func (builder *ModuleIRBuilder) foldedCond(ifInst *ssa.If) (bool, bool) {
	if builder == nil || builder.planning == nil || ifInst == nil || len(builder.planning.foldedConds) == 0 {
		return false, false
	}
	cond, ok := builder.planning.foldedConds[ifInst]
	return cond, ok
}

func (builder *ModuleIRBuilder) liveSuccessors(sourceBlock *ssa.BasicBlock) []*ssa.BasicBlock {
	if sourceBlock == nil {
		return nil
	}
	if len(sourceBlock.Instrs) != 0 {
		if ifInst, ok := sourceBlock.Instrs[len(sourceBlock.Instrs)-1].(*ssa.If); ok && len(sourceBlock.Succs) == 2 {
			if cond, folded := builder.foldedCond(ifInst); folded {
				if cond {
					return sourceBlock.Succs[:1]
				}
				return sourceBlock.Succs[1:]
			}
		}
	}
	return sourceBlock.Succs
}

func (builder *ModuleIRBuilder) isLivePredEdge(pred, succ *ssa.BasicBlock, predOccurrence int) bool {
	if pred == nil || succ == nil || len(pred.Instrs) == 0 {
		return true
	}
	if ifInst, ok := pred.Instrs[len(pred.Instrs)-1].(*ssa.If); ok && len(pred.Succs) == 2 {
		if cond, folded := builder.foldedCond(ifInst); folded {
			if pred.Succs[0] == pred.Succs[1] {
				if cond {
					return predOccurrence == 0
				}
				return predOccurrence == 1
			}
			liveTarget := pred.Succs[1]
			if cond {
				liveTarget = pred.Succs[0]
			}
			return succ == liveTarget
		}
	}
	return true
}

func (builder *ModuleIRBuilder) resolveCallTarget(external *mir.ExternalFunc, ruraqPackagePath string, hasBody bool) mir.CallResolution {
	if builder != nil && builder.resolveCall != nil {
		return builder.resolveCall(external, ruraqPackagePath, hasBody)
	}
	if hasBody {
		return mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
	}
	return mir.CallResolution{Kind: mir.CallResolveUnavailableExternal, Reason: "declaration has no Go SSA body or exact compiler contract"}
}

func (builder *ModuleIRBuilder) ValueID(function *mir.Func, value ssa.Value) mir.ValueID {
	if builder == nil || function == nil || value == nil {
		return mir.NoValue
	}
	return builder.values[function][value]
}

func (builder *ModuleIRBuilder) requireValueID(function *mir.Func, value ssa.Value, role string) (mir.ValueID, error) {
	if value == nil {
		return mir.NoValue, diag.Errorf("ruraq: nil %s in translated call", role)
	}
	id := builder.ValueID(function, value)
	if id == mir.NoValue {
		return mir.NoValue, diag.Errorf("ruraq: %s %s in %s has no MIR value", role, value.Name(), function.RelName)
	}
	return id, nil
}

// FunctionForSSA resolves a source function through the builder's transient
// frontend index. The returned mir.Func does not retain the source object.
func (builder *ModuleIRBuilder) FunctionForSSA(function *ssa.Function) *mir.Func {
	if builder == nil || function == nil {
		return nil
	}
	return builder.functions[function]
}

// InstructionForSSA resolves a source instruction through the builder's
// transient frontend index. It is intentionally unavailable from mir.Func.
func (builder *ModuleIRBuilder) InstructionForSSA(function *mir.Func, instruction ssa.Instruction) *mir.Inst {
	if builder == nil || function == nil || instruction == nil {
		return nil
	}
	return builder.instructions[function][instruction]
}

// addCallEdges translates call relationships for one already translated
// function. It is idempotent for a source instruction so frontend discovery
// can request an edge after the initial translation without duplicating it.
func (builder *ModuleIRBuilder) addCallEdges(function *mir.Func, instruction ssa.Instruction) error {
	if builder == nil || function == nil || instruction == nil {
		return diag.Errorf("ruraq: cannot add a call edge without a translated function and instruction")
	}
	callIR := builder.InstructionForSSA(function, instruction)
	if callIR == nil {
		return diag.Errorf("ruraq: source call in %s has no MIR instruction", function.RelName)
	}
	for _, edge := range function.Calls {
		if edge != nil && edge.CallSite == callIR {
			return nil
		}
	}
	return addIRCallEdges(builder, function, instruction)
}

func BuildModuleIR(functions []*ssa.Function, sources SourcePackageMap, sourcePackagePath string, hooks BuildHooks) (*mir.Module, error) {
	return BuildModuleIRWithOptions(functions, sources, sourcePackagePath, false, hooks)
}

// BuildModuleIRWithOptions builds a complete MIR module, optionally omitting
// memory proofs and dominator metadata when a caller only needs the translated
// operations and call graph. The reduced form is used for package-global write
// discovery and must not be passed to lowering.
func BuildModuleIRWithOptions(functions []*ssa.Function, sources SourcePackageMap, sourcePackagePath string, skipMemoryRefs bool, hooks BuildHooks) (*mir.Module, error) {
	module, _, err := BuildModuleIRFrontendWithOptions(functions, sources, sourcePackagePath, skipMemoryRefs, nil, hooks)
	if err != nil {
		return nil, err
	}
	if !skipMemoryRefs {
		if err := mir.VerifyModule(module); err != nil {
			return nil, err
		}
		if testing.Testing() {
			if err := module.Verify(); err != nil {
				return nil, err
			}
		}
	}
	return module, nil
}

func BuildModuleIRFrontend(functions []*ssa.Function, sources SourcePackageMap, sourcePackagePath string, hooks BuildHooks) (*mir.Module, *ModuleIRBuilder, error) {
	return buildModuleIRFrontend(functions, sources, sourcePackagePath, false, nil, nil, hooks)
}

func BuildModuleIRFrontendWithAliases(functions []*ssa.Function, sources SourcePackageMap, sourcePackagePath string, aliases map[*ssa.Function]*ssa.Function, hooks BuildHooks) (*mir.Module, *ModuleIRBuilder, error) {
	return buildModuleIRFrontend(functions, sources, sourcePackagePath, false, aliases, nil, hooks)
}

func BuildModuleIRFrontendWithPlanning(functions []*ssa.Function, sources SourcePackageMap, sourcePackagePath string, planning *FrontendPlanningState, hooks BuildHooks) (*mir.Module, *ModuleIRBuilder, error) {
	var aliases map[*ssa.Function]*ssa.Function
	if planning != nil {
		aliases = planning.hydratedAliases
	}
	return buildModuleIRFrontend(functions, sources, sourcePackagePath, false, aliases, planning, hooks)
}

func BuildModuleIRFrontendWithOptions(functions []*ssa.Function, sources SourcePackageMap, sourcePackagePath string, skipMemoryRefs bool, aliases map[*ssa.Function]*ssa.Function, hooks BuildHooks) (*mir.Module, *ModuleIRBuilder, error) {
	return buildModuleIRFrontend(functions, sources, sourcePackagePath, skipMemoryRefs, aliases, nil, hooks)
}

func buildModuleIRFrontend(functions []*ssa.Function, sources SourcePackageMap, sourcePackagePath string, skipMemoryRefs bool, aliases map[*ssa.Function]*ssa.Function, planning *FrontendPlanningState, hooks BuildHooks) (*mir.Module, *ModuleIRBuilder, error) {
	if len(functions) == 0 || functions[0] == nil {
		return nil, nil, diag.Errorf("ruraq: cannot build compiler IR without an entry function")
	}

	module := &mir.Module{
		SourcePackagePath:   sourcePackagePath,
		Functions:           make([]*mir.Func, 0, len(functions)),
		FunctionParameterIR: make(map[*mir.Value]mir.FunctionParameterPlan),
		InterfaceParamIR:    make(map[*mir.Value]types.Type),
		BoundedRecursionIR:  make(map[*mir.Inst]mir.BoundedRecursiveCall),
		EscapeSummaries:     make(map[*mir.Func]mir.EscapeSummary),
	}
	builder := &ModuleIRBuilder{
		module:          module,
		functions:       make(map[*ssa.Function]*mir.Func, len(functions)),
		sources:         make(map[*mir.Func]*ssa.Function, len(functions)),
		values:          make(map[*mir.Func]map[ssa.Value]mir.ValueID, len(functions)),
		instructions:    make(map[*mir.Func]map[ssa.Instruction]*mir.Inst, len(functions)),
		globals:         make(map[*ssa.Global]*mir.Global),
		hydratedAliases: aliases,
		planning:        planning,
		resolveCall:     hooks.ResolveCall,
	}
	for _, source := range functions {
		if source == nil || source.Signature == nil {
			return nil, nil, diag.Errorf("ruraq: reachable function has no SSA signature")
		}
		if _, exists := builder.functions[source]; exists {
			return nil, nil, diag.Errorf("ruraq: duplicate reachable function %s", qualifiedFunction(source))
		}
		object, _ := source.Object().(*types.Func)
		pkgPath := ""
		if source.Pkg != nil && source.Pkg.Pkg != nil {
			pkgPath = source.Pkg.Pkg.Path()
		} else if object != nil && object.Pkg() != nil {
			pkgPath = object.Pkg().Path()
		}
		function := &mir.Func{
			ID: len(module.Functions), Name: source.Name(), RelName: source.RelString(nil),
			PkgPath: pkgPath, Signature: source.Signature, Object: object,
			Pos: source.Pos(), Synthetic: source.Synthetic,
			TypeArgs: append([]types.Type(nil), source.TypeArgs()...), TypeParams: source.TypeParams(),
			Source: SourcePackageForFunction(source, sources).MIRSource(), Syntax: FunctionSyntax(source),
		}
		builder.functions[source] = function
		builder.sources[function] = source
		builder.values[function] = make(map[ssa.Value]mir.ValueID)
		builder.instructions[function] = make(map[ssa.Instruction]*mir.Inst)
		module.Functions = append(module.Functions, function)
	}
	for oldFn, newFn := range aliases {
		if fnIR := builder.functions[newFn]; fnIR != nil {
			builder.functions[oldFn] = fnIR
		}
	}
	for _, function := range module.Functions {
		source := builder.sources[function]
		if parent := source.Parent(); parent != nil {
			function.Parent = builder.functions[parent]
		}
		origin := source.Origin()
		if origin != nil && origin != source {
			function.Origin = builder.functions[origin]
			if function.Origin == nil {
				function.Origin = functionDescriptorIR(origin)
			}
		}
	}
	module.Entry = module.Functions[0]

	for _, function := range module.Functions {
		if err := buildFunctionIR(builder, function, skipMemoryRefs); err != nil {
			return nil, nil, err
		}
	}
	if hooks.PostPreCallback != nil {
		hooks.PostPreCallback(module, skipMemoryRefs)
	}
	parameters, err := PlanFunctionValueParametersIR(module)
	if err != nil {
		return nil, nil, err
	}
	module.FunctionParameterIR = parameters
	for parameter, plan := range parameters {
		for _, call := range plan.Calls {
			if call == nil || call.Call == nil || call.Block == nil {
				return nil, nil, diag.Errorf("ruraq: callback plan has an incomplete call site")
			}
			edge := &mir.CallEdge{
				Caller: call.Block.Function, Callee: plan.Target, CallSite: call,
				Kind:      mir.CallDirect,
				Arguments: append([]mir.ValueID(nil), call.Call.Args...),
				External:  false, TargetName: plan.Target.QualifiedName(),
				Position: call.Position, FunctionParameter: parameter,
			}
			call.Block.Function.Calls = append(call.Block.Function.Calls, edge)
			module.CallEdges = append(module.CallEdges, edge)
		}
	}
	if hooks.PostBuild != nil {
		if err := hooks.PostBuild(module, sources, sourcePackagePath); err != nil {
			return nil, nil, err
		}
	}
	return module, builder, nil
}

func buildFunctionIR(builder *ModuleIRBuilder, function *mir.Func, skipMemoryRefs bool) error {
	module := builder.module
	source := builder.sources[function]
	var blocks []*ssa.BasicBlock
	if builder.planning != nil {
		blocks = builder.planning.ReachableBlocks(source)
	} else {
		blocks = ReachableBlocks(source)
	}
	bySourceBlock := make(map[*ssa.BasicBlock]*mir.Block, len(blocks))
	function.Blocks = make([]*mir.Block, 0, len(blocks))
	function.Values = []*mir.Value{nil}
	for index, sourceBlock := range blocks {
		block := &mir.Block{Function: function, Index: index}
		bySourceBlock[sourceBlock] = block
		function.Blocks = append(function.Blocks, block)
	}
	if source.Recover != nil {
		function.Recover = bySourceBlock[source.Recover]
	}
	for _, sourceBlock := range blocks {
		block := bySourceBlock[sourceBlock]
		seenPred := make(map[*ssa.BasicBlock]int, len(sourceBlock.Preds))
		for _, predecessor := range sourceBlock.Preds {
			occ := seenPred[predecessor]
			seenPred[predecessor] = occ + 1
			if !builder.isLivePredEdge(predecessor, sourceBlock, occ) {
				continue
			}
			if translated := bySourceBlock[predecessor]; translated != nil {
				block.Predecessors = append(block.Predecessors, translated)
			}
		}
		for _, successor := range builder.liveSuccessors(sourceBlock) {
			if translated := bySourceBlock[successor]; translated != nil {
				block.Successors = append(block.Successors, translated)
			}
		}
	}

	addValue := func(value ssa.Value, kind mir.ValueKind, index int) *mir.Value {
		if value == nil {
			return nil
		}
		if id := builder.ValueID(function, value); id != mir.NoValue {
			return function.Value(id)
		}
		id := mir.ValueID(len(function.Values))
		translated := &mir.Value{ID: id, Kind: kind, Name: value.Name(), Type: value.Type(), Pos: value.Pos(), Function: function, Index: index}
		function.Values = append(function.Values, translated)
		builder.values[function][value] = id
		return translated
	}
	for index, parameter := range source.Params {
		function.Params = append(function.Params, addValue(parameter, mir.ValParam, index).ID)
	}
	for index, freeVar := range source.FreeVars {
		function.FreeVars = append(function.FreeVars, addValue(freeVar, mir.ValFreeVar, index).ID)
	}
	for _, sourceBlock := range blocks {
		for _, instruction := range sourceBlock.Instrs {
			if _, debug := instruction.(*ssa.DebugRef); debug {
				continue
			}
			if value, ok := instruction.(ssa.Value); ok {
				addValue(value, mir.ValInstr, 0)
			}
		}
	}

	valueFor := func(value ssa.Value) (mir.ValueID, error) {
		if value == nil {
			return mir.NoValue, nil
		}
		if id := builder.ValueID(function, value); id != mir.NoValue {
			return id, nil
		}
		var kind mir.ValueKind
		switch value := value.(type) {
		case *ssa.Const:
			kind = mir.ValConst
		case *ssa.Global:
			kind = mir.ValGlobal
		case *ssa.Function:
			kind = mir.ValFunc
		case *ssa.Builtin:
			kind = mir.ValBuiltin
		case *ssa.Parameter, *ssa.FreeVar:
			return mir.NoValue, diag.Errorf("ruraq: IR value %s belongs to a different function", value.Name())
		case ssa.Instruction:
			return mir.NoValue, diag.Errorf("ruraq: IR value instruction %T was not assigned an ID", value)
		default:
			return mir.NoValue, diag.Errorf("ruraq: unsupported SSA value %T while building IR", value)
		}
		translated := addValue(value, kind, 0)
		switch value := value.(type) {
		case *ssa.Const:
			translated.Const = value.Value
		case *ssa.Global:
			global := builder.globals[value]
			if global == nil {
				object, _ := value.Object().(*types.Var)
				pkgPath := ""
				if object != nil && object.Pkg() != nil {
					pkgPath = object.Pkg().Path()
				}
				global = &mir.Global{Name: value.Name(), PkgPath: pkgPath, Type: value.Type(), Object: object, Pos: value.Pos()}
				builder.globals[value] = global
				module.Globals = append(module.Globals, global)
			}
			translated.Global = global
		case *ssa.Function:
			translated.Callee = builder.functions[value]
			if translated.Callee == nil {
				translated.ExtFunc = ExternalFunctionIR(value)
			}
		case *ssa.Builtin:
			translated.Builtin = value.Name()
		}
		return translated.ID, nil
	}

	for _, sourceBlock := range blocks {
		block := bySourceBlock[sourceBlock]
		for _, instruction := range sourceBlock.Instrs {
			if _, debug := instruction.(*ssa.DebugRef); debug {
				continue
			}
			translated, err := translateSSAInstruction(builder, function, instruction, block, bySourceBlock, valueFor)
			if err != nil {
				return err
			}
			block.Instructions = append(block.Instructions, translated)
			builder.instructions[function][instruction] = translated
			seen := make(map[mir.ValueID]struct{}, len(translated.Args))
			for _, id := range translated.Args {
				if id == mir.NoValue {
					continue
				}
				if _, exists := seen[id]; exists {
					continue
				}
				seen[id] = struct{}{}
				if value := function.Value(id); value != nil {
					value.Users = append(value.Users, translated)
				}
			}
		}
	}
	for _, sourceBlock := range blocks {
		for _, instruction := range sourceBlock.Instrs {
			if _, debug := instruction.(*ssa.DebugRef); debug {
				continue
			}
			if err := addIRCallEdges(builder, function, instruction); err != nil {
				return err
			}
		}
	}
	if !skipMemoryRefs {
		buildIRDominatorTree(function, bySourceBlock, blocks)
		mir.PopulateMemoryRefs(module, function)
	}
	return nil
}

func ExternalFunctionIR(function *ssa.Function) *mir.ExternalFunc {
	if function == nil {
		return nil
	}
	object, _ := function.Object().(*types.Func)
	pkgPath := ""
	if function.Pkg != nil && function.Pkg.Pkg != nil {
		pkgPath = function.Pkg.Pkg.Path()
	} else if object != nil && object.Pkg() != nil {
		pkgPath = object.Pkg().Path()
	}
	result := &mir.ExternalFunc{
		PkgPath: pkgPath, Name: function.Name(), RelName: function.RelString(nil),
		Signature: function.Signature, Object: object,
		TypeArgs:   append([]types.Type(nil), function.TypeArgs()...),
		TypeParams: function.TypeParams(), Synthetic: function.Synthetic,
	}
	if origin := function.Origin(); origin != nil && origin != function {
		originObject, _ := origin.Object().(*types.Func)
		originPath := ""
		if origin.Pkg != nil && origin.Pkg.Pkg != nil {
			originPath = origin.Pkg.Pkg.Path()
		} else if originObject != nil && originObject.Pkg() != nil {
			originPath = originObject.Pkg().Path()
		}
		result.Origin = &mir.ExternalFunc{
			PkgPath: originPath, Name: origin.Name(), RelName: origin.RelString(nil),
			Signature: origin.Signature, Object: originObject,
			TypeArgs:   append([]types.Type(nil), origin.TypeArgs()...),
			TypeParams: origin.TypeParams(), Synthetic: origin.Synthetic,
		}
	}
	return result
}

// functionDescriptorIR preserves metadata from a generic origin when its
// function body isn't part of the reachable module. It is not executable IR.
func functionDescriptorIR(function *ssa.Function) *mir.Func {
	if function == nil {
		return nil
	}
	object, _ := function.Object().(*types.Func)
	pkgPath := ""
	if function.Pkg != nil && function.Pkg.Pkg != nil {
		pkgPath = function.Pkg.Pkg.Path()
	} else if object != nil && object.Pkg() != nil {
		pkgPath = object.Pkg().Path()
	}
	return &mir.Func{
		Name: function.Name(), RelName: function.RelString(nil), PkgPath: pkgPath,
		Signature: function.Signature, Object: object, Pos: function.Pos(),
		Synthetic: function.Synthetic, TypeArgs: append([]types.Type(nil), function.TypeArgs()...),
		TypeParams: function.TypeParams(),
	}
}

func buildIRDominatorTree(function *mir.Func, _ map[*ssa.BasicBlock]*mir.Block, _ []*ssa.BasicBlock) {
	if function == nil || len(function.Blocks) == 0 {
		return
	}
	entry := function.Blocks[0]
	for _, block := range function.Blocks {
		block.Idom = nil
		block.Dominees = nil
	}
	// Compute reverse postorder from entry over the live MIR CFG.
	visited := make(map[*mir.Block]bool, len(function.Blocks))
	postorder := make([]*mir.Block, 0, len(function.Blocks))
	var dfs func(*mir.Block)
	dfs = func(block *mir.Block) {
		visited[block] = true
		for _, succ := range block.Successors {
			if succ != nil && !visited[succ] {
				dfs(succ)
			}
		}
		postorder = append(postorder, block)
	}
	dfs(entry)
	rpo := make([]*mir.Block, len(postorder))
	rpoNum := make(map[*mir.Block]int, len(postorder))
	for i := range postorder {
		blk := postorder[len(postorder)-1-i]
		rpo[i] = blk
		rpoNum[blk] = i
	}
	idom := make(map[*mir.Block]*mir.Block, len(rpo))
	idom[entry] = entry
	intersect := func(b1, b2 *mir.Block) *mir.Block {
		for b1 != b2 {
			for rpoNum[b1] > rpoNum[b2] {
				b1 = idom[b1]
			}
			for rpoNum[b2] > rpoNum[b1] {
				b2 = idom[b2]
			}
		}
		return b1
	}
	changed := true
	for changed {
		changed = false
		for _, blk := range rpo[1:] {
			var newIDom *mir.Block
			for _, pred := range blk.Predecessors {
				if idom[pred] == nil {
					continue
				}
				if newIDom == nil {
					newIDom = pred
				} else {
					newIDom = intersect(pred, newIDom)
				}
			}
			if newIDom != nil && idom[blk] != newIDom {
				idom[blk] = newIDom
				changed = true
			}
		}
	}
	for _, blk := range function.Blocks {
		if blk == entry {
			continue
		}
		if dom := idom[blk]; dom != nil {
			blk.Idom = dom
			dom.Dominees = append(dom.Dominees, blk)
		}
	}
	clock := 0
	var visit func(*mir.Block)
	visit = func(block *mir.Block) {
		clock++
		pre := clock
		for _, child := range block.Dominees {
			visit(child)
		}
		clock++
		block.SetDomInterval(pre, clock)
	}
	visit(entry)
}

func ssaInstOpAndOperands(instruction ssa.Instruction) (mir.Op, []ssa.Value, bool) {
	switch in := instruction.(type) {
	case *ssa.Alloc:
		return mir.OpAlloc, nil, true
	case *ssa.RunDefers:
		return mir.OpRunDefers, nil, true
	case *ssa.Jump:
		return mir.OpJump, nil, true
	case *ssa.Phi:
		return mir.OpPhi, append([]ssa.Value(nil), in.Edges...), true
	case *ssa.Call:
		return mir.OpCall, callOperandsInIROrder(&in.Call), true
	case *ssa.Go:
		return mir.OpGo, callOperandsInIROrder(&in.Call), true
	case *ssa.Defer:
		return mir.OpDefer, callOperandsInIROrder(&in.Call), true
	case *ssa.Store:
		return mir.OpStore, []ssa.Value{in.Addr, in.Val}, true
	case *ssa.UnOp:
		return mir.OpUnOp, []ssa.Value{in.X}, true
	case *ssa.BinOp:
		return mir.OpBinOp, []ssa.Value{in.X, in.Y}, true
	case *ssa.Convert:
		return mir.OpConvert, []ssa.Value{in.X}, true
	case *ssa.MultiConvert:
		return mir.OpMultiConvert, []ssa.Value{in.X}, true
	case *ssa.ChangeType:
		return mir.OpChangeType, []ssa.Value{in.X}, true
	case *ssa.ChangeInterface:
		return mir.OpChangeInterface, []ssa.Value{in.X}, true
	case *ssa.MakeInterface:
		return mir.OpMakeInterface, []ssa.Value{in.X}, true
	case *ssa.SliceToArrayPointer:
		return mir.OpSliceToArrayPointer, []ssa.Value{in.X}, true
	case *ssa.TypeAssert:
		return mir.OpTypeAssert, []ssa.Value{in.X}, true
	case *ssa.Field:
		return mir.OpField, []ssa.Value{in.X}, true
	case *ssa.FieldAddr:
		return mir.OpFieldAddr, []ssa.Value{in.X}, true
	case *ssa.Index:
		return mir.OpIndex, []ssa.Value{in.X, in.Index}, true
	case *ssa.IndexAddr:
		return mir.OpIndexAddr, []ssa.Value{in.X, in.Index}, true
	case *ssa.Extract:
		return mir.OpExtract, []ssa.Value{in.Tuple}, true
	case *ssa.Slice:
		return mir.OpSlice, []ssa.Value{in.X, in.Low, in.High, in.Max}, true
	case *ssa.MakeSlice:
		return mir.OpMakeSlice, []ssa.Value{in.Len, in.Cap}, true
	case *ssa.MakeMap:
		return mir.OpMakeMap, []ssa.Value{in.Reserve}, true
	case *ssa.MakeChan:
		return mir.OpMakeChan, []ssa.Value{in.Size}, true
	case *ssa.MakeClosure:
		return mir.OpMakeClosure, append([]ssa.Value{in.Fn}, in.Bindings...), true
	case *ssa.Send:
		return mir.OpSend, []ssa.Value{in.Chan, in.X}, true
	case *ssa.Select:
		var values []ssa.Value
		for _, state := range in.States {
			values = append(values, state.Chan)
			if state.Dir == types.SendOnly {
				values = append(values, state.Send)
			}
		}
		return mir.OpSelect, values, true
	case *ssa.Lookup:
		return mir.OpLookup, []ssa.Value{in.X, in.Index}, true
	case *ssa.MapUpdate:
		return mir.OpMapUpdate, []ssa.Value{in.Map, in.Key, in.Value}, true
	case *ssa.Range:
		return mir.OpRange, []ssa.Value{in.X}, true
	case *ssa.Next:
		return mir.OpNext, []ssa.Value{in.Iter}, true
	case *ssa.If:
		return mir.OpIf, []ssa.Value{in.Cond}, true
	case *ssa.Return:
		return mir.OpReturn, append([]ssa.Value(nil), in.Results...), true
	case *ssa.Panic:
		return mir.OpPanic, []ssa.Value{in.X}, true
	default:
		return mir.OpUnknown, nil, false
	}
}

func translateSSAInstruction(builder *ModuleIRBuilder, function *mir.Func, instruction ssa.Instruction, block *mir.Block, blocks map[*ssa.BasicBlock]*mir.Block, valueFor func(ssa.Value) (mir.ValueID, error)) (*mir.Inst, error) {
	if _, debug := instruction.(*ssa.DebugRef); debug {
		return nil, diag.Errorf("ruraq: debug references are omitted from compiler IR")
	}
	operation, operands, ok := ssaInstOpAndOperands(instruction)
	if !ok {
		return nil, diag.Errorf("ruraq: unsupported SSA instruction %T while building compiler IR", instruction)
	}
	result := &mir.Inst{Operation: operation, Position: instruction.Pos(), Block: block}
	if value, ok := instruction.(ssa.Value); ok {
		id, err := valueFor(value)
		if err != nil {
			return nil, err
		}
		result.ID, result.Type = id, value.Type()
		if irValue := function.Value(id); irValue != nil {
			irValue.Def = result
		}
	}
	if phi, ok := instruction.(*ssa.Phi); ok {
		predecessors := phi.Block().Preds
		if len(predecessors) != len(phi.Edges) {
			return nil, diag.Errorf("ruraq: phi in %s has %d incoming values for %d predecessors", function.RelName, len(phi.Edges), len(predecessors))
		}
		seenPred := make(map[*ssa.BasicBlock]int, len(predecessors))
		for index, sourcePredecessor := range predecessors {
			occ := seenPred[sourcePredecessor]
			seenPred[sourcePredecessor] = occ + 1
			if !builder.isLivePredEdge(sourcePredecessor, phi.Block(), occ) {
				continue
			}
			predecessor := blocks[sourcePredecessor]
			if predecessor == nil {
				continue
			}
			id, err := valueFor(phi.Edges[index])
			if err != nil {
				return nil, err
			}
			result.Args = append(result.Args, id)
			result.PhiEdges = append(result.PhiEdges, mir.PhiEdge{Pred: predecessor, Value: id})
		}
	} else {
		if ifInst, isIf := instruction.(*ssa.If); isIf && len(ifInst.Block().Succs) == 2 {
			if cond, folded := builder.foldedCond(ifInst); folded {
				liveTargetSSA := ifInst.Block().Succs[1]
				if cond {
					liveTargetSSA = ifInst.Block().Succs[0]
				}
				result.Operation = mir.OpJump
				if target := blocks[liveTargetSSA]; target != nil {
					result.Targets = []*mir.Block{target}
				}
				return result, nil
			}
		}
		for _, operand := range operands {
			id, err := valueFor(operand)
			if err != nil {
				return nil, err
			}
			result.Args = append(result.Args, id)
		}
	}
	var err error
	switch in := instruction.(type) {
	case *ssa.Alloc:
		result.Heap = in.Heap
	case *ssa.UnOp:
		result.Token, result.CommaOk = in.Op, in.CommaOk
	case *ssa.BinOp:
		result.Token = in.Op
	case *ssa.Field:
		result.FieldIdx = in.Field
	case *ssa.FieldAddr:
		result.FieldIdx = in.Field
	case *ssa.Extract:
		result.FieldIdx = in.Index
	case *ssa.TypeAssert:
		result.Asserted, result.CommaOk = in.AssertedType, in.CommaOk
	case *ssa.Lookup:
		result.CommaOk = in.CommaOk
	case *ssa.Next:
		result.IsString = in.IsString
	case *ssa.MakeChan:
		if channel, ok := underOf[*types.Chan](in.Type()); ok {
			result.ChanDir = channel.Dir()
		}
	case *ssa.Select:
		result.Select = &mir.SelectData{Blocking: in.Blocking}
		for _, state := range in.States {
			channelID, err := valueFor(state.Chan)
			if err != nil {
				return nil, err
			}
			sendID, err := valueFor(state.Send)
			if err != nil {
				return nil, err
			}
			result.Select.States = append(result.Select.States, mir.SelectState{Dir: state.Dir, Chan: channelID, Send: sendID, Pos: state.Pos})
		}
	case *ssa.If:
		if len(block.Successors) == 1 {
			result.Targets = []*mir.Block{block.Successors[0], block.Successors[0]}
		} else {
			result.Targets = append(result.Targets, block.Successors...)
		}
	case *ssa.Jump:
		for _, successor := range in.Block().Succs {
			if target := blocks[successor]; target != nil {
				result.Targets = append(result.Targets, target)
			}
		}
	case ssa.CallInstruction:
		if result.Call, err = translateCallCommon(builder, function, in.Common(), valueFor); err != nil {
			return nil, err
		}
		if _, isCall := in.(*ssa.Call); isCall && result.Call != nil && result.Call.StaticExt != nil &&
			result.Call.StaticExt.PkgPath == "internal/bytealg" &&
			result.Call.StaticExt.Name == "MakeNoZero" && len(result.Call.Args) == 1 {
			n := result.Call.Args[0]
			result.Operation, result.Args, result.Call = mir.OpMakeSlice, []mir.ValueID{n, n}, nil
		}
	}
	return result, nil
}

func InstructionOperandsInIROrder(instruction ssa.Instruction) ([]ssa.Value, error) {
	_, ops, ok := ssaInstOpAndOperands(instruction)
	if !ok {
		return nil, diag.Errorf("ruraq: no operand translation for SSA instruction %T", instruction)
	}
	return ops, nil
}

func callOperandsInIROrder(call *ssa.CallCommon) []ssa.Value {
	if call == nil {
		return nil
	}
	values := make([]ssa.Value, 0, len(call.Args)+1)
	values = append(values, call.Value)
	values = append(values, call.Args...)
	return values
}

// staticCallTarget prefers a closure's actual function object over SSA's
// convenience StaticCallee result. For bound method values, StaticCallee may
// describe the method body while MakeClosure.Fn is the generated thunk that
// owns the receiver capture.
func staticCallTarget(call *ssa.CallCommon) *ssa.Function {
	if call == nil {
		return nil
	}
	if closure, ok := call.Value.(*ssa.MakeClosure); ok {
		if target, ok := closure.Fn.(*ssa.Function); ok {
			return target
		}
	}
	return call.StaticCallee()
}

func translateCallCommon(builder *ModuleIRBuilder, caller *mir.Func, common *ssa.CallCommon, valueFor func(ssa.Value) (mir.ValueID, error)) (*mir.CallCommon, error) {
	if common == nil {
		return nil, nil
	}
	valueID, err := valueFor(common.Value)
	if err != nil {
		return nil, err
	}
	call := &mir.CallCommon{
		IsInvoke: common.IsInvoke(), Value: valueID, Method: common.Method,
		CallSignature: common.Signature(), Pos: common.Pos(),
	}
	for _, argument := range common.Args {
		id, err := valueFor(argument)
		if err != nil {
			return nil, err
		}
		call.Args = append(call.Args, id)
	}
	if callee := staticCallTarget(common); callee != nil {
		call.StaticCallee = builder.functions[callee]
		if call.StaticCallee == nil {
			call.StaticExt = ExternalFunctionIR(callee)
		}
		call.TypeArgs = append([]types.Type(nil), callee.TypeArgs()...)
	}
	if call.Value != mir.NoValue {
		if value := caller.Value(call.Value); value != nil {
			call.Builtin = value.Builtin
		}
	}
	return call, nil
}

func ClassifyIROperation(instruction ssa.Instruction) mir.Op {
	op, _, _ := ssaInstOpAndOperands(instruction)
	return op
}

func recordResolvedCallTarget(builder *ModuleIRBuilder, callIR *mir.Inst, target *ssa.Function, edge *mir.CallEdge) {
	if edge.Callee != nil {
		callIR.Call.StaticTargets = appendUniqueFunctionIR(callIR.Call.StaticTargets, edge.Callee)
		return
	}
	ext := ExternalFunctionIR(target)
	prevLen := len(callIR.Call.ExternalTargets)
	callIR.Call.ExternalTargets = appendUniqueExternalIR(callIR.Call.ExternalTargets, ext)
	if len(callIR.Call.ExternalTargets) > prevLen {
		callIR.Call.TargetResolutions = append(callIR.Call.TargetResolutions, builder.resolveCallTarget(ext, builder.module.SourcePackagePath, false))
	}
}

func finalizeResolvedCallTargets(callIR *mir.Inst) {
	if len(callIR.Call.StaticTargets) == 1 && len(callIR.Call.ExternalTargets) == 0 {
		callIR.Call.StaticCallee = callIR.Call.StaticTargets[0]
		callIR.Call.StaticResolution = mir.CallResolution{Kind: mir.CallResolveOrdinaryBody}
	} else if len(callIR.Call.StaticTargets) == 0 && len(callIR.Call.ExternalTargets) == 1 {
		callIR.Call.StaticResolution = callIR.Call.TargetResolutions[0]
	}
}

func addIRCallEdges(builder *ModuleIRBuilder, caller *mir.Func, instruction ssa.Instruction) error {
	if call, ok := instruction.(*ssa.Call); ok && builder.boundedRecursion[call].Results != nil {
		return nil
	}
	common, kind, call := InstructionCall(instruction)
	if common == nil {
		return nil
	}
	arguments := append([]ssa.Value(nil), common.Args...)
	if kind == mir.CallAsynchronous {
		callee, closure, err := asyncLaunchTarget(common)
		if err != nil {
			return diag.Wrap(fmt.Sprintf("ruraq: build IR for %s at %s", caller.RelName, caller.Source.Fset.Position(instruction.Pos())), err)
		}
		_, err = appendIRCallEdge(builder, caller, instruction, kind, callee, arguments, closureBindings(closure))
		return err
	}
	if common.IsInvoke() && call != nil {
		targets, resolved := resolveStaticInterfaceCallsWithAliases(call, builder.interfaceParamTypes, builder.hydratedAliases)
		if !resolved || len(targets) == 0 {
			return nil
		}
		callIR := builder.InstructionForSSA(caller, instruction)
		if callIR == nil || callIR.Call == nil {
			return diag.Errorf("ruraq: interface call in %s has no translated call metadata", caller.RelName)
		}
		for _, target := range targets {
			receiver := target.receiver
			if target.payloadInSlot {
				receiver = call.Call.Value
			}
			invokeArgs := append([]ssa.Value{receiver}, arguments...)
			edge, err := appendIRCallEdge(builder, caller, instruction, mir.CallInterface, target.function, invokeArgs, nil)
			if err != nil {
				return err
			}
			recordResolvedCallTarget(builder, callIR, target.function, edge)
		}
		finalizeResolvedCallTargets(callIR)
		return nil
	}
	if call != nil && staticCallTarget(common) == nil {
		targets, resolved := resolveStaticFunctionCallTargets(call)
		if !resolved {
			return nil
		}
		callIR := builder.InstructionForSSA(caller, instruction)
		if callIR == nil || callIR.Call == nil {
			return diag.Errorf("ruraq: function-value call in %s has no translated call metadata", caller.RelName)
		}
		for _, target := range targets {
			edge, err := appendIRCallEdge(builder, caller, instruction, mir.CallDirect, target, arguments, nil)
			if err != nil {
				return err
			}
			recordResolvedCallTarget(builder, callIR, target, edge)
		}
		finalizeResolvedCallTargets(callIR)
		return nil
	}
	callee := staticCallTarget(common)
	if callee == nil {
		return nil
	}
	external := ExternalFunctionIR(callee)
	hasBody := len(callee.Blocks) != 0 || builder.FunctionForSSA(callee) != nil
	res := builder.resolveCallTarget(external, builder.module.SourcePackagePath, hasBody)
	if callIR := builder.InstructionForSSA(caller, instruction); callIR != nil && callIR.Call != nil {
		callIR.Call.StaticResolution = res
	}
	if !res.VisitsBody() {
		return nil
	}
	closure, _ := common.Value.(*ssa.MakeClosure)
	_, err := appendIRCallEdge(builder, caller, instruction, kind, callee, arguments, closureBindings(closure))
	return err
}

func appendUniqueFunctionIR(functions []*mir.Func, function *mir.Func) []*mir.Func {
	if function == nil {
		return functions
	}
	for _, existing := range functions {
		if existing == function {
			return functions
		}
	}
	return append(functions, function)
}

func appendUniqueExternalIR(functions []*mir.ExternalFunc, function *mir.ExternalFunc) []*mir.ExternalFunc {
	if function == nil {
		return functions
	}
	for _, existing := range functions {
		if existing == function || existing.PkgPath == function.PkgPath && existing.RelName == function.RelName &&
			types.Identical(existing.Signature, function.Signature) {
			return functions
		}
	}
	return append(functions, function)
}

func InstructionCall(instruction ssa.Instruction) (*ssa.CallCommon, mir.CallKind, *ssa.Call) {
	switch instruction := instruction.(type) {
	case *ssa.Call:
		kind := mir.CallDirect
		if instruction.Call.IsInvoke() {
			kind = mir.CallInterface
		}
		return &instruction.Call, kind, instruction
	case *ssa.Go:
		return &instruction.Call, mir.CallAsynchronous, nil
	case *ssa.Defer:
		return &instruction.Call, mir.CallDeferred, nil
	default:
		return nil, 0, nil
	}
}

func closureBindings(closure *ssa.MakeClosure) []ssa.Value {
	if closure == nil {
		return nil
	}
	return append([]ssa.Value(nil), closure.Bindings...)
}

func appendIRCallEdge(builder *ModuleIRBuilder, caller *mir.Func, callsite ssa.Instruction, kind mir.CallKind, callee *ssa.Function, arguments, captures []ssa.Value) (*mir.CallEdge, error) {
	if builder == nil || caller == nil || callsite == nil || callee == nil {
		return nil, diag.Errorf("ruraq: cannot translate an incomplete call edge")
	}
	module := builder.module
	calleeIR := builder.FunctionForSSA(callee)
	callsiteIR := builder.InstructionForSSA(caller, callsite)
	if callsiteIR == nil {
		return nil, diag.Errorf("ruraq: call in %s at %d has no translated instruction", caller.RelName, callsite.Pos())
	}
	edge := &mir.CallEdge{
		Caller:     caller,
		Callee:     calleeIR,
		CallSite:   callsiteIR,
		Kind:       kind,
		External:   calleeIR == nil,
		TargetName: qualifiedFunction(callee),
		Position:   callsite.Pos(),
	}
	for _, argument := range arguments {
		id, err := builder.requireValueID(caller, argument, "call argument")
		if err != nil {
			return nil, err
		}
		edge.Arguments = append(edge.Arguments, id)
	}
	for _, capture := range captures {
		id, err := builder.requireValueID(caller, capture, "closure capture")
		if err != nil {
			return nil, err
		}
		edge.Captures = append(edge.Captures, id)
	}
	caller.Calls = append(caller.Calls, edge)
	module.CallEdges = append(module.CallEdges, edge)
	if edge.Callee != nil {
		module.Proofs = append(module.Proofs, mir.ProofWitness{
			Rule:     mir.ProofStaticCallTarget,
			Function: caller.QualifiedName(),
			Position: edge.Position,
			Subject:  edge.TargetName,
			Reason:   "call target is statically known in the reachable module",
		})
	}
	return edge, nil
}


var basicReflectKinds = [...]int64{
	types.Bool: 1, types.Int: 2, types.Int8: 3, types.Int16: 4, types.Int32: 5, types.Int64: 6,
	types.Uint: 7, types.Uint8: 8, types.Uint16: 9, types.Uint32: 10, types.Uint64: 11, types.Uintptr: 12,
	types.Float32: 13, types.Float64: 14, types.Complex64: 15, types.Complex128: 16,
	types.String: 24, types.UnsafePointer: 26,
}

func reflectKindForGoTypeIR(typ types.Type) int64 {
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Basic:
		if int(u.Kind()) < len(basicReflectKinds) {
			return basicReflectKinds[u.Kind()]
		}
	case *types.Array:
		return 17
	case *types.Chan:
		return 18
	case *types.Signature:
		return 19
	case *types.Interface:
		return 20
	case *types.Map:
		return 21
	case *types.Pointer:
		return 22
	case *types.Slice:
		return 23
	case *types.Struct:
		return 25
	}
	return 0
}

func reflectTypeForArg(call *mir.CallCommon) types.Type {
	var pkg, name string
	var targs []types.Type
	if sc := call.StaticCallee; sc != nil {
		pkg, name, targs = sc.PkgPath, sc.Name, sc.TypeArgs
	} else if se := call.StaticExt; se != nil {
		pkg, name, targs = se.PkgPath, se.Name, se.TypeArgs
	}
	if pkg != "reflect" || (name != "TypeFor" && !strings.HasPrefix(name, "TypeFor[")) {
		return nil
	}
	if len(targs) == 1 {
		return targs[0]
	}
	if len(call.TypeArgs) == 1 {
		return call.TypeArgs[0]
	}
	return nil
}

func foldReflectMethod(method string, typeArg types.Type, sizes types.Sizes) (constant.Value, bool) {
	switch method {
	case "Size":
		return constant.MakeInt64(sizes.Sizeof(typeArg)), true
	case "Align", "FieldAlign":
		return constant.MakeInt64(sizes.Alignof(typeArg)), true
	case "Bits":
		basic, ok := underOf[*types.Basic](typeArg)
		if !ok {
			return nil, false
		}
		return constant.MakeInt64(sizes.Sizeof(basic) * 8), true
	case "Kind":
		return constant.MakeInt64(reflectKindForGoTypeIR(typeArg)), true
	case "Name":
		switch t := types.Unalias(typeArg).(type) {
		case *types.Named:
			if t.Obj() != nil {
				return constant.MakeString(t.Obj().Name()), true
			}
		case *types.Basic:
			return constant.MakeString(t.Name()), true
		}
		return constant.MakeString(""), true
	case "PkgPath":
		if named, ok := types.Unalias(typeArg).(*types.Named); ok && named.Obj() != nil && named.Obj().Pkg() != nil {
			return constant.MakeString(named.Obj().Pkg().Path()), true
		}
		return constant.MakeString(""), true
	case "NumField":
		st, ok := underOf[*types.Struct](typeArg)
		if !ok {
			return nil, false
		}
		return constant.MakeInt64(int64(st.NumFields())), true
	case "Comparable":
		return constant.MakeBool(types.Comparable(typeArg)), true
	}
	return nil, false
}

// FoldReflectTypeForIR folds non-escaping reflect.TypeFor[T]() metadata queries
// (.Size, .Align, .FieldAlign, .Bits, .Kind, .Name, .PkgPath, .NumField,
// .Comparable) directly to IROpConst via go/types.
func FoldReflectTypeForIR(module *mir.Module, sizes types.Sizes) int {
	if module == nil || sizes == nil {
		return 0
	}
	total := 0
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		removed := make(map[*mir.Inst]bool)
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil || inst.Call.IsInvoke || inst.ID == mir.NoValue {
					continue
				}
				typeArg := reflectTypeForArg(inst.Call)
				tv := fn.Value(inst.ID)
				if typeArg == nil || tv == nil {
					continue
				}
				type foldedUse struct {
					user *mir.Inst
					val  constant.Value
				}
				var uses []foldedUse
				canFoldAll := true
				for _, u := range tv.Users {
					if u == nil || u.Operation != mir.OpCall || u.Call == nil || !u.Call.IsInvoke || u.Call.Method == nil || len(u.Call.Args) != 0 || u.ID == mir.NoValue {
						canFoldAll = false
						break
					}
					cval, ok := foldReflectMethod(u.Call.Method.Name(), typeArg, sizes)
					if !ok {
						canFoldAll = false
						break
					}
					uses = append(uses, foldedUse{user: u, val: cval})
				}
				if !canFoldAll {
					continue
				}
				for _, fu := range uses {
					mir.ReplaceValueUses(fn, fu.user.ID, fn.NewConst(fu.val, fu.user.Type))
					removed[fu.user] = true
				}
				removed[inst] = true
				total++
			}
		}
		if len(removed) > 0 {
			for _, blk := range fn.Blocks {
				if blk == nil {
					continue
				}
				kept := blk.Instructions[:0]
				for _, inst := range blk.Instructions {
					if removed[inst] {
						if inst.ID != mir.NoValue {
							if v := fn.Value(inst.ID); v != nil {
								v.Kind, v.Const, v.Def, v.Users = mir.ValConst, nil, nil, nil
							}
						}
						continue
					}
					kept = append(kept, inst)
				}
				blk.Instructions = kept
			}
			mir.RemoveCallEdgesForSites(module, fn, removed)
			mir.RebuildValueUsers(fn)
		}
	}
	return total
}

// PlanFunctionValueParametersIR identifies synchronous function parameters
// whose callers provide one statically known, module-local callback target.
func PlanFunctionValueParametersIR(module *mir.Module) (map[*mir.Value]mir.FunctionParameterPlan, error) {
	plans := make(map[*mir.Value]mir.FunctionParameterPlan)
	if module == nil {
		return plans, nil
	}
	if err := NormalizeEmptyVariadicCallsIR(module); err != nil {
		return nil, err
	}
	reachable := CallbackPlanningReachableFunctions(module)

	for _, function := range module.Functions {
		if function == nil || !reachable[function] {
			continue
		}
		for index, parameterID := range function.Params {
			parameter := function.Value(parameterID)
			if parameter == nil {
				continue
			}
			if _, ok := types.Unalias(parameter.Type).Underlying().(*types.Signature); !ok {
				continue
			}

			var target *mir.Func
			var externalTarget *mir.ExternalFunc
			var incoming bool
			for _, edge := range module.CallEdges {
				if edge == nil || edge.Callee != function || edge.Kind != mir.CallDirect || index >= len(edge.Arguments) || edge.Caller == nil || !reachable[edge.Caller] {
					continue
				}
				incoming = true
				argument := edge.Caller.Value(edge.Arguments[index])
				candidate, external, captures, ok := resolveForwardedCallbackArgumentIR(module, reachable, argument, make(map[*mir.Value]bool))
				var signature *types.Signature
				if candidate != nil {
					signature = candidate.Signature
				} else if external != nil {
					signature = external.Signature
				}
				if !ok || signature == nil || !mir.IdenticalFunctionTypes(parameter.Type, signature) {
					return nil, diag.Errorf("ruraq: function parameter %s in %s must receive one statically known synchronous callback with supported captures", parameter.Name, function.RelName)
				}
				if external != nil {
					if target != nil || (externalTarget != nil && !sameExternalFunctionIR(externalTarget, external)) {
						return nil, diag.Errorf("ruraq: function parameter %s in %s must receive one statically known synchronous callback with supported captures", parameter.Name, function.RelName)
					}
					externalTarget = external
					continue
				}
				if externalTarget != nil || candidate == nil || !callbackCaptureLayoutIR(candidate, captures) {
					return nil, diag.Errorf("ruraq: function parameter %s in %s must receive one statically known synchronous callback with supported captures", parameter.Name, function.RelName)
				}
				if target != nil && target != candidate {
					return nil, diag.Errorf("ruraq: function parameter %s in %s must receive one statically known synchronous callback with supported captures", parameter.Name, function.RelName)
				}
				target = candidate
			}
			if externalTarget != nil {
				// Package callbacks without an in-module body remain the responsibility
				// of the frontend's SSA call-site fallback.
				continue
			}
			if !incoming || target == nil {
				return nil, diag.Errorf("ruraq: function parameter %s in %s has no statically known callback argument", parameter.Name, function.RelName)
			}

			calls := make([]*mir.Inst, 0, len(parameter.Users))
			forwarded := false
			for _, user := range parameter.Users {
				if user != nil && user.Operation == mir.OpCall && user.Call != nil && !user.Call.IsInvoke {
					if user.Call.Value == parameter.ID {
						calls = append(calls, user)
						continue
					}
					if user.Call.StaticCallee != nil {
						isArg := false
						for _, a := range user.Call.Args {
							if a == parameter.ID {
								isArg = true
								break
							}
						}
						if isArg {
							forwarded = true
							continue
						}
					}
				}
				return nil, diag.Errorf("ruraq: callback parameter %s in %s is used outside a direct synchronous call", parameter.Name, function.RelName)
			}
			if len(calls) == 0 && !forwarded {
				return nil, diag.Errorf("ruraq: callback parameter %s in %s is never called", parameter.Name, function.RelName)
			}

			plan := mir.FunctionParameterPlan{Parameter: parameter, Index: index, Target: target, Calls: calls}
			for _, freeVarID := range target.FreeVars {
				freeVar := target.Value(freeVarID)
				if freeVar == nil {
					return nil, diag.Errorf("ruraq: callback %s has an unmapped closure capture", target.RelName)
				}
				plan.FreeVars = append(plan.FreeVars, freeVar)
			}
			if target.Synthetic == "range-over-func yield" && !mir.RangeFuncIteratorStopsOnFalse(plan) {
				message := "range iterator " + function.RelName + " must branch on every yield result and return without yielding again when it is false"
				if function.Source != nil {
					return nil, proofError(function.Source.Fset, calls[0].Position, message)
				}
				return nil, proofError(nil, token.NoPos, message)
			}
			plans[parameter] = plan
		}
	}
	return plans, nil
}

// NormalizeEmptyVariadicCallsIR gives a call with no variadic tail its Go
// semantics explicitly: the callee receives a nil slice. SSA represents that
// call with no final argument, while the sealed IR and frame ABI use the
// declared variadic slice parameter as the call boundary.
func NormalizeEmptyVariadicCallsIR(module *mir.Module) error {
	if module == nil {
		return nil
	}
	nilSlices := make(map[*mir.Inst]mir.ValueID)
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Caller == nil || edge.Callee == nil || edge.CallSite == nil ||
			edge.CallSite.Call == nil || edge.Callee.Signature == nil || !edge.Callee.Signature.Variadic() {
			continue
		}
		parameterCount := len(edge.Callee.Params)
		if len(edge.Arguments) == parameterCount {
			continue
		}
		if parameterCount == 0 || len(edge.Arguments) != parameterCount-1 {
			continue
		}
		parameter := edge.Callee.Value(edge.Callee.Params[parameterCount-1])
		if parameter == nil || parameter.Type == nil {
			return diag.Errorf("variadic call to %s has no slice parameter type", edge.Callee.RelName)
		}
		if _, ok := types.Unalias(parameter.Type).Underlying().(*types.Slice); !ok {
			return diag.Errorf("variadic call to %s has a non-slice final parameter", edge.Callee.RelName)
		}
		nilSlice, exists := nilSlices[edge.CallSite]
		if !exists {
			if len(edge.CallSite.Call.Args) != len(edge.Arguments) {
				return diag.Errorf("empty variadic call to %s has inconsistent IR arguments", edge.Callee.RelName)
			}
			nilSlice = edge.Caller.NewConst(nil, parameter.Type)
			if nilSlice == mir.NoValue {
				return diag.Errorf("empty variadic call to %s cannot allocate a nil slice value", edge.Callee.RelName)
			}
			edge.CallSite.Call.Args = append(edge.CallSite.Call.Args, nilSlice)
			edge.CallSite.Args = append(edge.CallSite.Args, nilSlice)
			edge.Caller.Value(nilSlice).Users = append(edge.Caller.Value(nilSlice).Users, edge.CallSite)
			nilSlices[edge.CallSite] = nilSlice
		}
		edge.Arguments = append(edge.Arguments, nilSlice)
	}
	return nil
}

// CallbackPlanningReachableFunctions returns the functions whose callback
// contracts belong to the selected entry. Global-data planning may build an
// IR containing every package entry, so scanning every incoming call edge
// would merge unrelated callback targets for shared helpers.
func CallbackPlanningReachableFunctions(module *mir.Module) map[*mir.Func]bool {
	reachable := make(map[*mir.Func]bool)
	if module == nil {
		return reachable
	}
	if module.Entry == nil {
		for _, function := range module.Functions {
			if function != nil {
				reachable[function] = true
			}
		}
		return reachable
	}
	queue := []*mir.Func{module.Entry}
	for len(queue) != 0 {
		function := queue[0]
		queue = queue[1:]
		if function == nil || reachable[function] {
			continue
		}
		reachable[function] = true
		for _, edge := range module.CallEdges {
			if edge == nil || edge.Caller != function {
				continue
			}
			if edge.Callee != nil {
				queue = append(queue, edge.Callee)
			}
			if edge.Kind != mir.CallDirect || edge.Callee == nil {
				continue
			}
			for index, argumentID := range edge.Arguments {
				if index >= len(edge.Callee.Params) {
					break
				}
				parameter := edge.Callee.Value(edge.Callee.Params[index])
				if parameter == nil {
					continue
				}
				if _, ok := types.Unalias(parameter.Type).Underlying().(*types.Signature); !ok {
					continue
				}
				callback, _, _, ok := resolveCallbackArgumentIR(function.Value(argumentID))
				if ok && callback != nil {
					queue = append(queue, callback)
				}
			}
		}
	}
	return reachable
}

func resolveForwardedCallbackArgumentIR(module *mir.Module, reachable map[*mir.Func]bool, value *mir.Value, seen map[*mir.Value]bool) (*mir.Func, *mir.ExternalFunc, []*mir.Value, bool) {
	if value == nil || seen[value] {
		return nil, nil, nil, false
	}
	if value.Kind != mir.ValParam || value.Function == nil {
		return resolveCallbackArgumentIR(value)
	}
	seen[value] = true
	paramIdx := -1
	for i, pid := range value.Function.Params {
		if pid == value.ID {
			paramIdx = i
			break
		}
	}
	if paramIdx < 0 {
		return nil, nil, nil, false
	}
	var target *mir.Func
	var extTarget *mir.ExternalFunc
	var captures []*mir.Value
	incoming := false
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Callee != value.Function || edge.Kind != mir.CallDirect || paramIdx >= len(edge.Arguments) || edge.Caller == nil || !reachable[edge.Caller] {
			continue
		}
		incoming = true
		c, e, caps, ok := resolveForwardedCallbackArgumentIR(module, reachable, edge.Caller.Value(edge.Arguments[paramIdx]), seen)
		if !ok {
			return nil, nil, nil, false
		}
		if e != nil {
			if target != nil || (extTarget != nil && !sameExternalFunctionIR(extTarget, e)) {
				return nil, nil, nil, false
			}
			extTarget = e
			continue
		}
		if extTarget != nil || c == nil || (target != nil && target != c) {
			return nil, nil, nil, false
		}
		target = c
		captures = caps
	}
	if !incoming || (target == nil && extTarget == nil) {
		return nil, nil, nil, false
	}
	return target, extTarget, captures, true
}

func resolveCallbackArgumentIR(value *mir.Value) (*mir.Func, *mir.ExternalFunc, []*mir.Value, bool) {
	if value == nil {
		return nil, nil, nil, false
	}
	if value.Kind == mir.ValFunc {
		if value.Callee != nil {
			return value.Callee, nil, nil, true
		}
		if value.ExtFunc != nil {
			return nil, value.ExtFunc, nil, value.ExtFunc.Signature != nil
		}
		return nil, nil, nil, false
	}
	if value.Kind != mir.ValInstr || value.Def == nil {
		return nil, nil, nil, false
	}
	switch value.Def.Operation {
	case mir.OpChangeType:
		if len(value.Def.Args) != 1 {
			return nil, nil, nil, false
		}
		return resolveCallbackArgumentIR(value.Function.Value(value.Def.Args[0]))
	case mir.OpMakeClosure:
		if len(value.Def.Args) == 0 {
			return nil, nil, nil, false
		}
		functionValue := value.Function.Value(value.Def.Args[0])
		if functionValue == nil || functionValue.Kind != mir.ValFunc {
			return nil, nil, nil, false
		}
		if functionValue.Callee == nil {
			if functionValue.ExtFunc != nil && functionValue.ExtFunc.Signature != nil {
				return nil, functionValue.ExtFunc, nil, true
			}
			return nil, nil, nil, false
		}
		captures := make([]*mir.Value, 0, len(value.Def.Args)-1)
		for _, captureID := range value.Def.Args[1:] {
			capture := value.Function.Value(captureID)
			if capture == nil {
				return nil, nil, nil, false
			}
			captures = append(captures, capture)
		}
		return functionValue.Callee, nil, captures, true
	default:
		return nil, nil, nil, false
	}
}

func sameExternalFunctionIR(left, right *mir.ExternalFunc) bool {
	if left == right {
		return true
	}
	if left == nil || right == nil || left.PkgPath != right.PkgPath || left.RelName != right.RelName ||
		len(left.TypeArgs) != len(right.TypeArgs) || !types.Identical(left.Signature, right.Signature) {
		return false
	}
	for index := range left.TypeArgs {
		if !types.Identical(types.Unalias(left.TypeArgs[index]), types.Unalias(right.TypeArgs[index])) {
			return false
		}
	}
	return true
}

func callbackCaptureLayoutIR(function *mir.Func, captures []*mir.Value) bool {
	if function == nil || function.Signature == nil || function.Signature.Variadic() || len(captures) != len(function.FreeVars) {
		return false
	}
	if len(captures) == 0 {
		return true
	}
	if function.Synthetic != "range-over-func yield" {
		if _, ok := function.Syntax.(*ast.FuncLit); !ok {
			return false
		}
	}
	for index, capture := range captures {
		freeVar := function.Value(function.FreeVars[index])
		if freeVar == nil || capture == nil || !types.Identical(types.Unalias(freeVar.Type), types.Unalias(capture.Type)) {
			return false
		}
		pointer, ok := types.Unalias(freeVar.Type).Underlying().(*types.Pointer)
		if !ok || !mir.IsMemoryType(pointer.Elem()) {
			return false
		}
	}
	return true
}

// SourceInstructionForIR maps one analyzed MIR instruction back to its source
// *ssa.Instruction. The builder index is transient and never attached to MIR.
func (builder *ModuleIRBuilder) SourceInstructionForIR(function *mir.Func, instruction *mir.Inst) ssa.Instruction {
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

// proofError produces a proof-required diagnostic matching internal's rejectProof.
func proofError(fset *token.FileSet, pos token.Pos, message string) error {
	return wrapProofError(fset, pos, diag.Errorf("%s", message))
}

func wrapProofError(fset *token.FileSet, pos token.Pos, err error) error {
	specs := diag.Specs()
	category := "proof requirement not satisfied"
	code := "proof-required"
	if len(specs) >= 4 {
		category = specs[3].Category
		code = specs[3].Code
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

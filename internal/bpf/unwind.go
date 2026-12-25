// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"sort"

	"github.com/cilium/ebpf/asm"
)

const (
	maxExplicitPanicDefers = 3
	maxRepeatedDefers      = 8
)

type deferSourceLocation struct {
	statement *ast.DeferStmt
	loop      *ast.ForStmt
	loopCount int
}

type deferSourceVisitor struct {
	path      []ast.Node
	locations []deferSourceLocation
	root      ast.Node
}

func (v *deferSourceVisitor) Visit(node ast.Node) ast.Visitor {
	if node == nil {
		if len(v.path) != 0 {
			v.path = v.path[:len(v.path)-1]
		}
		return v
	}
	if _, ok := node.(*ast.FuncLit); ok && node != v.root {
		return nil
	}
	v.path = append(v.path, node)
	statement, ok := node.(*ast.DeferStmt)
	if !ok {
		return v
	}
	location := deferSourceLocation{statement: statement}
	for _, parent := range v.path[:len(v.path)-1] {
		switch loop := parent.(type) {
		case *ast.ForStmt:
			location.loop = loop
			location.loopCount++
		case *ast.RangeStmt:
			location.loopCount++
		}
	}
	v.locations = append(v.locations, location)
	return v
}

func functionBodySyntax(node ast.Node) *ast.BlockStmt {
	switch syntax := node.(type) {
	case *ast.FuncDecl:
		return syntax.Body
	case *ast.FuncLit:
		return syntax.Body
	default:
		return nil
	}
}

func alignDeferOffset(offset, alignment int64) int64 {
	if alignment <= 1 {
		return offset
	}
	return (offset + alignment - 1) / alignment * alignment
}

func (b *backend) deferLoopCountOffset(storage repeatedDeferStorageIR) int16 {
	return int16(int64(storage.offset) + storage.plan.countOffset)
}

func (b *backend) deferLoopArgumentOffset(storage repeatedDeferStorageIR, slot, argument int) int16 {
	offset := int64(storage.offset) + storage.plan.recordOffset + int64(slot)*storage.plan.recordSize + storage.plan.argumentSlots[argument]
	return int16(offset)
}

func (b *backend) storeDeferImmediate(offset int16, value int64, size int) {
	if size == 8 {
		b.emit(asm.Mov.Imm(asm.R0, int32(value)), asm.StoreMem(asm.R10, offset, asm.R0, asm.DWord))
		return
	}
	b.emit(asm.StoreImm(asm.R10, offset, value, asmSize(size)))
}

func (b *backend) lowerRepeatedDeferRegistration(deferred *InstructionIR, storage repeatedDeferStorageIR) error {
	if deferred == nil || deferred.Operation != IROpDefer || storage.plan.maxCalls <= 0 || len(storage.plan.arguments) != len(storage.plan.argumentSizes) {
		return FormatError("repeated defer has an incomplete stack plan")
	}
	done := b.newLabel("defer_loop_registered")
	for slot := range storage.plan.maxCalls {
		next := b.newLabel("defer_loop_next_slot")
		b.emit(
			asm.LoadMem(asm.R0, asm.R10, b.deferLoopCountOffset(storage), asm.DWord),
			asm.JNE.Imm(asm.R0, int32(slot), next),
		)
		for index, argument := range storage.plan.arguments {
			value := b.irFunction.Value(argument)
			if value == nil {
				return FormatError("repeated defer argument has no IR value")
			}
			if err := b.loadIR(argument, asm.R0); err != nil {
				return err
			}
			b.normalize(asm.R0, value.Type)
			b.emit(asm.StoreMem(asm.R10, b.deferLoopArgumentOffset(storage, slot, index), asm.R0, asmSize(int(storage.plan.argumentSizes[index]))))
		}
		b.storeDeferImmediate(b.deferLoopCountOffset(storage), int64(slot+1), 8)
		b.emit(asm.Ja.Label(done))
		b.mark(next)
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerRepeatedDeferredCalls(deferred *InstructionIR, storage repeatedDeferStorageIR) error {
	if deferred == nil || deferred.Operation != IROpDefer {
		return FormatError("repeated defer has no IR instruction")
	}
	for slot := storage.plan.maxCalls - 1; slot >= 0; slot-- {
		skip := b.newLabel("defer_loop_skip")
		b.emit(
			asm.LoadMem(asm.R0, asm.R10, b.deferLoopCountOffset(storage), asm.DWord),
			asm.JLE.Imm(asm.R0, int32(slot), skip),
		)
		b.deferOverrides = make(map[ValueID][]int16, len(storage.plan.arguments))
		b.deferOverrideUses = make(map[ValueID]int, len(storage.plan.arguments))
		for index, argument := range storage.plan.arguments {
			b.deferOverrides[argument] = append(b.deferOverrides[argument], b.deferLoopArgumentOffset(storage, slot, index))
		}
		err := b.lowerDeferredCall(deferred)
		usedAllArguments := true
		for argument, offsets := range b.deferOverrides {
			if b.deferOverrideUses[argument] != len(offsets) {
				usedAllArguments = false
			}
		}
		b.deferOverrides = make(map[ValueID][]int16)
		b.deferOverrideUses = make(map[ValueID]int)
		if err != nil {
			return err
		}
		if !usedAllArguments {
			return FormatError("deferred packet-store lowering did not consume its saved arguments")
		}
		b.mark(skip)
	}
	return nil
}

// explicitPanicRecoveryPlanIR describes the bounded recovery form using only
// values and instructions from the compiler IR.
type explicitPanicRecoveryPlanIR struct {
	defers  []*InstructionIR
	panic   *InstructionIR
	send    *InstructionIR
	site    *InstructionIR
	result  *InstructionIR
	recover *InstructionIR
}

func planExplicitPanicRecoveryIR(function *FunctionIR, blocks []*BlockIR) (explicitPanicRecoveryPlanIR, bool) {
	if function == nil {
		return explicitPanicRecoveryPlanIR{}, false
	}
	var panicSite *InstructionIR
	for _, block := range blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpPanic {
				continue
			}
			if panicSite != nil {
				return explicitPanicRecoveryPlanIR{}, false
			}
			panicSite = instruction
		}
	}
	if panicSite == nil {
		return explicitPanicRecoveryPlanIR{}, false
	}
	return planPanicRecoveryAtSiteIR(function, blocks, panicSite)
}

func planClosedChannelSendRecoveryIR(function *FunctionIR, blocks []*BlockIR, send *InstructionIR) (explicitPanicRecoveryPlanIR, bool) {
	if send == nil || send.Operation != IROpSend {
		return explicitPanicRecoveryPlanIR{}, false
	}
	return planPanicRecoveryAtSiteIR(function, blocks, send)
}

func planPanicRecoveryAtSiteIR(function *FunctionIR, blocks []*BlockIR, site *InstructionIR) (explicitPanicRecoveryPlanIR, bool) {
	var plan explicitPanicRecoveryPlanIR
	if function == nil || function.Signature == nil || len(function.Blocks) == 0 ||
		function.Signature.Recv() != nil || function.Signature.Params().Len() > 5 ||
		function.Signature.Results().Len() != 1 || len(blocks) == 0 || site == nil ||
		site.Block == nil || site.Block.Function != function {
		return plan, false
	}
	for index := range function.Signature.Params().Len() {
		if !isScalar(function.Signature.Params().At(index).Type()) {
			return plan, false
		}
	}
	orderedBlocks, ok := topologicalUnwindBlocksIR(function, blocks)
	if !ok {
		return plan, false
	}
	resultType := function.Signature.Results().At(0).Type()
	resultName := function.Signature.Results().At(0).Name()
	if resultName == "" || !isScalar(resultType) {
		return plan, false
	}

	var allocations []*InstructionIR
	var closures []*InstructionIR
	var payload *InstructionIR
	var explicitPanics []*InstructionIR
	var sends []*InstructionIR
	siteFound := false
	for _, block := range orderedBlocks {
		for _, instruction := range block.Instructions {
			if instruction == site {
				siteFound = true
			}
			switch instruction.Operation {
			case IROpAlloc:
				// SSA gives this allocation the named result variable's source
				// position. IR preserves that position without needing the SSA
				// allocation comment.
				if instruction.Position != function.Signature.Results().At(0).Pos() {
					return plan, false
				}
				allocations = append(allocations, instruction)
			case IROpMakeClosure:
				closures = append(closures, instruction)
			case IROpMakeInterface:
				if payload != nil {
					return plan, false
				}
				payload = instruction
			case IROpDefer:
				plan.defers = append(plan.defers, instruction)
			case IROpPanic:
				explicitPanics = append(explicitPanics, instruction)
			case IROpSend:
				sends = append(sends, instruction)
			}
		}
	}
	if !siteFound || len(allocations) != 1 || len(plan.defers) == 0 ||
		len(plan.defers) > maxExplicitPanicDefers || len(closures) != len(plan.defers) {
		return explicitPanicRecoveryPlanIR{}, false
	}
	switch site.Operation {
	case IROpPanic:
		if len(explicitPanics) != 1 || explicitPanics[0] != site || payload == nil ||
			!instructionDominatesIR(payload, site) || len(site.Block.Successors) != 0 ||
			len(site.Args) != 1 || site.Args[0] != payload.ID ||
			len(payload.Args) != 1 || !constantPanicPayloadIR(function.Value(payload.Args[0])) {
			return explicitPanicRecoveryPlanIR{}, false
		}
		plan.panic = site
	case IROpSend:
		if len(blocks) != 1 || len(explicitPanics) != 0 || len(sends) != 1 || sends[0] != site ||
			payload != nil || site.Block == nil || len(site.Block.Successors) != 0 {
			return explicitPanicRecoveryPlanIR{}, false
		}
		plan.send = site
	default:
		return explicitPanicRecoveryPlanIR{}, false
	}
	plan.site = site
	plan.result = allocations[0]
	resultPointer, ok := types.Unalias(plan.result.Type).Underlying().(*types.Pointer)
	if !ok || !types.Identical(types.Unalias(resultPointer.Elem()), types.Unalias(resultType)) {
		return explicitPanicRecoveryPlanIR{}, false
	}
	closureSet := make(map[*InstructionIR]bool, len(closures))
	for _, closure := range closures {
		closureSet[closure] = true
	}
	recoverIndex := -1
	for index, deferred := range plan.defers {
		if !instructionDominatesIR(deferred, site) || deferred.Call == nil {
			return explicitPanicRecoveryPlanIR{}, false
		}
		closure, callee, ok := closureForDeferredCallIR(function, deferred.Call)
		if !ok || !closureSet[closure] || !instructionDominatesIR(closure, deferred) ||
			len(deferred.Call.Args) != 0 || len(closure.Args) != 2 ||
			closure.Args[1] != plan.result.ID || len(callee.FreeVars) != 1 {
			return explicitPanicRecoveryPlanIR{}, false
		}
		freeVar := callee.Value(callee.FreeVars[0])
		if freeVar == nil || !types.Identical(types.Unalias(freeVar.Type), types.Unalias(plan.result.Type)) {
			return explicitPanicRecoveryPlanIR{}, false
		}
		delete(closureSet, closure)
		recoverCall, valid := explicitDeferredResultClosureIR(callee, resultType)
		if !valid {
			return explicitPanicRecoveryPlanIR{}, false
		}
		if recoverCall != nil {
			if plan.recover != nil {
				return explicitPanicRecoveryPlanIR{}, false
			}
			plan.recover = recoverCall
			recoverIndex = index
		}
	}
	if len(closureSet) != 0 || plan.recover == nil || recoverIndex != len(plan.defers)-1 {
		return explicitPanicRecoveryPlanIR{}, false
	}
	return plan, true
}

func topologicalUnwindBlocksIR(function *FunctionIR, blocks []*BlockIR) ([]*BlockIR, bool) {
	reachable := make(map[*BlockIR]bool, len(blocks))
	for _, block := range blocks {
		if block == nil || block.Function != function {
			return nil, false
		}
		reachable[block] = true
	}
	if function == nil || len(function.Blocks) == 0 || !reachable[function.Blocks[0]] {
		return nil, false
	}
	indegree := make(map[*BlockIR]int, len(blocks))
	for _, block := range blocks {
		for _, predecessor := range block.Predecessors {
			if reachable[predecessor] {
				indegree[block]++
			}
		}
	}
	ready := make([]*BlockIR, 0, len(blocks))
	for _, block := range blocks {
		if indegree[block] == 0 {
			ready = append(ready, block)
		}
	}
	less := func(i, j int) bool { return ready[i].Index < ready[j].Index }
	sort.Slice(ready, less)
	ordered := make([]*BlockIR, 0, len(blocks))
	for len(ready) != 0 {
		block := ready[0]
		ready = ready[1:]
		ordered = append(ordered, block)
		for _, successor := range block.Successors {
			if !reachable[successor] {
				continue
			}
			indegree[successor]--
			if indegree[successor] == 0 {
				ready = append(ready, successor)
				sort.Slice(ready, less)
			}
		}
	}
	if len(ordered) != len(blocks) {
		return nil, false
	}
	return ordered, true
}

func instructionDominatesIR(dominator, instruction *InstructionIR) bool {
	if dominator == nil || instruction == nil || dominator.Block == nil || instruction.Block == nil ||
		dominator.Block.Function != instruction.Block.Function {
		return false
	}
	if dominator.Block != instruction.Block {
		return dominator.Block.Dominates(instruction.Block)
	}
	for _, candidate := range dominator.Block.Instructions {
		if candidate == dominator {
			return true
		}
		if candidate == instruction {
			return false
		}
	}
	return false
}

func constantPanicPayloadIR(value *ValueIR) bool {
	return value != nil && value.Kind == ValConst && value.Const != nil && value.Const.Kind() != constant.Unknown
}

func closureForDeferredCallIR(function *FunctionIR, call *CallCommonIR) (*InstructionIR, *FunctionIR, bool) {
	if function == nil || call == nil || call.StaticCallee == nil {
		return nil, nil, false
	}
	value := function.Value(call.Value)
	if value == nil || value.Def == nil || value.Def.Operation != IROpMakeClosure ||
		len(value.Def.Args) == 0 || call.StaticCallee != closureTargetIR(function, value.Def) {
		return nil, nil, false
	}
	return value.Def, call.StaticCallee, true
}

func closureTargetIR(function *FunctionIR, closure *InstructionIR) *FunctionIR {
	if function == nil || closure == nil || closure.Operation != IROpMakeClosure || len(closure.Args) == 0 {
		return nil
	}
	value := function.Value(closure.Args[0])
	if value == nil || value.Kind != ValFunc {
		return nil
	}
	return value.Callee
}

func explicitDeferredResultClosureIR(function *FunctionIR, resultType types.Type) (*InstructionIR, bool) {
	if function == nil || function.Signature == nil || function.Signature.Recv() != nil ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 0 ||
		len(function.FreeVars) != 1 || len(function.Blocks) != 1 || len(function.Blocks[0].Successors) != 0 {
		return nil, false
	}
	block := function.Blocks[0]
	var store *InstructionIR
	var recoverCall *InstructionIR
	storePosition, recoverPosition, returnPosition := -1, -1, -1
	for index, instruction := range block.Instructions {
		switch instruction.Operation {
		case IROpStore:
			if store != nil || len(instruction.Args) != 2 || instruction.Args[0] != function.FreeVars[0] {
				return nil, false
			}
			value := function.Value(instruction.Args[1])
			if value == nil || !isScalar(value.Type) || !types.AssignableTo(value.Type, resultType) ||
				!explicitResultExpressionIR(instruction.Args[1], function, resultType, make(map[ValueID]bool)) {
				return nil, false
			}
			store, storePosition = instruction, index
		case IROpCall:
			if !isRecoverBuiltinCallIR(instruction) || recoverCall != nil || !recoverResultIsDiscardedIR(function, instruction) {
				return nil, false
			}
			recoverCall, recoverPosition = instruction, index
		case IROpReturn:
			if len(instruction.Args) != 0 || returnPosition >= 0 {
				return nil, false
			}
			returnPosition = index
		case IROpBinOp, IROpUnOp:
			if !explicitResultExpressionIR(instruction.ID, function, resultType, make(map[ValueID]bool)) {
				return nil, false
			}
		default:
			return nil, false
		}
	}
	if store == nil || returnPosition < 0 || returnPosition != len(block.Instructions)-1 ||
		storePosition < 0 || storePosition >= returnPosition {
		return nil, false
	}
	if recoverCall != nil && (storePosition >= recoverPosition || recoverPosition >= returnPosition) {
		return nil, false
	}
	return recoverCall, true
}

func explicitResultExpressionIR(id ValueID, function *FunctionIR, resultType types.Type, seen map[ValueID]bool) bool {
	if id == NoValue || seen[id] {
		return id != NoValue
	}
	seen[id] = true
	value := function.Value(id)
	if value == nil {
		return false
	}
	if value.Kind == ValConst {
		return value.Const != nil && isScalar(value.Type) && types.AssignableTo(value.Type, resultType)
	}
	if !isScalar(value.Type) || !types.AssignableTo(value.Type, resultType) || value.Def == nil {
		return false
	}
	switch value.Def.Operation {
	case IROpUnOp:
		return value.Def.Token == token.MUL && len(value.Def.Args) == 1 &&
			value.Def.Args[0] == function.FreeVars[0] &&
			types.Identical(types.Unalias(value.Type), types.Unalias(resultType))
	case IROpBinOp:
		if len(value.Def.Args) != 2 {
			return false
		}
		switch value.Def.Token {
		case token.ADD, token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT:
		default:
			return false
		}
		left := function.Value(value.Def.Args[0])
		right := function.Value(value.Def.Args[1])
		return left != nil && right != nil && types.AssignableTo(left.Type, resultType) &&
			types.AssignableTo(right.Type, resultType) &&
			explicitResultExpressionIR(left.ID, function, resultType, seen) &&
			explicitResultExpressionIR(right.ID, function, resultType, seen)
	default:
		return false
	}
}

func recoverResultIsDiscardedIR(function *FunctionIR, call *InstructionIR) bool {
	if function == nil || call == nil || call.ID == NoValue {
		return false
	}
	value := function.Value(call.ID)
	return value != nil && len(value.Users) == 0
}

func recoverCallHasExplicitPanicPlanIR[T any](call *InstructionIR, functions map[*FunctionIR]T) bool {
	if !isRecoverBuiltinCallIR(call) || call.Block == nil || call.Block.Function == nil {
		return false
	}
	closure := call.Block.Function
	parent := closure.Parent
	if parent == nil {
		return false
	}
	if _, reachable := functions[parent]; !reachable {
		return false
	}
	plan, ok := planExplicitPanicRecoveryIR(parent, parent.Blocks)
	if !ok {
		for _, block := range parent.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpSend {
					continue
				}
				if candidate, supported := planClosedChannelSendRecoveryIR(parent, parent.Blocks, instruction); supported && candidate.recover == call {
					plan, ok = candidate, true
					break
				}
			}
			if ok {
				break
			}
		}
	}
	if !ok || plan.recover != call {
		return false
	}
	for _, deferred := range plan.defers {
		if deferred.Call != nil && deferred.Call.StaticCallee == closure {
			return true
		}
	}
	return false
}

func isRecoverBuiltinCallIR(call *InstructionIR) bool {
	return call != nil && call.Operation == IROpCall && call.Call != nil && call.Call.Builtin == "recover"
}

func recoverAlwaysReturnsNilIR[T any](call *InstructionIR, functions map[*FunctionIR]T) bool {
	if !isRecoverBuiltinCallIR(call) || call.Block == nil || call.Block.Function == nil {
		return false
	}
	target := call.Block.Function
	for caller := range functions {
		if caller == nil {
			continue
		}
		for _, block := range caller.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpDefer || instruction.Call == nil {
					continue
				}
				if instruction.Call.StaticCallee == target {
					return false
				}
				value := caller.Value(instruction.Call.Value)
				if value != nil && value.Def != nil && closureTargetIR(caller, value.Def) == target {
					return false
				}
			}
		}
	}
	return true
}

func recoverTypeAssertAlwaysFailsIR[T any](assertion *InstructionIR, functions map[*FunctionIR]T) bool {
	if assertion == nil || assertion.Operation != IROpTypeAssert || !assertion.CommaOk || !isScalar(assertion.Asserted) ||
		assertion.Block == nil || assertion.Block.Function == nil || len(assertion.Args) != 1 {
		return false
	}
	value := assertion.Block.Function.Value(assertion.Args[0])
	return value != nil && value.Def != nil && recoverAlwaysReturnsNilIR(value.Def, functions)
}

func recoverNilComparisonIR[T any](operation *InstructionIR, functions map[*FunctionIR]T) (bool, bool) {
	if operation == nil || operation.Operation != IROpBinOp ||
		operation.Token != token.EQL && operation.Token != token.NEQ || len(operation.Args) != 2 ||
		operation.Block == nil || operation.Block.Function == nil {
		return false, false
	}
	call, nilID := recoverComparisonOperandsIR(operation)
	if call == nil || !isNilIRConstant(operation.Block.Function.Value(nilID)) || !recoverAlwaysReturnsNilIR(call, functions) {
		return false, false
	}
	return operation.Token == token.EQL, true
}

func recoverComparisonOperandsIR(operation *InstructionIR) (*InstructionIR, ValueID) {
	if operation == nil || operation.Block == nil || operation.Block.Function == nil || len(operation.Args) != 2 {
		return nil, NoValue
	}
	function := operation.Block.Function
	for index, id := range operation.Args {
		value := function.Value(id)
		if value != nil && value.Def != nil && isRecoverBuiltinCallIR(value.Def) {
			return value.Def, operation.Args[1-index]
		}
	}
	return nil, NoValue
}

func isNilIRConstant(value *ValueIR) bool {
	return value != nil && value.Kind == ValConst && value.Const == nil
}

func recoverResultUsesSupportedOperationsIR[T any](call *InstructionIR, functions map[*FunctionIR]T) bool {
	if call == nil || call.Block == nil || call.Block.Function == nil {
		return false
	}
	value := call.Block.Function.Value(call.ID)
	if value == nil {
		return false
	}
	for _, referrer := range value.Users {
		switch referrer.Operation {
		case IROpBinOp:
			if _, ok := recoverNilComparisonIR(referrer, functions); !ok {
				return false
			}
		case IROpTypeAssert:
			if len(referrer.Args) != 1 || referrer.Args[0] != call.ID {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// repeatedDeferPlanIR is the ValueID-based form of repeatedDeferPlan.
type repeatedDeferPlanIR struct {
	maxCalls      int
	arguments     []ValueID
	argumentTypes []types.Type
	argumentSizes []int64
	argumentAlign []int64
	argumentSlots []int64
	recordOffset  int64
	recordSize    int64
	countOffset   int64
	totalSize     int64
	alignment     int64
}

type repeatedDeferStorageIR struct {
	plan   repeatedDeferPlanIR
	offset int16
}

func deferredCallsForAnalysisIR(function *FunctionIR, analysis *functionAnalysis) ([]*InstructionIR, bool) {
	if function == nil || analysis == nil {
		return nil, false
	}
	// A recovered explicit panic has no ordinary RunDefers edge in its panic
	// block. Its verified plan already proves that every registered defer is
	// ordered before the panic and that the final closure recovers it, so use
	// that plan for semantic validation and lowering as well as panic handling.
	if unwind, ok := planExplicitPanicRecoveryIR(function, function.Blocks); ok {
		return unwind.defers, true
	}
	if deferred, ok := deferredCallsForBlocksIR(function, function.Blocks); ok {
		return deferred, true
	}
	if len(analysis.DeferLoopPlansIR) != 1 {
		return nil, false
	}
	var repeated *InstructionIR
	for candidate := range analysis.DeferLoopPlansIR {
		repeated = candidate
	}
	count := 0
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpDefer {
				count++
			}
		}
	}
	if repeated == nil || count != 1 || analysis.DeferLoopPlansIR[repeated].MaxCalls <= 0 {
		return nil, false
	}
	return []*InstructionIR{repeated}, true
}

func deferredCallsForBlocksIR(function *FunctionIR, blocks []*BlockIR) ([]*InstructionIR, bool) {
	if function == nil || len(blocks) == 0 {
		return nil, false
	}
	orderedBlocks, ok := topologicalUnwindBlocksIR(function, blocks)
	if !ok {
		return deferredCallsWithLoopsIR(function, blocks)
	}
	reachable := make(map[*BlockIR]bool, len(blocks))
	for _, block := range blocks {
		reachable[block] = true
	}
	ordered := make([]*InstructionIR, 0)
	outgoingRuns := make(map[*BlockIR]map[int]bool, len(blocks))
	seenReturn := false
	for _, block := range orderedBlocks {
		counts := make(map[int]bool)
		if block == function.Blocks[0] {
			counts[0] = true
		} else {
			for _, predecessor := range block.Predecessors {
				if !reachable[predecessor] {
					continue
				}
				for count := range outgoingRuns[predecessor] {
					counts[count] = true
				}
			}
		}
		if len(counts) == 0 {
			return nil, false
		}
		blockReturns := false
		for _, instruction := range block.Instructions {
			switch instruction.Operation {
			case IROpDefer:
				for count := range counts {
					if count != 0 {
						return nil, false
					}
				}
				ordered = append(ordered, instruction)
			case IROpRunDefers:
				nextCounts := make(map[int]bool, len(counts))
				for count := range counts {
					if count != 0 {
						return nil, false
					}
					nextCounts[count+1] = true
				}
				counts = nextCounts
			case IROpReturn:
				seenReturn = true
				blockReturns = true
				if len(counts) != 1 || !counts[1] {
					return nil, false
				}
			case IROpPanic:
				if len(block.Successors) != 0 {
					return nil, false
				}
				blockReturns = true
			}
		}
		if len(block.Successors) == 0 && !blockReturns {
			return nil, false
		}
		outgoingRuns[block] = counts
	}
	if len(ordered) == 0 || !seenReturn {
		return nil, false
	}
	return ordered, true
}

// deferredCallsWithLoopsIR handles non-loop defer statements in functions whose
// CFG contains loops elsewhere. Every defer and RunDefers site must lie outside
// all cycles, execute at most once before normal return, and obey a unique
// dominance order so LIFO execution is statically unambiguous.
func deferredCallsWithLoopsIR(function *FunctionIR, blocks []*BlockIR) ([]*InstructionIR, bool) {
	if function == nil || len(blocks) == 0 {
		return nil, false
	}
	reachable := make(map[*BlockIR]bool, len(blocks))
	for _, block := range blocks {
		reachable[block] = true
	}
	canReach := func(src, dst *BlockIR) bool {
		if src == nil || dst == nil {
			return false
		}
		visited := make(map[*BlockIR]bool, len(blocks))
		queue := make([]*BlockIR, 0, len(src.Successors))
		for _, succ := range src.Successors {
			if reachable[succ] && !visited[succ] {
				visited[succ] = true
				queue = append(queue, succ)
			}
		}
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			if cur == dst {
				return true
			}
			for _, succ := range cur.Successors {
				if reachable[succ] && !visited[succ] {
					visited[succ] = true
					queue = append(queue, succ)
				}
			}
		}
		return false
	}

	var defers []*InstructionIR
	var runs []*InstructionIR
	instIndex := make(map[*InstructionIR]int)
	seenReturn := false
	for _, block := range blocks {
		seenRunInBlock := false
		blockReturns := false
		for idx, inst := range block.Instructions {
			instIndex[inst] = idx
			switch inst.Operation {
			case IROpDefer:
				if seenRunInBlock || canReach(block, block) {
					return nil, false
				}
				defers = append(defers, inst)
			case IROpRunDefers:
				if seenRunInBlock || canReach(block, block) {
					return nil, false
				}
				seenRunInBlock = true
				runs = append(runs, inst)
			case IROpReturn:
				seenReturn = true
				blockReturns = true
				if !seenRunInBlock {
					return nil, false
				}
			case IROpPanic:
				if len(block.Successors) != 0 {
					return nil, false
				}
				blockReturns = true
			}
		}
		if len(block.Successors) == 0 && !blockReturns {
			return nil, false
		}
	}
	if len(defers) == 0 || !seenReturn {
		return nil, false
	}
	for _, run := range runs {
		for _, d := range defers {
			if canReach(run.Block, d.Block) {
				return nil, false
			}
		}
		for _, otherRun := range runs {
			if canReach(run.Block, otherRun.Block) {
				return nil, false
			}
		}
	}
	if len(defers) > 1 {
		// Require a strict total dominance order across all defer sites.
		for i := 0; i < len(defers); i++ {
			for j := i + 1; j < len(defers); j++ {
				a, b := defers[i], defers[j]
				if a.Block == b.Block {
					continue
				}
				if !a.Block.Dominates(b.Block) && !b.Block.Dominates(a.Block) {
					return nil, false
				}
			}
		}
		sort.SliceStable(defers, func(i, j int) bool {
			a, b := defers[i], defers[j]
			if a.Block == b.Block {
				return instIndex[a] < instIndex[b]
			}
			return a.Block.Dominates(b.Block)
		})
	}
	return defers, true
}

func planRepeatedDefersIR(function *FunctionIR, info *types.Info, blocks []*BlockIR, sizes types.Sizes, packagePath string) map[*InstructionIR]repeatedDeferPlanIR {
	if function == nil || info == nil || sizes == nil {
		return nil
	}
	body := functionBodySyntax(function.Syntax)
	if body == nil {
		return nil
	}
	visitor := &deferSourceVisitor{root: function.Syntax}
	ast.Walk(visitor, body)
	if len(visitor.locations) != 1 {
		return nil
	}
	location := visitor.locations[0]
	if location.loop == nil || location.loopCount != 1 {
		return nil
	}
	loopPlan, ok := planSourceLoop(location.loop, info, body)
	if !ok || !loopPlan.HasStaticMaximum || loopPlan.MaximumIterations <= 0 || loopPlan.MaximumIterations > maxRepeatedDefers {
		return nil
	}
	var deferred *InstructionIR
	for _, block := range blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpDefer || instruction.Position != location.statement.Defer {
				continue
			}
			if deferred != nil {
				return nil
			}
			deferred = instruction
		}
	}
	if deferred == nil || deferred.Call == nil {
		return nil
	}
	_, _, _, valArgIdx, ok := matchEndianWriteCalleeIR(deferred.Call.StaticCallee)
	if !ok || valArgIdx >= len(deferred.Call.Args) {
		return nil
	}
	arguments := make([]ValueID, 0, 1)
	if value := function.Value(deferred.Call.Args[valArgIdx]); value != nil && value.Kind != ValConst {
		arguments = append(arguments, deferred.Call.Args[valArgIdx])
	}
	plan := repeatedDeferPlanIR{
		maxCalls:      loopPlan.MaximumIterations,
		arguments:     arguments,
		argumentTypes: make([]types.Type, len(arguments)),
		argumentSizes: make([]int64, len(arguments)),
		argumentAlign: make([]int64, len(arguments)),
		argumentSlots: make([]int64, len(arguments)),
		alignment:     8,
		countOffset:   0,
		recordOffset:  8,
	}
	for index, id := range plan.arguments {
		value := function.Value(id)
		if value == nil {
			return nil
		}
		typ := types.Unalias(value.Type)
		if !isInteger(typ) {
			return nil
		}
		size := sizes.Sizeof(typ)
		alignment := sizes.Alignof(typ)
		if size <= 0 || size > 8 || alignment <= 0 || alignment > 8 {
			return nil
		}
		plan.argumentTypes[index] = typ
		plan.argumentSizes[index] = size
		plan.argumentAlign[index] = alignment
		plan.recordSize = alignDeferOffset(plan.recordSize, alignment)
		plan.argumentSlots[index] = plan.recordSize
		plan.recordSize += size
		if alignment > plan.alignment {
			plan.alignment = alignment
		}
	}
	plan.recordSize = alignDeferOffset(plan.recordSize, plan.alignment)
	plan.totalSize = plan.recordOffset + int64(plan.maxCalls)*plan.recordSize
	if plan.totalSize <= 0 || plan.totalSize > maxStackBytes {
		return nil
	}
	return map[*InstructionIR]repeatedDeferPlanIR{deferred: plan}
}

func repeatedDeferStorageBytesIR(plans map[*InstructionIR]repeatedDeferPlanIR) (int, error) {
	var total int64
	for _, plan := range plans {
		if plan.totalSize < 0 || total > int64(maxStackBytes)-plan.totalSize {
			return 0, FormatError("repeated defer stack reservation exceeds the BPF stack budget")
		}
		total += plan.totalSize
	}
	return int(total), nil
}

type unwindLowerer struct{}

func (l *unwindLowerer) reservedRegs(_ *FunctionIR) []asm.Register { return nil }

func (l *unwindLowerer) reserveStack(_ *backend) error { return nil }

func (l *unwindLowerer) lower(_ *backend, _ *BlockIR, _ *InstructionIR) (bool, error) {
	return false, nil
}

type iterNumScope struct {
	loop    *IterNumLoop
	slotOff int16
}

func (b *backend) reserveIterNumSlots() error {
	if len(b.iterNumLoops) == 0 {
		return nil
	}
	loops := make([]*IterNumLoop, 0, len(b.iterNumLoops))
	for header, loop := range b.iterNumLoops {
		if header == nil || loop == nil || header.Function != b.irFunction {
			continue
		}
		loops = append(loops, loop)
	}
	if len(loops) == 0 {
		return nil
	}
	// Deterministic outer-to-inner ordering (larger BodyBlocks first, tie-broken by Header.Index).
	sort.Slice(loops, func(i, j int) bool {
		if len(loops[i].BodyBlocks) != len(loops[j].BodyBlocks) {
			return len(loops[i].BodyBlocks) > len(loops[j].BodyBlocks)
		}
		return loops[i].Header.Index < loops[j].Header.Index
	})
	b.iterNumScopes = make(map[*BlockIR]*iterNumScope, len(loops))
	b.activeIterSlots = make([]*iterNumScope, 0, len(loops))
	b.iterNumSkipSteps = make(map[*InstructionIR]bool, len(loops))
	for _, loop := range loops {
		slotOff, err := b.allocateAligned(8, 8)
		if err != nil {
			return wrapSourceError(b.fset, loop.Header.Instructions[0].Position, err)
		}
		scope := &iterNumScope{loop: loop, slotOff: slotOff}
		b.iterNumScopes[loop.Header] = scope
		b.activeIterSlots = append(b.activeIterSlots, scope)
		if loop.StepInst != nil {
			if stepVal := b.irFunction.Value(loop.StepInst.ID); stepVal != nil && len(stepVal.Users) == 1 &&
				stepVal.Users[0] != nil && stepVal.Users[0].ID == loop.IndexValue {
				b.iterNumSkipSteps[loop.StepInst] = true
			}
		}
	}
	return nil
}

func (b *backend) activeIterScopesAt(block *BlockIR) []*iterNumScope {
	if block == nil || len(b.activeIterSlots) == 0 {
		return nil
	}
	var scopes []*iterNumScope
	for _, scope := range b.activeIterSlots {
		if scope.loop.BodyBlocks[block] {
			scopes = append(scopes, scope)
		}
	}
	sortIterScopesInnermostFirst(scopes)
	return scopes
}

func (b *backend) exitedIterScopes(from, to *BlockIR) []*iterNumScope {
	if from == nil || to == nil || len(b.activeIterSlots) == 0 {
		return nil
	}
	var scopes []*iterNumScope
	for _, scope := range b.activeIterSlots {
		if scope.loop.BodyBlocks[from] && !scope.loop.BodyBlocks[to] {
			scopes = append(scopes, scope)
		}
	}
	sortIterScopesInnermostFirst(scopes)
	return scopes
}

func (b *backend) enteredIterScopes(from, to *BlockIR) []*iterNumScope {
	if from == nil || to == nil || len(b.activeIterSlots) == 0 {
		return nil
	}
	var scopes []*iterNumScope
	for _, scope := range b.activeIterSlots {
		if scope.loop.Header == to && !scope.loop.BodyBlocks[from] {
			scopes = append(scopes, scope)
		}
	}
	sort.Slice(scopes, func(i, j int) bool {
		if len(scopes[i].loop.BodyBlocks) != len(scopes[j].loop.BodyBlocks) {
			return len(scopes[i].loop.BodyBlocks) > len(scopes[j].loop.BodyBlocks)
		}
		return scopes[i].loop.Header.Index < scopes[j].loop.Header.Index
	})
	return scopes
}

func sortIterScopesInnermostFirst(scopes []*iterNumScope) {
	sort.Slice(scopes, func(i, j int) bool {
		if len(scopes[i].loop.BodyBlocks) != len(scopes[j].loop.BodyBlocks) {
			return len(scopes[i].loop.BodyBlocks) < len(scopes[j].loop.BodyBlocks)
		}
		return scopes[i].loop.Header.Index > scopes[j].loop.Header.Index
	})
}

func (b *backend) emitDestroyIterScopesLIFO(scopes []*iterNumScope) {
	for _, scope := range scopes {
		b.emitIterNumDestroy(scope.slotOff)
	}
}

func (b *backend) emitDestroyActiveItersForBlock(block *BlockIR) {
	if b.blockItersDestroyed || block == nil || len(b.activeIterSlots) == 0 {
		return
	}
	scopes := b.activeIterScopesAt(block)
	if len(scopes) == 0 {
		return
	}
	b.emitDestroyIterScopesLIFO(scopes)
	b.blockItersDestroyed = true
}

func (b *backend) emitEdgeIterTransitions(from, to *BlockIR) error {
	if len(b.activeIterSlots) == 0 {
		return nil
	}
	if exited := b.exitedIterScopes(from, to); len(exited) > 0 {
		b.emitDestroyIterScopesLIFO(exited)
	}
	if entered := b.enteredIterScopes(from, to); len(entered) > 0 {
		for _, scope := range entered {
			if err := b.loadIR(scope.loop.Start, asm.R2); err != nil {
				return err
			}
			if err := b.loadIR(scope.loop.End, asm.R3); err != nil {
				return err
			}
			if scope.loop.EndInclusive {
				b.emit(asm.Add.Imm(asm.R3, 1))
			}
			b.emitIterNumNew(scope.slotOff)
		}
	}
	return nil
}

func (b *backend) lowerIterNumHeader(scope *iterNumScope) error {
	loop := scope.loop
	exitTarget := b.edgeTargetIR(loop.Header, loop.Exit)
	bodyTarget := b.edgeTargetIR(loop.Header, loop.Body)
	b.emitIterNumNext(scope.slotOff)
	b.emit(
		asm.JEq.Imm(asm.R0, 0, exitTarget),
		asm.LoadMem(asm.R0, asm.R0, 0, asm.Word),
	)
	if err := b.storeIR(loop.IndexValue, asm.R0); err != nil {
		return err
	}
	b.emit(asm.Ja.Label(bodyTarget))
	return nil
}

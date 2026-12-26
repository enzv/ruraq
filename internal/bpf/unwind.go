// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"sort"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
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

// linearResourceKind classifies linear BPF resources that release on a unified
// LIFO unwind stack (Task, kptr, Arena, Mutex, dynptr, wq, timer, bpf_iter_num).
type linearResourceKind uint8

const (
	linearResIterNum linearResourceKind = iota + 1
	linearResKptr
	linearResTask
	linearResKsock
	linearResFileDynptr
	linearResArena
	linearResMutex
	linearResWorkqueue
	linearResTimer
)

type linearUnwindEntry struct {
	kind    linearResourceKind
	slotOff int16
	kfunc   string
	mapName string
	ptrVal  ValueID
	pages   uint32
}

type linearUnwindStack struct {
	entries []linearUnwindEntry
}

func (s *linearUnwindStack) push(e linearUnwindEntry) {
	s.entries = append(s.entries, e)
}

func (s *linearUnwindStack) unwindLIFO(b *backend) error {
	for i := len(s.entries) - 1; i >= 0; i-- {
		if err := b.emitLinearResourceRelease(s.entries[i]); err != nil {
			return err
		}
	}
	s.entries = s.entries[:0]
	return nil
}

func (b *backend) emitLinearResourceRelease(e linearUnwindEntry) error {
	switch e.kind {
	case linearResIterNum:
		b.emitIterNumDestroy(e.slotOff)
	case linearResKptr:
		if e.kfunc != "" {
			b.emit(kfuncCall(e.kfunc))
		} else {
			b.emit(asm.Mov.Imm(asm.R2, 0), kfuncCall("bpf_obj_drop_impl"))
		}
	case linearResTask:
		b.emit(kfuncCall(taskReleaseKfunc))
	case linearResKsock:
		b.emit(kfuncCall("bpf_ksock_release"))
	case linearResFileDynptr:
		b.emit(asm.Mov.Reg(asm.R1, asm.R10), asm.Add.Imm(asm.R1, int32(e.slotOff)), kfuncCall("bpf_dynptr_file_discard"))
	case linearResArena:
		return b.emitArenaFreePages(e.mapName, e.ptrVal, e.pages)
	case linearResMutex:
		if e.kfunc != "" {
			b.emit(kfuncCall(e.kfunc))
		} else {
			b.emit(kernelHelperInstruction(asm.FnSpinUnlock))
		}
	case linearResWorkqueue, linearResTimer:
		if e.kfunc != "" {
			b.emit(kfuncCall(e.kfunc))
		}
	}
	return nil
}

func (b *backend) emitDestroyIterScopesLIFO(scopes []*iterNumScope) {
	var stack linearUnwindStack
	// scopes are ordered innermost-first; push outermost-first so LIFO unwinds innermost-first.
	for i := len(scopes) - 1; i >= 0; i-- {
		stack.push(linearUnwindEntry{kind: linearResIterNum, slotOff: scopes[i].slotOff})
	}
	_ = stack.unwindLIFO(b)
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

func (b *backend) lowerDynamicObjectCallIR(call *InstructionIR) error {
	ownership := functionPlanOwnership(b.functionPlan)
	if call == nil || call.Call == nil || ownership == nil {
		return FormatError("dynamic BPF objects require object BTF and local type-ID relocation support")
	}
	operation, ok := ownership.Call(call)
	if !ok {
		return FormatError("dynamic object call has no ownership proof in FunctionPlan")
	}
	registers, err := currentBPF.Helper.Arguments(2)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	switch operation.Kind {
	case dynamicObjectAllocate:
		if operation.Kfunc != "" {
			if len(call.Call.Args) != 1 {
				return FormatError("allocation method lost its checked receiver")
			}
			if err := b.loadIR(call.Call.Args[0], registers[0]); err != nil {
				return err
			}
			b.emit(kfuncCall(operation.Kfunc))
			return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
		}
		if operation.BTF == nil {
			return FormatError("NewObject has no checked local BTF type")
		}
		label := b.valueLabelIR(call.ID, "object_type_id")
		b.mark(label)
		b.emit(asm.LoadImm(registers[0], 0, asm.DWord))
		b.coreRelocations = append(b.coreRelocations, coreRelocation{
			Symbol:     label,
			Accessor:   "0",
			Kind:       coreTypeIDLocal,
			TargetType: operation.BTF,
		})
		b.emit(asm.Mov.Imm(registers[1], 0), kfuncCall("bpf_obj_new_impl"))
		return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
	case dynamicObjectRelease:
		if len(call.Call.Args) != 1 {
			return FormatError("DropObject lost its checked pointer argument")
		}
		if err := b.loadIR(call.Call.Args[0], registers[0]); err != nil {
			return err
		}
		if operation.Kfunc != "" {
			b.emit(kfuncCall(operation.Kfunc))
			if operation.Kfunc == taskReleaseKfunc {
				b.emit(asm.Mov.Imm(asm.R0, 0))
				return b.storeIR(call.ID, asm.R0)
			}
			return nil
		}
		b.emit(asm.Mov.Imm(registers[1], 0), kfuncCall("bpf_obj_drop_impl"))
	case dynamicObjectDialUDP:
		return b.lowerDialUDDIR(call)
	case dynamicObjectKptrAcquire:
		return b.lowerKptrAcquireIR(call, operation)
	case dynamicObjectKptrSwap:
		return b.lowerKptrSwapOrStoreIR(call, operation, false)
	case dynamicObjectKptrStore:
		return b.lowerKptrSwapOrStoreIR(call, operation, true)
	case dynamicObjectKptrSet:
		return b.lowerKptrSetIR(call, operation)
	case dynamicObjectKptrClear:
		return b.lowerKptrClearIR(call, operation)
	case dynamicObjectSocketWrite:
		return b.lowerKernelSocketWriteIR(call, call.Call.Args[0], call.Call.Args[1])
	case dynamicObjectSocketRelease:
		return b.lowerKernelSocketReleaseIR(call)
	case dynamicObjectBinaryFile:
		return b.lowerBinaryParametersFileIR(call)
	case dynamicObjectFileReadAt:
		if operation.Kfunc == "bpf_dynptr_from_xdp" {
			return b.lowerFragmentReadIR(call)
		}
		if len(call.Call.Args) != 3 {
			return FormatError("kernelFile.ReadAt requires a receiver, destination, and offset")
		}
		return b.lowerKernelFileReadAtIR(call, call.Call.Args[0], call.Call.Args[1], call.Call.Args[2])
	default:
		return FormatError("unknown dynamic object operation %d", operation.Kind)
	}
	return nil
}

func (b *backend) zeroValueStorageIR(value ValueID) {
	if register, ok := b.registersIR[value]; ok {
		b.emit(asm.Mov.Imm(register, 0))
	}
	if offset, ok := b.slotsIR[value]; ok {
		b.emit(asm.StoreImm(asm.R10, offset, 0, asm.DWord))
	}
}

func (b *backend) correlatedErrorBranchPointerIR(errValue ValueID) (ValueID, bool) {
	if b == nil || functionPlanOwnership(b.functionPlan) == nil {
		return NoValue, false
	}
	value := b.irValue(errValue)
	if value == nil || value.Def == nil {
		return NoValue, false
	}
	call := value.Def
	if call.Operation == IROpExtract {
		if call.FieldIdx != 1 || len(call.Args) == 0 {
			return NoValue, false
		}
		tuple := b.irValue(call.Args[0])
		if tuple == nil || tuple.Def == nil {
			return NoValue, false
		}
		call = tuple.Def
	}
	if call.Call == nil {
		return NoValue, false
	}
	operation, found := functionPlanOwnership(b.functionPlan).Call(call)
	if !found {
		return NoValue, false
	}
	if operation.Kind == dynamicObjectDialUDP || operation.Kind == dynamicObjectKptrAcquire {
		if operation.PtrExtractIR != nil {
			return operation.PtrExtractIR.ID, false
		}
	}
	if operation.Kind == dynamicObjectKptrSwap && !operation.InputNil && len(call.Call.Args) >= 2 {
		return call.Call.Args[1], true
	}
	if operation.Kind == dynamicObjectKptrStore && !operation.InputNil && len(call.Call.Args) >= 2 {
		return call.Call.Args[1], true
	}
	return NoValue, false
}

func (b *backend) emitErrnoFromSignedR0(dst asm.Register, prefix string) {
	negLabel := b.newLabel(prefix + "_neg")
	doneLabel := b.newLabel(prefix + "_done")
	// Sign-extend 32-bit int32 in R0 to 64-bit.
	b.emit(
		asm.LSh.Imm(asm.R0, 32),
		asm.ArSh.Imm(asm.R0, 32),
		asm.JSLT.Imm(asm.R0, 0, negLabel),
		// Unexpected non-negative error code => syscall.EIO (5)
		asm.LoadImm(dst, int64(bpfErrorTagErrno|uint64(linuxErrnoEIO)), asm.DWord),
		asm.Ja.Label(doneLabel),
	)
	b.mark(negLabel)
	b.emit(
		asm.Neg.Imm(asm.R0, 0),
		asm.Mov.Reg32(asm.R0, asm.R0),
		asm.LoadImm(dst, int64(bpfErrorTagErrno), asm.DWord),
		asm.Or.Reg(dst, asm.R0),
	)
	b.mark(doneLabel)
}

func (b *backend) lowerKptrAcquireIR(call *InstructionIR, op dynamicObjectCall) error {
	done := b.valueLabelIR(call.ID, "kptr_acq_done")
	empty := b.valueLabelIR(call.ID, "kptr_acq_empty")
	unavail := b.valueLabelIR(call.ID, "kptr_acq_unavail")
	useRCU := op.Slot.Resource.RequiresRCUOnKptrAcq && programContractIsSleepable(b.contract)

	if err := b.emitResolveKptrSlotIR(call, op, asm.R0, unavail); err != nil {
		return err
	}

	// Step 2: Enter RCU read-side critical section when required by sleepable contract.
	if useRCU {
		b.emit(
			asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R0, asm.DWord),
			kfuncCall("bpf_rcu_read_lock"),
			asm.LoadMem(asm.R0, asm.R10, b.ksockScratch+8, asm.DWord),
		)
	}

	// Step 3: Protected read of kptr slot.
	b.emit(
		asm.LoadMem(asm.R1, asm.R0, 0, asm.DWord),
		asm.JEq.Imm(asm.R1, 0, empty),
		kfuncCall(op.Kfunc),
		asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R0, asm.DWord),
	)
	if useRCU {
		b.emit(kfuncCall("bpf_rcu_read_unlock"))
	}
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, b.ksockScratch+8, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(empty)
	if useRCU {
		b.emit(kfuncCall("bpf_rcu_read_unlock"))
	}
	b.mark(unavail)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) emitKptrRelease(kfunc string) {
	_ = b.emitLinearResourceRelease(linearUnwindEntry{kind: linearResKptr, kfunc: kfunc})
}

func (b *backend) emitResolveKptrSlotIR(call *InstructionIR, op dynamicObjectCall, dst asm.Register, unavail string) error {
	if op.Slot.IsGlobal {
		b.emit(
			asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference(op.Slot.MapName),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.ksockScratch)),
			kernelHelperInstruction(asm.FnMapLookupElem),
			asm.JEq.Imm(asm.R0, 0, unavail),
		)
		if dst != asm.R0 {
			b.emit(asm.Mov.Reg(dst, asm.R0))
		}
		return nil
	}
	if err := b.loadIR(call.Call.Args[0], dst); err != nil {
		return err
	}
	b.emit(asm.JEq.Imm(dst, 0, unavail))
	return nil
}

func (b *backend) lowerKptrSwapOrStoreIR(call *InstructionIR, op dynamicObjectCall, isStore bool) error {
	unavail := b.valueLabelIR(call.ID, "kptr_xchg_unavail")
	done := b.valueLabelIR(call.ID, "kptr_xchg_done")

	if err := b.emitResolveKptrSlotIR(call, op, asm.R1, unavail); err != nil {
		return err
	}

	// Step 2: Load new reference into R2 and exchange.
	if op.InputNil {
		b.emit(asm.Mov.Imm(asm.R2, 0))
	} else {
		if err := b.loadIR(call.Call.Args[1], asm.R2); err != nil {
			return err
		}
	}
	b.emit(kernelHelperInstruction(asm.FnKptrXchg))
	// Input reference has been consumed on the success path; clear its storage
	// so verifier-visible correlated error checks know it is no longer live.
	if !op.InputNil {
		b.zeroValueStorageIR(call.Call.Args[1])
	}

	if isStore {
		b.emit(
			asm.JEq.Imm(asm.R0, 0, done),
			asm.Mov.Reg(asm.R1, asm.R0),
		)
		b.emitKptrRelease(op.Kfunc)
		b.emit(asm.Ja.Label(done))

		b.mark(unavail)
		// When the map slot lookup fails (or the verifier explores the NULL
		// branch on kernels before 6.13), release the unconsumed input kptr.
		if !op.InputNil {
			if err := b.loadIR(call.Call.Args[1], asm.R1); err != nil {
				return err
			}
			b.zeroValueStorageIR(call.Call.Args[1])
			b.emit(asm.JEq.Imm(asm.R1, 0, done))
			b.emitKptrRelease(op.Kfunc)
		}
		b.mark(done)
		return nil
	}

	// Swap returns old *T (or nil on lookup failure).
	b.emit(asm.Ja.Label(done))
	b.mark(unavail)
	if !op.InputNil {
		unavailNil := b.valueLabelIR(call.ID, "kptr_xchg_unavail_nil")
		if err := b.loadIR(call.Call.Args[1], asm.R1); err != nil {
			return err
		}
		b.zeroValueStorageIR(call.Call.Args[1])
		b.emit(asm.JEq.Imm(asm.R1, 0, unavailNil))
		b.emitKptrRelease(op.Kfunc)
		b.mark(unavailNil)
	}
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerKptrSetIR(call *InstructionIR, op dynamicObjectCall) error {
	if op.BTF == nil || b.ksockScratch == 0 {
		return FormatError("atomic.Pointer.Store(new(v)) is missing checked object metadata or scratch storage")
	}
	unavailable := b.valueLabelIR(call.ID, "kptr_set_unavailable")
	allocated := b.valueLabelIR(call.ID, "kptr_set_allocated")
	dropOld := b.valueLabelIR(call.ID, "kptr_set_drop_old")
	done := b.valueLabelIR(call.ID, "kptr_set_done")
	typeID := b.newLabel("kptr_set_type_id")
	b.emit(asm.StoreImm(asm.R10, b.ksockScratch+8, 0, asm.DWord))
	b.mark(typeID)
	b.emit(asm.LoadImm(asm.R1, 0, asm.DWord))
	b.coreRelocations = append(b.coreRelocations, coreRelocation{Symbol: typeID, Accessor: "0", Kind: coreTypeIDLocal, TargetType: op.BTF})
	b.emit(asm.Mov.Imm(asm.R2, 0), kfuncCall("bpf_obj_new_impl"), asm.JEq.Imm(asm.R0, 0, unavailable), asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R0, asm.DWord))
	// Copy initialized value from the local *T allocation into the newly allocated kernel object.
	if err := b.loadIR(call.Call.Args[1], asm.R2); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R1, asm.R10, b.ksockScratch+8, asm.DWord))
	if err := b.copyAggregateFieldsZeroPadded(op.Object, asm.R2, 0, asm.R1, 0); err != nil {
		return err
	}
	if err := b.emitResolveKptrSlotIR(call, op, asm.R1, unavailable); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R2, asm.R10, b.ksockScratch+8, asm.DWord), kernelHelperInstruction(asm.FnKptrXchg), asm.JEq.Imm(asm.R0, 0, allocated))
	b.mark(dropOld)
	b.emit(asm.Mov.Reg(asm.R1, asm.R0))
	b.emitKptrRelease(op.Kfunc)
	b.mark(allocated)
	b.emit(asm.Ja.Label(done))
	b.mark(unavailable)
	b.emit(asm.LoadMem(asm.R1, asm.R10, b.ksockScratch+8, asm.DWord), asm.JEq.Imm(asm.R1, 0, done))
	b.emitKptrRelease(op.Kfunc)
	b.mark(done)
	return nil
}

func (b *backend) lowerKptrClearIR(call *InstructionIR, op dynamicObjectCall) error {
	done := b.valueLabelIR(call.ID, "kptr_clear_done")
	if err := b.emitResolveKptrSlotIR(call, op, asm.R1, done); err != nil {
		return err
	}
	b.emit(asm.Mov.Imm(asm.R2, 0), kernelHelperInstruction(asm.FnKptrXchg), asm.JEq.Imm(asm.R0, 0, done), asm.Mov.Reg(asm.R1, asm.R0))
	b.emitKptrRelease(op.Kfunc)
	b.mark(done)
	return nil
}

func (b *backend) lowerDialUDDIR(call *InstructionIR) error {
	ownership := functionPlanOwnership(b.functionPlan)
	if ownership == nil || ownership.KsockLayout == nil {
		return FormatError("DialUDP requires reference kernel BTF with struct bpf_ksock, bpf_ksock_create_opts, and union bpf_ksock_addr")
	}
	layout, _ := ownership.KsockLayout.(*ksockBTFLayout)
	ptrOff, errOff, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("DialUDP tuple storage was not allocated")
	}
	errOutOff, hasErrOut := b.dialErrOutSlotsIR[call]
	if !hasErrOut {
		return FormatError("DialUDP error output slot was not allocated")
	}
	optsOff := b.ksockScratch
	addrOff := b.ksockScratch

	invalidAddr := b.valueLabelIR(call.ID, "dial_invalid")
	v6Opts := b.valueLabelIR(call.ID, "dial_v6_opts")
	doCreate := b.valueLabelIR(call.ID, "dial_create")
	createFailed := b.valueLabelIR(call.ID, "dial_create_fail")
	buildV6 := b.valueLabelIR(call.ID, "dial_addr_v6")
	buildV4In6 := b.valueLabelIR(call.ID, "dial_addr_v4in6")
	doConnect := b.valueLabelIR(call.ID, "dial_connect")
	connectFail := b.valueLabelIR(call.ID, "dial_connect_fail")
	done := b.valueLabelIR(call.ID, "dial_done")

	if len(call.Call.Args) != 3 {
		return FormatError("net.DialUDP requires (network, laddr, raddr) arguments")
	}
	netVal := b.irFunction.Value(call.Call.Args[0])
	if netVal == nil || netVal.Kind != ValConst || netVal.Const == nil || netVal.Const.Kind() != constant.String {
		return FormatError("net.DialUDP network must be constant \"udp\", \"udp4\", or \"udp6\"")
	}
	netName := constant.StringVal(netVal.Const)
	if netName != "udp" && netName != "udp4" && netName != "udp6" {
		return FormatError("net.DialUDP network %q is unsupported; use \"udp\", \"udp4\", or \"udp6\"", netName)
	}
	laddrVal := b.irFunction.Value(call.Call.Args[1])
	if laddrVal != nil && !laddrVal.IsNil() {
		return FormatError("net.DialUDP laddr must be nil in eBPF")
	}
	raddrVal := b.irFunction.Value(call.Call.Args[2])
	if raddrVal == nil || raddrVal.Def == nil || raddrVal.Def.Operation != IROpCall || raddrVal.Def.Call == nil ||
		!isNetUDPAddrFromAddrPortIR(raddrVal.Def.Call.ExternalFunction()) || len(raddrVal.Def.Call.Args) != 1 {
		return FormatError("net.DialUDP raddr must be constructed via net.UDPAddrFromAddrPort(addr)")
	}
	addrPortVal := b.irFunction.Value(raddrVal.Def.Call.Args[0])

	// Validate address kind and populate bpf_ksock_create_opts.
	if err := b.loadAggregateAddress(addrPortVal, asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
		asm.JEq.Imm(asm.R0, netipKindInvalid, invalidAddr),
		asm.StoreImm(asm.R10, optsOff, 0, asm.DWord),
		asm.JEq.Imm(asm.R0, netipKindV6, v6Opts),
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsFamilyOff), linuxAFInet4, asm.Byte),
		asm.Ja.Label(doCreate),
	)
	b.mark(v6Opts)
	b.emit(asm.StoreImm(asm.R10, optsOff+int16(layout.optsFamilyOff), linuxAFInet6, asm.Byte))

	b.mark(doCreate)
	b.emit(
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsTypeOff), linuxSockDgram, asm.Byte),
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsProtocolOff), linuxIPProtoUDP, asm.Byte),
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsReservedOff), 0, asm.Byte),
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(optsOff)),
		asm.Mov.Imm(asm.R2, int32(layout.optsSize)),
		asm.Mov.Reg(asm.R3, asm.R10),
		asm.Add.Imm(asm.R3, int32(errOutOff)),
		kfuncCall("bpf_ksock_create"),
		asm.StoreMem(asm.R10, ptrOff, asm.R0, asm.DWord),
		asm.JEq.Imm(asm.R0, 0, createFailed),
	)

	// Build zeroed full union bpf_ksock_addr.
	b.zeroMemory(addrOff, int(layout.addrUnionSize))
	if err := b.loadAggregateAddress(addrPortVal, asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(asm.R2, asm.R1, netipPortOffset, asm.Half),
		asm.HostTo(asm.BE, asm.R2, asm.Half),
		asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
		asm.JEq.Imm(asm.R0, netipKindV6, buildV6),
		asm.JEq.Imm(asm.R0, netipKindV4In6, buildV4In6),
		// Plain IPv4
		asm.StoreImm(asm.R10, addrOff+int16(layout.inFamilyOff), linuxAFInet4, asm.Half),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inPortOff), asm.R2, asm.Half),
		asm.LoadMem(asm.R3, asm.R1, 0, asm.Word),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inAddrOff), asm.R3, asm.Word),
		asm.Ja.Label(doConnect),
	)
	b.mark(buildV4In6)
	b.emit(
		// IPv4-mapped IPv6 unmapped to AF_INET (last 4 bytes at offset 12)
		asm.StoreImm(asm.R10, addrOff+int16(layout.inFamilyOff), linuxAFInet4, asm.Half),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inPortOff), asm.R2, asm.Half),
		asm.LoadMem(asm.R3, asm.R1, 12, asm.Word),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inAddrOff), asm.R3, asm.Word),
		asm.Ja.Label(doConnect),
	)
	b.mark(buildV6)
	b.emit(
		asm.StoreImm(asm.R10, addrOff+int16(layout.in6FamilyOff), linuxAFInet6, asm.Half),
		asm.StoreMem(asm.R10, addrOff+int16(layout.in6PortOff), asm.R2, asm.Half),
		asm.LoadMem(asm.R3, asm.R1, 0, asm.DWord),
		asm.StoreMem(asm.R10, addrOff+int16(layout.in6AddrOff), asm.R3, asm.DWord),
		asm.LoadMem(asm.R3, asm.R1, 8, asm.DWord),
		asm.StoreMem(asm.R10, addrOff+int16(layout.in6AddrOff)+8, asm.R3, asm.DWord),
	)

	b.mark(doConnect)
	b.emit(
		asm.LoadMem(asm.R1, asm.R10, ptrOff, asm.DWord),
		asm.JEq.Imm(asm.R1, 0, createFailed),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(addrOff)),
		asm.Mov.Imm(asm.R3, int32(layout.addrUnionSize)),
		kfuncCall("bpf_ksock_connect"),
		asm.LSh.Imm(asm.R0, 32),
		asm.ArSh.Imm(asm.R0, 32),
		asm.JNE.Imm(asm.R0, 0, connectFail),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(connectFail)
	skipRel := b.valueLabelIR(call.ID, "dial_conn_skip_rel")
	b.emit(
		asm.StoreMem(asm.R10, errOutOff, asm.R0, asm.Word),
		asm.LoadMem(asm.R1, asm.R10, ptrOff, asm.DWord),
		asm.JEq.Imm(asm.R1, 0, skipRel),
		kfuncCall("bpf_ksock_release"),
	)
	b.mark(skipRel)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, errOutOff, asm.Word),
	)
	b.emitErrnoFromSignedR0(asm.R2, "dial_conn_errno")
	b.emit(
		asm.StoreMem(asm.R10, errOff, asm.R2, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(createFailed)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, errOutOff, asm.Word),
	)
	b.emitErrnoFromSignedR0(asm.R2, "dial_create_errno")
	b.emit(
		asm.StoreMem(asm.R10, errOff, asm.R2, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(invalidAddr)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadImm(asm.R0, int64(bpfErrorTagErrno|uint64(linuxErrnoEINVAL)), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R0, asm.DWord),
	)

	b.mark(done)
	return nil
}

func (b *backend) lowerKernelSocketWriteIR(call *InstructionIR, sockVal, sliceVal ValueID) error {
	ptrOff, errOff, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("kernel socket Write tuple storage was not allocated")
	}
	failEIO := b.valueLabelIR(call.ID, "ksock_write_eio")
	failMsgSize := b.valueLabelIR(call.ID, "ksock_write_emsgsize")
	sendNeg := b.valueLabelIR(call.ID, "ksock_write_neg")
	shortWrite := b.valueLabelIR(call.ID, "ksock_write_short")
	done := b.valueLabelIR(call.ID, "ksock_write_done")

	// Load slice length into R3 and check bounds.
	slice := b.irFunction.Value(sliceVal)
	if slice == nil {
		return FormatError("kernel socket Write slice is missing from module IR")
	}
	if isStringType(slice.Type) {
		if err := b.loadStringLength(slice, asm.R3); err != nil {
			return err
		}
	} else if err := b.loadSliceDescriptorIR(slice.ID, "len", asm.R3); err != nil {
		return err
	}
	b.emit(
		asm.JSLT.Imm(asm.R3, 0, failMsgSize),
		asm.JGT.Imm(asm.R3, maxStackBytes, failMsgSize),
		asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R3, asm.DWord),
	)

	// Load slice data pointer into R2; for empty/nil slice use a valid zeroed stack byte.
	if slice.IsNil() {
		b.emit(
			asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Byte),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.ksockScratch)),
			asm.Mov.Imm(asm.R3, 0),
		)
	} else {
		nonEmpty := b.valueLabelIR(call.ID, "ksock_write_nonempty")
		b.emit(
			asm.JNE.Imm(asm.R3, 0, nonEmpty),
			asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Byte),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.ksockScratch)),
		)
		doSend := b.valueLabelIR(call.ID, "ksock_write_send")
		b.emit(asm.Ja.Label(doSend))
		b.mark(nonEmpty)
		if err := b.loadIR(sliceVal, asm.R2); err != nil {
			return err
		}
		b.mark(doSend)
	}

	if err := b.loadIR(sockVal, asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.JEq.Imm(asm.R1, 0, failEIO),
		kfuncCall("bpf_ksock_send"),
		asm.LSh.Imm(asm.R0, 32),
		asm.ArSh.Imm(asm.R0, 32),
		asm.JSLT.Imm(asm.R0, 0, sendNeg),
		asm.LoadMem(asm.R2, asm.R10, b.ksockScratch+8, asm.DWord),
		asm.JGT.Reg(asm.R0, asm.R2, failEIO),
		asm.JLT.Reg(asm.R0, asm.R2, shortWrite),
		// Exact full write: (len(p), nil)
		asm.StoreMem(asm.R10, ptrOff, asm.R0, asm.DWord),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(shortWrite)
	b.emit(
		asm.StoreMem(asm.R10, ptrOff, asm.R0, asm.DWord),
		asm.LoadImm(asm.R1, int64(bpfSentinelErrShortWrite), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(sendNeg)
	b.emitErrnoFromSignedR0(asm.R1, "ksock_send_errno")
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(failMsgSize)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEMSGSIZE)), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(failEIO)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEIO)), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
	)

	b.mark(done)
	return nil
}

func (b *backend) lowerKernelSocketReleaseIR(call *InstructionIR) error {
	if len(call.Call.Args) != 1 {
		return FormatError("KernelSocket.Close requires a socket receiver")
	}
	skip := b.valueLabelIR(call.ID, "ksock_rel_nil")
	if err := b.loadIR(call.Call.Args[0], asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.JEq.Imm(asm.R1, 0, skip),
		kfuncCall("bpf_ksock_release"),
	)
	b.mark(skip)
	if call.Call.Signature() != nil && call.Call.Signature().Results().Len() == 1 && isErrorType(call.Type) {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		return b.storeIR(call.ID, asm.R0)
	}
	return nil
}

func (b *backend) emitCoreFieldLoad(dst, src asm.Register, root *btf.Struct, memberIndex int, size asm.Size) {
	label := b.newLabel("core_field")
	b.mark(label)
	b.emit(asm.LoadMem(dst, src, int16(root.Members[memberIndex].Offset.Bytes()), size))
	b.coreRelocations = append(b.coreRelocations, coreRelocation{
		Symbol:     label,
		Accessor:   fmt.Sprintf("0:%d", memberIndex),
		Kind:       coreFieldByteOffset,
		TargetType: root,
	})
}

func (b *backend) lowerBinaryParametersFileIR(call *InstructionIR) error {
	if len(call.Call.Args) != 1 {
		return FormatError("BinaryParameters.File requires a receiver")
	}
	nilLabel := b.valueLabelIR(call.ID, "bprm_file_nil")
	doneLabel := b.valueLabelIR(call.ID, "bprm_file_done")
	if err := b.loadIR(call.Call.Args[0], asm.R1); err != nil {
		return err
	}
	b.emit(asm.JEq.Imm(asm.R1, 0, nilLabel))
	b.emitCoreFieldLoad(asm.R0, asm.R1, binaryParametersProjection.Root, 0, asm.DWord)
	b.emit(asm.Ja.Label(doneLabel))
	b.mark(nilLabel)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(doneLabel)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerKernelFileReadAtIR(call *InstructionIR, fileVal, sliceVal, offVal ValueID) error {
	const (
		fmodeReadAndCanRead = 0x20001 // FMODE_READ | FMODE_CAN_READ
		sIfmtMask           = 0xf000  // S_IFMT
		sIfregVal           = 0x8000  // S_IFREG
	)

	ptrOff, errOff, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("kernelFile.ReadAt tuple storage was not allocated")
	}
	if b.fileDynptrSlot == 0 || b.fileReadScratch == 0 {
		return FormatError("kernelFile.ReadAt stack scratch was not allocated")
	}
	maxBound, bounded := boundedByteSliceLength(b.irFunction.Value(sliceVal), b.analysis)
	if !bounded || maxBound < 0 || maxBound > maxStackBytes {
		return FormatError("kernelFile.ReadAt requires a statically bounded writable byte slice within the %d-byte BPF stack limit", maxStackBytes)
	}

	scratchDst := b.fileReadScratch
	scratchBufLen := b.fileReadScratch + 8
	scratchOff := b.fileReadScratch + 16
	scratchAmount := b.fileReadScratch + 24

	zeroRead := b.valueLabelIR(call.ID, "file_readat_zero")
	failEOF := b.valueLabelIR(call.ID, "file_readat_eof")
	failEINVAL := b.valueLabelIR(call.ID, "file_readat_einval")
	failEFAULT := b.valueLabelIR(call.ID, "file_readat_efault")
	failEBADF := b.valueLabelIR(call.ID, "file_readat_ebadf")
	failEIO := b.valueLabelIR(call.ID, "file_readat_eio")
	done := b.valueLabelIR(call.ID, "file_readat_done")

	// 1. Validate signed 64-bit offset before any dereference or dynptr init.
	if err := b.loadIR(offVal, asm.R0); err != nil {
		return err
	}
	b.emit(
		asm.JSLT.Imm(asm.R0, 0, failEINVAL),
		asm.StoreMem(asm.R10, scratchOff, asm.R0, asm.DWord),
	)

	// 2. Reject nil file payload before returning (0, nil) on empty buffers.
	if err := b.loadIR(fileVal, asm.R1); err != nil {
		return err
	}
	b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))
	b.emitCoreFieldLoad(asm.R1, asm.R1, binaryParametersProjection.Root, 0, asm.DWord)
	b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))

	// 3. Validate destination slice length; zero-length reads return (0, nil).
	if err := b.loadSliceDescriptorIR(sliceVal, "len", asm.R2); err != nil {
		return err
	}
	b.emit(
		asm.JSLT.Imm(asm.R2, 0, failEINVAL),
		asm.JGT.Imm(asm.R2, int32(maxBound), failEINVAL),
		asm.JEq.Imm(asm.R2, 0, zeroRead),
		asm.StoreMem(asm.R10, scratchBufLen, asm.R2, asm.DWord),
	)

	slice := b.irFunction.Value(sliceVal)
	if maxBound > 0 && slice != nil && !slice.IsNil() {
		keepBufLen := b.valueLabelIR(call.ID, "file_readat_keep_len")
		initOK := b.valueLabelIR(call.ID, "file_readat_init_ok")
		readErr := b.valueLabelIR(call.ID, "file_readat_read_err")
		shortEOF := b.valueLabelIR(call.ID, "file_readat_short_eof")
		readFailEIO := b.valueLabelIR(call.ID, "file_readat_read_eio")
		cleanup := b.valueLabelIR(call.ID, "file_readat_cleanup")

		// 4. Save destination buffer pointer.
		if err := b.loadIR(sliceVal, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, scratchDst, asm.R0, asm.DWord))

		// 5. Reload bprm->file pointer and validate readable regular file via CO-RE.
		if err := b.loadIR(fileVal, asm.R1); err != nil {
			return err
		}
		b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))
		b.emitCoreFieldLoad(asm.R1, asm.R1, binaryParametersProjection.Root, 0, asm.DWord)
		b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))

		b.emitCoreFieldLoad(asm.R2, asm.R1, kernelFileProjection.Root, 0, asm.Word)
		b.emit(
			asm.And.Imm(asm.R2, fmodeReadAndCanRead),
			asm.JNE.Imm(asm.R2, fmodeReadAndCanRead, failEBADF),
		)

		b.emitCoreFieldLoad(asm.R3, asm.R1, kernelFileProjection.Root, 1, asm.DWord)
		b.emit(asm.JEq.Imm(asm.R3, 0, failEIO))

		b.emitCoreFieldLoad(asm.R2, asm.R3, kernelInodeProjection.Root, 0, asm.Half)
		b.emit(
			asm.And.Imm(asm.R2, sIfmtMask),
			asm.JNE.Imm(asm.R2, sIfregVal, failEINVAL),
		)

		// 6. Compute bounded read amount against signed 64-bit inode.i_size.
		b.emitCoreFieldLoad(asm.R4, asm.R3, kernelInodeProjection.Root, 1, asm.DWord)
		b.emit(
			asm.JSLT.Imm(asm.R4, 0, failEIO),
			asm.LoadMem(asm.R5, asm.R10, scratchOff, asm.DWord),
			asm.JSGE.Reg(asm.R5, asm.R4, failEOF),
			asm.Sub.Reg(asm.R4, asm.R5),
			asm.LoadMem(asm.R2, asm.R10, scratchBufLen, asm.DWord),
			asm.JGE.Reg(asm.R4, asm.R2, keepBufLen),
			asm.Mov.Reg(asm.R2, asm.R4),
		)
		b.mark(keepBufLen)
		b.emit(
			asm.JSLT.Imm(asm.R2, 1, failEOF),
			asm.JGT.Imm(asm.R2, int32(maxBound), failEINVAL),
			asm.StoreMem(asm.R10, scratchAmount, asm.R2, asm.DWord),
		)

		// 7. Initialize file dynptr on dedicated 16-byte aligned stack slot.
		// Once bpf_dynptr_from_file is called, every exit path MUST call
		// bpf_dynptr_file_discard, including constructor failure.
		b.emit(
			asm.Mov.Imm(asm.R2, 0),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(b.fileDynptrSlot)),
			kfuncCall("bpf_dynptr_from_file"),
			asm.LSh.Imm(asm.R0, 32),
			asm.ArSh.Imm(asm.R0, 32),
			asm.JEq.Imm(asm.R0, 0, initOK),
		)
		b.emitErrnoFromSignedR0(asm.R1, "file_dynptr_init_errno")
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		// 8. Perform bounded 64-bit-offset read through bpf_dynptr_read.
		b.mark(initOK)
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, scratchDst, asm.DWord),
			asm.LoadMem(asm.R2, asm.R10, scratchAmount, asm.DWord),
			asm.JSLT.Imm(asm.R2, 1, readFailEIO),
			asm.JGT.Imm(asm.R2, int32(maxBound), readFailEIO),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(b.fileDynptrSlot)),
			asm.LoadMem(asm.R4, asm.R10, scratchOff, asm.DWord),
			asm.Mov.Imm(asm.R5, 0),
			kernelHelperInstruction(asm.FnDynptrRead),
			asm.LSh.Imm(asm.R0, 32),
			asm.ArSh.Imm(asm.R0, 32),
			asm.JNE.Imm(asm.R0, 0, readErr),
			asm.LoadMem(asm.R1, asm.R10, scratchAmount, asm.DWord),
			asm.LoadMem(asm.R2, asm.R10, scratchBufLen, asm.DWord),
			asm.StoreMem(asm.R10, ptrOff, asm.R1, asm.DWord),
			asm.JLT.Reg(asm.R1, asm.R2, shortEOF),
			asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		b.mark(shortEOF)
		b.emit(
			asm.LoadImm(asm.R0, int64(bpfSentinelErrEOF), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R0, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		b.mark(readErr)
		b.emitErrnoFromSignedR0(asm.R1, "file_dynptr_read_errno")
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		b.mark(readFailEIO)
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEIO)), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		)

		// 9. Unconditionally release the file dynptr.
		b.mark(cleanup)
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(b.fileDynptrSlot)),
			kfuncCall("bpf_dynptr_file_discard"),
			asm.Ja.Label(done),
		)

		b.mark(failEOF)
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.LoadImm(asm.R1, int64(bpfSentinelErrEOF), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(done),
		)

		b.mark(failEBADF)
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEBADF)), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(done),
		)

		b.mark(failEIO)
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEIO)), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(done),
		)
	} else {
		b.emit(asm.Ja.Label(failEINVAL))
	}

	b.mark(zeroRead)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(failEINVAL)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEINVAL)), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(failEFAULT)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEFAULT)), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
	)

	b.mark(done)
	return nil
}


func isArenaAddressSpaceCast(instruction asm.Instruction) bool {
	return instruction.OpCode == asm.Mov.Reg(instruction.Dst, instruction.Dst).OpCode &&
		instruction.Dst == instruction.Src && instruction.Offset == 1 && instruction.Constant == 1
}

func (b *backend) lowerArenaCall(call *InstructionIR, resource mapResource) error {
	arena := functionPlanArena(b.functionPlan)
	if call == nil || resource.Kind != ebpf.Arena || arena == nil {
		return FormatError("arena operation has no arena-map ownership plan")
	}
	operation, ok := arena.Call(call)
	if !ok || operation.MapName != resource.Name || operation.MapGlobal == nil || operation.Instruction == nil || operation.Instruction.Call == nil {
		return FormatError("arena operation has no matching ownership proof")
	}
	instruction := operation.Instruction
	registers, err := currentBPF.Helper.Arguments(5)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(operation.MapName))
	switch operation.Kind {
	case arenaAllocatePages:
		b.emit(
			asm.Mov.Imm(registers[1], 0),
			asm.Mov.Imm(registers[2], int32(operation.Pages)),
			asm.Mov.Imm(registers[3], -1), // NUMA_NO_NODE
			asm.Mov.Imm(registers[4], 0),
			kfuncCall("bpf_arena_alloc_pages"),
		)
		if err := b.storeIR(instruction.ID, currentBPF.Helper.ResultRegister); err != nil {
			return err
		}
	case arenaFree:
		if len(instruction.Call.Args) != 2 {
			return FormatError("Arena.Free lost its checked arguments")
		}
		return b.emitLinearResourceRelease(linearUnwindEntry{
			kind: linearResArena, mapName: operation.MapName, ptrVal: instruction.Call.Args[1], pages: operation.Pages,
		})
	default:
		return FormatError("unknown arena operation %d", operation.Kind)
	}
	return nil
}

func (b *backend) emitArenaFreePages(mapName string, ptrVal ValueID, pages uint32) error {
	registers, err := currentBPF.Helper.Arguments(3)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(mapName))
	if err := b.loadIR(ptrVal, registers[1]); err != nil {
		return err
	}
	b.castArenaAllocationResultIR(ptrVal, registers[1])
	b.emit(asm.Mov.Imm(registers[2], int32(pages)), kfuncCall("bpf_arena_free_pages"))
	return nil
}

func (b *backend) lowerArenaDeferredCall(deferred *InstructionIR, operation arenaOperation) error {
	if deferred == nil || operation.Kind != arenaFree || operation.MapGlobal == nil || operation.Origin == nil || operation.Instruction == nil || operation.Instruction.Call == nil || len(operation.Instruction.Call.Args) != 2 {
		return FormatError("deferred Arena.Free has no matching ownership proof")
	}
	return b.emitLinearResourceRelease(linearUnwindEntry{
		kind: linearResArena, mapName: operation.MapName, ptrVal: operation.Instruction.Call.Args[1], pages: operation.Pages,
	})
}

func (b *backend) castArenaAllocationResultIR(value ValueID, register asm.Register) {
	arena := functionPlanArena(b.functionPlan)
	if arena == nil {
		return
	}
	for _, allocation := range arena.Allocations {
		if value == allocation.ID {
			b.emit(arenaAddressSpaceCast(register))
			return
		}
	}
}

type channelScratch struct {
	key           int16
	diagnosticKey int16
	value         int16
	flags         int16
	errno         int16
}

type channelMapLockScratch struct {
	resource *channelResource
	value    int16
	flags    int16
}

type channelSelectScratch struct {
	key           int16
	diagnosticKey int16
	chosen        int16
	best          int16
	errno         int16
	priorities    []int16
	locks         []channelMapLockScratch
	sendValues    []int16
}

type asyncLaunchScratch struct {
	key       int16
	value     int16
	arguments []int16
}

func (b *backend) allocateChannelScratch(instruction *InstructionIR, _ channelResolution) (channelScratch, error) {
	scratch := channelScratch{}
	var err error
	scratch.key, err = b.allocate(4)
	if err != nil {
		return channelScratch{}, err
	}
	scratch.diagnosticKey, err = b.allocate(4)
	if err != nil {
		return channelScratch{}, err
	}
	scratch.value, err = b.allocate(8)
	if err != nil {
		return channelScratch{}, err
	}
	scratch.errno, err = b.allocate(4)
	if err != nil {
		return channelScratch{}, err
	}
	scratch.flags, err = b.allocate(8)
	if err != nil {
		return channelScratch{}, err
	}
	return scratch, nil
}

func (b *backend) allocateChannelSelectScratch(selectStmt *InstructionIR, selection channelSelect) (channelSelectScratch, error) {
	stackAfterScratch, distinctChannels, err := channelSelectStackRequirement(b.frame.bytes(), selection)
	if err != nil {
		return channelSelectScratch{}, err
	}
	if stackAfterScratch > maxStackBytes {
		return channelSelectScratch{}, FormatError("buffered select resource limit: %d communication cases across %d channel maps require %d stack bytes total (%d additional bytes; %d already used; eBPF limit is %d)", len(selection.Cases), distinctChannels, stackAfterScratch, stackAfterScratch-b.frame.bytes(), b.frame.bytes(), maxStackBytes)
	}

	scratch := channelSelectScratch{
		priorities: make([]int16, len(selection.Cases)),
		sendValues: make([]int16, len(selection.Cases)),
	}
	if scratch.key, err = b.allocate(4); err != nil {
		return channelSelectScratch{}, err
	}
	if scratch.diagnosticKey, err = b.allocate(4); err != nil {
		return channelSelectScratch{}, err
	}
	if scratch.chosen, err = b.allocate(8); err != nil {
		return channelSelectScratch{}, err
	}
	if scratch.best, err = b.allocate(8); err != nil {
		return channelSelectScratch{}, err
	}
	if scratch.errno, err = b.allocate(4); err != nil {
		return channelSelectScratch{}, err
	}
	for index, communication := range selection.Cases {
		if scratch.priorities[index], err = b.allocate(4); err != nil {
			return channelSelectScratch{}, err
		}
		_, elementSize, elementAlign := channelResolutionElement(communication.Channel)
		if communication.State.Dir != types.SendOnly || !communication.Channel.Ok || elementSize == 0 {
			continue
		}
		if elementSize < 0 || elementSize > maxChannelBufferBytes || elementAlign <= 0 || elementAlign > 8 {
			return channelSelectScratch{}, FormatError("channel send value has an unsupported size or alignment")
		}
		if scratch.sendValues[index], err = b.allocateAligned(elementSize, elementAlign); err != nil {
			return channelSelectScratch{}, err
		}
	}
	resources := make(map[*channelResource]struct{})
	for _, communication := range selection.Cases {
		if communication.Channel.Resource != nil {
			resources[communication.Channel.Resource] = struct{}{}
		}
	}
	ordered := make([]*channelResource, 0, len(resources))
	for resource := range resources {
		ordered = append(ordered, resource)
	}
	sort.Slice(ordered, func(i, j int) bool { return ordered[i].Identity < ordered[j].Identity })
	scratch.locks = make([]channelMapLockScratch, len(ordered))
	for index, resource := range ordered {
		value, err := b.allocate(8)
		if err != nil {
			return channelSelectScratch{}, err
		}
		flags, err := b.allocate(8)
		if err != nil {
			return channelSelectScratch{}, err
		}
		scratch.locks[index] = channelMapLockScratch{resource: resource, value: value, flags: flags}
	}
	return scratch, nil
}

func channelSelectStackRequirement(current int, selection channelSelect) (required int, distinctChannels int, err error) {
	stack := current
	reserve := func(size, alignment int) {
		stack = alignTo(stack, alignment) + size
	}
	for _, size := range []int{4, 4, 8, 8, 4} {
		reserve(size, 8)
	}
	for _, communication := range selection.Cases {
		reserve(4, 8) // Random arbitration priority.
		_, elementSize, elementAlign := channelResolutionElement(communication.Channel)
		if communication.State.Dir != types.SendOnly || !communication.Channel.Ok || elementSize == 0 {
			continue
		}
		if elementSize < 0 || elementSize > maxChannelBufferBytes || elementAlign <= 0 || elementAlign > 8 {
			return 0, 0, FormatError("channel send value has an unsupported size or alignment")
		}
		reserve(elementSize, elementAlign)
	}
	resources := make(map[*channelResource]struct{})
	for _, communication := range selection.Cases {
		if communication.Channel.Resource != nil {
			resources[communication.Channel.Resource] = struct{}{}
		}
	}
	for range resources {
		reserve(8, 8) // Map-value pointer.
		reserve(8, 8) // Resilient-lock flags.
	}
	return stack, len(resources), nil
}

func (b *backend) lowerChannelSelect(selectStmt *InstructionIR) error {
	selection, ok := b.channels.SelectsIR[selectStmt]
	if !ok {
		return FormatError("select has no validated static channel operation")
	}
	if err := b.initializeSelectResults(selectStmt); err != nil {
		return err
	}
	if len(selection.Cases) == 0 || !selectionHasBufferedChannel(selection) {
		return nil
	}
	scratch, exists := b.channelSelectScratch[selectStmt]
	if !exists {
		return FormatError("select channel operation has no transaction scratch")
	}
	diagnosticID, hasDiagnostic := b.channels.DiagnosticIDsIR[selectStmt]
	if selectionHasPersistentChannel(selection) && !hasDiagnostic {
		return FormatError("persistent select operation has no diagnostic identity")
	}
	if hasDiagnostic {
		// The instruction's signed immediate preserves the 32-bit map key.
		b.emit(asm.StoreImm(asm.R10, scratch.diagnosticKey, int64(int32(diagnosticID)), asm.Word))
	}
	for index, communication := range selection.Cases {
		if communication.State.Dir == types.SendOnly && !communication.Channel.Nil &&
			(communication.Channel.Resource != nil || communication.Channel.Local != nil) {
			if err := b.snapshotChannelSend(communication, scratch.sendValues[index]); err != nil {
				return err
			}
		}
	}
	if err := b.randomizeSelectPriorities(scratch); err != nil {
		return err
	}
	mapFailure := ""
	if len(scratch.locks) != 0 {
		mapFailure = b.newLabel("channel_map_failure")
	}
	if err := b.lookupSelectChannels(scratch, mapFailure); err != nil {
		return err
	}
	corrupt := b.newLabel("channel_state_invalid")
	noReady := b.newLabel("channel_select_default")
	done := b.newLabel("channel_select_done")
	lockFailures := make([]string, len(scratch.locks))
	for index := range lockFailures {
		lockFailures[index] = b.newLabel("channel_lock_failure")
	}
	for index, lock := range scratch.locks {
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, lock.value, asm.DWord),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(lock.flags)),
			kfuncCall(bpfResLockKfunc),
			asm.JNE.Imm(asm.R0, 0, lockFailures[index]),
		)
	}

	seenResources := make(map[*channelResource]bool)
	seenLocals := make(map[*localChannelResource]bool)
	for _, communication := range selection.Cases {
		resolution := communication.Channel
		switch {
		case resolution.Resource != nil:
			if seenResources[resolution.Resource] {
				continue
			}
			seenResources[resolution.Resource] = true
		case resolution.Local != nil:
			if seenLocals[resolution.Local] {
				continue
			}
			seenLocals[resolution.Local] = true
		default:
			continue
		}
		if err := b.loadSelectChannelValue(scratch, resolution, asm.R1); err != nil {
			return err
		}
		b.emitChannelStateValidation(resolution, asm.R1, corrupt)
	}

	b.emit(asm.Mov.Imm(asm.R0, -1), asm.StoreMem(asm.R10, scratch.chosen, asm.R0, asm.DWord))
	b.emit(asm.LoadImm(asm.R0, int64(uint64(1)<<32), asm.DWord), asm.StoreMem(asm.R10, scratch.best, asm.R0, asm.DWord))
	for index, communication := range selection.Cases {
		if communication.Channel.Resource == nil && communication.Channel.Local == nil {
			continue
		}
		if err := b.loadSelectChannelValue(scratch, communication.Channel, asm.R1); err != nil {
			return err
		}
		capacity := channelResolutionCapacity(communication.Channel)
		b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word))
		notReady := b.newLabel("channel_case_not_ready")
		if communication.State.Dir == types.SendOnly {
			if communication.Channel.Local != nil {
				b.emit(asm.LoadMem(asm.R0, asm.R1, localChannelClosedOffset, asm.Word), asm.JNE.Imm(asm.R0, 0, notReady))
			}
			if communication.Channel.Local != nil && communication.Channel.Local.Dynamic {
				b.emit(asm.LoadMem(asm.R0, asm.R1, localChannelCapacityOffset, asm.Word), asm.JGE.Reg(asm.R2, asm.R0, notReady))
			} else {
				b.emit(asm.JEq.Imm(asm.R2, int32(capacity), notReady))
			}
		} else {
			if communication.Channel.Local != nil {
				ready := b.newLabel("channel_closed_receive_ready")
				b.emit(asm.JNE.Imm(asm.R2, 0, ready))
				b.emit(asm.LoadMem(asm.R0, asm.R1, localChannelClosedOffset, asm.Word), asm.JEq.Imm(asm.R0, 0, notReady))
				b.mark(ready)
			} else {
				b.emit(asm.JEq.Imm(asm.R2, 0, notReady))
			}
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R10, scratch.priorities[index], asm.Word),
			asm.LoadMem(asm.R1, asm.R10, scratch.best, asm.DWord),
			asm.JGE.Reg(asm.R0, asm.R1, notReady),
			asm.StoreMem(asm.R10, scratch.best, asm.R0, asm.DWord),
			asm.Mov.Imm(asm.R0, int32(communication.CaseIndex)),
			asm.StoreMem(asm.R10, scratch.chosen, asm.R0, asm.DWord),
		)
		b.mark(notReady)
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.chosen, asm.DWord), asm.JEq.Imm(asm.R0, -1, noReady))
	caseLabels := make([]string, len(selection.Cases))
	for index, communication := range selection.Cases {
		caseLabels[index] = b.newLabel("channel_selected_case")
		b.emit(asm.JEq.Imm(asm.R0, int32(communication.CaseIndex), caseLabels[index]))
	}
	b.emit(asm.Ja.Label(corrupt))
	for index, communication := range selection.Cases {
		b.mark(caseLabels[index])
		if err := b.commitChannelCase(selectStmt, communication, scratch, index, corrupt); err != nil {
			return err
		}
		b.unlockSelectChannels(scratch, len(scratch.locks))
		b.emit(asm.Ja.Label(done))
	}

	b.mark(noReady)
	b.unlockSelectChannels(scratch, len(scratch.locks))
	b.emit(asm.Ja.Label(done))

	b.mark(corrupt)
	b.emit(asm.StoreImm(asm.R10, scratch.errno, -117, asm.Word))
	b.unlockSelectChannels(scratch, len(scratch.locks))
	if hasDiagnostic {
		if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
			return err
		}
	}
	b.emitChannelFailure()

	if mapFailure != "" {
		b.mark(mapFailure)
		b.emit(asm.StoreImm(asm.R10, scratch.errno, -2, asm.Word))
		if hasDiagnostic {
			if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
				return err
			}
		}
		b.emitChannelFailure()
	}

	for failedIndex, label := range lockFailures {
		b.mark(label)
		b.emit(asm.StoreMem(asm.R10, scratch.errno, asm.R0, asm.Word))
		b.unlockSelectChannels(scratch, failedIndex)
		if hasDiagnostic {
			if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
				return err
			}
		}
		b.emitChannelFailure()
	}
	b.mark(done)
	return nil
}

func (b *backend) randomizeSelectPriorities(scratch channelSelectScratch) error {
	if len(scratch.priorities) <= 1 {
		if len(scratch.priorities) == 1 {
			b.emit(asm.StoreImm(asm.R10, scratch.priorities[0], 0, asm.Word))
		}
		return nil
	}
	for index, destination := range scratch.priorities {
		if index == 0 {
			b.emit(
				kernelHelperInstruction(asm.FnGetPrandomU32),
				asm.Mov.Reg32(asm.R0, asm.R0),
				asm.StoreMem(asm.R10, destination, asm.R0, asm.Word),
			)
			continue
		}
		accepted := b.newLabel("channel_random_priority")
		for attempt := 0; attempt < 8; attempt++ {
			retry := b.newLabel("channel_random_retry")
			b.emit(kernelHelperInstruction(asm.FnGetPrandomU32), asm.Mov.Reg32(asm.R0, asm.R0))
			for previous := 0; previous < index; previous++ {
				b.emit(
					asm.LoadMem(asm.R1, asm.R10, scratch.priorities[previous], asm.Word),
					asm.JEq.Reg(asm.R0, asm.R1, retry),
				)
			}
			b.emit(asm.StoreMem(asm.R10, destination, asm.R0, asm.Word), asm.Ja.Label(accepted))
			b.mark(retry)
		}
		for candidate := 0; candidate <= index; candidate++ {
			collision := b.newLabel("channel_priority_fallback_collision")
			for previous := 0; previous < index; previous++ {
				b.emit(
					asm.LoadMem(asm.R0, asm.R10, scratch.priorities[previous], asm.Word),
					asm.JEq.Imm(asm.R0, int32(candidate), collision),
				)
			}
			b.emit(asm.StoreImm(asm.R10, destination, int64(candidate), asm.Word), asm.Ja.Label(accepted))
			b.mark(collision)
			if candidate == index {
				// There are index earlier priorities and index+1 candidates, so
				// this path is unreachable if earlier priorities are distinct.
				b.emit(asm.StoreImm(asm.R10, destination, int64(candidate), asm.Word), asm.Ja.Label(accepted))
			}
		}
		b.mark(accepted)
	}
	return nil
}

func (b *backend) lookupSelectChannels(scratch channelSelectScratch, mapFailure string) error {
	if len(scratch.locks) == 0 {
		return nil
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.StoreImm(asm.R10, scratch.key, 0, asm.Word))
	for _, lock := range scratch.locks {
		b.emit(
			asm.LoadMapPtr(asm.R1, 0).WithReference(lock.resource.MapResource.Name),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(scratch.key)),
			kernelHelperInstruction(asm.FnMapLookupElem),
			asm.JEq.Imm(asm.R0, 0, mapFailure),
		)
		b.emit(asm.StoreMem(asm.R10, lock.value, asm.R0, asm.DWord))
	}
	return nil
}

func (b *backend) loadSelectMapValue(scratch channelSelectScratch, resource *channelResource, register asm.Register) {
	for _, lock := range scratch.locks {
		if lock.resource == resource {
			b.emit(asm.LoadMem(register, asm.R10, lock.value, asm.DWord))
			return
		}
	}
	panic("channel select resource was not preloaded")
}

func (b *backend) loadSelectChannelValue(scratch channelSelectScratch, resolution channelResolution, register asm.Register) error {
	if resolution.Resource != nil {
		b.loadSelectMapValue(scratch, resolution.Resource, register)
		return nil
	}
	if resolution.Local == nil || resolution.Local.IrMake == nil || resolution.Local.IrFunction != b.irFunction {
		return FormatError("local channel storage does not belong to the current function")
	}
	storage, ok := b.channelLocalStorageIR[resolution.Local.IrMake]
	if !ok {
		return FormatError("local channel has no stack backing")
	}
	b.emit(asm.Mov.Reg(register, asm.R10), asm.Add.Imm(register, int32(storage.offset)))
	return nil
}

func (b *backend) unlockSelectChannels(scratch channelSelectScratch, count int) {
	for index := min(count, len(scratch.locks)) - 1; index >= 0; index-- {
		lock := scratch.locks[index]
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, lock.value, asm.DWord),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(lock.flags)),
			kfuncCall(bpfResUnlockKfunc),
		)
	}
}

func (b *backend) commitChannelCase(selectStmt *InstructionIR, communication channelCase, scratch channelSelectScratch, caseIndex int, corrupt string) error {
	resolution := communication.Channel
	element, elementSize, _ := channelResolutionElement(resolution)
	capacity := channelResolutionCapacity(resolution)
	if resolution.Resource == nil && resolution.Local == nil {
		return FormatError("selected nil channel case was reported ready")
	}
	if err := b.loadSelectChannelValue(scratch, resolution, asm.R1); err != nil {
		return err
	}
	if communication.State.Dir == types.SendOnly {
		b.emit(
			asm.LoadMem(asm.R2, asm.R1, channelTailOffset, asm.Word),
			asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
		)
		if elementSize != 0 {
			b.channelSlotPointer(resolution, asm.R1, asm.R2, asm.R3)
			if isScalar(element) {
				b.emit(
					asm.LoadMem(asm.R0, asm.R10, scratch.sendValues[caseIndex], b.scalarSize(element)),
					asm.StoreMem(asm.R3, 0, asm.R0, b.scalarSize(element)),
				)
			} else {
				b.emit(asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(scratch.sendValues[caseIndex])))
				if err := b.copyChannelValue(element, asm.R2, asm.R3); err != nil {
					return err
				}
			}
		}
		b.emit(asm.LoadMem(asm.R2, asm.R1, channelTailOffset, asm.Word), asm.Add.Imm(asm.R2, 1))
		wrapped := b.newLabel("channel_tail_wrapped")
		b.emitChannelIndexWrap(resolution, asm.R1, asm.R2, wrapped)
		b.mark(wrapped)
		b.emit(asm.StoreMem(asm.R1, channelTailOffset, asm.R2, asm.Word))
		b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word), asm.Add.Imm(asm.R2, 1))
		b.emit(asm.StoreMem(asm.R1, channelCountOffset, asm.R2, asm.Word))
		return b.setSelectResult(selectStmt, int32(communication.CaseIndex), 0)
	}

	b.emit(
		asm.LoadMem(asm.R2, asm.R1, channelHeadOffset, asm.Word),
		asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
	)
	if resolution.Local != nil {
		empty := b.newLabel("channel_closed_empty_receive")
		done := b.newLabel("channel_receive_committed")
		b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word), asm.JEq.Imm(asm.R2, 0, empty))
		if err := b.emitBufferedChannelReceive(selectStmt, communication, resolution, element, elementSize, corrupt); err != nil {
			return err
		}
		if err := b.setSelectResult(selectStmt, int32(communication.CaseIndex), 1); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
		b.mark(empty)
		b.emit(
			asm.LoadMem(asm.R2, asm.R1, localChannelClosedOffset, asm.Word),
			asm.JEq.Imm(asm.R2, 0, corrupt),
		)
		// The receive extracts were zeroed before case arbitration, matching a
		// receive from a closed, drained Go channel.
		if err := b.setSelectResult(selectStmt, int32(communication.CaseIndex), 0); err != nil {
			return err
		}
		b.mark(done)
		return nil
	}
	if err := b.emitBufferedChannelReceive(selectStmt, communication, resolution, element, elementSize, corrupt); err != nil {
		return err
	}
	return b.setSelectResult(selectStmt, int32(communication.CaseIndex), 1)
}

func (b *backend) emitBufferedChannelReceive(selectStmt *InstructionIR, communication channelCase, resolution channelResolution, element types.Type, elementSize int, corrupt string) error {
	if err := b.loadSelectChannelValue(b.channelSelectScratch[selectStmt], resolution, asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(asm.R2, asm.R1, channelHeadOffset, asm.Word),
		asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt),
	)
	if elementSize != 0 {
		b.channelSlotPointer(resolution, asm.R1, asm.R2, asm.R3)
		if extract := selectExtract(selectStmt, 2+communication.ReceiveIndex); extract != nil {
			if isScalar(element) {
				b.emit(asm.LoadMem(asm.R0, asm.R3, 0, b.scalarSize(element)))
				b.normalize(asm.R0, element)
				if err := b.storeIR(extract.ID, asm.R0); err != nil {
					return err
				}
			} else {
				if err := b.loadIR(extract.ID, asm.R2); err != nil {
					return err
				}
				if err := b.copyChannelValue(element, asm.R3, asm.R2); err != nil {
					return err
				}
			}
		}
	}
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelHeadOffset, asm.Word), asm.Add.Imm(asm.R2, 1))
	wrapped := b.newLabel("channel_head_wrapped")
	b.emitChannelIndexWrap(resolution, asm.R1, asm.R2, wrapped)
	b.mark(wrapped)
	b.emit(asm.StoreMem(asm.R1, channelHeadOffset, asm.R2, asm.Word))
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word), asm.Sub.Imm(asm.R2, 1))
	b.emit(asm.StoreMem(asm.R1, channelCountOffset, asm.R2, asm.Word))
	return nil
}

func (b *backend) initializeSelectResults(selectStmt *InstructionIR) error {
	for _, extract := range selectExtracts(selectStmt) {
		switch extract.FieldIdx {
		case 0:
			b.emit(asm.Mov.Imm(asm.R0, -1))
			if err := b.storeIR(extract.ID, asm.R0); err != nil {
				return err
			}
		case 1:
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(extract.ID, asm.R0); err != nil {
				return err
			}
		default:
			if isAggregateType(extract.Type) {
				storage, ok := b.aggregateStorageForIR(extract.ID)
				if !ok {
					return FormatError("select receive result has no aggregate storage")
				}
				b.zeroMemory(storage.offset, storage.size)
			} else {
				b.emit(asm.Mov.Imm(asm.R0, 0))
				if err := b.storeIR(extract.ID, asm.R0); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

func (b *backend) setSelectResult(selectStmt *InstructionIR, index, receiveOK int32) error {
	for _, extract := range selectExtracts(selectStmt) {
		switch extract.FieldIdx {
		case 0:
			b.emit(asm.Mov.Imm(asm.R0, index))
			if err := b.storeIR(extract.ID, asm.R0); err != nil {
				return err
			}
		case 1:
			b.emit(asm.Mov.Imm(asm.R0, receiveOK))
			if err := b.storeIR(extract.ID, asm.R0); err != nil {
				return err
			}
		}
	}
	return nil
}

func selectExtracts(selectStmt *InstructionIR) []*InstructionIR {
	if selectStmt == nil {
		return nil
	}
	value := selectStmt.Block.Function.Value(selectStmt.ID)
	if value == nil {
		return nil
	}
	var extracts []*InstructionIR
	for _, user := range value.Users {
		if user.Operation == IROpExtract && len(user.Args) == 1 && user.Args[0] == selectStmt.ID {
			extracts = append(extracts, user)
		}
	}
	return extracts
}

func selectExtract(selectStmt *InstructionIR, index int) *InstructionIR {
	for _, extract := range selectExtracts(selectStmt) {
		if extract.FieldIdx == index {
			return extract
		}
	}
	return nil
}

func (b *backend) snapshotChannelSend(communication channelCase, destination int16) error {
	_, elementSize, _ := channelResolutionElement(communication.Channel)
	if communication.Channel.Resource == nil && communication.Channel.Local == nil {
		return FormatError("channel send has no static storage")
	}
	if elementSize == 0 {
		return nil
	}
	if isScalar(communication.Value) {
		if err := b.loadIR(communication.State.Send, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, destination, asm.R0, b.scalarSize(communication.Value)))
		return nil
	}
	if err := b.loadIR(communication.State.Send, asm.R1); err != nil {
		return err
	}
	b.emit(asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(destination)))
	return b.copyChannelValue(communication.Value, asm.R1, asm.R2)
}

// copyChannelValue copies fields rather than the Go struct's raw byte range.
// This avoids reading uninitialized source padding and clears destination
// padding so a reused FIFO slot cannot retain bytes from an earlier value.
func (b *backend) copyChannelValue(typ types.Type, source, destination asm.Register) error {
	size := int(b.sizes.Sizeof(typ))
	if size < 0 || size > maxChannelBufferBytes {
		return FormatError("channel aggregate has an unsupported size")
	}
	b.zeroChannelMemory(destination, size, int(b.sizes.Alignof(typ)))
	return b.copyChannelFields(typ, source, destination, 0, 0)
}

func (b *backend) zeroChannelMemory(destination asm.Register, size, alignment int) {
	for offset := 0; offset < size; {
		remaining := size - offset
		var width asm.Size
		switch {
		case alignment >= 8 && remaining >= 8 && offset%8 == 0:
			width = asm.DWord
		case alignment >= 4 && remaining >= 4 && offset%4 == 0:
			width = asm.Word
		case alignment >= 2 && remaining >= 2 && offset%2 == 0:
			width = asm.Half
		default:
			width = asm.Byte
		}
		if width == asm.DWord {
			b.emit(asm.Mov.Imm(asm.R0, 0), asm.StoreMem(destination, int16(offset), asm.R0, width))
		} else {
			b.emit(asm.StoreImm(destination, int16(offset), 0, width))
		}
		offset += asmSizeBytes(width)
	}
}

func (b *backend) copyChannelFields(typ types.Type, source, destination asm.Register, sourceOffset, destinationOffset int) error {
	if b.sizes.Sizeof(typ) == 0 {
		return nil
	}
	if isScalar(typ) {
		size := int(b.sizes.Sizeof(typ))
		if size != 1 && size != 2 && size != 4 && size != 8 {
			return FormatError("channel scalar has unsupported size %d", size)
		}
		if sourceOffset > int(^uint16(0)>>1) || destinationOffset > int(^uint16(0)>>1) {
			return FormatError("channel field offset exceeds the BPF memory operand range")
		}
		width := b.scalarSize(typ)
		b.emit(
			asm.LoadMem(asm.R0, source, int16(sourceOffset), width),
			asm.StoreMem(destination, int16(destinationOffset), asm.R0, width),
		)
		return nil
	}
	switch underlying := types.Unalias(typ).Underlying().(type) {
	case *types.Array:
		elementSize := int(b.sizes.Sizeof(underlying.Elem()))
		for index := int64(0); index < underlying.Len(); index++ {
			offset := int(index) * elementSize
			if err := b.copyChannelFields(underlying.Elem(), source, destination, sourceOffset+offset, destinationOffset+offset); err != nil {
				return err
			}
		}
		return nil
	case *types.Struct:
		fields := structFields(underlying)
		offsets := b.sizes.Offsetsof(fields)
		for index, field := range fields {
			if field.Name() == "_" {
				continue
			}
			offset := int(offsets[index])
			if err := b.copyChannelFields(field.Type(), source, destination, sourceOffset+offset, destinationOffset+offset); err != nil {
				return err
			}
		}
		return nil
	default:
		return FormatError("channel aggregate contains unsupported field type %s", typ)
	}
}

func (b *backend) channelSlotPointer(resolution channelResolution, channelValue, index, destination asm.Register) {
	_, elementSize, _ := channelResolutionElement(resolution)
	slotsOffset := channelSlotsOffset
	if resolution.Local != nil {
		slotsOffset = localChannelSlotsOffset
	}
	b.emit(asm.Mov.Reg(destination, index))
	if elementSize != 1 {
		b.emit(asm.Mul.Imm(destination, int32(elementSize)))
	}
	b.emit(
		asm.Add.Imm(destination, int32(slotsOffset)),
		asm.Add.Reg(destination, channelValue),
	)
}

func (b *backend) lowerChannelClose(call *InstructionIR) error {
	resolution := b.channels.CloseOpsIR[call]
	if !resolution.Ok || resolution.Local == nil || resolution.Local.IrFunction != b.irFunction {
		return FormatError("close has no validated invocation-local channel")
	}
	storage, ok := b.channelLocalStorageIR[resolution.Local.IrMake]
	if !ok {
		return FormatError("closed local channel has no stack backing")
	}
	b.emit(
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(storage.offset)),
		asm.StoreImm(asm.R1, localChannelClosedOffset, 1, asm.Word),
	)
	return nil
}

func (b *backend) lowerReadyLocalChannelSend(send *InstructionIR) error {
	resolution := b.channels.ReadySendsIR[send]
	if !resolution.Ok || resolution.Local == nil || resolution.Local.IrFunction != b.irFunction {
		return FormatError("channel send has no validated ready local-channel state")
	}
	element, elementSize, _ := channelResolutionElement(resolution)
	base, corrupt := asm.R1, b.newLabel("local_channel_send_invalid")
	if err := b.loadSelectChannelValue(channelSelectScratch{}, resolution, base); err != nil {
		return err
	}
	b.emitChannelStateValidation(resolution, base, corrupt)
	b.emit(
		asm.LoadMem(asm.R2, base, localChannelClosedOffset, asm.Word),
		asm.JNE.Imm(asm.R2, 0, corrupt),
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
	)
	if resolution.Local.Dynamic {
		b.emit(asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word), asm.JGE.Reg(asm.R2, asm.R0, corrupt))
	} else {
		b.emit(asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt))
	}
	b.emit(asm.LoadMem(asm.R2, base, channelTailOffset, asm.Word))
	if resolution.Local.Dynamic {
		b.emit(
			asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt),
			asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word),
			asm.JGE.Reg(asm.R2, asm.R0, corrupt),
		)
	} else {
		b.emit(asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt))
	}
	if elementSize != 0 {
		b.channelSlotPointer(resolution, base, asm.R2, asm.R3)
		switch {
		case isScalar(element):
			if err := b.loadIR(send.Args[1], asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R3, 0, asm.R0, b.scalarSize(element)))
		case isAggregateType(element):
			if err := b.loadIR(send.Args[1], asm.R2); err != nil {
				return err
			}
			if err := b.copyChannelValue(element, asm.R2, asm.R3); err != nil {
				return err
			}
		default:
			return FormatError("channel send has unsupported element type %s", element)
		}
	}
	b.emit(
		asm.LoadMem(asm.R2, base, channelTailOffset, asm.Word),
		asm.Add.Imm(asm.R2, 1),
	)
	wrapped := b.newLabel("local_channel_send_tail_wrapped")
	b.emitChannelIndexWrap(resolution, base, asm.R2, wrapped)
	b.mark(wrapped)
	b.emit(
		asm.StoreMem(base, channelTailOffset, asm.R2, asm.Word),
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.Add.Imm(asm.R2, 1),
		asm.StoreMem(base, channelCountOffset, asm.R2, asm.Word),
		asm.Ja.Label(corrupt+"_done"),
	)
	b.mark(corrupt)
	b.emitChannelFailure()
	b.mark(corrupt + "_done")
	return nil
}

func (b *backend) lowerReadyLocalChannelReceive(receive *InstructionIR) error {
	resolution := b.channels.ReadyReceivesIR[receive]
	if !resolution.Ok || resolution.Local == nil || resolution.Local.IrFunction != b.irFunction {
		return FormatError("channel receive has no validated ready local-channel state")
	}
	element, elementSize, _ := channelResolutionElement(resolution)
	value, receivedOK := channelReceiveOutputsIR(receive)
	base, corrupt := asm.R1, b.newLabel("local_channel_receive_invalid")
	if err := b.loadSelectChannelValue(channelSelectScratch{}, resolution, base); err != nil {
		return err
	}
	b.emitChannelStateValidation(resolution, base, corrupt)
	b.emit(
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.JEq.Imm(asm.R2, 0, corrupt),
		asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
	)
	if resolution.Local.Dynamic {
		b.emit(
			asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt),
			asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word),
			asm.JGE.Reg(asm.R2, asm.R0, corrupt),
		)
	} else {
		b.emit(asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt))
	}
	if value != NoValue && elementSize != 0 {
		b.channelSlotPointer(resolution, base, asm.R2, asm.R3)
		switch {
		case isScalar(element):
			b.emit(asm.LoadMem(asm.R0, asm.R3, 0, b.scalarSize(element)))
			b.normalize(asm.R0, element)
			if err := b.storeIR(value, asm.R0); err != nil {
				return err
			}
		case isAggregateType(element):
			if err := b.loadIR(value, asm.R2); err != nil {
				return err
			}
			if err := b.copyChannelValue(element, asm.R3, asm.R2); err != nil {
				return err
			}
		default:
			return FormatError("channel receive has unsupported element type %s", element)
		}
	}
	if err := b.loadSelectChannelValue(channelSelectScratch{}, resolution, base); err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
		asm.Add.Imm(asm.R2, 1),
	)
	wrapped := b.newLabel("local_channel_receive_head_wrapped")
	b.emitChannelIndexWrap(resolution, base, asm.R2, wrapped)
	b.mark(wrapped)
	b.emit(
		asm.StoreMem(base, channelHeadOffset, asm.R2, asm.Word),
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.Sub.Imm(asm.R2, 1),
		asm.StoreMem(base, channelCountOffset, asm.R2, asm.Word),
	)
	if receivedOK != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 1))
		if err := b.storeIR(receivedOK, asm.R0); err != nil {
			return err
		}
	}
	b.emit(asm.Ja.Label(corrupt + "_done"))
	b.mark(corrupt)
	b.emitChannelFailure()
	b.mark(corrupt + "_done")
	return nil
}

func (b *backend) lowerClosedLocalChannelReceive(receive *InstructionIR) error {
	resolution, ok := b.channels.ClosedReceivesIR[receive]
	if !ok || resolution.Local == nil || resolution.Local.IrFunction != b.irFunction {
		return FormatError("channel receive has no closed local-channel proof")
	}
	element, elementSize, _ := channelResolutionElement(resolution)
	value, receivedOK := channelReceiveOutputsIR(receive)
	if value != NoValue {
		if err := b.zeroChannelReceiveValue(value); err != nil {
			return err
		}
	}
	base, empty, done, corrupt := asm.R1,
		b.newLabel("closed_channel_receive_empty"),
		b.newLabel("closed_channel_receive_done"),
		b.newLabel("closed_channel_receive_invalid")
	if err := b.loadSelectChannelValue(channelSelectScratch{}, resolution, base); err != nil {
		return err
	}
	capacity := channelResolutionCapacity(resolution)
	b.emitChannelStateValidation(resolution, base, corrupt)
	b.emit(
		asm.LoadMem(asm.R2, base, localChannelClosedOffset, asm.Word),
		asm.JNE.Imm(asm.R2, 1, corrupt),
	)
	if _, isRangeReceive := b.channels.RangeReceivesIR[receive]; isRangeReceive {
		// The closed queue contains at most its proven capacity. Keep the
		// induction variable in reserved R9 so the verifier can follow it across
		// the range loop's backedge. The first receive after capacity values
		// yields the terminal (zero, false) result.
		b.emit(
			asm.JGE.Imm(asm.R9, int32(capacity), empty),
			asm.Add.Imm(asm.R9, 1),
		)
	}
	b.emit(
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.JEq.Imm(asm.R2, 0, empty),
		asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
		asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
	)
	if value != NoValue && elementSize != 0 {
		b.channelSlotPointer(resolution, base, asm.R2, asm.R3)
		switch {
		case isScalar(element):
			b.emit(asm.LoadMem(asm.R0, asm.R3, 0, b.scalarSize(element)))
			b.normalize(asm.R0, element)
			if err := b.storeIR(value, asm.R0); err != nil {
				return err
			}
		case isAggregateType(element):
			if err := b.loadIR(value, asm.R2); err != nil {
				return err
			}
			if err := b.copyChannelValue(element, asm.R3, asm.R2); err != nil {
				return err
			}
		default:
			return FormatError("closed channel receive has unsupported element type %s", element)
		}
	}
	if err := b.loadSelectChannelValue(channelSelectScratch{}, resolution, base); err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
		asm.Add.Imm(asm.R2, 1),
	)
	wrapped := b.newLabel("closed_channel_receive_head_wrapped")
	b.emitChannelIndexWrap(resolution, base, asm.R2, wrapped)
	b.mark(wrapped)
	b.emit(
		asm.StoreMem(base, channelHeadOffset, asm.R2, asm.Word),
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.Sub.Imm(asm.R2, 1),
		asm.StoreMem(base, channelCountOffset, asm.R2, asm.Word),
	)
	if receivedOK != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 1))
		if err := b.storeIR(receivedOK, asm.R0); err != nil {
			return err
		}
	}
	b.emit(asm.Ja.Label(done))
	b.mark(empty)
	if receivedOK != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		if err := b.storeIR(receivedOK, asm.R0); err != nil {
			return err
		}
	}
	b.emit(asm.Ja.Label(done))
	b.mark(corrupt)
	b.emitChannelFailure()
	b.mark(done)
	return nil
}

func channelRangeEntryBlock(receive *InstructionIR) (*BlockIR, bool) {
	if receive == nil || receive.Block == nil {
		return nil, false
	}
	header := receive.Block
	var entry *BlockIR
	for _, predecessor := range header.Predecessors {
		if header.Dominates(predecessor) {
			continue
		}
		if entry != nil {
			return nil, false
		}
		entry = predecessor
	}
	if entry == nil || len(entry.Instructions) == 0 || len(entry.Successors) != 1 || entry.Successors[0] != header {
		return nil, false
	}
	if entry.Instructions[len(entry.Instructions)-1].Operation != IROpJump {
		return nil, false
	}
	return entry, true
}

func channelReceiveOutputsIR(receive *InstructionIR) (ValueID, ValueID) {
	if receive == nil {
		return NoValue, NoValue
	}
	if !receive.CommaOk {
		return receive.ID, NoValue
	}
	valueIR := receive.Block.Function.Value(receive.ID)
	if valueIR == nil {
		return NoValue, NoValue
	}
	var value, receivedOK ValueID
	for _, referrer := range valueIR.Users {
		if referrer.Operation != IROpExtract || len(referrer.Args) != 1 || referrer.Args[0] != receive.ID {
			continue
		}
		switch referrer.FieldIdx {
		case 0:
			value = referrer.ID
		case 1:
			receivedOK = referrer.ID
		}
	}
	return value, receivedOK
}

func (b *backend) zeroChannelReceiveValue(value ValueID) error {
	result := b.irValue(value)
	if result == nil {
		return FormatError("channel receive result is missing from IR")
	}
	if isAggregateType(result.Type) {
		if err := b.loadIR(value, asm.R1); err != nil {
			return err
		}
		return b.zeroMemoryAt(asm.R1, 0, int(b.sizes.Sizeof(result.Type)), int(b.sizes.Alignof(result.Type)))
	}
	b.emit(asm.Mov.Imm(asm.R0, 0))
	return b.storeIR(value, asm.R0)
}

func (b *backend) lowerLocalChannelMake(makeChan *InstructionIR) error {
	if b.channels == nil || b.channels.ByLocalIR[makeChan] == nil {
		return FormatError("local channel has no validated allocation plan")
	}
	local := b.channels.ByLocalIR[makeChan]
	storage, ok := b.channelLocalStorageIR[local.IrMake]
	if !ok {
		return FormatError("local channel has no allocated stack backing")
	}
	b.zeroMemory(storage.offset, storage.size)
	if local.Dynamic {
		if len(makeChan.Args) != 1 {
			return FormatError("dynamic local channel has no capacity operand")
		}
		if err := b.loadIR(makeChan.Args[0], asm.R0); err != nil {
			return err
		}
		size := b.irValue(makeChan.Args[0])
		if size == nil {
			return FormatError("dynamic local channel capacity is missing from IR")
		}
		b.normalize(asm.R0, size.Type)
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(storage.offset)),
			asm.StoreMem(asm.R1, localChannelCapacityOffset, asm.R0, asm.Word),
		)
	}
	return nil
}

// emitChannelStateValidation checks queue invariants before a select commits
// against a queue. A local dynamic channel uses its stored Go capacity for
// semantic validation, while its proven maximum remains the stack bound.
func (b *backend) emitChannelStateValidation(resolution channelResolution, base asm.Register, corrupt string) {
	capacity := channelResolutionCapacity(resolution)
	if resolution.Local != nil && resolution.Local.Dynamic {
		b.emit(
			asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word),
			asm.JEq.Imm(asm.R0, 0, corrupt),
			asm.JGT.Imm(asm.R0, int32(capacity), corrupt),
			asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
			asm.JGT.Imm(asm.R2, int32(capacity), corrupt),
			asm.JGT.Reg(asm.R2, asm.R0, corrupt),
			asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
			asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
			asm.JGE.Reg(asm.R2, asm.R0, corrupt),
			asm.LoadMem(asm.R2, base, channelTailOffset, asm.Word),
			asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
			asm.JGE.Reg(asm.R2, asm.R0, corrupt),
			asm.LoadMem(asm.R2, base, localChannelClosedOffset, asm.Word),
			asm.JGT.Imm(asm.R2, 1, corrupt),
		)
		return
	}
	b.emit(
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.JGT.Imm(asm.R2, int32(capacity), corrupt),
		asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
		asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
		asm.LoadMem(asm.R2, base, channelTailOffset, asm.Word),
		asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
	)
	if resolution.Local != nil {
		b.emit(asm.LoadMem(asm.R2, base, localChannelClosedOffset, asm.Word), asm.JGT.Imm(asm.R2, 1, corrupt))
	}
}

func (b *backend) emitChannelIndexWrap(resolution channelResolution, base, index asm.Register, wrapped string) {
	if resolution.Local != nil && resolution.Local.Dynamic {
		b.emit(
			asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word),
			asm.JNE.Reg(index, asm.R0, wrapped),
			asm.Mov.Imm(index, 0),
		)
		return
	}
	b.emit(
		asm.JNE.Imm(index, int32(channelResolutionCapacity(resolution)), wrapped),
		asm.Mov.Imm(index, 0),
	)
}

func (b *backend) beginChannelCritical(resource *channelResource, scratch channelScratch, mapFailure, lockFailure string) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(
		asm.StoreImm(asm.R10, scratch.key, 0, asm.Word),
		asm.LoadMapPtr(asm.R1, 0).WithReference(resource.MapResource.Name),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(scratch.key)),
		kernelHelperInstruction(asm.FnMapLookupElem),
		asm.JEq.Imm(asm.R0, 0, mapFailure),
		asm.StoreMem(asm.R10, scratch.value, asm.R0, asm.DWord),
		asm.Mov.Reg(asm.R1, asm.R0),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(scratch.flags)),
		kfuncCall(bpfResLockKfunc),
		asm.JNE.Imm(asm.R0, 0, lockFailure),
	)
	return nil
}

func (b *backend) loadChannelMapValue(scratch channelScratch, register asm.Register) {
	b.emit(asm.LoadMem(register, asm.R10, scratch.value, asm.DWord))
}

func (b *backend) emitChannelUnlock(scratch channelScratch) {
	b.loadChannelMapValue(scratch, asm.R1)
	b.emit(
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(scratch.flags)),
		kfuncCall(bpfResUnlockKfunc),
	)
}

func (b *backend) recordChannelDiagnostic(keyOffset, errnoOffset int16) error {
	if b.channels == nil || b.channels.DiagnosticMap == nil {
		return FormatError("channel runtime failure has no diagnostic map")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(
		asm.LoadMapPtr(asm.R1, 0).WithReference(b.channels.DiagnosticMap.Name),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(keyOffset)),
		asm.Mov.Reg(asm.R3, asm.R10),
		asm.Add.Imm(asm.R3, int32(errnoOffset)),
		asm.Mov.Imm(asm.R4, 0),
		kernelHelperInstruction(asm.FnMapUpdateElem),
	)
	return nil
}

func (b *backend) emitChannelFailure() {
	if b.entry {
		failureAction := int32(2)
		if b.contract.Kind == ebpf.XDP {
			failureAction = 1
		}
		if b.contract.Kind == ebpf.SchedCLS {
			failureAction = 2
		}
		b.emit(asm.Mov.Imm(currentBPF.Entry.ResultRegister, failureAction), asm.Return())
		return
	}
	if b.asyncFailureFlag {
		b.markAsyncFailure()
	}
	if b.hasIndirectResult {
		b.emit(asm.LoadMem(asm.R1, asm.R10, b.resultPointer, asm.DWord))
		if resultType, ok := subprogramIndirectResultType(b.irFunction.Signature); ok {
			size := int(b.sizes.Sizeof(resultType))
			for offset := 0; offset < size; {
				width := asm.Byte
				switch {
				case size-offset >= 8 && offset%8 == 0:
					width = asm.DWord
				case size-offset >= 4 && offset%4 == 0:
					width = asm.Word
				case size-offset >= 2 && offset%2 == 0:
					width = asm.Half
				}
				b.emit(asm.StoreImm(asm.R1, int16(offset), 0, width))
				offset += asmSizeBytes(width)
			}
		}
	}
	b.emit(asm.Mov.Imm(currentBPF.Subprogram.ResultRegister, 0), asm.Return())
}

func (b *backend) lowerChannelLenCap(call *InstructionIR, name string) error {
	resolution := b.channels.LengthsIR[call]
	if !resolution.Ok {
		return FormatError("channel operand has no validated static identity")
	}
	if name == "cap" && resolution.Local != nil && resolution.Local.Dynamic {
		if resolution.Local.IrFunction != b.irFunction {
			return FormatError("local channel capacity query crosses its allocating function")
		}
		storage, ok := b.channelLocalStorageIR[resolution.Local.IrMake]
		if !ok {
			return FormatError("local channel capacity query has no stack backing")
		}
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(storage.offset)),
			asm.LoadMem(asm.R0, asm.R1, localChannelCapacityOffset, asm.Word),
		)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
		return nil
	}
	if name == "cap" || resolution.Nil {
		capacity := int64(channelResolutionCapacity(resolution))
		b.emit(asm.LoadImm(asm.R0, capacity, asm.DWord))
		b.normalize(asm.R0, call.Type)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
		return nil
	}
	if resolution.Local != nil {
		if resolution.Local.IrFunction != b.irFunction {
			return FormatError("local channel length query crosses its allocating function")
		}
		storage, ok := b.channelLocalStorageIR[resolution.Local.IrMake]
		if !ok {
			return FormatError("local channel length query has no stack backing")
		}
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(storage.offset)),
			asm.LoadMem(asm.R0, asm.R1, channelCountOffset, asm.Word),
		)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
		return nil
	}
	resource := resolution.Resource
	if resource == nil {
		return FormatError("buffered channel len has no generated map")
	}
	scratch, ok := b.channelScratch[call]
	if !ok {
		return FormatError("channel len has no map lookup scratch")
	}
	diagnosticID, ok := b.channels.DiagnosticIDsIR[call]
	if !ok {
		return FormatError("channel len operation has no diagnostic identity")
	}
	b.emit(asm.StoreImm(asm.R10, scratch.diagnosticKey, int64(int32(diagnosticID)), asm.Word))
	mapFailure := b.newLabel("channel_len_map_failure")
	lockFailure := b.newLabel("channel_len_lock_failure")
	corrupt := b.newLabel("channel_len_state_invalid")
	done := b.newLabel("channel_len_done")
	if err := b.beginChannelCritical(resource, scratch, mapFailure, lockFailure); err != nil {
		return err
	}
	b.loadChannelMapValue(scratch, asm.R1)
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word))
	b.emit(asm.JGT.Imm(asm.R2, int32(resource.Capacity), corrupt))
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelHeadOffset, asm.Word), asm.JGE.Imm(asm.R2, int32(resource.Capacity), corrupt))
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelTailOffset, asm.Word), asm.JGE.Imm(asm.R2, int32(resource.Capacity), corrupt))
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word))
	if err := b.storeIR(call.ID, asm.R2); err != nil {
		return err
	}
	b.emitChannelUnlock(scratch)
	b.emit(asm.Ja.Label(done))
	b.mark(corrupt)
	b.emit(asm.StoreImm(asm.R10, scratch.errno, -117, asm.Word))
	b.emitChannelUnlock(scratch)
	if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
		return err
	}
	b.emitChannelFailure()
	b.mark(mapFailure)
	b.emit(asm.StoreImm(asm.R10, scratch.errno, -2, asm.Word))
	if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
		return err
	}
	b.emitChannelFailure()
	b.mark(lockFailure)
	b.emit(asm.StoreMem(asm.R10, scratch.errno, asm.R0, asm.Word))
	if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
		return err
	}
	b.emitChannelFailure()
	b.mark(done)
	return nil
}

func (b *backend) lowerChannelValueLoad(instruction *InstructionIR) bool {
	if instruction == nil || !isChannelType(instruction.Type) || b.channels == nil {
		return false
	}
	resolution := channelResolveIR(b.channels, b.irFunction, instruction.ID)
	if resolution.Ok {
		var identity int64
		if resolution.Resource != nil {
			identity = int64(resolution.Resource.Identity)
		} else if resolution.Local != nil {
			identity = int64(resolution.Local.Identity)
		}
		b.emit(asm.LoadImm(asm.R0, identity, asm.DWord))
		return b.storeIR(instruction.ID, asm.R0) == nil
	}
	return false
}

// lowerRingSend uses the select case index to report a full ring. No
// reservation survives a branch out of this instruction.
func (b *backend) lowerRingSend(sel *InstructionIR, r mapResource) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	full, done := b.newLabel("ring_full"), b.newLabel("ring_done")
	b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(r.Name), asm.Mov.Imm(asm.R2, int32(r.ValueSize)), asm.Mov.Imm(asm.R3, 0), kernelHelperInstruction(asm.FnRingbufReserve), asm.JEq.Imm(asm.R0, 0, full), asm.Mov.Reg(asm.R1, asm.R0))
	if sel.Select == nil || len(sel.Select.States) != 1 {
		return FormatError("ring buffer has no single select communication state")
	}
	if err := b.loadIR(sel.Select.States[0].Send, asm.R2); err != nil {
		return err
	}
	if isScalar(r.ValueType) {
		b.emit(asm.StoreMem(asm.R1, 0, asm.R2, asmSize(r.ValueSize)))
	} else if err := b.copyMemory(r.ValueType, asm.R2, asm.R1); err != nil {
		return err
	}
	b.emit(asm.Mov.Imm(asm.R2, 0), kernelHelperInstruction(asm.FnRingbufSubmit))
	if err := b.setSelectResult(sel, 0, 0); err != nil {
		return err
	}
	b.emit(asm.Ja.Label(done))
	b.mark(full)
	if err := b.setSelectResult(sel, -1, 0); err != nil {
		return err
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerQueueSelect(sel *InstructionIR, r mapResource) error {
	if sel.Select == nil || len(sel.Select.States) != 1 || sel.Select.Blocking {
		return FormatError("BPF queue select requires one communication case and a default")
	}
	state := sel.Select.States[0]
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	miss, done := b.newLabel("queue_default"), b.newLabel("queue_done")
	valueOffset := b.resourceScratch.value
	if state.Dir == types.SendOnly {
		if err := b.materializeMapOperandIR(state.Send, r.ValueType, valueOffset); err != nil {
			return err
		}
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(r.Name),
			asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(valueOffset)),
			asm.Mov.Imm(asm.R3, 0), kernelHelperInstruction(asm.FnMapPushElem), asm.JNE.Imm(asm.R0, 0, miss))
		if err := b.setSelectResult(sel, 0, 0); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
	} else {
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(r.Name),
			asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(valueOffset)),
			kernelHelperInstruction(asm.FnMapPopElem), asm.JNE.Imm(asm.R0, 0, miss))
		if extract := selectExtract(sel, 2); extract != nil {
			if isScalar(r.ValueType) {
				b.emit(asm.LoadMem(asm.R0, asm.R10, valueOffset, asmSize(r.ValueSize)))
				b.normalize(asm.R0, r.ValueType)
				if err := b.storeIR(extract.ID, asm.R0); err != nil {
					return err
				}
			} else {
				destination, ok := b.aggregateStorageForIR(extract.ID)
				if !ok {
					return FormatError("queue receive result has no aggregate storage")
				}
				b.emit(asm.Mov.Reg(asm.R1, asm.R10), asm.Add.Imm(asm.R1, int32(valueOffset)),
					asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(destination.offset)))
				if err := b.copyMemory(r.ValueType, asm.R1, asm.R2); err != nil {
					return err
				}
			}
		}
		if err := b.setSelectResult(sel, 0, 1); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
	}
	b.mark(miss)
	if err := b.setSelectResult(sel, -1, 0); err != nil {
		return err
	}
	b.mark(done)
	return nil
}

type channelLowerer struct {
	compilation *channelCompilation
}

func (l *channelLowerer) reservedRegs(fn *FunctionIR) []asm.Register {
	if l.compilation == nil {
		return nil
	}
	for receive := range l.compilation.RangeReceivesIR {
		if receive.Block != nil && receive.Block.Function == fn {
			return []asm.Register{asm.R9}
		}
	}
	return nil
}

func (l *channelLowerer) reserveStack(_ *backend) error { return nil }

func (l *channelLowerer) lower(_ *backend, _ *BlockIR, _ *InstructionIR) (bool, error) {
	return false, nil
}

func lowerAsyncCallback(site *asyncSite, targetSymbol string) (asm.Instructions, error) {
	if site == nil || targetSymbol == "" {
		return nil, FormatError("asynchronous callback has no target symbol")
	}
	registerCount := len(site.Arguments)
	if registerCount > len(currentBPF.Subprogram.ArgumentRegisters) {
		return nil, FormatError("asynchronous callback requires %d arguments but BPF subprograms support at most %d", registerCount, len(currentBPF.Subprogram.ArgumentRegisters))
	}
	code := asm.Instructions{
		asm.Mov.Imm(asm.R6, 0).WithSymbol(site.CallbackSymbol),
		asm.Mov.Imm(asm.R7, 0),
		asm.Mov.Imm(asm.R8, 0),
		asm.Mov.Imm(asm.R9, 0),
		asm.StoreMem(asm.R10, -8, asm.R3, asm.DWord),
		asm.Mov.Reg(asm.R6, asm.R3),
	}
	parameterCount := site.CallbackArgumentCount
	for index := 0; index < parameterCount; index++ {
		argument := site.Arguments[index]
		register := currentBPF.Subprogram.ArgumentRegisters[index]
		size := scalarASMSize(argument.Typ)
		code = append(code, asm.LoadMem(register, asm.R6, argument.Offset, size))
		code = append(code, scalarNormalizationInstructions(register, argument.Typ)...)
	}
	for index := parameterCount; index < len(site.Arguments); index++ {
		argument := site.Arguments[index]
		register := currentBPF.Subprogram.ArgumentRegisters[index]
		code = append(code,
			asm.Mov.Reg(register, asm.R6),
			asm.Add.Imm(register, int32(argument.Offset)),
		)
	}
	code = append(code,
		asm.Call.Label(targetSymbol),
		asm.LoadMem(asm.R6, asm.R10, -8, asm.DWord),
		asm.StoreImm(asm.R6, asyncStateOffset, asyncStateIdle, asm.Word),
		asm.Mov.Imm(asm.R0, 0),
		asm.Return(),
	)
	return code, nil
}

func asyncCompareAndSwapInstruction(dst, src asm.Register, size asm.Size, offset int16) asm.Instruction {
	// cilium/ebpf represents an atomic operation in OpCode, but its Marshal
	// path snapshots Constant before extracting that operation. Preserve the
	// BPF_CMPXCHG immediate here instead of emitting the zero-value BPF_ADD.
	instruction := asm.CmpXchg.Mem(dst, src, size, offset)
	instruction.Constant = int64(asm.CmpXchg >> 8)
	return instruction
}

func scalarASMSize(typ types.Type) asm.Size {
	switch scalarWidth(typ) {
	case 8:
		return asm.Byte
	case 16:
		return asm.Half
	case 32:
		return asm.Word
	default:
		return asm.DWord
	}
}

func scalarNormalizationInstructions(register asm.Register, typ types.Type) asm.Instructions {
	width := scalarWidth(typ)
	if width == 64 {
		return nil
	}
	instructions := asm.Instructions{asm.Mov.Reg32(register, register)}
	if isSigned(typ) {
		shift := int32(64 - width)
		instructions = append(instructions, asm.LSh.Imm(register, shift), asm.ArSh.Imm(register, shift))
	} else if width < 32 {
		instructions = append(instructions, asm.And.Imm32(register, int32((uint64(1)<<width)-1)))
	}
	return instructions
}

func resolveAsyncKfuncObjectReferences(program *ebpf.ProgramSpec, kernelTypes *btf.Spec) error {
	if program == nil {
		return nil
	}
	var name string
	for index, instruction := range program.Instructions {
		if !instruction.IsKfuncCall() || instruction.Reference() != bpfWQSetCallbackKfunc {
			continue
		}
		if name == "" {
			var err error
			name, err = workqueueCallbackObjectName(kernelTypes)
			if err != nil {
				return err
			}
		}
		program.Instructions[index] = instruction.WithReference(name)
	}
	return nil
}

func workqueueCallbackObjectName(kernelTypes *btf.Spec) (string, error) {
	if kernelTypes == nil {
		return bpfWQSetCallbackKfunc, nil
	}

	for _, local := range workqueueKfuncMetadata() {
		if local.Name != bpfWQSetCallbackKfunc && local.Name != bpfWQSetCallbackImpl {
			continue
		}
		var target *btf.Func
		err := kernelTypes.TypeByName(local.Name, &target)
		if errors.Is(err, btf.ErrNotFound) {
			continue
		}
		if err != nil {
			return "", WrapError(fmt.Sprintf("ruraq: resolve workqueue callback %s in reference BTF", local.Name), err)
		}
		if err := btf.CheckTypeCompatibility(local.Type, target.Type); err != nil {
			return "", WrapError(fmt.Sprintf("ruraq: incompatible workqueue callback %s in reference BTF", local.Name), err)
		}
		return local.Name, nil
	}
	return "", FormatError("ruraq: reference BTF contains neither supported workqueue callback ABI")
}

func resolveAsyncKfuncCalls(program *ebpf.ProgramSpec) error {
	var hasCalls bool
	for _, instruction := range program.Instructions {
		if instruction.Src == asm.PseudoKfuncCall && isCompilerKfuncName(instruction.Reference()) {
			hasCalls = true
			break
		}
	}
	if !hasCalls {
		return nil
	}
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		return WrapError("ruraq: load kernel BTF for asynchronous workqueue kfuncs", err)
	}
	var ids asyncKfuncIDs
	hasAsyncCalls := false
	for _, instruction := range program.Instructions {
		if instruction.Src == asm.PseudoKfuncCall && isAsyncKfuncName(instruction.Reference()) {
			hasAsyncCalls = true
			break
		}
	}
	if hasAsyncCalls {
		ids, err = resolveAsyncKfuncIDs(kernelTypes)
		if err != nil {
			return WrapError("ruraq: kernel does not provide the required BPF workqueue kfuncs", err)
		}
	}
	for index := range program.Instructions {
		instruction := &program.Instructions[index]
		if instruction.Src != asm.PseudoKfuncCall || !isCompilerKfuncName(instruction.Reference()) {
			continue
		}
		name := instruction.Reference()
		switch name {
		case bpfWQInitKfunc:
			instruction.Constant = int64(ids.Init)
		case bpfWQSetCallbackKfunc, bpfWQSetCallbackImpl:
			instruction.Constant = int64(ids.SetCallback)
		case bpfWQStartKfunc:
			instruction.Constant = int64(ids.Start)
		case bpfResLockKfunc, bpfResUnlockKfunc:
			var function *btf.Func
			if err := kernelTypes.TypeByName(name, &function); err != nil {
				return WrapError(fmt.Sprintf("ruraq: kernel does not provide required channel kfunc %s", name), err)
			}
			id, err := kernelTypes.TypeID(function)
			if err != nil {
				return WrapError(fmt.Sprintf("ruraq: resolve kernel BTF ID for %s", name), err)
			}
			instruction.Constant = int64(id)
		default:
			return FormatError("ruraq: unknown asynchronous kfunc reference %q", name)
		}
		program.Instructions[index] = program.Instructions[index].WithReference("")
	}
	return nil
}

func isAsyncKfuncName(name string) bool {
	call, ok := lookupKernelCallByBTF(name)
	return ok && call.Resource == "workqueue"
}

func isCompilerKfuncName(name string) bool {
	call, ok := lookupKernelCallByBTF(name)
	return ok && (call.Resource == "workqueue" || call.Resource == "resource_spin_lock")
}

func kfuncCall(name string) asm.Instruction {
	call, ok := lookupKernelCallByBTF(name)
	if !ok {
		panic(FormatError("BPF kfunc %q is missing from the kernel-call registry", name))
	}
	return asm.Instruction{
		OpCode:   asm.OpCode(asm.JumpClass).SetJumpOp(asm.Call),
		Src:      asm.PseudoKfuncCall,
		Constant: -1,
	}.WithReference(call.BTFSymbol)
}

type asyncLowerer struct {
	compilation *asyncCompilation
}

func (l *asyncLowerer) reservedRegs(_ *FunctionIR) []asm.Register { return nil }

func (l *asyncLowerer) reserveStack(_ *backend) error { return nil }

func (l *asyncLowerer) lower(_ *backend, _ *BlockIR, _ *InstructionIR) (bool, error) {
	return false, nil
}

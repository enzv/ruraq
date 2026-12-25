// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"math/big"
	"strconv"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/mir"
)

// LoopPlan records the termination proof shared by semantic validation
// and resource planners. A static maximum is required when a loop determines
// storage capacity; a dynamic bound can still be valid for ordinary BPF code.
type LoopPlan = mir.LoopPlan

type sourceLoopPlan struct {
	maximumIterations int
	hasStaticMaximum  bool
}

// PlanSourceLoop proves termination for a source for-statement and reports
// its static iteration maximum when known.
func PlanSourceLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (LoopPlan, bool) {
	plan, ok := planSourceLoop(loop, info, functionBody)
	return LoopPlan{
		MaximumIterations: plan.maximumIterations,
		HasStaticMaximum:  plan.hasStaticMaximum,
	}, ok
}

func planSourceLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	induction, ok := planSourceInduction(loop, info, functionBody)
	if !ok {
		if plan, ok := planConvergingTwoPointerLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planBinarySearchLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planHalvingLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planShrinkingSliceLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planFindAndShrinkLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planFiniteOrbitAndShrinkingGuardsLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planMultiCursorAndBufferGrowthLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planBodyIndexProgressLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planDescendingBoundedLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planMonotonicForLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planProgressBreakLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planPositiveVariableStepLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planGuardedShrinkingTailLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if plan, ok := planSumOfCursorsLoop(loop, info, functionBody); ok {
			return plan, true
		}
		if loop == nil || loop.Init != nil || loop.Cond != nil || loop.Post != nil {
			return sourceLoopPlan{}, false
		}
		return planBreakControlledLoop(loop, info, functionBody)
	}
	if induction.bound == nil {
		// A dynamic strict comparison with unit stride cannot overflow on its
		// exit step: the final value is at most the type's maximum (or at least
		// its minimum for a descending loop). Inclusive dynamic comparisons and
		// larger strides need a value-range proof that this planner does not yet
		// have, so they are deliberately rejected.
		return sourceLoopPlan{}, true
	}
	iterations, ok := constantInductionIterations(induction)
	if !ok {
		return sourceLoopPlan{}, false
	}
	if !iterations.IsInt64() || iterations.Int64() > int64(math.MaxInt) {
		return sourceLoopPlan{}, true
	}
	return sourceLoopPlan{maximumIterations: int(iterations.Int64()), hasStaticMaximum: true}, true
}

// planBreakControlledLoop proves the common Go form where an unconditional
// loop exits through a leading guard and advances one local induction value at
// the end of every continuing iteration:
//
//	index := start
//	for {
//		if index >= limit { break }
//		body
//		index++
//	}
//
// Requiring the guard and update in these positions makes the proof explicit:
// no path can skip progress, and no later operation can change the bound.
func planBreakControlledLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || loop.Body == nil || info == nil || functionBody == nil || len(loop.Body.List) < 2 {
		return sourceLoopPlan{}, false
	}
	guard, ok := loop.Body.List[0].(*ast.IfStmt)
	if !ok || guard.Init != nil || guard.Else != nil || len(guard.Body.List) != 1 {
		return sourceLoopPlan{}, false
	}
	stop, ok := guard.Body.List[0].(*ast.BranchStmt)
	if !ok || stop.Tok != token.BREAK || stop.Label != nil {
		return sourceLoopPlan{}, false
	}
	comparison, ok := guard.Cond.(*ast.BinaryExpr)
	if !ok {
		return sourceLoopPlan{}, false
	}
	indexIdent, ok := comparison.X.(*ast.Ident)
	boundExpression := comparison.Y
	stopOperator := comparison.Op
	if !ok {
		indexIdent, ok = comparison.Y.(*ast.Ident)
		if !ok {
			return sourceLoopPlan{}, false
		}
		boundExpression = comparison.X
		stopOperator = reverseComparison(stopOperator)
	}
	indexObject := info.Uses[indexIdent]
	if indexObject == nil || !isInteger(indexObject.Type()) {
		return sourceLoopPlan{}, false
	}
	start, initialized := loopInductionStartBefore(loop, functionBody, info, indexObject)
	if !initialized {
		return sourceLoopPlan{}, false
	}
	indexRange := fullRange(indexObject.Type())
	if start.Cmp(indexRange.Min) < 0 || start.Cmp(indexRange.Max) > 0 {
		return sourceLoopPlan{}, false
	}
	step, updateObject, ok := loopPostStep(loop.Body.List[len(loop.Body.List)-1], info)
	if !ok || updateObject != indexObject || step.Sign() == 0 {
		return sourceLoopPlan{}, false
	}
	body := &ast.BlockStmt{List: loop.Body.List[1 : len(loop.Body.List)-1]}
	if loopWritesOrEscapesObject(body, info, indexObject) || loopContainsUnsupportedProgressControl(body) {
		return sourceLoopPlan{}, false
	}

	var continueCondition token.Token
	switch stopOperator {
	case token.GEQ:
		continueCondition = token.LSS
	case token.GTR:
		continueCondition = token.LEQ
	case token.LEQ:
		continueCondition = token.GTR
	case token.LSS:
		continueCondition = token.GEQ
	default:
		return sourceLoopPlan{}, false
	}
	if step.Sign() > 0 && continueCondition != token.LSS && continueCondition != token.LEQ ||
		step.Sign() < 0 && continueCondition != token.GTR && continueCondition != token.GEQ {
		return sourceLoopPlan{}, false
	}

	induction := loopInductionPlan{
		index: indexObject, indexType: indexObject.Type(), start: start,
		condition: continueCondition, step: step,
	}
	if bound, constant := constantInteger(boundExpression, info); constant {
		if bound.Cmp(indexRange.Min) < 0 || bound.Cmp(indexRange.Max) > 0 {
			return sourceLoopPlan{}, false
		}
		induction.bound = bound
		iterations, valid := constantInductionIterations(induction)
		if !valid || !iterations.IsInt64() || iterations.Int64() > int64(math.MaxInt) {
			return sourceLoopPlan{}, false
		}
		return sourceLoopPlan{maximumIterations: int(iterations.Int64()), hasStaticMaximum: true}, true
	}
	boundIdent, ok := boundExpression.(*ast.Ident)
	if !ok {
		return sourceLoopPlan{}, false
	}
	boundObject := info.Uses[boundIdent]
	variable, ok := boundObject.(*types.Var)
	if !ok || boundObject == indexObject || !types.Identical(boundObject.Type(), indexObject.Type()) ||
		variable.Pkg() != nil && variable.Pkg().Scope().Lookup(variable.Name()) == variable ||
		loopWritesOrEscapesObject(functionBody, info, boundObject) {
		return sourceLoopPlan{}, false
	}
	if new(big.Int).Abs(new(big.Int).Set(step)).Cmp(big.NewInt(1)) != 0 ||
		continueCondition != token.LSS && continueCondition != token.GTR {
		return sourceLoopPlan{}, false
	}
	return sourceLoopPlan{}, true
}

func loopInductionStartBefore(loop *ast.ForStmt, functionBody *ast.BlockStmt, info *types.Info, object types.Object) (*big.Int, bool) {
	if loop == nil || functionBody == nil || info == nil || object == nil {
		return nil, false
	}
	var start *big.Int
	found := false
	for _, statement := range functionBody.List {
		if statement == loop {
			break
		}
		assignment, ok := statement.(*ast.AssignStmt)
		if !ok || assignment.Tok != token.DEFINE || len(assignment.Lhs) != 1 || len(assignment.Rhs) != 1 {
			continue
		}
		identifier, ok := assignment.Lhs[0].(*ast.Ident)
		if !ok || info.Defs[identifier] != object {
			continue
		}
		if found {
			return nil, false
		}
		value, constant := constantInteger(assignment.Rhs[0], info)
		if !constant {
			return nil, false
		}
		start, found = value, true
	}
	return start, found
}

func loopContainsUnsupportedProgressControl(body *ast.BlockStmt) bool {
	unsupported := false
	ast.Inspect(body, func(node ast.Node) bool {
		if node == nil || unsupported {
			return false
		}
		switch node.(type) {
		case *ast.BranchStmt, *ast.ForStmt, *ast.RangeStmt, *ast.FuncLit, *ast.GoStmt:
			unsupported = true
			return false
		}
		return true
	})
	return unsupported
}

type loopInductionPlan struct {
	index     types.Object
	indexType types.Type
	start     *big.Int
	condition token.Token
	step      *big.Int
	bound     *big.Int
}

func loopHasInternalGoto(body *ast.BlockStmt) bool {
	if body == nil {
		return false
	}
	labels := make(map[string]bool)
	ast.Inspect(body, func(n ast.Node) bool {
		if l, ok := n.(*ast.LabeledStmt); ok && l.Label != nil {
			labels[l.Label.Name] = true
		}
		return true
	})
	internal := false
	ast.Inspect(body, func(n ast.Node) bool {
		if internal {
			return false
		}
		if br, ok := n.(*ast.BranchStmt); ok && br.Tok == token.GOTO {
			if br.Label == nil || labels[br.Label.Name] {
				internal = true
				return false
			}
		}
		return true
	})
	return internal
}

func bodyOnlyMonotonicallyAdvances(body *ast.BlockStmt, info *types.Info, target types.Object, ascending bool) bool {
	if body == nil || info == nil || target == nil {
		return false
	}
	ok := true
	ast.Inspect(body, func(n ast.Node) bool {
		if !ok {
			return false
		}
		switch s := n.(type) {
		case *ast.UnaryExpr:
			if s.Op == token.AND {
				if id, isID := unparen(s.X).(*ast.Ident); isID && info.Uses[id] == target {
					ok = false
					return false
				}
			}
		case *ast.IncDecStmt:
			if id, isID := unparen(s.X).(*ast.Ident); isID && info.Uses[id] == target {
				if (ascending && s.Tok != token.INC) || (!ascending && s.Tok != token.DEC) {
					ok = false
					return false
				}
			}
		case *ast.AssignStmt:
			for idx, lhs := range s.Lhs {
				id, isID := unparen(lhs).(*ast.Ident)
				if !isID || info.Uses[id] != target {
					continue
				}
				if s.Tok == token.ADD_ASSIGN && ascending && idx < len(s.Rhs) {
					if c, isConst := constantInteger(s.Rhs[idx], info); isConst && c.Sign() > 0 {
						continue
					}
				}
				if s.Tok == token.SUB_ASSIGN && !ascending && idx < len(s.Rhs) {
					if c, isConst := constantInteger(s.Rhs[idx], info); isConst && c.Sign() > 0 {
						continue
					}
				}
				ok = false
				return false
			}
		}
		return true
	})
	return ok
}

func planMonotonicForLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Cond == nil || loop.Post == nil || loop.Body == nil || loopHasInternalGoto(loop.Body) {
		return sourceLoopPlan{}, false
	}
	step, postObj, ok := loopPostStep(loop.Post, info)
	if !ok || postObj == nil || !isInteger(postObj.Type()) {
		return sourceLoopPlan{}, false
	}
	ascending := step.Cmp(big.NewInt(1)) == 0
	descending := step.Cmp(big.NewInt(-1)) == 0
	if !ascending && !descending {
		return sourceLoopPlan{}, false
	}
	if !bodyOnlyMonotonicallyAdvances(loop.Body, info, postObj, ascending) {
		return sourceLoopPlan{}, false
	}
	var matchesCond func(expr ast.Expr) bool
	matchesCond = func(expr ast.Expr) bool {
		bin, ok := unparen(expr).(*ast.BinaryExpr)
		if !ok {
			return false
		}
		if bin.Op == token.LAND {
			return matchesCond(bin.X) || matchesCond(bin.Y)
		}
		lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
		ident, ok := lhs.(*ast.Ident)
		if !ok || info.Uses[ident] != postObj {
			ident, ok = rhs.(*ast.Ident)
			if !ok || info.Uses[ident] != postObj {
				return false
			}
			rhs = lhs
			op = reverseComparison(op)
		}
		if ascending && op != token.LSS {
			return false
		}
		if descending && op != token.GTR && op != token.GEQ {
			return false
		}
		if _, isConst := constantInteger(rhs, info); isConst {
			return true
		}
		if seqObj, isSeq := sequenceLengthBoundObject(rhs, info); isSeq {
			return !loopWritesObjectOnContinuingPath(loop.Body, info, seqObj) && !objectEscapesOrGo(functionBody, info, seqObj)
		}
		if bID, isID := rhs.(*ast.Ident); isID {
			if bObj := info.Uses[bID]; bObj != nil && bObj != postObj && !loopWritesOrEscapesObject(functionBody, info, bObj) {
				return true
			}
		}
		return false
	}
	if !matchesCond(loop.Cond) {
		return sourceLoopPlan{}, false
	}
	return sourceLoopPlan{}, true
}

func planDescendingBoundedLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Cond == nil || loop.Post == nil || loop.Body == nil || loopHasGoto(loop.Body) {
		return sourceLoopPlan{}, false
	}
	step, postObj, ok := loopPostStep(loop.Post, info)
	if !ok || postObj == nil || step.Cmp(big.NewInt(-1)) != 0 || !isInteger(postObj.Type()) {
		return sourceLoopPlan{}, false
	}
	if loop.Init != nil {
		switch initStmt := loop.Init.(type) {
		case *ast.IncDecStmt:
			if id, ok := unparen(initStmt.X).(*ast.Ident); !ok || info.Uses[id] != postObj {
				return sourceLoopPlan{}, false
			}
		case *ast.AssignStmt:
			if len(initStmt.Lhs) != 1 {
				return sourceLoopPlan{}, false
			}
			id, ok := initStmt.Lhs[0].(*ast.Ident)
			if !ok {
				return sourceLoopPlan{}, false
			}
			initObj := info.Defs[id]
			if initObj == nil {
				initObj = info.Uses[id]
			}
			if initObj != postObj {
				return sourceLoopPlan{}, false
			}
		default:
			return sourceLoopPlan{}, false
		}
	}
	if loopWritesOrEscapesObject(loop.Body, info, postObj) {
		return sourceLoopPlan{}, false
	}
	// Check loop.Cond for `postObj >= bound` or `postObj > bound` (including
	// inside a top-level `&&` conjunction) where bound is constant or immutable.
	var matchesCond func(expr ast.Expr) bool
	matchesCond = func(expr ast.Expr) bool {
		bin, ok := unparen(expr).(*ast.BinaryExpr)
		if !ok {
			return false
		}
		if bin.Op == token.LAND {
			return matchesCond(bin.X) || matchesCond(bin.Y)
		}
		lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
		ident, ok := lhs.(*ast.Ident)
		if !ok || info.Uses[ident] != postObj {
			ident, ok = rhs.(*ast.Ident)
			if !ok || info.Uses[ident] != postObj {
				return false
			}
			rhs = lhs
			op = reverseComparison(op)
		}
		if op != token.GEQ && op != token.GTR {
			return false
		}
		if _, ok := constantInteger(rhs, info); ok {
			return true
		}
		if bID, ok := rhs.(*ast.Ident); ok {
			if bObj := info.Uses[bID]; bObj != nil && bObj != postObj && !boundMutatedOrAddressed(loop.Body, functionBody, info, bObj) {
				return true
			}
		}
		return false
	}
	if !matchesCond(loop.Cond) {
		return sourceLoopPlan{}, false
	}
	return sourceLoopPlan{}, true
}

func isShrinkingSliceExpr(expr ast.Expr, target types.Object, info *types.Info) bool {
	sl, ok := unparen(expr).(*ast.SliceExpr)
	if !ok || sl.Low == nil {
		return false
	}
	baseID, ok := unparen(sl.X).(*ast.Ident)
	if !ok || info.Uses[baseID] != target {
		return false
	}
	if c, ok := constantInteger(sl.Low, info); ok && c.Sign() > 0 {
		return true
	}
	if bin, ok := unparen(sl.Low).(*ast.BinaryExpr); ok && bin.Op == token.ADD {
		if c, ok := constantInteger(bin.Y, info); ok && c.Sign() > 0 {
			return true
		}
		if c, ok := constantInteger(bin.X, info); ok && c.Sign() > 0 {
			return true
		}
	}
	return false
}

func planSourceInduction(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (loopInductionPlan, bool) {
	if loop == nil || info == nil || loop.Body == nil || functionBody == nil {
		return loopInductionPlan{}, false
	}
	hasGoto := false
	ast.Inspect(loop.Body, func(node ast.Node) bool {
		branch, ok := node.(*ast.BranchStmt)
		if ok && branch.Tok == token.GOTO {
			hasGoto = true
			return false
		}
		return !hasGoto
	})
	if hasGoto {
		return loopInductionPlan{}, false
	}
	init, ok := loop.Init.(*ast.AssignStmt)
	if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 1 || len(init.Rhs) != 1 {
		return loopInductionPlan{}, false
	}
	identifier, ok := init.Lhs[0].(*ast.Ident)
	if !ok {
		return loopInductionPlan{}, false
	}
	start, startConst := constantInteger(init.Rhs[0], info)
	startFromLen := false
	if !startConst {
		if _, lenOK := lenMinusConstantObject(init.Rhs[0], info, functionBody); lenOK {
			startFromLen = true
		} else {
			return loopInductionPlan{}, false
		}
	}
	indexObject := info.Defs[identifier]
	if indexObject == nil || !isInteger(indexObject.Type()) {
		return loopInductionPlan{}, false
	}
	indexRange := fullRange(indexObject.Type())
	if startConst && (start.Cmp(indexRange.Min) < 0 || start.Cmp(indexRange.Max) > 0) {
		return loopInductionPlan{}, false
	}
	condition, ok := extractIndexComparison(loop.Cond, info, indexObject)
	if !ok {
		return loopInductionPlan{}, false
	}
	conditionVariable, ok := condition.X.(*ast.Ident)
	boundExpression := condition.Y
	operator := condition.Op
	if !ok || info.Uses[conditionVariable] != indexObject {
		conditionVariable, ok = condition.Y.(*ast.Ident)
		if !ok || info.Uses[conditionVariable] != indexObject {
			return loopInductionPlan{}, false
		}
		boundExpression = condition.X
		operator = reverseComparison(operator)
	}
	if operator != token.LSS && operator != token.LEQ && operator != token.GTR && operator != token.GEQ && operator != token.NEQ {
		return loopInductionPlan{}, false
	}
	step, postIndex, ok := loopPostStep(loop.Post, info)
	if !ok || postIndex != indexObject || step.Sign() == 0 || loopWritesOrEscapesObject(loop.Body, info, indexObject) {
		return loopInductionPlan{}, false
	}
	if step.Sign() > 0 && operator != token.LSS && operator != token.LEQ && operator != token.NEQ ||
		step.Sign() < 0 && operator != token.GTR && operator != token.GEQ && operator != token.NEQ {
		return loopInductionPlan{}, false
	}

	// Descending loop from len(seq)-k to >= 0 (or > -1) with unit stride cannot underflow.
	if startFromLen {
		if step.Cmp(big.NewInt(-1)) != 0 {
			return loopInductionPlan{}, false
		}
		bound, constant := constantInteger(boundExpression, info)
		if !constant {
			return loopInductionPlan{}, false
		}
		if (operator == token.GEQ && bound.Sign() >= 0) || (operator == token.GTR && bound.Cmp(big.NewInt(-1)) >= 0) {
			return loopInductionPlan{index: indexObject, indexType: indexObject.Type(), condition: operator, step: step}, true
		}
		return loopInductionPlan{}, false
	}

	induction := loopInductionPlan{
		index: indexObject, indexType: indexObject.Type(), start: start,
		condition: operator, step: step,
	}
	if bound, constant := constantInteger(boundExpression, info); constant {
		if bound.Cmp(indexRange.Min) < 0 || bound.Cmp(indexRange.Max) > 0 {
			return loopInductionPlan{}, false
		}
		induction.bound = bound
		if _, ok := constantInductionIterations(induction); !ok {
			return loopInductionPlan{}, false
		}
		return induction, true
	}

	var boundObject types.Object
	seqLengthBound := false
	if object, seqBound := sequenceLengthBoundObject(boundExpression, info); seqBound {
		boundObject = object
		seqLengthBound = true
	} else if boundIdentifier, ok := boundExpression.(*ast.Ident); ok {
		boundObject = info.Uses[boundIdentifier]
	}
	if boundObject == nil || boundObject == indexObject ||
		seqLengthBound && !types.Identical(types.Unalias(indexObject.Type()), types.Typ[types.Int]) ||
		!seqLengthBound && !types.Identical(boundObject.Type(), indexObject.Type()) {
		return loopInductionPlan{}, false
	}
	variable, ok := boundObject.(*types.Var)
	if !ok || variable.Pkg() != nil && variable.Pkg().Scope().Lookup(variable.Name()) == variable ||
		loopWritesOrEscapesObject(functionBody, info, boundObject) {
		return loopInductionPlan{}, false
	}
	if new(big.Int).Abs(new(big.Int).Set(step)).Cmp(big.NewInt(1)) != 0 ||
		step.Sign() > 0 && operator != token.LSS || step.Sign() < 0 && operator != token.GTR {
		return loopInductionPlan{}, false
	}
	return induction, true
}

func loopPostStep(post ast.Stmt, info *types.Info) (*big.Int, types.Object, bool) {
	if increment, ok := post.(*ast.IncDecStmt); ok {
		identifier, ok := increment.X.(*ast.Ident)
		if !ok {
			return nil, nil, false
		}
		step := big.NewInt(1)
		if increment.Tok == token.DEC {
			step.Neg(step)
		} else if increment.Tok != token.INC {
			return nil, nil, false
		}
		return step, info.Uses[identifier], true
	}
	assignment, ok := post.(*ast.AssignStmt)
	if !ok || len(assignment.Lhs) != 1 || len(assignment.Rhs) != 1 {
		return nil, nil, false
	}
	identifier, ok := assignment.Lhs[0].(*ast.Ident)
	if !ok {
		return nil, nil, false
	}
	index := info.Uses[identifier]
	if index == nil {
		return nil, nil, false
	}
	value, ok := constantInteger(assignment.Rhs[0], info)
	if !ok {
		return nil, nil, false
	}
	switch assignment.Tok {
	case token.ADD_ASSIGN:
		return value, index, true
	case token.SUB_ASSIGN:
		return new(big.Int).Neg(value), index, true
	case token.ASSIGN:
		expression, ok := assignment.Rhs[0].(*ast.BinaryExpr)
		if !ok {
			return nil, nil, false
		}
		left, leftOK := expression.X.(*ast.Ident)
		right, rightOK := expression.Y.(*ast.Ident)
		switch expression.Op {
		case token.ADD:
			if leftOK && info.Uses[left] == index {
				step, constant := constantInteger(expression.Y, info)
				return step, index, constant
			}
			if rightOK && info.Uses[right] == index {
				step, constant := constantInteger(expression.X, info)
				return step, index, constant
			}
		case token.SUB:
			if leftOK && info.Uses[left] == index {
				step, constant := constantInteger(expression.Y, info)
				return new(big.Int).Neg(step), index, constant
			}
		}
	}
	return nil, nil, false
}

func constantInductionIterations(induction loopInductionPlan) (*big.Int, bool) {
	if induction.start == nil || induction.step == nil || induction.bound == nil || induction.step.Sign() == 0 {
		return nil, false
	}
	iterations := new(big.Int)
	difference := new(big.Int)
	stepMagnitude := new(big.Int).Abs(induction.step)
	ceilDivide := func(numerator *big.Int) *big.Int {
		if numerator.Sign() <= 0 {
			return new(big.Int)
		}
		adjusted := new(big.Int).Add(numerator, new(big.Int).Sub(stepMagnitude, big.NewInt(1)))
		return adjusted.Quo(adjusted, stepMagnitude)
	}
	switch induction.condition {
	case token.LSS:
		difference.Sub(induction.bound, induction.start)
		iterations = ceilDivide(difference)
	case token.LEQ:
		if induction.start.Cmp(induction.bound) <= 0 {
			difference.Sub(induction.bound, induction.start)
			iterations.Quo(difference, stepMagnitude).Add(iterations, big.NewInt(1))
		}
	case token.GTR:
		difference.Sub(induction.start, induction.bound)
		iterations = ceilDivide(difference)
	case token.GEQ:
		if induction.start.Cmp(induction.bound) >= 0 {
			difference.Sub(induction.start, induction.bound)
			iterations.Quo(difference, stepMagnitude).Add(iterations, big.NewInt(1))
		}
	case token.NEQ:
		difference.Sub(induction.bound, induction.start)
		if difference.Sign() == 0 {
			return iterations, true
		}
		if difference.Sign() != induction.step.Sign() {
			return nil, false
		}
		quotient, remainder := new(big.Int), new(big.Int)
		quotient.QuoRem(new(big.Int).Abs(difference), stepMagnitude, remainder)
		if remainder.Sign() != 0 {
			return nil, false
		}
		iterations = quotient
	default:
		return nil, false
	}
	if induction.condition == token.NEQ && iterations.Sign() != 0 {
		// Exact reachability above proves that the post statement lands on the
		// comparison value without wrapping.
		return iterations, true
	}
	final := new(big.Int).Mul(iterations, induction.step)
	final.Add(final, induction.start)
	indexRange := fullRange(induction.indexType)
	if final.Cmp(indexRange.Min) < 0 || final.Cmp(indexRange.Max) > 0 {
		return nil, false
	}
	return iterations, true
}

func isLenSequenceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	if isStringType(typ) {
		return true
	}
	switch types.Unalias(typ).Underlying().(type) {
	case *types.Slice, *types.Array:
		return true
	default:
		return false
	}
}

func sequenceLengthBoundObject(expression ast.Expr, info *types.Info) (types.Object, bool) {
	call, ok := expression.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return nil, false
	}
	builtin, ok := call.Fun.(*ast.Ident)
	if !ok {
		return nil, false
	}
	if _, ok := info.Uses[builtin].(*types.Builtin); !ok || builtin.Name != "len" {
		return nil, false
	}
	argument, ok := call.Args[0].(*ast.Ident)
	if !ok {
		return nil, false
	}
	object := info.Uses[argument]
	variable, ok := object.(*types.Var)
	if !ok || !isLenSequenceType(object.Type()) || variable.Pkg() != nil && variable.Pkg().Scope().Lookup(variable.Name()) == variable {
		return nil, false
	}
	return object, true
}

func lenMinusConstantObject(expr ast.Expr, info *types.Info, functionBody *ast.BlockStmt) (types.Object, bool) {
	if obj, ok := sequenceLengthBoundObject(expr, info); ok && !loopWritesOrEscapesObject(functionBody, info, obj) {
		return obj, true
	}
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin.Op != token.SUB {
		return nil, false
	}
	obj, ok := sequenceLengthBoundObject(bin.X, info)
	if !ok || loopWritesOrEscapesObject(functionBody, info, obj) {
		return nil, false
	}
	k, ok := constantInteger(bin.Y, info)
	if !ok || k.Sign() < 0 {
		return nil, false
	}
	return obj, true
}

func extractIndexComparison(expr ast.Expr, info *types.Info, obj types.Object) (*ast.BinaryExpr, bool) {
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok {
		return nil, false
	}
	if bin.Op == token.LAND {
		if c, ok := extractIndexComparison(bin.X, info, obj); ok {
			return c, true
		}
		return extractIndexComparison(bin.Y, info, obj)
	}
	if x, ok := bin.X.(*ast.Ident); ok && info.Uses[x] == obj {
		return bin, true
	}
	if y, ok := bin.Y.(*ast.Ident); ok && info.Uses[y] == obj {
		return bin, true
	}
	return nil, false
}

func loopHasGoto(body *ast.BlockStmt) bool {
	has := false
	ast.Inspect(body, func(n ast.Node) bool {
		if b, ok := n.(*ast.BranchStmt); ok && b.Tok == token.GOTO {
			has = true
			return false
		}
		return !has
	})
	return has
}

// planConvergingTwoPointerLoop proves Family 3 two-pointer loops of the form:
//
//	for i, j := lo, hi; i < j [&& ...]; i, j = i+a, j-b
//
// where a >= 0, b >= 0, a+b >= 1 and neither i nor j is modified in the body.
func planConvergingTwoPointerLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Body == nil || functionBody == nil || loopHasGoto(loop.Body) {
		return sourceLoopPlan{}, false
	}
	init, ok := loop.Init.(*ast.AssignStmt)
	if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 2 || len(init.Rhs) != 2 {
		return sourceLoopPlan{}, false
	}
	idI, okI := init.Lhs[0].(*ast.Ident)
	idJ, okJ := init.Lhs[1].(*ast.Ident)
	if !okI || !okJ {
		return sourceLoopPlan{}, false
	}
	objI, objJ := info.Defs[idI], info.Defs[idJ]
	if objI == nil || objJ == nil || objI == objJ || !isInteger(objI.Type()) || !types.Identical(objI.Type(), objJ.Type()) {
		return sourceLoopPlan{}, false
	}
	cond, ok := extractIndexComparison(loop.Cond, info, objI)
	if !ok {
		return sourceLoopPlan{}, false
	}
	op := cond.Op
	xIdent, okX := cond.X.(*ast.Ident)
	yIdent, okY := cond.Y.(*ast.Ident)
	if !okX || !okY {
		return sourceLoopPlan{}, false
	}
	if info.Uses[xIdent] == objJ && info.Uses[yIdent] == objI {
		op = reverseComparison(op)
	} else if info.Uses[xIdent] != objI || info.Uses[yIdent] != objJ {
		return sourceLoopPlan{}, false
	}
	if op != token.LSS && op != token.LEQ {
		return sourceLoopPlan{}, false
	}
	post, ok := loop.Post.(*ast.AssignStmt)
	if !ok || post.Tok != token.ASSIGN || len(post.Lhs) != 2 || len(post.Rhs) != 2 {
		return sourceLoopPlan{}, false
	}
	stepOf := func(lhs, rhs ast.Expr, obj types.Object) (*big.Int, bool) {
		id, ok := lhs.(*ast.Ident)
		if !ok || info.Uses[id] != obj {
			return nil, false
		}
		bin, ok := rhs.(*ast.BinaryExpr)
		if !ok || (bin.Op != token.ADD && bin.Op != token.SUB) {
			return nil, false
		}
		if lx, ok := bin.X.(*ast.Ident); ok && info.Uses[lx] == obj {
			if c, ok := constantInteger(bin.Y, info); ok {
				if bin.Op == token.SUB {
					return new(big.Int).Neg(c), true
				}
				return c, true
			}
		}
		if bin.Op == token.ADD {
			if ly, ok := bin.Y.(*ast.Ident); ok && info.Uses[ly] == obj {
				if c, ok := constantInteger(bin.X, info); ok {
					return c, true
				}
			}
		}
		return nil, false
	}
	stepI, okSI := stepOf(post.Lhs[0], post.Rhs[0], objI)
	stepJ, okSJ := stepOf(post.Lhs[1], post.Rhs[1], objJ)
	if !okSI || !okSJ || stepI.Sign() < 0 || stepJ.Sign() > 0 {
		return sourceLoopPlan{}, false
	}
	shrink := new(big.Int).Sub(stepI, stepJ) // stepI + (-stepJ) >= 1
	if shrink.Cmp(big.NewInt(1)) < 0 {
		return sourceLoopPlan{}, false
	}
	if loopWritesOrEscapesObject(loop.Body, info, objI) || loopWritesOrEscapesObject(loop.Body, info, objJ) {
		return sourceLoopPlan{}, false
	}
	return sourceLoopPlan{}, true
}

// planBinarySearchLoop proves Family 3 binary-search halving loops:
//
//	for i < j {
//		h := int(uint(i+j) >> 1)
//		if ... { i = h + 1 } else { j = h }
//	}
func planBinarySearchLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Body == nil || loop.Init != nil || loop.Post != nil || loopHasGoto(loop.Body) {
		return sourceLoopPlan{}, false
	}
	cond, ok := loop.Cond.(*ast.BinaryExpr)
	if !ok {
		return sourceLoopPlan{}, false
	}
	xIdent, okX := cond.X.(*ast.Ident)
	yIdent, okY := cond.Y.(*ast.Ident)
	if !okX || !okY {
		return sourceLoopPlan{}, false
	}
	var objI, objJ types.Object
	switch cond.Op {
	case token.LSS:
		objI, objJ = info.Uses[xIdent], info.Uses[yIdent]
	case token.GTR:
		objI, objJ = info.Uses[yIdent], info.Uses[xIdent]
	default:
		return sourceLoopPlan{}, false
	}
	if objI == nil || objJ == nil || objI == objJ || !isInteger(objI.Type()) || !types.Identical(objI.Type(), objJ.Type()) {
		return sourceLoopPlan{}, false
	}
	if len(loop.Body.List) < 2 {
		return sourceLoopPlan{}, false
	}
	midAssign, ok := loop.Body.List[0].(*ast.AssignStmt)
	if !ok || midAssign.Tok != token.DEFINE || len(midAssign.Lhs) != 1 || len(midAssign.Rhs) != 1 {
		return sourceLoopPlan{}, false
	}
	midIdent, ok := midAssign.Lhs[0].(*ast.Ident)
	if !ok {
		return sourceLoopPlan{}, false
	}
	midObj := info.Defs[midIdent]
	if midObj == nil || !isMidpointExpr(midAssign.Rhs[0], info, objI, objJ) {
		return sourceLoopPlan{}, false
	}
	for _, midStmt := range loop.Body.List[1 : len(loop.Body.List)-1] {
		if stmtAssignsObject(midStmt, info, objI) || stmtAssignsObject(midStmt, info, objJ) ||
			stmtAssignsObject(midStmt, info, midObj) || stmtHasContinue(midStmt) {
			return sourceLoopPlan{}, false
		}
	}
	branch, ok := loop.Body.List[len(loop.Body.List)-1].(*ast.IfStmt)
	if !ok || branch.Body == nil || branch.Else == nil {
		return sourceLoopPlan{}, false
	}
	elseBlock, ok := branch.Else.(*ast.BlockStmt)
	if !ok {
		return sourceLoopPlan{}, false
	}
	isMidPlusOne := func(block *ast.BlockStmt, target types.Object) bool {
		if len(block.List) != 1 {
			return false
		}
		as, ok := block.List[0].(*ast.AssignStmt)
		if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			return false
		}
		lhs, ok := as.Lhs[0].(*ast.Ident)
		if !ok || info.Uses[lhs] != target {
			return false
		}
		bin, ok := as.Rhs[0].(*ast.BinaryExpr)
		if !ok || bin.Op != token.ADD {
			return false
		}
		mx, okX := bin.X.(*ast.Ident)
		if okX && info.Uses[mx] == midObj {
			if c, ok := constantInteger(bin.Y, info); ok && c.Sign() >= 1 {
				return true
			}
		}
		return false
	}
	isMidAssign := func(block *ast.BlockStmt, target types.Object) bool {
		if len(block.List) != 1 {
			return false
		}
		as, ok := block.List[0].(*ast.AssignStmt)
		if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			return false
		}
		lhs, ok := as.Lhs[0].(*ast.Ident)
		rhs, okR := as.Rhs[0].(*ast.Ident)
		return ok && okR && info.Uses[lhs] == target && info.Uses[rhs] == midObj
	}
	if (isMidPlusOne(branch.Body, objI) && isMidAssign(elseBlock, objJ)) ||
		(isMidAssign(branch.Body, objJ) && isMidPlusOne(elseBlock, objI)) {
		return sourceLoopPlan{maximumIterations: 65, hasStaticMaximum: true}, true
	}
	return sourceLoopPlan{}, false
}

func stmtAssignsObject(stmt ast.Stmt, info *types.Info, target types.Object) bool {
	if stmt == nil || info == nil || target == nil {
		return false
	}
	assigned := false
	ast.Inspect(stmt, func(n ast.Node) bool {
		if assigned {
			return false
		}
		switch s := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range s.Lhs {
				if id, ok := unparen(lhs).(*ast.Ident); ok && info.Uses[id] == target {
					assigned = true
					return false
				}
			}
		case *ast.IncDecStmt:
			if id, ok := unparen(s.X).(*ast.Ident); ok && info.Uses[id] == target {
				assigned = true
				return false
			}
		}
		return true
	})
	return assigned
}

func stmtHasContinue(stmt ast.Stmt) bool {
	if stmt == nil {
		return false
	}
	found := false
	ast.Inspect(stmt, func(n ast.Node) bool {
		if found {
			return false
		}
		switch s := n.(type) {
		case *ast.ForStmt, *ast.RangeStmt:
			return false
		case *ast.BranchStmt:
			if s.Tok == token.CONTINUE {
				found = true
				return false
			}
		}
		return true
	})
	return found
}

func isMidpointExpr(expr ast.Expr, info *types.Info, objI, objJ types.Object) bool {
	unwrap := func(e ast.Expr) ast.Expr {
		for {
			if p, ok := e.(*ast.ParenExpr); ok {
				e = p.X
				continue
			}
			if call, ok := e.(*ast.CallExpr); ok && len(call.Args) == 1 {
				e = call.Args[0]
				continue
			}
			return e
		}
	}
	expr = unwrap(expr)
	// Form A: i + (j-i)>>1
	if add, ok := expr.(*ast.BinaryExpr); ok && add.Op == token.ADD {
		if lx, okX := unwrap(add.X).(*ast.Ident); okX && info.Uses[lx] == objI {
			if shr, okS := unwrap(add.Y).(*ast.BinaryExpr); okS && shr.Op == token.SHR {
				if shift, okC := constantInteger(shr.Y, info); okC && shift.Cmp(big.NewInt(1)) == 0 {
					if sub, okSub := unwrap(shr.X).(*ast.BinaryExpr); okSub && sub.Op == token.SUB {
						sj, okJ := unwrap(sub.X).(*ast.Ident)
						si, okI := unwrap(sub.Y).(*ast.Ident)
						if okJ && okI && info.Uses[sj] == objJ && info.Uses[si] == objI {
							return true
						}
					}
				}
			}
		}
	}
	// Form B: int(uint(i+j) >> 1)
	bin, ok := expr.(*ast.BinaryExpr)
	if !ok || bin.Op != token.SHR {
		return false
	}
	shift, ok := constantInteger(bin.Y, info)
	if !ok || shift.Cmp(big.NewInt(1)) != 0 {
		return false
	}
	add, ok := unwrap(bin.X).(*ast.BinaryExpr)
	if !ok || add.Op != token.ADD {
		return false
	}
	lx, okX := add.X.(*ast.Ident)
	ly, okY := add.Y.(*ast.Ident)
	if !okX || !okY {
		return false
	}
	return (info.Uses[lx] == objI && info.Uses[ly] == objJ) ||
		(info.Uses[lx] == objJ && info.Uses[ly] == objI)
}

// planHalvingLoop proves Family 4 monotonic division/right-shift loops:
//
//	for u >= c { ...; u /= base }  or  for u >= c { ...; u >>= k }
//
// where c >= 1 (or u > 0 / u != 0 for unsigned u), base >= 2, k >= 1.
func planHalvingLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Body == nil || loopHasGoto(loop.Body) {
		return sourceLoopPlan{}, false
	}
	cond, ok := loop.Cond.(*ast.BinaryExpr)
	if !ok {
		return sourceLoopPlan{}, false
	}
	varIdent, ok := cond.X.(*ast.Ident)
	boundExpr := cond.Y
	op := cond.Op
	if !ok {
		varIdent, ok = cond.Y.(*ast.Ident)
		if !ok {
			return sourceLoopPlan{}, false
		}
		boundExpr = cond.X
		op = reverseComparison(op)
	}
	obj := info.Uses[varIdent]
	if obj == nil || !isInteger(obj.Type()) {
		return sourceLoopPlan{}, false
	}
	bound, constBound := constantInteger(boundExpr, info)
	unsigned := !isSigned(obj.Type())
	positiveGuard := false
	if constBound {
		switch op {
		case token.GEQ:
			positiveGuard = bound.Sign() >= 1
		case token.GTR:
			positiveGuard = bound.Sign() >= 0
		case token.NEQ:
			positiveGuard = unsigned && bound.Sign() == 0
		}
	} else if unsigned && op == token.GEQ {
		positiveGuard = true
	}
	if !positiveGuard {
		return sourceLoopPlan{}, false
	}

	var boundObj types.Object
	if bIdent, ok := boundExpr.(*ast.Ident); ok {
		boundObj = info.Uses[bIdent]
	}
	// Track single-assignment quotient locals `q := u / b` inside loop.Body.
	quotientLocals := make(map[types.Object]bool)
	for _, st := range loop.Body.List {
		as, ok := st.(*ast.AssignStmt)
		if !ok || as.Tok != token.DEFINE || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			continue
		}
		qIdent, ok := as.Lhs[0].(*ast.Ident)
		bin, okB := as.Rhs[0].(*ast.BinaryExpr)
		if !ok || !okB || bin.Op != token.QUO {
			continue
		}
		lx, okX := bin.X.(*ast.Ident)
		if !okX || info.Uses[lx] != obj {
			continue
		}
		if c, okC := constantInteger(bin.Y, info); okC && c.Cmp(big.NewInt(2)) >= 0 {
			quotientLocals[info.Defs[qIdent]] = true
		} else if ly, okY := bin.Y.(*ast.Ident); okY && boundObj != nil && info.Uses[ly] == boundObj {
			quotientLocals[info.Defs[qIdent]] = true
		}
	}

	isShrinkStmt := func(stmt ast.Stmt) bool {
		as, ok := stmt.(*ast.AssignStmt)
		if !ok || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			return false
		}
		lhs, ok := as.Lhs[0].(*ast.Ident)
		if !ok || info.Uses[lhs] != obj {
			return false
		}
		switch as.Tok {
		case token.SUB_ASSIGN:
			if c, ok := constantInteger(as.Rhs[0], info); ok && c.Sign() >= 1 && constBound {
				if (op == token.GEQ && bound.Cmp(c) >= 0) || (op == token.GTR && bound.Cmp(new(big.Int).Sub(c, big.NewInt(1))) >= 0) {
					return true
				}
			}
			return false
		case token.SHR_ASSIGN:
			if c, ok := constantInteger(as.Rhs[0], info); ok {
				return c.Sign() >= 1
			}
			if shIdent, ok := as.Rhs[0].(*ast.Ident); ok {
				shObj := info.Uses[shIdent]
				return shObj != nil && shObj != obj && !boundMutatedOrAddressed(loop.Body, functionBody, info, shObj)
			}
			return false
		case token.QUO_ASSIGN:
			if c, ok := constantInteger(as.Rhs[0], info); ok {
				return c.Cmp(big.NewInt(2)) >= 0
			}
			if dIdent, ok := as.Rhs[0].(*ast.Ident); ok && boundObj != nil && info.Uses[dIdent] == boundObj {
				return true
			}
			return false
		case token.ASSIGN:
			if qIdent, ok := as.Rhs[0].(*ast.Ident); ok && quotientLocals[info.Uses[qIdent]] {
				return true
			}
			bin, ok := as.Rhs[0].(*ast.BinaryExpr)
			if !ok {
				return false
			}
			lx, ok := bin.X.(*ast.Ident)
			if !ok || info.Uses[lx] != obj {
				return false
			}
			if c, ok := constantInteger(bin.Y, info); ok {
				return (bin.Op == token.SHR && c.Sign() >= 1) || (bin.Op == token.QUO && c.Cmp(big.NewInt(2)) >= 0)
			}
			if ly, ok := bin.Y.(*ast.Ident); ok && bin.Op == token.QUO && boundObj != nil && info.Uses[ly] == boundObj {
				return true
			}
			return false
		}
		return false
	}

	if loop.Post != nil {
		if isShrinkStmt(loop.Post) && !loopWritesOrEscapesObject(loop.Body, info, obj) {
			return sourceLoopPlan{maximumIterations: 64, hasStaticMaximum: true}, true
		}
		return sourceLoopPlan{}, false
	}
	if len(loop.Body.List) == 0 {
		return sourceLoopPlan{}, false
	}
	// Check if an unconditional top-level statement in loop.Body shrinks obj
	// with no other writes to obj and no continue before it.
	shrinkIdx := -1
	for i, st := range loop.Body.List {
		if isShrinkStmt(st) {
			if shrinkIdx >= 0 {
				return sourceLoopPlan{}, false
			}
			shrinkIdx = i
		}
	}
	if shrinkIdx < 0 {
		return sourceLoopPlan{}, false
	}
	for i, st := range loop.Body.List {
		if i == shrinkIdx {
			continue
		}
		if loopWritesOrEscapesObject(&ast.BlockStmt{List: []ast.Stmt{st}}, info, obj) {
			return sourceLoopPlan{}, false
		}
		if i < shrinkIdx {
			hasContinue := false
			ast.Inspect(st, func(n ast.Node) bool {
				if b, ok := n.(*ast.BranchStmt); ok && b.Tok == token.CONTINUE {
					hasContinue = true
					return false
				}
				return !hasContinue
			})
			if hasContinue {
				return sourceLoopPlan{}, false
			}
		}
	}
	return sourceLoopPlan{maximumIterations: 64, hasStaticMaximum: true}, true
}

// planShrinkingSliceLoop proves termination of loops guarded by len(s) > c or
// len(s) >= c where every non-exiting path strictly slices s = s[k:] (k >= 1).
func isEmptyStringLiteral(expr ast.Expr, info *types.Info) bool {
	if expr == nil || info == nil {
		return false
	}
	if tv, ok := info.Types[unparen(expr)]; ok && tv.Value != nil && tv.Value.Kind() == constant.String {
		return constant.StringVal(tv.Value) == ""
	}
	return false
}

func planShrinkingSliceLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Body == nil || loop.Post != nil || loopHasGoto(loop.Body) {
		return sourceLoopPlan{}, false
	}
	var seqObj types.Object
	var findLenGuard func(expr ast.Expr) bool
	findLenGuard = func(expr ast.Expr) bool {
		bin, ok := unparen(expr).(*ast.BinaryExpr)
		if !ok {
			return false
		}
		if bin.Op == token.LAND {
			return findLenGuard(bin.X) || findLenGuard(bin.Y)
		}
		if bin.Op == token.NEQ {
			if id, ok := unparen(bin.X).(*ast.Ident); ok && isEmptyStringLiteral(bin.Y, info) {
				if obj := info.Uses[id]; obj != nil && isStringType(obj.Type()) {
					seqObj = obj
					return true
				}
			}
			if id, ok := unparen(bin.Y).(*ast.Ident); ok && isEmptyStringLiteral(bin.X, info) {
				if obj := info.Uses[id]; obj != nil && isStringType(obj.Type()) {
					seqObj = obj
					return true
				}
			}
		}
		lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
		obj, ok := sequenceLengthBoundObject(lhs, info)
		if !ok {
			obj, ok = sequenceLengthBoundObject(rhs, info)
			if !ok {
				return false
			}
			rhs = lhs
			op = reverseComparison(op)
		}
		c, ok := constantInteger(rhs, info)
		if !ok {
			return false
		}
		if (op == token.GTR && c.Sign() >= 0) || (op == token.GEQ && c.Sign() >= 1) || (op == token.NEQ && c.Sign() == 0) {
			seqObj = obj
			return true
		}
		return false
	}
	if !findLenGuard(loop.Cond) || seqObj == nil {
		return sourceLoopPlan{}, false
	}
	if loop.Init != nil && !stmtOnlyInitsObject(loop.Init, info, seqObj) {
		return sourceLoopPlan{}, false
	}
	if objectEscapesOrGo(functionBody, info, seqObj) {
		return sourceLoopPlan{}, false
	}
	isShrinkSliceRHS := func(rhs ast.Expr) bool {
		sl, ok := unparen(rhs).(*ast.SliceExpr)
		if !ok {
			return false
		}
		base, ok := unparen(sl.X).(*ast.Ident)
		if !ok || info.Uses[base] != seqObj {
			return false
		}
		// Left-shrink: s = s[low:] or s = s[low:hi] (low >= 1 or positive integer step).
		if sl.Low != nil {
			if low, ok := constantInteger(sl.Low, info); ok && low.Sign() >= 1 {
				return true
			}
			if bin, ok := unparen(sl.Low).(*ast.BinaryExpr); ok && bin.Op == token.ADD {
				if c, okC := constantInteger(bin.Y, info); okC && c.Sign() >= 1 {
					return true
				}
				if c, okC := constantInteger(bin.X, info); okC && c.Sign() >= 1 {
					return true
				}
			}
			if id, ok := unparen(sl.Low).(*ast.Ident); ok {
				if obj := info.Uses[id]; obj != nil && isInteger(obj.Type()) {
					return true
				}
			}
		}
		// Right-shrink: s = s[:len(s)-k] or s = s[0:len(s)-k] or s = s[:len(s)-w].
		lowIsZeroOrNil := sl.Low == nil
		if !lowIsZeroOrNil {
			if c, ok := constantInteger(sl.Low, info); ok && c.Sign() == 0 {
				lowIsZeroOrNil = true
			}
		}
		if lowIsZeroOrNil && sl.High != nil {
			if bin, ok := unparen(sl.High).(*ast.BinaryExpr); ok && bin.Op == token.SUB {
				if lenObj, ok := sequenceLengthBoundObject(bin.X, info); ok && lenObj == seqObj {
					if c, okC := constantInteger(bin.Y, info); okC && c.Sign() >= 1 {
						return true
					}
					if id, okID := unparen(bin.Y).(*ast.Ident); okID {
						if obj := info.Uses[id]; obj != nil && isInteger(obj.Type()) {
							return true
						}
					}
				}
			}
		}
		return false
	}
	isShrinkAssign := func(stmt ast.Stmt) bool {
		as, ok := stmt.(*ast.AssignStmt)
		if !ok || as.Tok != token.ASSIGN {
			return false
		}
		if len(as.Lhs) == len(as.Rhs) {
			for i, lhsExpr := range as.Lhs {
				lhs, ok := unparen(lhsExpr).(*ast.Ident)
				if ok && info.Uses[lhs] == seqObj && isShrinkSliceRHS(as.Rhs[i]) {
					return true
				}
			}
		}
		// Multi-return scanner/cutter call: `..., s, ... = fn(s, ...)`.
		if len(as.Lhs) >= 2 && len(as.Rhs) == 1 {
			if call, ok := unparen(as.Rhs[0]).(*ast.CallExpr); ok && callTakesSequenceArg(call, seqObj, info) {
				for _, lhsExpr := range as.Lhs {
					if lhs, ok := unparen(lhsExpr).(*ast.Ident); ok && info.Uses[lhs] == seqObj {
						return true
					}
				}
			}
		}
		return false
	}
	var blockAlwaysShrinksOrExits func(stmts []ast.Stmt) bool
	blockAlwaysShrinksOrExits = func(stmts []ast.Stmt) bool {
		shrunk := false
		for _, st := range stmts {
			if isShrinkAssign(st) {
				shrunk = true
				continue
			}
			switch s := st.(type) {
			case *ast.ReturnStmt:
				return true
			case *ast.BranchStmt:
				if s.Tok == token.BREAK {
					return true
				}
				if s.Tok == token.CONTINUE {
					return shrunk
				}
			case *ast.IfStmt:
				if shrunk {
					continue
				}
				if s.Else != nil {
					switch eb := s.Else.(type) {
					case *ast.BlockStmt:
						if blockAlwaysShrinksOrExits(s.Body.List) && blockAlwaysShrinksOrExits(eb.List) {
							return true
						}
					case *ast.IfStmt:
						if blockAlwaysShrinksOrExits(s.Body.List) && blockAlwaysShrinksOrExits([]ast.Stmt{eb}) {
							return true
						}
					}
				}
			case *ast.SwitchStmt:
				if shrunk || s.Body == nil {
					continue
				}
				hasDefault := false
				allOK := true
				for _, c := range s.Body.List {
					cc, ok := c.(*ast.CaseClause)
					if !ok {
						allOK = false
						break
					}
					if cc.List == nil {
						hasDefault = true
					}
					if !blockAlwaysShrinksOrExits(cc.Body) {
						allOK = false
						break
					}
				}
				if hasDefault && allOK {
					return true
				}
			}
		}
		return shrunk
	}
	if blockAlwaysShrinksOrExits(loop.Body.List) {
		return sourceLoopPlan{}, true
	}
	return sourceLoopPlan{}, false
}

// boundMutatedOrAddressed reports whether obj is mutated or address-taken in lb,
// or address-taken, captured-and-mutated in a closure, or exposed to a goroutine in fb.
func boundMutatedOrAddressed(lb, fb *ast.BlockStmt, info *types.Info, obj types.Object) bool {
	if obj == nil || info == nil {
		return true
	}
	if lb != nil && loopWritesOrEscapesObject(lb, info, obj) {
		return true
	}
	if fb != nil && objectEscapesOrGo(fb, info, obj) {
		return true
	}
	return false
}

// loopWritesObjectOnContinuingPath reports whether obj is written or address-taken
// on any path that can continue to the next iteration of lb. A write immediately
// followed by return, break, or an outer labeled continue exits lb and cannot
// mutate the bound for subsequent iterations.
func loopWritesObjectOnContinuingPath(lb *ast.BlockStmt, info *types.Info, obj types.Object) bool {
	if lb == nil || info == nil || obj == nil {
		return false
	}
	innerLabels := make(map[string]bool)
	ast.Inspect(lb, func(n ast.Node) bool {
		if l, ok := n.(*ast.LabeledStmt); ok && l.Label != nil {
			innerLabels[l.Label.Name] = true
		}
		return true
	})
	exitsLoop := func(st ast.Stmt) bool {
		switch x := st.(type) {
		case *ast.ReturnStmt:
			return true
		case *ast.BranchStmt:
			if x.Tok == token.BREAK {
				return true
			}
			if x.Tok == token.CONTINUE && x.Label != nil && !innerLabels[x.Label.Name] {
				return true
			}
		}
		return false
	}
	var walk func(stmts []ast.Stmt) bool
	walk = func(stmts []ast.Stmt) bool {
		for i, st := range stmts {
			// If this statement is followed in the same block by an unconditional
			// exit out of lb without any inner continue in between, writes here
			// cannot reach the next iteration of lb.
			if i+1 < len(stmts) && exitsLoop(stmts[i+1]) && !stmtHasContinue(st) {
				continue
			}
			switch x := st.(type) {
			case *ast.IfStmt:
				if x.Init != nil && loopWritesOrEscapesObject(&ast.BlockStmt{List: []ast.Stmt{x.Init}}, info, obj) {
					return true
				}
				if x.Body != nil && walk(x.Body.List) {
					return true
				}
				switch eb := x.Else.(type) {
				case *ast.BlockStmt:
					if walk(eb.List) {
						return true
					}
				case *ast.IfStmt:
					if walk([]ast.Stmt{eb}) {
						return true
					}
				}
			case *ast.BlockStmt:
				if walk(x.List) {
					return true
				}
			default:
				if loopWritesOrEscapesObject(&ast.BlockStmt{List: []ast.Stmt{st}}, info, obj) {
					return true
				}
			}
		}
		return false
	}
	return walk(lb.List)
}

func objectEscapesOrGo(b *ast.BlockStmt, info *types.Info, obj types.Object) bool {
	if b == nil || info == nil || obj == nil {
		return false
	}
	escaped := false
	ast.Inspect(b, func(n ast.Node) bool {
		if n == nil || escaped {
			return false
		}
		switch s := n.(type) {
		case *ast.UnaryExpr:
			if s.Op == token.AND {
				if id, ok := unparen(s.X).(*ast.Ident); ok && info.Uses[id] == obj {
					escaped = true
					return false
				}
			}
		case *ast.GoStmt:
			escaped = true
			return false
		case *ast.FuncLit:
			if s.Body != nil && loopWritesOrEscapesObject(s.Body, info, obj) {
				escaped = true
				return false
			}
		}
		return true
	})
	return escaped
}

func stmtOnlyInitsObject(st ast.Stmt, info *types.Info, obj types.Object) bool {
	as, ok := st.(*ast.AssignStmt)
	if !ok || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return false
	}
	id, ok := unparen(as.Lhs[0]).(*ast.Ident)
	if !ok {
		return false
	}
	o := info.Defs[id]
	if o == nil {
		o = info.Uses[id]
	}
	return o == obj
}

func callTakesSequenceArg(call *ast.CallExpr, seq types.Object, info *types.Info) bool {
	for _, arg := range call.Args {
		a := unparen(arg)
		if id, ok := a.(*ast.Ident); ok && info.Uses[id] == seq {
			return true
		}
		if sl, ok := a.(*ast.SliceExpr); ok {
			if id, ok := unparen(sl.X).(*ast.Ident); ok && info.Uses[id] == seq {
				return true
			}
		}
	}
	return false
}

func exprUsesObj(e ast.Expr, info *types.Info, obj types.Object) bool {
	id, ok := unparen(e).(*ast.Ident)
	return ok && info.Uses[id] == obj
}

func exprIsBuiltinCall(e ast.Expr, info *types.Info, name string) (*ast.CallExpr, bool) {
	c, ok := unparen(e).(*ast.CallExpr)
	if !ok {
		return nil, false
	}
	id, ok := unparen(c.Fun).(*ast.Ident)
	if !ok || id.Name != name {
		return nil, false
	}
	if _, ok := info.Uses[id].(*types.Builtin); !ok {
		return nil, false
	}
	return c, true
}

func blockAlwaysExitsFunc(b *ast.BlockStmt) bool {
	if b == nil || len(b.List) == 0 {
		return false
	}
	switch last := b.List[len(b.List)-1].(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.ExprStmt:
		if c, ok := unparen(last.X).(*ast.CallExpr); ok {
			if id, ok := unparen(c.Fun).(*ast.Ident); ok && id.Name == "panic" {
				return true
			}
		}
	}
	return false
}

func blockAlwaysExitsLoop(b *ast.BlockStmt) bool {
	if b == nil || len(b.List) == 0 {
		return false
	}
	switch last := b.List[len(b.List)-1].(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.BranchStmt:
		return last.Tok == token.BREAK
	}
	return false
}

func condImpliesSeqEmpty(e ast.Expr, info *types.Info, seq types.Object) bool {
	bin, ok := unparen(e).(*ast.BinaryExpr)
	if !ok {
		return false
	}
	if bin.Op == token.LOR {
		return condImpliesSeqEmpty(bin.X, info, seq) || condImpliesSeqEmpty(bin.Y, info, seq)
	}
	if bin.Op == token.EQL {
		if exprUsesObj(bin.X, info, seq) && isEmptyStringLiteral(bin.Y, info) {
			return true
		}
		if exprUsesObj(bin.Y, info, seq) && isEmptyStringLiteral(bin.X, info) {
			return true
		}
	}
	lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
	obj, ok := sequenceLengthBoundObject(lhs, info)
	if !ok {
		obj, ok = sequenceLengthBoundObject(rhs, info)
		if !ok {
			return false
		}
		rhs = lhs
		op = reverseComparison(op)
	}
	if obj != seq {
		return false
	}
	c, ok := constantInteger(rhs, info)
	if !ok {
		return false
	}
	return (op == token.EQL && c.Sign() == 0) || (op == token.LEQ && c.Sign() <= 0) || (op == token.LSS && c.Cmp(big.NewInt(1)) <= 0)
}

func condImpliesSeqNonEmpty(e ast.Expr, info *types.Info, seq types.Object) bool {
	bin, ok := unparen(e).(*ast.BinaryExpr)
	if !ok {
		return false
	}
	if bin.Op == token.LAND {
		return condImpliesSeqNonEmpty(bin.X, info, seq) || condImpliesSeqNonEmpty(bin.Y, info, seq)
	}
	if bin.Op == token.NEQ {
		if exprUsesObj(bin.X, info, seq) && isEmptyStringLiteral(bin.Y, info) {
			return true
		}
		if exprUsesObj(bin.Y, info, seq) && isEmptyStringLiteral(bin.X, info) {
			return true
		}
	}
	lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
	obj, ok := sequenceLengthBoundObject(lhs, info)
	if !ok {
		obj, ok = sequenceLengthBoundObject(rhs, info)
		if !ok {
			return false
		}
		rhs = lhs
		op = reverseComparison(op)
	}
	if obj != seq {
		return false
	}
	c, ok := constantInteger(rhs, info)
	if !ok {
		return false
	}
	return (op == token.GTR && c.Sign() >= 0) || (op == token.GEQ && c.Sign() >= 1) || (op == token.NEQ && c.Sign() == 0)
}

func condImpliesVarNonPositive(e ast.Expr, info *types.Info, v types.Object) bool {
	bin, ok := unparen(e).(*ast.BinaryExpr)
	if !ok {
		return false
	}
	if bin.Op == token.LOR {
		return condImpliesVarNonPositive(bin.X, info, v) || condImpliesVarNonPositive(bin.Y, info, v)
	}
	lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
	if !exprUsesObj(lhs, info, v) {
		if !exprUsesObj(rhs, info, v) {
			return false
		}
		rhs = lhs
		op = reverseComparison(op)
	}
	c, ok := constantInteger(rhs, info)
	if !ok {
		return false
	}
	return (op == token.EQL && c.Sign() == 0) || (op == token.LEQ && c.Sign() <= 0) || (op == token.LSS && c.Cmp(big.NewInt(1)) <= 0)
}

func condImpliesVarPositive(e ast.Expr, info *types.Info, v types.Object) bool {
	bin, ok := unparen(e).(*ast.BinaryExpr)
	if !ok {
		return false
	}
	if bin.Op == token.LAND {
		return condImpliesVarPositive(bin.X, info, v) || condImpliesVarPositive(bin.Y, info, v)
	}
	lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
	if !exprUsesObj(lhs, info, v) {
		if !exprUsesObj(rhs, info, v) {
			return false
		}
		rhs = lhs
		op = reverseComparison(op)
	}
	c, ok := constantInteger(rhs, info)
	if !ok {
		return false
	}
	return (op == token.GTR && c.Sign() >= 0) || (op == token.GEQ && c.Sign() >= 1)
}

func stmtContainsNode(root, target ast.Node) bool {
	if root == nil || target == nil {
		return false
	}
	found := false
	ast.Inspect(root, func(n ast.Node) bool {
		if found {
			return false
		}
		if n == target {
			found = true
			return false
		}
		return true
	})
	return found
}

// hasDominatingNonEmptyGuard reports whether fb proves len(seq) > 0 on every
// control-flow path reaching l.
func hasDominatingNonEmptyGuard(l *ast.ForStmt, fb *ast.BlockStmt, info *types.Info, seq types.Object) bool {
	if l == nil || fb == nil || info == nil || seq == nil {
		return false
	}
	var walk func(stmts []ast.Stmt) (found, proven bool)
	walk = func(stmts []ast.Stmt) (bool, bool) {
		guarded := false
		for _, st := range stmts {
			if st == l {
				return true, guarded
			}
			if stmtContainsNode(st, l) {
				switch s := st.(type) {
				case *ast.IfStmt:
					if stmtContainsNode(s.Body, l) {
						_, p := walk(s.Body.List)
						return true, guarded || p || condImpliesSeqNonEmpty(s.Cond, info, seq)
					}
					if s.Else != nil && stmtContainsNode(s.Else, l) {
						switch eb := s.Else.(type) {
						case *ast.BlockStmt:
							_, p := walk(eb.List)
							return true, guarded || p || condImpliesSeqEmpty(s.Cond, info, seq)
						case *ast.IfStmt:
							_, p := walk([]ast.Stmt{eb})
							return true, guarded || p || condImpliesSeqEmpty(s.Cond, info, seq)
						}
					}
				case *ast.BlockStmt:
					_, p := walk(s.List)
					return true, guarded || p
				case *ast.ForStmt:
					if s.Body != nil {
						_, p := walk(s.Body.List)
						return true, guarded || p
					}
				case *ast.RangeStmt:
					if s.Body != nil {
						_, p := walk(s.Body.List)
						return true, guarded || p
					}
				case *ast.SwitchStmt:
					if s.Body != nil {
						for _, cl := range s.Body.List {
							if cc, ok := cl.(*ast.CaseClause); ok && stmtContainsNode(cc, l) {
								_, p := walk(cc.Body)
								return true, guarded || p
							}
						}
					}
				}
				return true, guarded
			}
			switch s := st.(type) {
			case *ast.IfStmt:
				if s.Else == nil && blockAlwaysExitsFunc(s.Body) && condImpliesSeqEmpty(s.Cond, info, seq) {
					guarded = true
				}
			case *ast.SwitchStmt:
				if s.Body == nil {
					break
				}
				tagIsLen := s.Tag != nil && func() bool {
					o, ok := sequenceLengthBoundObject(s.Tag, info)
					return ok && o == seq
				}()
				for _, cl := range s.Body.List {
					cc, ok := cl.(*ast.CaseClause)
					if !ok || !blockAlwaysExitsFunc(&ast.BlockStmt{List: cc.Body}) {
						continue
					}
					for _, ce := range cc.List {
						if tagIsLen {
							if c, ok := constantInteger(ce, info); ok && c.Sign() == 0 {
								guarded = true
							}
						} else if condImpliesSeqEmpty(ce, info, seq) {
							guarded = true
						}
					}
				}
			}
		}
		return false, false
	}
	found, proven := walk(fb.List)
	return found && proven
}

// hasDominatingPositiveInitOrGuard reports whether integer variable v is proven
// >= 1 before l executes (via positive constant/copy/non-empty-len init or a
// dominating guard).
func hasDominatingPositiveInitOrGuard(l *ast.ForStmt, fb *ast.BlockStmt, info *types.Info, v types.Object, allowCopy bool) bool {
	if l == nil || info == nil || v == nil {
		return false
	}
	isPositiveRHS := func(rhs ast.Expr) bool {
		if c, ok := constantInteger(rhs, info); ok && c.Sign() >= 1 {
			return true
		}
		if seqObj, ok := sequenceLengthBoundObject(rhs, info); ok && hasDominatingNonEmptyGuard(l, fb, info, seqObj) {
			return true
		}
		if allowCopy {
			if _, ok := exprIsBuiltinCall(rhs, info, "copy"); ok {
				return true
			}
		}
		return false
	}
	if l.Init != nil {
		if as, ok := l.Init.(*ast.AssignStmt); ok && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
			if id, ok := unparen(as.Lhs[0]).(*ast.Ident); ok && (info.Defs[id] == v || info.Uses[id] == v) {
				if isPositiveRHS(as.Rhs[0]) {
					return true
				}
			}
		}
	}
	if fb == nil {
		return false
	}
	var walk func(stmts []ast.Stmt) (found, proven bool)
	walk = func(stmts []ast.Stmt) (bool, bool) {
		ok := false
		for _, st := range stmts {
			if st == l {
				return true, ok
			}
			if stmtContainsNode(st, l) {
				switch s := st.(type) {
				case *ast.IfStmt:
					if stmtContainsNode(s.Body, l) {
						_, p := walk(s.Body.List)
						return true, ok || p || condImpliesVarPositive(s.Cond, info, v)
					}
					if s.Else != nil && stmtContainsNode(s.Else, l) {
						switch eb := s.Else.(type) {
						case *ast.BlockStmt:
							_, p := walk(eb.List)
							return true, ok || p || condImpliesVarNonPositive(s.Cond, info, v)
						case *ast.IfStmt:
							_, p := walk([]ast.Stmt{eb})
							return true, ok || p || condImpliesVarNonPositive(s.Cond, info, v)
						}
					}
				case *ast.BlockStmt:
					_, p := walk(s.List)
					return true, ok || p
				case *ast.ForStmt:
					if s.Body != nil {
						_, p := walk(s.Body.List)
						return true, ok || p
					}
				case *ast.RangeStmt:
					if s.Body != nil {
						_, p := walk(s.Body.List)
						return true, ok || p
					}
				case *ast.SwitchStmt:
					if s.Body != nil {
						for _, cl := range s.Body.List {
							if cc, okC := cl.(*ast.CaseClause); okC && stmtContainsNode(cc, l) {
								_, p := walk(cc.Body)
								return true, ok || p
							}
						}
					}
				case *ast.ReturnStmt:
					for _, res := range s.Results {
						if fl, okF := unparen(res).(*ast.FuncLit); okF && fl.Body != nil && stmtContainsNode(fl.Body, l) {
							_, p := walk(fl.Body.List)
							return true, ok || p
						}
					}
				}
				return true, ok
			}
			switch s := st.(type) {
			case *ast.AssignStmt:
				if len(s.Lhs) == len(s.Rhs) {
					for i, lhs := range s.Lhs {
						if id, okID := unparen(lhs).(*ast.Ident); okID && (info.Defs[id] == v || info.Uses[id] == v) {
							ok = isPositiveRHS(s.Rhs[i])
						}
					}
				}
			case *ast.IfStmt:
				if s.Else == nil && blockAlwaysExitsFunc(s.Body) && condImpliesVarNonPositive(s.Cond, info, v) {
					ok = true
				}
			}
		}
		return false, false
	}
	found, proven := walk(fb.List)
	return found && proven
}

func isNegativeIndexGuard(e ast.Expr, info *types.Info) (types.Object, bool) {
	bin, ok := unparen(e).(*ast.BinaryExpr)
	if !ok {
		return nil, false
	}
	lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
	id, ok := lhs.(*ast.Ident)
	if !ok {
		id, ok = rhs.(*ast.Ident)
		if !ok {
			return nil, false
		}
		rhs = lhs
		op = reverseComparison(op)
	}
	obj := info.Uses[id]
	if obj == nil || !isInteger(obj.Type()) {
		return nil, false
	}
	c, ok := constantInteger(rhs, info)
	if !ok {
		return nil, false
	}
	if (op == token.LSS && c.Sign() == 0) || (op == token.EQL && c.Cmp(big.NewInt(-1)) == 0) || (op == token.LEQ && c.Cmp(big.NewInt(-1)) == 0) {
		return obj, true
	}
	return nil, false
}

func isNonNegativeIndexGuard(e ast.Expr, info *types.Info) (types.Object, bool) {
	bin, ok := unparen(e).(*ast.BinaryExpr)
	if !ok {
		return nil, false
	}
	lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
	id, ok := lhs.(*ast.Ident)
	if !ok {
		id, ok = rhs.(*ast.Ident)
		if !ok {
			return nil, false
		}
		rhs = lhs
		op = reverseComparison(op)
	}
	obj := info.Uses[id]
	if obj == nil || !isInteger(obj.Type()) {
		return nil, false
	}
	c, ok := constantInteger(rhs, info)
	if !ok {
		return nil, false
	}
	if (op == token.GEQ && c.Sign() == 0) || (op == token.GTR && c.Cmp(big.NewInt(-1)) == 0) || (op == token.NEQ && c.Cmp(big.NewInt(-1)) == 0) {
		return obj, true
	}
	return nil, false
}

// planFindAndShrinkLoop proves termination of find-and-shrink loops:
//   - Headerless `for { i := Index*(s, sep); if i < 0 { break }; ... s = s[i+step:] }`
//     where `step` is a positive constant, `len(sep)` with a dominating non-empty guard,
//     or a positive local.
//   - Combined counter + shrink loops (`for i < n { m := Index(s, sep); if m < 0 { break }; ... s = s[m+k:]; i++ }`).
func planFindAndShrinkLoop(l *ast.ForStmt, info *types.Info, fb *ast.BlockStmt) (sourceLoopPlan, bool) {
	if l == nil || info == nil || l.Body == nil || loopHasGoto(l.Body) {
		return sourceLoopPlan{}, false
	}
	isPositiveStep := func(e ast.Expr) bool {
		if c, ok := constantInteger(e, info); ok && c.Sign() >= 1 {
			return true
		}
		if sepObj, ok := sequenceLengthBoundObject(e, info); ok {
			return !boundMutatedOrAddressed(l.Body, fb, info, sepObj) && hasDominatingNonEmptyGuard(l, fb, info, sepObj)
		}
		if id, ok := unparen(e).(*ast.Ident); ok {
			if kObj := info.Uses[id]; kObj != nil && isInteger(kObj.Type()) {
				return !boundMutatedOrAddressed(l.Body, fb, info, kObj) && hasDominatingPositiveInitOrGuard(l, fb, info, kObj, false)
			}
		}
		return false
	}
	isFindShrinkAssign := func(st ast.Stmt, idxObj types.Object) (types.Object, bool) {
		as, ok := st.(*ast.AssignStmt)
		if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
			return nil, false
		}
		lhsID, ok := unparen(as.Lhs[0]).(*ast.Ident)
		if !ok {
			return nil, false
		}
		seqObj := info.Uses[lhsID]
		if seqObj == nil || !isLenSequenceType(seqObj.Type()) || objectEscapesOrGo(fb, info, seqObj) {
			return nil, false
		}
		sl, ok := unparen(as.Rhs[0]).(*ast.SliceExpr)
		if !ok || sl.Low == nil || !exprUsesObj(sl.X, info, seqObj) {
			return nil, false
		}
		bin, ok := unparen(sl.Low).(*ast.BinaryExpr)
		if !ok || bin.Op != token.ADD {
			return nil, false
		}
		if exprUsesObj(bin.X, info, idxObj) && isPositiveStep(bin.Y) {
			return seqObj, true
		}
		if exprUsesObj(bin.Y, info, idxObj) && isPositiveStep(bin.X) {
			return seqObj, true
		}
		return nil, false
	}

	// Mode A: Headerless `for {}` find-and-shrink loop.
	if l.Init == nil && l.Cond == nil && l.Post == nil {
		for gi, st := range l.Body.List {
			ifSt, ok := st.(*ast.IfStmt)
			if !ok {
				continue
			}
			var idxObj types.Object
			var rest []ast.Stmt
			if obj, okNeg := isNegativeIndexGuard(ifSt.Cond, info); okNeg && blockAlwaysExitsLoop(ifSt.Body) {
				idxObj = obj
				if ifSt.Else != nil {
					if eb, okB := ifSt.Else.(*ast.BlockStmt); okB {
						rest = eb.List
					}
				} else {
					rest = l.Body.List[gi+1:]
				}
			} else if obj, okPos := isNonNegativeIndexGuard(ifSt.Cond, info); okPos {
				if eb, okB := ifSt.Else.(*ast.BlockStmt); okB && blockAlwaysExitsLoop(eb) {
					idxObj = obj
					rest = ifSt.Body.List
				}
			}
			if idxObj == nil || len(rest) == 0 {
				continue
			}
			// Check every continuing path in rest shrinks some seqObj via s = s[idx+step:].
			var candidateSeq types.Object
			for _, rs := range rest {
				if seq, ok := isFindShrinkAssign(rs, idxObj); ok {
					candidateSeq = seq
					break
				}
			}
			if candidateSeq == nil {
				continue
			}
			// Ensure no non-shrinking writes to candidateSeq in the whole loop body.
			badWrite := false
			ast.Inspect(l.Body, func(n ast.Node) bool {
				if n == nil || badWrite {
					return false
				}
				if s, ok := n.(ast.Stmt); ok {
					if seq, okS := isFindShrinkAssign(s, idxObj); okS && seq == candidateSeq {
						return false
					}
				}
				if as, ok := n.(*ast.AssignStmt); ok {
					for _, lhs := range as.Lhs {
						if exprUsesObj(lhs, info, candidateSeq) {
							badWrite = true
							return false
						}
					}
				}
				return true
			})
			if badWrite {
				continue
			}
			var shrinksAll func(stmts []ast.Stmt) bool
			shrinksAll = func(stmts []ast.Stmt) bool {
				shrunk := false
				for _, s := range stmts {
					if seq, ok := isFindShrinkAssign(s, idxObj); ok && seq == candidateSeq {
						shrunk = true
						continue
					}
					switch x := s.(type) {
					case *ast.ReturnStmt:
						return true
					case *ast.BranchStmt:
						if x.Tok == token.BREAK {
							return true
						}
						if x.Tok == token.CONTINUE {
							return shrunk
						}
					case *ast.IfStmt:
						if shrunk {
							continue
						}
						if eb, ok := x.Else.(*ast.BlockStmt); ok {
							if shrinksAll(x.Body.List) && shrinksAll(eb.List) {
								return true
							}
						}
					}
				}
				return shrunk
			}
			if shrinksAll(rest) && !stmtHasContinue(&ast.BlockStmt{List: l.Body.List[:gi]}) {
				return sourceLoopPlan{}, true
			}
		}
		return sourceLoopPlan{}, false
	}

	// Mode B: Combined counter + shrink loop (e.g. strings.genSplit / bytes.genSplit).
	if l.Cond == nil {
		return sourceLoopPlan{}, false
	}
	hasBreakOrShrink := false
	ast.Inspect(l.Body, func(n ast.Node) bool {
		if hasBreakOrShrink {
			return false
		}
		switch x := n.(type) {
		case *ast.BranchStmt:
			if x.Tok == token.BREAK {
				hasBreakOrShrink = true
				return false
			}
		case *ast.AssignStmt:
			if x.Tok == token.ASSIGN && len(x.Lhs) == 1 && len(x.Rhs) == 1 {
				if id, ok := unparen(x.Lhs[0]).(*ast.Ident); ok {
					if o := info.Uses[id]; o != nil && isLenSequenceType(o.Type()) {
						if sl, ok := unparen(x.Rhs[0]).(*ast.SliceExpr); ok && sl.Low != nil && exprUsesObj(sl.X, info, o) {
							hasBreakOrShrink = true
							return false
						}
					}
				}
			}
		}
		return true
	})
	if !hasBreakOrShrink {
		return sourceLoopPlan{}, false
	}
	var cands []types.Object
	var collectLt func(e ast.Expr)
	collectLt = func(e ast.Expr) {
		bin, ok := unparen(e).(*ast.BinaryExpr)
		if !ok {
			return
		}
		if bin.Op == token.LAND {
			collectLt(bin.X)
			collectLt(bin.Y)
			return
		}
		lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
		id, ok := lhs.(*ast.Ident)
		if !ok {
			id, ok = rhs.(*ast.Ident)
			if !ok {
				return
			}
			rhs = lhs
			op = reverseComparison(op)
		}
		if op != token.LSS {
			return
		}
		obj := info.Uses[id]
		if obj == nil || !isInteger(obj.Type()) || objectEscapesOrGo(fb, info, obj) {
			return
		}
		if _, ok := constantInteger(rhs, info); ok {
			cands = append(cands, obj)
		} else if seqObj, ok := sequenceLengthBoundObject(rhs, info); ok && !boundMutatedOrAddressed(l.Body, fb, info, seqObj) {
			cands = append(cands, obj)
		} else if bID, ok := rhs.(*ast.Ident); ok {
			if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !boundMutatedOrAddressed(l.Body, fb, info, bObj) {
				cands = append(cands, obj)
			}
		}
	}
	collectLt(l.Cond)
	for _, ctr := range cands {
		if l.Post != nil {
			step, postObj, ok := loopPostStep(l.Post, info)
			if ok && postObj == ctr && step.Cmp(big.NewInt(1)) == 0 && !loopWritesOrEscapesObject(l.Body, info, ctr) {
				return sourceLoopPlan{}, true
			}
			continue
		}
		isUnitInc := func(st ast.Stmt) bool {
			step, obj, ok := loopPostStep(st, info)
			return ok && obj == ctr && step.Cmp(big.NewInt(1)) == 0
		}
		badWrite := false
		ast.Inspect(l.Body, func(n ast.Node) bool {
			if n == nil || badWrite {
				return false
			}
			if st, ok := n.(ast.Stmt); ok && isUnitInc(st) {
				return false
			}
			switch s := n.(type) {
			case *ast.IncDecStmt:
				if exprUsesObj(s.X, info, ctr) {
					badWrite = true
				}
			case *ast.AssignStmt:
				for _, lh := range s.Lhs {
					if exprUsesObj(lh, info, ctr) {
						badWrite = true
					}
				}
			}
			return !badWrite
		})
		if badWrite {
			continue
		}
		var alwaysInc func(stmts []ast.Stmt) bool
		alwaysInc = func(stmts []ast.Stmt) bool {
			done := false
			for _, st := range stmts {
				if isUnitInc(st) {
					done = true
					continue
				}
				switch x := st.(type) {
				case *ast.ReturnStmt:
					return true
				case *ast.BranchStmt:
					if x.Tok == token.BREAK {
						return true
					}
					if x.Tok == token.CONTINUE {
						return done
					}
				case *ast.IfStmt:
					if done {
						continue
					}
					if eb, ok := x.Else.(*ast.BlockStmt); ok {
						if alwaysInc(x.Body.List) && alwaysInc(eb.List) {
							return true
						}
					}
				}
			}
			return done
		}
		if alwaysInc(l.Body.List) {
			return sourceLoopPlan{}, true
		}
	}
	return sourceLoopPlan{}, false
}

// planFiniteOrbitAndShrinkingGuardsLoop proves:
//   - Bounded-domain finite orbit loops such as `for r != sr && r < tr { r = unicode.SimpleFold(r) }`
//   - Backward index decrement loops `for i := len(s); i > 0; { _, size := DecodeLastRune*(s[:i]); i -= size }`
//     (and `for i > 0 [&& cond] { ...; i -= size }` / `i = i - size`).
func planFiniteOrbitAndShrinkingGuardsLoop(l *ast.ForStmt, info *types.Info, fb *ast.BlockStmt) (sourceLoopPlan, bool) {
	if l == nil || info == nil || l.Body == nil || l.Cond == nil || l.Post != nil || loopHasGoto(l.Body) {
		return sourceLoopPlan{}, false
	}

	// Collect all top-level && conjuncts.
	var conjuncts []*ast.BinaryExpr
	var flatten func(e ast.Expr)
	flatten = func(e ast.Expr) {
		bin, ok := unparen(e).(*ast.BinaryExpr)
		if !ok {
			return
		}
		if bin.Op == token.LAND {
			flatten(bin.X)
			flatten(bin.Y)
			return
		}
		conjuncts = append(conjuncts, bin)
	}
	flatten(l.Cond)

	// Part A: Finite orbit loop `for r != sr && r < tr { r = f(r) }`.
	if l.Init == nil && len(conjuncts) >= 2 {
		neqBounds := make(map[types.Object]bool)
		ordBounds := make(map[types.Object]bool)
		for _, bin := range conjuncts {
			lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
			for pass := 0; pass < 2; pass++ {
				if id, ok := lhs.(*ast.Ident); ok {
					obj := info.Uses[id]
					if obj != nil && isInteger(obj.Type()) && !objectEscapesOrGo(fb, info, obj) {
						boundOK := false
						if _, isConst := constantInteger(rhs, info); isConst {
							boundOK = true
						} else if bID, okB := rhs.(*ast.Ident); okB {
							if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !boundMutatedOrAddressed(l.Body, fb, info, bObj) {
								boundOK = true
							}
						}
						if boundOK {
							switch op {
							case token.NEQ:
								neqBounds[obj] = true
							case token.LSS, token.GTR:
								ordBounds[obj] = true
							}
						}
					}
				}
				lhs, rhs = rhs, lhs
				op = reverseComparison(op)
			}
		}
		for obj := range neqBounds {
			if !ordBounds[obj] {
				continue
			}
			isOrbitStep := func(st ast.Stmt) bool {
				as, ok := st.(*ast.AssignStmt)
				if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
					return false
				}
				if !exprUsesObj(as.Lhs[0], info, obj) {
					return false
				}
				call, ok := unparen(as.Rhs[0]).(*ast.CallExpr)
				if !ok || len(call.Args) != 1 {
					return false
				}
				return exprUsesObj(call.Args[0], info, obj)
			}
			badWrite := false
			ast.Inspect(l.Body, func(n ast.Node) bool {
				if n == nil || badWrite {
					return false
				}
				if st, ok := n.(ast.Stmt); ok && isOrbitStep(st) {
					return false
				}
				switch s := n.(type) {
				case *ast.IncDecStmt:
					if exprUsesObj(s.X, info, obj) {
						badWrite = true
					}
				case *ast.AssignStmt:
					for _, lh := range s.Lhs {
						if exprUsesObj(lh, info, obj) {
							badWrite = true
						}
					}
				}
				return !badWrite
			})
			if badWrite {
				continue
			}
			stepped := false
			for _, st := range l.Body.List {
				if isOrbitStep(st) {
					stepped = true
					break
				}
				if stmtHasContinue(st) {
					stepped = false
					break
				}
			}
			if stepped {
				return sourceLoopPlan{}, true
			}
		}
	}

	// Part B: Backward index decrement loop `for [i := len(s);] i > 0 [&& cond] { ...; i -= size / i = i - size }`.
	for _, bin := range conjuncts {
		lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
		id, ok := lhs.(*ast.Ident)
		if !ok {
			id, ok = rhs.(*ast.Ident)
			if !ok {
				continue
			}
			rhs = lhs
			op = reverseComparison(op)
		}
		obj := info.Uses[id]
		if obj == nil || !isInteger(obj.Type()) || objectEscapesOrGo(fb, info, obj) {
			continue
		}
		if l.Init != nil && !stmtOnlyInitsObject(l.Init, info, obj) {
			continue
		}
		boundOK := false
		switch op {
		case token.GTR:
			if c, ok := constantInteger(rhs, info); ok && c.Cmp(big.NewInt(-1)) >= 0 {
				boundOK = true
			} else if bID, ok := rhs.(*ast.Ident); ok {
				if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !boundMutatedOrAddressed(l.Body, fb, info, bObj) {
					boundOK = true
				}
			}
		case token.GEQ:
			if c, ok := constantInteger(rhs, info); ok && c.Sign() >= 0 {
				boundOK = true
			} else if bID, ok := rhs.(*ast.Ident); ok {
				if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !boundMutatedOrAddressed(l.Body, fb, info, bObj) {
					boundOK = true
				}
			}
		}
		if !boundOK {
			continue
		}
		isDecStep := func(st ast.Stmt) bool {
			if inc, ok := st.(*ast.IncDecStmt); ok && inc.Tok == token.DEC && exprUsesObj(inc.X, info, obj) {
				return true
			}
			as, ok := st.(*ast.AssignStmt)
			if !ok || len(as.Lhs) != 1 || len(as.Rhs) != 1 || !exprUsesObj(as.Lhs[0], info, obj) {
				return false
			}
			isPosOrVar := func(e ast.Expr) bool {
				if c, ok := constantInteger(e, info); ok {
					return c.Sign() >= 1
				}
				if rid, ok := unparen(e).(*ast.Ident); ok {
					if ro := info.Uses[rid]; ro != nil && ro != obj && isInteger(ro.Type()) {
						return true
					}
				}
				return false
			}
			if as.Tok == token.SUB_ASSIGN {
				return isPosOrVar(as.Rhs[0])
			}
			if as.Tok == token.ASSIGN {
				if b, ok := unparen(as.Rhs[0]).(*ast.BinaryExpr); ok && b.Op == token.SUB && exprUsesObj(b.X, info, obj) {
					return isPosOrVar(b.Y)
				}
			}
			return false
		}
		badWrite := false
		ast.Inspect(l.Body, func(n ast.Node) bool {
			if n == nil || badWrite {
				return false
			}
			if st, ok := n.(ast.Stmt); ok && isDecStep(st) {
				return false
			}
			switch s := n.(type) {
			case *ast.IncDecStmt:
				if exprUsesObj(s.X, info, obj) {
					badWrite = true
				}
			case *ast.AssignStmt:
				for _, lh := range s.Lhs {
					if exprUsesObj(lh, info, obj) {
						badWrite = true
					}
				}
			}
			return !badWrite
		})
		if badWrite {
			continue
		}
		var alwaysDec func(stmts []ast.Stmt) bool
		alwaysDec = func(stmts []ast.Stmt) bool {
			dec := false
			for _, st := range stmts {
				if isDecStep(st) {
					dec = true
					continue
				}
				switch x := st.(type) {
				case *ast.ReturnStmt:
					return true
				case *ast.BranchStmt:
					if x.Tok == token.BREAK {
						return true
					}
					if x.Tok == token.CONTINUE {
						return dec
					}
				case *ast.IfStmt:
					if dec {
						continue
					}
					if eb, ok := x.Else.(*ast.BlockStmt); ok {
						if alwaysDec(x.Body.List) && alwaysDec(eb.List) {
							return true
						}
					}
				}
			}
			return dec
		}
		if alwaysDec(l.Body.List) {
			return sourceLoopPlan{}, true
		}
	}
	return sourceLoopPlan{}, false
}

type fieldCursor struct {
	base  types.Object
	field types.Object
}

func extractFieldCursor(e ast.Expr, info *types.Info) (fieldCursor, bool) {
	sel, ok := unparen(e).(*ast.SelectorExpr)
	if !ok {
		return fieldCursor{}, false
	}
	id, ok := unparen(sel.X).(*ast.Ident)
	if !ok {
		return fieldCursor{}, false
	}
	base := info.Uses[id]
	field := info.Uses[sel.Sel]
	if base == nil || field == nil || !isInteger(field.Type()) {
		return fieldCursor{}, false
	}
	return fieldCursor{base: base, field: field}, true
}

func sameFieldCursor(e ast.Expr, info *types.Info, fc fieldCursor) bool {
	c, ok := extractFieldCursor(e, info)
	return ok && c == fc
}

func isWriteMethodName(name string) bool {
	switch name {
	case "Write", "WriteString", "WriteByte", "WriteRune":
		return true
	}
	return len(name) > 6 && name[:6] == "Append"
}

// planMultiCursorAndBufferGrowthLoop proves:
//   - Outer cursor loops `for r < n` containing nested inner advancing loops
//     `for ; r < n && s[r] != '/'; r++` (path.Clean, filepath.Clean, strings.Fields).
//   - Bounded inner backtrack/advance field-cursor loops (`for out.w > dotdot && ... { out.w-- }`).
//   - Headerless error-guarded shrinking scanner loops (path.matchChunk / filepath.matchChunk).
//   - Additive/doubling buffer growth loops (`for b.Len() < n`, `for bp < len(b) { bp += copy(...) }`,
//     `for bp < n { bp *= 2 }`).
func planMultiCursorAndBufferGrowthLoop(l *ast.ForStmt, info *types.Info, fb *ast.BlockStmt) (sourceLoopPlan, bool) {
	if l == nil || info == nil || l.Body == nil || loopHasGoto(l.Body) {
		return sourceLoopPlan{}, false
	}

	// Sub-planner C: Headerless error-guarded shrinking scanner loop (e.g. matchChunk inner `for {}`).
	if l.Init == nil && l.Cond == nil && l.Post == nil {
		if planHeaderlessErrorGuardedShrinkLoop(l, info, fb) {
			return sourceLoopPlan{}, true
		}
		return sourceLoopPlan{}, false
	}
	if l.Cond == nil {
		return sourceLoopPlan{}, false
	}

	// Sub-planner A: Outer cursor loop `for r < n` with nested inner advancing loops.
	if planOuterCursorWithInnerAdvanceLoop(l, info, fb) {
		return sourceLoopPlan{}, true
	}

	// Sub-planner B: Bounded field-cursor backtrack/advance loop (`for out.w > dotdot && ... { out.w-- }`).
	if planFieldCursorLoop(l, info, fb) {
		return sourceLoopPlan{}, true
	}

	// Sub-planner D: Additive / doubling buffer growth loops.
	if planBufferGrowthLoop(l, info, fb) {
		return sourceLoopPlan{}, true
	}

	return sourceLoopPlan{}, false
}

func planOuterCursorWithInnerAdvanceLoop(l *ast.ForStmt, info *types.Info, fb *ast.BlockStmt) bool {
	if l.Post != nil {
		return false
	}
	var cands []types.Object
	var visit func(e ast.Expr)
	visit = func(e ast.Expr) {
		bin, ok := unparen(e).(*ast.BinaryExpr)
		if !ok {
			return
		}
		if bin.Op == token.LAND {
			visit(bin.X)
			visit(bin.Y)
			return
		}
		lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
		id, ok := lhs.(*ast.Ident)
		if !ok {
			id, ok = rhs.(*ast.Ident)
			if !ok {
				return
			}
			rhs = lhs
			op = reverseComparison(op)
		}
		if op != token.LSS {
			return
		}
		obj := info.Uses[id]
		if obj == nil || !isInteger(obj.Type()) || objectEscapesOrGo(fb, info, obj) {
			return
		}
		if _, ok := constantInteger(rhs, info); ok {
			cands = append(cands, obj)
		} else if seqObj, ok := sequenceLengthBoundObject(rhs, info); ok && !boundMutatedOrAddressed(l.Body, fb, info, seqObj) {
			cands = append(cands, obj)
		} else if bID, ok := rhs.(*ast.Ident); ok {
			if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !boundMutatedOrAddressed(l.Body, fb, info, bObj) {
				cands = append(cands, obj)
			}
		}
	}
	visit(l.Cond)

	for _, rObj := range cands {
		isForwardStmt := func(st ast.Stmt) bool {
			if inc, ok := st.(*ast.IncDecStmt); ok && inc.Tok == token.INC && exprUsesObj(inc.X, info, rObj) {
				return true
			}
			as, ok := st.(*ast.AssignStmt)
			if !ok || len(as.Lhs) != 1 || len(as.Rhs) != 1 || !exprUsesObj(as.Lhs[0], info, rObj) {
				return false
			}
			isPos := func(e ast.Expr) bool {
				if c, ok := constantInteger(e, info); ok {
					return c.Sign() >= 1
				}
				if rid, ok := unparen(e).(*ast.Ident); ok {
					if ro := info.Uses[rid]; ro != nil && ro != rObj && isInteger(ro.Type()) {
						return true
					}
				}
				return false
			}
			if as.Tok == token.ADD_ASSIGN {
				return isPos(as.Rhs[0])
			}
			if as.Tok == token.ASSIGN {
				if b, ok := unparen(as.Rhs[0]).(*ast.BinaryExpr); ok && b.Op == token.ADD {
					return (exprUsesObj(b.X, info, rObj) && isPos(b.Y)) || (exprUsesObj(b.Y, info, rObj) && isPos(b.X))
				}
			}
			return false
		}
		isInnerAdvanceLoop := func(inner *ast.ForStmt) bool {
			if inner == nil || inner.Cond == nil || inner.Init != nil || loopHasGoto(inner.Body) {
				return false
			}
			// Inner loop must guard rObj < ... and advance rObj via Post or Body.
			hasLt := false
			var checkLt func(e ast.Expr)
			checkLt = func(e ast.Expr) {
				bin, ok := unparen(e).(*ast.BinaryExpr)
				if !ok {
					return
				}
				if bin.Op == token.LAND {
					checkLt(bin.X)
					checkLt(bin.Y)
					return
				}
				lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
				if exprUsesObj(lhs, info, rObj) && op == token.LSS {
					hasLt = true
				} else if exprUsesObj(rhs, info, rObj) && op == token.GTR {
					hasLt = true
				}
			}
			checkLt(inner.Cond)
			if !hasLt {
				return false
			}
			if inner.Post != nil && isForwardStmt(inner.Post) {
				return true
			}
			if inner.Body != nil {
				for _, st := range inner.Body.List {
					if isForwardStmt(st) {
						return true
					}
				}
			}
			return false
		}
		// Reject if any write to rObj anywhere in l.Body is not a forward step.
		badWrite := false
		ast.Inspect(l.Body, func(n ast.Node) bool {
			if n == nil || badWrite {
				return false
			}
			if st, ok := n.(ast.Stmt); ok && isForwardStmt(st) {
				return false
			}
			switch s := n.(type) {
			case *ast.IncDecStmt:
				if exprUsesObj(s.X, info, rObj) {
					badWrite = true
				}
			case *ast.AssignStmt:
				for _, lh := range s.Lhs {
					if exprUsesObj(lh, info, rObj) {
						badWrite = true
					}
				}
			}
			return !badWrite
		})
		if badWrite {
			continue
		}
		var alwaysAdvances func(stmts []ast.Stmt) bool
		alwaysAdvances = func(stmts []ast.Stmt) bool {
			adv := false
			for _, st := range stmts {
				if isForwardStmt(st) {
					adv = true
					continue
				}
				switch x := st.(type) {
				case *ast.ForStmt:
					if isInnerAdvanceLoop(x) {
						adv = true
					}
				case *ast.ReturnStmt:
					return true
				case *ast.BranchStmt:
					if x.Tok == token.BREAK {
						return true
					}
					if x.Tok == token.CONTINUE {
						return adv
					}
				case *ast.IfStmt:
					if adv {
						continue
					}
					if x.Else != nil {
						switch eb := x.Else.(type) {
						case *ast.BlockStmt:
							if alwaysAdvances(x.Body.List) && alwaysAdvances(eb.List) {
								return true
							}
						case *ast.IfStmt:
							if alwaysAdvances(x.Body.List) && alwaysAdvances([]ast.Stmt{eb}) {
								return true
							}
						}
					}
				case *ast.SwitchStmt:
					if adv || x.Body == nil {
						continue
					}
					hasDefault := false
					allOK := true
					for _, cl := range x.Body.List {
						cc, ok := cl.(*ast.CaseClause)
						if !ok {
							allOK = false
							break
						}
						if cc.List == nil {
							hasDefault = true
						}
						if !alwaysAdvances(cc.Body) {
							allOK = false
							break
						}
					}
					if hasDefault && allOK {
						return true
					}
				}
			}
			return adv
		}
		if alwaysAdvances(l.Body.List) {
			return true
		}
	}
	return false
}

func planFieldCursorLoop(l *ast.ForStmt, info *types.Info, fb *ast.BlockStmt) bool {
	type fCand struct {
		fc        fieldCursor
		ascending bool
	}
	var cands []fCand
	var visit func(e ast.Expr)
	visit = func(e ast.Expr) {
		bin, ok := unparen(e).(*ast.BinaryExpr)
		if !ok {
			return
		}
		if bin.Op == token.LAND {
			visit(bin.X)
			visit(bin.Y)
			return
		}
		lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
		fc, ok := extractFieldCursor(lhs, info)
		if !ok {
			fc, ok = extractFieldCursor(rhs, info)
			if !ok {
				return
			}
			rhs = lhs
			op = reverseComparison(op)
		}
		boundOK := false
		if _, isConst := constantInteger(rhs, info); isConst {
			boundOK = true
		} else if bID, okB := rhs.(*ast.Ident); okB {
			if bObj := info.Uses[bID]; bObj != nil && bObj != fc.base && !boundMutatedOrAddressed(l.Body, fb, info, bObj) {
				boundOK = true
			}
		}
		if !boundOK {
			return
		}
		switch op {
		case token.GTR, token.GEQ:
			cands = append(cands, fCand{fc: fc, ascending: false})
		case token.LSS:
			cands = append(cands, fCand{fc: fc, ascending: true})
		}
	}
	visit(l.Cond)

	for _, c := range cands {
		isStep := func(st ast.Stmt) bool {
			if inc, ok := st.(*ast.IncDecStmt); ok && sameFieldCursor(inc.X, info, c.fc) {
				return (c.ascending && inc.Tok == token.INC) || (!c.ascending && inc.Tok == token.DEC)
			}
			as, ok := st.(*ast.AssignStmt)
			if !ok || len(as.Lhs) != 1 || len(as.Rhs) != 1 || !sameFieldCursor(as.Lhs[0], info, c.fc) {
				return false
			}
			if k, okK := constantInteger(as.Rhs[0], info); okK && k.Sign() >= 1 {
				return (c.ascending && as.Tok == token.ADD_ASSIGN) || (!c.ascending && as.Tok == token.SUB_ASSIGN)
			}
			return false
		}
		badWrite := false
		ast.Inspect(l.Body, func(n ast.Node) bool {
			if n == nil || badWrite {
				return false
			}
			if st, ok := n.(ast.Stmt); ok && isStep(st) {
				return false
			}
			switch s := n.(type) {
			case *ast.IncDecStmt:
				if sameFieldCursor(s.X, info, c.fc) {
					badWrite = true
				}
			case *ast.AssignStmt:
				for _, lh := range s.Lhs {
					if exprUsesObj(lh, info, c.fc.base) || sameFieldCursor(lh, info, c.fc) {
						badWrite = true
					}
				}
			}
			return !badWrite
		})
		if badWrite {
			continue
		}
		if l.Post != nil {
			if isStep(l.Post) {
				return true
			}
			continue
		}
		progressed := false
		for _, st := range l.Body.List {
			if isStep(st) {
				progressed = true
				continue
			}
			if stmtHasContinue(st) && !progressed {
				progressed = false
				break
			}
		}
		if progressed {
			return true
		}
	}
	return false
}

func planHeaderlessErrorGuardedShrinkLoop(l *ast.ForStmt, info *types.Info, fb *ast.BlockStmt) bool {
	if len(l.Body.List) < 2 {
		return false
	}
	hasExit := false
	ast.Inspect(l.Body, func(n ast.Node) bool {
		if hasExit {
			return false
		}
		switch x := n.(type) {
		case *ast.ReturnStmt:
			hasExit = true
			return false
		case *ast.BranchStmt:
			if x.Tok == token.BREAK {
				hasExit = true
				return false
			}
		}
		return true
	})
	if !hasExit {
		return false
	}
	// Find `if ..., s, err = fn(s); err != nil { return/break }` in l.Body.
	isErrNotNil := func(e ast.Expr, errObj types.Object) bool {
		bin, ok := unparen(e).(*ast.BinaryExpr)
		if !ok || bin.Op != token.NEQ {
			return false
		}
		isNil := func(x ast.Expr) bool {
			id, ok := unparen(x).(*ast.Ident)
			return ok && id.Name == "nil"
		}
		return (exprUsesObj(bin.X, info, errObj) && isNil(bin.Y)) || (exprUsesObj(bin.Y, info, errObj) && isNil(bin.X))
	}
	extractScannerShrink := func(as *ast.AssignStmt) (seqObj, errObj types.Object, ok bool) {
		if as == nil || len(as.Lhs) < 2 || len(as.Rhs) != 1 {
			return nil, nil, false
		}
		call, okC := unparen(as.Rhs[0]).(*ast.CallExpr)
		if !okC {
			return nil, nil, false
		}
		for _, lh := range as.Lhs {
			id, okID := unparen(lh).(*ast.Ident)
			if !okID {
				continue
			}
			o := info.Uses[id]
			if o == nil {
				o = info.Defs[id]
			}
			if o == nil {
				continue
			}
			if isLenSequenceType(o.Type()) && callTakesSequenceArg(call, o, info) {
				seqObj = o
			}
			if o.Type().String() == "error" {
				errObj = o
			}
		}
		return seqObj, errObj, seqObj != nil && errObj != nil
	}
	for i, st := range l.Body.List {
		ifSt, ok := st.(*ast.IfStmt)
		if !ok || !blockAlwaysExitsLoop(ifSt.Body) {
			continue
		}
		var seqObj, errObj types.Object
		if as, okA := ifSt.Init.(*ast.AssignStmt); okA {
			seqObj, errObj, ok = extractScannerShrink(as)
		} else if i > 0 {
			if as, okA := l.Body.List[i-1].(*ast.AssignStmt); okA {
				seqObj, errObj, ok = extractScannerShrink(as)
			}
		}
		if !ok || !isErrNotNil(ifSt.Cond, errObj) || objectEscapesOrGo(fb, info, seqObj) {
			continue
		}
		if !stmtHasContinue(&ast.BlockStmt{List: l.Body.List[:i]}) {
			return true
		}
	}
	return false
}

func planBufferGrowthLoop(l *ast.ForStmt, info *types.Info, fb *ast.BlockStmt) bool {
	// Case 1: Method-based buffer length growth `for b.Len() < n { ... b.Write*(...) }`.
	if l.Init == nil && l.Post == nil {
		var checkMethodLen func(e ast.Expr) bool
		checkMethodLen = func(e ast.Expr) bool {
			bin, ok := unparen(e).(*ast.BinaryExpr)
			if !ok {
				return false
			}
			if bin.Op == token.LAND {
				return checkMethodLen(bin.X) || checkMethodLen(bin.Y)
			}
			lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
			call, ok := lhs.(*ast.CallExpr)
			if !ok {
				call, ok = rhs.(*ast.CallExpr)
				if !ok {
					return false
				}
				rhs = lhs
				op = reverseComparison(op)
			}
			if op != token.LSS || len(call.Args) != 0 {
				return false
			}
			sel, ok := unparen(call.Fun).(*ast.SelectorExpr)
			if !ok || sel.Sel.Name != "Len" {
				return false
			}
			recvID, ok := unparen(sel.X).(*ast.Ident)
			if !ok {
				return false
			}
			recvObj := info.Uses[recvID]
			if recvObj == nil {
				return false
			}
			boundOK := false
			if _, isConst := constantInteger(rhs, info); isConst {
				boundOK = true
			} else if bID, okB := rhs.(*ast.Ident); okB {
				if bObj := info.Uses[bID]; bObj != nil && bObj != recvObj && !boundMutatedOrAddressed(l.Body, fb, info, bObj) {
					boundOK = true
				}
			}
			if !boundOK {
				return false
			}
			// Verify b is not reassigned or reset in l.Body and every continuing path calls a write method on b.
			bad := false
			ast.Inspect(l.Body, func(n ast.Node) bool {
				if n == nil || bad {
					return false
				}
				switch x := n.(type) {
				case *ast.AssignStmt:
					for _, lh := range x.Lhs {
						if exprUsesObj(lh, info, recvObj) {
							bad = true
							return false
						}
					}
				case *ast.CallExpr:
					if s, okS := unparen(x.Fun).(*ast.SelectorExpr); okS && exprUsesObj(s.X, info, recvObj) {
						if s.Sel.Name == "Reset" || s.Sel.Name == "Truncate" {
							bad = true
							return false
						}
					}
				}
				return true
			})
			if bad {
				return false
			}
			isWriteCall := func(st ast.Stmt) bool {
				var c *ast.CallExpr
				switch x := st.(type) {
				case *ast.ExprStmt:
					c, _ = unparen(x.X).(*ast.CallExpr)
				case *ast.AssignStmt:
					if len(x.Rhs) == 1 {
						c, _ = unparen(x.Rhs[0]).(*ast.CallExpr)
					}
				}
				if c == nil {
					return false
				}
				s, ok := unparen(c.Fun).(*ast.SelectorExpr)
				return ok && exprUsesObj(s.X, info, recvObj) && isWriteMethodName(s.Sel.Name)
			}
			wrote := false
			for _, st := range l.Body.List {
				if isWriteCall(st) {
					wrote = true
					continue
				}
				if stmtHasContinue(st) && !wrote {
					return false
				}
			}
			return wrote
		}
		if checkMethodLen(l.Cond) {
			return true
		}
	}

	// Case 2: Integer doubling / copy growth (`for bp < bound { bp += copy(...) }` or `bp *= 2` / `bp <<= 1` / `bp += bp`).
	var cands []types.Object
	var visit func(e ast.Expr)
	visit = func(e ast.Expr) {
		bin, ok := unparen(e).(*ast.BinaryExpr)
		if !ok {
			return
		}
		if bin.Op == token.LAND {
			visit(bin.X)
			visit(bin.Y)
			return
		}
		lhs, rhs, op := unparen(bin.X), unparen(bin.Y), bin.Op
		id, ok := lhs.(*ast.Ident)
		if !ok {
			id, ok = rhs.(*ast.Ident)
			if !ok {
				return
			}
			rhs = lhs
			op = reverseComparison(op)
		}
		if op != token.LSS {
			return
		}
		obj := info.Uses[id]
		if obj == nil || !isInteger(obj.Type()) || objectEscapesOrGo(fb, info, obj) {
			return
		}
		if _, ok := constantInteger(rhs, info); ok {
			cands = append(cands, obj)
		} else if seqObj, ok := sequenceLengthBoundObject(rhs, info); ok && !boundMutatedOrAddressed(l.Body, fb, info, seqObj) {
			cands = append(cands, obj)
		} else if bID, ok := rhs.(*ast.Ident); ok {
			if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !boundMutatedOrAddressed(l.Body, fb, info, bObj) {
				cands = append(cands, obj)
			}
		}
	}
	visit(l.Cond)

	for _, bp := range cands {
		if !hasDominatingPositiveInitOrGuard(l, fb, info, bp, true) {
			continue
		}
		isGrowthStmt := func(st ast.Stmt) bool {
			as, ok := st.(*ast.AssignStmt)
			if !ok || len(as.Lhs) != 1 || len(as.Rhs) != 1 || !exprUsesObj(as.Lhs[0], info, bp) {
				return false
			}
			switch as.Tok {
			case token.ADD_ASSIGN:
				if _, ok := exprIsBuiltinCall(as.Rhs[0], info, "copy"); ok {
					return true
				}
				return exprUsesObj(as.Rhs[0], info, bp)
			case token.MUL_ASSIGN:
				c, ok := constantInteger(as.Rhs[0], info)
				return ok && c.Cmp(big.NewInt(2)) >= 0
			case token.SHL_ASSIGN:
				c, ok := constantInteger(as.Rhs[0], info)
				return ok && c.Sign() >= 1
			case token.ASSIGN:
				bin, ok := unparen(as.Rhs[0]).(*ast.BinaryExpr)
				if !ok {
					return false
				}
				switch bin.Op {
				case token.MUL:
					if exprUsesObj(bin.X, info, bp) {
						c, ok := constantInteger(bin.Y, info)
						return ok && c.Cmp(big.NewInt(2)) >= 0
					}
					if exprUsesObj(bin.Y, info, bp) {
						c, ok := constantInteger(bin.X, info)
						return ok && c.Cmp(big.NewInt(2)) >= 0
					}
				case token.SHL:
					if exprUsesObj(bin.X, info, bp) {
						c, ok := constantInteger(bin.Y, info)
						return ok && c.Sign() >= 1
					}
				case token.ADD:
					if exprUsesObj(bin.X, info, bp) && exprUsesObj(bin.Y, info, bp) {
						return true
					}
					if exprUsesObj(bin.X, info, bp) {
						_, ok := exprIsBuiltinCall(bin.Y, info, "copy")
						return ok
					}
					if exprUsesObj(bin.Y, info, bp) {
						_, ok := exprIsBuiltinCall(bin.X, info, "copy")
						return ok
					}
				}
			}
			return false
		}
		badWrite := false
		ast.Inspect(l.Body, func(n ast.Node) bool {
			if n == nil || badWrite {
				return false
			}
			if st, ok := n.(ast.Stmt); ok && isGrowthStmt(st) {
				return false
			}
			switch s := n.(type) {
			case *ast.IncDecStmt:
				if exprUsesObj(s.X, info, bp) {
					badWrite = true
				}
			case *ast.AssignStmt:
				for _, lh := range s.Lhs {
					if exprUsesObj(lh, info, bp) {
						badWrite = true
					}
				}
			}
			return !badWrite
		})
		if badWrite {
			continue
		}
		if l.Post != nil {
			if isGrowthStmt(l.Post) {
				return true
			}
			continue
		}
		grew := false
		for _, st := range l.Body.List {
			if isGrowthStmt(st) {
				grew = true
				continue
			}
			if stmtHasContinue(st) && !grew {
				grew = false
				break
			}
		}
		if grew {
			return true
		}
	}
	return false
}

// planBodyIndexProgressLoop proves loops with a comparison guard on an index
// variable (for i < bound { ... } or for i >= 0 { ... }) where every
// non-exiting path through loop.Body monotonically advances i toward the bound.
func planBodyIndexProgressLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Body == nil || loop.Post != nil {
		return sourceLoopPlan{}, false
	}
	// Collect top-level labels inside loop.Body so forward jumps to a label
	// followed by unconditional progress (e.g. `goto next` -> `next: i++`) and
	// exit jumps to labels outside loop.Body (e.g. `goto fallback`) are handled
	// soundly while rejecting backward or progress-bypassing gotos.
	topLabels := make(map[string]int)
	allInnerLabels := make(map[string]bool)
	for idx, st := range loop.Body.List {
		if ls, ok := st.(*ast.LabeledStmt); ok && ls.Label != nil {
			topLabels[ls.Label.Name] = idx
		}
	}
	ast.Inspect(loop.Body, func(n ast.Node) bool {
		if ls, ok := n.(*ast.LabeledStmt); ok && ls.Label != nil {
			allInnerLabels[ls.Label.Name] = true
		}
		return true
	})
	hasUnsafeGoto := false
	for idx, st := range loop.Body.List {
		ast.Inspect(st, func(n ast.Node) bool {
			if hasUnsafeGoto {
				return false
			}
			if br, ok := n.(*ast.BranchStmt); ok && br.Tok == token.GOTO {
				if br.Label == nil {
					hasUnsafeGoto = true
					return false
				}
				name := br.Label.Name
				if !allInnerLabels[name] {
					// Jumps to a label outside loop.Body (loop exit).
					return true
				}
				targetIdx, isTop := topLabels[name]
				if !isTop || targetIdx <= idx {
					hasUnsafeGoto = true
					return false
				}
			}
			return true
		})
	}
	if hasUnsafeGoto {
		return sourceLoopPlan{}, false
	}
	// Collect candidate comparison conjuncts from loop.Cond.
	type cand struct {
		obj       types.Object
		ascending bool
	}
	var cands []cand
	var visitCond func(expr ast.Expr)
	visitCond = func(expr ast.Expr) {
		bin, ok := expr.(*ast.BinaryExpr)
		if !ok {
			return
		}
		if bin.Op == token.LAND {
			visitCond(bin.X)
			visitCond(bin.Y)
			return
		}
		lhs, rhs, op := bin.X, bin.Y, bin.Op
		ident, ok := lhs.(*ast.Ident)
		if !ok {
			ident, ok = rhs.(*ast.Ident)
			if !ok {
				return
			}
			rhs = lhs
			op = reverseComparison(op)
		}
		obj := info.Uses[ident]
		if obj == nil || !isInteger(obj.Type()) {
			return
		}
		switch op {
		case token.LSS:
			if _, ok := constantInteger(rhs, info); ok {
				cands = append(cands, cand{obj: obj, ascending: true})
			} else if seqObj, ok := sequenceLengthBoundObject(rhs, info); ok &&
				!loopWritesObjectOnContinuingPath(loop.Body, info, seqObj) && !objectEscapesOrGo(functionBody, info, seqObj) {
				cands = append(cands, cand{obj: obj, ascending: true})
			} else if bID, ok := rhs.(*ast.Ident); ok {
				if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !boundMutatedOrAddressed(loop.Body, functionBody, info, bObj) {
					cands = append(cands, cand{obj: obj, ascending: true})
				}
			}
		case token.GEQ:
			if c, ok := constantInteger(rhs, info); ok && c.Sign() >= 0 {
				cands = append(cands, cand{obj: obj, ascending: false})
			} else if bID, ok := rhs.(*ast.Ident); ok {
				if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !boundMutatedOrAddressed(loop.Body, functionBody, info, bObj) {
					cands = append(cands, cand{obj: obj, ascending: false})
				}
			}
		case token.GTR:
			if c, ok := constantInteger(rhs, info); ok && c.Cmp(big.NewInt(-1)) >= 0 {
				cands = append(cands, cand{obj: obj, ascending: false})
			} else if bID, ok := rhs.(*ast.Ident); ok {
				if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !boundMutatedOrAddressed(loop.Body, functionBody, info, bObj) {
					cands = append(cands, cand{obj: obj, ascending: false})
				}
			}
		}
	}
	if loop.Cond == nil && len(loop.Body.List) >= 2 && !loopHasGoto(loop.Body) {
		// Unconditional loop whose final statement strictly shrinks a slice or
		// string (e.g. `name = name[i+1:]` in io/fs.ValidPath) with a break or
		// return exit in the body.
		if as, ok := loop.Body.List[len(loop.Body.List)-1].(*ast.AssignStmt); ok && as.Tok == token.ASSIGN && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
			if lhsID, ok := as.Lhs[0].(*ast.Ident); ok {
				if targetObj := info.Uses[lhsID]; targetObj != nil && isShrinkingSliceExpr(as.Rhs[0], targetObj, info) {
					prefix := &ast.BlockStmt{List: loop.Body.List[:len(loop.Body.List)-1]}
					if !loopWritesOrEscapesObject(prefix, info, targetObj) && !stmtHasContinue(prefix) {
						return sourceLoopPlan{}, true
					}
				}
			}
		}
	}
	// Collect variables proven >= 0 by a dominating `if v < 0 { return/break }`
	// inside the loop body (Rule L5: `o := IndexByte(...); if o < 0 { return -1 }; i += o + 1`).
	nonNegGuarded := collectNonNegGuardedVars(loop.Body, info)
	visitCond(loop.Cond)
	for _, c := range cands {
		isPositiveExpr := func(expr ast.Expr) bool {
			e := unparen(expr)
			if k, ok := constantInteger(e, info); ok {
				return k.Sign() >= 1
			}
			if rid, ok := e.(*ast.Ident); ok {
				if ro := info.Uses[rid]; ro != nil && isInteger(ro.Type()) {
					if isUTF8DecodeSizeObj(loop.Body, info, ro) {
						return true
					}
					return true
				}
			}
			// Rule L5: o + k (or k + o) where o >= 0 is guarded and k >= 1.
			if bin, ok := e.(*ast.BinaryExpr); ok && bin.Op == token.ADD {
				if k, ok := constantInteger(bin.Y, info); ok && k.Sign() >= 1 {
					if id, ok := unparen(bin.X).(*ast.Ident); ok && nonNegGuarded[info.Uses[id]] {
						return true
					}
				}
				if k, ok := constantInteger(bin.X, info); ok && k.Sign() >= 1 {
					if id, ok := unparen(bin.Y).(*ast.Ident); ok && nonNegGuarded[info.Uses[id]] {
						return true
					}
				}
			}
			return false
		}
		isProgressStmt := func(st ast.Stmt) bool {
			if ls, ok := st.(*ast.LabeledStmt); ok {
				st = ls.Stmt
			}
			if inc, ok := st.(*ast.IncDecStmt); ok {
				if id, ok := inc.X.(*ast.Ident); ok && info.Uses[id] == c.obj {
					return (c.ascending && inc.Tok == token.INC) || (!c.ascending && inc.Tok == token.DEC)
				}
			}
			if as, ok := st.(*ast.AssignStmt); ok && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
				if id, ok := as.Lhs[0].(*ast.Ident); ok && info.Uses[id] == c.obj {
					if c.ascending && as.Tok == token.ADD_ASSIGN {
						return isPositiveExpr(as.Rhs[0])
					}
					if !c.ascending && as.Tok == token.SUB_ASSIGN {
						return isPositiveExpr(as.Rhs[0])
					}
				}
			}
			return false
		}
		// Reject if any statement writes to c.obj in the wrong direction.
		badWrite := false
		ast.Inspect(loop.Body, func(n ast.Node) bool {
			if n == nil || badWrite {
				return false
			}
			if st, ok := n.(ast.Stmt); ok && isProgressStmt(st) {
				return false
			}
			switch s := n.(type) {
			case *ast.IncDecStmt:
				if id, ok := s.X.(*ast.Ident); ok && info.Uses[id] == c.obj {
					badWrite = true
				}
			case *ast.AssignStmt:
				for _, l := range s.Lhs {
					if id, ok := l.(*ast.Ident); ok && info.Uses[id] == c.obj {
						badWrite = true
					}
				}
			}
			return !badWrite
		})
		if badWrite {
			continue
		}
		var alwaysAdvancesOrExits func(stmts []ast.Stmt) bool
		alwaysAdvancesOrExits = func(stmts []ast.Stmt) bool {
			advanced := false
			for _, st := range stmts {
				if ls, ok := st.(*ast.LabeledStmt); ok {
					st = ls.Stmt
				}
				if isProgressStmt(st) {
					advanced = true
					continue
				}
				switch s := st.(type) {
				case *ast.ReturnStmt:
					return true
				case *ast.BranchStmt:
					if s.Tok == token.BREAK {
						return true
					}
					if s.Tok == token.CONTINUE {
						return advanced
					}
					if s.Tok == token.GOTO && s.Label != nil {
						if !allInnerLabels[s.Label.Name] {
							return true
						}
						if targetIdx, isTop := topLabels[s.Label.Name]; isTop {
							return advanced || alwaysAdvancesOrExits(loop.Body.List[targetIdx:])
						}
						return false
					}
				case *ast.IfStmt:
					if advanced {
						continue
					}
					if s.Else != nil {
						switch eb := s.Else.(type) {
						case *ast.BlockStmt:
							if alwaysAdvancesOrExits(s.Body.List) && alwaysAdvancesOrExits(eb.List) {
								return true
							}
						case *ast.IfStmt:
							if alwaysAdvancesOrExits(s.Body.List) && alwaysAdvancesOrExits([]ast.Stmt{eb}) {
								return true
							}
						}
					}
				case *ast.SwitchStmt:
					if advanced || s.Body == nil {
						continue
					}
					hasDefault := false
					allOK := true
					for _, cl := range s.Body.List {
						cc, ok := cl.(*ast.CaseClause)
						if !ok {
							allOK = false
							break
						}
						if cc.List == nil {
							hasDefault = true
						}
						if !alwaysAdvancesOrExits(cc.Body) {
							allOK = false
							break
						}
					}
					if hasDefault && allOK {
						return true
					}
				}
			}
			return advanced
		}
		if alwaysAdvancesOrExits(loop.Body.List) {
			return sourceLoopPlan{}, true
		}
	}
	return sourceLoopPlan{}, false
}

// collectNonNegGuardedVars returns the set of integer variables guarded by a
// preceding `if v < 0 { return/break }` in a block inside body (Rule L5).
func collectNonNegGuardedVars(body *ast.BlockStmt, info *types.Info) map[types.Object]bool {
	out := make(map[types.Object]bool)
	if body == nil || info == nil {
		return out
	}
	ast.Inspect(body, func(n ast.Node) bool {
		blk, ok := n.(*ast.BlockStmt)
		if !ok {
			return true
		}
		for _, st := range blk.List {
			ifStmt, ok := st.(*ast.IfStmt)
			if !ok || ifStmt.Else != nil || !blockAlwaysExitsLoop(ifStmt.Body) {
				continue
			}
			if obj, ok := isNegativeIndexGuard(ifStmt.Cond, info); ok && obj != nil {
				out[obj] = true
			}
		}
		return true
	})
	return out
}

// isUTF8DecodeSizeObj reports whether sizeObj is assigned as the width result
// of unicode/utf8.DecodeRune* or DecodeLastRune* inside body (Rule L4).
func isUTF8DecodeSizeObj(body *ast.BlockStmt, info *types.Info, sizeObj types.Object) bool {
	if body == nil || info == nil || sizeObj == nil {
		return false
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if found {
			return false
		}
		as, ok := n.(*ast.AssignStmt)
		if !ok || len(as.Lhs) != 2 || len(as.Rhs) != 1 {
			return true
		}
		id, ok := unparen(as.Lhs[1]).(*ast.Ident)
		if !ok || (info.Defs[id] != sizeObj && info.Uses[id] != sizeObj) {
			return true
		}
		call, ok := unparen(as.Rhs[0]).(*ast.CallExpr)
		if !ok {
			return true
		}
		var fnObj *types.Func
		switch fun := unparen(call.Fun).(type) {
		case *ast.SelectorExpr:
			fnObj, _ = info.Uses[fun.Sel].(*types.Func)
		case *ast.Ident:
			fnObj, _ = info.Uses[fun].(*types.Func)
		}
		if fnObj == nil || fnObj.Pkg() == nil || fnObj.Pkg().Path() != "unicode/utf8" {
			return true
		}
		switch fnObj.Name() {
		case "DecodeRune", "DecodeRuneInString", "DecodeLastRune", "DecodeLastRuneInString":
			found = true
			return false
		}
		return true
	})
	return found
}

// planPositiveVariableStepLoop proves termination of `for i := 0; i < bound; i += step`
// when step is proven >= 1 by a dominating guard (such as `if n < 1 { panic(...) }`
// in slices.Chunk).
func planPositiveVariableStepLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Cond == nil || loop.Post == nil || loop.Body == nil || loopHasInternalGoto(loop.Body) {
		return sourceLoopPlan{}, false
	}
	postAs, ok := loop.Post.(*ast.AssignStmt)
	if !ok || postAs.Tok != token.ADD_ASSIGN || len(postAs.Lhs) != 1 || len(postAs.Rhs) != 1 {
		return sourceLoopPlan{}, false
	}
	idxID, ok := unparen(postAs.Lhs[0]).(*ast.Ident)
	if !ok {
		return sourceLoopPlan{}, false
	}
	idxObj := info.Uses[idxID]
	if idxObj == nil || !isInteger(idxObj.Type()) {
		return sourceLoopPlan{}, false
	}
	stepID, ok := unparen(postAs.Rhs[0]).(*ast.Ident)
	if !ok {
		return sourceLoopPlan{}, false
	}
	stepObj := info.Uses[stepID]
	if stepObj == nil || !isInteger(stepObj.Type()) || stepObj == idxObj {
		return sourceLoopPlan{}, false
	}
	if boundMutatedOrAddressed(loop.Body, functionBody, info, stepObj) {
		return sourceLoopPlan{}, false
	}
	if !hasDominatingPositiveInitOrGuard(loop, functionBody, info, stepObj, false) {
		return sourceLoopPlan{}, false
	}
	if !bodyOnlyMonotonicallyAdvances(loop.Body, info, idxObj, true) {
		return sourceLoopPlan{}, false
	}
	cond, ok := extractIndexComparison(loop.Cond, info, idxObj)
	if !ok {
		return sourceLoopPlan{}, false
	}
	lhs, rhs, op := unparen(cond.X), unparen(cond.Y), cond.Op
	if id, ok := lhs.(*ast.Ident); !ok || info.Uses[id] != idxObj {
		if id, ok := rhs.(*ast.Ident); !ok || info.Uses[id] != idxObj {
			return sourceLoopPlan{}, false
		}
		rhs = lhs
		op = reverseComparison(op)
	}
	if op != token.LSS {
		return sourceLoopPlan{}, false
	}
	if _, isConst := constantInteger(rhs, info); isConst {
		return sourceLoopPlan{}, true
	}
	if seqObj, isSeq := sequenceLengthBoundObject(rhs, info); isSeq {
		if !loopWritesObjectOnContinuingPath(loop.Body, info, seqObj) && !objectEscapesOrGo(functionBody, info, seqObj) {
			return sourceLoopPlan{}, true
		}
	}
	if bID, ok := rhs.(*ast.Ident); ok {
		if bObj := info.Uses[bID]; bObj != nil && bObj != idxObj && !boundMutatedOrAddressed(loop.Body, functionBody, info, bObj) {
			return sourceLoopPlan{}, true
		}
	}
	return sourceLoopPlan{}, false
}

// planGuardedShrinkingTailLoop proves Rule L2: loops with header `len(s) > 0`
// or `s != ""` where every continuing path strictly shrinks `s` either via:
//   - a guarded `s = s[i:]` dominated by `if i == 0 { return/break }` (time.ParseDuration),
//   - a utf8.DecodeRune*/DecodeLastRune* width subslice `s = s[size:]` / `s = s[:len(s)-size]` (Rule L4), or
//   - a pure tail-returning call `..., s = fn(s, ...)` / `..., rem, err := fn(s, ...); if err != nil { return }; s = rem`
//     (strconv.QuotedPrefix/Unquote, filepath.Match).
func planGuardedShrinkingTailLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Cond == nil || loop.Post != nil || loop.Body == nil || loopHasGoto(loop.Body) {
		return sourceLoopPlan{}, false
	}
	// Collect candidate sequence variables from loop.Cond (s != "" or len(s) > 0).
	var seqObjs []types.Object
	seenSeq := make(map[types.Object]bool)
	ast.Inspect(loop.Cond, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		obj := info.Uses[id]
		if obj == nil || seenSeq[obj] || !isLenSequenceType(obj.Type()) {
			return true
		}
		if condImpliesSeqNonEmpty(loop.Cond, info, obj) {
			seenSeq[obj] = true
			seqObjs = append(seqObjs, obj)
		}
		return true
	})
	for _, seqObj := range seqObjs {
		if objectEscapesOrGo(functionBody, info, seqObj) {
			continue
		}
		// Reject if any assignment to seqObj could grow it (e.g. append or string +).
		mayGrow := false
		ast.Inspect(loop.Body, func(n ast.Node) bool {
			if mayGrow {
				return false
			}
			as, ok := n.(*ast.AssignStmt)
			if !ok {
				return true
			}
			for i, lhs := range as.Lhs {
				id, ok := unparen(lhs).(*ast.Ident)
				if !ok || info.Uses[id] != seqObj {
					continue
				}
				if i < len(as.Rhs) {
					rhs := unparen(as.Rhs[i])
					if _, isAppend := exprIsBuiltinCall(rhs, info, "append"); isAppend {
						mayGrow = true
						return false
					}
					if bin, ok := rhs.(*ast.BinaryExpr); ok && bin.Op == token.ADD {
						mayGrow = true
						return false
					}
				}
			}
			return true
		})
		if mayGrow {
			continue
		}

		// Scan top-level statements in loop.Body for guarded shrink or tail call.
		positiveIdx := make(map[types.Object]bool)
		tailFromCall := make(map[types.Object]bool)
		shrunk := false
		continueBeforeShrink := false
		for _, st := range loop.Body.List {
			if !shrunk && stmtHasContinue(st) {
				// Allow `continue` after shrink, reject before.
				continueBeforeShrink = true
				break
			}
			switch s := st.(type) {
			case *ast.IfStmt:
				if s.Else == nil && blockAlwaysExitsLoop(s.Body) {
					// Record `if i == 0 { return/break }` or `if i <= 0 { return/break }`.
					ast.Inspect(s.Cond, func(n ast.Node) bool {
						if id, ok := n.(*ast.Ident); ok {
							if v := info.Uses[id]; v != nil && isInteger(v.Type()) && condImpliesVarNonPositive(s.Cond, info, v) {
								positiveIdx[v] = true
							}
						}
						return true
					})
				}
			case *ast.AssignStmt:
				// Track multi-return calls taking seqObj: `..., rem, err := fn(seqObj, ...)`.
				if len(s.Rhs) == 1 {
					if call, ok := unparen(s.Rhs[0]).(*ast.CallExpr); ok && callTakesSequenceArg(call, seqObj, info) {
						for _, lhs := range s.Lhs {
							id, ok := unparen(lhs).(*ast.Ident)
							if !ok {
								continue
							}
							obj := info.Defs[id]
							if obj == nil {
								obj = info.Uses[id]
							}
							if obj == nil {
								continue
							}
							if obj == seqObj {
								shrunk = true
							} else if types.Identical(types.Unalias(obj.Type()), types.Unalias(seqObj.Type())) {
								tailFromCall[obj] = true
							}
						}
					}
				}
				if len(s.Lhs) == 1 && len(s.Rhs) == 1 {
					if id, ok := unparen(s.Lhs[0]).(*ast.Ident); ok && info.Uses[id] == seqObj {
						rhs := unparen(s.Rhs[0])
						if isShrinkingSliceExpr(rhs, seqObj, info) {
							shrunk = true
						} else if sl, ok := rhs.(*ast.SliceExpr); ok {
							if xid, ok := unparen(sl.X).(*ast.Ident); ok && info.Uses[xid] == seqObj {
								if sl.Low != nil {
									if lid, ok := unparen(sl.Low).(*ast.Ident); ok {
										lo := info.Uses[lid]
										if positiveIdx[lo] || isUTF8DecodeSizeObj(loop.Body, info, lo) {
											shrunk = true
										}
									}
								}
								if sl.High != nil {
									if bin, ok := unparen(sl.High).(*ast.BinaryExpr); ok && bin.Op == token.SUB {
										if xSeq, ok := sequenceLengthBoundObject(bin.X, info); ok && xSeq == seqObj {
											if rid, ok := unparen(bin.Y).(*ast.Ident); ok {
												ro := info.Uses[rid]
												if positiveIdx[ro] || isUTF8DecodeSizeObj(loop.Body, info, ro) {
													shrunk = true
												}
											}
										}
									}
								}
							}
						} else if rid, ok := rhs.(*ast.Ident); ok && tailFromCall[info.Uses[rid]] {
							shrunk = true
						}
					}
				}
			}
			if shrunk {
				break
			}
		}
		if shrunk && !continueBeforeShrink {
			return sourceLoopPlan{}, true
		}
	}
	return sourceLoopPlan{}, false
}

// planSumOfCursorsLoop proves Rule L3: a headerless `for {}` carrying two
// monotonic cursors (c1 <= b1, c2 <= b2) that advance under `c < b` guards
// with an unconditional `if ... { break/return }` exit (such as filepath.Rel).
func planSumOfCursorsLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Init != nil || loop.Cond != nil || loop.Post != nil ||
		loop.Body == nil || loopHasGoto(loop.Body) || stmtHasContinue(loop.Body) {
		return sourceLoopPlan{}, false
	}
	type cursorPair struct {
		cursor types.Object
		bound  types.Object
	}
	var pairs []cursorPair
	seenCursor := make(map[types.Object]bool)
	hasExitGuard := false
	for _, st := range loop.Body.List {
		ifStmt, ok := st.(*ast.IfStmt)
		if !ok || ifStmt.Else != nil {
			continue
		}
		if blockAlwaysExitsLoop(ifStmt.Body) {
			hasExitGuard = true
			continue
		}
		// Match `if c < b { c++ }`.
		if len(ifStmt.Body.List) != 1 {
			continue
		}
		inc, ok := ifStmt.Body.List[0].(*ast.IncDecStmt)
		if !ok || inc.Tok != token.INC {
			continue
		}
		cid, ok := unparen(inc.X).(*ast.Ident)
		if !ok {
			continue
		}
		cObj := info.Uses[cid]
		if cObj == nil || !isInteger(cObj.Type()) || seenCursor[cObj] {
			continue
		}
		bin, ok := unparen(ifStmt.Cond).(*ast.BinaryExpr)
		if !ok || bin.Op != token.LSS {
			continue
		}
		lx, ok1 := unparen(bin.X).(*ast.Ident)
		rx, ok2 := unparen(bin.Y).(*ast.Ident)
		if !ok1 || !ok2 || info.Uses[lx] != cObj {
			continue
		}
		bObj := info.Uses[rx]
		if bObj == nil || bObj == cObj || !isInteger(bObj.Type()) {
			continue
		}
		if boundMutatedOrAddressed(loop.Body, functionBody, info, bObj) {
			continue
		}
		if !bodyOnlyMonotonicallyAdvances(loop.Body, info, cObj, true) {
			continue
		}
		seenCursor[cObj] = true
		pairs = append(pairs, cursorPair{cursor: cObj, bound: bObj})
	}
	if hasExitGuard && len(pairs) >= 2 {
		return sourceLoopPlan{}, true
	}
	return sourceLoopPlan{}, false
}

// planProgressBreakLoop proves termination of loops whose body unconditionally
// increments a variable by a positive local/constant step and exits via a
// trailing `if v >= limit { break }` guard (such as Knuth's quotient-refinement
// loop in math/bits.Div64).
func planProgressBreakLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Body == nil || loop.Init != nil || loop.Post != nil || loopHasGoto(loop.Body) {
		return sourceLoopPlan{}, false
	}
	stmts := loop.Body.List
	if len(stmts) < 2 {
		return sourceLoopPlan{}, false
	}
	lastIf, ok := stmts[len(stmts)-1].(*ast.IfStmt)
	if !ok || lastIf.Init != nil || lastIf.Else != nil || lastIf.Body == nil || len(lastIf.Body.List) != 1 {
		return sourceLoopPlan{}, false
	}
	br, ok := lastIf.Body.List[0].(*ast.BranchStmt)
	if !ok || br.Tok != token.BREAK || br.Label != nil {
		return sourceLoopPlan{}, false
	}
	cond, ok := lastIf.Cond.(*ast.BinaryExpr)
	if !ok || (cond.Op != token.GEQ && cond.Op != token.GTR) {
		return sourceLoopPlan{}, false
	}
	vIdent, ok := cond.X.(*ast.Ident)
	if !ok {
		return sourceLoopPlan{}, false
	}
	vObj := info.Uses[vIdent]
	if vObj == nil || !isInteger(vObj.Type()) {
		return sourceLoopPlan{}, false
	}
	if _, ok := constantInteger(cond.Y, info); !ok {
		return sourceLoopPlan{}, false
	}
	// Verify an earlier top-level statement unconditionally adds to vObj with no continue before it.
	foundInc := false
	for _, st := range stmts[:len(stmts)-1] {
		hasContinue := false
		ast.Inspect(st, func(n ast.Node) bool {
			if b, ok := n.(*ast.BranchStmt); ok && b.Tok == token.CONTINUE {
				hasContinue = true
				return false
			}
			return !hasContinue
		})
		if hasContinue {
			return sourceLoopPlan{}, false
		}
		if as, ok := st.(*ast.AssignStmt); ok && as.Tok == token.ADD_ASSIGN && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
			if lx, ok := as.Lhs[0].(*ast.Ident); ok && info.Uses[lx] == vObj {
				foundInc = true
			}
		}
	}
	if !foundInc {
		return sourceLoopPlan{}, false
	}
	return sourceLoopPlan{}, true
}

func loopWritesOrEscapesObject(body *ast.BlockStmt, info *types.Info, object types.Object) bool {
	changed := false
	ast.Inspect(body, func(node ast.Node) bool {
		if node == nil || changed {
			return !changed
		}
		switch node := node.(type) {
		case *ast.AssignStmt:
			for _, left := range node.Lhs {
				if identifier, ok := left.(*ast.Ident); ok && info.Uses[identifier] == object {
					changed = true
					return false
				}
			}
		case *ast.IncDecStmt:
			if identifier, ok := node.X.(*ast.Ident); ok && info.Uses[identifier] == object {
				changed = true
				return false
			}
		case *ast.RangeStmt:
			if node.Tok == token.ASSIGN {
				for _, expression := range []ast.Expr{node.Key, node.Value} {
					if identifier, ok := expression.(*ast.Ident); ok && info.Uses[identifier] == object {
						changed = true
						return false
					}
				}
			}
		case *ast.UnaryExpr:
			if node.Op == token.AND {
				if identifier, ok := node.X.(*ast.Ident); ok && info.Uses[identifier] == object {
					changed = true
					return false
				}
			}
		case *ast.GoStmt:
			changed = true
			return false
		}
		return true
	})
	return changed
}

// ConstantInteger extracts a compile-time constant integer value from expression.
func ConstantInteger(expression ast.Expr, info *types.Info) (*big.Int, bool) {
	return constantInteger(expression, info)
}

func constantInteger(expression ast.Expr, info *types.Info) (*big.Int, bool) {
	typeAndValue, ok := info.Types[expression]
	if !ok || typeAndValue.Value == nil || typeAndValue.Value.Kind() != constant.Int {
		return nil, false
	}
	value, ok := new(big.Int).SetString(typeAndValue.Value.ExactString(), 0)
	return value, ok
}

// RangeFuncProtocolPanicProvenIR recognizes compiler-generated protocol
// guards associated with a statically resolved range-function callback.
// User panics remain subject to ordinary panic validation.
func RangeFuncProtocolPanicProvenIR(panicInstruction *mir.Inst, plans map[*mir.Value]mir.FunctionParameterPlan) bool {
	if panicInstruction == nil || panicInstruction.Block == nil || panicInstruction.Operation != mir.OpPanic || len(panicInstruction.Args) != 1 {
		return false
	}
	message, ok := rangeFuncProtocolPanicMessageIR(panicInstruction)
	if !ok || message != "iterator call did not preserve panic" && message != "yield function called after range loop exit" {
		return false
	}
	function := panicInstruction.Block.Function
	for _, plan := range plans {
		if !mir.RangeFuncIteratorStopsOnFalse(plan) || plan.Target == nil {
			continue
		}
		if message == "yield function called after range loop exit" && plan.Target == function && function.Synthetic == "range-over-func yield" && !sourceContainsExplicitPanic(function.Syntax, message) {
			return true
		}
		if message == "iterator call did not preserve panic" && plan.Target.Parent == function && !sourceContainsExplicitPanic(function.Syntax, message) {
			return true
		}
	}
	return false
}

func rangeFuncProtocolPanicMessageIR(panicInstruction *mir.Inst) (string, bool) {
	if panicInstruction == nil || panicInstruction.Block == nil || len(panicInstruction.Args) != 1 {
		return "", false
	}
	function := panicInstruction.Block.Function
	value := function.Value(panicInstruction.Args[0])
	for value != nil && value.Kind == mir.ValInstr && value.Def != nil &&
		(value.Def.Operation == mir.OpMakeInterface || value.Def.Operation == mir.OpChangeInterface || value.Def.Operation == mir.OpChangeType) && len(value.Def.Args) == 1 {
		value = function.Value(value.Def.Args[0])
	}
	if value == nil || value.Kind != mir.ValConst || value.Const == nil || value.Const.Kind() != constant.String {
		return "", false
	}
	return constant.StringVal(value.Const), true
}

// IsRangeFuncProtocolPanicArgumentIR reports whether value is used exclusively
// as the argument to a proven range-over-func protocol panic.
func IsRangeFuncProtocolPanicArgumentIR(value *mir.Value, plans map[*mir.Value]mir.FunctionParameterPlan) bool {
	if value == nil || value.Function == nil || len(value.Users) == 0 {
		return false
	}
	found := false
	for _, referrer := range value.Users {
		if referrer == nil || referrer.Operation != mir.OpPanic || len(referrer.Args) != 1 || referrer.Args[0] != value.ID || !RangeFuncProtocolPanicProvenIR(referrer, plans) {
			return false
		}
		found = true
	}
	return found
}

func sourceContainsExplicitPanic(syntax ast.Node, message string) bool {
	if syntax == nil || message == "" {
		return false
	}
	found := false
	ast.Inspect(syntax, func(node ast.Node) bool {
		call, ok := node.(*ast.CallExpr)
		if !ok {
			return true
		}
		identifier, ok := call.Fun.(*ast.Ident)
		if !ok || identifier.Name != "panic" || len(call.Args) != 1 {
			return true
		}
		literal, ok := call.Args[0].(*ast.BasicLit)
		if !ok || literal.Kind != token.STRING {
			return true
		}
		value, err := strconv.Unquote(literal.Value)
		found = found || err == nil && value == message
		return true
	})
	return found
}

const (
	// IterNumClassicMaxIterations is the maximum constant iteration count kept
	// on classic portable BPF loops when estimated work also fits in
	// IterNumClassicMaxWork.
	IterNumClassicMaxIterations = 64
	// IterNumClassicMaxWork is the maximum estimated instruction budget
	// (iterations * bodyInsns) kept on classic portable BPF loops.
	IterNumClassicMaxWork = 2048
	// IterNumMaxBound is the maximum inclusive upper bound accepted for
	// open-coded bpf_iter_num lowering.
	IterNumMaxBound = 1_000_000
)

// HasIterNumBTF reports whether spec defines struct bpf_iter_num (size 8)
// and the three open-coded numeric iterator kfuncs, and whether kind permits
// kfunc numeric iterators.
func HasIterNumBTF(spec *btf.Spec, kind ebpf.ProgramType) bool {
	if spec == nil {
		return false
	}
	switch kind {
	case ebpf.UnspecifiedProgram, ebpf.RawTracepoint, ebpf.RawTracepointWritable:
		return false
	}
	var iterStruct *btf.Struct
	if err := spec.TypeByName(mir.BPFIterNumStructName, &iterStruct); err != nil || iterStruct.Size != 8 {
		return false
	}
	for _, symbol := range []string{
		mir.BPFIterNumNewKfunc,
		mir.BPFIterNumNextKfunc,
		mir.BPFIterNumDestroyKfunc,
	} {
		var fn *btf.Func
		if err := spec.TypeByName(symbol, &fn); err != nil {
			return false
		}
	}
	return true
}

// PlanIterNumLoopsIR selects eligible large or runtime-bounded counted loops
// across module for open-coded bpf_iter_num lowering when kernelBTF and kind
// support Linux >= 6.4 numeric iterators.
func PlanIterNumLoopsIR(module *mir.Module, analyses map[*mir.Func]*mir.FunctionAnalysis, kernelBTF *btf.Spec, kind ebpf.ProgramType) error {
	if module == nil {
		return nil
	}
	hasBTF := HasIterNumBTF(kernelBTF, kind)
	if !hasBTF {
		return nil
	}
	for _, fn := range module.Functions {
		var analysis *mir.FunctionAnalysis
		if analyses != nil {
			analysis = analyses[fn]
		}
		loops, err := PlanFunctionIterNumLoopsIR(fn, analysis, hasBTF)
		if err != nil {
			return err
		}
		if len(loops) == 0 {
			continue
		}
		if module.IterNumLoops == nil {
			module.IterNumLoops = make(map[*mir.Block]*mir.IterNumLoop, len(loops))
		}
		for header, loop := range loops {
			module.IterNumLoops[header] = loop
		}
		module.UsesIterNum = true
	}
	return nil
}

// PlanFunctionIterNumLoopsIR analyzes a single MIR function and returns any
// natural ascending counted loops selected for open-coded bpf_iter_num
// lowering, keyed by loop header block.
func PlanFunctionIterNumLoopsIR(function *mir.Func, analysis *mir.FunctionAnalysis, hasIterNumBTF bool) (map[*mir.Block]*mir.IterNumLoop, error) {
	if function == nil || len(function.Blocks) == 0 || !hasIterNumBTF {
		return nil, nil
	}
	dominates := iterNumDominatesFunc(function)
	var selected map[*mir.Block]*mir.IterNumLoop

	for _, header := range function.Blocks {
		if header == nil || len(header.Predecessors) < 2 || len(header.Instructions) < 2 {
			continue
		}
		var backEdges, entryPreds []*mir.Block
		for _, pred := range header.Predecessors {
			if pred == nil {
				continue
			}
			if dominates(header, pred) {
				backEdges = append(backEdges, pred)
			} else {
				entryPreds = append(entryPreds, pred)
			}
		}
		if len(backEdges) != 1 || len(entryPreds) != 1 {
			continue
		}
		latch := backEdges[0]
		preheader := entryPreds[0]

		bodyBlocks, ok := naturalLoopBodyBlocks(header, latch, dominates)
		if !ok {
			continue
		}

		loop, ok := matchIterNumCountedLoop(function, header, preheader, latch, bodyBlocks, analysis)
		if !ok {
			continue
		}

		if selected == nil {
			selected = make(map[*mir.Block]*mir.IterNumLoop)
		}
		selected[header] = loop
	}
	return selected, nil
}

func iterNumDominatesFunc(function *mir.Func) func(dom, target *mir.Block) bool {
	if function == nil || len(function.Blocks) == 0 {
		return func(_, _ *mir.Block) bool { return false }
	}
	// Use precomputed dominator intervals when available.
	if function.Blocks[0].DomPost() > 0 {
		return func(dom, target *mir.Block) bool {
			return dom.Dominates(target)
		}
	}
	// Fallback reachability-based dominance check for lightweight synthetic MIR.
	entry := function.Blocks[0]
	return func(dom, target *mir.Block) bool {
		if dom == nil || target == nil {
			return false
		}
		if dom == target {
			return true
		}
		if dom == entry {
			return true
		}
		if target == entry {
			return false
		}
		visited := make(map[*mir.Block]bool, len(function.Blocks))
		visited[entry] = true
		queue := []*mir.Block{entry}
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			for _, succ := range cur.Successors {
				if succ == nil || succ == dom || visited[succ] {
					continue
				}
				if succ == target {
					return false
				}
				visited[succ] = true
				queue = append(queue, succ)
			}
		}
		return true
	}
}

func naturalLoopBodyBlocks(header, latch *mir.Block, dominates func(*mir.Block, *mir.Block) bool) (map[*mir.Block]bool, bool) {
	bodyBlocks := map[*mir.Block]bool{header: true}
	if latch != header {
		bodyBlocks[latch] = true
		worklist := []*mir.Block{latch}
		for len(worklist) > 0 {
			cur := worklist[len(worklist)-1]
			worklist = worklist[:len(worklist)-1]
			for _, pred := range cur.Predecessors {
				if pred == nil || bodyBlocks[pred] {
					continue
				}
				if !dominates(header, pred) {
					return nil, false
				}
				bodyBlocks[pred] = true
				worklist = append(worklist, pred)
			}
		}
	}
	return bodyBlocks, true
}

func matchIterNumCountedLoop(
	function *mir.Func,
	header, preheader, latch *mir.Block,
	bodyBlocks map[*mir.Block]bool,
	analysis *mir.FunctionAnalysis,
) (*mir.IterNumLoop, bool) {
	term := header.Instructions[len(header.Instructions)-1]
	if term == nil || term.Operation != mir.OpIf || len(term.Targets) != 2 || len(term.Args) != 1 {
		return nil, false
	}
	condVal := function.Value(term.Args[0])
	if condVal == nil || condVal.Def == nil || condVal.Def.Block != header ||
		condVal.Def.Operation != mir.OpBinOp || len(condVal.Def.Args) != 2 {
		return nil, false
	}
	condInst := condVal.Def
	if len(condVal.Users) != 1 || condVal.Users[0] != term {
		return nil, false
	}

	// Header must contain only OpPhi nodes, condInst, and the terminating OpIf
	// so replacing the header condition with bpf_iter_num_next never skips side effects.
	phis := make(map[mir.ValueID]*mir.Inst)
	for _, inst := range header.Instructions {
		if inst == nil {
			return nil, false
		}
		switch {
		case inst.Operation == mir.OpPhi:
			phis[inst.ID] = inst
		case inst == condInst || inst == term:
		default:
			return nil, false
		}
	}

	// Match induction variable phi and loop-invariant end bound in condInst.
	var indexPhi *mir.Inst
	var endID mir.ValueID
	cmpOp := condInst.Token
	if phi, ok := phis[condInst.Args[0]]; ok && !iterNumDefinedInBlocks(function, condInst.Args[1], bodyBlocks) {
		indexPhi = phi
		endID = condInst.Args[1]
	} else if phi, ok := phis[condInst.Args[1]]; ok && !iterNumDefinedInBlocks(function, condInst.Args[0], bodyBlocks) {
		indexPhi = phi
		endID = condInst.Args[0]
		cmpOp = reverseComparison(cmpOp)
	} else {
		return nil, false
	}

	var body, exit *mir.Block
	var endInclusive bool
	switch cmpOp {
	case token.LSS:
		body, exit, endInclusive = term.Targets[0], term.Targets[1], false
	case token.LEQ:
		body, exit, endInclusive = term.Targets[0], term.Targets[1], true
	case token.GEQ:
		body, exit, endInclusive = term.Targets[1], term.Targets[0], false
	case token.GTR:
		body, exit, endInclusive = term.Targets[1], term.Targets[0], true
	default:
		return nil, false
	}
	if body == nil || exit == nil || !bodyBlocks[body] || bodyBlocks[exit] {
		return nil, false
	}
	if !isInteger(indexPhi.Type) {
		return nil, false
	}

	// Verify indexPhi takes loop-invariant Start from preheader and (i + 1) from latch.
	var startID, stepID mir.ValueID
	for _, edge := range indexPhi.PhiEdges {
		switch edge.Pred {
		case preheader:
			startID = edge.Value
		case latch:
			stepID = edge.Value
		default:
			return nil, false
		}
	}
	if startID == mir.NoValue || stepID == mir.NoValue || iterNumDefinedInBlocks(function, startID, bodyBlocks) {
		return nil, false
	}
	stepVal := function.Value(stepID)
	if stepVal == nil || stepVal.Def == nil || stepVal.Def.Block == nil || !bodyBlocks[stepVal.Def.Block] {
		return nil, false
	}
	stepInst := stepVal.Def
	if stepInst.Operation != mir.OpBinOp || stepInst.Token != token.ADD || len(stepInst.Args) != 2 {
		return nil, false
	}
	var stepDeltaID mir.ValueID
	switch {
	case stepInst.Args[0] == indexPhi.ID:
		stepDeltaID = stepInst.Args[1]
	case stepInst.Args[1] == indexPhi.ID:
		stepDeltaID = stepInst.Args[0]
	default:
		return nil, false
	}
	stepDelta, isConstStep := mir.ConstantInt64(function, stepDeltaID)
	if !isConstStep || stepDelta != 1 {
		return nil, false
	}

	// IndexValue must not escape the loop body (bpf_iter_num_next returning NULL
	// does not assign the terminal bound value into IndexValue).
	indexVal := function.Value(indexPhi.ID)
	if indexVal == nil {
		return nil, false
	}
	for _, user := range indexVal.Users {
		if user == nil || user.Block == nil || !bodyBlocks[user.Block] {
			return nil, false
		}
	}

	// Do not transform loops that register defers inside the loop body.
	for b := range bodyBlocks {
		for _, inst := range b.Instructions {
			if inst != nil && inst.Operation == mir.OpDefer {
				return nil, false
			}
		}
	}

	// Prove 0 <= start <= IterNumMaxBound and 0 <= effectiveEnd <= IterNumMaxBound,
	// without wrapping indexPhi.Type.
	startMin, startMax, startConst, startOK := iterNumValueRange(function, startID, term, preheader, analysis)
	endMin, endMax, endConst, endOK := iterNumValueRange(function, endID, term, preheader, analysis)
	if !startOK || !endOK || startMin < 0 || endMin < 0 || startMax > IterNumMaxBound {
		return nil, false
	}
	effEndMax := endMax
	if endInclusive {
		effEndMax++
	}
	if effEndMax > IterNumMaxBound {
		return nil, false
	}
	idxRange := fullRange(indexPhi.Type)
	if idxRange.Max != nil && idxRange.Max.IsInt64() && effEndMax > idxRange.Max.Int64() {
		return nil, false
	}

	// Hybrid selection threshold: keep small constant loops on classic portable BPF.
	bodyInsns := estimateIterNumBodyInsns(bodyBlocks, header)
	if startConst && endConst {
		effEnd := endMax
		if endInclusive {
			effEnd++
		}
		iters := effEnd - startMin
		if iters < 0 {
			iters = 0
		}
		if iters <= IterNumClassicMaxIterations && iters*bodyInsns <= IterNumClassicMaxWork {
			return nil, false
		}
	}

	return &mir.IterNumLoop{
		Header:       header,
		Preheader:    preheader,
		Body:         body,
		Exit:         exit,
		Latch:        latch,
		IndexValue:   indexPhi.ID,
		IndexType:    indexPhi.Type,
		Start:        startID,
		End:          endID,
		EndInclusive: endInclusive,
		CondInst:     condInst,
		StepInst:     stepInst,
		BodyBlocks:   bodyBlocks,
	}, true
}

func iterNumDefinedInBlocks(function *mir.Func, id mir.ValueID, blocks map[*mir.Block]bool) bool {
	val := function.Value(id)
	return val != nil && val.Def != nil && val.Def.Block != nil && blocks[val.Def.Block]
}

func iterNumValueRange(
	function *mir.Func,
	id mir.ValueID,
	headerTerm *mir.Inst,
	preheader *mir.Block,
	analysis *mir.FunctionAnalysis,
) (minVal, maxVal int64, isConst, ok bool) {
	if c, constantOK := mir.ConstantInt64(function, id); constantOK {
		return c, c, true, true
	}
	var lo, hi int64
	haveRange := false
	tighten := func(rMin, rMax int64) {
		if !haveRange {
			lo, hi, haveRange = rMin, rMax, true
			return
		}
		if rMin > lo {
			lo = rMin
		}
		if rMax < hi {
			hi = rMax
		}
	}
	if analysis != nil {
		var checkInsts []*mir.Inst
		if headerTerm != nil {
			checkInsts = append(checkInsts, headerTerm)
		}
		if preheader != nil && len(preheader.Instructions) > 0 {
			checkInsts = append(checkInsts, preheader.Instructions[len(preheader.Instructions)-1])
		}
		for _, inst := range checkInsts {
			state, exists := analysis.StateBeforeIR[inst]
			if !exists {
				continue
			}
			r := mir.RangeOfValueIR(function, id, state)
			if r.Min != nil && r.Max != nil && r.Min.IsInt64() && r.Max.IsInt64() {
				tighten(r.Min.Int64(), r.Max.Int64())
			}
		}
	}
	if val := function.Value(id); val != nil {
		if r := fullRange(val.Type); r.Min != nil && r.Max != nil && r.Min.IsInt64() && r.Max.IsInt64() {
			tighten(r.Min.Int64(), r.Max.Int64())
		}
		if val.Def != nil {
			switch val.Def.Operation {
			case mir.OpBinOp:
				if val.Def.Token == token.AND && len(val.Def.Args) == 2 {
					if m, mOK := mir.ConstantInt64(function, val.Def.Args[1]); mOK && m >= 0 {
						tighten(0, m)
					} else if m, mOK := mir.ConstantInt64(function, val.Def.Args[0]); mOK && m >= 0 {
						tighten(0, m)
					}
				}
			case mir.OpConvert, mir.OpChangeType:
				if len(val.Def.Args) == 1 {
					if src := function.Value(val.Def.Args[0]); src != nil {
						if r := fullRange(src.Type); r.Min != nil && r.Max != nil && r.Min.IsInt64() && r.Max.IsInt64() && r.Min.Int64() >= 0 {
							tighten(r.Min.Int64(), r.Max.Int64())
						}
					}
				}
			}
		}
	}
	if !haveRange || lo > hi {
		return 0, 0, false, false
	}
	return lo, hi, lo == hi, true
}

func estimateIterNumBodyInsns(bodyBlocks map[*mir.Block]bool, header *mir.Block) int64 {
	var mirOps int64
	for b := range bodyBlocks {
		if b == header || b == nil {
			continue
		}
		for _, inst := range b.Instructions {
			if inst == nil || inst.Operation == mir.OpPhi {
				continue
			}
			mirOps++
		}
	}
	if mirOps < 1 {
		mirOps = 1
	}
	return mirOps * 4
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Control flow and loops
//
// if, short-circuit boolean expressions, switch, break, continue, labels, goto, and
// fallthrough lower through the SSA control-flow graph.
//
// Canonical for loops use a zero-based induction variable incremented by one against a
// stable < bound of the same integer type. range is supported over integers, fixed
// arrays (preserving copy semantics and Go's constant-length index-only evaluation
// rule), pointers to arrays, and fixed-backed slices.
//
//	func sumBytes(buf [16]byte, n uint32) uint32 {
//		if n > 16 {
//			n = 16
//		}
//		var sum uint32
//		for i := uint32(0); i < n; i++ { // valid: canonical bounded loop
//			sum += uint32(buf[i])
//		}
//		return sum
//	}
//
//	func unboundedLoop(x uint32) uint32 {
//		for x > 0 { // invalid: cannot be proven safe (no canonical bound)
//			x--
//		}
//		return x
//	}
//
// Acyclic defer statements are supported for direct scalar subprogram calls and XDP or
// TC packet accesses. Deferred arguments evaluate at the defer site and execute in LIFO
// order on every normal return.
package internal

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"math/big"
	"strconv"
)

// sourceLoopPlan records the termination proof shared by semantic validation
// and resource planners. A static maximum is required when a loop determines
// storage capacity; a dynamic bound can still be valid for ordinary BPF code.
type sourceLoopPlan struct {
	maximumIterations int
	hasStaticMaximum  bool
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
	if start.Cmp(indexRange.min) < 0 || start.Cmp(indexRange.max) > 0 {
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
		if bound.Cmp(indexRange.min) < 0 || bound.Cmp(indexRange.max) > 0 {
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
			return !loopWritesOrEscapesObject(loop.Body, info, seqObj)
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
			if bObj := info.Uses[bID]; bObj != nil && bObj != postObj && !loopWritesOrEscapesObject(loop.Body, info, bObj) {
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
	if startConst && (start.Cmp(indexRange.min) < 0 || start.Cmp(indexRange.max) > 0) {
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
		if bound.Cmp(indexRange.min) < 0 || bound.Cmp(indexRange.max) > 0 {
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
	if final.Cmp(indexRange.min) < 0 || final.Cmp(indexRange.max) > 0 {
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
				return shObj != nil && shObj != obj && !loopWritesOrEscapesObject(loop.Body, info, shObj)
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
	if loop == nil || info == nil || loop.Body == nil || loop.Init != nil || loop.Post != nil || loopHasGoto(loop.Body) {
		return sourceLoopPlan{}, false
	}
	var seqObj types.Object
	var findLenGuard func(expr ast.Expr) bool
	findLenGuard = func(expr ast.Expr) bool {
		bin, ok := expr.(*ast.BinaryExpr)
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
		lhs, rhs, op := bin.X, bin.Y, bin.Op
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
		if (op == token.GTR && c.Sign() >= 0) || (op == token.GEQ && c.Sign() >= 1) {
			seqObj = obj
			return true
		}
		return false
	}
	if !findLenGuard(loop.Cond) || seqObj == nil {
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
		// Left-shrink: s = s[low:] (low >= 1 or positive integer step).
		if sl.Low != nil && sl.High == nil {
			if low, ok := constantInteger(sl.Low, info); ok {
				return low.Sign() >= 1
			}
			if bin, ok := sl.Low.(*ast.BinaryExpr); ok && bin.Op == token.ADD {
				if c, okC := constantInteger(bin.Y, info); okC && c.Sign() >= 1 {
					return true
				}
				if c, okC := constantInteger(bin.X, info); okC && c.Sign() >= 1 {
					return true
				}
			}
			if id, ok := sl.Low.(*ast.Ident); ok {
				if obj := info.Uses[id]; obj != nil && isInteger(obj.Type()) {
					return true
				}
			}
		}
		// Right-shrink: s = s[:len(s)-k] or s = s[:len(s)-w].
		if sl.Low == nil && sl.High != nil {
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
		if !ok || as.Tok != token.ASSIGN || len(as.Lhs) != len(as.Rhs) {
			return false
		}
		for i, lhsExpr := range as.Lhs {
			lhs, ok := unparen(lhsExpr).(*ast.Ident)
			if ok && info.Uses[lhs] == seqObj && isShrinkSliceRHS(as.Rhs[i]) {
				return true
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

// planBodyIndexProgressLoop proves loops with a comparison guard on an index
// variable (for i < bound { ... } or for i >= 0 { ... }) where every
// non-exiting path through loop.Body monotonically advances i toward the bound.
func planBodyIndexProgressLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	if loop == nil || info == nil || loop.Body == nil || loop.Post != nil || loopHasGoto(loop.Body) {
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
			} else if _, ok := sequenceLengthBoundObject(rhs, info); ok {
				cands = append(cands, cand{obj: obj, ascending: true})
			} else if bID, ok := rhs.(*ast.Ident); ok {
				if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !loopWritesOrEscapesObject(loop.Body, info, bObj) {
					cands = append(cands, cand{obj: obj, ascending: true})
				}
			}
		case token.GEQ:
			if c, ok := constantInteger(rhs, info); ok && c.Sign() >= 0 {
				cands = append(cands, cand{obj: obj, ascending: false})
			} else if bID, ok := rhs.(*ast.Ident); ok {
				if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !loopWritesOrEscapesObject(loop.Body, info, bObj) {
					cands = append(cands, cand{obj: obj, ascending: false})
				}
			}
		case token.GTR:
			if c, ok := constantInteger(rhs, info); ok && c.Cmp(big.NewInt(-1)) >= 0 {
				cands = append(cands, cand{obj: obj, ascending: false})
			} else if bID, ok := rhs.(*ast.Ident); ok {
				if bObj := info.Uses[bID]; bObj != nil && bObj != obj && !loopWritesOrEscapesObject(loop.Body, info, bObj) {
					cands = append(cands, cand{obj: obj, ascending: false})
				}
			}
		}
	}
	if loop.Cond == nil && len(loop.Body.List) >= 2 {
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
	visitCond(loop.Cond)
	for _, c := range cands {
		isProgressStmt := func(st ast.Stmt) bool {
			if inc, ok := st.(*ast.IncDecStmt); ok {
				if id, ok := inc.X.(*ast.Ident); ok && info.Uses[id] == c.obj {
					return (c.ascending && inc.Tok == token.INC) || (!c.ascending && inc.Tok == token.DEC)
				}
			}
			if as, ok := st.(*ast.AssignStmt); ok && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
				if id, ok := as.Lhs[0].(*ast.Ident); ok && info.Uses[id] == c.obj {
					if c.ascending && as.Tok == token.ADD_ASSIGN {
						if k, ok := constantInteger(as.Rhs[0], info); ok {
							return k.Sign() >= 1
						}
						if rid, ok := as.Rhs[0].(*ast.Ident); ok {
							if ro := info.Uses[rid]; ro != nil && isInteger(ro.Type()) {
								return true
							}
						}
					}
					if !c.ascending && as.Tok == token.SUB_ASSIGN {
						if k, ok := constantInteger(as.Rhs[0], info); ok {
							return k.Sign() >= 1
						}
						if rid, ok := as.Rhs[0].(*ast.Ident); ok {
							if ro := info.Uses[rid]; ro != nil && isInteger(ro.Type()) {
								return true
							}
						}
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

func constantInteger(expression ast.Expr, info *types.Info) (*big.Int, bool) {
	typeAndValue, ok := info.Types[expression]
	if !ok || typeAndValue.Value == nil || typeAndValue.Value.Kind() != constant.Int {
		return nil, false
	}
	value, ok := new(big.Int).SetString(typeAndValue.Value.ExactString(), 0)
	return value, ok
}

// rangeFuncIteratorStopsOnFalseIR proves that an iterator returns along every
// path where a yield call returns false. Unsupported boolean transformations,
// callback reuse, and cyclic false paths are rejected.
func rangeFuncIteratorStopsOnFalseIR(plan FunctionParameterPlanIR) bool {
	if plan.Parameter == nil || plan.Parameter.Function == nil || len(plan.Calls) == 0 {
		return false
	}
	function := plan.Parameter.Function
	callBlocks := make(map[*BlockIR]bool, len(plan.Calls))
	for _, call := range plan.Calls {
		if call == nil || call.Block == nil || !isBool(call.Type) || call.ID == NoValue {
			return false
		}
		callBlocks[call.Block] = true
	}
	for _, call := range plan.Calls {
		value := function.Value(call.ID)
		if value == nil || len(value.Users) == 0 {
			return false
		}
		falseSuccessors := make([]*BlockIR, 0, 1)
		for _, user := range value.Users {
			if user == nil {
				return false
			}
			switch user.Operation {
			case IROpIf:
				if len(user.Args) == 1 && user.Args[0] == call.ID && len(user.Targets) == 2 {
					falseSuccessors = append(falseSuccessors, user.Targets[1])
				} else {
					return false
				}
			case IROpUnOp:
				if user.Token != token.NOT || len(user.Args) != 1 || user.Args[0] != call.ID || user.ID == NoValue {
					return false
				}
				negated := function.Value(user.ID)
				if negated == nil || len(negated.Users) == 0 {
					return false
				}
				for _, condition := range negated.Users {
					if condition == nil || condition.Operation != IROpIf || len(condition.Args) != 1 ||
						condition.Args[0] != user.ID || len(condition.Targets) != 2 {
						return false
					}
					falseSuccessors = append(falseSuccessors, condition.Targets[0])
				}
			default:
				return false
			}
		}
		if len(falseSuccessors) != 1 || !allPathsReturnBeforeCallbackIR(falseSuccessors[0], callBlocks, make(map[*BlockIR]bool), make(map[*BlockIR]bool)) {
			return false
		}
	}
	return true
}

func allPathsReturnBeforeCallbackIR(block *BlockIR, callbackBlocks, visiting, complete map[*BlockIR]bool) bool {
	if block == nil || callbackBlocks[block] || visiting[block] {
		return false
	}
	if complete[block] {
		return true
	}
	visiting[block] = true
	defer delete(visiting, block)
	if len(block.Instructions) == 0 {
		return false
	}
	if block.Instructions[len(block.Instructions)-1].Operation == IROpReturn {
		complete[block] = true
		return true
	}
	if len(block.Successors) == 0 {
		return false
	}
	for _, successor := range block.Successors {
		if !allPathsReturnBeforeCallbackIR(successor, callbackBlocks, visiting, complete) {
			return false
		}
	}
	complete[block] = true
	return true
}

// rangeFuncProtocolPanicProvenIR recognizes compiler-generated protocol
// guards associated with a statically resolved range-function callback.
// User panics remain subject to ordinary panic validation.
func rangeFuncProtocolPanicProvenIR(panicInstruction *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	if panicInstruction == nil || panicInstruction.Block == nil || panicInstruction.Operation != IROpPanic || len(panicInstruction.Args) != 1 {
		return false
	}
	message, ok := rangeFuncProtocolPanicMessageIR(panicInstruction)
	if !ok || message != "iterator call did not preserve panic" && message != "yield function called after range loop exit" {
		return false
	}
	function := panicInstruction.Block.Function
	for _, plan := range plans {
		if !rangeFuncIteratorStopsOnFalseIR(plan) || plan.Target == nil {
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

func rangeFuncProtocolPanicMessageIR(panicInstruction *InstructionIR) (string, bool) {
	if panicInstruction == nil || panicInstruction.Block == nil || len(panicInstruction.Args) != 1 {
		return "", false
	}
	function := panicInstruction.Block.Function
	value := function.Value(panicInstruction.Args[0])
	for value != nil && value.Kind == ValInstr && value.Def != nil &&
		(value.Def.Operation == IROpMakeInterface || value.Def.Operation == IROpChangeInterface || value.Def.Operation == IROpChangeType) && len(value.Def.Args) == 1 {
		value = function.Value(value.Def.Args[0])
	}
	if value == nil || value.Kind != ValConst || value.Const == nil || value.Const.Kind() != constant.String {
		return "", false
	}
	return constant.StringVal(value.Const), true
}

func isRangeFuncProtocolPanicArgumentIR(value *ValueIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	if value == nil || value.Function == nil || len(value.Users) == 0 {
		return false
	}
	found := false
	for _, referrer := range value.Users {
		if referrer == nil || referrer.Operation != IROpPanic || len(referrer.Args) != 1 || referrer.Args[0] != value.ID || !rangeFuncProtocolPanicProvenIR(referrer, plans) {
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

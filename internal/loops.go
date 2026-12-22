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
	start, ok := constantInteger(init.Rhs[0], info)
	if !ok {
		return loopInductionPlan{}, false
	}
	indexObject := info.Defs[identifier]
	if indexObject == nil || !isInteger(indexObject.Type()) {
		return loopInductionPlan{}, false
	}
	indexRange := fullRange(indexObject.Type())
	if start.Cmp(indexRange.min) < 0 || start.Cmp(indexRange.max) > 0 {
		return loopInductionPlan{}, false
	}
	condition, ok := loop.Cond.(*ast.BinaryExpr)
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
	stringLengthBound := false
	if object, stringBound := stringLengthBoundObject(boundExpression, info); stringBound {
		boundObject = object
		stringLengthBound = true
	} else if boundIdentifier, ok := boundExpression.(*ast.Ident); ok {
		boundObject = info.Uses[boundIdentifier]
	}
	if boundObject == nil || boundObject == indexObject ||
		stringLengthBound && !types.Identical(types.Unalias(indexObject.Type()), types.Typ[types.Int]) ||
		!stringLengthBound && !types.Identical(boundObject.Type(), indexObject.Type()) {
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

func stringLengthBoundObject(expression ast.Expr, info *types.Info) (types.Object, bool) {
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
	if !ok || !isStringType(object.Type()) || variable.Pkg() != nil && variable.Pkg().Scope().Lookup(variable.Name()) == variable {
		return nil, false
	}
	return object, true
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

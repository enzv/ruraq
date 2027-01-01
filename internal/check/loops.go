// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"go/constant"
	"go/token"
	"go/types"
	"math"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
)

// LoopPlan records the termination proof shared by semantic validation
// and resource planners. A static maximum is required when a loop determines
// storage capacity; a dynamic bound can still be valid for ordinary BPF code.
type LoopPlan = mir.LoopPlan

// NaturalLoop describes a natural loop in MIR CFG and its termination proof.
type NaturalLoop struct {
	Header       *mir.Block
	Preheaders   []*mir.Block
	Latches      []*mir.Block
	BodyBlocks   map[*mir.Block]bool
	Plan         LoopPlan
	Proven       bool
	HasInduction bool
	IndexPhi     *mir.Inst
	Start        mir.ValueID
	Bound        mir.ValueID
	Step         int64
	HasConstStep bool
	Ascending    bool
	EndInclusive bool
}

type loopGuard struct {
	lhs   mir.ValueID
	rhs   mir.ValueID
	op    token.Token
	block *mir.Block
	term  *mir.Inst
}

type loopPlanQuery struct {
	fn        *mir.Func
	analysis  *mir.FunctionAnalysis
	dominates func(*mir.Block, *mir.Block) bool
	loops     map[*mir.Block]*NaturalLoop
	reducible map[*mir.Block]bool
	active    map[*mir.Block]bool
	done      map[*mir.Block]bool
}

func newLoopPlanQuery(function *mir.Func, analysis *mir.FunctionAnalysis) *loopPlanQuery {
	dominates := iterNumDominatesFunc(function)
	q := &loopPlanQuery{
		fn:        function,
		analysis:  analysis,
		dominates: dominates,
		loops:     make(map[*mir.Block]*NaturalLoop),
		reducible: make(map[*mir.Block]bool),
		active:    make(map[*mir.Block]bool),
		done:      make(map[*mir.Block]bool),
	}
	for _, header := range function.Blocks {
		if header == nil || len(header.Predecessors) < 2 {
			continue
		}
		var latches, preheaders []*mir.Block
		for _, pred := range header.Predecessors {
			if pred == nil {
				continue
			}
			if dominates(header, pred) {
				latches = append(latches, pred)
			} else {
				preheaders = append(preheaders, pred)
			}
		}
		if len(latches) == 0 {
			continue
		}
		bodyBlocks := map[*mir.Block]bool{header: true}
		reducible := true
		for _, latch := range latches {
			part, ok := naturalLoopBodyBlocks(header, latch, dominates)
			if !ok {
				reducible = false
				break
			}
			for b := range part {
				bodyBlocks[b] = true
			}
		}
		q.loops[header] = &NaturalLoop{
			Header:     header,
			Preheaders: preheaders,
			Latches:    latches,
			BodyBlocks: bodyBlocks,
		}
		q.reducible[header] = reducible
	}
	return q
}

func (q *loopPlanQuery) prove(header *mir.Block) *NaturalLoop {
	if q == nil || header == nil {
		return nil
	}
	nl := q.loops[header]
	if nl == nil || q.done[header] {
		return nl
	}
	if q.active[header] {
		// Active cycle across mutually dependent loop/sequence bound queries:
		// return conservative unknown without reentering proveNaturalLoop.
		return nil
	}
	q.active[header] = true
	defer delete(q.active, header)
	if q.reducible[header] {
		proveNaturalLoop(q.fn, nl, q.dominates, q.analysis, q)
	}
	q.done[header] = true
	return nl
}

// PlanFunctionLoopsIR discovers every natural loop in function and runs
// MIR CFG termination proofs under a single query-scoped cycle guard.
func PlanFunctionLoopsIR(function *mir.Func, analysis *mir.FunctionAnalysis) map[*mir.Block]*NaturalLoop {
	if function == nil || len(function.Blocks) == 0 {
		return nil
	}
	q := newLoopPlanQuery(function, analysis)
	for _, header := range function.Blocks {
		if q.loops[header] != nil {
			q.prove(header)
		}
	}
	return q.loops
}

// ValidateFunctionLoopsIR verifies that every reachable natural loop in fn
// has a valid MIR CFG termination proof.
func ValidateFunctionLoopsIR(fset *token.FileSet, fn *mir.Func, analysis *mir.FunctionAnalysis) error {
	if fn == nil || len(fn.Blocks) == 0 {
		return nil
	}
	loops := PlanFunctionLoopsIR(fn, analysis)
	for _, header := range fn.Blocks {
		nl, ok := loops[header]
		if !ok || nl.Proven {
			continue
		}
		if loopHasFusedLPMLookup(fn, nl.BodyBlocks) || loopHasMapRangeNext(nl.BodyBlocks) || loopHasChannelRangeRecv(nl.BodyBlocks) {
			continue
		}
		pos := loopDiagnosticPos(fn, nl)
		return semanticError(fset, pos, rejectProof, "cannot prove loop termination for this for-loop form")
	}
	return nil
}

func loopDiagnosticPos(fn *mir.Func, nl *NaturalLoop) token.Pos {
	if nl != nil && nl.Header != nil {
		for _, inst := range nl.Header.Instructions {
			if inst != nil && inst.Position.IsValid() {
				return inst.Position
			}
		}
		for b := range nl.BodyBlocks {
			for _, inst := range b.Instructions {
				if inst != nil && inst.Position.IsValid() {
					return inst.Position
				}
			}
		}
	}
	if fn != nil {
		return fn.Pos
	}
	return token.NoPos
}

func loopHasFusedLPMLookup(fn *mir.Func, bodyBlocks map[*mir.Block]bool) bool {
	for b := range bodyBlocks {
		for _, inst := range b.Instructions {
			if inst != nil && inst.Operation == mir.OpLookup && len(inst.Args) >= 2 {
				if keyVal := fn.Value(inst.Args[1]); keyVal != nil && isNetipAddrType(keyVal.Type) {
					return true
				}
			}
		}
	}
	return false
}

func loopHasMapRangeNext(bodyBlocks map[*mir.Block]bool) bool {
	for b := range bodyBlocks {
		for _, inst := range b.Instructions {
			if inst != nil && (inst.Operation == mir.OpRange || inst.Operation == mir.OpNext) {
				return true
			}
		}
	}
	return false
}

func loopHasChannelRangeRecv(bodyBlocks map[*mir.Block]bool) bool {
	for b := range bodyBlocks {
		for _, inst := range b.Instructions {
			if inst != nil && inst.Operation == mir.OpUnOp && inst.Token == token.ARROW && inst.CommaOk {
				return true
			}
		}
	}
	return false
}

func proveNaturalLoop(
	fn *mir.Func,
	nl *NaturalLoop,
	dominates func(*mir.Block, *mir.Block) bool,
	analysis *mir.FunctionAnalysis,
	q *loopPlanQuery,
) {
	guards := extractLoopGuards(fn, nl, dominates)
	if len(guards) == 0 {
		return
	}
	if proveInductionLoop(fn, nl, guards, analysis) {
		return
	}
	if proveConvergingOrBinarySearchLoop(fn, nl, guards, analysis) {
		return
	}
	if proveHalvingOrDoublingLoop(fn, nl, guards, analysis) {
		return
	}
	proveShrinkingSequenceLoop(fn, nl, guards, analysis, q)
}

func extractLoopGuards(
	fn *mir.Func,
	nl *NaturalLoop,
	dominates func(*mir.Block, *mir.Block) bool,
) []loopGuard {
	dominatesAllLatches := func(b *mir.Block) bool {
		for _, latch := range nl.Latches {
			if !dominates(b, latch) {
				return false
			}
		}
		return true
	}
	var guards []loopGuard
	for _, b := range fn.Blocks {
		if !nl.BodyBlocks[b] || len(b.Instructions) == 0 {
			continue
		}
		if !dominatesAllLatches(b) && (len(nl.Latches) != 1 || b != nl.Latches[0]) {
			continue
		}
		term := b.Instructions[len(b.Instructions)-1]
		if term == nil || term.Operation != mir.OpIf || len(term.Targets) != 2 || len(term.Args) != 1 {
			continue
		}
		in0 := nl.BodyBlocks[term.Targets[0]]
		in1 := nl.BodyBlocks[term.Targets[1]]
		if in0 == in1 {
			continue
		}
		stayOnTrue := in0
		condID := term.Args[0]
		for range 4 {
			cv := fn.Value(condID)
			if cv == nil || cv.Def == nil || cv.Def.Operation != mir.OpUnOp || cv.Def.Token != token.NOT || len(cv.Def.Args) != 1 {
				break
			}
			condID = cv.Def.Args[0]
			stayOnTrue = !stayOnTrue
		}
		cv := fn.Value(condID)
		if cv == nil || cv.Def == nil || cv.Def.Operation != mir.OpBinOp || len(cv.Def.Args) != 2 {
			continue
		}
		op := cv.Def.Token
		if !isComparisonToken(op) {
			continue
		}
		if !stayOnTrue {
			op = negateComparison(op)
		}
		guards = append(guards, loopGuard{
			lhs:   cv.Def.Args[0],
			rhs:   cv.Def.Args[1],
			op:    op,
			block: b,
			term:  term,
		})
	}
	return guards
}

func isComparisonToken(op token.Token) bool {
	switch op {
	case token.LSS, token.LEQ, token.GTR, token.GEQ, token.EQL, token.NEQ:
		return true
	default:
		return false
	}
}

func negateComparison(op token.Token) token.Token {
	switch op {
	case token.LSS:
		return token.GEQ
	case token.LEQ:
		return token.GTR
	case token.GTR:
		return token.LEQ
	case token.GEQ:
		return token.LSS
	case token.EQL:
		return token.NEQ
	case token.NEQ:
		return token.EQL
	default:
		return op
	}
}

func headerPhis(header *mir.Block) map[mir.ValueID]*mir.Inst {
	phis := make(map[mir.ValueID]*mir.Inst)
	for _, inst := range header.Instructions {
		if inst != nil && inst.Operation == mir.OpPhi {
			phis[inst.ID] = inst
		}
	}
	return phis
}

func isLoopInvariant(fn *mir.Func, id mir.ValueID, bodyBlocks map[*mir.Block]bool, depth int) bool {
	if depth > 8 || id == mir.NoValue {
		return false
	}
	val := fn.Value(id)
	if val == nil {
		return false
	}
	if val.Kind != mir.ValInstr || val.Def == nil || val.Def.Block == nil {
		return true
	}
	if !bodyBlocks[val.Def.Block] {
		return true
	}
	switch val.Def.Operation {
	case mir.OpBinOp, mir.OpConvert, mir.OpChangeType, mir.OpField, mir.OpExtract, mir.OpIndex:
		for _, arg := range val.Def.Args {
			if !isLoopInvariant(fn, arg, bodyBlocks, depth+1) {
				return false
			}
		}
		return true
	case mir.OpUnOp:
		if val.Def.Token == token.MUL {
			return false
		}
		for _, arg := range val.Def.Args {
			if !isLoopInvariant(fn, arg, bodyBlocks, depth+1) {
				return false
			}
		}
		return true
	case mir.OpCall:
		if val.Def.Call != nil && (val.Def.Call.Builtin == "len" || val.Def.Call.Builtin == "cap") {
			for _, arg := range val.Def.Call.Args {
				if !isLoopInvariant(fn, arg, bodyBlocks, depth+1) {
					return false
				}
			}
			return true
		}
	default:
	}
	return false
}

func unwrapConvertToPhi(fn *mir.Func, id mir.ValueID, phis map[mir.ValueID]*mir.Inst) (*mir.Inst, bool) {
	if phi, ok := phis[id]; ok {
		return phi, true
	}
	val := fn.Value(id)
	if val != nil && val.Def != nil && (val.Def.Operation == mir.OpConvert || val.Def.Operation == mir.OpChangeType) && len(val.Def.Args) == 1 {
		if phi, ok := phis[val.Def.Args[0]]; ok && isInteger(phi.Type) && isInteger(val.Type) {
			return phi, true
		}
	}
	return nil, false
}

func unwrapInductionExpr(fn *mir.Func, id mir.ValueID, phis map[mir.ValueID]*mir.Inst, bodyBlocks map[*mir.Block]bool) (*mir.Inst, int64, bool) {
	if phi, ok := unwrapConvertToPhi(fn, id, phis); ok {
		return phi, 0, true
	}
	// Go SSA lowers `for i := range N` and `for i := range arr` with a
	// pre-incremented header phi: phi = [-1, t1], t1 = phi + 1, cond = t1 < N.
	val := fn.Value(id)
	if val != nil && val.Def != nil && (val.Def.Operation == mir.OpConvert || val.Def.Operation == mir.OpChangeType) && len(val.Def.Args) == 1 {
		id = val.Def.Args[0]
		val = fn.Value(id)
	}
	if val == nil || val.Def == nil || val.Def.Operation != mir.OpBinOp || val.Def.Token != token.ADD || len(val.Def.Args) != 2 {
		return nil, 0, false
	}
	var phi *mir.Inst
	var c int64
	if p, ok := phis[val.Def.Args[0]]; ok {
		if k, kOK := mir.ConstantInt64(fn, val.Def.Args[1]); kOK && k >= 1 {
			phi, c = p, k
		}
	} else if p, ok := phis[val.Def.Args[1]]; ok {
		if k, kOK := mir.ConstantInt64(fn, val.Def.Args[0]); kOK && k >= 1 {
			phi, c = p, k
		}
	}
	if phi == nil || !isInteger(phi.Type) {
		return nil, 0, false
	}
	for _, edge := range phi.PhiEdges {
		if bodyBlocks[edge.Pred] && edge.Value == id {
			return phi, c, true
		}
	}
	return nil, 0, false
}

func proveInductionLoop(
	fn *mir.Func,
	nl *NaturalLoop,
	guards []loopGuard,
	analysis *mir.FunctionAnalysis,
) bool {
	phis := headerPhis(nl.Header)
	var preheader *mir.Block
	if len(nl.Preheaders) == 1 {
		preheader = nl.Preheaders[0]
	}

	for _, g := range guards {
		var indexPhi *mir.Inst
		var preOffset int64
		var boundID mir.ValueID
		op := g.op

		if phi, off, ok := unwrapInductionExpr(fn, g.lhs, phis, nl.BodyBlocks); ok && isInteger(phi.Type) && isLoopInvariant(fn, g.rhs, nl.BodyBlocks, 0) {
			indexPhi = phi
			preOffset = off
			boundID = g.rhs
		} else if phi, off, ok := unwrapInductionExpr(fn, g.rhs, phis, nl.BodyBlocks); ok && isInteger(phi.Type) && isLoopInvariant(fn, g.lhs, nl.BodyBlocks, 0) {
			indexPhi = phi
			preOffset = off
			boundID = g.lhs
			op = reverseComparison(op)
		} else {
			continue
		}

		var minDelta, maxDelta int64
		haveDelta := false
		allConstStep := true
		var constStep int64
		backOK := true
		backCount := 0
		var startID mir.ValueID
		haveStart := false
		sameStart := true

		for _, edge := range indexPhi.PhiEdges {
			if nl.BodyBlocks[edge.Pred] {
				backCount++
				dMin, dMax, dConst, ok := tracePhiDelta(fn, edge.Value, indexPhi.ID, nl.BodyBlocks, analysis, g.term, preheader, make(map[mir.ValueID]bool))
				if !ok {
					backOK = false
					break
				}
				if !haveDelta {
					minDelta, maxDelta, haveDelta = dMin, dMax, true
					if dConst {
						constStep = dMin
					} else {
						allConstStep = false
					}
				} else {
					minDelta = min(minDelta, dMin)
					maxDelta = max(maxDelta, dMax)
					if !dConst || dMin != constStep {
						allConstStep = false
					}
				}
			} else {
				if !haveStart {
					startID = edge.Value
					haveStart = true
				} else if edge.Value != startID {
					sameStart = false
				}
			}
		}
		if !backOK || backCount == 0 || !haveDelta {
			continue
		}

		// Determine type bounds of indexPhi.
		u0, u1, s0, s1, signed, boundsOK := scalarBounds(indexPhi.Type)
		if !boundsOK {
			continue
		}

		bMin, bMax, bConst, bOK := loopValueRange(fn, boundID, g.term, preheader, analysis)
		var startConstVal int64
		startConstOK := false
		if haveStart && sameStart {
			if c, ok := constantInt64OrArrayLen(fn, startID); ok {
				if adj, addOK := checkedAdd64(c, preOffset); addOK {
					startConstVal, startConstOK = adj, true
				}
			}
		}
		boundConstVal, boundConstOK := constantInt64OrArrayLen(fn, boundID)
		if !boundConstOK && bConst && bOK {
			boundConstVal, boundConstOK = bMin, true
		}

		if minDelta >= 1 {
			// Ascending induction.
			if op != token.LSS && op != token.LEQ && op != token.NEQ {
				continue
			}
			if op == token.NEQ {
				if g.block != nl.Header || !allConstStep || !startConstOK || !boundConstOK {
					continue
				}
				if !checkAscendingNeqWrapSafe(startConstVal, boundConstVal, constStep, u0, u1, s0, s1, signed) {
					continue
				}
				trips, ok := staticInductionTrips(startConstVal, boundConstVal, constStep, false)
				if !ok {
					continue
				}
				nl.Proven = true
				nl.HasInduction = true
				nl.IndexPhi = indexPhi
				nl.Start = startID
				nl.Bound = boundID
				nl.Step = constStep
				nl.HasConstStep = true
				nl.Ascending = true
				nl.EndInclusive = false
				nl.Plan = LoopPlan{HasStaticMaximum: true, MaximumIterations: trips}
				return true
			}
			if !checkAscendingWrapSafe(op, maxDelta, bMax, bOK, boundConstVal, boundConstOK, u1, s1, signed) {
				continue
			}
			plan := LoopPlan{}
			if startConstOK && boundConstOK {
				stepForMax := constStep
				if !allConstStep {
					stepForMax = minDelta
				}
				if trips, ok := staticInductionTrips(startConstVal, boundConstVal, stepForMax, op == token.LEQ); ok {
					plan.HasStaticMaximum = true
					plan.MaximumIterations = trips
				}
			}
			nl.Proven = true
			nl.HasInduction = true
			nl.IndexPhi = indexPhi
			nl.Start = startID
			nl.Bound = boundID
			nl.Step = constStep
			nl.HasConstStep = allConstStep
			nl.Ascending = true
			nl.EndInclusive = op == token.LEQ
			nl.Plan = plan
			return true
		}

		if maxDelta <= -1 {
			// Descending induction.
			if op != token.GTR && op != token.GEQ && op != token.NEQ {
				continue
			}
			if op == token.NEQ {
				if g.block != nl.Header || !allConstStep || !startConstOK || !boundConstOK {
					continue
				}
				if !checkDescendingNeqWrapSafe(startConstVal, boundConstVal, constStep, u0, s0, signed) {
					continue
				}
				trips, ok := staticDescendingTrips(startConstVal, boundConstVal, -constStep, false)
				if !ok {
					continue
				}
				nl.Proven = true
				nl.HasInduction = true
				nl.IndexPhi = indexPhi
				nl.Start = startID
				nl.Bound = boundID
				nl.Step = constStep
				nl.HasConstStep = true
				nl.Ascending = false
				nl.EndInclusive = false
				nl.Plan = LoopPlan{HasStaticMaximum: true, MaximumIterations: trips}
				return true
			}
			if !checkDescendingWrapSafe(op, minDelta, bMin, bOK, boundConstVal, boundConstOK, u0, s0, signed) {
				continue
			}
			plan := LoopPlan{}
			if allConstStep && startConstOK && boundConstOK {
				if trips, ok := staticDescendingTrips(startConstVal, boundConstVal, -constStep, op == token.GEQ); ok {
					plan.HasStaticMaximum = true
					plan.MaximumIterations = trips
				}
			}
			nl.Proven = true
			nl.HasInduction = true
			nl.IndexPhi = indexPhi
			nl.Start = startID
			nl.Bound = boundID
			nl.Step = constStep
			nl.HasConstStep = allConstStep
			nl.Ascending = false
			nl.EndInclusive = op == token.GEQ
			nl.Plan = plan
			return true
		}
	}
	return false
}

func checkAscendingWrapSafe(
	op token.Token,
	maxDelta int64,
	bMax int64,
	bOK bool,
	boundConst int64,
	boundConstOK bool,
	u1 uint64,
	s1 int64,
	signed bool,
) bool {
	if op == token.LSS && maxDelta == 1 {
		return true
	}
	var effMax int64
	switch {
	case boundConstOK:
		effMax = boundConst
	case bOK:
		effMax = bMax
	default:
		return false
	}
	slack := maxDelta
	if op == token.LSS {
		slack = maxDelta - 1
	}
	if signed {
		return effMax <= s1-slack
	}
	if effMax < 0 {
		return false
	}
	return uint64(effMax) <= u1-uint64(slack)
}

func checkAscendingNeqWrapSafe(start, bound, step int64, u0, u1 uint64, s0, s1 int64, signed bool) bool {
	if step <= 0 || bound < start {
		return false
	}
	diff := uint64(bound - start)
	if diff%uint64(step) != 0 {
		return false
	}
	if signed {
		return start >= s0 && bound <= s1
	}
	return start >= 0 && uint64(start) >= u0 && uint64(bound) <= u1
}

func checkDescendingWrapSafe(
	op token.Token,
	minDelta int64,
	bMin int64,
	bOK bool,
	boundConst int64,
	boundConstOK bool,
	u0 uint64,
	s0 int64,
	signed bool,
) bool {
	if op == token.GTR && minDelta == -1 {
		return true
	}
	var effMin int64
	switch {
	case boundConstOK:
		effMin = boundConst
	case bOK:
		effMin = bMin
	default:
		return false
	}
	slack := -minDelta
	if op == token.GTR {
		slack = -minDelta - 1
	}
	if signed {
		return effMin >= s0+slack
	}
	if effMin < 0 {
		return false
	}
	return uint64(effMin) >= u0+uint64(slack)
}

func checkDescendingNeqWrapSafe(start, bound, step int64, u0 uint64, s0 int64, signed bool) bool {
	if step >= 0 || start < bound {
		return false
	}
	diff := uint64(start - bound)
	if diff%uint64(-step) != 0 {
		return false
	}
	if signed {
		return bound >= s0
	}
	return bound >= 0 && uint64(bound) >= u0
}

func staticInductionTrips(start, bound, step int64, inclusive bool) (int, bool) {
	if step <= 0 {
		return 0, false
	}
	if (!inclusive && start >= bound) || (inclusive && start > bound) {
		return 0, true
	}
	var span uint64
	if inclusive {
		span = uint64(bound-start) + 1
	} else {
		span = uint64(bound - start)
	}
	uStep := uint64(step)
	trips := (span + uStep - 1) / uStep
	if trips > math.MaxInt {
		return 0, false
	}
	return int(trips), true
}

func staticDescendingTrips(start, bound, posStep int64, inclusive bool) (int, bool) {
	if posStep <= 0 {
		return 0, false
	}
	if (!inclusive && start <= bound) || (inclusive && start < bound) {
		return 0, true
	}
	var span uint64
	if inclusive {
		span = uint64(start-bound) + 1
	} else {
		span = uint64(start - bound)
	}
	uStep := uint64(posStep)
	trips := (span + uStep - 1) / uStep
	if trips > math.MaxInt {
		return 0, false
	}
	return int(trips), true
}

func constantInt64OrArrayLen(fn *mir.Func, id mir.ValueID) (int64, bool) {
	if c, ok := mir.ConstantInt64(fn, id); ok {
		return c, true
	}
	val := fn.Value(id)
	if val != nil && val.Def != nil && val.Def.Operation == mir.OpCall && val.Def.Call != nil && val.Def.Call.Builtin == "len" && len(val.Def.Call.Args) == 1 {
		if arg := fn.Value(val.Def.Call.Args[0]); arg != nil && arg.Type != nil {
			t := types.Unalias(arg.Type)
			if ptr, ok := t.(*types.Pointer); ok {
				t = types.Unalias(ptr.Elem())
			}
			if arr, ok := t.(*types.Array); ok {
				return arr.Len(), true
			}
		}
	}
	return 0, false
}

func tracePhiDelta(
	fn *mir.Func,
	id mir.ValueID,
	targetPhi mir.ValueID,
	bodyBlocks map[*mir.Block]bool,
	analysis *mir.FunctionAnalysis,
	guardTerm *mir.Inst,
	preheader *mir.Block,
	visited map[mir.ValueID]bool,
) (minD, maxD int64, isConst, ok bool) {
	if id == targetPhi {
		return 0, 0, true, true
	}
	if visited[id] {
		return 0, 0, false, false
	}
	visited[id] = true
	defer delete(visited, id)

	val := fn.Value(id)
	if val == nil || val.Def == nil || val.Def.Block == nil || !bodyBlocks[val.Def.Block] {
		return 0, 0, false, false
	}
	inst := val.Def
	switch inst.Operation {
	case mir.OpConvert, mir.OpChangeType:
		if len(inst.Args) == 1 {
			return tracePhiDelta(fn, inst.Args[0], targetPhi, bodyBlocks, analysis, guardTerm, preheader, visited)
		}
	case mir.OpBinOp:
		if len(inst.Args) != 2 {
			return 0, 0, false, false
		}
		switch inst.Token {
		case token.ADD:
			if dMin, dMax, dConst, dOK := tracePhiDelta(fn, inst.Args[0], targetPhi, bodyBlocks, analysis, guardTerm, preheader, visited); dOK {
				bMin, bMax, bConst, bOK := loopValueRange(fn, inst.Args[1], inst, preheader, analysis)
				if !bOK || bMin < 1 {
					if rMin, rMax, rOK := decodeRuneStepRange(fn, inst.Args[1], targetPhi, guardTerm); rOK {
						bMin, bMax, bConst, bOK = rMin, rMax, false, true
					}
				}
				if bOK {
					lo, ok1 := checkedAdd64(dMin, bMin)
					hi, ok2 := checkedAdd64(dMax, bMax)
					if ok1 && ok2 {
						return lo, hi, dConst && bConst, true
					}
				}
			}
			if dMin, dMax, dConst, dOK := tracePhiDelta(fn, inst.Args[1], targetPhi, bodyBlocks, analysis, guardTerm, preheader, visited); dOK {
				bMin, bMax, bConst, bOK := loopValueRange(fn, inst.Args[0], inst, preheader, analysis)
				if !bOK || bMin < 1 {
					if rMin, rMax, rOK := decodeRuneStepRange(fn, inst.Args[0], targetPhi, guardTerm); rOK {
						bMin, bMax, bConst, bOK = rMin, rMax, false, true
					}
				}
				if bOK {
					lo, ok1 := checkedAdd64(dMin, bMin)
					hi, ok2 := checkedAdd64(dMax, bMax)
					if ok1 && ok2 {
						return lo, hi, dConst && bConst, true
					}
				}
			}
		case token.SUB:
			if dMin, dMax, dConst, dOK := tracePhiDelta(fn, inst.Args[0], targetPhi, bodyBlocks, analysis, guardTerm, preheader, visited); dOK {
				bMin, bMax, bConst, bOK := loopValueRange(fn, inst.Args[1], inst, preheader, analysis)
				if bOK {
					lo, ok1 := checkedSub64(dMin, bMax)
					hi, ok2 := checkedSub64(dMax, bMin)
					if ok1 && ok2 {
						return lo, hi, dConst && bConst, true
					}
				}
			}
		default:
		}
	case mir.OpPhi:
		if len(inst.PhiEdges) == 0 {
			return 0, 0, false, false
		}
		var lo, hi int64
		allConst := true
		for i, edge := range inst.PhiEdges {
			eMin, eMax, eConst, eOK := tracePhiDelta(fn, edge.Value, targetPhi, bodyBlocks, analysis, guardTerm, preheader, visited)
			if !eOK {
				return 0, 0, false, false
			}
			if i == 0 {
				lo, hi, allConst = eMin, eMax, eConst
			} else {
				lo = min(lo, eMin)
				hi = max(hi, eMax)
				if !eConst || eMin != lo || eMax != hi {
					allConst = false
				}
			}
		}
		return lo, hi, allConst && lo == hi, true
	default:
	}
	return 0, 0, false, false
}

// decodeRuneStepRange recognizes the byte-width result (index 1) of
// unicode/utf8.DecodeRune(b[i:]) or unicode/utf8.DecodeRuneInString(s[i:])
// inside a loop guarded by i < len(s), where the sliced input is guaranteed
// non-empty and the returned width is always in [1, 4].
func decodeRuneStepRange(fn *mir.Func, id, targetPhi mir.ValueID, guardTerm *mir.Inst) (int64, int64, bool) {
	return decodeRuneStepRangeDepth(fn, id, targetPhi, guardTerm, 0)
}

func decodeRuneStepRangeDepth(fn *mir.Func, id, targetPhi mir.ValueID, guardTerm *mir.Inst, depth int) (int64, int64, bool) {
	if depth > 6 {
		return 0, 0, false
	}
	if c, ok := mir.ConstantInt64(fn, id); ok {
		if c >= 1 && c <= 4 {
			return c, c, true
		}
		return 0, 0, false
	}
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return 0, 0, false
	}
	if v.Def.Operation == mir.OpPhi && len(v.Def.PhiEdges) > 0 {
		var lo, hi int64
		for i, edge := range v.Def.PhiEdges {
			eLo, eHi, ok := decodeRuneStepRangeDepth(fn, edge.Value, targetPhi, guardTerm, depth+1)
			if !ok {
				return 0, 0, false
			}
			if i == 0 {
				lo, hi = eLo, eHi
			} else {
				lo = min(lo, eLo)
				hi = max(hi, eHi)
			}
		}
		return lo, hi, true
	}
	if v.Def.Operation != mir.OpExtract || v.Def.FieldIdx != 1 || len(v.Def.Args) != 1 {
		return 0, 0, false
	}
	callVal := fn.Value(v.Def.Args[0])
	if callVal == nil || callVal.Def == nil || callVal.Def.Operation != mir.OpCall || callVal.Def.Call == nil || len(callVal.Def.Call.Args) != 1 {
		return 0, 0, false
	}
	call := callVal.Def.Call
	var pkg, name string
	if call.StaticCallee != nil {
		pkg, name = call.StaticCallee.PkgPath, call.StaticCallee.Name
	} else if call.StaticExt != nil {
		pkg, name = call.StaticExt.PkgPath, call.StaticExt.Name
	}
	if pkg != "unicode/utf8" || (name != "DecodeRuneInString" && name != "DecodeRune" && name != "decodeRuneInStringSlow" && name != "decodeRuneSlow") {
		return 0, 0, false
	}
	arg := fn.Value(call.Args[0])
	if arg == nil || arg.Def == nil || arg.Def.Operation != mir.OpSlice || len(arg.Def.Args) < 3 {
		return 0, 0, false
	}
	baseID, loID, hiID := arg.Def.Args[0], arg.Def.Args[1], arg.Def.Args[2]
	if loID != targetPhi || hiID != mir.NoValue {
		return 0, 0, false
	}
	if guardTerm == nil || guardTerm.Operation != mir.OpIf || len(guardTerm.Args) != 1 {
		return 0, 0, false
	}
	cond := fn.Value(guardTerm.Args[0])
	if cond == nil || cond.Def == nil || cond.Def.Operation != mir.OpBinOp || len(cond.Def.Args) != 2 {
		return 0, 0, false
	}
	isLenOfBase := func(lenID mir.ValueID) bool {
		lv := fn.Value(lenID)
		if lv != nil && lv.Def != nil && lv.Def.Operation == mir.OpCall && lv.Def.Call != nil &&
			lv.Def.Call.Builtin == "len" && len(lv.Def.Call.Args) == 1 && lv.Def.Call.Args[0] == baseID {
			return true
		}
		if bv := fn.Value(baseID); bv != nil && bv.Kind == mir.ValConst && bv.Const != nil && bv.Const.Kind() == constant.String {
			if c, ok := mir.ConstantInt64(fn, lenID); ok && c == int64(len(constant.StringVal(bv.Const))) {
				return true
			}
		}
		return false
	}
	if (cond.Def.Token == token.LSS && cond.Def.Args[0] == targetPhi && isLenOfBase(cond.Def.Args[1])) ||
		(cond.Def.Token == token.GTR && cond.Def.Args[1] == targetPhi && isLenOfBase(cond.Def.Args[0])) {
		return 1, 4, true
	}
	return 0, 0, false
}

func checkedAdd64(a, b int64) (int64, bool) {
	if (b > 0 && a > math.MaxInt64-b) || (b < 0 && a < math.MinInt64-b) {
		return 0, false
	}
	return a + b, true
}

func checkedSub64(a, b int64) (int64, bool) {
	if (b < 0 && a > math.MaxInt64+b) || (b > 0 && a < math.MinInt64+b) {
		return 0, false
	}
	return a - b, true
}

func proveConvergingOrBinarySearchLoop(
	fn *mir.Func,
	nl *NaturalLoop,
	guards []loopGuard,
	analysis *mir.FunctionAnalysis,
) bool {
	phis := headerPhis(nl.Header)
	var preheader *mir.Block
	if len(nl.Preheaders) == 1 {
		preheader = nl.Preheaders[0]
	}

	for _, g := range guards {
		var loPhi, hiPhi *mir.Inst
		op := g.op
		pL, okL := unwrapConvertToPhi(fn, g.lhs, phis)
		pR, okR := unwrapConvertToPhi(fn, g.rhs, phis)
		if !okL || !okR || pL == pR || !isInteger(pL.Type) || !isInteger(pR.Type) {
			continue
		}
		switch op {
		case token.LSS, token.LEQ:
			loPhi, hiPhi = pL, pR
		case token.GTR, token.GEQ:
			loPhi, hiPhi = pR, pL
			op = reverseComparison(op)
		default:
			continue
		}

		// Try binary search midpoint halving first.
		if isBinarySearchUpdate(fn, nl, loPhi, hiPhi, op == token.LSS) {
			nl.Proven = true
			nl.Plan = LoopPlan{HasStaticMaximum: true, MaximumIterations: 65}
			return true
		}

		// Try converging two-pointer loop: on every latch, lo advances >= 0,
		// hi retreats <= 0, and (loDelta - hiDelta) >= 1.
		if isConvergingTwoPointer(fn, nl, loPhi, hiPhi, op, g.term, preheader, analysis) {
			nl.Proven = true
			return true
		}
	}
	return false
}

func isBinarySearchUpdate(fn *mir.Func, nl *NaturalLoop, loPhi, hiPhi *mir.Inst, strict bool) bool {
	loEdges := backEdgeMap(loPhi, nl.BodyBlocks)
	hiEdges := backEdgeMap(hiPhi, nl.BodyBlocks)
	if len(loEdges) == 0 || len(loEdges) != len(hiEdges) {
		return false
	}
	for pred, loNext := range loEdges {
		hiNext, ok := hiEdges[pred]
		if !ok {
			return false
		}
		if !binarySearchPathShrinks(fn, loNext, hiNext, loPhi.ID, hiPhi.ID, strict, nl.BodyBlocks, 0) {
			return false
		}
	}
	return true
}

func binarySearchPathShrinks(
	fn *mir.Func,
	loNext, hiNext, loID, hiID mir.ValueID,
	strict bool,
	bodyBlocks map[*mir.Block]bool,
	depth int,
) bool {
	if depth > 6 {
		return false
	}
	// Direct update: lo = mid+1 and hi unchanged, OR lo unchanged and hi = mid-1 (or hi = mid when strict).
	if hiNext == hiID && isMidPlusOne(fn, loNext, loID, hiID) {
		return true
	}
	if loNext == loID {
		if isMidMinusOne(fn, hiNext, loID, hiID) {
			return true
		}
		if strict && isMidpointValue(fn, hiNext, loID, hiID) {
			return true
		}
	}
	// Paired inner phis in the same merge block.
	loV, hiV := fn.Value(loNext), fn.Value(hiNext)
	if loV != nil && hiV != nil && loV.Def != nil && hiV.Def != nil &&
		loV.Def.Operation == mir.OpPhi && hiV.Def.Operation == mir.OpPhi &&
		loV.Def.Block == hiV.Def.Block && bodyBlocks[loV.Def.Block] &&
		len(loV.Def.PhiEdges) == len(hiV.Def.PhiEdges) && len(loV.Def.PhiEdges) > 0 {
		hiByPred := make(map[*mir.Block]mir.ValueID, len(hiV.Def.PhiEdges))
		for _, e := range hiV.Def.PhiEdges {
			hiByPred[e.Pred] = e.Value
		}
		for _, e := range loV.Def.PhiEdges {
			hVal, ok := hiByPred[e.Pred]
			if !ok {
				return false
			}
			if !binarySearchPathShrinks(fn, e.Value, hVal, loID, hiID, strict, bodyBlocks, depth+1) {
				return false
			}
		}
		return true
	}
	return false
}

func isMidPlusOne(fn *mir.Func, id, loID, hiID mir.ValueID) bool {
	val := fn.Value(id)
	if val == nil || val.Def == nil || val.Def.Operation != mir.OpBinOp || val.Def.Token != token.ADD || len(val.Def.Args) != 2 {
		return false
	}
	if c, ok := mir.ConstantInt64(fn, val.Def.Args[1]); ok && c == 1 && isMidpointValue(fn, val.Def.Args[0], loID, hiID) {
		return true
	}
	if c, ok := mir.ConstantInt64(fn, val.Def.Args[0]); ok && c == 1 && isMidpointValue(fn, val.Def.Args[1], loID, hiID) {
		return true
	}
	return false
}

func isMidMinusOne(fn *mir.Func, id, loID, hiID mir.ValueID) bool {
	val := fn.Value(id)
	if val == nil || val.Def == nil || val.Def.Operation != mir.OpBinOp || val.Def.Token != token.SUB || len(val.Def.Args) != 2 {
		return false
	}
	if c, ok := mir.ConstantInt64(fn, val.Def.Args[1]); ok && c == 1 && isMidpointValue(fn, val.Def.Args[0], loID, hiID) {
		return true
	}
	return false
}

func isMidpointValue(fn *mir.Func, id, loID, hiID mir.ValueID) bool {
	val := fn.Value(id)
	if val == nil || val.Def == nil {
		return false
	}
	inst := val.Def
	if inst.Operation == mir.OpConvert || inst.Operation == mir.OpChangeType {
		if len(inst.Args) == 1 {
			return isMidpointValue(fn, inst.Args[0], loID, hiID)
		}
		return false
	}
	if inst.Operation != mir.OpBinOp || len(inst.Args) != 2 {
		return false
	}
	// Pattern 1: (lo + hi) >> 1 or (lo + hi) / 2
	if isHalfOp(fn, inst) {
		return isAddOf(fn, inst.Args[0], loID, hiID)
	}
	// Pattern 2: lo + (hi - lo) >> 1 or lo + (hi - lo) / 2
	if inst.Token == token.ADD {
		if inst.Args[0] == loID && isHalfOfDiff(fn, inst.Args[1], hiID, loID) {
			return true
		}
		if inst.Args[1] == loID && isHalfOfDiff(fn, inst.Args[0], hiID, loID) {
			return true
		}
	}
	return false
}

func isHalfOp(fn *mir.Func, inst *mir.Inst) bool {
	if inst == nil || inst.Operation != mir.OpBinOp || len(inst.Args) != 2 {
		return false
	}
	c, ok := mir.ConstantInt64(fn, inst.Args[1])
	if !ok {
		return false
	}
	return (inst.Token == token.SHR && c == 1) || (inst.Token == token.QUO && c == 2)
}

func isAddOf(fn *mir.Func, id, a, b mir.ValueID) bool {
	val := fn.Value(id)
	if val == nil || val.Def == nil {
		return false
	}
	if val.Def.Operation == mir.OpConvert || val.Def.Operation == mir.OpChangeType {
		if len(val.Def.Args) == 1 {
			return isAddOf(fn, val.Def.Args[0], a, b)
		}
		return false
	}
	if val.Def.Operation != mir.OpBinOp || val.Def.Token != token.ADD || len(val.Def.Args) != 2 {
		return false
	}
	return (val.Def.Args[0] == a && val.Def.Args[1] == b) || (val.Def.Args[0] == b && val.Def.Args[1] == a)
}

func isHalfOfDiff(fn *mir.Func, id, hiID, loID mir.ValueID) bool {
	val := fn.Value(id)
	if val == nil || val.Def == nil {
		return false
	}
	if val.Def.Operation == mir.OpConvert || val.Def.Operation == mir.OpChangeType {
		if len(val.Def.Args) == 1 {
			return isHalfOfDiff(fn, val.Def.Args[0], hiID, loID)
		}
		return false
	}
	if !isHalfOp(fn, val.Def) {
		return false
	}
	diffV := fn.Value(val.Def.Args[0])
	if diffV != nil && diffV.Def != nil && (diffV.Def.Operation == mir.OpConvert || diffV.Def.Operation == mir.OpChangeType) && len(diffV.Def.Args) == 1 {
		diffV = fn.Value(diffV.Def.Args[0])
	}
	return diffV != nil && diffV.Def != nil && diffV.Def.Operation == mir.OpBinOp &&
		diffV.Def.Token == token.SUB && len(diffV.Def.Args) == 2 &&
		diffV.Def.Args[0] == hiID && diffV.Def.Args[1] == loID
}

func isConvergingTwoPointer(
	fn *mir.Func,
	nl *NaturalLoop,
	loPhi, hiPhi *mir.Inst,
	op token.Token,
	guardTerm *mir.Inst,
	preheader *mir.Block,
	analysis *mir.FunctionAnalysis,
) bool {
	loEdges := backEdgeMap(loPhi, nl.BodyBlocks)
	hiEdges := backEdgeMap(hiPhi, nl.BodyBlocks)
	if len(loEdges) == 0 || len(loEdges) != len(hiEdges) {
		return false
	}
	for pred, loNext := range loEdges {
		hiNext, ok := hiEdges[pred]
		if !ok {
			return false
		}
		if !twoPointerPathConverges(fn, loNext, hiNext, loPhi.ID, hiPhi.ID, op, nl.BodyBlocks, analysis, guardTerm, preheader, 0) {
			return false
		}
	}
	return true
}

func twoPointerPathConverges(
	fn *mir.Func,
	loNext, hiNext, loID, hiID mir.ValueID,
	op token.Token,
	bodyBlocks map[*mir.Block]bool,
	analysis *mir.FunctionAnalysis,
	guardTerm *mir.Inst,
	preheader *mir.Block,
	depth int,
) bool {
	if depth > 6 {
		return false
	}
	loMin, loMax, _, loOK := tracePhiDelta(fn, loNext, loID, bodyBlocks, analysis, guardTerm, preheader, make(map[mir.ValueID]bool))
	hiMin, hiMax, _, hiOK := tracePhiDelta(fn, hiNext, hiID, bodyBlocks, analysis, guardTerm, preheader, make(map[mir.ValueID]bool))
	if loOK && hiOK && loMin >= 0 && hiMax <= 0 && loMin-hiMax >= 1 {
		// Unit-step convergence under lo < hi cannot wrap.
		// Reject a for-post increment paired with a body mutation of the bound
		// (where the later instruction in the block has an earlier source position).
		if op == token.LSS && loMax <= 1 && hiMin >= -1 {
			if !isBodyMutatedBoundOrder(fn, loNext, hiNext) {
				return true
			}
		}
	}
	// Check paired inner phis in the same merge block.
	loV, hiV := fn.Value(loNext), fn.Value(hiNext)
	if loV != nil && hiV != nil && loV.Def != nil && hiV.Def != nil &&
		loV.Def.Operation == mir.OpPhi && hiV.Def.Operation == mir.OpPhi &&
		loV.Def.Block == hiV.Def.Block && bodyBlocks[loV.Def.Block] &&
		len(loV.Def.PhiEdges) == len(hiV.Def.PhiEdges) && len(loV.Def.PhiEdges) > 0 {
		hiByPred := make(map[*mir.Block]mir.ValueID, len(hiV.Def.PhiEdges))
		for _, e := range hiV.Def.PhiEdges {
			hiByPred[e.Pred] = e.Value
		}
		for _, e := range loV.Def.PhiEdges {
			hVal, ok := hiByPred[e.Pred]
			if !ok {
				return false
			}
			if !twoPointerPathConverges(fn, e.Value, hVal, loID, hiID, op, bodyBlocks, analysis, guardTerm, preheader, depth+1) {
				return false
			}
		}
		return true
	}
	return false
}

func isBodyMutatedBoundOrder(fn *mir.Func, loNext, hiNext mir.ValueID) bool {
	loV, hiV := fn.Value(loNext), fn.Value(hiNext)
	if loV == nil || hiV == nil || loV.Def == nil || hiV.Def == nil {
		return false
	}
	if loV.Def.Block != hiV.Def.Block || !loV.Def.Position.IsValid() || !hiV.Def.Position.IsValid() {
		return false
	}
	loIdx, hiIdx := -1, -1
	for i, inst := range loV.Def.Block.Instructions {
		if inst == loV.Def {
			loIdx = i
		}
		if inst == hiV.Def {
			hiIdx = i
		}
	}
	if loIdx < 0 || hiIdx < 0 {
		return false
	}
	if loIdx > hiIdx && loV.Def.Position < hiV.Def.Position {
		return true
	}
	if hiIdx > loIdx && hiV.Def.Position < loV.Def.Position {
		return true
	}
	return false
}

func backEdgeMap(phi *mir.Inst, bodyBlocks map[*mir.Block]bool) map[*mir.Block]mir.ValueID {
	edges := make(map[*mir.Block]mir.ValueID)
	for _, e := range phi.PhiEdges {
		if bodyBlocks[e.Pred] {
			edges[e.Pred] = e.Value
		}
	}
	return edges
}

func proveHalvingOrDoublingLoop(
	fn *mir.Func,
	nl *NaturalLoop,
	guards []loopGuard,
	analysis *mir.FunctionAnalysis,
) bool {
	phis := headerPhis(nl.Header)
	var preheader *mir.Block
	if len(nl.Preheaders) == 1 {
		preheader = nl.Preheaders[0]
	}

	for _, g := range guards {
		var xPhi *mir.Inst
		var boundID mir.ValueID
		op := g.op
		if phi, ok := unwrapConvertToPhi(fn, g.lhs, phis); ok && isInteger(phi.Type) && isLoopInvariant(fn, g.rhs, nl.BodyBlocks, 0) {
			xPhi, boundID = phi, g.rhs
		} else if phi, ok := unwrapConvertToPhi(fn, g.rhs, phis); ok && isInteger(phi.Type) && isLoopInvariant(fn, g.lhs, nl.BodyBlocks, 0) {
			xPhi, boundID = phi, g.lhs
			op = reverseComparison(op)
		} else {
			continue
		}

		boundConst, hasConstBound := mir.ConstantInt64(fn, boundID)
		_, _, _, _, signed, boundsOK := scalarBounds(xPhi.Type)
		if !boundsOK {
			continue
		}

		// Right-shift / division / Kernighan bit-clear halving.
		halvingGuard := (hasConstBound && boundConst == 0 && (op == token.GTR || (op == token.NEQ && !signed))) ||
			(hasConstBound && boundConst >= 1 && op == token.GEQ)
		if !halvingGuard && hasConstBound && boundConst == 0 && op == token.NEQ && signed {
			if xMin, _, _, xOK := loopValueRange(fn, xPhi.ID, g.term, preheader, analysis); xOK && xMin >= 0 {
				halvingGuard = true
			}
		}
		if halvingGuard && allBackEdgesHalve(fn, xPhi, nl.BodyBlocks) {
			nl.Proven = true
			nl.Plan = LoopPlan{HasStaticMaximum: true, MaximumIterations: 64}
			if analysis != nil && preheader != nil && g.term != nil {
				var exitBlock *mir.Block
				for _, target := range g.term.Targets {
					if !nl.BodyBlocks[target] {
						exitBlock = target
						break
					}
				}
				if exitBlock != nil {
					if analysis.HalvingLoopGuardsIR == nil {
						analysis.HalvingLoopGuardsIR = make(map[*mir.Block]mir.HalvingLoopGuard)
					}
					analysis.HalvingLoopGuardsIR[nl.Header] = mir.HalvingLoopGuard{
						Preheader: preheader,
						ExitBlock: exitBlock,
						MaxTrips:  64,
					}
				}
			}
			return true
		}

		// Left-shift doubling: terminates in <= 64 iterations for x != 0 or x < bound / x <= bound.
		doublingGuard := (hasConstBound && boundConst == 0 && op == token.NEQ) ||
			op == token.LSS || op == token.LEQ
		if doublingGuard && allBackEdgesDouble(fn, xPhi, nl.BodyBlocks) {
			nl.Proven = true
			nl.Plan = LoopPlan{HasStaticMaximum: true, MaximumIterations: 64}
			return true
		}
	}
	return false
}

func allBackEdgesHalve(fn *mir.Func, xPhi *mir.Inst, bodyBlocks map[*mir.Block]bool) bool {
	edges := backEdgeMap(xPhi, bodyBlocks)
	if len(edges) == 0 {
		return false
	}
	for _, nextID := range edges {
		if !isHalvingStep(fn, nextID, xPhi.ID, bodyBlocks, 0) {
			return false
		}
	}
	return true
}

func isHalvingStep(fn *mir.Func, id, xID mir.ValueID, bodyBlocks map[*mir.Block]bool, depth int) bool {
	if depth > 6 {
		return false
	}
	val := fn.Value(id)
	if val == nil || val.Def == nil || !bodyBlocks[val.Def.Block] {
		return false
	}
	inst := val.Def
	switch inst.Operation {
	case mir.OpPhi:
		if len(inst.PhiEdges) == 0 {
			return false
		}
		for _, e := range inst.PhiEdges {
			if !isHalvingStep(fn, e.Value, xID, bodyBlocks, depth+1) {
				return false
			}
		}
		return true
	case mir.OpBinOp:
		if len(inst.Args) != 2 {
			return false
		}
		switch inst.Token {
		case token.SHR:
			c, ok := mir.ConstantInt64(fn, inst.Args[1])
			return ok && c >= 1 && (inst.Args[0] == xID || isHalvingStep(fn, inst.Args[0], xID, bodyBlocks, depth+1))
		case token.QUO:
			c, ok := mir.ConstantInt64(fn, inst.Args[1])
			return ok && c >= 2 && (inst.Args[0] == xID || isHalvingStep(fn, inst.Args[0], xID, bodyBlocks, depth+1))
		case token.AND:
			// Brian Kernighan: x & (x - 1)
			return (inst.Args[0] == xID && isSubOneOf(fn, inst.Args[1], xID)) ||
				(inst.Args[1] == xID && isSubOneOf(fn, inst.Args[0], xID))
		default:
		}
	default:
	}
	return false
}

func isSubOneOf(fn *mir.Func, id, xID mir.ValueID) bool {
	val := fn.Value(id)
	if val == nil || val.Def == nil || val.Def.Operation != mir.OpBinOp || val.Def.Token != token.SUB || len(val.Def.Args) != 2 {
		return false
	}
	c, ok := mir.ConstantInt64(fn, val.Def.Args[1])
	return ok && c == 1 && val.Def.Args[0] == xID
}

func allBackEdgesDouble(fn *mir.Func, xPhi *mir.Inst, bodyBlocks map[*mir.Block]bool) bool {
	edges := backEdgeMap(xPhi, bodyBlocks)
	if len(edges) == 0 {
		return false
	}
	for _, nextID := range edges {
		if !isDoublingStep(fn, nextID, xPhi.ID, bodyBlocks, 0) {
			return false
		}
	}
	return true
}

func isDoublingStep(fn *mir.Func, id, xID mir.ValueID, bodyBlocks map[*mir.Block]bool, depth int) bool {
	if depth > 6 {
		return false
	}
	val := fn.Value(id)
	if val == nil || val.Def == nil || !bodyBlocks[val.Def.Block] {
		return false
	}
	inst := val.Def
	switch inst.Operation {
	case mir.OpPhi:
		if len(inst.PhiEdges) == 0 {
			return false
		}
		for _, e := range inst.PhiEdges {
			if !isDoublingStep(fn, e.Value, xID, bodyBlocks, depth+1) {
				return false
			}
		}
		return true
	case mir.OpBinOp:
		if inst.Token == token.SHL && len(inst.Args) == 2 {
			c, ok := mir.ConstantInt64(fn, inst.Args[1])
			return ok && c >= 1 && (inst.Args[0] == xID || isDoublingStep(fn, inst.Args[0], xID, bodyBlocks, depth+1))
		}
	default:
	}
	return false
}

func proveShrinkingSequenceLoop(
	fn *mir.Func,
	nl *NaturalLoop,
	guards []loopGuard,
	analysis *mir.FunctionAnalysis,
	q *loopPlanQuery,
) bool {
	phis := headerPhis(nl.Header)
	var preheader *mir.Block
	if len(nl.Preheaders) == 1 {
		preheader = nl.Preheaders[0]
	}

	for _, g := range guards {
		seqPhi, ok := matchNonEmptySeqGuard(fn, g, phis)
		if !ok {
			continue
		}
		edges := backEdgeMap(seqPhi, nl.BodyBlocks)
		if len(edges) == 0 {
			continue
		}
		allShrink := true
		for _, nextID := range edges {
			if !isShrinkingSliceStep(fn, nextID, seqPhi.ID, nl.BodyBlocks, analysis, preheader, 0) {
				allShrink = false
				break
			}
		}
		if allShrink {
			nl.Proven = true
			if initID, ok := singlePreheaderValueIR(seqPhi, nl.BodyBlocks); ok {
				if initLen, ok := staticSeqLenUpperBoundWithQueryIR(fn, initID, make(map[mir.ValueID]bool), 0, q); ok && initLen >= 0 && initLen <= math.MaxInt32 {
					nl.Plan.HasStaticMaximum = true
					nl.Plan.MaximumIterations = int(initLen)
				} else if analysis != nil {
					if iv := fn.Value(initID); iv != nil {
						if isStringType(iv.Type) {
							if n, ok := boundedStringLengthIR(iv, analysis, make(map[*ValueIR]bool)); ok && n >= 0 && n <= math.MaxInt32 {
								nl.Plan.HasStaticMaximum = true
								nl.Plan.MaximumIterations = int(n)
							}
						} else if n, ok := boundedSliceLengthIR(iv, analysis, make(map[*ValueIR]bool)); ok && n >= 0 && n <= math.MaxInt32 {
							nl.Plan.HasStaticMaximum = true
							nl.Plan.MaximumIterations = int(n)
						}
					}
				}
			}
			return true
		}
	}
	return false
}

func matchNonEmptySeqGuard(fn *mir.Func, g loopGuard, phis map[mir.ValueID]*mir.Inst) (*mir.Inst, bool) {
	// Match s != "" (string).
	if g.op == token.NEQ {
		if phi, ok := phis[g.lhs]; ok && isSliceOrString(phi.Type) && isEmptyStringConst(fn, g.rhs) {
			return phi, true
		}
		if phi, ok := phis[g.rhs]; ok && isSliceOrString(phi.Type) && isEmptyStringConst(fn, g.lhs) {
			return phi, true
		}
	}
	// Match len(s) > 0, len(s) != 0, len(s) >= k (k >= 1).
	checkLenSide := func(lenID, boundID mir.ValueID, op token.Token) (*mir.Inst, bool) {
		lv := fn.Value(lenID)
		if lv == nil || lv.Def == nil || lv.Def.Operation != mir.OpCall || lv.Def.Call == nil || lv.Def.Call.Builtin != "len" || len(lv.Def.Call.Args) != 1 {
			return nil, false
		}
		phi, ok := phis[lv.Def.Call.Args[0]]
		if !ok || !isSliceOrString(phi.Type) {
			return nil, false
		}
		c, cOK := mir.ConstantInt64(fn, boundID)
		if !cOK {
			return nil, false
		}
		if (c == 0 && (op == token.GTR || op == token.NEQ)) || (c >= 1 && op == token.GEQ) {
			return phi, true
		}
		return nil, false
	}
	if phi, ok := checkLenSide(g.lhs, g.rhs, g.op); ok {
		return phi, true
	}
	return checkLenSide(g.rhs, g.lhs, reverseComparison(g.op))
}

func isSliceOrString(t types.Type) bool {
	if t == nil {
		return false
	}
	switch u := types.Unalias(t).Underlying().(type) {
	case *types.Slice:
		return true
	case *types.Basic:
		return u.Kind() == types.String
	}
	return false
}

func isEmptyStringConst(fn *mir.Func, id mir.ValueID) bool {
	val := fn.Value(id)
	return val != nil && val.Kind == mir.ValConst && val.Const != nil &&
		val.Const.Kind() == constant.String && constant.StringVal(val.Const) == ""
}

func isShrinkingSliceStep(
	fn *mir.Func,
	id, seqID mir.ValueID,
	bodyBlocks map[*mir.Block]bool,
	analysis *mir.FunctionAnalysis,
	preheader *mir.Block,
	depth int,
) bool {
	if depth > 6 {
		return false
	}
	val := fn.Value(id)
	if val == nil || val.Def == nil || !bodyBlocks[val.Def.Block] {
		return false
	}
	inst := val.Def
	switch inst.Operation {
	case mir.OpPhi:
		if len(inst.PhiEdges) == 0 {
			return false
		}
		for _, e := range inst.PhiEdges {
			if !isShrinkingSliceStep(fn, e.Value, seqID, bodyBlocks, analysis, preheader, depth+1) {
				return false
			}
		}
		return true
	case mir.OpSlice:
		if len(inst.Args) < 2 {
			return false
		}
		base := inst.Args[0]
		if base != seqID && !isShrinkingSliceStep(fn, base, seqID, bodyBlocks, analysis, preheader, depth+1) {
			return false
		}
		// Check low >= 1.
		lowID := inst.Args[1]
		if lowID != mir.NoValue {
			loMin, _, _, ok := loopValueRange(fn, lowID, inst, preheader, analysis)
			if ok && loMin >= 1 {
				return true
			}
			if isPositiveStepValue(fn, lowID, seqID, 0) {
				return true
			}
		}
		// Check high = len(seq) - k (k >= 1).
		if len(inst.Args) >= 3 && inst.Args[2] != mir.NoValue {
			if isLenMinusPositive(fn, inst.Args[2], seqID) {
				return true
			}
		}
	default:
	}
	return false
}

func isPositiveStepValue(fn *mir.Func, id, seqID mir.ValueID, depth int) bool {
	if depth > 6 {
		return false
	}
	if c, ok := mir.ConstantInt64(fn, id); ok {
		return c >= 1
	}
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return false
	}
	switch v.Def.Operation {
	case mir.OpPhi:
		if len(v.Def.PhiEdges) == 0 {
			return false
		}
		for _, e := range v.Def.PhiEdges {
			if !isPositiveStepValue(fn, e.Value, seqID, depth+1) {
				return false
			}
		}
		return true
	case mir.OpExtract:
		if v.Def.FieldIdx == 1 && len(v.Def.Args) == 1 {
			callVal := fn.Value(v.Def.Args[0])
			if callVal != nil && callVal.Def != nil && callVal.Def.Operation == mir.OpCall && callVal.Def.Call != nil && len(callVal.Def.Call.Args) == 1 && callVal.Def.Call.Args[0] == seqID {
				var pkg, name string
				if callVal.Def.Call.StaticCallee != nil {
					pkg, name = callVal.Def.Call.StaticCallee.PkgPath, callVal.Def.Call.StaticCallee.Name
				} else if callVal.Def.Call.StaticExt != nil {
					pkg, name = callVal.Def.Call.StaticExt.PkgPath, callVal.Def.Call.StaticExt.Name
				}
				return pkg == "unicode/utf8" && (name == "DecodeRuneInString" || name == "DecodeRune")
			}
		}
	}
	return false
}

func isLenMinusPositive(fn *mir.Func, id, seqID mir.ValueID) bool {
	val := fn.Value(id)
	if val == nil || val.Def == nil || val.Def.Operation != mir.OpBinOp || val.Def.Token != token.SUB || len(val.Def.Args) != 2 {
		return false
	}
	lv := fn.Value(val.Def.Args[0])
	if lv == nil || lv.Def == nil || lv.Def.Operation != mir.OpCall || lv.Def.Call == nil || lv.Def.Call.Builtin != "len" || len(lv.Def.Call.Args) != 1 || lv.Def.Call.Args[0] != seqID {
		return false
	}
	c, ok := mir.ConstantInt64(fn, val.Def.Args[1])
	return ok && c >= 1
}

// RangeFuncProtocolPanicProvenIR reports whether panicInstruction is one of the
// synthetic Go compiler range-over-func protocol panics (yield after exit or
// unpreserved panic) for a statically resolved range-function callback.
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

func iterNumAllowedProgramType(kind ebpf.ProgramType) bool {
	switch kind {
	case ebpf.UnspecifiedProgram, ebpf.RawTracepoint, ebpf.RawTracepointWritable:
		return false
	default:
		return true
	}
}

// HasIterNumBTF reports whether spec defines struct bpf_iter_num (size 8)
// and the three open-coded numeric iterator kfuncs, and whether kind permits
// kfunc numeric iterators.
func HasIterNumBTF(spec *btf.Spec, kind ebpf.ProgramType) bool {
	if spec == nil || !iterNumAllowedProgramType(kind) {
		return false
	}
	if !isa.TargetForBTF(spec).HasIterNum {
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
// support kernel numeric iterators (bpf_iter_num).
func PlanIterNumLoopsIR(module *mir.Module, analyses map[*mir.Func]*mir.FunctionAnalysis, kernelBTF *btf.Spec, kind ebpf.ProgramType) error {
	if module == nil || !HasIterNumBTF(kernelBTF, kind) {
		return nil
	}
	return PlanIterNumLoopsForTargetIR(module, analyses, isa.TargetForBTF(kernelBTF), kind)
}

// PlanIterNumLoopsForTargetIR selects eligible loops for open-coded
// bpf_iter_num lowering when target.HasIterNum is enabled, or inlined bpf_loop
// callback lowering when target.HasBPFLoop is enabled.
func PlanIterNumLoopsForTargetIR(module *mir.Module, analyses map[*mir.Func]*mir.FunctionAnalysis, target isa.Target, kind ebpf.ProgramType) error {
	if module == nil {
		return nil
	}
	useIterNum := target.HasIterNum && iterNumAllowedProgramType(kind)
	useBPFLoop := !useIterNum && target.HasBPFLoop
	if !useIterNum && !useBPFLoop {
		return nil
	}
	for _, fn := range module.Functions {
		var analysis *mir.FunctionAnalysis
		if analyses != nil {
			analysis = analyses[fn]
		}
		loops, err := PlanFunctionIterNumLoopsIR(fn, analysis, true)
		if err != nil {
			return err
		}
		if len(loops) == 0 {
			continue
		}
		for header, loop := range loops {
			if useBPFLoop {
				if !bpfLoopEligibleIR(fn, loop, loops) {
					continue
				}
				loop.UseBPFLoop = true
			}
			if module.IterNumLoops == nil {
				module.IterNumLoops = make(map[*mir.Block]*mir.IterNumLoop, len(loops))
			}
			module.IterNumLoops[header] = loop
			if useBPFLoop {
				module.UsesBPFLoop = true
			} else {
				module.UsesIterNum = true
			}
		}
	}
	return nil
}

func isBPFLoopScalarType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	return b.Info()&(types.IsInteger|types.IsBoolean) != 0
}

func bpfLoopEligibleIR(fn *mir.Func, loop *mir.IterNumLoop, allLoops map[*mir.Block]*mir.IterNumLoop) bool {
	if fn == nil || loop == nil || loop.Header == nil || loop.Exit == nil {
		return false
	}
	// Disallow nested loops inside a bpf_loop callback.
	for otherHeader := range allLoops {
		if otherHeader != loop.Header && loop.BodyBlocks[otherHeader] {
			return false
		}
	}
	// Every carried phi in Header must be a scalar.
	for _, inst := range loop.Header.Instructions {
		if inst == nil || inst.Operation != mir.OpPhi {
			continue
		}
		if inst.ID == loop.IndexValue {
			continue
		}
		if !isBPFLoopScalarType(inst.Type) {
			return false
		}
	}
	// Body blocks (excluding Header) must not return, unwind, allocate stack,
	// or branch outside BodyBlocks/Exit, and any captured live-in must be scalar.
	for blk := range loop.BodyBlocks {
		if blk == loop.Header {
			continue
		}
		for _, succ := range blk.Successors {
			if succ == nil {
				continue
			}
			if !loop.BodyBlocks[succ] && succ != loop.Exit {
				return false
			}
		}
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case mir.OpReturn, mir.OpDefer, mir.OpGo, mir.OpPanic, mir.OpRunDefers,
				mir.OpAlloc, mir.OpSend, mir.OpSelect, mir.OpCall:
				return false
			}
			checkOp := func(opID mir.ValueID) bool {
				v := fn.Value(opID)
				if v == nil || v.IsConst() || v.Kind == mir.ValGlobal || v.Kind == mir.ValFunc || v.Kind == mir.ValBuiltin {
					return true
				}
				if v.Def != nil && loop.BodyBlocks[v.Def.Block] {
					return true
				}
				return isBPFLoopScalarType(v.Type)
			}
			for _, opID := range inst.Args {
				if !checkOp(opID) {
					return false
				}
			}
			for _, pe := range inst.PhiEdges {
				if !checkOp(pe.Value) {
					return false
				}
			}
		}
	}
	return true
}

// IsSCEVConvergentLoopIR reports whether the natural loop at header is a
// constant-step (|step| > 1) convergent scalar induction loop without call
// clobbers, eligible for native verifier SCEV lowering when Target.HasSCEV is enabled
// (Target.HasSCEV).
func IsSCEVConvergentLoopIR(function *mir.Func, header *mir.Block, analysis *mir.FunctionAnalysis) bool {
	if function == nil || header == nil {
		return false
	}
	loops := PlanFunctionLoopsIR(function, analysis)
	nl := loops[header]
	if nl == nil || !nl.Proven || !nl.HasInduction || !nl.HasConstStep {
		return false
	}
	if nl.Step >= -1 && nl.Step <= 1 {
		return false
	}
	for b := range nl.BodyBlocks {
		for _, inst := range b.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case mir.OpCall:
				if inst.Call != nil && (inst.Call.Builtin == "len" || inst.Call.Builtin == "cap") {
					continue
				}
				return false
			case mir.OpDefer, mir.OpGo:
				return false
			default:
			}
		}
	}
	return true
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
	startMin, startMax, startConst, startOK := loopValueRange(function, startID, term, preheader, analysis)
	endMin, endMax, endConst, endOK := loopValueRange(function, endID, term, preheader, analysis)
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
	if idxMax, ok := idxRange.MaxInt64(); ok && effEndMax > idxMax {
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

func loopValueRange(
	function *mir.Func,
	id mir.ValueID,
	atInst *mir.Inst,
	preheader *mir.Block,
	analysis *mir.FunctionAnalysis,
) (minVal, maxVal int64, isConst, ok bool) {
	if c, constantOK := constantInt64OrArrayLen(function, id); constantOK {
		return c, c, true, true
	}
	var lo, hi int64
	haveRange := false
	tighten := func(rMin, rMax int64) {
		if !haveRange {
			lo, hi, haveRange = rMin, rMax, true
			return
		}
		lo, hi = max(lo, rMin), min(hi, rMax)
	}
	tightenType := func(typ types.Type, nonNegOnly bool) {
		_, u1, s0, s1, signed, ok := scalarBounds(typ)
		if !ok {
			return
		}
		if signed {
			if !nonNegOnly || s0 >= 0 {
				tighten(s0, s1)
			}
		} else if u1 <= math.MaxInt64 {
			tighten(0, int64(u1))
		}
	}
	if analysis != nil {
		var checkInsts []*mir.Inst
		if atInst != nil {
			checkInsts = append(checkInsts, atInst)
		}
		if preheader != nil && len(preheader.Instructions) > 0 {
			checkInsts = append(checkInsts, preheader.Instructions[len(preheader.Instructions)-1])
		}
		for _, inst := range checkInsts {
			state, exists := analysis.StateBeforeIR[inst]
			if !exists {
				continue
			}
			if v, signed, vok := valFromRange(rangeOfValueIR(function, id, state)); vok {
				if signed {
					tighten(v.SMin, v.SMax)
				} else if v.UMax <= math.MaxInt64 {
					tighten(int64(v.UMin), int64(v.UMax))
				}
			}
		}
	}
	if val := function.Value(id); val != nil {
		tightenType(val.Type, false)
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
						tightenType(src.Type, true)
					}
				}
			case mir.OpCall:
				if val.Def.Call != nil {
					switch val.Def.Call.Builtin {
					case "len", "cap":
						tighten(0, math.MaxInt32)
					case "max":
						for _, arg := range val.Def.Call.Args {
							if c, cOK := constantInt64OrArrayLen(function, arg); cOK {
								tighten(c, math.MaxInt64)
							}
						}
					case "min":
						for _, arg := range val.Def.Call.Args {
							if c, cOK := constantInt64OrArrayLen(function, arg); cOK {
								tighten(math.MinInt64, c)
							}
						}
					}
				}
			case mir.OpPhi:
				if len(val.Def.PhiEdges) > 0 {
					var phiLo, phiHi int64
					allKnown := true
					for idx, edge := range val.Def.PhiEdges {
						var eLo, eHi int64
						eOK := false
						if c, cOK := constantInt64OrArrayLen(function, edge.Value); cOK {
							eLo, eHi, eOK = c, c, true
						} else if analysis != nil && edge.Pred != nil && len(edge.Pred.Instructions) > 0 {
							term := edge.Pred.Instructions[len(edge.Pred.Instructions)-1]
							if state, exists := analysis.StateBeforeIR[term]; exists {
								if v, signed, vok := valFromRange(rangeOfValueIR(function, edge.Value, state)); vok {
									if signed {
										eLo, eHi, eOK = v.SMin, v.SMax, true
									} else if v.UMax <= math.MaxInt64 {
										eLo, eHi, eOK = int64(v.UMin), int64(v.UMax), true
									}
								}
							}
						}
						if !eOK {
							allKnown = false
							break
						}
						if idx == 0 {
							phiLo, phiHi = eLo, eHi
						} else {
							phiLo = min(phiLo, eLo)
							phiHi = max(phiHi, eHi)
						}
					}
					if allKnown {
						tighten(phiLo, phiHi)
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

// PopulateLoopFacts populates plan.Facts.Loops from module.IterNumLoops when plan.Facts != nil.
func PopulateLoopFacts(plan *mir.FunctionPlan, module *mir.Module) {
	if plan == nil || plan.Facts == nil || plan.Function == nil || module == nil {
		return
	}
	for header, loop := range module.IterNumLoops {
		if header == nil || header.Function != plan.Function || loop == nil {
			continue
		}
		lp := &LoopPlan{}
		if s, sok := mir.ConstantInt64(plan.Function, loop.Start); sok {
			if e, eok := mir.ConstantInt64(plan.Function, loop.End); eok {
				trips := e - s
				if loop.EndInclusive {
					trips++
				}
				if trips < 0 {
					trips = 0
				}
				lp.HasStaticMaximum = true
				lp.MaximumIterations = int(trips)
			}
		}
		plan.Facts.Loops[header] = lp
	}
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

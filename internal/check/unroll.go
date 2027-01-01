// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"go/constant"
	"go/token"
	"go/types"
	"sort"

	"ruraq.dev/internal/mir"
)

const (
	maxUnrollTrips  = 16
	maxUnrollBlocks = 32
	maxUnrollInsts  = 240
)

// UnrollSmallConstantLoopsIR peels innermost natural loops whose trip count is
// statically bounded by a small constant (<= 16), leaving the original loop as
// a residual fallback that subsequent constant folding and dead-branch pruning
// eliminate. This exposes per-iteration constant indices for SROA and
// closed-world interface specialization.
func UnrollSmallConstantLoopsIR(module *mir.Module, peeled map[*mir.Block]bool) int {
	if module == nil || module.Entry == nil {
		return 0
	}
	if peeled == nil {
		peeled = make(map[*mir.Block]bool)
	}
	total := 0
	for _, fn := range module.Functions {
		if fn == nil || fn.PkgPath != module.Entry.PkgPath || len(fn.Blocks) < 2 {
			continue
		}
		for range 8 {
			if !unrollOneSmallLoopInFuncIR(module, fn, peeled) {
				break
			}
			total++
		}
	}
	return total
}

// UnrollRodataStructPtrSliceLoopsIR unrolls small constant-length loops over
// frozen .rodata []*T slices (such as unicode.PrintRanges in unicode.IsPrint)
// once GlobalLayout is available, turning each iteration's index into a
// constant so RodataStructPtrGlobalForValue resolves every element directly.
func UnrollRodataStructPtrSliceLoopsIR(module *mir.Module, globals *mir.GlobalLayout) int {
	if module == nil || globals == nil {
		return 0
	}
	total := 0
	peeled := make(map[*mir.Block]bool)
	for _, fn := range module.Functions {
		if fn == nil || len(fn.Blocks) < 2 {
			continue
		}
		// Fold len(v) for frozen []*T and []T slices to their constant element count.
		lenFolded := false
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != mir.OpCall || inst.Call == nil ||
					inst.Call.Builtin != "len" || len(inst.Call.Args) != 1 || inst.ID == mir.NoValue {
					continue
				}
				argVal := fn.Value(inst.Call.Args[0])
				if _, si, ok := mir.RodataStructPtrSliceGlobalForValue(fn, argVal, globals); ok {
					c := fn.NewConst(constant.MakeInt64(int64(len(si.Elems))), inst.Type)
					mir.ReplaceValueUses(fn, inst.ID, c)
					lenFolded = true
				} else if _, slInfo, ok := mir.RodataSliceGlobalForValue(fn, argVal, globals); ok {
					c := fn.NewConst(constant.MakeInt64(slInfo.Length), inst.Type)
					mir.ReplaceValueUses(fn, inst.ID, c)
					lenFolded = true
				}
			}
		}
		if !lenFolded {
			continue
		}
		mir.RebuildValueUsers(fn)
		if RefineFunctionIR(fn, nil) > 0 {
			total++
		}
		loops := PlanFunctionLoopsIR(fn, nil)
		if len(loops) == 0 {
			continue
		}
		candidates := make([]*NaturalLoop, 0, len(loops))
		for _, nl := range loops {
			candidates = append(candidates, nl)
		}
		sort.Slice(candidates, func(i, j int) bool {
			return candidates[i].Header.Index < candidates[j].Header.Index
		})
		dominates := iterNumDominatesFunc(fn)
		fnUnrolled := false
		for _, nl := range candidates {
			if nl == nil || nl.Header == nil || peeled[nl.Header] || nl.Header == fn.Blocks[0] {
				continue
			}
			if len(nl.Preheaders) == 0 || len(nl.Latches) == 0 || len(nl.BodyBlocks) > 80 {
				continue
			}
			// Check whether this loop indexes a RodataStructPtrSlice global.
			var sliceLen int
			instCount := 0
			hasDefer := false
			for b := range nl.BodyBlocks {
				instCount += len(b.Instructions)
				for _, inst := range b.Instructions {
					if inst.Operation == mir.OpDefer || inst.Operation == mir.OpRunDefers {
						hasDefer = true
					}
					if inst.Operation == mir.OpIndexAddr && len(inst.Args) == 2 {
						if _, si, ok := mir.RodataStructPtrSliceGlobalForValue(fn, fn.Value(inst.Args[0]), globals); ok && len(si.Elems) >= 1 && len(si.Elems) <= maxUnrollTrips {
							sliceLen = len(si.Elems)
						}
					}
				}
			}
			if hasDefer || sliceLen == 0 || instCount > 450 {
				continue
			}
			// Verify the loop has a guard bounded by sliceLen (either phi < N or (phi+step) < N).
			phis := headerPhis(nl.Header)
			guards := extractLoopGuards(fn, nl, dominates)
			matched := false
			for _, g := range guards {
				for _, dir := range []struct {
					lhs, rhs mir.ValueID
					op       token.Token
				}{
					{g.lhs, g.rhs, g.op},
					{g.rhs, g.lhs, reverseComparison(g.op)},
				} {
					if dir.op != token.LSS {
						continue
					}
					boundVal, ok := mir.ConstantInt64(fn, dir.rhs)
					if !ok || int(boundVal) != sliceLen {
						continue
					}
					if _, isPhi := phis[dir.lhs]; isPhi {
						matched = true
						break
					}
					if lv := fn.Value(dir.lhs); lv != nil && lv.Def != nil && lv.Def.Operation == mir.OpBinOp && lv.Def.Token == token.ADD && len(lv.Def.Args) == 2 {
						if _, isPhi := phis[lv.Def.Args[0]]; isPhi {
							matched = true
							break
						}
						if _, isPhi := phis[lv.Def.Args[1]]; isPhi {
							matched = true
							break
						}
					}
				}
				if matched {
					break
				}
			}
			if !matched {
				continue
			}
			if peelNaturalLoopIR(module, fn, nl, sliceLen) {
				peeled[nl.Header] = true
				fnUnrolled = true
				total++
			}
		}
		if fnUnrolled {
			RefineFunctionIR(fn, nil)
		}
	}
	return total
}

func unrollOneSmallLoopInFuncIR(module *mir.Module, fn *mir.Func, peeled map[*mir.Block]bool) bool {
	loops := PlanFunctionLoopsIR(fn, nil)
	if len(loops) == 0 {
		return false
	}
	candidates := make([]*NaturalLoop, 0, len(loops))
	for _, nl := range loops {
		candidates = append(candidates, nl)
	}
	sort.Slice(candidates, func(i, j int) bool {
		return candidates[i].Header.Index < candidates[j].Header.Index
	})

	dominates := iterNumDominatesFunc(fn)
	for _, nl := range candidates {
		if nl == nil || nl.Header == nil || peeled[nl.Header] || nl.Header == fn.Blocks[0] {
			continue
		}
		if len(nl.Preheaders) == 0 || len(nl.Latches) == 0 || len(nl.BodyBlocks) > maxUnrollBlocks {
			continue
		}
		// Only unroll innermost loops.
		innermost := true
		for _, other := range candidates {
			if other != nl && other.Header != nil && nl.BodyBlocks[other.Header] {
				innermost = false
				break
			}
		}
		if !innermost {
			continue
		}
		instCount := 0
		hasDefer := false
		hasNonBuiltinCall := false
		touchesString := false
		touchesGlobalOrAtomic := false
		touchesStructOrInterface := false
		for b := range nl.BodyBlocks {
			instCount += len(b.Instructions)
			for _, inst := range b.Instructions {
				if inst.Operation == mir.OpDefer || inst.Operation == mir.OpRunDefers {
					hasDefer = true
					break
				}
				if inst.Operation == mir.OpFieldAddr || inst.Operation == mir.OpMakeInterface || inst.Operation == mir.OpTypeAssert ||
					(inst.Operation == mir.OpCall && inst.Call != nil && inst.Call.Builtin == "append") {
					touchesStructOrInterface = true
				}
				if inst.Type != nil {
					if _, isSt := types.Unalias(inst.Type).Underlying().(*types.Struct); isSt || mir.IsInterfaceType(inst.Type) {
						touchesStructOrInterface = true
					}
				}
				if inst.Operation == mir.OpCall && inst.Call != nil && inst.Call.Builtin == "" {
					hasNonBuiltinCall = true
					if ext := inst.Call.ExternalFunction(); ext != nil && ext.PkgPath == "sync/atomic" {
						touchesGlobalOrAtomic = true
					}
					if inst.Call.StaticCallee != nil && inst.Call.StaticCallee.PkgPath == "sync/atomic" {
						touchesGlobalOrAtomic = true
					}
				}
				for _, argID := range inst.Args {
					if av := fn.Value(argID); av != nil && av.Kind == mir.ValGlobal {
						touchesGlobalOrAtomic = true
					}
				}
				if (inst.Operation == mir.OpIndex || inst.Operation == mir.OpSlice) && len(inst.Args) >= 1 {
					if sv := fn.Value(inst.Args[0]); sv != nil && isStringType(sv.Type) {
						touchesString = true
					}
				}
			}
		}
		if hasDefer || touchesGlobalOrAtomic || !touchesStructOrInterface || instCount > maxUnrollInsts {
			continue
		}
		trips, isStringLoop, ok := smallConstantLoopTripsIR(fn, nl, dominates)
		if !ok || trips < 1 || trips > maxUnrollTrips {
			continue
		}
		// Never unroll byte/rune string-scanning loops that still contain
		// un-inlined calls (e.g. utf8.DecodeRuneInString) or large bodies, as
		// unrolling them before inlining blows up caller instruction budgets.
		if (isStringLoop || touchesString) && (hasNonBuiltinCall || instCount > 40) {
			continue
		}
		if peelNaturalLoopIR(module, fn, nl, trips) {
			peeled[nl.Header] = true
			return true
		}
	}
	return false
}

func smallConstantLoopTripsIR(fn *mir.Func, nl *NaturalLoop, dominates func(*mir.Block, *mir.Block) bool) (int, bool, bool) {
	if nl.HasInduction && nl.Proven && nl.Plan.MaximumIterations >= 1 && nl.Plan.MaximumIterations <= maxUnrollTrips {
		return nl.Plan.MaximumIterations, isStringBoundIR(fn, nl.Bound), true
	}
	phis := headerPhis(nl.Header)
	// Case 1: any induction header phi with constant init, constant positive step,
	// and a constant upper bound guard dominating all latches (handles compound
	// loop conditions such as `i < len(attrs) && r.nFront < len(r.front)`).
	guards := extractLoopGuards(fn, nl, dominates)
	for _, g := range guards {
		for _, dir := range []struct {
			lhs, rhs mir.ValueID
			op       token.Token
		}{
			{g.lhs, g.rhs, g.op},
			{g.rhs, g.lhs, reverseComparison(g.op)},
		} {
			if dir.op != token.LSS && dir.op != token.LEQ {
				continue
			}
			phi, ok := phis[dir.lhs]
			if !ok {
				continue
			}
			initVal, initOK := constantPreheaderInitIR(fn, phi, nl.BodyBlocks)
			if !initOK {
				continue
			}
			boundVal, boundOK := staticConstIntOrLenIR(fn, dir.rhs)
			if !boundOK {
				continue
			}
			step, stepOK := constantBackEdgeStepIR(fn, phi, nl.BodyBlocks)
			if !stepOK || step <= 0 {
				continue
			}
			var trips int64
			if dir.op == token.LSS {
				if boundVal <= initVal {
					return 1, isStringBoundIR(fn, dir.rhs), true
				}
				trips = (boundVal - initVal + step - 1) / step
			} else {
				if boundVal < initVal {
					return 1, isStringBoundIR(fn, dir.rhs), true
				}
				trips = (boundVal-initVal)/step + 1
			}
			if trips >= 1 && trips <= maxUnrollTrips {
				return int(trips), isStringBoundIR(fn, dir.rhs), true
			}
		}
	}
	// Case 2: shrinking slice/string loop with constant initial length <= maxUnrollTrips.
	var preheader *mir.Block
	if len(nl.Preheaders) == 1 {
		preheader = nl.Preheaders[0]
	}
	for _, g := range guards {
		seqPhi, ok := matchNonEmptySeqGuard(fn, g, phis)
		if !ok {
			continue
		}
		initID, ok := singlePreheaderValueIR(seqPhi, nl.BodyBlocks)
		if !ok {
			continue
		}
		initLen, ok := staticConstSeqLenIR(fn, initID)
		if !ok || initLen < 1 || initLen > maxUnrollTrips {
			continue
		}
		edges := backEdgeMap(seqPhi, nl.BodyBlocks)
		if len(edges) == 0 {
			continue
		}
		allShrink := true
		for _, nextID := range edges {
			if !isShrinkingSliceStep(fn, nextID, seqPhi.ID, nl.BodyBlocks, nil, preheader, 0) {
				allShrink = false
				break
			}
		}
		if allShrink {
			return int(initLen), isStringType(seqPhi.Type), true
		}
	}
	// Case 3: peel 1 iteration of a loop whose header carries a struct or
	// interface phi (e.g. Value.Resolve's `for i := 0; i < 100`) so iteration 0
	// sees the concrete preheader value and can exit before entering the loop.
	for _, phi := range phis {
		if phi == nil || phi.Type == nil {
			continue
		}
		_, isStruct := types.Unalias(phi.Type).Underlying().(*types.Struct)
		if !isStruct && !mir.IsInterfaceType(phi.Type) {
			continue
		}
		if _, ok := singlePreheaderValueIR(phi, nl.BodyBlocks); ok {
			return 1, false, true
		}
	}
	return 0, false, false
}

func isStringBoundIR(fn *mir.Func, id mir.ValueID) bool {
	if fn == nil || id == mir.NoValue {
		return false
	}
	v := fn.Value(id)
	if v == nil {
		return false
	}
	if v.Kind == mir.ValConst {
		// Check if any string index/slice uses this loop's header — conservatively
		// detect len(str) when not yet folded.
		return false
	}
	if v.Def != nil && v.Def.Operation == mir.OpCall && v.Def.Call != nil && v.Def.Call.Builtin == "len" && len(v.Def.Call.Args) == 1 {
		arg := fn.Value(v.Def.Call.Args[0])
		return arg != nil && isStringType(arg.Type)
	}
	return false
}

func constantPreheaderInitIR(fn *mir.Func, phi *mir.Inst, bodyBlocks map[*mir.Block]bool) (int64, bool) {
	var val int64
	seen := false
	for _, e := range phi.PhiEdges {
		if bodyBlocks[e.Pred] {
			continue
		}
		c, ok := mir.ConstantInt64(fn, e.Value)
		if !ok {
			return 0, false
		}
		if !seen {
			val = c
			seen = true
		} else if c != val {
			return 0, false
		}
	}
	return val, seen
}

func singlePreheaderValueIR(phi *mir.Inst, bodyBlocks map[*mir.Block]bool) (mir.ValueID, bool) {
	var id mir.ValueID
	seen := false
	for _, e := range phi.PhiEdges {
		if bodyBlocks[e.Pred] {
			continue
		}
		if !seen {
			id = e.Value
			seen = true
		} else if e.Value != id {
			return mir.NoValue, false
		}
	}
	return id, seen
}

func constantBackEdgeStepIR(fn *mir.Func, phi *mir.Inst, bodyBlocks map[*mir.Block]bool) (int64, bool) {
	var step int64
	seen := false
	for _, e := range phi.PhiEdges {
		if !bodyBlocks[e.Pred] {
			continue
		}
		v := fn.Value(e.Value)
		if v == nil || v.Def == nil || v.Def.Operation != mir.OpBinOp || v.Def.Token != token.ADD || len(v.Def.Args) != 2 {
			return 0, false
		}
		var delta int64
		var ok bool
		if v.Def.Args[0] == phi.ID {
			delta, ok = mir.ConstantInt64(fn, v.Def.Args[1])
		} else if v.Def.Args[1] == phi.ID {
			delta, ok = mir.ConstantInt64(fn, v.Def.Args[0])
		}
		if !ok {
			return 0, false
		}
		if !seen {
			step = delta
			seen = true
		} else if delta != step {
			return 0, false
		}
	}
	return step, seen
}

func staticConstIntOrLenIR(fn *mir.Func, id mir.ValueID) (int64, bool) {
	if c, ok := mir.ConstantInt64(fn, id); ok {
		return c, true
	}
	v := fn.Value(id)
	if v == nil || v.Def == nil || v.Def.Operation != mir.OpCall || v.Def.Call == nil || v.Def.Call.Builtin != "len" || len(v.Def.Call.Args) != 1 {
		return 0, false
	}
	return staticConstSeqLenIR(fn, v.Def.Call.Args[0])
}

func staticConstSeqLenIR(fn *mir.Func, id mir.ValueID) (int64, bool) {
	if fn == nil {
		return 0, false
	}
	type seqLenRes struct {
		n  int64
		ok bool
	}
	r := mir.EvalValue(fn, id, seqLenRes{}, func(v *mir.Value, rec func(mir.ValueID) seqLenRes) seqLenRes {
		if v == nil {
			return seqLenRes{}
		}
		if v.Kind == mir.ValConst && v.Const != nil && v.Const.Kind() == constant.String {
			return seqLenRes{int64(len(constant.StringVal(v.Const))), true}
		}
		if v.IsNil() {
			if _, ok := types.Unalias(v.Type).Underlying().(*types.Slice); ok {
				return seqLenRes{0, true}
			}
		}
		if layout, ok := staticSliceLayoutOfIR(fn, v, nil); ok {
			return seqLenRes{layout.Length, true}
		}
		if v.Def != nil {
			switch v.Def.Operation {
			case mir.OpChangeType:
				if len(v.Def.Args) == 1 {
					return rec(v.Def.Args[0])
				}
			case mir.OpSlice:
				if len(v.Def.Args) >= 1 {
					base := fn.Value(v.Def.Args[0])
					if base == nil || base.Type == nil {
						return seqLenRes{}
					}
					var baseLen int64
					var haveBase bool
					if ptr, ok := types.Unalias(base.Type).Underlying().(*types.Pointer); ok {
						if arr, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Array); ok {
							baseLen = arr.Len()
							haveBase = true
						}
					} else if arr, ok := types.Unalias(base.Type).Underlying().(*types.Array); ok {
						baseLen = arr.Len()
						haveBase = true
					} else {
						br := rec(v.Def.Args[0])
						baseLen, haveBase = br.n, br.ok
					}
					if haveBase {
						low := int64(0)
						if len(v.Def.Args) >= 2 && v.Def.Args[1] != mir.NoValue {
							c, ok := mir.ConstantInt64(fn, v.Def.Args[1])
							if !ok || c < 0 {
								return seqLenRes{}
							}
							low = c
						}
						high := baseLen
						if len(v.Def.Args) >= 3 && v.Def.Args[2] != mir.NoValue {
							c, ok := mir.ConstantInt64(fn, v.Def.Args[2])
							if !ok || c < low || c > baseLen {
								return seqLenRes{}
							}
							high = c
						}
						if high >= low {
							return seqLenRes{high - low, true}
						}
					}
				}
			}
		}
		return seqLenRes{}
	})
	return r.n, r.ok
}

func peelNaturalLoopIR(module *mir.Module, fn *mir.Func, nl *NaturalLoop, trips int) bool {
	isBody := nl.BodyBlocks
	// Order body blocks deterministically with Header first.
	bodyList := make([]*mir.Block, 0, len(isBody))
	bodyList = append(bodyList, nl.Header)
	for _, b := range fn.Blocks {
		if b != nl.Header && isBody[b] {
			bodyList = append(bodyList, b)
		}
	}

	// Collect exit blocks (blocks outside the loop with a predecessor inside).
	exitSet := make(map[*mir.Block]bool)
	var exits []*mir.Block
	for _, b := range bodyList {
		for _, succ := range b.Successors {
			if !isBody[succ] && !exitSet[succ] {
				exitSet[succ] = true
				exits = append(exits, succ)
			}
		}
	}

	// Ensure LCSSA: every value defined inside the loop that is used outside the
	// loop must only be referenced via OpPhi edges in exit blocks.
	var needLCSSA []*mir.Value
	seenLCSSA := make(map[mir.ValueID]bool)
	for _, b := range bodyList {
		for _, inst := range b.Instructions {
			if inst.ID == mir.NoValue {
				continue
			}
			v := fn.Value(inst.ID)
			if v == nil {
				continue
			}
			for _, user := range v.Users {
				if user.Block == nil || isBody[user.Block] {
					continue
				}
				if user.Operation == mir.OpPhi && exitSet[user.Block] {
					// Check if every edge referencing v.ID comes from inside the loop.
					allFromBody := true
					for _, e := range user.PhiEdges {
						if e.Value == v.ID && !isBody[e.Pred] {
							allFromBody = false
							break
						}
					}
					if allFromBody {
						continue
					}
				}
				if !seenLCSSA[v.ID] {
					seenLCSSA[v.ID] = true
					needLCSSA = append(needLCSSA, v)
				}
			}
		}
	}
	if len(needLCSSA) > 0 {
		// For each value needing LCSSA, find the unique exit block E whose
		// predecessors are all inside the loop and that contains (or, when
		// len(exits) == 1, dominates) all outside uses of v.
		targetExit := make(map[*mir.Value]*mir.Block, len(needLCSSA))
		for _, v := range needLCSSA {
			var chosen *mir.Block
			if len(exits) == 1 {
				chosen = exits[0]
			} else {
				for _, u := range v.Users {
					if u.Block == nil || isBody[u.Block] {
						continue
					}
					if !exitSet[u.Block] {
						return false
					}
					if chosen == nil {
						chosen = u.Block
					} else if chosen != u.Block {
						return false
					}
				}
			}
			if chosen == nil {
				return false
			}
			for _, pred := range chosen.Predecessors {
				if !isBody[pred] {
					return false
				}
			}
			targetExit[v] = chosen
		}
		phisByExit := make(map[*mir.Block][]*mir.Inst)
		for _, v := range needLCSSA {
			exit := targetExit[v]
			phiID := mir.ValueID(len(fn.Values))
			edges := make([]mir.PhiEdge, 0, len(exit.Predecessors))
			args := make([]mir.ValueID, 0, len(exit.Predecessors))
			for _, pred := range exit.Predecessors {
				edges = append(edges, mir.PhiEdge{Pred: pred, Value: v.ID})
				args = append(args, v.ID)
			}
			phiInst := &mir.Inst{
				ID:        phiID,
				Operation: mir.OpPhi,
				Type:      v.Type,
				Position:  v.Pos,
				Block:     exit,
				Args:      args,
				PhiEdges:  edges,
			}
			fn.Values = append(fn.Values, &mir.Value{
				ID:       phiID,
				Kind:     mir.ValInstr,
				Type:     v.Type,
				Pos:      v.Pos,
				Function: fn,
				Def:      phiInst,
			})
			phisByExit[exit] = append(phisByExit[exit], phiInst)
			// Rewrite all outside-loop uses of v.ID to phiID.
			for _, blk := range fn.Blocks {
				if isBody[blk] {
					continue
				}
				for _, u := range blk.Instructions {
					if u == phiInst {
						continue
					}
					replaceInstOperandIR(u, v.ID, phiID)
				}
			}
		}
		for exit, phis := range phisByExit {
			exit.Instructions = append(phis, exit.Instructions...)
		}
		mir.RebuildValueUsers(fn)
	}

	// Snapshot header phis before mutation.
	var headerPhiInsts []*mir.Inst
	for _, inst := range nl.Header.Instructions {
		if inst.Operation == mir.OpPhi {
			headerPhiInsts = append(headerPhiInsts, inst)
		}
	}

	// Allocate cloned blocks for each peeled iteration 0..trips-1.
	clones := make([]map[*mir.Block]*mir.Block, trips)
	valMaps := make([]map[mir.ValueID]mir.ValueID, trips)
	for iter := range trips {
		clones[iter] = make(map[*mir.Block]*mir.Block, len(bodyList))
		valMaps[iter] = make(map[mir.ValueID]mir.ValueID)
		for _, b := range bodyList {
			clones[iter][b] = &mir.Block{
				Function: fn,
			}
		}
	}

	mapVal := func(iter int, id mir.ValueID) mir.ValueID {
		if id == mir.NoValue {
			return mir.NoValue
		}
		if mapped, ok := valMaps[iter][id]; ok {
			return mapped
		}
		return id
	}

	// Build each peeled iteration.
	for iter := range trips {
		// 1. Handle header phis for this iteration.
		for _, phi := range headerPhiInsts {
			var edges []mir.PhiEdge
			if iter == 0 {
				for _, e := range phi.PhiEdges {
					if !isBody[e.Pred] {
						edges = append(edges, e)
					}
				}
			} else {
				for _, e := range phi.PhiEdges {
					if isBody[e.Pred] {
						edges = append(edges, mir.PhiEdge{
							Pred:  clones[iter-1][e.Pred],
							Value: mapVal(iter-1, e.Value),
						})
					}
				}
			}
			if len(edges) == 1 {
				valMaps[iter][phi.ID] = edges[0].Value
				continue
			}
			newID := mir.ValueID(len(fn.Values))
			origVal := fn.Value(phi.ID)
			args := make([]mir.ValueID, len(edges))
			for k, e := range edges {
				args[k] = e.Value
			}
			ci := &mir.Inst{
				ID:        newID,
				Operation: mir.OpPhi,
				Type:      phi.Type,
				Position:  phi.Position,
				Block:     clones[iter][nl.Header],
				Args:      args,
				PhiEdges:  edges,
			}
			fn.Values = append(fn.Values, &mir.Value{
				ID:       newID,
				Kind:     mir.ValInstr,
				Type:     origVal.Type,
				Pos:      origVal.Pos,
				Function: fn,
				Def:      ci,
			})
			valMaps[iter][phi.ID] = newID
			clones[iter][nl.Header].Instructions = append(clones[iter][nl.Header].Instructions, ci)
		}

		// 2. Allocate value IDs for all non-header-phi instructions in this iteration.
		for _, b := range bodyList {
			cb := clones[iter][b]
			for _, oi := range b.Instructions {
				if b == nl.Header && oi.Operation == mir.OpPhi {
					continue
				}
				ci := *oi
				ci.Block = cb
				ci.Args = nil
				ci.PhiEdges = nil
				ci.Call = nil
				ci.Select = nil
				ci.Targets = nil
				if oi.ID != mir.NoValue {
					newID := mir.ValueID(len(fn.Values))
					origVal := fn.Value(oi.ID)
					ci.ID = newID
					fn.Values = append(fn.Values, &mir.Value{
						ID:       newID,
						Kind:     mir.ValInstr,
						Type:     origVal.Type,
						Pos:      origVal.Pos,
						Function: fn,
						Def:      &ci,
					})
					valMaps[iter][oi.ID] = newID
				}
				cb.Instructions = append(cb.Instructions, &ci)
			}
		}

		// 3. Remap operands, phi edges, and branch targets.
		phiBlockMap := make(map[*mir.Block]*mir.Block, len(bodyList))
		succBlockMap := make(map[*mir.Block]*mir.Block, len(bodyList))
		for _, b := range bodyList {
			phiBlockMap[b] = clones[iter][b]
			succBlockMap[b] = clones[iter][b]
		}
		if iter+1 < trips {
			succBlockMap[nl.Header] = clones[iter+1][nl.Header]
		} else {
			succBlockMap[nl.Header] = nl.Header
		}
		resolveSucc := func(b *mir.Block) *mir.Block {
			if m, ok := succBlockMap[b]; ok {
				return m
			}
			return b
		}
		resolvePhiPred := func(b *mir.Block) *mir.Block {
			if m, ok := phiBlockMap[b]; ok {
				return m
			}
			return b
		}
		iterMapVal := func(id mir.ValueID) mir.ValueID {
			return mapVal(iter, id)
		}
		edgesBySite := make(map[*mir.Inst][]*mir.CallEdge)
		for _, e := range fn.Calls {
			if e != nil && e.CallSite != nil {
				edgesBySite[e.CallSite] = append(edgesBySite[e.CallSite], e)
			}
		}
		for _, b := range bodyList {
			cb := clones[iter][b]
			ciIdx := 0
			if b == nl.Header {
				// Skip emitted header phis.
				for ciIdx < len(cb.Instructions) && cb.Instructions[ciIdx].Operation == mir.OpPhi {
					ciIdx++
				}
			}
			for _, oi := range b.Instructions {
				if b == nl.Header && oi.Operation == mir.OpPhi {
					continue
				}
				ci := cb.Instructions[ciIdx]
				ciIdx++
				if oi.Operation == mir.OpPhi {
					remapInstOperandsIR(ci, oi, iterMapVal, phiBlockMap)
					for k := range ci.PhiEdges {
						if ci.PhiEdges[k].Pred == nil {
							ci.PhiEdges[k].Pred = resolvePhiPred(oi.PhiEdges[k].Pred)
						}
					}
				} else {
					remapInstOperandsIR(ci, oi, iterMapVal, succBlockMap)
					for k := range ci.Targets {
						if ci.Targets[k] == nil {
							ci.Targets[k] = resolveSucc(oi.Targets[k])
						}
					}
					if module != nil {
						for _, origEdge := range edgesBySite[oi] {
							newEdge := &mir.CallEdge{
								Caller:            fn,
								Callee:            origEdge.Callee,
								CallSite:          ci,
								Kind:              origEdge.Kind,
								External:          origEdge.External,
								TargetName:        origEdge.TargetName,
								FunctionParameter: origEdge.FunctionParameter,
								Position:          origEdge.Position,
							}
							if len(origEdge.Arguments) > 0 {
								newEdge.Arguments = make([]mir.ValueID, len(origEdge.Arguments))
								for k, a := range origEdge.Arguments {
									newEdge.Arguments[k] = iterMapVal(a)
								}
							}
							if len(origEdge.Captures) > 0 {
								newEdge.Captures = make([]mir.ValueID, len(origEdge.Captures))
								for k, c := range origEdge.Captures {
									newEdge.Captures[k] = iterMapVal(c)
								}
							}
							fn.Calls = append(fn.Calls, newEdge)
							module.CallEdges = append(module.CallEdges, newEdge)
						}
					}
				}
			}
			cb.Successors = make([]*mir.Block, len(b.Successors))
			for k, succ := range b.Successors {
				cb.Successors[k] = resolveSucc(succ)
			}
		}

		// 4. Add exit phi edges for edges leaving this iteration into exit blocks.
		for _, b := range bodyList {
			for _, succ := range b.Successors {
				if isBody[succ] {
					continue
				}
				for _, inst := range succ.Instructions {
					if inst.Operation != mir.OpPhi {
						continue
					}
					for _, e := range inst.PhiEdges {
						if e.Pred == b {
							mappedVal := mapVal(iter, e.Value)
							inst.PhiEdges = append(inst.PhiEdges, mir.PhiEdge{
								Pred:  clones[iter][b],
								Value: mappedVal,
							})
							inst.Args = append(inst.Args, mappedVal)
							break
						}
					}
				}
			}
		}
	}

	// 5. Redirect outside preheaders to clones[0][nl.Header].
	for _, pred := range nl.Preheaders {
		for k, succ := range pred.Successors {
			if succ == nl.Header {
				pred.Successors[k] = clones[0][nl.Header]
			}
		}
		if len(pred.Instructions) > 0 {
			term := pred.Instructions[len(pred.Instructions)-1]
			for k, target := range term.Targets {
				if target == nl.Header {
					term.Targets[k] = clones[0][nl.Header]
				}
			}
		}
	}

	// 6. Update residual header phis: replace outside-preheader edges with edges
	// from the last peeled iteration's latches.
	for _, phi := range headerPhiInsts {
		newEdges := make([]mir.PhiEdge, 0, len(phi.PhiEdges))
		newArgs := make([]mir.ValueID, 0, len(phi.PhiEdges))
		for _, e := range phi.PhiEdges {
			if !isBody[e.Pred] {
				continue
			}
			// Keep residual back-edge.
			newEdges = append(newEdges, e)
			newArgs = append(newArgs, e.Value)
			// Add entry edge from last peeled iteration's corresponding latch.
			peeledVal := mapVal(trips-1, e.Value)
			newEdges = append(newEdges, mir.PhiEdge{
				Pred:  clones[trips-1][e.Pred],
				Value: peeledVal,
			})
			newArgs = append(newArgs, peeledVal)
		}
		phi.PhiEdges = newEdges
		phi.Args = newArgs
	}

	// 7. Insert cloned blocks into fn.Blocks right before nl.Header.
	headerIdx := 0
	for idx, b := range fn.Blocks {
		if b == nl.Header {
			headerIdx = idx
			break
		}
	}
	inserted := make([]*mir.Block, 0, trips*len(bodyList))
	for iter := range trips {
		for _, b := range bodyList {
			inserted = append(inserted, clones[iter][b])
		}
	}
	newBlocks := make([]*mir.Block, 0, len(fn.Blocks)+len(inserted))
	newBlocks = append(newBlocks, fn.Blocks[:headerIdx]...)
	newBlocks = append(newBlocks, inserted...)
	newBlocks = append(newBlocks, fn.Blocks[headerIdx:]...)
	fn.Blocks = newBlocks

	rebuildCFGAndDomIR(fn)
	mir.RebuildValueUsers(fn)
	return true
}

func replaceInstOperandIR(inst *mir.Inst, oldID, newID mir.ValueID) {
	for i, a := range inst.Args {
		if a == oldID {
			inst.Args[i] = newID
		}
	}
	for i := range inst.PhiEdges {
		if inst.PhiEdges[i].Value == oldID {
			inst.PhiEdges[i].Value = newID
		}
	}
	if inst.Call != nil {
		if inst.Call.Value == oldID {
			inst.Call.Value = newID
		}
		for i, a := range inst.Call.Args {
			if a == oldID {
				inst.Call.Args[i] = newID
			}
		}
	}
	if inst.Select != nil {
		for i := range inst.Select.States {
			if inst.Select.States[i].Chan == oldID {
				inst.Select.States[i].Chan = newID
			}
			if inst.Select.States[i].Send == oldID {
				inst.Select.States[i].Send = newID
			}
		}
	}
}

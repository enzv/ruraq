// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Architectural registers and liveness allocation
//
// The BPF machine provides eleven 64-bit registers with fixed roles:
//
//	R0      returns entry, helper, kfunc, and scalar subprogram values; caller-saved
//	R1-R5   carry entry context and call arguments; calls may clobber them
//	R6-R9   hold callee-saved scalar values; subprograms preserve them in spill slots
//	R10     read-only frame pointer
//
// The allocator computes control-flow-graph liveness across conditional branches, loop
// backedges, and deferred cleanup. Scalar IR values with non-overlapping live intervals
// are assigned to R6 through R9; remaining values spill to stack slots. Pointer and
// phi values retain dedicated slots so verifier provenance and edge-copy semantics stay
// explicit.
//
// # Stack frame layout and compiler budgets
//
// Each BPF function frame grows downward from R10 with a hard ceiling of
// [MaxStackBytes] (512 bytes), and the final instruction stream is checked against
// [MaxProgramInstructions]. Frame regions are allocated in negative offset order from 0
// down to -512. Frames may contain saved registers, the entry context pointer, phi and
// pointer slots, spilled scalars, local aggregates, slice backing, result buffers, or
// asynchronous state.
//
// Every compiled program must satisfy the compiler budgets before object emission. A
// specific Linux kernel verifier may enforce tighter runtime or complexity limits.
package bpf

import (
	"go/token"
	"go/types"
	"math/bits"
	"sort"

	"github.com/cilium/ebpf/asm"
)

type liveInterval struct {
	value      ValueID
	start      int
	end        int
	regAllowed bool
}

type scalarAllocation struct {
	registers map[ValueID]asm.Register
	intervals []liveInterval
}

// copyHint records a register or SSA-peer affinity to reduce mov64 copies
// during lowering without ever introducing extra spills.
type copyHint struct {
	fixedReg  asm.Register
	hasFixed  bool
	peerValue ValueID
	hasPeer   bool
	weight    uint16
}

func collectCopyHints(fn *FunctionIR, omitted map[*InstructionIR]bool) []copyHint {
	if fn == nil || len(fn.Values) == 0 {
		return nil
	}
	hints := make([]copyHint, len(fn.Values))
	recordPeer := func(dst, peer ValueID, weight uint16) {
		if int(dst) >= len(hints) || dst == NoValue || peer == NoValue || dst == peer {
			return
		}
		if weight > hints[dst].weight {
			hints[dst] = copyHint{peerValue: peer, hasPeer: true, weight: weight}
		}
	}
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if omitted[inst] || inst.ID == NoValue {
				continue
			}
			switch inst.Operation {
			case IROpPhi:
				for _, edge := range inst.PhiEdges {
					recordPeer(inst.ID, edge.Value, 4)
					recordPeer(edge.Value, inst.ID, 4)
				}
			case IROpConvert, IROpChangeType:
				if len(inst.Args) == 1 {
					src := fn.Value(inst.Args[0])
					dst := fn.Value(inst.ID)
					if src != nil && dst != nil && isScalar(src.Type) && isScalar(dst.Type) &&
						scalarWidth(src.Type) == scalarWidth(dst.Type) {
						recordPeer(inst.ID, inst.Args[0], 3)
					}
				}
			}
		}
	}
	return hints
}

func preferredRegister(id ValueID, hints []copyHint, assigned map[ValueID]asm.Register, freeMask uint16) (asm.Register, bool) {
	if int(id) >= len(hints) {
		return 0, false
	}
	h := hints[id]
	if h.hasFixed && (freeMask&regMaskBit(h.fixedReg)) != 0 {
		return h.fixedReg, true
	}
	if h.hasPeer {
		if reg, ok := assigned[h.peerValue]; ok && (freeMask&regMaskBit(reg)) != 0 {
			return reg, true
		}
	}
	return 0, false
}

// valueBitset is a dense bitset keyed by ValueID, avoiding per-block map
// allocations during CFG liveness analysis.
type valueBitset []uint64

func newValueBitset(numValues int) valueBitset {
	words := (numValues + 63) / 64
	if words == 0 {
		return nil
	}
	return make(valueBitset, words)
}

func (s valueBitset) add(id ValueID) {
	idx := int(id) / 64
	if idx >= 0 && idx < len(s) {
		s[idx] |= uint64(1) << (uint(id) & 63)
	}
}

func (s valueBitset) has(id ValueID) bool {
	idx := int(id) / 64
	return idx >= 0 && idx < len(s) && (s[idx]&(uint64(1)<<(uint(id)&63))) != 0
}

func (s valueBitset) clearAll() {
	clear(s)
}

func (s valueBitset) forEach(fn func(ValueID)) {
	for wordIdx, word := range s {
		for word != 0 {
			tz := bits.TrailingZeros64(word)
			fn(ValueID(wordIdx*64 + tz))
			word &= word - 1
		}
	}
}

func (s valueBitset) orWith(other valueBitset) {
	for i := range s {
		s[i] |= other[i]
	}
}

func (s valueBitset) orAndNot(other, mask valueBitset) {
	for i := range s {
		s[i] |= other[i] &^ mask[i]
	}
}

func (s valueBitset) equal(other valueBitset) bool {
	if len(s) != len(other) {
		return false
	}
	for i := range s {
		if s[i] != other[i] {
			return false
		}
	}
	return true
}

func (s valueBitset) copyFrom(other valueBitset) {
	copy(s, other)
}

func isRingbufReserveCall(value *ValueIR) bool {
	if value == nil || value.Def == nil || value.Def.Call == nil {
		return false
	}
	call := value.Def.Call
	var name string
	var signature *types.Signature
	if call.StaticCallee != nil {
		name = call.StaticCallee.Name
		signature = call.StaticCallee.Signature
	} else if call.StaticExt != nil {
		name = call.StaticExt.Name
		signature = call.StaticExt.Signature
	}
	return name == "Reserve" && signature != nil && signature.Recv() != nil
}

// forEachClosureCapture invokes visit for each captured binding of a
// lazily-materialized IROpMakeClosure referenced by id (transitively).
func forEachClosureCapture(function *FunctionIR, id ValueID, visit func(ValueID)) {
	if function == nil || id == NoValue {
		return
	}
	val := function.Value(id)
	if val == nil || val.Def == nil || val.Def.Operation != IROpMakeClosure || len(val.Def.Args) < 2 {
		return
	}
	var seen map[ValueID]bool
	var walk func(ValueID)
	walk = func(cur ValueID) {
		v := function.Value(cur)
		if v == nil || v.Def == nil || v.Def.Operation != IROpMakeClosure || len(v.Def.Args) < 2 {
			return
		}
		if seen == nil {
			seen = make(map[ValueID]bool)
		}
		if seen[cur] {
			return
		}
		seen[cur] = true
		for _, capID := range v.Def.Args[1:] {
			if capID == NoValue {
				continue
			}
			visit(capID)
			walk(capID)
		}
	}
	walk(id)
}

// forEachImplicitUse invokes visit for every ValueID that lowering reads
// indirectly when emitting instruction (packet view roots, static slice
// backings, and lazily-materialized closure captures).
func forEachImplicitUse(function *FunctionIR, analysis *functionAnalysis, instruction *InstructionIR, visit func(ValueID)) {
	if function == nil || instruction == nil {
		return
	}
	if analysis != nil {
		if instruction.ID != NoValue {
			if view, ok := analysisPacketViewForIR(analysis, instruction.ID); ok && view.root != NoValue && view.root != instruction.ID {
				visit(view.root)
			}
		}
		if instruction.Operation == IROpIf {
			if guard, ok := analysisPacketGuardForInstructionIR(analysis, instruction); ok && guard.root != NoValue {
				visit(guard.root)
			}
		}
		if instruction.Operation == IROpCall && instruction.Call != nil && len(instruction.Call.Args) > 0 {
			if view, ok := analysisPacketViewForIR(analysis, instruction.Call.Args[0]); ok && view.root != NoValue {
				visit(view.root)
			}
			if ext := instruction.Call.ExternalFunction(); ext != nil && ext.PkgPath == "net" && ext.Name == "DialUDP" && len(instruction.Call.Args) == 3 {
				if raddr := function.Value(instruction.Call.Args[2]); raddr != nil && raddr.Def != nil && raddr.Def.Operation == IROpCall && raddr.Def.Call != nil && isNetUDPAddrFromAddrPortIR(raddr.Def.Call.ExternalFunction()) && len(raddr.Def.Call.Args) == 1 {
					visit(raddr.Def.Call.Args[0])
				}
			}
		}
	}
	if instruction.Operation == IROpSlice && instruction.ID != NoValue {
		if layout, ok := staticSliceLayoutOfIR(function, function.Value(instruction.ID), make(map[ValueID]bool)); ok && layout.backing != NoValue && layout.backing != instruction.ID {
			visit(layout.backing)
		}
	}
	if instruction.Operation != IROpMakeClosure {
		for _, arg := range instruction.Args {
			forEachClosureCapture(function, arg, visit)
		}
		if instruction.Call != nil {
			forEachClosureCapture(function, instruction.Call.Value, visit)
			for _, arg := range instruction.Call.Args {
				forEachClosureCapture(function, arg, visit)
			}
		}
		if instruction.Select != nil {
			for _, state := range instruction.Select.States {
				forEachClosureCapture(function, state.Chan, visit)
				forEachClosureCapture(function, state.Send, visit)
			}
		}
	}
}

// forEachInstructionUse invokes visit for every explicit and implicit ValueID
// read by a non-Phi instruction.
func forEachInstructionUse(function *FunctionIR, analysis *functionAnalysis, instruction *InstructionIR, visit func(ValueID)) {
	if instruction == nil {
		return
	}
	for _, operand := range instruction.Args {
		if operand != NoValue {
			visit(operand)
		}
	}
	if instruction.Call != nil {
		if instruction.Call.Value != NoValue {
			visit(instruction.Call.Value)
		}
		for _, operand := range instruction.Call.Args {
			if operand != NoValue {
				visit(operand)
			}
		}
	}
	if instruction.Select != nil {
		for _, state := range instruction.Select.States {
			if state.Chan != NoValue {
				visit(state.Chan)
			}
			if state.Send != NoValue {
				visit(state.Send)
			}
		}
	}
	forEachImplicitUse(function, analysis, instruction, visit)
}

// allocateScalars assigns scalar values to callee-saved registers and returns
// conservative linear intervals for values that need stack slots. CFG liveness extends
// intervals across branches and loop backedges. Pointer values and phi results stay in
// dedicated stack slots so their verifier type and edge-copy semantics remain explicit.
// rpoBlocks returns the blocks of function in reverse post-order starting from
// entry (with any unreachable blocks appended deterministically). Ordering
// linear-scan positions in RPO keeps inlined subgraphs contiguous within their
// caller branch and places loop exits after loop bodies.
func rpoBlocks(blocks []*BlockIR) []*BlockIR {
	if len(blocks) <= 1 {
		return blocks
	}
	inFunc := make(map[*BlockIR]bool, len(blocks))
	for _, b := range blocks {
		inFunc[b] = true
	}
	visited := make(map[*BlockIR]bool, len(blocks))
	post := make([]*BlockIR, 0, len(blocks))
	var dfs func(*BlockIR)
	dfs = func(b *BlockIR) {
		if b == nil || !inFunc[b] || visited[b] {
			return
		}
		visited[b] = true
		for _, succ := range b.Successors {
			dfs(succ)
		}
		post = append(post, b)
	}
	dfs(blocks[0])
	rpo := make([]*BlockIR, 0, len(blocks))
	for i := len(post) - 1; i >= 0; i-- {
		rpo = append(rpo, post[i])
	}
	for _, b := range blocks {
		if !visited[b] {
			rpo = append(rpo, b)
		}
	}
	return rpo
}

func allocateScalars(function *FunctionIR, analysis *functionAnalysis, reservedRegisters ...asm.Register) scalarAllocation {
	if function == nil {
		return scalarAllocation{}
	}
	var omitted map[*InstructionIR]bool
	if analysis != nil {
		omitted = analysis.OmittedRangeInstrsIR
	}
	orderedBlocks := rpoBlocks(function.Blocks)
	positions := make(map[*InstructionIR]int)
	blockStarts := make(map[*BlockIR]int, len(orderedBlocks))
	blockEnds := make(map[*BlockIR]int, len(orderedBlocks))
	implicitUsers := make(map[ValueID][]*InstructionIR)
	position := 0
	for _, block := range orderedBlocks {
		blockStart := position
		for _, instruction := range block.Instructions {
			if omitted[instruction] {
				continue
			}
			positions[instruction] = position
			position++
			forEachImplicitUse(function, analysis, instruction, func(used ValueID) {
				implicitUsers[used] = append(implicitUsers[used], instruction)
			})
		}
		blockStarts[block] = blockStart
		blockEnds[block] = position - 1
	}
	if position == 0 {
		return scalarAllocation{}
	}
	liveIn, liveOut := computeBlockLiveness(function, analysis, omitted)
	firstLiveBlockStart := make([]int, len(function.Values))
	for i := range firstLiveBlockStart {
		firstLiveBlockStart[i] = position
	}
	lastLiveBlockEnd := make([]int, len(function.Values))
	for _, block := range orderedBlocks {
		start := blockStarts[block]
		end := blockEnds[block]
		if end < start {
			continue
		}
		liveIn[block].forEach(func(value ValueID) {
			if int(value) < len(firstLiveBlockStart) && start < firstLiveBlockStart[value] {
				firstLiveBlockStart[value] = start
			}
			if int(value) < len(lastLiveBlockEnd) && end > lastLiveBlockEnd[value] {
				lastLiveBlockEnd[value] = end
			}
		})
		liveOut[block].forEach(func(value ValueID) {
			if int(value) < len(firstLiveBlockStart) && start < firstLiveBlockStart[value] {
				firstLiveBlockStart[value] = start
			}
			if int(value) < len(lastLiveBlockEnd) && end > lastLiveBlockEnd[value] {
				lastLiveBlockEnd[value] = end
			}
		})
	}
	lastRunDefers := -1
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if !omitted[instruction] && instruction.Operation == IROpRunDefers && positions[instruction] > lastRunDefers {
				lastRunDefers = positions[instruction]
			}
		}
	}

	parameterValues := make(map[ValueID]struct{}, len(function.Params))
	regEligible := make(map[ValueID]bool, len(function.Params)+position)
	values := make([]ValueID, 0, len(function.Params)+position)
	for _, parameter := range function.Params {
		values = append(values, parameter)
		parameterValues[parameter] = struct{}{}
		regEligible[parameter] = true
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if omitted[instruction] || instruction.ID == NoValue {
				continue
			}
			value := function.Value(instruction.ID)
			if value == nil || value.Type == nil || value.Kind == ValConst || instruction.Operation == IROpAlloc {
				continue
			}
			if isAggregateType(value.Type) {
				continue
			}
			scalarOrRingbuf := isScalar(value.Type) || isRingbufReserveCall(value)
			ptrReg := isPointerType(value.Type) && instruction.Operation != IROpPhi
			if instruction.Operation != IROpPhi && (scalarOrRingbuf || ptrReg) {
				regEligible[value.ID] = true
			}
			values = append(values, value.ID)
		}
	}

	intervals := make([]liveInterval, 0, len(values))
	for _, id := range values {
		value := function.Value(id)
		if value == nil {
			continue
		}
		start := -1
		end := -1
		if _, isParameter := parameterValues[id]; isParameter {
			start = 0
		} else if value.Def != nil {
			start = positions[value.Def]
			if tuplePosition, ok := tupleResultPosition(value, positions); ok {
				start = tuplePosition
			} else if selectPosition, ok := selectResultPosition(value, positions); ok {
				start = selectPosition
			}
			if value.Def.Operation == IROpPhi {
				// Phi slots are written on every predecessor edge before entering
				// the defining block.
				for _, edge := range value.Def.PhiEdges {
					if edge.Pred == nil {
						continue
					}
					if predPos, ok := lastInstructionPosition(edge.Pred, positions); ok {
						if predPos < start {
							start = predPos
						}
						if predPos > end {
							end = predPos
						}
					}
				}
			}
		}
		if start < 0 {
			continue
		}
		if end < start {
			end = start
		}
		if len(value.Users) == 0 && len(implicitUsers[id]) == 0 {
			continue
		}
		extendEnd := func(user *InstructionIR) {
			if omitted[user] {
				return
			}
			if user.Operation == IROpDefer && lastRunDefers > end {
				end = lastRunDefers
				return
			}
			if user.Operation == IROpPhi {
				for _, edge := range user.PhiEdges {
					if edge.Value != id || edge.Pred == nil {
						continue
					}
					if usePosition, ok := lastInstructionPosition(edge.Pred, positions); ok {
						if usePosition < start {
							start = usePosition
						}
						if usePosition > end {
							end = usePosition
						}
					}
				}
				return
			}
			if usePosition, ok := positions[user]; ok {
				if usePosition < start {
					start = usePosition
				}
				if usePosition > end {
					end = usePosition
				}
			}
		}
		for _, user := range value.Users {
			extendEnd(user)
		}
		for _, user := range implicitUsers[id] {
			extendEnd(user)
		}
		if int(id) < len(firstLiveBlockStart) && firstLiveBlockStart[id] < start {
			start = firstLiveBlockStart[id]
		}
		if int(id) < len(lastLiveBlockEnd) && lastLiveBlockEnd[id] > end {
			end = lastLiveBlockEnd[id]
		}
		if end < start {
			start, end = 0, position-1
		}
		intervals = append(intervals, liveInterval{
			value:      id,
			start:      start,
			end:        end,
			regAllowed: regEligible[id],
		})
	}

	sort.SliceStable(intervals, func(i, j int) bool {
		if intervals[i].start != intervals[j].start {
			return intervals[i].start < intervals[j].start
		}
		if intervals[i].end != intervals[j].end {
			return intervals[i].end < intervals[j].end
		}
		return function.Value(intervals[i].value).String() < function.Value(intervals[j].value).String()
	})

	reserved := make(map[asm.Register]bool, len(reservedRegisters))
	for _, register := range reservedRegisters {
		reserved[register] = true
	}
	registers := make([]asm.Register, 0, len(calleeSavedRegisters)-len(reserved))
	for _, register := range calleeSavedRegisters {
		if !reserved[register] {
			registers = append(registers, register)
		}
	}
	hints := collectCopyHints(function, omitted)
	assigned := make(map[ValueID]asm.Register)
	active := make([]liveInterval, 0, len(registers))
	for _, interval := range intervals {
		if !interval.regAllowed {
			continue
		}
		live := active[:0]
		for _, current := range active {
			if current.end >= interval.start {
				live = append(live, current)
			}
		}
		active = live
		var used [len(calleeSavedRegisters)]bool
		for _, current := range active {
			for index, candidate := range registers {
				if assigned[current.value] == candidate {
					used[index] = true
					break
				}
			}
		}
		var freeMask uint16
		var register asm.Register
		for index, candidate := range registers {
			if !used[index] {
				freeMask |= regMaskBit(candidate)
				if register == 0 {
					register = candidate
				}
			}
		}
		if freeMask != 0 {
			if pref, ok := preferredRegister(interval.value, hints, assigned, freeMask); ok {
				register = pref
			}
		}
		if register == 0 {
			// Poletto-Sarkar farthest-end eviction: spill the active interval
			// ending farthest in the future if it outlives the incoming one.
			victimIdx := -1
			for idx, current := range active {
				if victimIdx < 0 || current.end > active[victimIdx].end {
					victimIdx = idx
				}
			}
			if victimIdx < 0 || active[victimIdx].end <= interval.end {
				continue
			}
			register = assigned[active[victimIdx].value]
			delete(assigned, active[victimIdx].value)
			active[victimIdx] = interval
			assigned[interval.value] = register
			continue
		}
		assigned[interval.value] = register
		active = append(active, interval)
	}
	return scalarAllocation{registers: assigned, intervals: intervals}
}

func lastInstructionPosition(block *BlockIR, positions map[*InstructionIR]int) (int, bool) {
	for index := len(block.Instructions) - 1; index >= 0; index-- {
		if position, ok := positions[block.Instructions[index]]; ok {
			return position, true
		}
	}
	return 0, false
}

// tupleResultPosition aligns tuple extracts with the operation that materializes all
// tuple results. Map iteration and comma-ok receive lowerings write every result before
// the IR reaches any individual extract.
func tupleResultPosition(value *ValueIR, positions map[*InstructionIR]int) (int, bool) {
	if value == nil || value.Def == nil || value.Def.Operation != IROpExtract || len(value.Def.Args) == 0 {
		return 0, false
	}
	tuple := value.Function.Value(value.Def.Args[0])
	if tuple == nil || tuple.Def == nil {
		return 0, false
	}
	switch tuple.Def.Operation {
	case IROpNext:
	case IROpUnOp:
		if tuple.Def.Token != token.ARROW || !tuple.Def.CommaOk {
			return 0, false
		}
	default:
		return 0, false
	}
	return firstExtractPosition(tuple, positions)
}

// selectResultPosition aligns select extracts with the select that writes their tuple.
func selectResultPosition(value *ValueIR, positions map[*InstructionIR]int) (int, bool) {
	if value == nil || value.Def == nil || value.Def.Operation != IROpExtract || len(value.Def.Args) == 0 {
		return 0, false
	}
	tuple := value.Function.Value(value.Def.Args[0])
	if tuple == nil || tuple.Def == nil || tuple.Def.Operation != IROpSelect {
		return 0, false
	}
	position, ok := positions[tuple.Def]
	return position, ok
}

func firstExtractPosition(tuple *ValueIR, positions map[*InstructionIR]int) (int, bool) {
	first := int(^uint(0) >> 1)
	for _, user := range tuple.Users {
		if user.Operation != IROpExtract {
			continue
		}
		position, ok := positions[user]
		if ok && position < first {
			first = position
		}
	}
	if first == int(^uint(0)>>1) {
		return 0, false
	}
	return first, true
}

// colorSpilledScalars assigns values with disjoint conservative intervals to the same
// eight-byte slot. A slot is reused only when its previous interval ends before the next
// begins.
func colorSpilledScalars(intervals []liveInterval, registers map[ValueID]asm.Register) (map[ValueID]int, int) {
	type slot struct{ end int }
	var colors map[ValueID]int
	var slots []slot
	for _, interval := range intervals {
		if _, inRegister := registers[interval.value]; inRegister {
			continue
		}
		color := -1
		for index := range slots {
			if slots[index].end < interval.start {
				color = index
				break
			}
		}
		if color == -1 {
			color = len(slots)
			slots = append(slots, slot{})
		}
		slots[color].end = interval.end
		if colors == nil {
			colors = make(map[ValueID]int)
		}
		colors[interval.value] = color
	}
	return colors, len(slots)
}

// allocColorGroup describes a shared stack region for disjoint non-escaping
// IROpAlloc instructions.
type allocColorGroup struct {
	size      int
	alignment int
}

// cfgReachability stores transitive block reachability (reflexive) in an
// acyclic CFG for exact path-based liveness and mutual-exclusion coloring.
type cfgReachability struct {
	index map[*BlockIR]int
	reach [][]bool // reach[u][v] is true iff block v is reachable from block u (u == v included)
}

func computeCFGReachability(blocks []*BlockIR) cfgReachability {
	n := len(blocks)
	idx := make(map[*BlockIR]int, n)
	for i, b := range blocks {
		idx[b] = i
	}
	reach := make([][]bool, n)
	for i := range n {
		row := make([]bool, n)
		row[i] = true
		queue := []int{i}
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			for _, succ := range blocks[cur].Successors {
				if j, ok := idx[succ]; ok && !row[j] {
					row[j] = true
					queue = append(queue, j)
				}
			}
		}
		reach[i] = row
	}
	return cfgReachability{index: idx, reach: reach}
}

// cfgLiveSpan captures the exact per-block live intervals of one stack object
// (non-escaping alloc or aggregate value) in an acyclic CFG.
type cfgLiveSpan struct {
	id        ValueID
	size      int
	alignment int
	// spans[blockIdx] = [start, end] inclusive instruction indices within blockIdx
	// (0 for live-in, len(block.Instructions) for live-out); missing means dead.
	spans map[int][2]int
}

func buildCFGLiveSpan(
	id ValueID,
	size, alignment int,
	defSites map[int]int, // blockIdx -> earliest def instruction index in that block
	useSites map[int]int, // blockIdx -> latest use instruction index in that block
	blocks []*BlockIR,
	cfg cfgReachability,
) cfgLiveSpan {
	n := len(blocks)
	spans := make(map[int][2]int)
	for b := range n {
		fromDef := false
		strictFromDef := false
		for d := range defSites {
			if cfg.reach[d][b] {
				fromDef = true
				if d != b {
					strictFromDef = true
				}
			}
		}
		if !fromDef {
			continue
		}
		toUse := false
		strictToUse := false
		for u := range useSites {
			if cfg.reach[b][u] {
				toUse = true
				if u != b {
					strictToUse = true
				}
			}
		}
		if !toUse {
			if dIdx, isDef := defSites[b]; isDef {
				spans[b] = [2]int{dIdx, dIdx}
			}
			continue
		}
		start := 0
		if !strictFromDef {
			if dIdx, isDef := defSites[b]; isDef {
				start = dIdx
			}
		}
		end := len(blocks[b].Instructions)
		if !strictToUse {
			if uIdx, isUse := useSites[b]; isUse {
				end = uIdx
			}
		}
		if end < start {
			end = start
		}
		spans[b] = [2]int{start, end}
	}
	return cfgLiveSpan{id: id, size: size, alignment: alignment, spans: spans}
}

func cfgLiveSpansInterfere(a, b cfgLiveSpan) bool {
	if len(a.spans) > len(b.spans) {
		a, b = b, a
	}
	for blk, sa := range a.spans {
		if sb, ok := b.spans[blk]; ok {
			if sa[0] <= sb[1] && sb[0] <= sa[1] {
				return true
			}
		}
	}
	return false
}

func colorCFGLiveSpans(items []cfgLiveSpan) (map[ValueID]int, []allocColorGroup) {
	if len(items) < 2 {
		return nil, nil
	}
	// Color larger items first so big structs/arrays share with each other rather
	// than inflating small 4-byte slots.
	sort.SliceStable(items, func(i, j int) bool {
		if items[i].size != items[j].size {
			return items[i].size > items[j].size
		}
		if items[i].alignment != items[j].alignment {
			return items[i].alignment > items[j].alignment
		}
		return items[i].id < items[j].id
	})
	colors := make(map[ValueID]int, len(items))
	var groups []allocColorGroup
	var members [][]cfgLiveSpan
	for _, item := range items {
		chosen := -1
		for g := range groups {
			conflict := false
			for _, m := range members[g] {
				if cfgLiveSpansInterfere(item, m) {
					conflict = true
					break
				}
			}
			if !conflict {
				chosen = g
				break
			}
		}
		if chosen == -1 {
			chosen = len(groups)
			groups = append(groups, allocColorGroup{size: item.size, alignment: item.alignment})
			members = append(members, []cfgLiveSpan{item})
		} else {
			if item.size > groups[chosen].size {
				groups[chosen].size = item.size
			}
			if item.alignment > groups[chosen].alignment {
				groups[chosen].alignment = item.alignment
			}
			members[chosen] = append(members[chosen], item)
		}
		colors[item.id] = chosen
	}
	return colors, groups
}

// colorNonEscapingAllocs assigns disjoint non-escaping local IROpAlloc
// instructions to shared aligned stack regions. Allocations used by defer or
// with cycle-wrapped lifetimes are left uncolored (dedicated slots).
func colorNonEscapingAllocs(function *FunctionIR, omitted map[*InstructionIR]bool, sizes types.Sizes) (map[ValueID]int, []allocColorGroup) {
	if function == nil || sizes == nil || hasControlFlowCycleIR(function.Blocks) {
		return nil, nil
	}
	cfg := computeCFGReachability(function.Blocks)
	instPos := make(map[*InstructionIR]int)
	for _, block := range function.Blocks {
		for idx, inst := range block.Instructions {
			instPos[inst] = idx
		}
	}
	var items []cfgLiveSpan
	for bIdx, block := range function.Blocks {
		for iIdx, inst := range block.Instructions {
			if omitted[inst] || inst.Operation != IROpAlloc || inst.ID == NoValue {
				continue
			}
			val := function.Value(inst.ID)
			if val == nil || val.Type == nil {
				continue
			}
			ptr, ok := types.Unalias(val.Type).Underlying().(*types.Pointer)
			if !ok || !isMemoryType(ptr.Elem()) {
				continue
			}
			sz := int(sizes.Sizeof(ptr.Elem()))
			align := int(sizes.Alignof(ptr.Elem()))
			if sz <= 0 || align <= 0 || align > 8 {
				continue
			}
			defSites := map[int]int{bIdx: iIdx}
			useSites := map[int]int{bIdx: iIdx}
			// Transitively trace all derived pointers from this alloc.
			seen := map[ValueID]bool{inst.ID: true}
			work := []*ValueIR{val}
			unsafe := false
			for len(work) > 0 {
				cur := work[len(work)-1]
				work = work[:len(work)-1]
				for _, user := range cur.Users {
					if omitted[user] {
						continue
					}
					if user.Operation == IROpDefer || user.Operation == IROpPhi {
						unsafe = true
						break
					}
					if user.Block != nil {
						if ub, ok := cfg.index[user.Block]; ok {
							uIdx := instPos[user]
							if prev, exists := useSites[ub]; !exists || uIdx > prev {
								useSites[ub] = uIdx
							}
						}
					}
					if user.ID != NoValue && !seen[user.ID] {
						switch user.Operation {
						case IROpFieldAddr, IROpIndexAddr, IROpSlice, IROpConvert, IROpChangeType, IROpMakeInterface:
							if uv := function.Value(user.ID); uv != nil {
								seen[user.ID] = true
								work = append(work, uv)
							}
						}
					}
				}
				if unsafe {
					break
				}
			}
			if unsafe {
				continue
			}
			items = append(items, buildCFGLiveSpan(inst.ID, sz, align, defSites, useSites, function.Blocks, cfg))
		}
	}
	return colorCFGLiveSpans(items)
}

// colorDisjointAggregates assigns disjoint aggregate-valued SSA instructions
// (e.g. map lookup value copies, struct loads, netip values, extracts, phis) to
// shared aligned stack regions when the function has no control-flow cycles.
func colorDisjointAggregates(function *FunctionIR, omitted map[*InstructionIR]bool, sizes types.Sizes) (map[ValueID]int, []allocColorGroup) {
	if function == nil || sizes == nil || hasControlFlowCycleIR(function.Blocks) {
		return nil, nil
	}
	cfg := computeCFGReachability(function.Blocks)
	instPos := make(map[*InstructionIR]int)
	for _, block := range function.Blocks {
		for idx, inst := range block.Instructions {
			instPos[inst] = idx
		}
	}
	var items []cfgLiveSpan
	for bIdx, block := range function.Blocks {
		for iIdx, inst := range block.Instructions {
			if omitted[inst] || inst.ID == NoValue || inst.Operation == IROpAlloc {
				continue
			}
			val := function.Value(inst.ID)
			if val == nil || val.Type == nil || (!isAggregateType(val.Type) && !isAggregateWithUniqueHandle(val.Type)) {
				continue
			}
			sz := int(sizes.Sizeof(val.Type))
			align := int(sizes.Alignof(val.Type))
			if sz <= 0 || align <= 0 || align > 8 {
				continue
			}
			defSites := map[int]int{bIdx: iIdx}
			useSites := map[int]int{bIdx: iIdx}
			if inst.Operation == IROpPhi {
				for _, edge := range inst.PhiEdges {
					if edge.Pred == nil {
						continue
					}
					if pb, ok := cfg.index[edge.Pred]; ok {
						pEnd := len(edge.Pred.Instructions)
						if prev, exists := defSites[pb]; !exists || pEnd < prev {
							defSites[pb] = pEnd
						}
					}
				}
			}
			unsafe := false
			for _, user := range val.Users {
				if omitted[user] {
					continue
				}
				if user.Operation == IROpDefer {
					unsafe = true
					break
				}
				if user.Operation == IROpPhi {
					for _, edge := range user.PhiEdges {
						if edge.Value != inst.ID || edge.Pred == nil {
							continue
						}
						if pb, ok := cfg.index[edge.Pred]; ok {
							pEnd := len(edge.Pred.Instructions)
							if prev, exists := useSites[pb]; !exists || pEnd > prev {
								useSites[pb] = pEnd
							}
						}
					}
					continue
				}
				if user.Block != nil {
					if ub, ok := cfg.index[user.Block]; ok {
						uIdx := instPos[user]
						if prev, exists := useSites[ub]; !exists || uIdx > prev {
							useSites[ub] = uIdx
						}
					}
				}
			}
			if unsafe {
				continue
			}
			items = append(items, buildCFGLiveSpan(inst.ID, sz, align, defSites, useSites, function.Blocks, cfg))
		}
	}
	return colorCFGLiveSpans(items)
}

func verifyScalarAllocation(alloc scalarAllocation, spills map[ValueID]int, reserved ...asm.Register) error {
	reservedSet := make(map[asm.Register]struct{}, len(reserved))
	for _, r := range reserved {
		reservedSet[r] = struct{}{}
	}
	for id, reg := range alloc.registers {
		if _, blocked := reservedSet[reg]; blocked {
			return FormatError("regalloc: value %d assigned reserved register %s", id, reg)
		}
		if _, alsoSpilled := spills[id]; alsoSpilled {
			return FormatError("regalloc: value %d has both register %s and spill slot", id, reg)
		}
	}
	for i := range alloc.intervals {
		a := alloc.intervals[i]
		for j := i + 1; j < len(alloc.intervals); j++ {
			b := alloc.intervals[j]
			if a.end < b.start || b.end < a.start {
				continue
			}
			if ra, okA := alloc.registers[a.value]; okA {
				if rb, okB := alloc.registers[b.value]; okB && ra == rb {
					return FormatError("regalloc: overlapping values %d and %d share %s", a.value, b.value, ra)
				}
			}
			if sa, okA := spills[a.value]; okA {
				if sb, okB := spills[b.value]; okB && sa == sb {
					return FormatError("regalloc: overlapping values %d and %d share spill slot %d", a.value, b.value, sa)
				}
			}
		}
	}
	return nil
}

func computeBlockLiveness(function *FunctionIR, analysis *functionAnalysis, omitted map[*InstructionIR]bool) (map[*BlockIR]valueBitset, map[*BlockIR]valueBitset) {
	blocks := function.Blocks
	numValues := len(function.Values)
	reachable := make(map[*BlockIR]bool, len(blocks))
	for _, block := range blocks {
		reachable[block] = true
	}
	uses := make(map[*BlockIR]valueBitset, len(blocks))
	defs := make(map[*BlockIR]valueBitset, len(blocks))
	phiDefs := make(map[*BlockIR]valueBitset, len(blocks))
	edgeUses := make(map[*BlockIR]map[*BlockIR]valueBitset, len(blocks))
	for _, block := range blocks {
		uses[block] = newValueBitset(numValues)
		defs[block] = newValueBitset(numValues)
		phiDefs[block] = newValueBitset(numValues)
	}
	if len(blocks) != 0 {
		for _, parameter := range function.Params {
			defs[blocks[0]].add(parameter)
		}
	}
	defined := newValueBitset(numValues)
	for _, block := range blocks {
		defined.copyFrom(defs[block])
		for _, instruction := range block.Instructions {
			if omitted[instruction] {
				continue
			}
			if instruction.Operation == IROpPhi {
				defined.add(instruction.ID)
				defs[block].add(instruction.ID)
				phiDefs[block].add(instruction.ID)
				continue
			}
			forEachInstructionUse(function, analysis, instruction, func(operand ValueID) {
				if !defined.has(operand) {
					uses[block].add(operand)
				}
			})
			if instruction.ID != NoValue {
				defined.add(instruction.ID)
				defs[block].add(instruction.ID)
			}
		}
	}
	for _, successor := range blocks {
		for _, instruction := range successor.Instructions {
			if instruction.Operation != IROpPhi {
				break
			}
			for _, edge := range instruction.PhiEdges {
				predecessor := edge.Pred
				if !reachable[predecessor] || edge.Value == NoValue {
					continue
				}
				if edgeUses[predecessor] == nil {
					edgeUses[predecessor] = make(map[*BlockIR]valueBitset)
				}
				if edgeUses[predecessor][successor] == nil {
					edgeUses[predecessor][successor] = newValueBitset(numValues)
				}
				edgeUses[predecessor][successor].add(edge.Value)
				forEachClosureCapture(function, edge.Value, func(capID ValueID) {
					edgeUses[predecessor][successor].add(capID)
				})
			}
		}
	}
	liveIn := make(map[*BlockIR]valueBitset, len(blocks))
	liveOut := make(map[*BlockIR]valueBitset, len(blocks))
	for _, block := range blocks {
		liveIn[block] = newValueBitset(numValues)
		liveOut[block] = newValueBitset(numValues)
	}
	worklist := make([]*BlockIR, 0, len(blocks))
	pending := make(map[*BlockIR]bool, len(blocks))
	enqueue := func(block *BlockIR) {
		if reachable[block] && !pending[block] {
			worklist = append(worklist, block)
			pending[block] = true
		}
	}
	for index := len(blocks) - 1; index >= 0; index-- {
		enqueue(blocks[index])
	}
	nextOut := newValueBitset(numValues)
	nextIn := newValueBitset(numValues)
	for len(worklist) != 0 {
		last := len(worklist) - 1
		block := worklist[last]
		worklist = worklist[:last]
		pending[block] = false

		nextOut.clearAll()
		for _, successor := range block.Successors {
			if !reachable[successor] {
				continue
			}
			nextOut.orAndNot(liveIn[successor], phiDefs[successor])
			if edge := edgeUses[block][successor]; edge != nil {
				nextOut.orWith(edge)
			}
		}

		nextIn.copyFrom(uses[block])
		nextIn.orAndNot(nextOut, defs[block])

		if !liveOut[block].equal(nextOut) {
			liveOut[block].copyFrom(nextOut)
		}
		if !liveIn[block].equal(nextIn) {
			liveIn[block].copyFrom(nextIn)
			for index := len(block.Predecessors) - 1; index >= 0; index-- {
				enqueue(block.Predecessors[index])
			}
		}
	}
	return liveIn, liveOut
}

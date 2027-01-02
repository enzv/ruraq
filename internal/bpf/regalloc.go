// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"go/token"
	"go/types"
	"math/bits"
	"slices"
	"sort"

	"github.com/cilium/ebpf/asm"
)

type liveInterval struct {
	value      ValueID
	start      int
	end        int
	regAllowed bool
	liveBlocks []uint64 // nil means conservatively live across all blocks in [start, end]
}

func intervalsInterfere(a, b liveInterval) bool {
	if a.end < b.start || b.end < a.start {
		return false
	}
	if len(a.liveBlocks) == 0 || len(b.liveBlocks) == 0 {
		return true
	}
	n := min(len(a.liveBlocks), len(b.liveBlocks))
	for i := range n {
		if a.liveBlocks[i]&b.liveBlocks[i] != 0 {
			return true
		}
	}
	return false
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

func (s valueBitset) clearAll() { clear(s) }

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

func (s valueBitset) equal(other valueBitset) bool { return slices.Equal(s, other) }

func (s valueBitset) copyFrom(other valueBitset) { copy(s, other) }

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
	if analysis != nil && instruction.Operation == IROpSelect {
		if plan := planRingSend(function, instruction, analysis.Sizes); plan != nil {
			for _, field := range plan.fields {
				visit(field.store.Args[1])
			}
		}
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
	extendBlockBounds := func(bs valueBitset, start, end int) {
		bs.forEach(func(value ValueID) {
			if int(value) < len(firstLiveBlockStart) && start < firstLiveBlockStart[value] {
				firstLiveBlockStart[value] = start
			}
			if int(value) < len(lastLiveBlockEnd) && end > lastLiveBlockEnd[value] {
				lastLiveBlockEnd[value] = end
			}
		})
	}
	blockIdx := make(map[*BlockIR]int, len(orderedBlocks))
	for i, blk := range orderedBlocks {
		blockIdx[blk] = i
	}
	numBlockWords := (len(orderedBlocks) + 63) / 64
	valueLiveBlocks := make([][]uint64, len(function.Values))
	markLiveBlock := func(id ValueID, blk *BlockIR) {
		if blk == nil || int(id) >= len(valueLiveBlocks) {
			return
		}
		bi, ok := blockIdx[blk]
		if !ok {
			return
		}
		bs := valueLiveBlocks[id]
		if bs == nil {
			bs = make([]uint64, numBlockWords)
			valueLiveBlocks[id] = bs
		}
		bs[bi>>6] |= 1 << uint(bi&63)
	}
	for _, block := range orderedBlocks {
		start, end := blockStarts[block], blockEnds[block]
		if end < start {
			continue
		}
		extendBlockBounds(liveIn[block], start, end)
		extendBlockBounds(liveOut[block], start, end)
		liveIn[block].forEach(func(id ValueID) { markLiveBlock(id, block) })
		liveOut[block].forEach(func(id ValueID) { markLiveBlock(id, block) })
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
			scalarPhi := instruction.Operation == IROpPhi && isScalar(value.Type)
			if (instruction.Operation != IROpPhi && (scalarOrRingbuf || ptrReg)) || scalarPhi {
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
		allBlocks := false
		if _, isParameter := parameterValues[id]; isParameter {
			start = 0
			if len(function.Blocks) > 0 {
				markLiveBlock(id, function.Blocks[0])
			}
		} else if value.Def != nil {
			start = positions[value.Def]
			markLiveBlock(id, value.Def.Block)
			if extractPos, ok := extractResultPosition(value, positions); ok {
				start = extractPos
				if value.Def.Block == nil || extractPos < blockStarts[value.Def.Block] || extractPos > blockEnds[value.Def.Block] {
					// Materializing a tuple extract (such as IROpSelect, IROpNext,
					// or comma-ok channel receive) in an earlier block leaves
					// intermediate CFG blocks absent from block-level liveness.
					allBlocks = true
				}
			}
			if value.Def.Operation == IROpPhi {
				// Phi slots are written on every predecessor edge before entering
				// the defining block.
				for _, edge := range value.Def.PhiEdges {
					if edge.Pred == nil {
						continue
					}
					markLiveBlock(id, edge.Pred)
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
				allBlocks = true
				return
			}
			if user.Operation == IROpPhi {
				for _, edge := range user.PhiEdges {
					if edge.Value != id || edge.Pred == nil {
						continue
					}
					markLiveBlock(id, edge.Pred)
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
			markLiveBlock(id, user.Block)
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
			allBlocks = true
		}
		var lb []uint64
		if !allBlocks && int(id) < len(valueLiveBlocks) {
			lb = valueLiveBlocks[id]
		}
		intervals = append(intervals, liveInterval{
			value:      id,
			start:      start,
			end:        end,
			regAllowed: regEligible[id],
			liveBlocks: lb,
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

	var reservedMask uint16
	for _, register := range reservedRegisters {
		reservedMask |= regMaskBit(register)
	}
	registers := make([]asm.Register, 0, len(calleeSavedRegisters))
	for _, register := range calleeSavedRegisters {
		if reservedMask&regMaskBit(register) == 0 {
			registers = append(registers, register)
		}
	}
	hints := collectCopyHints(function, omitted)
	// Restrict disjoint-block register sharing to acyclic CFGs where block
	// liveness spans are exact and no back-edge can resurrect an expired value.
	allowDisjointSharing := !hasControlFlowCycleIR(function.Blocks)
	assigned := assignRegistersLinearScan(intervals, registers, hints, allowDisjointSharing)
	return scalarAllocation{registers: assigned, intervals: intervals}
}

func assignRegistersLinearScan(intervals []liveInterval, registers []asm.Register, hints []copyHint, allowDisjointSharing bool) map[ValueID]asm.Register {
	assigned := make(map[ValueID]asm.Register)
	active := make([]liveInterval, 0, len(registers)*2)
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

		var conflictCount [11]int
		var singleVictimIdx [11]int
		for i, current := range active {
			reg := assigned[current.value]
			interferes := true
			if allowDisjointSharing {
				interferes = intervalsInterfere(current, interval)
			}
			if interferes {
				conflictCount[reg]++
				singleVictimIdx[reg] = i
			}
		}

		var freeMask uint16
		var register asm.Register
		for _, candidate := range registers {
			if conflictCount[candidate] == 0 {
				bit := regMaskBit(candidate)
				freeMask |= bit
				if register == 0 {
					register = candidate
				}
			}
		}
		if freeMask != 0 {
			if pref, ok := preferredRegister(interval.value, hints, assigned, freeMask); ok {
				register = pref
			}
			assigned[interval.value] = register
			active = append(active, interval)
			continue
		}

		// Eviction: spill only when a register has exactly one conflicting owner
		// whose interval ends strictly later than the incoming candidate, leaving
		// all non-conflicting co-owners of that register intact.
		victimIdx := -1
		for _, candidate := range registers {
			if conflictCount[candidate] != 1 {
				continue
			}
			idx := singleVictimIdx[candidate]
			if victimIdx < 0 || active[idx].end > active[victimIdx].end {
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
	}
	return assigned
}

func lastInstructionPosition(block *BlockIR, positions map[*InstructionIR]int) (int, bool) {
	for index := len(block.Instructions) - 1; index >= 0; index-- {
		if position, ok := positions[block.Instructions[index]]; ok {
			return position, true
		}
	}
	return 0, false
}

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

// extractResultPosition aligns tuple/select extracts with the operation that
// materializes all tuple results before any individual extract.
func extractResultPosition(value *ValueIR, positions map[*InstructionIR]int) (int, bool) {
	if pos, ok := selectResultPosition(value, positions); ok {
		return pos, true
	}
	if value == nil || value.Def == nil || value.Def.Operation != IROpExtract || len(value.Def.Args) == 0 {
		return 0, false
	}
	tuple := value.Function.Value(value.Def.Args[0])
	if tuple == nil || tuple.Def == nil {
		return 0, false
	}
	if tuple.Def.Operation == IROpNext || (tuple.Def.Operation == IROpUnOp && tuple.Def.Token == token.ARROW && tuple.Def.CommaOk) {
		return firstExtractPosition(tuple, positions)
	}
	return 0, false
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

// colorSliceDescriptors assigns dynamic slice (length, capacity) descriptor
// pairs with disjoint conservative intervals to the same pair of 8-byte stack
// slots. Both slots hold plain scalar integers, so sharing across disjoint live
// ranges is verifier-safe.
// colorUnifiedWordSlots assigns disjoint 8-byte stack slots across spilled
// scalar/pointer values, slice length/capacity descriptors, and string length
// descriptors in one unified linear-scan pass so non-overlapping slots share
// stack space across all three categories.
func colorUnifiedWordSlots(
	intervals []liveInterval,
	registers map[ValueID]asm.Register,
	needsSliceDesc map[ValueID]bool,
	needsStringLen map[ValueID]bool,
) (spillColors, sliceLenColors, sliceCapColors, stringLenColors map[ValueID]int, slotCount int) {
	type slot struct {
		members []liveInterval
	}
	var slots []slot
	assign := func(iv liveInterval) int {
		for index := range slots {
			conflict := false
			for _, m := range slots[index].members {
				if intervalsInterfere(iv, m) {
					conflict = true
					break
				}
			}
			if !conflict {
				slots[index].members = append(slots[index].members, iv)
				return index
			}
		}
		color := len(slots)
		slots = append(slots, slot{members: []liveInterval{iv}})
		return color
	}
	for _, interval := range intervals {
		if _, inReg := registers[interval.value]; !inReg {
			if spillColors == nil {
				spillColors = make(map[ValueID]int)
			}
			spillColors[interval.value] = assign(interval)
		}
		if needsSliceDesc[interval.value] {
			if sliceLenColors == nil {
				sliceLenColors = make(map[ValueID]int)
				sliceCapColors = make(map[ValueID]int)
			}
			sliceLenColors[interval.value] = assign(interval)
			sliceCapColors[interval.value] = assign(interval)
		}
		if needsStringLen[interval.value] {
			if stringLenColors == nil {
				stringLenColors = make(map[ValueID]int)
			}
			stringLenColors[interval.value] = assign(interval)
		}
	}
	return spillColors, sliceLenColors, sliceCapColors, stringLenColors, len(slots)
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

func prepareAcyclicColoring(function *FunctionIR, sizes types.Sizes) (cfgReachability, map[*InstructionIR]int, bool) {
	if function == nil || sizes == nil || hasControlFlowCycleIR(function.Blocks) {
		return cfgReachability{}, nil, false
	}
	cfg := computeCFGReachability(function.Blocks)
	instPos := make(map[*InstructionIR]int)
	for _, block := range function.Blocks {
		for idx, inst := range block.Instructions {
			instPos[inst] = idx
		}
	}
	return cfg, instPos, true
}

func recordMaxSite(sites map[int]int, blk, pos int) {
	if prev, exists := sites[blk]; !exists || pos > prev {
		sites[blk] = pos
	}
}

// colorNonEscapingAllocs assigns disjoint non-escaping local IROpAlloc
// instructions to shared aligned stack regions. In acyclic CFGs it uses exact
// per-block live spans; in cyclic CFGs it uses loop-extended linear live
// intervals from scalarAllocation.intervals so sequential local buffers (such
// as strconv.AppendUint's [24]byte arrays) share stack space safely.
func colorNonEscapingAllocs(function *FunctionIR, omitted map[*InstructionIR]bool, sizes types.Sizes, intervals []liveInterval, isScratchpad func(*InstructionIR) bool) (map[ValueID]int, []allocColorGroup) {
	if function == nil || sizes == nil {
		return nil, nil
	}
	cfg, instPos, acyclic := prepareAcyclicColoring(function, sizes)
	if !acyclic {
		orderedBlocks := rpoBlocks(function.Blocks)
		positions := make(map[*InstructionIR]int)
		pos := 0
		for _, blk := range orderedBlocks {
			for _, in := range blk.Instructions {
				if omitted[in] {
					continue
				}
				positions[in] = pos
				pos++
			}
		}
		ivByID := make(map[ValueID]liveInterval, len(intervals))
		for _, iv := range intervals {
			ivByID[iv.value] = iv
		}
		type cyclicAllocSpan struct {
			id        ValueID
			size      int
			alignment int
			start     int
			end       int
		}
		var spans []cyclicAllocSpan
		for _, block := range function.Blocks {
			for _, inst := range block.Instructions {
				if omitted[inst] || inst.Operation != IROpAlloc || inst.ID == NoValue || (isScratchpad != nil && isScratchpad(inst)) {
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
				sz, align := int(sizes.Sizeof(ptr.Elem())), int(sizes.Alignof(ptr.Elem()))
				if sz <= 0 || align <= 0 || align > 8 {
					continue
				}
				allocPos, hasPos := positions[inst]
				if !hasPos {
					continue
				}
				minStart, maxEnd := allocPos, allocPos
				seen := map[ValueID]bool{inst.ID: true}
				work := []*ValueIR{val}
				unsafe := false
				for len(work) > 0 && !unsafe {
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
						if user.Operation == IROpStore && len(user.Args) == 2 && user.Args[1] == cur.ID {
							unsafe = true
							break
						}
						if upos, ok := positions[user]; ok {
							if upos < allocPos {
								unsafe = true
								break
							}
							if upos > maxEnd {
								maxEnd = upos
							}
						}
						if user.ID != NoValue && !seen[user.ID] {
							switch user.Operation {
							case IROpFieldAddr, IROpIndexAddr, IROpSlice, IROpConvert, IROpChangeType, IROpMakeInterface:
								if uiv, ok := ivByID[user.ID]; ok {
									if uiv.start < minStart {
										minStart = uiv.start
									}
									if uiv.end > maxEnd {
										maxEnd = uiv.end
									}
								}
								if uv := function.Value(user.ID); uv != nil {
									seen[user.ID] = true
									work = append(work, uv)
								}
							case IROpCall:
								if user.Call != nil && user.Call.Builtin == "append" && len(user.Call.Args) >= 1 && user.Call.Args[0] == cur.ID {
									if uiv, ok := ivByID[user.ID]; ok {
										if uiv.start < minStart {
											minStart = uiv.start
										}
										if uiv.end > maxEnd {
											maxEnd = uiv.end
										}
									}
									if uv := function.Value(user.ID); uv != nil {
										seen[user.ID] = true
										work = append(work, uv)
									}
								} else if user.Call == nil || (user.Call.Builtin != "len" && user.Call.Builtin != "cap" && user.Call.Builtin != "append") {
									safeDirect := false
									if user.Call != nil && user.Call.StaticCallee != nil && user.Call.StaticCallee.Signature != nil {
										safeDirect = true
										res := user.Call.StaticCallee.Signature.Results()
										for ri := range res.Len() {
											if !isScalar(res.At(ri).Type()) {
												safeDirect = false
												break
											}
										}
										if safeDirect {
											for _, argID := range user.Call.Args {
												if argID == cur.ID {
													continue
												}
												av := function.Value(argID)
												if av == nil || !isScalar(av.Type) {
													safeDirect = false
													break
												}
											}
										}
									}
									if !safeDirect {
										unsafe = true
									}
								}
							}
						}
					}
				}
				if !unsafe {
					spans = append(spans, cyclicAllocSpan{
						id:        inst.ID,
						size:      sz,
						alignment: align,
						start:     minStart,
						end:       maxEnd,
					})
				}
			}
		}
		if len(spans) == 0 {
			return nil, nil
		}
		// Sort by size descending, then start ascending so same-size buffers
		// pack together without inflating small-alloc groups.
		sort.Slice(spans, func(i, j int) bool {
			if spans[i].size != spans[j].size {
				return spans[i].size > spans[j].size
			}
			if spans[i].start != spans[j].start {
				return spans[i].start < spans[j].start
			}
			return spans[i].id < spans[j].id
		})
		type colorBucket struct {
			group   allocColorGroup
			members []cyclicAllocSpan
		}
		var buckets []colorBucket
		colors := make(map[ValueID]int, len(spans))
		for _, sp := range spans {
			placed := -1
			for bi := range buckets {
				// Avoid packing tiny allocs into huge buffers if a closer size
				// bucket exists; any bucket with size >= sp.size works since we
				// iterate in descending size order.
				conflict := false
				for _, m := range buckets[bi].members {
					if sp.start <= m.end && m.start <= sp.end {
						conflict = true
						break
					}
				}
				if !conflict {
					placed = bi
					break
				}
			}
			if placed < 0 {
				placed = len(buckets)
				buckets = append(buckets, colorBucket{
					group: allocColorGroup{size: sp.size, alignment: sp.alignment},
				})
			} else {
				if sp.size > buckets[placed].group.size {
					buckets[placed].group.size = sp.size
				}
				if sp.alignment > buckets[placed].group.alignment {
					buckets[placed].group.alignment = sp.alignment
				}
			}
			buckets[placed].members = append(buckets[placed].members, sp)
			colors[sp.id] = placed
		}
		groups := make([]allocColorGroup, len(buckets))
		for i := range buckets {
			groups[i] = buckets[i].group
		}
		return colors, groups
	}
	var items []cfgLiveSpan
	for bIdx, block := range function.Blocks {
		for iIdx, inst := range block.Instructions {
			if omitted[inst] || inst.Operation != IROpAlloc || inst.ID == NoValue || (isScratchpad != nil && isScratchpad(inst)) {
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
			sz, align := int(sizes.Sizeof(ptr.Elem())), int(sizes.Alignof(ptr.Elem()))
			if sz <= 0 || align <= 0 || align > 8 {
				continue
			}
			defSites := map[int]int{bIdx: iIdx}
			useSites := map[int]int{bIdx: iIdx}
			seen := map[ValueID]bool{inst.ID: true}
			work := []*ValueIR{val}
			unsafe := false
			for len(work) > 0 && !unsafe {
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
					if ub, ok := cfg.index[user.Block]; ok {
						recordMaxSite(useSites, ub, instPos[user])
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
			}
			if !unsafe {
				items = append(items, buildCFGLiveSpan(inst.ID, sz, align, defSites, useSites, function.Blocks, cfg))
			}
		}
	}
	return colorCFGLiveSpans(items)
}

// colorDisjointAggregates assigns disjoint aggregate-valued SSA instructions
// (e.g. map lookup value copies, struct loads, netip values, extracts, phis) to
// shared aligned stack regions when the function has no control-flow cycles.
func colorDisjointAggregates(function *FunctionIR, omitted map[*InstructionIR]bool, sizes types.Sizes) (map[ValueID]int, []allocColorGroup) {
	cfg, instPos, ok := prepareAcyclicColoring(function, sizes)
	if !ok {
		// In cyclic CFGs, single-block aggregate values (such as multi-return
		// call tuples immediately extracted in the same block) still have exact
		// intra-block live spans and can safely share stack slots.
		orderedBlocks := rpoBlocks(function.Blocks)
		positions := make(map[*InstructionIR]int)
		pos := 0
		for _, blk := range orderedBlocks {
			for _, in := range blk.Instructions {
				if omitted[in] {
					continue
				}
				positions[in] = pos
				pos++
			}
		}
		type cyclicAggSpan struct {
			id        ValueID
			size      int
			alignment int
			start     int
			end       int
		}
		var spans []cyclicAggSpan
		for _, block := range function.Blocks {
			for _, inst := range block.Instructions {
				if omitted[inst] || inst.ID == NoValue || inst.Operation == IROpAlloc || inst.Operation == IROpPhi {
					continue
				}
				val := function.Value(inst.ID)
				if val == nil || val.Type == nil || (!isAggregateType(val.Type) && !isAggregateWithUniqueHandle(val.Type)) {
					continue
				}
				sz, align := int(sizes.Sizeof(val.Type)), int(sizes.Alignof(val.Type))
				if sz <= 0 || align <= 0 || align > 8 {
					continue
				}
				defPos, hasDef := positions[inst]
				if !hasDef {
					continue
				}
				maxEnd := defPos
				unsafe := false
				for _, user := range val.Users {
					if omitted[user] {
						continue
					}
					if user.Operation == IROpDefer || user.Operation == IROpPhi || user.Block != block {
						unsafe = true
						break
					}
					upos, hasU := positions[user]
					if !hasU || upos < defPos {
						unsafe = true
						break
					}
					if upos > maxEnd {
						maxEnd = upos
					}
				}
				if !unsafe {
					spans = append(spans, cyclicAggSpan{
						id: inst.ID, size: sz, alignment: align, start: defPos, end: maxEnd,
					})
				}
			}
		}
		if len(spans) == 0 {
			return nil, nil
		}
		sort.Slice(spans, func(i, j int) bool {
			if spans[i].size != spans[j].size {
				return spans[i].size > spans[j].size
			}
			if spans[i].start != spans[j].start {
				return spans[i].start < spans[j].start
			}
			return spans[i].id < spans[j].id
		})
		type colorBucket struct {
			group   allocColorGroup
			members []cyclicAggSpan
		}
		var buckets []colorBucket
		colors := make(map[ValueID]int, len(spans))
		for _, sp := range spans {
			placed := -1
			for bi := range buckets {
				conflict := false
				for _, m := range buckets[bi].members {
					if sp.start <= m.end && m.start <= sp.end {
						conflict = true
						break
					}
				}
				if !conflict {
					placed = bi
					break
				}
			}
			if placed < 0 {
				placed = len(buckets)
				buckets = append(buckets, colorBucket{
					group: allocColorGroup{size: sp.size, alignment: sp.alignment},
				})
			} else {
				if sp.size > buckets[placed].group.size {
					buckets[placed].group.size = sp.size
				}
				if sp.alignment > buckets[placed].group.alignment {
					buckets[placed].group.alignment = sp.alignment
				}
			}
			buckets[placed].members = append(buckets[placed].members, sp)
			colors[sp.id] = placed
		}
		groups := make([]allocColorGroup, len(buckets))
		for i := range buckets {
			groups[i] = buckets[i].group
		}
		return colors, groups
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
			sz, align := int(sizes.Sizeof(val.Type)), int(sizes.Alignof(val.Type))
			if sz <= 0 || align <= 0 || align > 8 {
				continue
			}
			defSites := map[int]int{bIdx: iIdx}
			useSites := map[int]int{bIdx: iIdx}
			if inst.Operation == IROpPhi {
				for _, edge := range inst.PhiEdges {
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
						if edge.Value == inst.ID {
							if pb, ok := cfg.index[edge.Pred]; ok {
								recordMaxSite(useSites, pb, len(edge.Pred.Instructions))
							}
						}
					}
					continue
				}
				if ub, ok := cfg.index[user.Block]; ok {
					recordMaxSite(useSites, ub, instPos[user])
				}
			}
			if !unsafe {
				items = append(items, buildCFGLiveSpan(inst.ID, sz, align, defSites, useSites, function.Blocks, cfg))
			}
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
				if rb, okB := alloc.registers[b.value]; okB && ra == rb && intervalsInterfere(a, b) {
					return FormatError("regalloc: interfering values %d and %d share %s", a.value, b.value, ra)
				}
			}
			if sa, okA := spills[a.value]; okA {
				if sb, okB := spills[b.value]; okB && sa == sb && intervalsInterfere(a, b) {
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

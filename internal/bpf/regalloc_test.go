// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"go/types"
	"testing"

	"github.com/cilium/ebpf/asm"
)

func TestSelectResultsShareLoweringDefinitionPosition(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	block := &BlockIR{Function: function}
	function.Blocks = []*BlockIR{block}
	selectValue := &ValueIR{ID: 1, Kind: ValInstr, Function: function}
	selectInstruction := &InstructionIR{ID: 1, Operation: IROpSelect, Block: block}
	selectValue.Def = selectInstruction
	function.Values = append(function.Values, selectValue)
	indexValue := &ValueIR{ID: 2, Kind: ValInstr, Function: function}
	indexInstruction := &InstructionIR{ID: 2, Operation: IROpExtract, Args: []ValueID{1}, Block: block}
	indexValue.Def = indexInstruction
	function.Values = append(function.Values, indexValue)
	receivedValue := &ValueIR{ID: 3, Kind: ValInstr, Function: function}
	receivedInstruction := &InstructionIR{ID: 3, Operation: IROpExtract, Args: []ValueID{1}, Block: block}
	receivedValue.Def = receivedInstruction
	function.Values = append(function.Values, receivedValue)
	selectValue.Users = []*InstructionIR{indexInstruction, receivedInstruction}
	positions := map[*InstructionIR]int{
		selectInstruction:   7,
		indexInstruction:    8,
		receivedInstruction: 9,
	}

	for _, result := range []*ValueIR{indexValue, receivedValue} {
		if got, ok := selectResultPosition(result, positions); !ok || got != 7 {
			t.Errorf("selectResultPosition(%s) = (%d, %t), want (7, true)", result.String(), got, ok)
		}
	}

	ordinaryTuple := &ValueIR{ID: 4, Kind: ValInstr, Function: function}
	ordinaryTuple.Def = &InstructionIR{ID: 4, Operation: IROpCall, Block: block}
	function.Values = append(function.Values, ordinaryTuple)
	ordinaryValue := &ValueIR{ID: 5, Kind: ValInstr, Function: function}
	ordinaryValue.Def = &InstructionIR{ID: 5, Operation: IROpExtract, Args: []ValueID{4}, Block: block}
	if _, ok := selectResultPosition(ordinaryValue, positions); ok {
		t.Fatal("non-select tuple result was treated as a select result")
	}
}

func TestColorSpilledScalarsReusesOnlyDisjointIntervals(t *testing.T) {
	intervals := []liveInterval{
		{value: 1, start: 0, end: 1},
		{value: 3, start: 1, end: 3},
		{value: 2, start: 2, end: 4},
		{value: 4, start: 0, end: 5},
	}

	colors, slotCount := colorSpilledScalars(intervals, map[ValueID]asm.Register{
		4: asm.R6,
	})
	if colors[1] != colors[2] {
		t.Errorf("disjoint intervals use colors %d and %d, want reuse", colors[1], colors[2])
	}
	if colors[1] == colors[3] || colors[2] == colors[3] {
		t.Errorf("overlapping intervals share color %d", colors[3])
	}
	if _, ok := colors[4]; ok {
		t.Error("register-allocated value received a spill color")
	}
	if slotCount != 2 {
		t.Errorf("physical spill slot count = %d, want 2", slotCount)
	}
}

func TestValueBitsetOperations(t *testing.T) {
	a := newValueBitset(130)
	b := newValueBitset(130)
	a.add(1)
	a.add(64)
	a.add(129)
	b.add(64)
	b.add(65)
	if !a.has(1) || !a.has(64) || !a.has(129) || a.has(65) {
		t.Fatal("valueBitset.has returned unexpected result")
	}
	c := newValueBitset(130)
	c.orAndNot(a, b)
	if !c.has(1) || c.has(64) || !c.has(129) {
		t.Fatal("valueBitset.orAndNot returned unexpected result")
	}
	var got []ValueID
	c.forEach(func(id ValueID) { got = append(got, id) })
	if len(got) != 2 || got[0] != 1 || got[1] != 129 {
		t.Fatalf("valueBitset.forEach = %v, want [1 129]", got)
	}
}

func TestAllocateScalarsTracksImplicitPacketRootAndClosureCaptures(t *testing.T) {
	u32 := types.Typ[types.Uint32]
	byteSlice := types.NewSlice(types.Typ[types.Byte])
	fnSig := types.NewSignatureType(nil, nil, nil, nil, nil, false)

	function := &FunctionIR{Values: []*ValueIR{nil}}
	block := &BlockIR{Function: function}
	function.Blocks = []*BlockIR{block}

	addInstr := func(op IROperation, typ types.Type, args ...ValueID) *InstructionIR {
		id := ValueID(len(function.Values))
		inst := &InstructionIR{ID: id, Operation: op, Type: typ, Args: args, Block: block}
		val := &ValueIR{ID: id, Kind: ValInstr, Type: typ, Function: function, Def: inst}
		function.Values = append(function.Values, val)
		block.Instructions = append(block.Instructions, inst)
		return inst
	}

	// 1: pkt := ctx.Bytes() (packet root)
	pkt := addInstr(IROpCall, byteSlice)
	// 2: sub := pkt[0:4] (derived packet view)
	sub := addInstr(IROpSlice, byteSlice, pkt.ID)
	// 3: captured := uint32(...)
	captured := addInstr(IROpBinOp, u32)
	// 4: closure := MakeClosure(fn, captured)
	closure := addInstr(IROpMakeClosure, fnSig, captured.ID, captured.ID)
	// 5: midPhi := Phi(...) (pointer phi stays stack-allocated) defined after sub and closure, before derived uses.
	midPhi := addInstr(IROpPhi, types.NewPointer(u32))
	// 6: midScalar := uint32(...) computed between MakeClosure and call(closure).
	midScalar := addInstr(IROpBinOp, u32)
	// 7: idx := IndexAddr(sub, 3) -> lowers by reading pkt (view.root).
	idx := addInstr(IROpIndexAddr, types.NewPointer(types.Typ[types.Byte]), sub.ID)
	// 8: call closure(midScalar) -> lowers by reading captured.
	call := addInstr(IROpCall, u32, closure.ID, midScalar.ID)
	call.Call = &CallCommonIR{Value: closure.ID, Args: []ValueID{midScalar.ID}}
	// 9: sink using midPhi, idx, call so all intervals are live.
	_ = addInstr(IROpBinOp, u32, midPhi.ID, idx.ID, call.ID)

	for _, inst := range block.Instructions {
		for _, arg := range inst.Args {
			if v := function.Value(arg); v != nil {
				v.Users = append(v.Users, inst)
			}
		}
		if inst.Call != nil {
			if v := function.Value(inst.Call.Value); v != nil {
				v.Users = append(v.Users, inst)
			}
			for _, arg := range inst.Call.Args {
				if v := function.Value(arg); v != nil {
					v.Users = append(v.Users, inst)
				}
			}
		}
	}

	analysis := &functionAnalysis{
		PacketsIR: map[ValueID]PacketView{
			pkt.ID: {Root: pkt.ID, Start: 0, End: -1},
			sub.ID: {Root: pkt.ID, Start: 0, End: 4},
			idx.ID: {Root: pkt.ID, Start: 3, End: 4},
		},
	}

	alloc := allocateScalars(function, analysis)
	spills, _ := colorSpilledScalars(alloc.intervals, alloc.registers)

	if err := verifyScalarAllocation(alloc, spills); err != nil {
		t.Fatalf("verifyScalarAllocation() = %v", err)
	}
	if spills[pkt.ID] == spills[midPhi.ID] {
		t.Fatalf("packet root %d and overlapping phi %d share spill slot %d", pkt.ID, midPhi.ID, spills[pkt.ID])
	}
	if regCap, okCap := alloc.registers[captured.ID]; okCap {
		if regMid, okMid := alloc.registers[midScalar.ID]; okMid && regCap == regMid {
			t.Fatalf("closure capture %d and midScalar %d share register %s", captured.ID, midScalar.ID, regCap)
		}
	} else if spillCap, okCap := spills[captured.ID]; okCap {
		if spillMid, okMid := spills[midScalar.ID]; okMid && spillCap == spillMid {
			t.Fatalf("closure capture %d and midScalar %d share spill slot %d", captured.ID, midScalar.ID, spillCap)
		}
	}
}

func TestLinearScanDisjointSharingThreeAndFourOwnerRegressions(t *testing.T) {
	// Single-register pool (R6) forces exact conflict/eviction decisions.
	regs := []asm.Register{asm.R6}

	// 1. Three-owner case: A (block 1) and B (block 2) share R6 safely;
	// C overlaps both linearly and interferes with A ONLY.
	// C MUST NOT share R6 while A still owns it. With C.end < A.end, C may evict
	// A while preserving B (since C and B are disjoint).
	t.Run("ThreeOwnerEvictsOnlyConflictingOwner", func(t *testing.T) {
		ivs := []liveInterval{
			{value: 1, start: 0, end: 10, regAllowed: true, liveBlocks: []uint64{1 << 1}},          // A
			{value: 2, start: 1, end: 10, regAllowed: true, liveBlocks: []uint64{1 << 2}},          // B (disjoint from A)
			{value: 3, start: 2, end: 6, regAllowed: true, liveBlocks: []uint64{1 << 1}},           // C (interferes with A only, ends earlier)
		}
		got := assignRegistersLinearScan(ivs, regs, nil, true)
		if got[2] != asm.R6 || got[3] != asm.R6 {
			t.Fatalf("want B(2) and C(3) in R6, got %+v", got)
		}
		if _, hasA := got[1]; hasA {
			t.Fatalf("A(1) must be evicted when C(3) takes R6; got %+v", got)
		}
	})

	// 2. Three-owner no-evict case: C ends AFTER A -> C must spill, keeping A and B.
	t.Run("ThreeOwnerSpillsLongerCandidate", func(t *testing.T) {
		ivs := []liveInterval{
			{value: 1, start: 0, end: 8, regAllowed: true, liveBlocks: []uint64{1 << 1}},
			{value: 2, start: 1, end: 8, regAllowed: true, liveBlocks: []uint64{1 << 2}},
			{value: 3, start: 2, end: 12, regAllowed: true, liveBlocks: []uint64{1 << 1}},
		}
		got := assignRegistersLinearScan(ivs, regs, nil, true)
		if got[1] != asm.R6 || got[2] != asm.R6 {
			t.Fatalf("want A(1) and B(2) preserved in R6, got %+v", got)
		}
		if _, hasC := got[3]; hasC {
			t.Fatalf("C(3) must NOT share R6 with conflicting A(1): %+v", got)
		}
	})

	// 3. Four-owner multi-conflict case: D conflicts with BOTH A and B (blocks 1|2).
	// Single-victim eviction MUST reject R6, preserving both A and B.
	t.Run("FourOwnerMultiConflictBlocksEviction", func(t *testing.T) {
		ivs := []liveInterval{
			{value: 1, start: 0, end: 10, regAllowed: true, liveBlocks: []uint64{1 << 1}},
			{value: 2, start: 1, end: 10, regAllowed: true, liveBlocks: []uint64{1 << 2}},
			{value: 4, start: 2, end: 5, regAllowed: true, liveBlocks: []uint64{(1 << 1) | (1 << 2)}}, // D conflicts with both A and B
		}
		got := assignRegistersLinearScan(ivs, regs, nil, true)
		if got[1] != asm.R6 || got[2] != asm.R6 {
			t.Fatalf("want A(1) and B(2) preserved in R6, got %+v", got)
		}
		if _, hasD := got[4]; hasD {
			t.Fatalf("D(4) wrongly evicted only one of two conflicting owners: %+v", got)
		}
	})

	// 4. Conservative nil liveBlocks (e.g. defer/allBlocks) must never share.
	t.Run("NilLiveBlocksConservative", func(t *testing.T) {
		ivs := []liveInterval{
			{value: 1, start: 0, end: 8, regAllowed: true, liveBlocks: nil},
			{value: 2, start: 1, end: 8, regAllowed: true, liveBlocks: []uint64{1 << 2}},
		}
		got := assignRegistersLinearScan(ivs, regs, nil, true)
		if got[1] == asm.R6 && got[2] == asm.R6 {
			t.Fatalf("nil liveBlocks value shared R6: %+v", got)
		}
	})
}

// independentLivenessOracle computes exact per-instruction live sets via a
// standalone backward dataflow fixed point over CFG blocks (independent of
// computeBlockLiveness / liveBlocks bitsets) and asserts that no two values
// simultaneously live at any definition, use, or phi-edge transfer share a reg.
func independentLivenessOracle(t *testing.T, fn *FunctionIR, alloc scalarAllocation) {
	t.Helper()
	liveIn := make(map[*BlockIR]map[ValueID]bool, len(fn.Blocks))
	liveOut := make(map[*BlockIR]map[ValueID]bool, len(fn.Blocks))
	for _, b := range fn.Blocks {
		liveIn[b] = make(map[ValueID]bool)
		liveOut[b] = make(map[ValueID]bool)
	}
	instUses := func(inst *InstructionIR) []ValueID {
		var u []ValueID
		if inst.Operation != IROpPhi {
			u = append(u, inst.Args...)
			if inst.Call != nil {
				if inst.Call.Value != NoValue {
					u = append(u, inst.Call.Value)
				}
				u = append(u, inst.Call.Args...)
			}
		}
		return u
	}
	changed := true
	for changed {
		changed = false
		for i := len(fn.Blocks) - 1; i >= 0; i-- {
			b := fn.Blocks[i]
			out := make(map[ValueID]bool)
			for _, succ := range b.Successors {
				for id := range liveIn[succ] {
					out[id] = true
				}
				for _, inst := range succ.Instructions {
					if inst.Operation != IROpPhi {
						break
					}
					for _, e := range inst.PhiEdges {
						if e.Pred == b && e.Value != NoValue {
							out[e.Value] = true
						}
					}
				}
			}
			cur := make(map[ValueID]bool, len(out))
			for id := range out {
				cur[id] = true
			}
			for j := len(b.Instructions) - 1; j >= 0; j-- {
				inst := b.Instructions[j]
				if inst.ID != NoValue && inst.Operation != IROpPhi {
					delete(cur, inst.ID)
				}
				for _, u := range instUses(inst) {
					if u != NoValue {
						cur[u] = true
					}
				}
			}
			for _, inst := range b.Instructions {
				if inst.Operation == IROpPhi && inst.ID != NoValue {
					delete(cur, inst.ID)
				}
			}
			if len(out) != len(liveOut[b]) {
				changed = true
			} else {
				for k := range out {
					if !liveOut[b][k] {
						changed = true
						break
					}
				}
			}
			if len(cur) != len(liveIn[b]) {
				changed = true
			} else {
				for k := range cur {
					if !liveIn[b][k] {
						changed = true
						break
					}
				}
			}
			liveOut[b], liveIn[b] = out, cur
		}
	}

	checkNoConflict := func(site string, live map[ValueID]bool) {
		byReg := make(map[asm.Register]ValueID)
		for id := range live {
			if r, ok := alloc.registers[id]; ok {
				if prev, dup := byReg[r]; dup && prev != id {
					t.Fatalf("liveness oracle conflict at %s: values %d and %d both live in %s", site, prev, id, r)
				}
				byReg[r] = id
			}
		}
	}
	for _, b := range fn.Blocks {
		cur := make(map[ValueID]bool, len(liveOut[b]))
		for id := range liveOut[b] {
			cur[id] = true
		}
		checkNoConflict("block_out", cur)
		for j := len(b.Instructions) - 1; j >= 0; j-- {
			inst := b.Instructions[j]
			if inst.ID != NoValue && inst.Operation != IROpPhi {
				cur[inst.ID] = true
				checkNoConflict("def", cur)
				delete(cur, inst.ID)
			}
			for _, u := range instUses(inst) {
				if u != NoValue {
					cur[u] = true
				}
			}
			checkNoConflict("use", cur)
		}
	}
}

func TestAllocateScalarsDiamondDisjointSharingVerifiedByOracle(t *testing.T) {
	// Diamond CFG: entry -> (thenBlk | elseBlk) -> joinBlk.
	// 5 scalar values live in thenBlk (1..4 + cond) and 4 in elseBlk (5..8)
	// Build a diamond CFG where an entry-defined value (used only in thenBlk)
	// has a linear RPO interval spanning across elseBlk, while elseBlk defines
	// its own scalar value. With only R6 available (R7, R8, R9 reserved), the
	// entry->thenBlk value and elseBlk value have overlapping linear spans but
	// disjoint liveBlocks and MUST share R6, verified by independentLivenessOracle.
	u64 := types.Typ[types.Uint64]
	fn := &FunctionIR{Values: []*ValueIR{nil}}
	entry := &BlockIR{Index: 0, Function: fn}
	thenBlk := &BlockIR{Index: 1, Function: fn}
	elseBlk := &BlockIR{Index: 2, Function: fn}
	joinBlk := &BlockIR{Index: 3, Function: fn}
	fn.Blocks = []*BlockIR{entry, thenBlk, elseBlk, joinBlk}
	entry.Successors = []*BlockIR{thenBlk, elseBlk}
	thenBlk.Predecessors, thenBlk.Successors = []*BlockIR{entry}, []*BlockIR{joinBlk}
	elseBlk.Predecessors, elseBlk.Successors = []*BlockIR{entry}, []*BlockIR{joinBlk}
	joinBlk.Predecessors = []*BlockIR{thenBlk, elseBlk}

	addParam := func() ValueID {
		id := ValueID(len(fn.Values))
		fn.Values = append(fn.Values, &ValueIR{ID: id, Kind: ValParam, Type: u64, Function: fn})
		fn.Params = append(fn.Params, id)
		return id
	}
	addOp := func(b *BlockIR, op IROperation, args ...ValueID) *InstructionIR {
		id := ValueID(len(fn.Values))
		inst := &InstructionIR{ID: id, Operation: op, Type: u64, Args: args, Block: b}
		fn.Values = append(fn.Values, &ValueIR{ID: id, Kind: ValInstr, Type: u64, Function: fn, Def: inst})
		b.Instructions = append(b.Instructions, inst)
		return inst
	}

	p0 := addParam()
	// v1 and v2 are defined in entry and used ONLY in thenBlk; p0 is used in
	// entry and elseBlk. With R9 reserved (only R6, R7, R8 available):
	// - In entry: p0, v1, v2 occupy R6, R7, R8 (zero spills).
	// - RPO visits elseBlk before thenBlk, so v1 and v2 linearly span across
	//   elseBlk while their liveBlocks are {entry, thenBlk}.
	// - Inside elseBlk, p0 is still live (holding its register), so e1 and e2
	//   MUST share registers with v1 and v2 rather than spilling.
	v1 := addOp(entry, IROpBinOp, p0, p0)
	v2 := addOp(entry, IROpBinOp, p0, v1.ID)
	entry.Instructions = append(entry.Instructions, &InstructionIR{Block: entry, Operation: IROpIf, Args: []ValueID{p0}, Targets: []*BlockIR{thenBlk, elseBlk}})

	tOut := addOp(thenBlk, IROpBinOp, v1.ID, v2.ID)
	thenBlk.Instructions = append(thenBlk.Instructions, &InstructionIR{Block: thenBlk, Operation: IROpJump, Targets: []*BlockIR{joinBlk}})

	e1 := addOp(elseBlk, IROpBinOp, p0, p0)
	eOut := addOp(elseBlk, IROpBinOp, p0, e1.ID)
	elseBlk.Instructions = append(elseBlk.Instructions, &InstructionIR{Block: elseBlk, Operation: IROpJump, Targets: []*BlockIR{joinBlk}})

	phi := addOp(joinBlk, IROpPhi)
	phi.PhiEdges = []PhiEdgeIR{{Pred: thenBlk, Value: tOut.ID}, {Pred: elseBlk, Value: eOut.ID}}
	joinBlk.Instructions = append(joinBlk.Instructions, &InstructionIR{Block: joinBlk, Operation: IROpReturn, Args: []ValueID{phi.ID}})

	for _, b := range fn.Blocks {
		for _, inst := range b.Instructions {
			for _, a := range inst.Args {
				if v := fn.Value(a); v != nil {
					v.Users = append(v.Users, inst)
				}
			}
			for _, e := range inst.PhiEdges {
				if v := fn.Value(e.Value); v != nil {
					v.Users = append(v.Users, inst)
				}
			}
		}
	}

	alloc := allocateScalars(fn, nil, asm.R9)
	spills, _ := colorSpilledScalars(alloc.intervals, alloc.registers)
	if err := verifyScalarAllocation(alloc, spills, asm.R9); err != nil {
		t.Fatalf("verifyScalarAllocation: %v", err)
	}
	independentLivenessOracle(t, fn, alloc)
	for _, id := range []ValueID{p0, v1.ID, v2.ID, e1.ID, eOut.ID, tOut.ID} {
		if alloc.registers[id] == 0 {
			t.Fatalf("expected value %d in register with disjoint-block sharing, got regs=%+v intervals=%+v", id, alloc.registers, alloc.intervals)
		}
	}
	if alloc.registers[e1.ID] != alloc.registers[v1.ID] && alloc.registers[e1.ID] != alloc.registers[v2.ID] {
		t.Fatalf("expected e1 (%s) to share register with v1 (%s) or v2 (%s)", alloc.registers[e1.ID], alloc.registers[v1.ID], alloc.registers[v2.ID])
	}
	if alloc.registers[eOut.ID] != alloc.registers[v1.ID] && alloc.registers[eOut.ID] != alloc.registers[v2.ID] {
		t.Fatalf("expected eOut (%s) to share register with v1 (%s) or v2 (%s)", alloc.registers[eOut.ID], alloc.registers[v1.ID], alloc.registers[v2.ID])
	}
}

func TestAllocateScalarsCrossBlockSelectExtractConservativelyInterferes(t *testing.T) {
	// Regression test: an IROpExtract of an IROpSelect in a successor block
	// has its live start moved back to the IROpSelect block via
	// extractResultPosition. Any value live in an intermediate block between
	// IROpSelect and IROpExtract MUST NOT share a register with the extract.
	u64 := types.Typ[types.Uint64]
	u8 := types.Typ[types.Uint8]
	fn := &FunctionIR{Values: []*ValueIR{nil}}
	entry := &BlockIR{Index: 0, Function: fn}
	mid := &BlockIR{Index: 1, Function: fn}
	useBlk := &BlockIR{Index: 2, Function: fn}
	fn.Blocks = []*BlockIR{entry, mid, useBlk}
	entry.Successors = []*BlockIR{mid}
	mid.Predecessors, mid.Successors = []*BlockIR{entry}, []*BlockIR{useBlk}
	useBlk.Predecessors = []*BlockIR{mid}

	addParam := func() ValueID {
		id := ValueID(len(fn.Values))
		fn.Values = append(fn.Values, &ValueIR{ID: id, Kind: ValParam, Type: u64, Function: fn})
		fn.Params = append(fn.Params, id)
		return id
	}
	addOp := func(b *BlockIR, op IROperation, typ types.Type, args ...ValueID) *InstructionIR {
		id := ValueID(len(fn.Values))
		inst := &InstructionIR{ID: id, Operation: op, Type: typ, Args: args, Block: b}
		fn.Values = append(fn.Values, &ValueIR{ID: id, Kind: ValInstr, Type: typ, Function: fn, Def: inst})
		b.Instructions = append(b.Instructions, inst)
		return inst
	}

	p0 := addParam()
	tupleType := types.NewTuple(types.NewVar(0, nil, "idx", u64), types.NewVar(0, nil, "val", u8))
	sel := addOp(entry, IROpSelect, tupleType)
	entry.Instructions = append(entry.Instructions, &InstructionIR{Block: entry, Operation: IROpJump, Targets: []*BlockIR{mid}})

	midVal := addOp(mid, IROpBinOp, u64, p0, p0)
	mid.Instructions = append(mid.Instructions, &InstructionIR{Block: mid, Operation: IROpJump, Targets: []*BlockIR{useBlk}})

	ext := addOp(useBlk, IROpExtract, u8, sel.ID)
	res := addOp(useBlk, IROpBinOp, u64, midVal.ID, ext.ID)
	useBlk.Instructions = append(useBlk.Instructions, &InstructionIR{Block: useBlk, Operation: IROpReturn, Args: []ValueID{res.ID}})

	for _, b := range fn.Blocks {
		for _, inst := range b.Instructions {
			for _, a := range inst.Args {
				if v := fn.Value(a); v != nil {
					v.Users = append(v.Users, inst)
				}
			}
		}
	}

	// With only R6 available (R7, R8, R9 reserved), ext and midVal overlap
	// across mid and MUST NOT both be assigned R6.
	alloc := allocateScalars(fn, nil, asm.R7, asm.R8, asm.R9)
	spills, _ := colorSpilledScalars(alloc.intervals, alloc.registers)
	if err := verifyScalarAllocation(alloc, spills, asm.R7, asm.R8, asm.R9); err != nil {
		t.Fatalf("verifyScalarAllocation: %v", err)
	}
	if alloc.registers[ext.ID] != 0 && alloc.registers[ext.ID] == alloc.registers[midVal.ID] {
		t.Fatalf("cross-block select extract %d and intermediate value %d wrongly shared %s", ext.ID, midVal.ID, alloc.registers[ext.ID])
	}
}

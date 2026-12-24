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
	// 5: midPhi := Phi(...) defined after sub and closure, before derived uses.
	midPhi := addInstr(IROpPhi, u32)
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

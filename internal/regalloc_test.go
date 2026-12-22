// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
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

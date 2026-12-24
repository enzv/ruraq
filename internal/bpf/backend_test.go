// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"go/types"
	"testing"

	"github.com/cilium/ebpf/asm"
)

func TestNormalizeElidesOnlyCurrentCanonicalRegisterValues(t *testing.T) {
	var b backend
	b.collectMetrics = true
	b.allowCanonicalElision = true
	b.symbolAliases = make(map[string]string)
	type_ := types.Typ[types.Uint8]

	b.rememberCanonical(asm.R0, type_)
	b.normalize(asm.R0, type_)
	if len(b.code) != 0 {
		t.Fatalf("canonical value emitted %d instructions, want none", len(b.code))
	}
	if b.metrics.normalizationRequests != 1 || b.metrics.normalizationElided != 2 {
		t.Fatalf("metrics after elision = %+v, want one request and two elided instructions", b.metrics)
	}

	b.emit(asm.Mov.Imm(asm.R0, 0x100))
	b.normalize(asm.R0, type_)
	if got, want := len(b.code), 3; got != want {
		t.Fatalf("instructions after register write = %d, want %d", got, want)
	}
	if b.metrics.normalizations != 1 || b.metrics.normalizationInstructions != 2 {
		t.Fatalf("metrics after register write = %+v, want one normalization of two instructions", b.metrics)
	}

	b.rememberCanonical(asm.R0, type_)
	b.mark("join")
	b.normalize(asm.R0, type_)
	if got, want := len(b.code), 5; got != want {
		t.Fatalf("instructions after control-flow join = %d, want %d", got, want)
	}
}

func TestLoweringEmitsOnlyReferencedPhiEdgeStubs(t *testing.T) {
	function := &FunctionIR{}
	from := &BlockIR{Function: function, Index: 0}
	selected := &BlockIR{Function: function, Index: 1}
	unselected := &BlockIR{Function: function, Index: 2}
	function.Blocks = []*BlockIR{from, selected, unselected}
	selected.Predecessors = []*BlockIR{from}
	unselected.Predecessors = []*BlockIR{from}
	selected.Instructions = []*InstructionIR{{
		Operation: IROpPhi,
		PhiEdges:  []PhiEdgeIR{{Pred: from, Value: 1}},
	}}
	unselected.Instructions = []*InstructionIR{{
		Operation: IROpPhi,
		PhiEdges:  []PhiEdgeIR{{Pred: from, Value: 1}},
	}}

	b := &backend{edgeLabels: make(map[string]string)}
	used := b.edgeLabelIR(from, selected)
	if used == "" {
		t.Fatal("selected phi edge has no stub label")
	}
	if got := b.emittedEdgeLabelIR(from, selected); got != used {
		t.Fatalf("selected edge label = %q, want %q", got, used)
	}
	if got := b.emittedEdgeLabelIR(from, unselected); got != "" {
		t.Fatalf("unselected edge unexpectedly has an emitted stub label %q", got)
	}
}

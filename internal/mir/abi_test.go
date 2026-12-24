// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"go/token"
	"go/types"
	"testing"

	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/isa"
)

func TestPlanSubprogramABI_RegAndFrame(t *testing.T) {
	sizes := &types.StdSizes{WordSize: 8, MaxAlign: 8}

	// Small scalar signature uses RegABI.
	regSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(
			types.NewVar(token.NoPos, nil, "a", types.Typ[types.Uint64]),
			types.NewVar(token.NoPos, nil, "b", types.Typ[types.Uint32]),
		),
		types.NewTuple(types.NewVar(token.NoPos, nil, "", types.Typ[types.Uint64])),
		false,
	)
	layout, err := PlanSubprogramABISignature(regSig, nil, sizes, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignature(regSig): %v", err)
	}
	if layout.Kind != RegABI || !layout.HasResults || layout.SourceArgCount != 2 {
		t.Fatalf("unexpected RegABI layout: %+v", layout)
	}

	// Signature with 6 scalar params overflows 5 BPF arg registers -> FrameABI.
	sixParams := make([]*types.Var, 6)
	for i := range sixParams {
		sixParams[i] = types.NewVar(token.NoPos, nil, "p", types.Typ[types.Uint64])
	}
	frameSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(sixParams...),
		types.NewTuple(
			types.NewVar(token.NoPos, nil, "", types.Typ[types.Uint64]),
			types.NewVar(token.NoPos, nil, "", types.Typ[types.Bool]),
		),
		false,
	)
	frameLayout, err := PlanSubprogramABISignature(frameSig, nil, sizes, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignature(frameSig): %v", err)
	}
	if frameLayout.Kind != FrameABI || !frameLayout.HasResults {
		t.Fatalf("expected FrameABI with results, got %+v", frameLayout)
	}
	if len(frameLayout.Arguments.Fields) != 6 || len(frameLayout.Results.Fields) != 2 {
		t.Fatalf("unexpected field counts: args=%d results=%d", len(frameLayout.Arguments.Fields), len(frameLayout.Results.Fields))
	}

	// String parameter forces FrameABI with string descriptor layout.
	strSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(types.NewVar(token.NoPos, nil, "s", types.Typ[types.String])),
		types.NewTuple(types.NewVar(token.NoPos, nil, "", types.Typ[types.Int])),
		false,
	)
	strLayout, err := PlanSubprogramABISignature(strSig, nil, sizes, false, nil, nil)
	if err != nil {
		t.Fatalf("PlanSubprogramABISignature(strSig): %v", err)
	}
	if strLayout.Kind != FrameABI || len(strLayout.Arguments.Fields) != 1 || strLayout.Arguments.Fields[0].String == nil {
		t.Fatalf("expected FrameABI string descriptor, got %+v", strLayout)
	}
}

func TestLayoutSubprogramResultsAndValidateCall(t *testing.T) {
	sizes := &types.StdSizes{WordSize: 8, MaxAlign: 8}
	multiSig := types.NewSignatureType(nil, nil, nil,
		types.NewTuple(types.NewVar(token.NoPos, nil, "x", types.Typ[types.Uint32])),
		types.NewTuple(
			types.NewVar(token.NoPos, nil, "", types.Typ[types.Uint64]),
			types.NewVar(token.NoPos, nil, "", types.Typ[types.Uint32]),
		),
		false,
	)
	if !SubprogramUsesIndirectResult(multiSig) {
		t.Fatal("SubprogramUsesIndirectResult(multiSig) = false, want true")
	}
	resLayout, err := LayoutSubprogramResults(multiSig, sizes)
	if err != nil {
		t.Fatalf("LayoutSubprogramResults: %v", err)
	}
	if len(resLayout.Offsets) != 2 || resLayout.Offsets[0] != 0 || resLayout.Offsets[1] != 8 || resLayout.Size != int(sizes.Sizeof(resLayout.Type)) || resLayout.Alignment != 8 {
		t.Fatalf("unexpected result layout: %+v", resLayout)
	}

	if err := ValidateCall(isa.Current.Subprogram, multiSig, 1); err != nil {
		t.Fatalf("ValidateCall(1) failed: %v", err)
	}
	if err := ValidateCall(isa.Current.Subprogram, multiSig, 2); err == nil {
		t.Fatal("ValidateCall(2) accepted mismatched argument count")
	}
}

func TestTrampolineBasicKindAndBTFStructPointer(t *testing.T) {
	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	s64 := &btf.Int{Name: "s64", Size: 8, Encoding: btf.Signed}
	b := &btf.Int{Name: "bool", Size: 1, Encoding: btf.Bool}
	if got := TrampolineBasicKind(u32); got != types.Uint32 {
		t.Fatalf("TrampolineBasicKind(u32) = %v, want Uint32", got)
	}
	if got := TrampolineBasicKind(s64); got != types.Int64 {
		t.Fatalf("TrampolineBasicKind(s64) = %v, want Int64", got)
	}
	if got := TrampolineBasicKind(b); got != types.Bool {
		t.Fatalf("TrampolineBasicKind(bool) = %v, want Bool", got)
	}
	taskPtr := &btf.Pointer{Target: &btf.Struct{Name: "task_struct"}}
	if !IsBTFStructPointerNamed(taskPtr, "task_struct") {
		t.Fatal("IsBTFStructPointerNamed(task_struct) = false, want true")
	}
	if IsBTFStructPointerNamed(taskPtr, "sockaddr") {
		t.Fatal("IsBTFStructPointerNamed(sockaddr) = true, want false")
	}
}

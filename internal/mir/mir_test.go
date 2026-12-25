// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"encoding/json"
	"errors"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

// makeHostLayoutType constructs a synthetic structs.HostLayout named type
// matching Go's standard library structs.HostLayout definition.
func makeHostLayoutType() types.Type {
	structsPkg := types.NewPackage("structs", "structs")
	hostLayoutObj := types.NewTypeName(token.NoPos, structsPkg, "hostLayout", nil)
	hostLayoutNamed := types.NewNamed(hostLayoutObj, types.NewStruct(nil, nil), nil)

	markerObj := types.NewTypeName(token.NoPos, structsPkg, "HostLayout", nil)
	markerStruct := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, structsPkg, "_", hostLayoutNamed, false),
	}, nil)
	return types.NewNamed(markerObj, markerStruct, nil)
}

func TestHostLayoutDetection(t *testing.T) {
	hostLayout := makeHostLayoutType()
	testPkg := types.NewPackage("example.com/test", "test")

	aliasObj := types.NewTypeName(token.NoPos, testPkg, "LayoutAlias", nil)
	layoutAlias := types.NewAlias(aliasObj, hostLayout)

	wrapperObj := types.NewTypeName(token.NoPos, testPkg, "LayoutWrapper", nil)
	wrapperNamed := types.NewNamed(wrapperObj, hostLayout.Underlying(), nil)

	if !IsHostLayoutMarkerType(hostLayout) {
		t.Fatalf("IsHostLayoutMarkerType(structs.HostLayout) = false, want true")
	}
	if !IsHostLayoutMarkerType(layoutAlias) {
		t.Fatalf("IsHostLayoutMarkerType(alias) = false, want true")
	}
	if !IsHostLayoutMarkerType(wrapperNamed) {
		t.Fatalf("IsHostLayoutMarkerType(wrapper) = false, want true")
	}
	if IsHostLayoutMarkerType(nil) {
		t.Fatalf("IsHostLayoutMarkerType(nil) = true, want false")
	}
	if IsHostLayoutMarkerType(types.Typ[types.Uint64]) {
		t.Fatalf("IsHostLayoutMarkerType(uint64) = true, want false")
	}

	withMarker := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, testPkg, "_", hostLayout, false),
		types.NewField(token.NoPos, testPkg, "Val", types.Typ[types.Uint32], false),
	}, nil)
	if !HasHostLayout(withMarker) {
		t.Fatalf("HasHostLayout(withMarker) = false, want true")
	}

	withoutMarker := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, testPkg, "Val", types.Typ[types.Uint32], false),
	}, nil)
	if HasHostLayout(withoutMarker) {
		t.Fatalf("HasHostLayout(withoutMarker) = true, want false")
	}
	if HasHostLayout(nil) {
		t.Fatalf("HasHostLayout(nil) = true, want false")
	}

	sizes := &types.StdSizes{WordSize: 8, MaxAlign: 8}
	if !IsZeroSizedMarkerField(hostLayout, sizes) {
		t.Fatalf("IsZeroSizedMarkerField(HostLayout) = false, want true")
	}
	if !IsZeroSizedMarkerField(types.NewArray(types.Typ[types.Uint64], 0), sizes) {
		t.Fatalf("IsZeroSizedMarkerField([0]uint64) = false, want true")
	}
	if !IsZeroSizedMarkerField(types.NewStruct(nil, nil), sizes) {
		t.Fatalf("IsZeroSizedMarkerField(struct{}) = false, want true")
	}
	if IsZeroSizedMarkerField(types.Typ[types.Uint8], sizes) {
		t.Fatalf("IsZeroSizedMarkerField(uint8) = true, want false")
	}
}

func TestTypeSizeofAndStructOffsets(t *testing.T) {
	hostLayout := makeHostLayoutType()
	testPkg := types.NewPackage("example.com/test", "test")
	sizes := &types.StdSizes{WordSize: 8, MaxAlign: 8}

	// Trailing zero-sized field with HostLayout:
	// Go StdSizes adds a synthetic 1-byte tail (+ padding) for trailing struct{}.
	// C-ABI TypeSizeof omits the synthetic 1-byte tail while preserving alignment.
	goStruct := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, testPkg, "A", types.Typ[types.Uint64], false),
		types.NewField(token.NoPos, testPkg, "Tail", types.NewStruct(nil, nil), false),
	}, nil)
	hostStruct := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, testPkg, "_", hostLayout, false),
		types.NewField(token.NoPos, testPkg, "A", types.Typ[types.Uint64], false),
		types.NewField(token.NoPos, testPkg, "Tail", types.NewStruct(nil, nil), false),
	}, nil)

	// Without HostLayout, TypeSizeof delegates to sizes.Sizeof.
	if got, want := TypeSizeof(goStruct, sizes), sizes.Sizeof(goStruct); got != want {
		t.Fatalf("TypeSizeof(goStruct) = %d, want %d", got, want)
	}
	// With HostLayout, trailing struct{} contributes 0 bytes (size stays 8).
	if got := TypeSizeof(hostStruct, sizes); got != 8 {
		t.Fatalf("TypeSizeof(hostStruct) = %d, want 8", got)
	}

	// Trailing [0]uint64 in a HostLayout struct contributes 8-byte alignment
	// without adding a synthetic 1-byte tail (uint32 + [0]uint64 => 8 bytes).
	alignedHost := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, testPkg, "_", hostLayout, false),
		types.NewField(token.NoPos, testPkg, "A", types.Typ[types.Uint32], false),
		types.NewField(token.NoPos, testPkg, "_", types.NewArray(types.Typ[types.Uint64], 0), false),
	}, nil)
	if got := TypeSizeof(alignedHost, sizes); got != 8 {
		t.Fatalf("TypeSizeof(alignedHost) = %d, want 8", got)
	}
	offsets := StructOffsets(alignedHost, sizes)
	wantOffsets := []int64{0, 0, 8}
	if len(offsets) != len(wantOffsets) {
		t.Fatalf("len(StructOffsets(alignedHost)) = %d, want %d", len(offsets), len(wantOffsets))
	}
	for i := range wantOffsets {
		if offsets[i] != wantOffsets[i] {
			t.Fatalf("StructOffsets(alignedHost)[%d] = %d, want %d", i, offsets[i], wantOffsets[i])
		}
	}

	// Struct with only HostLayout marker has size 0.
	emptyHost := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, testPkg, "_", hostLayout, false),
	}, nil)
	if got := TypeSizeof(emptyHost, sizes); got != 0 {
		t.Fatalf("TypeSizeof(emptyHost) = %d, want 0", got)
	}
}

func TestValidateHostLayoutBoundary(t *testing.T) {
	hostLayout := makeHostLayoutType()
	testPkg := types.NewPackage("example.com/test", "test")

	// Flat struct with primitives, fixed array, nested struct, and zero-sized marker passes.
	innerFlat := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, testPkg, "Port", types.Typ[types.Uint16], false),
		types.NewField(token.NoPos, testPkg, "Bytes", types.NewArray(types.Typ[types.Uint8], 16), false),
	}, nil)
	flat := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, testPkg, "_", hostLayout, false),
		types.NewField(token.NoPos, testPkg, "ID", types.Typ[types.Uint64], false),
		types.NewField(token.NoPos, testPkg, "Inner", innerFlat, false),
		types.NewField(token.NoPos, testPkg, "_", types.NewArray(types.Typ[types.Uint64], 0), false),
	}, nil)

	if err := ValidateHostLayoutBoundary(flat); err != nil {
		t.Fatalf("ValidateHostLayoutBoundary(flat) unexpected error: %v", err)
	}
	if err := ValidateHostLayoutBoundary(types.NewPointer(flat)); err != nil {
		t.Fatalf("ValidateHostLayoutBoundary(*flat) unexpected error: %v", err)
	}

	// Struct without HostLayout marker is not checked.
	nonHostWithPtr := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, testPkg, "Ptr", types.NewPointer(types.Typ[types.Uint32]), false),
	}, nil)
	if err := ValidateHostLayoutBoundary(nonHostWithPtr); err != nil {
		t.Fatalf("ValidateHostLayoutBoundary(nonHostWithPtr) unexpected error: %v", err)
	}

	// Disallowed runtime descriptors inside HostLayout structs must be rejected with exact field path.
	badCases := []struct {
		name     string
		fieldTyp types.Type
		wantPath string
		nested   bool
		inArray  bool
	}{
		{name: "pointer", fieldTyp: types.NewPointer(types.Typ[types.Int]), wantPath: "Bad"},
		{name: "unsafe.Pointer", fieldTyp: types.Typ[types.UnsafePointer], wantPath: "Bad"},
		{name: "string", fieldTyp: types.Typ[types.String], wantPath: "Bad"},
		{name: "slice", fieldTyp: types.NewSlice(types.Typ[types.Byte]), wantPath: "Bad"},
		{name: "map", fieldTyp: types.NewMap(types.Typ[types.Int], types.Typ[types.Int]), wantPath: "Bad"},
		{name: "func", fieldTyp: types.NewSignatureType(nil, nil, nil, nil, nil, false), wantPath: "Bad"},
		{name: "interface", fieldTyp: types.NewInterfaceType(nil, nil).Complete(), wantPath: "Bad"},
		{name: "chan", fieldTyp: types.NewChan(types.SendRecv, types.Typ[types.Int]), wantPath: "Bad"},
		{name: "nested pointer", fieldTyp: types.NewPointer(types.Typ[types.Uint32]), wantPath: "Inner.Bad", nested: true},
		{name: "array element pointer", fieldTyp: types.NewPointer(types.Typ[types.Uint32]), wantPath: "Items[].Bad", inArray: true},
	}

	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			var fields []*types.Var
			fields = append(fields, types.NewField(token.NoPos, testPkg, "_", hostLayout, false))
			switch {
			case tc.nested:
				inner := types.NewStruct([]*types.Var{
					types.NewField(token.NoPos, testPkg, "Bad", tc.fieldTyp, false),
				}, nil)
				fields = append(fields, types.NewField(token.NoPos, testPkg, "Inner", inner, false))
			case tc.inArray:
				elem := types.NewStruct([]*types.Var{
					types.NewField(token.NoPos, testPkg, "Bad", tc.fieldTyp, false),
				}, nil)
				fields = append(fields, types.NewField(token.NoPos, testPkg, "Items", types.NewArray(elem, 4), false))
			default:
				fields = append(fields, types.NewField(token.NoPos, testPkg, "Bad", tc.fieldTyp, false))
			}
			st := types.NewStruct(fields, nil)
			err := ValidateHostLayoutBoundary(st)
			if err == nil {
				t.Fatalf("ValidateHostLayoutBoundary(%s) = nil, want error mentioning %q", tc.name, tc.wantPath)
			}
			if !strings.Contains(err.Error(), `"`+tc.wantPath+`"`) {
				t.Fatalf("error %q does not contain expected field path %q", err.Error(), tc.wantPath)
			}
		})
	}
}

func TestProvenanceReadWrite(t *testing.T) {
	tests := []struct {
		name      string
		prov      MemProvenance
		width     int64
		wantRead  bool
		wantWrite bool
	}{
		{
			name:      "stack mutable in bounds",
			prov:      MemProvenance{Region: MemStack, MinOff: 0, MaxOff: 8, MaxExtent: 16},
			width:     8,
			wantRead:  true,
			wantWrite: true,
		},
		{
			name:      "stack readOnly rejects write",
			prov:      MemProvenance{Region: MemStack, MinOff: 0, MaxOff: 8, MaxExtent: 16, ReadOnly: true},
			width:     8,
			wantRead:  true,
			wantWrite: false,
		},
		{
			name:      "stack out of bounds",
			prov:      MemProvenance{Region: MemStack, MinOff: 0, MaxOff: 12, MaxExtent: 16},
			width:     8,
			wantRead:  false,
			wantWrite: false,
		},
		{
			name:      "rodata readable not writable",
			prov:      MemProvenance{Region: MemRodata, MinOff: 0, MaxOff: 0, MaxExtent: 32, ReadOnly: true},
			width:     16,
			wantRead:  true,
			wantWrite: false,
		},
		{
			name:      "rodata non-ReadOnly flag still not writable",
			prov:      MemProvenance{Region: MemRodata, MinOff: 0, MaxOff: 0, MaxExtent: 32},
			width:     16,
			wantRead:  true,
			wantWrite: false,
		},
		{
			name:      "packet readable not writable",
			prov:      MemProvenance{Region: MemPacket, MinOff: 0, MaxOff: 0},
			width:     14,
			wantRead:  true,
			wantWrite: false,
		},
		{
			name:      "map value mutable in bounds",
			prov:      MemProvenance{Region: MemMapVal, MinOff: 4, MaxOff: 8, MaxExtent: 16},
			width:     8,
			wantRead:  true,
			wantWrite: true,
		},
		{
			name:      "scratch mutable in bounds",
			prov:      MemProvenance{Region: MemScratch, MinOff: 0, MaxOff: 0, MaxExtent: 64},
			width:     64,
			wantRead:  true,
			wantWrite: true,
		},
		{
			name:      "data mutable in bounds",
			prov:      MemProvenance{Region: MemData, MinOff: 0, MaxOff: 0, MaxExtent: 8},
			width:     8,
			wantRead:  true,
			wantWrite: true,
		},
		{
			name:      "null rejected",
			prov:      MemProvenance{Region: MemNull, MaxExtent: 16},
			width:     4,
			wantRead:  false,
			wantWrite: false,
		},
		{
			name:      "unknown rejected",
			prov:      MemProvenance{Region: MemUnknown, MaxExtent: 16},
			width:     4,
			wantRead:  false,
			wantWrite: false,
		},
		{
			name:      "negative width rejected",
			prov:      MemProvenance{Region: MemStack, MinOff: 0, MaxOff: 0, MaxExtent: 16},
			width:     -1,
			wantRead:  false,
			wantWrite: false,
		},
		{
			name:      "negative min offset rejected",
			prov:      MemProvenance{Region: MemStack, MinOff: -4, MaxOff: 0, MaxExtent: 16},
			width:     4,
			wantRead:  false,
			wantWrite: false,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := CanReadProvenance(tc.prov, tc.width); got != tc.wantRead {
				t.Errorf("CanReadProvenance = %v, want %v", got, tc.wantRead)
			}
			if got := CanWriteProvenance(tc.prov, tc.width); got != tc.wantWrite {
				t.Errorf("CanWriteProvenance = %v, want %v", got, tc.wantWrite)
			}
		})
	}
}

func TestKernelCallRegistry(t *testing.T) {
	specs := KernelCallSpecs()
	if len(specs) == 0 {
		t.Fatal("KernelCallSpecs() returned empty slice")
	}

	// Mutating the returned slice must not mutate the registry.
	origName := specs[0].GoName
	specs[0].GoName = "mutated"
	if got := KernelCallSpecs()[0].GoName; got != origName {
		t.Fatalf("KernelCallSpecs() did not return an independent copy: got %q, want %q", got, origName)
	}

	// Helper lookup by builtin ID.
	spec, ok := LookupKernelCallByHelper(asm.FnKtimeGetNs)
	if !ok {
		t.Fatal("LookupKernelCallByHelper(FnKtimeGetNs) = false, want true")
	}
	if spec.Kind != KernelCallHelper || spec.GoName != "FnKtimeGetNs" {
		t.Fatalf("unexpected FnKtimeGetNs spec: %+v", spec)
	}

	// Helper with packet invalidation effect.
	xdpHead, ok := LookupKernelCallByHelper(asm.FnXdpAdjustHead)
	if !ok {
		t.Fatal("LookupKernelCallByHelper(FnXdpAdjustHead) = false, want true")
	}
	if xdpHead.Flags&CallInvalidatesPacket == 0 || !xdpHead.Effects.WritePacket {
		t.Fatalf("FnXdpAdjustHead missing packet invalidation/write metadata: %+v", xdpHead)
	}

	// Missing helper ID.
	if _, ok := LookupKernelCallByHelper(asm.BuiltinFunc(0)); ok {
		t.Fatal("LookupKernelCallByHelper(0) = true, want false")
	}

	// Lookup by name (both kfunc BTF symbol and helper GoName).
	ksockCreate, ok := LookupKernelCallByName("bpf_ksock_create")
	if !ok {
		t.Fatal("LookupKernelCallByName(bpf_ksock_create) = false, want true")
	}
	if ksockCreate.Kind != KernelCallKfunc || ksockCreate.Ownership != OwnershipAcquire || ksockCreate.ReleaseBy != "bpf_ksock_release" {
		t.Fatalf("unexpected bpf_ksock_create spec: %+v", ksockCreate)
	}
	if ksockCreate.Flags&CallSleepable == 0 || ksockCreate.Flags&CallNullableReturn == 0 {
		t.Fatalf("bpf_ksock_create missing expected flags: %v", ksockCreate.Flags)
	}
	if len(ksockCreate.Programs) != 1 || ksockCreate.Programs[0] != ebpf.Syscall {
		t.Fatalf("bpf_ksock_create Programs = %v, want [Syscall]", ksockCreate.Programs)
	}

	if _, ok := LookupKernelCallByName("CurrentCPU"); !ok {
		t.Fatal("LookupKernelCallByName(CurrentCPU) = false, want true")
	}
	if _, ok := LookupKernelCallByName("nonexistent_kfunc"); ok {
		t.Fatal("LookupKernelCallByName(nonexistent_kfunc) = true, want false")
	}

	// JSON marshaling produces readable enum names.
	raw, err := json.Marshal(ksockCreate)
	if err != nil {
		t.Fatalf("json.Marshal(ksockCreate): %v", err)
	}
	var decoded map[string]any
	if err := json.Unmarshal(raw, &decoded); err != nil {
		t.Fatalf("json.Unmarshal: %v", err)
	}
	if decoded["kind"] != "kfunc" || decoded["ownership"] != "acquire" || decoded["releaseBy"] != "bpf_ksock_release" {
		t.Fatalf("unexpected marshaled JSON: %s", raw)
	}
}

func TestModuleDescriptors(t *testing.T) {
	if NoValue != 0 {
		t.Fatalf("NoValue = %d, want 0", NoValue)
	}
	if ValInvalid != 0 || ValInstr <= ValInvalid {
		t.Fatalf("unexpected ValueKind ordering: ValInvalid=%d ValInstr=%d", ValInvalid, ValInstr)
	}
	if OpUnknown != 0 || OpSliceToArrayPointer <= OpUnknown {
		t.Fatalf("unexpected Op ordering: OpUnknown=%d OpSliceToArrayPointer=%d", OpUnknown, OpSliceToArrayPointer)
	}

	ordinary := CallResolution{Kind: CallResolveOrdinaryBody, Contract: ExactContractNone}
	if !ordinary.VisitsBody() {
		t.Fatal("ordinary.VisitsBody() = false, want true")
	}
	if ordinary.IsNonRetainingContract() {
		t.Fatal("ordinary.IsNonRetainingContract() = true, want false")
	}

	timeCall := CallResolution{Kind: CallResolveMandatoryBoundary, Contract: ExactContractTimeStdlib}
	if timeCall.VisitsBody() {
		t.Fatal("timeCall.VisitsBody() = true, want false")
	}
	if !timeCall.IsNonRetainingContract() {
		t.Fatal("timeCall.IsNonRetainingContract() = false, want true")
	}

	witness := ProofWitness{
		Rule:            ProofMemoryRange,
		Function:        "pkg.Handler",
		Subject:         "v1",
		Reason:          "bounded stack write",
		OriginID:        ValueID(1),
		AccessMode:      MemoryWrite,
		HasMemoryAccess: true,
		MemoryAccess: MemoryAccess{
			Region: MemoryRegion{Kind: RegionStack, OwnerID: ValueID(1)},
			Range:  MemoryAccessRange{Offset: 0, Size: 8, OffsetKnown: true, SizeKnown: true, Align: 8},
		},
	}
	if witness.Rule != ProofMemoryRange || witness.OriginID == NoValue || witness.AccessMode != MemoryWrite {
		t.Fatalf("unexpected ProofWitness: %+v", witness)
	}
}

func TestFuncNewConst(t *testing.T) {
	function := &Func{}
	valueID := function.NewConst(constant.MakeInt64(42), types.Typ[types.Int64])
	value := function.Value(valueID)
	if valueID != 1 || value == nil || value.Kind != ValConst || value.Int64() != 42 || !value.IsConst() {
		t.Fatalf("NewConst() produced %#v at ID %d, want int64 constant 42", value, valueID)
	}
	nilID := function.NewConst(nil, types.NewPointer(types.Typ[types.Int]))
	if value := function.Value(nilID); value == nil || !value.IsNil() {
		t.Fatal("NewConst(nil) did not preserve the typed nil constant")
	}
}

func TestSourcePackageFileGoVersion(t *testing.T) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "sample.go", "package sample\nfunc F() {}\n", 0)
	if err != nil {
		t.Fatalf("ParseFile: %v", err)
	}
	sp := &SourcePackage{
		PkgPath:      "example.com/sample",
		Name:         "sample",
		Fset:         fset,
		Syntax:       []*ast.File{file},
		FileVersions: map[*ast.File]string{file: "go1.26"},
		Root:         true,
	}
	if v, ok := sp.FileGoVersion(file); !ok || v != "go1.26" {
		t.Fatalf("FileGoVersion = (%q, %v), want (go1.26, true)", v, ok)
	}
	if v, ok := sp.FileGoVersionForNode(file.Decls[0]); !ok || v != "go1.26" {
		t.Fatalf("FileGoVersionForNode = (%q, %v), want (go1.26, true)", v, ok)
	}
	var nilSP *SourcePackage
	if _, ok := nilSP.FileGoVersion(file); ok {
		t.Fatal("nil SourcePackage.FileGoVersion returned ok=true")
	}
}

func TestFormatAndVerifyModule(t *testing.T) {
	fn := &Func{
		ID:      0,
		Name:    "Add",
		PkgPath: "example.com/pkg",
		Values:  []*Value{nil},
	}
	p0 := &Value{ID: 1, Kind: ValParam, Name: "a", Type: types.Typ[types.Uint64], Function: fn, Index: 0}
	p1 := &Value{ID: 2, Kind: ValParam, Name: "b", Type: types.Typ[types.Uint64], Function: fn, Index: 1}
	fn.Params = []ValueID{1, 2}
	fn.Values = append(fn.Values, p0, p1)

	blk := &Block{Function: fn, Index: 0}
	blk.SetDomInterval(1, 2)
	addInst := &Inst{
		ID:        3,
		Operation: OpBinOp,
		Token:     token.ADD,
		Args:      []ValueID{1, 2},
		Type:      types.Typ[types.Uint64],
		Block:     blk,
	}
	addVal := &Value{ID: 3, Kind: ValInstr, Name: "sum", Type: types.Typ[types.Uint64], Function: fn, Def: addInst}
	fn.Values = append(fn.Values, addVal)
	retInst := &Inst{
		Operation: OpReturn,
		Args:      []ValueID{3},
		Block:     blk,
	}
	p0.Users = []*Inst{addInst}
	p1.Users = []*Inst{addInst}
	addVal.Users = []*Inst{retInst}
	blk.Instructions = []*Inst{addInst, retInst}
	fn.Blocks = []*Block{blk}

	mod := &Module{Entry: fn, Functions: []*Func{fn}}
	if err := VerifyModule(mod); err != nil {
		t.Fatalf("VerifyModule(valid) failed: %v", err)
	}
	if err := mod.Verify(); err != nil {
		t.Fatalf("Module.Verify(valid) failed: %v", err)
	}

	got := FormatModule(mod)
	for _, want := range []string{"func example.com/pkg.Add(a uint64, b uint64)", "b0:", "sum = binop + a, b", "return sum"} {
		if !strings.Contains(got, want) {
			t.Errorf("FormatModule output missing %q:\n%s", want, got)
		}
	}

	// Negative case: drop a user edge and verify VerifyModule rejects it.
	p0.Users = nil
	if err := VerifyModule(mod); err == nil {
		t.Fatal("VerifyModule accepted missing value user edge")
	}
	p0.Users = []*Inst{addInst}

	// Negative case: nil call edge rejected.
	mod.CallEdges = []*CallEdge{nil}
	if err := VerifyModule(mod); err == nil {
		t.Fatal("VerifyModule accepted nil call edge")
	}
}

func TestIndexInstsAndValueHelpers(t *testing.T) {
	var nilFn *Func
	if nilFn.IndexInsts() != 0 || nilFn.NumValues() != 0 || nilFn.MaxValueID() != NoValue {
		t.Fatal("nil Func helpers did not return zero values")
	}

	empty := &Func{}
	if empty.IndexInsts() != 0 || empty.NumValues() != 0 || empty.MaxValueID() != NoValue {
		t.Fatal("empty Func helpers did not return zero values")
	}

	fn := &Func{Name: "F", Values: []*Value{nil}}
	fn.NewConst(constant.MakeInt64(1), types.Typ[types.Int64])
	fn.NewConst(constant.MakeInt64(2), types.Typ[types.Int64])
	if fn.NumValues() != 3 || fn.MaxValueID() != 2 {
		t.Fatalf("NumValues=%d MaxValueID=%d, want 3 and 2", fn.NumValues(), fn.MaxValueID())
	}

	i0 := &Inst{Operation: OpBinOp}
	i1 := &Inst{Operation: OpJump}
	i2 := &Inst{Operation: OpReturn}
	b0 := &Block{Function: fn, Index: 0, Instructions: []*Inst{i0, nil, i1}}
	b1 := &Block{Function: fn, Index: 1}
	b2 := &Block{Function: fn, Index: 2, Instructions: []*Inst{i2}}
	fn.Blocks = []*Block{b0, nil, b1, b2}

	if got := fn.IndexInsts(); got != 3 {
		t.Fatalf("IndexInsts() = %d, want 3", got)
	}
	if i0.Index != 0 || i1.Index != 1 || i2.Index != 2 {
		t.Fatalf("instruction indices = [%d %d %d], want [0 1 2]", i0.Index, i1.Index, i2.Index)
	}
}

func TestEvalValue(t *testing.T) {
	u64 := types.Typ[types.Uint64]
	fn := &Func{Name: "DAG", Values: []*Value{nil}}
	addVal := func(v *Value) ValueID {
		id := ValueID(len(fn.Values))
		v.ID, v.Function, v.Type = id, fn, u64
		fn.Values = append(fn.Values, v)
		return id
	}

	// Build a 4-level diamond DAG where naive recursion would evaluate leaf 16 times.
	leaf := addVal(&Value{Kind: ValParam, Name: "x"})
	cur := leaf
	for range 4 {
		inst := &Inst{Operation: OpBinOp, Token: token.ADD, Args: []ValueID{cur, cur}}
		id := addVal(&Value{Kind: ValInstr, Def: inst})
		inst.ID = id
		cur = id
	}

	calls := make([]int, fn.NumValues())
	got := EvalValue(fn, cur, int64(-1), func(v *Value, rec func(ValueID) int64) int64 {
		calls[v.ID]++
		if v.Kind == ValParam {
			return 3
		}
		return rec(v.Def.Args[0]) + rec(v.Def.Args[1])
	})
	if got != 48 {
		t.Fatalf("EvalValue(DAG) = %d, want 48", got)
	}
	for id := ValueID(1); id <= fn.MaxValueID(); id++ {
		if calls[id] != 1 {
			t.Fatalf("EvalValue visited v%d %d times, want 1", id, calls[id])
		}
	}

	// Cycle test: phi <-> conv must return onCycle without looping.
	phiInst := &Inst{Operation: OpPhi}
	phiID := addVal(&Value{Kind: ValInstr, Def: phiInst})
	phiInst.ID = phiID
	convInst := &Inst{Operation: OpConvert, Args: []ValueID{phiID}}
	convID := addVal(&Value{Kind: ValInstr, Def: convInst})
	convInst.ID = convID
	phiInst.Args = []ValueID{leaf, convID}

	cycCalls := make([]int, fn.NumValues())
	const cycleSentinel = -999
	cycGot := EvalValue(fn, phiID, cycleSentinel, func(v *Value, rec func(ValueID) int) int {
		cycCalls[v.ID]++
		if v.Kind == ValParam {
			return 10
		}
		if v.Def.Operation == OpConvert {
			return rec(v.Def.Args[0])
		}
		return rec(v.Def.Args[0]) + rec(v.Def.Args[1])
	})
	if cycGot != 10+cycleSentinel {
		t.Fatalf("EvalValue(cycle) = %d, want %d", cycGot, 10+cycleSentinel)
	}
	if cycCalls[phiID] != 1 || cycCalls[convID] != 1 {
		t.Fatalf("EvalValue(cycle) call counts phi=%d conv=%d, want 1 and 1", cycCalls[phiID], cycCalls[convID])
	}

	// Defensive edge cases.
	if EvalValue[int](nil, 1, -1, func(*Value, func(ValueID) int) int { return 1 }) != 0 {
		t.Fatal("EvalValue(nil) != 0")
	}
	if EvalValue[int](fn, NoValue, -1, func(*Value, func(ValueID) int) int { return 1 }) != 0 {
		t.Fatal("EvalValue(NoValue) != 0")
	}
	if EvalValue[int](fn, cur, -1, nil) != 0 {
		t.Fatal("EvalValue(nil step) != 0")
	}
}

func TestOrigins(t *testing.T) {
	u64 := types.Typ[types.Uint64]
	fn := &Func{Name: "Origins", Values: []*Value{nil}}
	addVal := func(v *Value) ValueID {
		id := ValueID(len(fn.Values))
		v.ID, v.Function, v.Type = id, fn, u64
		fn.Values = append(fn.Values, v)
		return id
	}
	addOp := func(op Op, args ...ValueID) ValueID {
		inst := &Inst{Operation: op, Args: args}
		id := addVal(&Value{Kind: ValInstr, Def: inst})
		inst.ID = id
		return id
	}

	p0 := addVal(&Value{Kind: ValParam, Name: "p0"})
	c1 := fn.NewConst(constant.MakeInt64(7), u64)
	alloc := addOp(OpAlloc)

	chg := addOp(OpChangeType, p0)
	convP0 := addOp(OpConvert, chg)
	convC1 := addOp(OpConvert, c1)

	// Phi with PhiEdges plus duplicate path to p0.
	b0, b1, b2 := &Block{Index: 0}, &Block{Index: 1}, &Block{Index: 2}
	phi1Inst := &Inst{
		Operation: OpPhi,
		PhiEdges:  []PhiEdge{{Pred: b0, Value: convP0}, {Pred: b1, Value: convC1}, {Pred: b2, Value: p0}},
	}
	phi1 := addVal(&Value{Kind: ValInstr, Def: phi1Inst})
	phi1Inst.ID = phi1

	// Args-only Phi joining phi1 and alloc.
	phi2 := addOp(OpPhi, phi1, alloc)

	collect := func(root ValueID) []ValueID {
		var ids []ValueID
		for v := range Origins(fn, root) {
			ids = append(ids, v.ID)
		}
		return ids
	}

	want := []ValueID{p0, c1, alloc}
	if got := collect(phi2); !slices.Equal(got, want) {
		t.Fatalf("Origins(phi2) = %v, want %v", got, want)
	}
	// Reusing the same iter.Seq yields identical results.
	seq := Origins(fn, phi2)
	var first, second []ValueID
	for v := range seq {
		first = append(first, v.ID)
	}
	for v := range seq {
		second = append(second, v.ID)
	}
	if !slices.Equal(first, want) || !slices.Equal(second, want) {
		t.Fatalf("reused Origins seq = %v / %v, want %v", first, second, want)
	}

	// Early break stops immediately after the first leaf.
	var broken []ValueID
	for v := range Origins(fn, phi2) {
		broken = append(broken, v.ID)
		break
	}
	if !slices.Equal(broken, []ValueID{p0}) {
		t.Fatalf("early-break Origins = %v, want [%d]", broken, p0)
	}

	// Cycle with a leaf terminates and yields only the leaf.
	cycPhiInst := &Inst{Operation: OpPhi}
	cycPhi := addVal(&Value{Kind: ValInstr, Def: cycPhiInst})
	cycPhiInst.ID = cycPhi
	cycConv := addOp(OpConvert, cycPhi)
	cycPhiInst.PhiEdges = []PhiEdge{{Pred: b0, Value: cycConv}, {Pred: b1, Value: p0}}
	if got := collect(cycPhi); !slices.Equal(got, []ValueID{p0}) {
		t.Fatalf("Origins(cycle+leaf) = %v, want [%d]", got, p0)
	}

	// Pure cycle terminates with zero leaves.
	purePhiInst := &Inst{Operation: OpPhi}
	purePhi := addVal(&Value{Kind: ValInstr, Def: purePhiInst})
	purePhiInst.ID = purePhi
	purePhiInst.Args = []ValueID{addOp(OpChangeType, purePhi)}
	if got := collect(purePhi); len(got) != 0 {
		t.Fatalf("Origins(pure cycle) = %v, want empty", got)
	}

	// Nil / NoValue / out-of-range are safe no-ops.
	for range Origins(nil, 1) {
		t.Fatal("Origins(nil) yielded a value")
	}
	for range Origins(fn, NoValue) {
		t.Fatal("Origins(NoValue) yielded a value")
	}
	for range Origins(fn, ValueID(999)) {
		t.Fatal("Origins(out-of-range) yielded a value")
	}
}

func TestSolveCFG(t *testing.T) {
	t.Run("RPO diamond convergence", func(t *testing.T) {
		// 0 -> {3, 1}, 1 -> 2, 2 -> 3. Even with 3 listed before 1, RPO visits 1 and 2 before 3.
		adj := [][]int{{3, 1}, {2}, {3}, nil}
		steps := make([]int, 4)
		var joinVisits []uint8
		states, err := SolveCFG[uint8](4, func(b int) []int { return adj[b] }, 0, 1,
			func(dst *uint8, src uint8, visits uint8) bool {
				joinVisits = append(joinVisits, visits)
				old := *dst
				*dst |= src
				return *dst != old
			},
			func(b int, in uint8, emit func(int, uint8)) error {
				steps[b]++
				out := in | (1 << uint(b))
				for _, s := range adj[b] {
					emit(s, out)
				}
				return nil
			},
		)
		if err != nil {
			t.Fatalf("SolveCFG failed: %v", err)
		}
		if steps[3] != 1 {
			t.Fatalf("merge block 3 stepped %d times, want 1 in RPO order", steps[3])
		}
		if len(joinVisits) != 1 || joinVisits[0] != 0 {
			t.Fatalf("diamond join visits = %v, want [0]", joinVisits)
		}
		want := []uint8{0b0001, 0b0001, 0b0011, 0b0111}
		if !slices.Equal(states, want) {
			t.Fatalf("states = %04b, want %04b", states, want)
		}
	})

	t.Run("backward liveness", func(t *testing.T) {
		// Forward CFG: 0 -> {1, 2}, 1 -> 3, 2 -> 3. Run backward from 3.
		preds := [][]int{nil, {0}, {0}, {1, 2}}
		states, err := SolveCFG[uint8](4, func(b int) []int { return preds[b] }, 3, 0b1000,
			func(dst *uint8, src uint8, _ uint8) bool {
				old := *dst
				*dst |= src
				return *dst != old
			},
			func(b int, in uint8, emit func(int, uint8)) error {
				out := in | (1 << uint(b))
				for _, p := range preds[b] {
					emit(p, out)
				}
				return nil
			},
		)
		if err != nil {
			t.Fatalf("backward SolveCFG failed: %v", err)
		}
		if states[0] != 0b1110 {
			t.Fatalf("backward entry state = %04b, want 1110", states[0])
		}
	})

	t.Run("loop widening with visit counter", func(t *testing.T) {
		type interval struct{ lo, hi int }
		const inf = 1 << 30
		// 0 -> 1, 1 -> {2, 3}, 2 -> 1.
		adj := [][]int{{1}, {2, 3}, {1}, nil}
		var joinVisits []uint8
		stepCounts := make([]int, 4)
		states, err := SolveCFG(4, func(b int) []int { return adj[b] }, 0, interval{0, 0},
			func(dst *interval, src interval, visits uint8) bool {
				joinVisits = append(joinVisits, visits)
				next := interval{min(dst.lo, src.lo), max(dst.hi, src.hi)}
				if visits >= 3 && next.hi > dst.hi {
					next.hi = inf
				}
				if next == *dst {
					return false
				}
				*dst = next
				return true
			},
			func(b int, in interval, emit func(int, interval)) error {
				stepCounts[b]++
				switch b {
				case 0:
					emit(1, in)
				case 1:
					emit(2, in)
					emit(3, in)
				case 2:
					hi := in.hi
					if hi < inf {
						hi++
					}
					emit(1, interval{in.lo, hi})
				}
				return nil
			},
		)
		if err != nil {
			t.Fatalf("loop SolveCFG failed: %v", err)
		}
		wantHeader := interval{0, inf}
		if states[1] != wantHeader || states[3] != wantHeader {
			t.Fatalf("loop states header=%+v exit=%+v, want %+v", states[1], states[3], wantHeader)
		}
		if stepCounts[1] != 4 {
			t.Fatalf("header stepped %d times, want 4 (3 exact + 1 widened)", stepCounts[1])
		}
		for _, wantV := range []uint8{1, 2, 3} {
			if !slices.Contains(joinVisits, wantV) {
				t.Fatalf("join visits %v missing expected visit count %d", joinVisits, wantV)
			}
		}
	})

	t.Run("visit counter saturates at 255", func(t *testing.T) {
		adj := [][]int{{0}}
		var maxSeen uint8
		var sawWrap bool
		states, err := SolveCFG(1, func(int) []int { return adj[0] }, 0, 0,
			func(dst *int, src int, visits uint8) bool {
				if visits < maxSeen {
					sawWrap = true
				}
				maxSeen = max(maxSeen, visits)
				if src > 265 || src == *dst {
					return false
				}
				*dst = src
				return true
			},
			func(_ int, in int, emit func(int, int)) error {
				emit(0, in+1)
				return nil
			},
		)
		if err != nil {
			t.Fatalf("saturation SolveCFG failed: %v", err)
		}
		if sawWrap || maxSeen != 255 || states[0] != 265 {
			t.Fatalf("saturation got wrap=%v maxSeen=%d state=%d, want false, 255, 265", sawWrap, maxSeen, states[0])
		}
	})

	t.Run("error propagation", func(t *testing.T) {
		wantErr := errors.New("boom")
		adj := [][]int{{1}, {2}, nil}
		visited2 := false
		states, err := SolveCFG(3, func(b int) []int { return adj[b] }, 0, 1, nil,
			func(b int, in int, emit func(int, int)) error {
				if b == 1 {
					return wantErr
				}
				if b == 2 {
					visited2 = true
				}
				for _, s := range adj[b] {
					emit(s, in)
				}
				return nil
			},
		)
		if !errors.Is(err, wantErr) || states != nil || visited2 {
			t.Fatalf("error propagation got states=%v err=%v visited2=%v, want nil, boom, false", states, err, visited2)
		}
	})

	t.Run("edge cases", func(t *testing.T) {
		if st, err := SolveCFG[int](0, nil, 0, 1, nil, nil); st != nil || err != nil {
			t.Fatalf("SolveCFG(0) = (%v, %v), want (nil, nil)", st, err)
		}
		if st, err := SolveCFG[int](2, nil, -1, 1, nil, nil); len(st) != 2 || err != nil {
			t.Fatalf("SolveCFG(bad entry) = (%v, %v), want len 2, nil", st, err)
		}
	})
}

func TestFormattingDetails(t *testing.T) {
	if len(opNames) != int(OpSliceToArrayPointer)+1 {
		t.Fatalf("len(opNames) = %d, want %d", len(opNames), int(OpSliceToArrayPointer)+1)
	}
	seen := make(map[string]Op, len(opNames))
	for op := OpUnknown; op <= OpSliceToArrayPointer; op++ {
		s := op.String()
		if s == "" || strings.HasPrefix(s, "op(") {
			t.Fatalf("Op(%d).String() = %q, want canonical name", op, s)
		}
		if prev, dup := seen[s]; dup {
			t.Fatalf("duplicate op mnemonic %q for %d and %d", s, prev, op)
		}
		seen[s] = op
	}
	if got := Op(250).String(); got != "op(250)" {
		t.Fatalf("Op(250).String() = %q, want op(250)", got)
	}
	if FormatModule(nil) != "<nil module>" || FormatFunc(nil) != "<nil func>" {
		t.Fatal("nil FormatModule/FormatFunc mismatch")
	}
	if (*Block)(nil).String() != "<nil block>" || (*Inst)(nil).String() != "<nil inst>" || (*Value)(nil).String() != "<nil>" {
		t.Fatal("nil String() receiver mismatch")
	}

	fn := &Func{Name: "PhiIf", Values: []*Value{nil}}
	p0 := &Value{ID: 1, Kind: ValParam, Name: "cond", Type: types.Typ[types.Bool], Function: fn}
	fn.Values = append(fn.Values, p0)
	b0, b1 := &Block{Function: fn, Index: 0}, &Block{Function: fn, Index: 1}
	phi := &Inst{
		ID:        2,
		Operation: OpPhi,
		Block:     b1,
		PhiEdges:  []PhiEdge{{Pred: b0, Value: 1}, {Pred: nil, Value: NoValue}},
	}
	br := &Inst{
		Operation: OpIf,
		Args:      []ValueID{1},
		Targets:   []*Block{b1, nil},
		Block:     b0,
	}
	if got := phi.String(); got != "v2 = phi [b0: cond], [<nil>: _]" {
		t.Fatalf("phi.String() = %q", got)
	}
	if got := br.String(); got != "if cond -> b1, <nil>" {
		t.Fatalf("br.String() = %q", got)
	}
	if b0.String() != "b0" {
		t.Fatalf("b0.String() = %q, want b0", b0.String())
	}
}

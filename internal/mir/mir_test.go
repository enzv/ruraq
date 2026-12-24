// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"encoding/json"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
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

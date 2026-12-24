// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/format"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"math/bits"
	"net/netip"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"

	"ruraq.dev/internal/bpf"
	"ruraq.dev/internal/check"
)

func externalFunctionForTest(t *testing.T, packagePath, name string) *ExternalFunc {
	t.Helper()
	pkg, err := importer.Default().Import(packagePath)
	if err != nil {
		t.Fatalf("import %s: %v", packagePath, err)
	}
	object, ok := pkg.Scope().Lookup(name).(*types.Func)
	if !ok {
		t.Fatalf("%s.%s is not a function", packagePath, name)
	}
	signature, ok := object.Type().(*types.Signature)
	if !ok {
		t.Fatalf("%s.%s has no signature", packagePath, name)
	}
	return &ExternalFunc{PkgPath: packagePath, Name: name, Signature: signature, Object: object}
}

func externalMethodForTest(t *testing.T, packagePath, typeName, methodName string) *ExternalFunc {
	t.Helper()
	pkg, err := importer.Default().Import(packagePath)
	if err != nil {
		t.Fatalf("import %s: %v", packagePath, err)
	}
	typeNameObject, ok := pkg.Scope().Lookup(typeName).(*types.TypeName)
	if !ok {
		t.Fatalf("%s.%s is not a type", packagePath, typeName)
	}
	selection := types.NewMethodSet(typeNameObject.Type()).Lookup(pkg, methodName)
	if selection == nil {
		t.Fatalf("%s.%s has no method %s", packagePath, typeName, methodName)
	}
	object, ok := selection.Obj().(*types.Func)
	if !ok {
		t.Fatalf("%s.%s.%s is not a function", packagePath, typeName, methodName)
	}
	signature, ok := object.Type().(*types.Signature)
	if !ok {
		t.Fatalf("%s.%s.%s has no signature", packagePath, typeName, methodName)
	}
	return &ExternalFunc{PkgPath: packagePath, Name: methodName, Signature: signature, Object: object}
}

func TestStandardLibraryResolversUseExternalFunction(t *testing.T) {
	randFn := externalFunctionForTest(t, "math/rand/v2", "IntN")
	if res := resolveCallTarget(randFn, "ruraq.dev", false); res.Contract != exactContractMathRandV2 {
		t.Fatalf("resolveCallTarget(math/rand/v2.IntN) = %+v, want exactContractMathRandV2", res)
	}
	// Pure Go stdlib functions (math/bits, strings, encoding/binary) MUST
	// resolve as ordinary Go bodies rather than compiler contracts.
	bitsFn := externalFunctionForTest(t, "math/bits", "LeadingZeros32")
	if res := resolveCallTarget(bitsFn, "ruraq.dev", true); res.Contract != exactContractNone || res.Kind != callResolveOrdinaryBody {
		t.Fatalf("resolveCallTarget(math/bits.LeadingZeros32) = %+v, want ordinary body", res)
	}
	strFn := externalFunctionForTest(t, "strings", "HasPrefix")
	if res := resolveCallTarget(strFn, "ruraq.dev", true); res.Contract != exactContractNone || res.Kind != callResolveOrdinaryBody {
		t.Fatalf("resolveCallTarget(strings.HasPrefix) = %+v, want ordinary body", res)
	}
}

func TestStandardLibraryResolverIRCoverage(t *testing.T) {
	tests := []struct {
		name     string
		function *ExternalFunc
		resolve  func(*ExternalFunc) bool
	}{
		{
			name:     "random bounded call",
			function: externalFunctionForTest(t, "math/rand/v2", "IntN"),
			resolve: func(function *ExternalFunc) bool {
				name, bounded, signed, ok := bpf.ResolveMathRandV2DetailsIR(function)
				return ok && name == "IntN" && bounded && signed
			},
		},
		{
			name:     "time constructor",
			function: externalFunctionForTest(t, "time", "Now"),
			resolve: func(function *ExternalFunc) bool {
				operation, ok := bpf.ResolveTimeStdlibOperationCodeIR(function)
				return ok && operation == check.TimeStdlibNow
			},
		},
		{
			name:     "time method",
			function: externalMethodForTest(t, "time", "Time", "Sub"),
			resolve: func(function *ExternalFunc) bool {
				operation, ok := bpf.ResolveTimeStdlibOperationCodeIR(function)
				return ok && operation == check.TimeStdlibSub
			},
		},
		{
			name:     "netip constructor",
			function: externalFunctionForTest(t, "net/netip", "MustParsePrefix"),
			resolve: func(function *ExternalFunc) bool {
				operation, ok := bpf.ResolveNetipOperationCodeIR(function)
				return ok && operation == check.NetipOpParse
			},
		},
		{
			name:     "slog call",
			function: externalFunctionForTest(t, "log/slog", "LogAttrs"),
			resolve:  bpf.ResolveSlogLogAttrsIR,
		},
		{
			name:     "slog constructor",
			function: externalFunctionForTest(t, "log/slog", "Group"),
			resolve:  isSlogAttrConstructorIR,
		},
		{
			name:     "fnv constructor",
			function: externalFunctionForTest(t, "hash/fnv", "New64a"),
			resolve: func(function *ExternalFunc) bool {
				return fnvWidthIR(function) == 64
			},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if !test.resolve(test.function) {
				t.Fatalf("resolver rejected %s.%s", test.function.PkgPath, test.function.Name)
			}
		})
	}
}

func TestSlogIRConstantPlanning(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	messageID := function.NewConst(constant.MakeString("packet dropped"), types.Typ[types.String])
	levelID := function.NewConst(constant.MakeInt64(4), types.Typ[types.Int])
	convertedLevelID := ValueID(len(function.Values))
	convertedLevel := &ValueIR{
		ID: convertedLevelID, Kind: ValInstr, Type: types.Typ[types.Int32], Function: function,
	}
	convertedLevel.Def = &InstructionIR{Operation: IROpConvert, Args: []ValueID{levelID}}
	function.Values = append(function.Values, convertedLevel)
	if message, ok := slogConstantStringIR(function.Value(messageID)); !ok || message != "packet dropped" {
		t.Fatalf("slogConstantStringIR() = (%q, %v), want constant message", message, ok)
	}
	if level, ok := slogConstantIntIR(function.Value(convertedLevelID)); !ok || level != 4 {
		t.Fatalf("slogConstantIntIR() = (%d, %v), want 4", level, ok)
	}
	if _, ok := slogConstantStringIR(function.Value(levelID)); ok {
		t.Fatal("slogConstantStringIR accepted a non-string constant")
	}
}

func TestNetipIRConstantPlanning(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/stdlib_netip.go", "StdlibPrefixValid")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				operation, supported := bpf.ResolveNetipOperationCodeIR(instruction.Call.ExternalFunction())
				if !supported || operation != check.NetipOpParse || instruction.Call.ExternalFunction().Name != "MustParsePrefix" {
					continue
				}
				value, err := parseNetipConstantIR(instruction)
				if err != nil {
					t.Fatalf("parseNetipConstantIR(): %v", err)
				}
				prefix, ok := value.(netip.Prefix)
				if !ok || prefix.String() != "2001:db8::/32" {
					t.Fatalf("parsed prefix = %#v, want 2001:db8::/32", value)
				}
				return
			}
		}
	}
	t.Fatal("fixture has no netip.MustParsePrefix call in module IR")
}

func TestSlogPlanningUsesInstructionIR(t *testing.T) {
	for _, test := range []struct {
		entry      string
		wantFields []string
	}{
		{entry: "StdlibSlogScalar", wantFields: []string{"length", "cpu"}},
		{entry: "StdlibSlogGroup", wantFields: []string{"length"}},
		{entry: "StdlibSlogLogAttrs", wantFields: []string{"length"}},
	} {
		t.Run(test.entry, func(t *testing.T) {
			module := buildIRFixtureFrom(t, "testdata/stdlib_bytes.go", test.entry)
			var function *FunctionIR
			var call *InstructionIR
			for _, candidate := range module.Functions {
				for _, block := range candidate.Blocks {
					for _, instruction := range block.Instructions {
						if instruction.Operation != IROpCall || instruction.Call == nil {
							continue
						}
						if _, supported := bpf.ResolveSlogOperationIR(instruction.Call.ExternalFunction()); supported {
							function, call = candidate, instruction
							break
						}
					}
					if call != nil {
						break
					}
				}
				if call != nil {
					break
				}
			}
			if call == nil {
				t.Fatal("fixture has no structured logging call in module IR")
			}
			operation, _ := bpf.ResolveSlogOperationIR(call.Call.ExternalFunction())
			analysis := &functionAnalysis{IrFunction: function, PackagePath: module.SourcePackagePath}
			site, fieldRefs, err := bpf.PlanSlogCallSiteIR(call, operation, analysis)
			if err != nil {
				t.Fatalf("planSlogCallIR(): %v", err)
			}
			if len(site.Fields) != len(test.wantFields) {
				t.Fatalf("planned fields = %+v; want keys %v", site.Fields, test.wantFields)
			}
			for index, key := range test.wantFields {
				if site.Fields[index].Key != key {
					t.Errorf("field %d key = %q, want %q", index, site.Fields[index].Key, key)
				}
				if fieldRefs[index].ValueID == NoValue || fieldRefs[index].Function != function {
					t.Errorf("field %q does not retain a function-local ValueID", key)
				}
			}
		})
	}
}

func TestCompileStdlibSlogBinaryRecord(t *testing.T) {
	object, err := testCompileObject("testdata/stdlib_bytes.go", "StdlibSlogScalar", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile slog object: %v", err)
	}
	sites, err := ParseSlogSites(object)
	if err != nil {
		t.Fatalf("parse slog note: %v", err)
	}
	if len(sites) != 1 {
		t.Fatalf("slog sites = %#v, want one static site", sites)
	}
	site := sites[0]
	if site.Message != "packet dropped" || site.RecordSize <= 16 || len(site.Fields) != 2 {
		t.Fatalf("slog schema = %+v, want message and two fields", site)
	}
	if site.Fields[0].Key != "length" || site.Fields[1].Key != "cpu" {
		t.Fatalf("slog field schema = %+v, want length and cpu", site.Fields)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read slog object: %v", err)
	}
	if ring := spec.Maps[".ruraq.slog"]; ring == nil || ring.Type != ebpf.RingBuf || ring.MaxEntries != 256<<10 {
		t.Fatalf("slog ring map = %+v, want 256 KiB ring buffer", ring)
	}
	if _, exists := spec.Maps[".rodata"]; exists {
		t.Fatalf("slog call-site strings leaked into a BPF string-data map")
	}
	for _, name := range []string{".rodata.slog", ".bss"} {
		if spec.Maps[name] == nil {
			t.Errorf("missing synthesized global data map %q", name)
		}
	}
	program := spec.Programs["StdlibSlogScalar"]
	if program == nil {
		t.Fatalf("slog program is missing")
	}
	wantHelpers := map[asm.BuiltinFunc]bool{
		asm.FnRingbufReserve:    false,
		asm.FnRingbufSubmit:     false,
		asm.FnKtimeGetNs:        false,
		asm.FnGetSmpProcessorId: false,
	}
	for _, instruction := range program.Instructions {
		if instruction.IsBuiltinCall() {
			if _, ok := wantHelpers[asm.BuiltinFunc(instruction.Constant)]; ok {
				wantHelpers[asm.BuiltinFunc(instruction.Constant)] = true
			}
		}
	}
	for helper := range wantHelpers {
		if !wantHelpers[helper] {
			t.Errorf("generated slog program does not call %s; instructions:\n%v", helper, program.Instructions)
		}
	}
}

func TestCompileStdlibSlogGroupsAndLogAttrs(t *testing.T) {
	for _, entry := range []string{"StdlibSlogGroup", "StdlibSlogLogAttrs", "StdlibSlogBackground"} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/stdlib_bytes.go", entry, ebpf.XDP, &Options{License: "GPL"})
			if err != nil {
				t.Fatalf("compile slog object: %v", err)
			}
			sites, err := ParseSlogSites(object)
			if err != nil || len(sites) != 1 {
				t.Fatalf("slog sites = %#v, error %v", sites, err)
			}
			fields := sites[0].Fields
			if len(fields) != 1 || fields[0].Key != "length" {
				t.Fatalf("slog fields = %+v, want one length field", fields)
			}
			if entry == "StdlibSlogGroup" && (len(fields[0].GroupPath) != 1 || fields[0].GroupPath[0] != "network") {
				t.Fatalf("group path = %v, want [network]", fields[0].GroupPath)
			}
			if (entry == "StdlibSlogLogAttrs" || entry == "StdlibSlogBackground") && sites[0].Level != 0 {
				t.Fatalf("LogAttrs level = %d, want Info (0)", sites[0].Level)
			}
		})
	}
}

func TestCompileStdlibSlogAttributeKinds(t *testing.T) {
	object, err := testCompileObject("testdata/stdlib_bytes.go", "StdlibSlogAllAttributeKinds", ebpf.TracePoint, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile slog attribute kinds: %v", err)
	}
	sites, err := ParseSlogSites(object)
	if err != nil || len(sites) != 1 {
		t.Fatalf("slog sites = %#v, error %v", sites, err)
	}
	want := []string{"bool", "int64", "int64", "uint64", "string", "duration", "comm"}
	fields := sites[0].Fields
	if len(fields) != len(want) {
		t.Fatalf("slog fields = %+v, want kinds %v", fields, want)
	}
	for i, kind := range want {
		if fields[i].Kind != kind {
			t.Errorf("slog field %q kind = %q, want %q", fields[i].Key, fields[i].Kind, kind)
		}
	}
}

func TestCompileStdlibWithoutSlogHasNoLoggingResources(t *testing.T) {
	object, err := testCompileObject("testdata/stdlib_math.go", "StdlibBitsLeadingZeros32", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile non-slog object: %v", err)
	}
	sites, err := ParseSlogSites(object)
	if err != nil {
		t.Fatalf("parse slog sites: %v", err)
	}
	if len(sites) != 0 {
		t.Fatalf("non-slog object has slog schemas: %+v", sites)
	}
	elfFile, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse non-slog ELF: %v", err)
	}
	defer func() { _ = elfFile.Close() }()
	for _, sec := range elfFile.Sections {
		if sec.Type == elf.SHT_NOTE {
			t.Errorf("non-slog object unexpectedly contains SHT_NOTE section %q", sec.Name)
		}
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read non-slog object: %v", err)
	}
	for _, name := range []string{".ruraq.slog", ".rodata.slog", ".bss"} {
		if _, exists := spec.Maps[name]; exists && name != ".bss" {
			t.Errorf("non-slog object unexpectedly has map %q", name)
		}
	}
	for _, name := range []string{"ruraq_slog_level", "ruraq_slog_dropped"} {
		if spec.Variables[name] != nil {
			t.Errorf("non-slog object unexpectedly has variable %q", name)
		}
	}
}

func TestCompileStdlibSlogRejectsUnsupportedContracts(t *testing.T) {
	tests := []struct {
		entry string
		kind  ebpf.ProgramType
		want  string
	}{
		{"StdlibSlogDynamicMessage", ebpf.TracePoint, "message must be a compile-time string constant"},
		{"StdlibSlogDynamicKey", ebpf.TracePoint, "attribute keys must be compile-time string constants"},
		{"StdlibSlogUnbalanced", ebpf.XDP, "key-value arguments must be balanced"},
		{"StdlibSlogBadContext", ebpf.XDP, "context must be nil or context.Background()"},
		{"StdlibSlogBadLevel", ebpf.XDP, "level must be a compile-time int32 constant"},
		{"StdlibSlogBadValue", ebpf.XDP, "unsupported type"},
		{"StdlibSlogBadLogger", ebpf.XDP, "log/slog.New requires Go runtime semantics"},
		{"StdlibSlogBadSetDefault", ebpf.XDP, "log/slog.SetDefault requires Go runtime semantics"},
		{"StdlibSlogBadFormattedPrint", ebpf.XDP, "fmt.Printf requires Go runtime semantics"},
		{"StdlibSlogOversized", ebpf.XDP, "maximum is 4096 bytes"},
		{"StdlibSlogUnderSpinLock", ebpf.XDP, "calls are not allowed while a BPF spin lock is held"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			_, err := testCompileObject("testdata/stdlib_bytes.go", test.entry, test.kind, &Options{License: "GPL"})
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("compile error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestCompileStdlibBinaryEndianAccess(t *testing.T) {
	for _, entry := range []string{"StdlibBinaryRead", "StdlibBinaryWrite"} {
		t.Run(entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/stdlib_encoding.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestStdlibBinaryEndianHostReferences(t *testing.T) {
	input := []byte{0xa5, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0}
	tests := []struct {
		name  string
		order binary.ByteOrder
		width int
		want  uint64
	}{
		{name: "little-endian uint16 read", order: binary.LittleEndian, width: 2, want: 0x3412},
		{name: "big-endian uint16 read", order: binary.BigEndian, width: 2, want: 0x1234},
		{name: "little-endian uint32 read", order: binary.LittleEndian, width: 4, want: 0x78563412},
		{name: "big-endian uint32 read", order: binary.BigEndian, width: 4, want: 0x12345678},
		{name: "little-endian uint64 read", order: binary.LittleEndian, width: 8, want: 0xf0debc9a78563412},
		{name: "big-endian uint64 read", order: binary.BigEndian, width: 8, want: 0x123456789abcdef0},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			var got uint64
			switch test.width {
			case 2:
				got = uint64(test.order.Uint16(input[1:]))
			case 4:
				got = uint64(test.order.Uint32(input[1:]))
			case 8:
				got = test.order.Uint64(input[1:])
			}
			if got != test.want {
				t.Fatalf("host result = %#016x, want %#016x", got, test.want)
			}
		})
	}
	for _, test := range []struct {
		name  string
		order binary.ByteOrder
		width int
		want  uint64
	}{
		{name: "little-endian uint16 write", order: binary.LittleEndian, width: 2, want: 0xefcd000000000000},
		{name: "big-endian uint16 write", order: binary.BigEndian, width: 2, want: 0xcdef000000000000},
		{name: "little-endian uint32 write", order: binary.LittleEndian, width: 4, want: 0xefcdab8900000000},
		{name: "big-endian uint32 write", order: binary.BigEndian, width: 4, want: 0x89abcdef00000000},
		{name: "little-endian uint64 write", order: binary.LittleEndian, width: 8, want: 0xefcdab8967452301},
		{name: "big-endian uint64 write", order: binary.BigEndian, width: 8, want: 0x0123456789abcdef},
	} {
		t.Run(test.name, func(t *testing.T) {
			backing := [9]byte{}
			switch test.width {
			case 2:
				test.order.PutUint16(backing[1:], 0xcdef)
			case 4:
				test.order.PutUint32(backing[1:], 0x89abcdef)
			case 8:
				test.order.PutUint64(backing[1:], 0x0123456789abcdef)
			}
			got := uint64(backing[1])<<56 | uint64(backing[2])<<48 | uint64(backing[3])<<40 | uint64(backing[4])<<32 |
				uint64(backing[5])<<24 | uint64(backing[6])<<16 | uint64(backing[7])<<8 | uint64(backing[8])
			if got != test.want {
				t.Fatalf("host bytes encode as %#016x, want %#016x", got, test.want)
			}
		})
	}
}

func TestCompileStdlibBinaryRejectsUnsupportedAndUnprovedCases(t *testing.T) {
	if prog, err := compileTestProgram(t, "testdata/stdlib_encoding.go", "StdlibBinaryAppendOutsideSubset", ebpf.XDP); err != nil || prog == nil || len(prog.Instructions) == 0 {
		t.Fatalf("compile StdlibBinaryAppendOutsideSubset = (%v, %v), want compiled XDP program via provenance inlining", prog, err)
	}
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "StdlibBinaryShortBufferRejected", want: "slice index is not proven below its runtime length"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			_, err := compileTestProgram(t, "testdata/stdlib_encoding.go", test.entry, ebpf.XDP)
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("compile error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestCompileStdlibByteSliceComparisons(t *testing.T) {
	for _, entry := range []string{
		"StdlibBytesEqual",
		"StdlibBytesCompare",
		"StdlibBytesNilEmpty",
	} {
		t.Run(entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/stdlib_bytes.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileStdlibBoundedStrings(t *testing.T) {
	for _, test := range []struct {
		entry string
		kind  ebpf.ProgramType
	}{
		{entry: "StdlibStringsBounded", kind: ebpf.XDP},
		{entry: "StdlibStringsComm", kind: ebpf.TracePoint},
		{entry: "StdlibStringsCutPrefix", kind: ebpf.XDP},
		{entry: "StdlibStringsCutSuffix", kind: ebpf.XDP},
	} {
		t.Run(test.entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/stdlib_bytes.go", test.entry, test.kind)
			if err != nil {
				t.Fatalf("compile %s: %v", test.entry, err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty program", program)
			}
		})
	}
}

func TestStdlibByteSliceComparisonHostReferences(t *testing.T) {
	left := []byte{'a', 0, 0x7f, 0x80, 0xff}
	right := []byte{0, 0x7f, 0x80, 0xff}
	unequal := append([]byte(nil), right...)
	unequal[2]++
	var nilBytes []byte
	tests := []struct {
		name string
		got  int
		want int
	}{
		{name: "equal with NUL and high bytes", got: boolInt(bytes.Equal(left[1:], right)), want: 1},
		{name: "different interior byte", got: boolInt(bytes.Equal(left[1:], unequal)), want: 0},
		{name: "equal lengths", got: bytes.Compare(left[1:], right), want: 0},
		{name: "first differing byte less", got: bytes.Compare([]byte{0x7f, 0xff}, []byte{0x80, 0}), want: -1},
		{name: "first differing byte greater", got: bytes.Compare([]byte{0x80, 0}, []byte{0x7f, 0xff}), want: 1},
		{name: "left prefix", got: bytes.Compare([]byte{'a', 0}, []byte{'a', 0, 1}), want: -1},
		{name: "right prefix", got: bytes.Compare([]byte{'a', 0, 1}, []byte{'a', 0}), want: 1},
		{name: "nil equals empty", got: boolInt(bytes.Equal(nilBytes, []byte{})), want: 1},
		{name: "nil compares equal to empty", got: bytes.Compare(nilBytes, []byte{}), want: 0},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if test.got != test.want {
				t.Fatalf("host result = %d, want literal %d", test.got, test.want)
			}
		})
	}
}

func TestCompileStdlibBytesRejectsOtherOperations(t *testing.T) {
	_, err := compileTestProgram(t, "testdata/stdlib_bytes.go", "StdlibBytesUppercaseOutsideSubset", ebpf.XDP)
	if err == nil {
		t.Fatalf("compile unsupported bytes operation succeeded, want error")
	}
}

func boolInt(value bool) int {
	if value {
		return 1
	}
	return 0
}

func TestCompileMathBitsComputationalSubset(t *testing.T) {
	for _, entry := range []string{
		"StdlibBitsLeadingZeros32",
		"StdlibBitsTrailingZeros64",
		"StdlibBitsLen16",
		"StdlibBitsOnesCount32",
		"StdlibBitsRotateLeft8",
		"StdlibBitsReverse16",
		"StdlibBitsReverseBytes32",
	} {
		t.Run(entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/stdlib_math.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("compiled program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestMathBitsHostReferenceLiterals(t *testing.T) {
	tests := []struct {
		name string
		got  uint64
		want uint64
	}{
		{name: "leading zeros", got: uint64(bits.LeadingZeros32(0x00102000)), want: 11},
		{name: "leading zeros zero", got: uint64(bits.LeadingZeros32(0)), want: 32},
		{name: "leading zeros high bit", got: uint64(bits.LeadingZeros32(0x80000000)), want: 0},
		{name: "trailing zeros", got: uint64(bits.TrailingZeros64(0x00102000)), want: 13},
		{name: "trailing zeros zero", got: uint64(bits.TrailingZeros64(0)), want: 64},
		{name: "trailing zeros one", got: uint64(bits.TrailingZeros64(1)), want: 0},
		{name: "bit length", got: uint64(bits.Len16(0x0401)), want: 11},
		{name: "bit length zero", got: uint64(bits.Len16(0)), want: 0},
		{name: "bit length full", got: uint64(bits.Len16(0xffff)), want: 16},
		{name: "population count", got: uint64(bits.OnesCount32(0xf0f00f0f)), want: 16},
		{name: "population count zero", got: uint64(bits.OnesCount32(0)), want: 0},
		{name: "population count full", got: uint64(bits.OnesCount32(0xffffffff)), want: 32},
		{name: "rotate left negative", got: uint64(bits.RotateLeft8(0x96, -3)), want: 0xd2},
		{name: "rotate left positive", got: uint64(bits.RotateLeft8(0x96, 3)), want: 0xb4},
		{name: "rotate left width", got: uint64(bits.RotateLeft8(0x96, 8)), want: 0x96},
		{name: "rotate left wrapped", got: uint64(bits.RotateLeft8(0x96, 11)), want: 0xb4},
		{name: "reverse bits", got: uint64(bits.Reverse16(0x1234)), want: 0x2c48},
		{name: "reverse bits zero", got: uint64(bits.Reverse16(0)), want: 0},
		{name: "reverse bits one", got: uint64(bits.Reverse16(1)), want: 0x8000},
		{name: "reverse bytes", got: uint64(bits.ReverseBytes32(0x12345678)), want: 0x78563412},
		{name: "reverse bytes zero", got: uint64(bits.ReverseBytes32(0)), want: 0},
	}
	for _, test := range tests {
		if test.got != test.want {
			t.Errorf("%s = %#x, want %#x", test.name, test.got, test.want)
		}
	}
}

func TestCompileMathBitsAdd32ViaOrdinaryBody(t *testing.T) {
	program, err := compileTestProgram(t, "testdata/stdlib_math.go", "StdlibBitsAddOutsideSubset", ebpf.XDP)
	if err != nil {
		t.Fatalf("compile math/bits.Add32 via ordinary Go body: %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatal("expected non-empty compiled program for math/bits.Add32")
	}
}

func TestStdlibPrefix(t *testing.T) {
	for _, tc := range []struct {
		entry, want string
		kind        ebpf.ProgramType
	}{{"StdlibPrefixValid", "", ebpf.XDP}, {"StdlibPrefixInvalid", "ParsePrefix", ebpf.TracePoint}, {"StdlibPrefixDynamic", "constant string", ebpf.TracePoint}} {
		_, err := testCompileFile("testdata/stdlib_netip.go", tc.entry, tc.kind)
		if err == nil && tc.want != "" || err != nil && (tc.want == "" || !strings.Contains(err.Error(), tc.want)) {
			t.Errorf("%s = %v, want %q", tc.entry, err, tc.want)
		}
	}
}

func TestStdlibBoundedSequences(t *testing.T) {
	for _, entry := range []string{"StdlibSequencesBytes", "StdlibSequencesSlices"} {
		if _, err := testCompileCollection("testdata/stdlib_bytes.go", entry, ebpf.XDP); err != nil {
			t.Errorf("%s: %v", entry, err)
		}
	}
}

func TestStdlibFNV(t *testing.T) {
	for _, tc := range []struct {
		entry string
		kind  ebpf.ProgramType
	}{{"StdlibFNVValid", ebpf.XDP}, {"StdlibFNVEscape", ebpf.TracePoint}, {"StdlibFNVReturn", ebpf.TracePoint}, {"StdlibFNVUnbounded", ebpf.XDP}} {
		_, err := testCompileCollection("testdata/stdlib_crypto.go", tc.entry, tc.kind)
		if (err == nil) != (tc.entry == "StdlibFNVValid") {
			t.Errorf("%s: %v", tc.entry, err)
		}
	}
}

func TestStdlibStringsRejectsUnboundedArguments(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	prefixID := function.NewConst(constant.MakeString("prefix"), types.Typ[types.String])
	parameterID := ValueID(len(function.Values))
	function.Values = append(function.Values, &ValueIR{
		ID: parameterID, Kind: ValParam, Name: "dynamic", Type: types.Typ[types.String], Function: function,
	})
	block := &BlockIR{Function: function}
	function.Blocks = []*BlockIR{block}
	call := &InstructionIR{
		Operation: IROpCall,
		Type:      types.Typ[types.Bool],
		Block:     block,
		Call: &CallCommonIR{
			StaticExt: externalFunctionForTest(t, "strings", "HasPrefix"),
			Args:      []ValueID{prefixID, parameterID},
		},
	}
	block.Instructions = []*InstructionIR{call}
	err := validateStringSequenceCallIR(call, &functionAnalysis{IrFunction: function})
	if err == nil || !strings.Contains(err.Error(), "strings.HasPrefix argument 2 has no fixed, live string bound") {
		t.Fatalf("validateStringSequenceCallIR() = %v, want an unbounded-argument error", err)
	}
}

// ClassifyStdlibAuditError maps a structured compiler diagnostic to its closed
// (stdlib.outcome, stdlib.reason) pair without ad-hoc regexes.
func ClassifyStdlibAuditError(err error) (outcome, reason string) {
	if err == nil {
		return "verified", ""
	}
	var diag *diagnosticError
	code, msg := "", err.Error()
	if errors.As(err, &diag) && diag != nil {
		code = diag.Code
		msg = diag.Message
	}
	lower := strings.ToLower(msg)
	switch code {
	case "runtime-semantics":
		switch {
		case strings.Contains(lower, "heap"):
			return "out_of_scope", "heap"
		case strings.Contains(lower, "reflect"):
			return "out_of_scope", "reflect"
		case strings.Contains(lower, "goroutine") || strings.Contains(lower, "channel") || strings.Contains(lower, "concurren"):
			return "out_of_scope", "concurrency"
		case strings.Contains(lower, "syscall"):
			return "out_of_scope", "syscall"
		default:
			return "out_of_scope", "runtime"
		}
	case "target-unsupported":
		switch {
		case strings.Contains(lower, "syscall"):
			return "out_of_scope", "syscall"
		case strings.Contains(lower, "assembly") || strings.Contains(lower, "bodyless") || strings.Contains(lower, "unavailable"):
			return "out_of_scope", "assembly"
		default:
			return "out_of_scope", "runtime"
		}
	case "safety-unproven":
		switch {
		case strings.Contains(lower, "pull iterators require go runtime"):
			return "out_of_scope", "runtime"
		case strings.Contains(lower, "syscall.") || strings.Contains(lower, "os.readlink") ||
			strings.Contains(lower, "os.executable") || strings.Contains(lower, "os.istimeout") ||
			strings.Contains(lower, "net.lookup") || strings.Contains(lower, "crypto/rand."):
			return "out_of_scope", "syscall"
		case strings.Contains(lower, "sync.doslow") || strings.Contains(lower, "runtime.") ||
			strings.Contains(lower, "testing.") || strings.Contains(lower, "mime.typebyextension"):
			return "out_of_scope", "runtime"
		case strings.Contains(lower, "loop"):
			return "compiler_gap", "loop_bound"
		case strings.Contains(lower, "bound") || strings.Contains(lower, "range") || strings.Contains(lower, "length"):
			return "compiler_gap", "bounds_proof"
		default:
			return "compiler_gap", "other"
		}
	case "compiler-unsupported":
		switch {
		case strings.Contains(lower, "pull iterators require go runtime"):
			return "out_of_scope", "runtime"
		case strings.Contains(lower, "simd"):
			return "out_of_scope", "assembly"
		case strings.Contains(lower, "source body") && strings.Contains(lower, "unavailable"):
			if strings.Contains(lower, "syscall") {
				return "out_of_scope", "syscall"
			}
			if strings.Contains(lower, "runtime") {
				return "out_of_scope", "runtime"
			}
			return "out_of_scope", "assembly"
		case strings.Contains(lower, "syscall.") || strings.Contains(lower, "os."):
			return "out_of_scope", "syscall"
		case strings.Contains(lower, "rodata") || strings.Contains(lower, "global") || strings.Contains(lower, "ordinary package variable"):
			return "compiler_gap", "rodata"
		case strings.Contains(lower, "generic") || strings.Contains(lower, "type param"):
			return "compiler_gap", "generics"
		case strings.Contains(lower, "layout") || strings.Contains(lower, "size") || strings.Contains(lower, "align") || strings.Contains(lower, "stack frame"):
			return "compiler_gap", "type_layout"
		case strings.Contains(lower, "statement"):
			return "compiler_gap", "unsupported_stmt"
		case strings.Contains(lower, "expression") || strings.Contains(lower, "conversion") || strings.Contains(lower, "operator") || strings.Contains(lower, "pointer"):
			return "compiler_gap", "unsupported_expr"
		default:
			return "compiler_gap", "other"
		}
	default:
		switch {
		case strings.Contains(lower, "source body") && strings.Contains(lower, "unavailable"):
			if strings.Contains(lower, "syscall") {
				return "out_of_scope", "syscall"
			}
			if strings.Contains(lower, "runtime") {
				return "out_of_scope", "runtime"
			}
			return "out_of_scope", "assembly"
		case strings.Contains(lower, "heap allocation"):
			return "out_of_scope", "heap"
		case strings.Contains(lower, "reflect"):
			return "out_of_scope", "reflect"
		case strings.Contains(lower, "os.openfile") || strings.Contains(lower, "os.getenv") ||
			strings.Contains(lower, "os.lstat") || strings.Contains(lower, "syscall.environ") ||
			strings.Contains(lower, "internal/syscall"):
			return "out_of_scope", "syscall"
		case strings.Contains(lower, "net.systemconf") || strings.Contains(lower, "crypto/rand.reader") ||
			strings.Contains(lower, "internal/poll"):
			return "out_of_scope", "runtime"
		case strings.Contains(lower, "resource plan abi"):
			return "compiler_gap", "type_layout"
		case strings.Contains(lower, "goroutine") || strings.Contains(lower, "channel"):
			return "out_of_scope", "concurrency"
		case strings.Contains(lower, "is not supported by the selected ebpf") || strings.Contains(lower, "requires a task context"):
			return "out_of_scope", "runtime"
		case strings.Contains(lower, "ordinary package variable") || strings.Contains(lower, "global storage") || strings.Contains(lower, "rodata"):
			return "compiler_gap", "rodata"
		case strings.Contains(lower, "cannot prove loop") || strings.Contains(lower, "loop bound") || strings.Contains(lower, "loop termination"):
			return "compiler_gap", "loop_bound"
		case strings.Contains(lower, "bound") || strings.Contains(lower, "range") || strings.Contains(lower, "length") || strings.Contains(lower, "slice"):
			return "compiler_gap", "bounds_proof"
		case strings.Contains(lower, "generic") || strings.Contains(lower, "type param"):
			return "compiler_gap", "generics"
		case strings.Contains(lower, "layout") || strings.Contains(lower, "size") || strings.Contains(lower, "align") || strings.Contains(lower, "stack frame"):
			return "compiler_gap", "type_layout"
		case strings.Contains(lower, "statement"):
			return "compiler_gap", "unsupported_stmt"
		case strings.Contains(lower, "expression") || strings.Contains(lower, "conversion") || strings.Contains(lower, "operator") || strings.Contains(lower, "pointer"):
			return "compiler_gap", "unsupported_expr"
		default:
			return "compiler_gap", "other"
		}
	}
}

func collectInterfaceTerms(iface *types.Interface, out *[]*types.Term) bool {
	if iface == nil || iface.NumMethods() > 0 {
		return false
	}
	for i := range iface.NumEmbeddeds() {
		emb := types.Unalias(iface.EmbeddedType(i))
		switch e := emb.(type) {
		case *types.Union:
			for j := range e.Len() {
				*out = append(*out, e.Term(j))
			}
		case *types.Interface:
			if !collectInterfaceTerms(e, out) {
				return false
			}
		default:
			*out = append(*out, types.NewTerm(false, e))
		}
	}
	return true
}

func resolveTypeParamArgs(sig *types.Signature) (map[*types.TypeParam]types.Type, []types.Type, bool) {
	tparams := sig.TypeParams()
	n := tparams.Len()
	if n == 0 {
		return nil, nil, true
	}
	resolved := make(map[*types.TypeParam]types.Type, n)
	for range n + 1 {
		progressed := false
		for i := range n {
			tp := tparams.At(i)
			if _, ok := resolved[tp]; ok {
				continue
			}
			iface, ok := tp.Constraint().Underlying().(*types.Interface)
			if !ok || iface.NumMethods() > 0 {
				return nil, nil, false
			}
			if iface.NumEmbeddeds() == 0 {
				resolved[tp] = types.Typ[types.Uint32]
				progressed = true
				continue
			}
			var terms []*types.Term
			if !collectInterfaceTerms(iface, &terms) || len(terms) == 0 {
				return nil, nil, false
			}
			var chosen types.Type
			waiting := false
			for _, term := range terms {
				tt := types.Unalias(term.Type())
				switch u := tt.(type) {
				case *types.Basic:
					if u.Info()&types.IsInteger != 0 {
						if u.Kind() == types.Uint32 {
							chosen = types.Typ[types.Uint32]
						} else if chosen == nil {
							chosen = u
						}
					} else if u.Info()&types.IsString != 0 && chosen == nil {
						chosen = types.Typ[types.String]
					}
				case *types.Slice:
					elem := types.Unalias(u.Elem())
					if etp, isTP := elem.(*types.TypeParam); isTP {
						if concrete, ready := resolved[etp]; ready {
							if chosen == nil {
								chosen = types.NewSlice(concrete)
							}
						} else {
							waiting = true
						}
					} else if isEBpfCompatibleType(elem, resolved, 0) {
						if chosen == nil {
							chosen = types.NewSlice(elem)
						}
					}
				}
			}
			if chosen != nil {
				resolved[tp] = chosen
				progressed = true
			} else if !waiting {
				return nil, nil, false
			}
		}
		if len(resolved) == n {
			break
		}
		if !progressed {
			return nil, nil, false
		}
	}
	if len(resolved) != n {
		return nil, nil, false
	}
	ordered := make([]types.Type, n)
	for i := range n {
		ordered[i] = resolved[tparams.At(i)]
	}
	return resolved, ordered, true
}

func substituteTypeParam(typ types.Type, resolved map[*types.TypeParam]types.Type) types.Type {
	if typ == nil || len(resolved) == 0 {
		return typ
	}
	switch t := types.Unalias(typ).(type) {
	case *types.TypeParam:
		if concrete, ok := resolved[t]; ok {
			return concrete
		}
		return t
	case *types.Slice:
		return types.NewSlice(substituteTypeParam(t.Elem(), resolved))
	case *types.Array:
		return types.NewArray(substituteTypeParam(t.Elem(), resolved), t.Len())
	default:
		return typ
	}
}

func isEBpfCompatibleType(typ types.Type, resolved map[*types.TypeParam]types.Type, depth int) bool {
	if typ == nil || depth > 4 {
		return false
	}
	typ = substituteTypeParam(typ, resolved)
	switch t := types.Unalias(typ).(type) {
	case *types.Basic:
		info := t.Info()
		return info&(types.IsBoolean|types.IsInteger|types.IsString) != 0
	case *types.Array:
		return isEBpfCompatibleType(t.Elem(), resolved, depth+1)
	case *types.Slice:
		return isEBpfCompatibleType(t.Elem(), resolved, depth+1)
	case *types.Struct:
		for i := range t.NumFields() {
			if !isEBpfCompatibleType(t.Field(i).Type(), resolved, depth+1) {
				return false
			}
		}
		return true
	case *types.Named:
		if t.Obj() != nil && t.Obj().Pkg() == nil && t.Obj().Name() == "error" {
			return true
		}
		return isEBpfCompatibleType(t.Underlying(), resolved, depth+1)
	default:
		return false
	}
}

func isEBpfCompatibleCallback(sig *types.Signature, resolved map[*types.TypeParam]types.Type) bool {
	if sig == nil || sig.Recv() != nil || sig.Variadic() {
		return false
	}
	if sig.Params().Len() < 1 || sig.Params().Len() > 2 || sig.Results().Len() != 1 {
		return false
	}
	for i := range sig.Params().Len() {
		pt := substituteTypeParam(sig.Params().At(i).Type(), resolved)
		b, ok := types.Unalias(pt.Underlying()).(*types.Basic)
		if !ok || b.Info()&(types.IsBoolean|types.IsInteger|types.IsString) == 0 {
			return false
		}
	}
	rt := substituteTypeParam(sig.Results().At(0).Type(), resolved)
	rb, ok := types.Unalias(rt.Underlying()).(*types.Basic)
	if !ok || rb.Info()&(types.IsBoolean|types.IsInteger) == 0 {
		return false
	}
	if rb.Info()&types.IsBoolean != 0 {
		return true
	}
	if rb.Kind() == types.Int && sig.Params().Len() == 2 {
		return types.Identical(
			substituteTypeParam(sig.Params().At(0).Type(), resolved),
			substituteTypeParam(sig.Params().At(1).Type(), resolved),
		)
	}
	if sig.Params().Len() == 1 {
		return types.Identical(rt, substituteTypeParam(sig.Params().At(0).Type(), resolved))
	}
	return false
}

func isEBpfCompatibleParamType(typ types.Type, resolved map[*types.TypeParam]types.Type) bool {
	if isEBpfCompatibleType(typ, resolved, 0) {
		return true
	}
	typ = substituteTypeParam(typ, resolved)
	switch t := types.Unalias(typ).(type) {
	case *types.Pointer:
		return isEBpfCompatibleType(t.Elem(), resolved, 1)
	case *types.Signature:
		return isEBpfCompatibleCallback(t, resolved)
	}
	return false
}

func isEBpfCompatibleResultType(typ types.Type, resolved map[*types.TypeParam]types.Type) bool {
	if isEBpfCompatibleType(typ, resolved, 0) {
		return true
	}
	typ = substituteTypeParam(typ, resolved)
	if named, ok := types.Unalias(typ).(*types.Named); ok && named.Obj() != nil && named.Obj().Exported() {
		if _, isStruct := named.Underlying().(*types.Struct); isStruct {
			return true
		}
	}
	return false
}

// ClassifyStdlibSignature reports whether a standard library function signature
// belongs to the eBPF-compatible scalar/slice/struct/pointer/callback subset.
func ClassifyStdlibSignature(sig *types.Signature) bool {
	if sig == nil || sig.Recv() != nil {
		return false
	}
	resolved, _, ok := resolveTypeParamArgs(sig)
	if !ok {
		return false
	}
	for i := range sig.Params().Len() {
		if !isEBpfCompatibleParamType(sig.Params().At(i).Type(), resolved) {
			return false
		}
	}
	for i := range sig.Results().Len() {
		if !isEBpfCompatibleResultType(sig.Results().At(i).Type(), resolved) {
			return false
		}
	}
	return true
}

type probeASTBuilder struct {
	pkgPath    string
	resolved   map[*types.TypeParam]types.Type
	imports    map[string]string
	needBinary bool
	off        int
	varSeq     int
	globals    []ast.Decl
	stmts      []ast.Stmt
}

func (p *probeASTBuilder) importAlias(path string) string {
	if alias, ok := p.imports[path]; ok {
		return alias
	}
	alias := "dep" + strconv.Itoa(len(p.imports))
	p.imports[path] = alias
	return alias
}

func (p *probeASTBuilder) nextVar(prefix string) string {
	p.varSeq++
	return prefix + strconv.Itoa(p.varSeq)
}

func (p *probeASTBuilder) nextOff(size int) int {
	if p.off+size > 64 {
		p.off %= 56
	}
	o := p.off
	p.off = (p.off + size) % 56
	return o
}

func (p *probeASTBuilder) typeExpr(typ types.Type) (ast.Expr, bool) {
	typ = substituteTypeParam(typ, p.resolved)
	switch t := types.Unalias(typ).(type) {
	case *types.Basic:
		if t.Info()&(types.IsBoolean|types.IsInteger|types.IsString) == 0 {
			return nil, false
		}
		return ast.NewIdent(t.Name()), true
	case *types.Slice:
		elem, ok := p.typeExpr(t.Elem())
		if !ok {
			return nil, false
		}
		return &ast.ArrayType{Elt: elem}, true
	case *types.Array:
		if t.Len() < 0 || t.Len() > 256 {
			return nil, false
		}
		elem, ok := p.typeExpr(t.Elem())
		if !ok {
			return nil, false
		}
		return &ast.ArrayType{
			Len: &ast.BasicLit{Kind: token.INT, Value: strconv.FormatInt(t.Len(), 10)},
			Elt: elem,
		}, true
	case *types.Named:
		obj := t.Obj()
		if obj == nil {
			return nil, false
		}
		if obj.Pkg() == nil {
			return ast.NewIdent(obj.Name()), true
		}
		if !obj.Exported() {
			return nil, false
		}
		alias := p.importAlias(obj.Pkg().Path())
		var base ast.Expr = &ast.SelectorExpr{X: ast.NewIdent(alias), Sel: ast.NewIdent(obj.Name())}
		if targs := t.TypeArgs(); targs != nil && targs.Len() > 0 {
			args := make([]ast.Expr, targs.Len())
			for i := range targs.Len() {
				ae, ok := p.typeExpr(targs.At(i))
				if !ok {
					return nil, false
				}
				args[i] = ae
			}
			if len(args) == 1 {
				base = &ast.IndexExpr{X: base, Index: args[0]}
			} else {
				base = &ast.IndexListExpr{X: base, Indices: args}
			}
		}
		return base, true
	default:
		return nil, false
	}
}

func (p *probeASTBuilder) pktSliceExpr(off, width int) ast.Expr {
	return &ast.SliceExpr{
		X:    ast.NewIdent("pkt"),
		Low:  &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off)},
		High: &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off + width)},
	}
}

func (p *probeASTBuilder) binaryReadExpr(method string, width int) ast.Expr {
	p.needBinary = true
	off := p.nextOff(width)
	return &ast.CallExpr{
		Fun: &ast.SelectorExpr{
			X:   &ast.SelectorExpr{X: ast.NewIdent("binary"), Sel: ast.NewIdent("LittleEndian")},
			Sel: ast.NewIdent(method),
		},
		Args: []ast.Expr{p.pktSliceExpr(off, width)},
	}
}

func (p *probeASTBuilder) synthBasicExpr(b *types.Basic) (ast.Expr, bool) {
	switch b.Kind() {
	case types.Bool:
		off := p.nextOff(1)
		return &ast.BinaryExpr{
			X:  &ast.IndexExpr{X: ast.NewIdent("pkt"), Index: &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off)}},
			Op: token.NEQ,
			Y:  &ast.BasicLit{Kind: token.INT, Value: "0"},
		}, true
	case types.Uint8:
		off := p.nextOff(1)
		return &ast.IndexExpr{X: ast.NewIdent("pkt"), Index: &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off)}}, true
	case types.Int8:
		off := p.nextOff(1)
		return &ast.CallExpr{
			Fun:  ast.NewIdent("int8"),
			Args: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent("pkt"), Index: &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off)}}},
		}, true
	case types.Uint16:
		return p.binaryReadExpr("Uint16", 2), true
	case types.Int16:
		return &ast.CallExpr{Fun: ast.NewIdent("int16"), Args: []ast.Expr{p.binaryReadExpr("Uint16", 2)}}, true
	case types.Uint32:
		return p.binaryReadExpr("Uint32", 4), true
	case types.Int32, types.Uint, types.Int:
		return &ast.CallExpr{Fun: ast.NewIdent(b.Name()), Args: []ast.Expr{p.binaryReadExpr("Uint32", 4)}}, true
	case types.Uint64:
		return p.binaryReadExpr("Uint64", 8), true
	case types.Int64, types.Uintptr:
		return &ast.CallExpr{Fun: ast.NewIdent(b.Name()), Args: []ast.Expr{p.binaryReadExpr("Uint64", 8)}}, true
	case types.String:
		name := p.nextVar("b")
		p.stmts = append(p.stmts, &ast.DeclStmt{
			Decl: &ast.GenDecl{
				Tok: token.VAR,
				Specs: []ast.Spec{&ast.ValueSpec{
					Names: []*ast.Ident{ast.NewIdent(name)},
					Type:  &ast.ArrayType{Len: &ast.BasicLit{Kind: token.INT, Value: "16"}, Elt: ast.NewIdent("byte")},
				}},
			},
		})
		off := p.nextOff(1)
		p.stmts = append(p.stmts, &ast.AssignStmt{
			Lhs: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent(name), Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}},
			Tok: token.ASSIGN,
			Rhs: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent("pkt"), Index: &ast.BasicLit{Kind: token.INT, Value: strconv.Itoa(off)}}},
		})
		return &ast.CallExpr{
			Fun:  ast.NewIdent("string"),
			Args: []ast.Expr{&ast.SliceExpr{X: ast.NewIdent(name)}},
		}, true
	default:
		return nil, false
	}
}

func (p *probeASTBuilder) synthArg(typ types.Type, depth int) (ast.Expr, bool) {
	if depth > 4 {
		return nil, false
	}
	typ = substituteTypeParam(typ, p.resolved)
	switch t := types.Unalias(typ).(type) {
	case *types.Pointer:
		elem := substituteTypeParam(t.Elem(), p.resolved)
		elemExpr, ok := p.typeExpr(elem)
		if !ok {
			return nil, false
		}
		if _, isTP := types.Unalias(elem).(*types.TypeParam); !isTP {
			if sz := types.SizesFor("gc", "amd64"); sz != nil && sz.Sizeof(elem) > 64 {
				name := p.nextVar("probeSlot")
				p.globals = append(p.globals, &ast.GenDecl{
					Tok: token.VAR,
					Specs: []ast.Spec{&ast.ValueSpec{
						Names: []*ast.Ident{ast.NewIdent(name)},
						Type:  elemExpr,
					}},
				})
				return &ast.UnaryExpr{Op: token.AND, X: ast.NewIdent(name)}, true
			}
		}
		initVal, ok := p.synthArg(elem, depth+1)
		if !ok {
			return nil, false
		}
		name := p.nextVar("p")
		p.stmts = append(p.stmts, &ast.DeclStmt{
			Decl: &ast.GenDecl{
				Tok: token.VAR,
				Specs: []ast.Spec{&ast.ValueSpec{
					Names:  []*ast.Ident{ast.NewIdent(name)},
					Type:   elemExpr,
					Values: []ast.Expr{initVal},
				}},
			},
		})
		return &ast.UnaryExpr{Op: token.AND, X: ast.NewIdent(name)}, true
	case *types.Signature:
		return p.synthCallbackExpr(t)
	case *types.Basic:
		return p.synthBasicExpr(t)
	case *types.Slice:
		elemTypeExpr, ok := p.typeExpr(t.Elem())
		if !ok {
			return nil, false
		}
		elemVal, ok := p.synthArg(t.Elem(), depth+1)
		if !ok {
			return nil, false
		}
		name := p.nextVar("b")
		p.stmts = append(p.stmts, &ast.DeclStmt{
			Decl: &ast.GenDecl{
				Tok: token.VAR,
				Specs: []ast.Spec{&ast.ValueSpec{
					Names: []*ast.Ident{ast.NewIdent(name)},
					Type:  &ast.ArrayType{Len: &ast.BasicLit{Kind: token.INT, Value: "32"}, Elt: elemTypeExpr},
				}},
			},
		})
		p.stmts = append(p.stmts, &ast.AssignStmt{
			Lhs: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent(name), Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}},
			Tok: token.ASSIGN,
			Rhs: []ast.Expr{elemVal},
		})
		return &ast.SliceExpr{X: ast.NewIdent(name), High: &ast.BasicLit{Kind: token.INT, Value: "4"}}, true
	case *types.Array:
		if t.Len() < 0 || t.Len() > 256 {
			return nil, false
		}
		arrTypeExpr, ok := p.typeExpr(t)
		if !ok {
			return nil, false
		}
		name := p.nextVar("a")
		p.stmts = append(p.stmts, &ast.DeclStmt{
			Decl: &ast.GenDecl{
				Tok: token.VAR,
				Specs: []ast.Spec{&ast.ValueSpec{
					Names: []*ast.Ident{ast.NewIdent(name)},
					Type:  arrTypeExpr,
				}},
			},
		})
		if t.Len() > 0 {
			elemVal, ok := p.synthArg(t.Elem(), depth+1)
			if !ok {
				return nil, false
			}
			p.stmts = append(p.stmts, &ast.AssignStmt{
				Lhs: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent(name), Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}},
				Tok: token.ASSIGN,
				Rhs: []ast.Expr{elemVal},
			})
		}
		return ast.NewIdent(name), true
	case *types.Named:
		obj := t.Obj()
		if obj == nil {
			return nil, false
		}
		if obj.Pkg() == nil && obj.Name() == "error" {
			return ast.NewIdent("nil"), true
		}
		if !obj.Exported() {
			return nil, false
		}
		namedExpr, ok := p.typeExpr(t)
		if !ok {
			return nil, false
		}
		switch u := types.Unalias(t.Underlying()).(type) {
		case *types.Basic, *types.Slice:
			inner, ok := p.synthArg(u, depth+1)
			if !ok {
				return nil, false
			}
			return &ast.CallExpr{Fun: namedExpr, Args: []ast.Expr{inner}}, true
		case *types.Array:
			if u.Len() < 0 || u.Len() > 256 {
				return nil, false
			}
			name := p.nextVar("a")
			p.stmts = append(p.stmts, &ast.DeclStmt{
				Decl: &ast.GenDecl{
					Tok:   token.VAR,
					Specs: []ast.Spec{&ast.ValueSpec{Names: []*ast.Ident{ast.NewIdent(name)}, Type: namedExpr}},
				},
			})
			if u.Len() > 0 {
				if elemVal, ok := p.synthArg(u.Elem(), depth+1); ok {
					p.stmts = append(p.stmts, &ast.AssignStmt{
						Lhs: []ast.Expr{&ast.IndexExpr{X: ast.NewIdent(name), Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}},
						Tok: token.ASSIGN,
						Rhs: []ast.Expr{elemVal},
					})
				}
			}
			return ast.NewIdent(name), true
		case *types.Struct:
			name := p.nextVar("s")
			p.stmts = append(p.stmts, &ast.DeclStmt{
				Decl: &ast.GenDecl{
					Tok:   token.VAR,
					Specs: []ast.Spec{&ast.ValueSpec{Names: []*ast.Ident{ast.NewIdent(name)}, Type: namedExpr}},
				},
			})
			for i := range u.NumFields() {
				f := u.Field(i)
				if !f.Exported() {
					continue
				}
				if b, isBasic := types.Unalias(f.Type().Underlying()).(*types.Basic); isBasic && b.Info()&(types.IsBoolean|types.IsInteger) != 0 {
					if fv, ok := p.synthArg(f.Type(), depth+1); ok {
						p.stmts = append(p.stmts, &ast.AssignStmt{
							Lhs: []ast.Expr{&ast.SelectorExpr{X: ast.NewIdent(name), Sel: ast.NewIdent(f.Name())}},
							Tok: token.ASSIGN,
							Rhs: []ast.Expr{fv},
						})
						break
					}
				}
			}
			return ast.NewIdent(name), true
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func (p *probeASTBuilder) synthCallbackExpr(sig *types.Signature) (ast.Expr, bool) {
	if !isEBpfCompatibleCallback(sig, p.resolved) {
		return nil, false
	}
	params := make([]*ast.Field, sig.Params().Len())
	paramNames := make([]string, sig.Params().Len())
	for i := range sig.Params().Len() {
		pt := substituteTypeParam(sig.Params().At(i).Type(), p.resolved)
		pe, ok := p.typeExpr(pt)
		if !ok {
			return nil, false
		}
		pname := "p" + strconv.Itoa(i)
		paramNames[i] = pname
		params[i] = &ast.Field{Names: []*ast.Ident{ast.NewIdent(pname)}, Type: pe}
	}
	rt := substituteTypeParam(sig.Results().At(0).Type(), p.resolved)
	re, ok := p.typeExpr(rt)
	if !ok {
		return nil, false
	}
	rb, ok := types.Unalias(rt.Underlying()).(*types.Basic)
	if !ok {
		return nil, false
	}
	var body []ast.Stmt
	if rb.Info()&types.IsBoolean != 0 {
		if len(paramNames) == 2 {
			body = []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{&ast.BinaryExpr{
				X: ast.NewIdent(paramNames[0]), Op: token.EQL, Y: ast.NewIdent(paramNames[1]),
			}}}}
		} else {
			p0b, ok := types.Unalias(substituteTypeParam(sig.Params().At(0).Type(), p.resolved).Underlying()).(*types.Basic)
			if !ok {
				return nil, false
			}
			var cond ast.Expr
			switch {
			case p0b.Info()&types.IsBoolean != 0:
				cond = &ast.UnaryExpr{Op: token.NOT, X: ast.NewIdent(paramNames[0])}
			case p0b.Info()&types.IsString != 0:
				cond = &ast.BinaryExpr{X: ast.NewIdent(paramNames[0]), Op: token.EQL, Y: &ast.BasicLit{Kind: token.STRING, Value: `""`}}
			default:
				cond = &ast.BinaryExpr{X: ast.NewIdent(paramNames[0]), Op: token.EQL, Y: &ast.BasicLit{Kind: token.INT, Value: "0"}}
			}
			body = []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{cond}}}
		}
	} else if rb.Kind() == types.Int && len(paramNames) == 2 {
		body = []ast.Stmt{
			&ast.IfStmt{
				Cond: &ast.BinaryExpr{X: ast.NewIdent(paramNames[0]), Op: token.LSS, Y: ast.NewIdent(paramNames[1])},
				Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{&ast.UnaryExpr{Op: token.SUB, X: &ast.BasicLit{Kind: token.INT, Value: "1"}}}}}},
			},
			&ast.IfStmt{
				Cond: &ast.BinaryExpr{X: ast.NewIdent(paramNames[0]), Op: token.GTR, Y: ast.NewIdent(paramNames[1])},
				Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "1"}}}}},
			},
			&ast.ReturnStmt{Results: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "0"}}},
		}
	} else {
		body = []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{ast.NewIdent(paramNames[0])}}}
	}
	return &ast.FuncLit{
		Type: &ast.FuncType{
			Params:  &ast.FieldList{List: params},
			Results: &ast.FieldList{List: []*ast.Field{{Type: re}}},
		},
		Body: &ast.BlockStmt{List: body},
	}, true
}

func (p *probeASTBuilder) foldResult(id ast.Expr, typ types.Type) (ast.Stmt, bool) {
	typ = substituteTypeParam(typ, p.resolved)
	if named, ok := types.Unalias(typ).(*types.Named); ok && named.Obj() != nil && named.Obj().Pkg() == nil && named.Obj().Name() == "error" {
		return &ast.IfStmt{
			Cond: &ast.BinaryExpr{X: id, Op: token.NEQ, Y: ast.NewIdent("nil")},
			Body: &ast.BlockStmt{List: []ast.Stmt{&ast.AssignStmt{
				Lhs: []ast.Expr{ast.NewIdent("acc")},
				Tok: token.XOR_ASSIGN,
				Rhs: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "1"}},
			}}},
		}, true
	}
	switch u := types.Unalias(typ.Underlying()).(type) {
	case *types.Basic:
		switch {
		case u.Info()&types.IsInteger != 0:
			return &ast.AssignStmt{
				Lhs: []ast.Expr{ast.NewIdent("acc")},
				Tok: token.XOR_ASSIGN,
				Rhs: []ast.Expr{&ast.CallExpr{Fun: ast.NewIdent("uint64"), Args: []ast.Expr{id}}},
			}, true
		case u.Info()&types.IsBoolean != 0:
			return &ast.IfStmt{
				Cond: id,
				Body: &ast.BlockStmt{List: []ast.Stmt{&ast.AssignStmt{
					Lhs: []ast.Expr{ast.NewIdent("acc")},
					Tok: token.XOR_ASSIGN,
					Rhs: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "1"}},
				}}},
			}, true
		case u.Info()&types.IsString != 0:
			return &ast.AssignStmt{
				Lhs: []ast.Expr{ast.NewIdent("acc")},
				Tok: token.XOR_ASSIGN,
				Rhs: []ast.Expr{&ast.CallExpr{Fun: ast.NewIdent("uint64"), Args: []ast.Expr{&ast.CallExpr{Fun: ast.NewIdent("len"), Args: []ast.Expr{id}}}}},
			}, true
		}
	case *types.Slice:
		return &ast.AssignStmt{
			Lhs: []ast.Expr{ast.NewIdent("acc")},
			Tok: token.XOR_ASSIGN,
			Rhs: []ast.Expr{&ast.CallExpr{Fun: ast.NewIdent("uint64"), Args: []ast.Expr{&ast.CallExpr{Fun: ast.NewIdent("len"), Args: []ast.Expr{id}}}}},
		}, true
	case *types.Array:
		if u.Len() > 0 {
			elemExpr := &ast.IndexExpr{X: id, Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}
			if stmt, used := p.foldResult(elemExpr, u.Elem()); used {
				return stmt, true
			}
		}
	case *types.Struct:
		for i := range u.NumFields() {
			f := u.Field(i)
			if !f.Exported() {
				continue
			}
			sel := &ast.SelectorExpr{X: id, Sel: ast.NewIdent(f.Name())}
			if stmt, used := p.foldResult(sel, f.Type()); used {
				return stmt, true
			}
		}
	}
	return &ast.AssignStmt{Lhs: []ast.Expr{ast.NewIdent("_")}, Tok: token.ASSIGN, Rhs: []ast.Expr{id}}, false
}

// BuildStdlibAuditProbe builds a typed go/ast XDP probe for fn and formats it
// with go/format.Node (zero string templates).
func BuildStdlibAuditProbe(pkgPath string, fn *types.Func) ([]byte, bool) {
	if fn == nil || !fn.Exported() {
		return nil, false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() != nil {
		return nil, false
	}
	resolved, typeArgs, ok := resolveTypeParamArgs(sig)
	if !ok {
		return nil, false
	}

	p := &probeASTBuilder{
		pkgPath:  pkgPath,
		resolved: resolved,
		imports:  map[string]string{pkgPath: "target"},
	}

	// pkt := x.Bytes()
	p.stmts = append(p.stmts, &ast.AssignStmt{
		Lhs: []ast.Expr{ast.NewIdent("pkt")},
		Tok: token.DEFINE,
		Rhs: []ast.Expr{&ast.CallExpr{Fun: &ast.SelectorExpr{X: ast.NewIdent("x"), Sel: ast.NewIdent("Bytes")}}},
	})
	// if len(pkt) < 64 { return ruraq.Drop }
	p.stmts = append(p.stmts, &ast.IfStmt{
		Cond: &ast.BinaryExpr{
			X:  &ast.CallExpr{Fun: ast.NewIdent("len"), Args: []ast.Expr{ast.NewIdent("pkt")}},
			Op: token.LSS,
			Y:  &ast.BasicLit{Kind: token.INT, Value: "64"},
		},
		Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{
			Results: []ast.Expr{&ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("Drop")}},
		}}},
	})

	params := sig.Params()
	args := make([]ast.Expr, 0, params.Len())
	for i := range params.Len() {
		pt := params.At(i).Type()
		if sig.Variadic() && i == params.Len()-1 {
			sl, ok := types.Unalias(substituteTypeParam(pt, resolved)).(*types.Slice)
			if !ok {
				return nil, false
			}
			pt = sl.Elem()
		}
		ae, ok := p.synthArg(pt, 0)
		if !ok {
			return nil, false
		}
		args = append(args, ae)
	}

	var callee ast.Expr = &ast.SelectorExpr{X: ast.NewIdent("target"), Sel: ast.NewIdent(fn.Name())}
	if len(typeArgs) > 0 {
		taExprs := make([]ast.Expr, len(typeArgs))
		for i, ta := range typeArgs {
			te, ok := p.typeExpr(ta)
			if !ok {
				return nil, false
			}
			taExprs[i] = te
		}
		if len(taExprs) == 1 {
			callee = &ast.IndexExpr{X: callee, Index: taExprs[0]}
		} else {
			callee = &ast.IndexListExpr{X: callee, Indices: taExprs}
		}
	}
	call := &ast.CallExpr{Fun: callee, Args: args}

	results := sig.Results()
	if results.Len() == 0 {
		p.stmts = append(p.stmts, &ast.ExprStmt{X: call})
	} else {
		lhs := make([]ast.Expr, results.Len())
		for i := range results.Len() {
			lhs[i] = ast.NewIdent("r" + strconv.Itoa(i))
		}
		p.stmts = append(p.stmts, &ast.AssignStmt{Lhs: lhs, Tok: token.DEFINE, Rhs: []ast.Expr{call}})
		var foldStmts []ast.Stmt
		usedAcc := false
		for i := range results.Len() {
			fs, used := p.foldResult(ast.NewIdent("r"+strconv.Itoa(i)), results.At(i).Type())
			if used {
				usedAcc = true
			}
			foldStmts = append(foldStmts, fs)
		}
		if usedAcc {
			p.stmts = append(p.stmts, &ast.DeclStmt{
				Decl: &ast.GenDecl{
					Tok:   token.VAR,
					Specs: []ast.Spec{&ast.ValueSpec{Names: []*ast.Ident{ast.NewIdent("acc")}, Type: ast.NewIdent("uint64")}},
				},
			})
		}
		p.stmts = append(p.stmts, foldStmts...)
		if usedAcc {
			p.stmts = append(p.stmts, &ast.IfStmt{
				Cond: &ast.BinaryExpr{X: ast.NewIdent("acc"), Op: token.EQL, Y: &ast.BasicLit{Kind: token.INT, Value: "0"}},
				Body: &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{
					Results: []ast.Expr{&ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("Drop")}},
				}}},
			})
		}
	}

	p.stmts = append(p.stmts, &ast.ReturnStmt{
		Results: []ast.Expr{&ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("Pass")}},
	})

	type importEntry struct {
		alias string
		path  string
	}
	var impList []importEntry
	if p.needBinary {
		impList = append(impList, importEntry{path: "encoding/binary"})
	}
	impList = append(impList, importEntry{path: "ruraq.dev"})
	for path, alias := range p.imports {
		impList = append(impList, importEntry{alias: alias, path: path})
	}
	sort.Slice(impList, func(i, j int) bool {
		if impList[i].path == impList[j].path {
			return impList[i].alias < impList[j].alias
		}
		return impList[i].path < impList[j].path
	})
	impSpecs := make([]ast.Spec, 0, len(impList))
	for _, ie := range impList {
		spec := &ast.ImportSpec{Path: &ast.BasicLit{Kind: token.STRING, Value: strconv.Quote(ie.path)}}
		if ie.alias != "" {
			spec.Name = ast.NewIdent(ie.alias)
		}
		impSpecs = append(impSpecs, spec)
	}

	decls := make([]ast.Decl, 0, 2+len(p.globals))
	decls = append(decls, &ast.GenDecl{Tok: token.IMPORT, Specs: impSpecs})
	decls = append(decls, p.globals...)
	decls = append(decls, &ast.FuncDecl{
		Name: ast.NewIdent("Probe"),
		Type: &ast.FuncType{
			Params: &ast.FieldList{List: []*ast.Field{{
				Names: []*ast.Ident{ast.NewIdent("x")},
				Type:  &ast.StarExpr{X: &ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("XDP")}},
			}}},
			Results: &ast.FieldList{List: []*ast.Field{{
				Type: &ast.SelectorExpr{X: ast.NewIdent("ruraq"), Sel: ast.NewIdent("Verdict")},
			}}},
		},
		Body: &ast.BlockStmt{List: p.stmts},
	})
	file := &ast.File{
		Name:  ast.NewIdent("auditprobe"),
		Decls: decls,
	}

	var buf bytes.Buffer
	if err := format.Node(&buf, token.NewFileSet(), file); err != nil {
		return nil, false
	}
	return buf.Bytes(), true
}

// CompileStdlibAuditProbe compiles a synthetic probe source buffer into an XDP
// ELF object with -tags=purego enabled.
func CompileStdlibAuditProbe(src []byte, entry string, opts *Options) ([]byte, error) {
	root, err := filepath.Abs("..")
	if err != nil {
		return nil, err
	}
	rootMod, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		return nil, err
	}
	var modLines []string
	for line := range strings.SplitSeq(string(rootMod), "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "module ") {
			modLines = append(modLines, "module auditprobe")
			continue
		}
		if strings.HasPrefix(trimmed, "tool ") {
			continue
		}
		modLines = append(modLines, line)
	}
	modLines = append(modLines, "", "require ruraq.dev v0.0.0", fmt.Sprintf("replace ruraq.dev => %s", root), "")

	dir, err := os.MkdirTemp("", "ruraq-auditprobe-*")
	if err != nil {
		return nil, err
	}
	defer func() { _ = os.RemoveAll(dir) }()

	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(strings.Join(modLines, "\n")), 0o600); err != nil {
		return nil, err
	}
	if err := os.Symlink(filepath.Join(root, "go.sum"), filepath.Join(dir, "go.sum")); err != nil {
		return nil, err
	}
	probePath := filepath.Join(dir, "probe.go")
	if err := os.WriteFile(probePath, src, 0o600); err != nil {
		return nil, err
	}

	var cfg Options
	if opts != nil {
		cfg = *opts
	}
	if !slices.Contains(cfg.BuildTags, "purego") {
		cfg.BuildTags = append(append([]string(nil), cfg.BuildTags...), "purego")
	}
	return newCompiler().CompileObject(probePath, entry, ebpf.XDP, &cfg)
}

func TestBuildStdlibAuditProbe(t *testing.T) {
	imp := importer.Default()
	cases := []struct {
		pkg        string
		sym        string
		wantSubstr []string
		wantNoBin  bool
	}{
		{"math/bits", "Add32", []string{"binary.LittleEndian.Uint32", "target.Add32("}, false},
		{"bytes", "Equal", []string{"target.Equal(", "b1[:4]", "b2[:4]"}, true},
		{"strings", "HasPrefix", []string{"string(b1[:])", "target.HasPrefix("}, true},
		{"slices", "Equal", []string{"target.Equal[[]uint32, uint32]("}, false},
		{"cmp", "Or", []string{"target.Or[uint32]("}, false},
		{"time", "Sleep", []string{"target.Duration(", "target.Sleep("}, false},
	}
	for _, tc := range cases {
		t.Run(tc.pkg+"/"+tc.sym, func(t *testing.T) {
			pkg, err := imp.Import(tc.pkg)
			if err != nil {
				t.Fatalf("import %s: %v", tc.pkg, err)
			}
			fn, ok := pkg.Scope().Lookup(tc.sym).(*types.Func)
			if !ok {
				t.Fatalf("%s.%s is not *types.Func", tc.pkg, tc.sym)
			}
			src, ok := BuildStdlibAuditProbe(tc.pkg, fn)
			if !ok {
				t.Fatalf("BuildStdlibAuditProbe(%s.%s) returned ok=false", tc.pkg, tc.sym)
			}
			if _, err := parser.ParseFile(token.NewFileSet(), "probe.go", src, parser.AllErrors); err != nil {
				t.Fatalf("generated probe for %s.%s failed to parse: %v\n%s", tc.pkg, tc.sym, err, src)
			}
			formatted, err := format.Source(src)
			if err != nil {
				t.Fatalf("format.Source(%s.%s): %v", tc.pkg, tc.sym, err)
			}
			if !bytes.Equal(src, formatted) {
				t.Fatalf("generated probe for %s.%s is not gofmt-clean", tc.pkg, tc.sym)
			}
			text := string(src)
			if tc.wantNoBin && strings.Contains(text, `"encoding/binary"`) {
				t.Fatalf("probe for %s.%s imported unused encoding/binary:\n%s", tc.pkg, tc.sym, text)
			}
			for _, sub := range tc.wantSubstr {
				if !strings.Contains(text, sub) {
					t.Fatalf("probe for %s.%s missing %q:\n%s", tc.pkg, tc.sym, sub, text)
				}
			}
		})
	}
}

func TestClassifyStdlibAuditError(t *testing.T) {
	cases := []struct {
		name        string
		err         error
		wantOutcome string
		wantReason  string
	}{
		{"nil", nil, "verified", ""},
		{"heap", &diagnosticError{Code: "runtime-semantics", Phase: PhaseAnalyze, Message: "heap allocation"}, "out_of_scope", "heap"},
		{"reflect", &diagnosticError{Code: "runtime-semantics", Phase: PhaseAnalyze, Message: "reflect.TypeOf requires runtime metadata"}, "out_of_scope", "reflect"},
		{"concurrency", &diagnosticError{Code: "runtime-semantics", Phase: PhaseAnalyze, Message: "goroutine scheduling"}, "out_of_scope", "concurrency"},
		{"runtime", &diagnosticError{Code: "runtime-semantics", Phase: PhaseAnalyze, Message: "general panic unwinding"}, "out_of_scope", "runtime"},
		{"syscall", &diagnosticError{Code: "target-unsupported", Phase: PhaseLower, Message: "syscall not available"}, "out_of_scope", "syscall"},
		{"assembly", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseLoad, Message: "source body for internal/bytealg.Count is unavailable"}, "out_of_scope", "assembly"},
		{"wrapped_syscall_unavailable", fmt.Errorf("ruraq: source body for syscall.runtime_entersyscall is unavailable"), "out_of_scope", "syscall"},
		{"wrapped_runtime_unavailable", fmt.Errorf("ruraq: source body for runtime.getg is unavailable"), "out_of_scope", "runtime"},
		{"wrapped_loop_termination", fmt.Errorf("ruraq: cannot prove loop termination for this loop"), "compiler_gap", "loop_bound"},
		{"wrapped_slice_bounds", fmt.Errorf("ruraq: slice indexing requires proven bounds"), "compiler_gap", "bounds_proof"},
		{"wrapped_global_storage", fmt.Errorf("ruraq: ordinary package variable CaseRanges has unsupported global storage type []unicode.CaseRange"), "compiler_gap", "rodata"},
		{"wrapped_pointer_expr", fmt.Errorf("ruraq: pointer arithmetic is not supported"), "compiler_gap", "unsupported_expr"},
		{"loop_bound", &diagnosticError{Code: "safety-unproven", Phase: PhaseAnalyze, Message: "loop bound cannot be proven"}, "compiler_gap", "loop_bound"},
		{"bounds_proof", &diagnosticError{Code: "safety-unproven", Phase: PhaseAnalyze, Message: "slice bounds not proven"}, "compiler_gap", "bounds_proof"},
		{"rodata", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseLower, Message: "rodata table layout"}, "compiler_gap", "rodata"},
		{"generics", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseMIR, Message: "generic instantiation unsupported"}, "compiler_gap", "generics"},
		{"type_layout", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseLower, Message: "unsupported struct size and alignment"}, "compiler_gap", "type_layout"},
		{"unsupported_expr", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseLower, Message: "conversion outside subset"}, "compiler_gap", "unsupported_expr"},
		{"unsupported_stmt", &diagnosticError{Code: "compiler-unsupported", Phase: PhaseLower, Message: "unsupported statement form"}, "compiler_gap", "unsupported_stmt"},
		{"fallback", fmt.Errorf("unexpected error"), "compiler_gap", "other"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			outcome, reason := ClassifyStdlibAuditError(tc.err)
			if outcome != tc.wantOutcome || reason != tc.wantReason {
				t.Fatalf("ClassifyStdlibAuditError(%v) = (%q, %q), want (%q, %q)", tc.err, outcome, reason, tc.wantOutcome, tc.wantReason)
			}
		})
	}
}

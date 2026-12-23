// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"errors"
	"fmt"
	"go/constant"
	"go/importer"
	"go/types"
	"math/bits"
	"net/netip"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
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
	if res := resolveCallTarget(randFn, "ruraq.dev", false); res.contract != exactContractMathRandV2 {
		t.Fatalf("resolveCallTarget(math/rand/v2.IntN) = %+v, want exactContractMathRandV2", res)
	}
	// Pure Go stdlib functions (math/bits, strings, encoding/binary) MUST
	// resolve as ordinary Go bodies rather than compiler contracts.
	bitsFn := externalFunctionForTest(t, "math/bits", "LeadingZeros32")
	if res := resolveCallTarget(bitsFn, "ruraq.dev", true); res.contract != exactContractNone || res.kind != callResolveOrdinaryBody {
		t.Fatalf("resolveCallTarget(math/bits.LeadingZeros32) = %+v, want ordinary body", res)
	}
	strFn := externalFunctionForTest(t, "strings", "HasPrefix")
	if res := resolveCallTarget(strFn, "ruraq.dev", true); res.contract != exactContractNone || res.kind != callResolveOrdinaryBody {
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
				operation, ok := resolveMathRandV2OperationIR(function)
				return ok && operation.name == "IntN" && operation.bounded && operation.signed
			},
		},
		{
			name:     "time constructor",
			function: externalFunctionForTest(t, "time", "Now"),
			resolve: func(function *ExternalFunc) bool {
				operation, ok := resolveTimeStdlibOperationIR(function)
				return ok && operation == timeStdlibNow
			},
		},
		{
			name:     "time method",
			function: externalMethodForTest(t, "time", "Time", "Sub"),
			resolve: func(function *ExternalFunc) bool {
				operation, ok := resolveTimeStdlibOperationIR(function)
				return ok && operation == timeStdlibSub
			},
		},
		{
			name:     "netip constructor",
			function: externalFunctionForTest(t, "net/netip", "MustParsePrefix"),
			resolve: func(function *ExternalFunc) bool {
				operation, ok := resolveNetipOperationIR(function)
				return ok && operation == netipOpParse
			},
		},
		{
			name:     "slog call",
			function: externalFunctionForTest(t, "log/slog", "LogAttrs"),
			resolve: func(function *ExternalFunc) bool {
				operation, ok := resolveSlogOperationIR(function)
				return ok && operation.logAttrs
			},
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
	module := buildIRFixtureFrom(t, "testdata/stdlib.go", "StdlibPrefixValid")
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				operation, supported := resolveNetipOperationIR(instruction.Call.ExternalFunction())
				if !supported || operation != netipOpParse || instruction.Call.ExternalFunction().Name != "MustParsePrefix" {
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
			module := buildIRFixtureFrom(t, "testdata/stdlib.go", test.entry)
			var function *FunctionIR
			var call *InstructionIR
			for _, candidate := range module.Functions {
				for _, block := range candidate.Blocks {
					for _, instruction := range block.Instructions {
						if instruction.Operation != IROpCall || instruction.Call == nil {
							continue
						}
						if _, supported := resolveSlogOperationIR(instruction.Call.ExternalFunction()); supported {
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
			operation, _ := resolveSlogOperationIR(call.Call.ExternalFunction())
			analysis := &functionAnalysis{irFunction: function, packagePath: module.SourcePackagePath}
			site, err := planSlogCallIR(call, operation, analysis)
			if err != nil {
				t.Fatalf("planSlogCallIR(): %v", err)
			}
			if len(site.site.Fields) != len(test.wantFields) {
				t.Fatalf("planned fields = %+v; want keys %v", site.site.Fields, test.wantFields)
			}
			for index, key := range test.wantFields {
				if site.site.Fields[index].Key != key {
					t.Errorf("field %d key = %q, want %q", index, site.site.Fields[index].Key, key)
				}
				if site.fields[index].valueID == NoValue || site.fields[index].function != function {
					t.Errorf("field %q does not retain a function-local ValueID", key)
				}
			}
		})
	}
}

func TestCompileStdlibSlogBinaryRecord(t *testing.T) {
	object, err := testCompileObject("testdata/stdlib.go", "StdlibSlogScalar", ebpf.XDP, &Options{License: "GPL"})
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
			object, err := testCompileObject("testdata/stdlib.go", entry, ebpf.XDP, &Options{License: "GPL"})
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
	object, err := testCompileObject("testdata/stdlib.go", "StdlibSlogAllAttributeKinds", ebpf.TracePoint, &Options{License: "GPL"})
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
	object, err := testCompileObject("testdata/stdlib.go", "StdlibBitsLeadingZeros32", ebpf.XDP, &Options{License: "GPL"})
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
			_, err := testCompileObject("testdata/stdlib.go", test.entry, test.kind, &Options{License: "GPL"})
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("compile error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestCompileStdlibBinaryEndianAccess(t *testing.T) {
	for _, entry := range []string{"StdlibBinaryRead", "StdlibBinaryWrite"} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/stdlib.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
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
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "StdlibBinaryAppendOutsideSubset", want: "may not return slices"},
		{entry: "StdlibBinaryShortBufferRejected", want: "slice index is not proven below its runtime length"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			_, err := compileTestProgram(t, "testdata/stdlib.go", test.entry, ebpf.XDP)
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
			program, err := compileTestProgram(t, "testdata/stdlib.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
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
			program, err := compileTestProgram(t, "testdata/stdlib.go", test.entry, test.kind)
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
	_, err := compileTestProgram(t, "testdata/stdlib.go", "StdlibBytesUppercaseOutsideSubset", ebpf.XDP)
	if err == nil || !strings.Contains(err.Error(), "MakeNoZero") {
		t.Fatalf("compile unsupported bytes operation error = %v", err)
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
			program, err := compileTestProgram(t, "testdata/stdlib.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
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
	program, err := compileTestProgram(t, "testdata/stdlib.go", "StdlibBitsAddOutsideSubset", ebpf.XDP)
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
		_, err := testCompileFile("testdata/stdlib.go", tc.entry, tc.kind)
		if err == nil && tc.want != "" || err != nil && (tc.want == "" || !strings.Contains(err.Error(), tc.want)) {
			t.Errorf("%s = %v, want %q", tc.entry, err, tc.want)
		}
	}
}

func TestStdlibBoundedSequences(t *testing.T) {
	for _, entry := range []string{"StdlibSequencesBytes", "StdlibSequencesSlices"} {
		if _, err := testCompileCollection("testdata/stdlib.go", entry, ebpf.XDP); err != nil {
			t.Errorf("%s: %v", entry, err)
		}
	}
}

func TestStdlibFNV(t *testing.T) {
	for _, tc := range []struct {
		entry string
		kind  ebpf.ProgramType
	}{{"StdlibFNVValid", ebpf.XDP}, {"StdlibFNVEscape", ebpf.TracePoint}, {"StdlibFNVReturn", ebpf.TracePoint}, {"StdlibFNVUnbounded", ebpf.XDP}} {
		_, err := testCompileCollection("testdata/stdlib.go", tc.entry, tc.kind)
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
	err := validateStringSequenceCallIR(call, &functionAnalysis{irFunction: function})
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
		code = diag.code
		msg = diag.message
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
		case strings.Contains(lower, "loop"):
			return "compiler_gap", "loop_bound"
		case strings.Contains(lower, "bound") || strings.Contains(lower, "range") || strings.Contains(lower, "length"):
			return "compiler_gap", "bounds_proof"
		default:
			return "compiler_gap", "other"
		}
	case "compiler-unsupported":
		switch {
		case strings.Contains(lower, "source body") && strings.Contains(lower, "unavailable"):
			return "out_of_scope", "assembly"
		case strings.Contains(lower, "rodata") || strings.Contains(lower, "global"):
			return "compiler_gap", "rodata"
		case strings.Contains(lower, "generic") || strings.Contains(lower, "type param"):
			return "compiler_gap", "generics"
		case strings.Contains(lower, "layout") || strings.Contains(lower, "size") || strings.Contains(lower, "align"):
			return "compiler_gap", "type_layout"
		case strings.Contains(lower, "statement"):
			return "compiler_gap", "unsupported_stmt"
		case strings.Contains(lower, "expression") || strings.Contains(lower, "conversion") || strings.Contains(lower, "operator"):
			return "compiler_gap", "unsupported_expr"
		default:
			return "compiler_gap", "other"
		}
	default:
		return "compiler_gap", "other"
	}
}

func isEBpfCompatibleType(typ types.Type, depth int) bool {
	if typ == nil || depth > 4 {
		return false
	}
	switch t := types.Unalias(typ).(type) {
	case *types.Basic:
		info := t.Info()
		return info&(types.IsBoolean|types.IsInteger|types.IsString) != 0
	case *types.Array:
		return isEBpfCompatibleType(t.Elem(), depth+1)
	case *types.Slice:
		return isEBpfCompatibleType(t.Elem(), depth+1)
	case *types.Struct:
		for i := range t.NumFields() {
			if !isEBpfCompatibleType(t.Field(i).Type(), depth+1) {
				return false
			}
		}
		return true
	case *types.Named:
		if t.Obj() != nil && t.Obj().Pkg() == nil && t.Obj().Name() == "error" {
			return true
		}
		return isEBpfCompatibleType(t.Underlying(), depth+1)
	case *types.TypeParam:
		return true
	default:
		return false
	}
}

// ClassifyStdlibSignature reports whether a standard library function signature
// belongs to the eBPF-compatible scalar/slice/struct subset.
func ClassifyStdlibSignature(sig *types.Signature) bool {
	if sig == nil || sig.Recv() != nil {
		return false
	}
	for i := range sig.Params().Len() {
		if !isEBpfCompatibleType(sig.Params().At(i).Type(), 0) {
			return false
		}
	}
	for i := range sig.Results().Len() {
		if !isEBpfCompatibleType(sig.Results().At(i).Type(), 0) {
			return false
		}
	}
	return true
}

func TestClassifyStdlibAuditError(t *testing.T) {
	cases := []struct {
		name        string
		err         error
		wantOutcome string
		wantReason  string
	}{
		{"nil", nil, "verified", ""},
		{"heap", &diagnosticError{code: "runtime-semantics", phase: PhaseAnalyze, message: "heap allocation"}, "out_of_scope", "heap"},
		{"reflect", &diagnosticError{code: "runtime-semantics", phase: PhaseAnalyze, message: "reflect.TypeOf requires runtime metadata"}, "out_of_scope", "reflect"},
		{"concurrency", &diagnosticError{code: "runtime-semantics", phase: PhaseAnalyze, message: "goroutine scheduling"}, "out_of_scope", "concurrency"},
		{"runtime", &diagnosticError{code: "runtime-semantics", phase: PhaseAnalyze, message: "general panic unwinding"}, "out_of_scope", "runtime"},
		{"syscall", &diagnosticError{code: "target-unsupported", phase: PhaseLower, message: "syscall not available"}, "out_of_scope", "syscall"},
		{"assembly", &diagnosticError{code: "compiler-unsupported", phase: PhaseLoad, message: "source body for runtime.systemstack is unavailable"}, "out_of_scope", "assembly"},
		{"loop_bound", &diagnosticError{code: "safety-unproven", phase: PhaseAnalyze, message: "loop bound cannot be proven"}, "compiler_gap", "loop_bound"},
		{"bounds_proof", &diagnosticError{code: "safety-unproven", phase: PhaseAnalyze, message: "slice bounds not proven"}, "compiler_gap", "bounds_proof"},
		{"rodata", &diagnosticError{code: "compiler-unsupported", phase: PhaseLower, message: "rodata table layout"}, "compiler_gap", "rodata"},
		{"generics", &diagnosticError{code: "compiler-unsupported", phase: PhaseMIR, message: "generic instantiation unsupported"}, "compiler_gap", "generics"},
		{"type_layout", &diagnosticError{code: "compiler-unsupported", phase: PhaseLower, message: "unsupported struct size and alignment"}, "compiler_gap", "type_layout"},
		{"unsupported_expr", &diagnosticError{code: "compiler-unsupported", phase: PhaseLower, message: "conversion outside subset"}, "compiler_gap", "unsupported_expr"},
		{"unsupported_stmt", &diagnosticError{code: "compiler-unsupported", phase: PhaseLower, message: "unsupported statement form"}, "compiler_gap", "unsupported_stmt"},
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

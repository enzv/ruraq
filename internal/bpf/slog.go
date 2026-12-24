// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"path/filepath"
	"sort"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

type slogFieldValue struct {
	field    SlogField
	valueID  ValueID
	function *FunctionIR
	width    int
}

type slogCallSite struct {
	site       SlogSite
	fields     []slogFieldValue
	consumedIR map[*InstructionIR]bool
}

type slogCompilation struct {
	calls         map[*InstructionIR]*slogCallSite
	consumed      map[*FunctionIR]map[*InstructionIR]bool
	dataSections  []objectDataSection
	levelOffset   uint32
	droppedOffset uint32
}

func (compilation *slogCompilation) hasFunction(function *FunctionIR) bool {
	if compilation == nil || function == nil {
		return false
	}
	for call := range compilation.calls {
		if call != nil && call.Block != nil && call.Block.Function == function {
			return true
		}
	}
	return false
}

func (compilation *slogCompilation) site(call *InstructionIR) *slogCallSite {
	if compilation == nil {
		return nil
	}
	return compilation.calls[call]
}

func (compilation *slogCompilation) sites() []SlogSite {
	if compilation == nil {
		return nil
	}
	sites := make([]SlogSite, 0, len(compilation.calls))
	for _, call := range compilation.calls {
		sites = append(sites, call.site)
	}
	sort.Slice(sites, func(i, j int) bool { return sites[i].ID < sites[j].ID })
	return sites
}

func (compilation *slogCompilation) stringLiteralOmissions() map[*FunctionIR]map[*InstructionIR]bool {
	if compilation == nil {
		return nil
	}
	omitted := make(map[*FunctionIR]map[*InstructionIR]bool, len(compilation.consumed))
	for function, instructions := range compilation.consumed {
		copy := make(map[*InstructionIR]bool, len(instructions)+1)
		for instruction := range instructions {
			copy[instruction] = true
		}
		omitted[function] = copy
	}
	for call := range compilation.calls {
		if call == nil || call.Block == nil || call.Block.Function == nil {
			continue
		}
		function := call.Block.Function
		if omitted[function] == nil {
			omitted[function] = make(map[*InstructionIR]bool)
		}
		omitted[function][call] = true
	}
	return omitted
}

func (compilation *slogCompilation) addResources(resources map[string]mapResource, specs map[string]*ebpf.MapSpec, sources sourcePackageMap) error {
	if compilation == nil || len(compilation.calls) == 0 {
		return nil
	}
	const ringName = ".ruraq.slog"
	if _, exists := specs[ringName]; exists {
		return FormatError("slog transport map name %q conflicts with a declared map", ringName)
	}
	const ringBytes = 256 << 10
	resources[ringName] = mapResource{Name: ringName, Kind: ebpf.RingBuf, MaxEntries: ringBytes, CompilerManaged: true}
	specs[ringName] = &ebpf.MapSpec{Name: ringName, Type: ebpf.RingBuf, MaxEntries: ringBytes}
	var root *sourcePackage
	for _, source := range sources {
		if source.Root {
			root = source
			break
		}
	}
	if root == nil || root.TypesSizes == nil {
		return FormatError("slog global variable layout is unavailable")
	}
	levelType, err := btfTypeForGo(types.Typ[types.Int32], root.PkgPath, root.TypesSizes)
	if err != nil {
		return FormatError("slog level BTF type: %v", err)
	}
	droppedType, err := btfTypeForGo(types.Typ[types.Uint64], root.PkgPath, root.TypesSizes)
	if err != nil {
		return FormatError("slog drop counter BTF type: %v", err)
	}
	compilation.dataSections = []objectDataSection{
		{
			Name: ".rodata.slog", Data: make([]byte, 4), Size: 4, Align: 4,
			Variables: []objectDataVariable{{Name: "ruraq_slog_level", Offset: 0, Size: 4, TypeName: "int32", Type: levelType}},
		},
		{
			Name: ".bss", Size: 8, Align: 8, Writable: true, NoBits: true,
			Variables: []objectDataVariable{{Name: "ruraq_slog_dropped", Offset: 0, Size: 8, TypeName: "uint64", Type: droppedType}},
		},
	}
	return nil
}

func (compilation *slogCompilation) mergeDataSections(sections []objectDataSection) ([]objectDataSection, error) {
	if compilation == nil || len(compilation.dataSections) == 0 {
		return sections, nil
	}
	merged := append([]objectDataSection(nil), sections...)
	for _, synthetic := range compilation.dataSections {
		if synthetic.Name == ".rodata.slog" {
			if compilation.levelOffset != 0 {
				return nil, FormatError("log/slog level variable has an invalid section offset")
			}
			merged = append(merged, synthetic)
			continue
		}
		index := -1
		for candidate := range merged {
			if merged[candidate].Name == synthetic.Name {
				index = candidate
				break
			}
		}
		if index < 0 {
			merged = append(merged, synthetic)
			continue
		}
		section := &merged[index]
		if section.NoBits != synthetic.NoBits || section.NoBits && len(section.Data) != 0 {
			return nil, FormatError("log/slog cannot share incompatible %s data section", synthetic.Name)
		}
		align := max(uint64(1), synthetic.Align)
		offset := alignDataSize(sectionSize(*section), align)
		if offset > uint64(^uint32(0)) || sectionSize(synthetic) > uint64(^uint32(0))-offset {
			return nil, FormatError("log/slog %s variables exceed the data section size limit", synthetic.Name)
		}
		if !section.NoBits {
			section.Data = append(section.Data, make([]byte, int(offset)-len(section.Data))...)
			section.Data = append(section.Data, synthetic.Data...)
		}
		section.Size = offset + sectionSize(synthetic)
		section.Align = max(section.Align, align)
		section.Writable = section.Writable || synthetic.Writable
		for _, variable := range synthetic.Variables {
			variable.Offset += uint32(offset)
			section.Variables = append(section.Variables, variable)
			switch variable.Name {
			case "ruraq_slog_level":
				compilation.levelOffset = variable.Offset
			case "ruraq_slog_dropped":
				compilation.droppedOffset = variable.Offset
			}
		}
	}
	for _, section := range merged {
		for _, variable := range section.Variables {
			switch variable.Name {
			case "ruraq_slog_level":
				compilation.levelOffset = variable.Offset
			case "ruraq_slog_dropped":
				compilation.droppedOffset = variable.Offset
			}
		}
	}
	return merged, nil
}

func alignDataSize(size, alignment uint64) uint64 {
	if alignment <= 1 {
		return size
	}
	return (size + alignment - 1) &^ (alignment - 1)
}

type slogOperation struct {
	level      int32
	logAttrs   bool
	hasContext bool
	hasLevel   bool
}

func resolveSlogOperation(function *ExternalFunc) (slogOperation, bool) {
	if !isExternalPackageFunction(function, "log/slog") || function.Signature == nil || function.Signature.Recv() != nil {
		return slogOperation{}, false
	}
	switch function.Name {
	case "Debug":
		return slogOperation{level: -4}, true
	case "Info":
		return slogOperation{level: 0}, true
	case "Warn":
		return slogOperation{level: 4}, true
	case "Error":
		return slogOperation{level: 8}, true
	case "DebugContext":
		return slogOperation{level: -4, hasContext: true}, true
	case "InfoContext":
		return slogOperation{level: 0, hasContext: true}, true
	case "WarnContext":
		return slogOperation{level: 4, hasContext: true}, true
	case "ErrorContext":
		return slogOperation{level: 8, hasContext: true}, true
	case "Log":
		return slogOperation{hasContext: true, hasLevel: true}, true
	case "LogAttrs":
		return slogOperation{logAttrs: true, hasContext: true, hasLevel: true}, true
	default:
		return slogOperation{}, false
	}
}

func resolveSlogOperationIR(function *ExternalFunc) (slogOperation, bool) {
	return resolveSlogOperation(function)
}

func slogSourceError(function *FunctionIR, position token.Pos, err error) error {
	if function != nil && function.Source != nil && function.Source.Fset != nil {
		return wrapSourceError(function.Source.Fset, position, err)
	}
	return err
}

// preflightSlogCalls reports contracts that must be rejected before ordinary
// call-graph validation tries to compile context or logger construction code.
func preflightSlogCalls(entry *FunctionIR, _ sourcePackageMap) error {
	if entry == nil {
		return nil
	}
	queue := []*FunctionIR{entry}
	seen := make(map[*FunctionIR]bool)
	for len(queue) != 0 {
		function := queue[0]
		queue = queue[1:]
		if function == nil || seen[function] {
			continue
		}
		seen[function] = true
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				call := instruction.Call
				callee := call.ExternalFunction()
				if callee != nil && callee.PkgPath == "log/slog" {
					switch callee.Name {
					case "New", "SetDefault":
						return slogSourceError(function, instruction.Position, FormatError("log/slog.%s requires Go runtime semantics", callee.Name))
					case "LogAttrs":
						if len(call.Args) != 0 && !slogContextIsBackgroundIR(function.Value(call.Args[0])) {
							return slogSourceError(function, instruction.Position, FormatError("slog.LogAttrs context must be nil or context.Background() in eBPF"))
						}
					}
					continue
				}
				if callee != nil && (callee.PkgPath == "fmt" || callee.PkgPath == "log") &&
					(callee.Name == "Print" || callee.Name == "Println" || callee.Name == "Printf") {
					return slogSourceError(function, instruction.Position, FormatError("%s.%s requires Go runtime semantics; use log/slog or println", callee.PkgPath, callee.Name))
				}
				if call.StaticCallee != nil {
					queue = append(queue, call.StaticCallee)
				}
			}
		}
	}
	return nil
}

func isSlogAttrConstructor(function *ExternalFunc) bool {
	if !isExternalPackageFunction(function, "log/slog") || function.Signature == nil || function.Signature.Recv() != nil {
		return false
	}
	switch function.Name {
	case "Bool", "Int", "Int64", "Uint64", "Float64", "String", "Duration", "Any", "Group", "GroupAttrs":
		return true
	default:
		return false
	}
}
func isSlogAttrConstructorIR(function *ExternalFunc) bool { return isSlogAttrConstructor(function) }

func planSlogSites(functions []*FunctionIR, analyses map[*FunctionIR]*functionAnalysis, _ sourcePackageMap) (*slogCompilation, error) {
	compilation := &slogCompilation{calls: make(map[*InstructionIR]*slogCallSite), consumed: make(map[*FunctionIR]map[*InstructionIR]bool)}
	ids := make(map[uint16]string)
	for _, function := range functions {
		if function == nil {
			continue
		}
		analysis := analyses[function]
		if analysis == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				callee := instruction.Call.ExternalFunction()
				if callee != nil && callee.PkgPath == "log/slog" && (callee.Name == "New" || callee.Name == "SetDefault") {
					return nil, slogSourceError(function, instruction.Position, FormatError("log/slog.%s requires Go runtime semantics", callee.Name))
				}
				if callee != nil && (callee.PkgPath == "fmt" || callee.PkgPath == "log") &&
					(callee.Name == "Print" || callee.Name == "Println" || callee.Name == "Printf") {
					return nil, slogSourceError(function, instruction.Position, FormatError("%s.%s requires Go runtime semantics; use log/slog or println", callee.PkgPath, callee.Name))
				}
				operation, supported := resolveSlogOperation(callee)
				if !supported {
					continue
				}
				source := function.Source
				if source == nil || source.Fset == nil {
					return nil, FormatError("slog source location is unavailable for %s.%s", function.PkgPath, function.Name)
				}
				callSite, err := planSlogCallIR(instruction, operation, analysis)
				if err != nil {
					return nil, slogSourceError(function, instruction.Position, err)
				}
				position := source.Fset.Position(instruction.Position)
				file := position.Filename
				sourceDir := ""
				if len(source.GoFiles) > 0 {
					sourceDir = filepath.Dir(source.GoFiles[0])
				}
				if sourceDir != "" {
					if relative, err := filepath.Rel(sourceDir, file); err == nil && relative != ".." && !strings.HasPrefix(relative, ".."+string(filepath.Separator)) {
						file = relative
					} else {
						file = filepath.Base(file)
					}
				} else {
					file = filepath.Base(file)
				}
				idInput := fmt.Sprintf("%s:%s:%d:%d", function.PkgPath, filepath.ToSlash(file), position.Line, position.Column)
				digest := sha256.Sum256([]byte(idInput))
				id := binary.LittleEndian.Uint16(digest[:2])
				if id == 0 {
					id = 1
				}
				if previous, exists := ids[id]; exists && previous != idInput {
					return nil, slogSourceError(function, instruction.Position, FormatError("slog schema ID collision with %s", previous))
				}
				ids[id] = idInput
				callSite.site.ID, callSite.site.File, callSite.site.Line = id, filepath.ToSlash(file), position.Line
				compilation.calls[instruction] = callSite
				if compilation.consumed[function] == nil {
					compilation.consumed[function] = make(map[*InstructionIR]bool)
				}
				for consumed := range callSite.consumedIR {
					compilation.consumed[function][consumed] = true
				}
			}
		}
	}
	if len(compilation.calls) == 0 {
		return nil, nil
	}
	return compilation, nil
}

func planSlogCallIR(instruction *InstructionIR, operation slogOperation, analysis *functionAnalysis) (*slogCallSite, error) {
	if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
		instruction.Block == nil || instruction.Block.Function == nil {
		return nil, FormatError("log/slog call is missing from module IR")
	}
	function := instruction.Block.Function
	call := instruction.Call
	args := call.Args
	consumed := make(map[*InstructionIR]bool)
	messageIndex, attrsIndex := 0, 1
	level := operation.level
	if operation.hasContext {
		minArgs := 2
		if operation.hasLevel {
			minArgs = 3
		}
		if len(args) < minArgs {
			return nil, FormatError("slog call requires context and message arguments")
		}
		if !slogContextIsBackgroundIR(function.Value(args[0])) {
			return nil, FormatError("slog.LogAttrs context must be nil or context.Background() in eBPF")
		}
		if value := function.Value(args[0]); value != nil && value.Def != nil && value.Def.Operation == IROpCall {
			consumed[value.Def] = true
		}
		if operation.hasLevel {
			constantLevel, ok := slogConstantIntIR(function.Value(args[1]))
			if !ok || constantLevel < -2147483648 || constantLevel > 2147483647 {
				return nil, FormatError("slog.LogAttrs level must be a compile-time int32 constant")
			}
			level = int32(constantLevel)
			messageIndex, attrsIndex = 2, 3
		} else {
			messageIndex, attrsIndex = 1, 2
		}
	}
	if len(args) <= messageIndex {
		return nil, FormatError("slog call has no message argument")
	}
	message, ok := slogConstantStringIR(function.Value(args[messageIndex]))
	if !ok {
		return nil, FormatError("log/slog message must be a compile-time string constant")
	}
	var elements []ValueID
	if attrsIndex < len(args) {
		var valid bool
		elements, valid = staticSlogVariadicIR(function.Value(args[attrsIndex]), function, consumed)
		if !valid {
			return nil, FormatError("log/slog attributes must be a static variadic call-site literal")
		}
	}
	fields, err := parseSlogAttributesIR(elements, nil, function, analysis, consumed)
	if err != nil {
		return nil, err
	}
	site := &slogCallSite{
		site:       SlogSite{Level: level, Message: message},
		consumedIR: consumed,
	}
	var offset int
	for _, field := range fields {
		alignment := min(max(field.width, 1), 8)
		offset = alignTo(offset, alignment)
		field.field.Offset = uint16(16 + offset)
		site.site.Fields = append(site.site.Fields, field.field)
		site.fields = append(site.fields, field)
		offset += field.width
	}
	recordSize := alignTo(16+offset, 8)
	if recordSize > 4096 {
		return nil, FormatError("slog record is %d bytes; maximum is 4096 bytes", recordSize)
	}
	site.site.RecordSize = uint16(recordSize)
	return site, nil
}

func slogContextIsBackgroundIR(value *ValueIR) bool {
	value = slogUnboxIR(value, nil)
	if value == nil {
		return false
	}
	if value.IsNil() {
		return true
	}
	if value.Def == nil || value.Def.Operation != IROpCall || value.Def.Call == nil {
		return false
	}
	callee := value.Def.Call.ExternalFunction()
	return isExternalPackageFunction(callee, "context") && callee.Name == "Background" && len(value.Def.Call.Args) == 0
}

func slogConstantStringIR(value *ValueIR) (string, bool) {
	value = slogUnboxIR(value, nil)
	if value == nil || value.Kind != ValConst || value.Const == nil || value.Const.Kind() != constant.String {
		return "", false
	}
	return constant.StringVal(value.Const), true
}

func slogConstantIntIR(value *ValueIR) (int64, bool) {
	for value != nil && value.Def != nil && len(value.Def.Args) == 1 {
		switch value.Def.Operation {
		case IROpConvert, IROpChangeType:
			value = value.Function.Value(value.Def.Args[0])
		default:
			return constantInt64ValueIR(value)
		}
	}
	return constantInt64ValueIR(value)
}

func slogUnboxIR(value *ValueIR, consumed map[*InstructionIR]bool) *ValueIR {
	for value != nil && value.Def != nil && len(value.Def.Args) == 1 {
		switch value.Def.Operation {
		case IROpMakeInterface:
			if consumed != nil {
				consumed[value.Def] = true
			}
			value = value.Function.Value(value.Def.Args[0])
		case IROpChangeInterface, IROpChangeType, IROpConvert:
			value = value.Function.Value(value.Def.Args[0])
		default:
			return value
		}
	}
	return value
}

func staticSlogVariadicIR(value *ValueIR, function *FunctionIR, consumed map[*InstructionIR]bool) ([]ValueID, bool) {
	if function == nil {
		return nil, false
	}
	value = slogUnboxIR(value, consumed)
	if value == nil {
		return nil, false
	}
	if value.IsNil() {
		return nil, true
	}
	if value.Def == nil || value.Def.Operation != IROpSlice || len(value.Def.Args) != 4 {
		return nil, false
	}
	slice := value.Def
	base := slogSliceBackingIR(function.Value(slice.Args[0]))
	if base == nil || base.Def == nil || base.Def.Operation != IROpAlloc {
		return nil, false
	}
	pointer, ok := types.Unalias(base.Type).Underlying().(*types.Pointer)
	if !ok {
		return nil, false
	}
	array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array)
	if !ok {
		return nil, false
	}
	low, high := int64(0), array.Len()
	if slice.Args[1] != NoValue {
		var valid bool
		low, valid = slogConstantIntIR(function.Value(slice.Args[1]))
		if !valid {
			return nil, false
		}
	}
	if slice.Args[2] != NoValue {
		var valid bool
		high, valid = slogConstantIntIR(function.Value(slice.Args[2]))
		if !valid {
			return nil, false
		}
	}
	length := high - low
	if low < 0 || length < 0 || length > 256 || high > array.Len() {
		return nil, false
	}
	values := make([]ValueID, length)
	seen := make([]bool, length)
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpStore || len(instruction.Args) != 2 {
				continue
			}
			address := function.Value(instruction.Args[0])
			if address == nil || address.Def == nil || address.Def.Operation != IROpIndexAddr || len(address.Def.Args) != 2 {
				continue
			}
			if slogSliceBackingIR(function.Value(address.Def.Args[0])) != base {
				continue
			}
			position, valid := slogConstantIntIR(function.Value(address.Def.Args[1]))
			if !valid || position < low || position >= high {
				return nil, false
			}
			index := int(position - low)
			if seen[index] {
				return nil, false
			}
			stored := slogUnboxIR(function.Value(instruction.Args[1]), consumed)
			if stored == nil {
				return nil, false
			}
			values[index] = stored.ID
			seen[index] = true
			consumed[address.Def] = true
			consumed[instruction] = true
		}
	}
	for _, initialized := range seen {
		if !initialized {
			return nil, false
		}
	}
	consumed[slice] = true
	consumed[base.Def] = true
	return values, true
}

func slogSliceBackingIR(value *ValueIR) *ValueIR {
	for value != nil && value.Def != nil {
		switch value.Def.Operation {
		case IROpSlice:
			if len(value.Def.Args) != 4 {
				return value
			}
			value = value.Function.Value(value.Def.Args[0])
		case IROpChangeType, IROpConvert:
			if len(value.Def.Args) != 1 {
				return value
			}
			value = value.Function.Value(value.Def.Args[0])
		default:
			return value
		}
	}
	return value
}

func parseSlogAttributesIR(elements []ValueID, groups []string, function *FunctionIR, analysis *functionAnalysis, consumed map[*InstructionIR]bool) ([]slogFieldValue, error) {
	var fields []slogFieldValue
	for index := 0; index < len(elements); {
		value := slogUnboxIR(function.Value(elements[index]), consumed)
		if value != nil && value.Def != nil && value.Def.Operation == IROpCall && value.Def.Call != nil &&
			isSlogAttrConstructorIR(value.Def.Call.ExternalFunction()) {
			attribute, err := parseSlogConstructorIR(value.Def, groups, function, analysis, consumed)
			if err != nil {
				return nil, err
			}
			fields = append(fields, attribute...)
			index++
			continue
		}
		if index+1 >= len(elements) {
			return nil, FormatError("log/slog key-value arguments must be balanced")
		}
		key, ok := slogConstantStringIR(function.Value(elements[index]))
		if !ok {
			return nil, FormatError("log/slog attribute keys must be compile-time string constants")
		}
		field, err := makeSlogFieldIR(key, groups, slogUnboxIR(function.Value(elements[index+1]), consumed), analysis)
		if err != nil {
			return nil, err
		}
		fields = append(fields, field)
		index += 2
	}
	return fields, nil
}

func parseSlogConstructorIR(instruction *InstructionIR, groups []string, function *FunctionIR, analysis *functionAnalysis, consumed map[*InstructionIR]bool) ([]slogFieldValue, error) {
	if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil {
		return nil, FormatError("log/slog attribute constructor is missing from module IR")
	}
	callee := instruction.Call.ExternalFunction()
	args := instruction.Call.Args
	if !isSlogAttrConstructorIR(callee) || len(args) < 2 {
		return nil, FormatError("log/slog attribute constructor has invalid arguments")
	}
	key, ok := slogConstantStringIR(function.Value(args[0]))
	if !ok {
		return nil, FormatError("log/slog attribute keys must be compile-time string constants")
	}
	consumed[instruction] = true
	if callee.Name == "Group" {
		children, valid := staticSlogVariadicIR(function.Value(args[len(args)-1]), function, consumed)
		if !valid {
			return nil, FormatError("slog.Group attributes must be a static variadic call-site literal")
		}
		path := append(append([]string(nil), groups...), key)
		return parseSlogAttributesIR(children, path, function, analysis, consumed)
	}
	if len(args) != 2 {
		return nil, FormatError("log/slog.%s requires a key and value", callee.Name)
	}
	field, err := makeSlogFieldIR(key, groups, slogUnboxIR(function.Value(args[1]), consumed), analysis)
	if err != nil {
		return nil, err
	}
	return []slogFieldValue{field}, nil
}

func makeSlogFieldIR(key string, groups []string, value *ValueIR, analysis *functionAnalysis) (slogFieldValue, error) {
	if value == nil {
		return slogFieldValue{}, FormatError("log/slog attribute %q has no concrete value", key)
	}
	typ := types.Unalias(value.Type)
	field := SlogField{Key: key, GroupPath: append([]string(nil), groups...)}
	width := 0
	switch {
	case isBool(typ):
		field.Kind, width = "bool", 1
	case isTimeDurationType(typ):
		field.Kind, width = "duration", 8
	case isSyscallErrnoType(typ):
		field.Kind, width = "errno", 4
	case isCommType(typ):
		field.Kind, width = "comm", 16
	case isNetipAddrType(typ):
		field.Kind, width = "addr", 17
	case isNetipAddrPortType(typ):
		field.Kind, width = "addrport", 20
	case isStringType(typ):
		maximum, bounded := boundedStringLengthIR(value, analysis, make(map[*ValueIR]bool))
		if !bounded || maximum < 0 || maximum > 2048 {
			return slogFieldValue{}, FormatError("log/slog string attribute %q has no fixed bound of at most 2048 bytes", key)
		}
		field.Kind, field.Size, width = "string", uint16(maximum), 2+int(maximum)
	case isInteger(typ):
		size := scalarWidth(typ) / 8
		if size != 1 && size != 2 && size != 4 && size != 8 {
			return slogFieldValue{}, FormatError("log/slog integer attribute %q has unsupported width %d", key, size*8)
		}
		if isSigned(typ) {
			field.Kind = "int64"
		} else {
			field.Kind = "uint64"
		}
		width = size
	default:
		return slogFieldValue{}, FormatError("log/slog attribute %q has unsupported type %s", key, typ)
	}
	if field.Size == 0 {
		field.Size = uint16(width)
	}
	return slogFieldValue{field: field, valueID: value.ID, function: value.Function, width: width}, nil
}

func (b *backend) lowerSlogCall(call *InstructionIR, site *slogCallSite) error {
	if call == nil || site == nil || site.site.RecordSize < 16 || site.site.RecordSize > 4096 {
		return FormatError("log/slog call has no valid static record schema")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	skip := b.valueLabelIR(call.ID, "slog_disabled")
	full := b.valueLabelIR(call.ID, "slog_full")
	done := b.valueLabelIR(call.ID, "slog_done")
	b.emit(
		asm.Instruction{OpCode: asm.LoadImmOp(asm.DWord), Dst: asm.R1, Src: asm.PseudoMapValue, Constant: int64(b.slog.levelOffset)}.WithReference(".rodata.slog"),
		asm.LoadMem(asm.R1, asm.R1, 0, asm.Word),
		asm.LSh.Imm(asm.R1, 32),
		asm.ArSh.Imm(asm.R1, 32),
		asm.JSGT.Imm(asm.R1, site.site.Level, skip),
		asm.LoadMapPtr(asm.R1, 0).WithReference(".ruraq.slog"),
		asm.Mov.Imm(asm.R2, int32(site.site.RecordSize)),
		asm.Mov.Imm(asm.R3, 0),
		kernelHelperInstruction(asm.FnRingbufReserve),
		asm.JEq.Imm(asm.R0, 0, full),
		asm.Mov.Reg(asm.R8, asm.R0),
	)
	// Clear the fixed-size payload so padding and clipped string tails never
	// expose bytes from an older ring-buffer record.
	zeroLoop := b.valueLabelIR(call.ID, "slog_zero_loop")
	b.emit(asm.Mov.Reg(asm.R1, asm.R8), asm.Mov.Imm(asm.R2, int32(site.site.RecordSize/8)))
	b.mark(zeroLoop)
	b.emit(asm.StoreImm(asm.R1, 0, 0, asm.DWord), asm.Add.Imm(asm.R1, 8), asm.Sub.Imm(asm.R2, 1), asm.JGT.Imm(asm.R2, 0, zeroLoop))
	b.emit(
		kernelHelperInstruction(asm.FnKtimeGetNs),
		asm.StoreMem(asm.R8, 0, asm.R0, asm.DWord),
		asm.StoreImm(asm.R8, 8, int64(site.site.ID), asm.Half),
		asm.StoreImm(asm.R8, 10, 0, asm.Half),
		kernelHelperInstruction(asm.FnGetSmpProcessorId),
		asm.StoreMem(asm.R8, 12, asm.R0, asm.Word),
	)
	for _, field := range site.fields {
		if field.function == nil {
			return FormatError("log/slog field %q has no owning IR function", field.field.Key)
		}
		value := field.function.Value(field.valueID)
		if value == nil {
			return FormatError("log/slog field %q has no IR value", field.field.Key)
		}
		offset := int16(field.field.Offset)
		switch field.field.Kind {
		case "string":
			maximum := int64(field.field.Size)
			lengthReady := b.valueLabelIR(call.ID, fmt.Sprintf("slog_string_len_%d", offset))
			if err := b.loadStringLength(value, asm.R1); err != nil {
				return err
			}
			b.emit(asm.JLE.Imm(asm.R1, int32(maximum), lengthReady), asm.StoreImm(asm.R8, 10, 1, asm.Half))
			b.mark(lengthReady)
			if err := b.loadStringLength(value, asm.R2); err != nil {
				return err
			}
			within := b.valueLabelIR(call.ID, fmt.Sprintf("slog_string_bound_%d", offset))
			b.emit(asm.JLE.Imm(asm.R2, int32(maximum), within), asm.Mov.Imm(asm.R2, int32(maximum)))
			b.mark(within)
			b.emit(asm.StoreMem(asm.R8, offset, asm.R2, asm.Half))
			if maximum > 0 {
				if err := b.loadIR(value.ID, asm.R1); err != nil {
					return err
				}
				for index := int64(0); index < maximum; index++ {
					next := b.valueLabelIR(call.ID, fmt.Sprintf("slog_string_next_%d_%d", offset, index))
					b.emit(asm.JLE.Imm(asm.R2, int32(index), next), asm.LoadMem(asm.R0, asm.R1, int16(index), asm.Byte), asm.StoreMem(asm.R8, offset+2+int16(index), asm.R0, asm.Byte))
					b.mark(next)
				}
			}
		case "comm":
			if err := b.storeSlogAggregateBytes(value, asm.R8, offset, 16); err != nil {
				return err
			}
		case "addr", "addrport":
			if err := b.storeSlogAddress(value, asm.R8, offset, field.field.Kind == "addrport"); err != nil {
				return err
			}
		default:
			if err := b.loadIR(value.ID, asm.R0); err != nil {
				return err
			}
			b.normalize(asm.R0, value.Type)
			b.emit(asm.StoreMem(asm.R8, offset, asm.R0, asmSize(field.width)))
		}
	}
	b.emit(asm.Mov.Reg(asm.R1, asm.R8), asm.Mov.Imm(asm.R2, 0), kernelHelperInstruction(asm.FnRingbufSubmit), asm.Ja.Label(done))
	b.mark(full)
	b.emit(
		asm.Instruction{OpCode: asm.LoadImmOp(asm.DWord), Dst: asm.R1, Src: asm.PseudoMapValue, Constant: int64(b.slog.droppedOffset)}.WithReference(".bss"),
		asm.Mov.Imm(asm.R2, 1),
		asm.StoreXAdd(asm.R1, asm.R2, asm.DWord),
		asm.Ja.Label(done),
	)
	b.mark(skip)
	b.emit(asm.Ja.Label(done))
	b.mark(done)
	return nil
}

func (b *backend) storeSlogAggregateBytes(value *ValueIR, destination asm.Register, offset int16, size int) error {
	if err := b.loadAggregateAddress(value, asm.R1); err != nil {
		return err
	}
	for index := 0; index < size; index++ {
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(index), asm.Byte), asm.StoreMem(destination, offset+int16(index), asm.R0, asm.Byte))
	}
	return nil
}

func (b *backend) storeSlogAddress(value *ValueIR, destination asm.Register, offset int16, withPort bool) error {
	if err := b.loadAggregateAddress(value, asm.R1); err != nil {
		return err
	}
	for index := 0; index < 16; index++ {
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(index), asm.Byte), asm.StoreMem(destination, offset+int16(index), asm.R0, asm.Byte))
	}
	b.emit(asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte))
	isV4 := b.newLabel("slog_addr_v4")
	familyDone := b.newLabel("slog_addr_family_done")
	b.emit(asm.JEq.Imm(asm.R0, netipKindV4, isV4), asm.StoreImm(destination, offset+16, 6, asm.Byte), asm.Ja.Label(familyDone))
	b.mark(isV4)
	b.emit(asm.StoreImm(destination, offset+16, 4, asm.Byte))
	b.mark(familyDone)
	if withPort {
		b.emit(asm.LoadMem(asm.R0, asm.R1, netipPortOffset, asm.Half), asm.StoreMem(destination, offset+18, asm.R0, asm.Half))
	}
	return nil
}


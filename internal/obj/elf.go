// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package obj

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"io"
	stdmaps "maps"
	"math"
	"slices"
	"sort"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
)

const (
	ELFHeaderSize  = 64
	ELFSectionSize = 64
	ELFSymbolSize  = 24
	ELFRelSize     = 16

	BPFRel64_32   = 10
	BPFRel64_64   = 1
	BPFRel64Abs64 = 2

	StructOpsLinkSection = ".struct_ops.link"
	StructOpsMapName     = "ruraq_ops"
)

// Section describes one raw ELF section being assembled into a BPF object.
type Section struct {
	Name      string
	Type      elf.SectionType
	Flags     elf.SectionFlag
	Data      []byte
	Size      uint64
	Align     uint64
	Link      uint32
	Info      uint32
	EntrySize uint64
	Offset    uint64
}

// Function describes one compiled BPF function or subprogram emitted into an ELF.
type Function struct {
	Name         string
	Symbol       string
	Section      string
	Value        uint64
	Code         []byte
	Instructions asm.Instructions
	Source       SourceLocation
	Global       bool
}

// Program describes one entry program and its metadata for ELF object assembly.
type Program struct {
	Program         *ebpf.ProgramSpec
	HasContract     bool
	StructOpsTable  string
	FunctionSymbols []string
	DataSections    []DataSection
	IncludeBTF      bool
	CORERelocations []CORERelocation
	BTFTypes        []btf.Type
	BTFSources      map[string]SourceLocation
	StructOps       *btf.Struct
	SlogSites       []SlogSite
}

// Relocation describes one SHT_REL entry in a BPF ELF object.
type Relocation struct {
	Offset      uint64
	SymbolIndex uint32
	TypeID      uint32
}

// MapSymbol describes one map symbol emitted into the .maps section.
type MapSymbol struct {
	Name   string
	Offset uint64
	Size   uint64
}

// StructOpsReloc records a callback relocation inside a .struct_ops.link table.
type StructOpsReloc struct {
	MemberOffset uint64
	EntryName    string
}

// StructOpsTableEmission describes one struct_ops callback table to emit into
// .struct_ops.link along with its BTF struct and callback relocations.
type StructOpsTableEmission struct {
	MapName   string
	BTFStruct *btf.Struct
	Offset    uint32
	Relocs    []StructOpsReloc
}

// GPLCompatibleLicense reports whether license is recognized by the Linux
// kernel BPF verifier as GPL-compatible.
func GPLCompatibleLicense(license string) bool {
	switch license {
	case "GPL", "GPL v2", "GPL and additional rights", "Dual BSD/GPL", "Dual MIT/GPL", "Dual MPL/GPL":
		return true
	default:
		return false
	}
}

// ValidateKernelHelperLicense verifies that GPL-only helpers, kfuncs, and
// netfilter packet reads are only emitted in objects with a GPL-compatible license.
func ValidateKernelHelperLicense(instructions asm.Instructions, relocations []CORERelocation, license string) error {
	if GPLCompatibleLicense(license) {
		return nil
	}
	for _, relocation := range relocations {
		if relocation.TargetType == NetfilterPacketProjection.Root {
			return diag.Errorf("Netfilter kernel packet reads require a GPL-compatible BPF object license")
		}
	}
	for _, instruction := range instructions {
		// Linux's verifier requires a GPL-compatible license for every kfunc.
		if instruction.IsKfuncCall() {
			return diag.Errorf("%s requires a GPL-compatible BPF object license", instruction.Reference())
		}
		if !instruction.IsBuiltinCall() {
			continue
		}
		helper := asm.BuiltinFunc(instruction.Constant)
		switch helper {
		case asm.FnGetCurrentTaskBtf, asm.FnTaskPtRegs, asm.FnTracePrintk, asm.FnTimerInit, asm.FnTimerSetCallback, asm.FnTimerStart,
			asm.FnProbeReadKernel, asm.FnProbeReadUser, asm.FnTaskStorageGet, asm.FnTaskStorageDelete:
			return diag.Errorf("%s requires a GPL-compatible BPF object license", helper)
		}
	}
	return nil
}

func collectSlogSites(programs []Program) ([]SlogSite, error) {
	slogByID := make(map[uint16]SlogSite)
	var sites []SlogSite
	for _, item := range programs {
		if !item.HasContract || item.Program == nil {
			continue
		}
		for _, site := range item.SlogSites {
			if previous, ok := slogByID[site.ID]; ok {
				if !EqualSlogSite(previous, site) {
					return nil, diag.Errorf("ruraq: slog site ID %d identifies more than one call site", site.ID)
				}
				continue
			}
			slogByID[site.ID] = site
			sites = append(sites, site)
		}
	}
	if len(sites) == 0 {
		return nil, nil
	}
	sort.Slice(sites, func(i, j int) bool { return sites[i].ID < sites[j].ID })
	return sites, nil
}

func buildStructOpsTables(programs []Program, objectMaps map[string]*ebpf.MapSpec) ([]StructOpsTableEmission, *btf.Datasec, error) {
	type tableBuilder struct {
		mapName string
		btfName string
		members []btf.Member
		relocs  []StructOpsReloc
	}
	builders := make(map[string]*tableBuilder)
	var order []string
	for _, item := range programs {
		if item.Program == nil || item.Program.Type != ebpf.StructOps {
			continue
		}
		if item.StructOps == nil || len(item.StructOps.Members) != 1 {
			return nil, nil, diag.Errorf("ruraq: struct_ops requires a resolved callback member")
		}
		tableName := StructOpsMapName
		if item.StructOpsTable != "" {
			tableName = item.StructOpsTable
		}
		b := builders[tableName]
		if b == nil {
			if _, exists := objectMaps[tableName]; exists {
				return nil, nil, diag.Errorf("ruraq: map name %q is reserved by struct_ops table", tableName)
			}
			b = &tableBuilder{mapName: tableName, btfName: item.StructOps.Name}
			builders[tableName] = b
			order = append(order, tableName)
		}
		if b.btfName != item.StructOps.Name {
			return nil, nil, diag.Errorf("ruraq: struct_ops table %q has conflicting BTF types %q and %q", tableName, b.btfName, item.StructOps.Name)
		}
		member := item.StructOps.Members[0]
		memberOffsetBytes := uint64(len(b.members) * 8)
		member.Offset = btf.Bits(memberOffsetBytes * 8)
		b.members = append(b.members, member)
		b.relocs = append(b.relocs, StructOpsReloc{
			MemberOffset: memberOffsetBytes,
			EntryName:    item.Program.Name,
		})
	}
	if len(order) == 0 {
		return nil, nil, nil
	}
	slices.Sort(order)
	tables := make([]StructOpsTableEmission, 0, len(order))
	var vars []btf.VarSecinfo
	var currentOffset uint32
	for _, name := range order {
		b := builders[name]
		size := uint32(len(b.members) * 8)
		st := &btf.Struct{
			Name:    b.btfName,
			Size:    size,
			Members: b.members,
		}
		tables = append(tables, StructOpsTableEmission{
			MapName:   b.mapName,
			BTFStruct: st,
			Offset:    currentOffset,
			Relocs:    b.relocs,
		})
		vars = append(vars, btf.VarSecinfo{
			Type:   &btf.Var{Name: b.mapName, Type: st, Linkage: btf.GlobalVar},
			Offset: currentOffset,
			Size:   size,
		})
		currentOffset += size
	}
	datasec := &btf.Datasec{
		Name: StructOpsLinkSection,
		Size: currentOffset,
		Vars: vars,
	}
	return tables, datasec, nil
}

// MergeDataSections merges and validates data sections across all programs in an object.
func MergeDataSections(programs []Program) ([]DataSection, error) {
	merged := make(map[string]DataSection)
	for _, program := range programs {
		for _, section := range program.DataSections {
			section = NormalizeDataSection(section)
			if !ValidDataSectionName(section.Name) {
				return nil, diag.Errorf("ruraq: unsupported data section %q", section.Name)
			}
			if SectionSize(section) == 0 || section.NoBits && len(section.Data) != 0 || !section.NoBits && uint64(len(section.Data)) != SectionSize(section) {
				return nil, diag.Errorf("ruraq: data section %s is empty", section.Name)
			}
			if previous, exists := merged[section.Name]; exists {
				if !EqualDataSections(previous, section) {
					return nil, diag.Errorf("ruraq: data section %q has conflicting contents", section.Name)
				}
				continue
			}
			section.Data = append([]byte(nil), section.Data...)
			merged[section.Name] = section
		}
	}

	sections := make([]DataSection, 0, len(merged))
	for _, section := range merged {
		sections = append(sections, section)
	}
	sort.Slice(sections, func(i, j int) bool { return sections[i].Name < sections[j].Name })
	return sections, nil
}

// NormalizeDataSectionMaps updates map specs and map descriptors for global
// data sections (.data, .rodata, .bss).
func NormalizeDataSectionMaps(maps map[string]*ebpf.MapSpec, descs map[string]MapDescriptor, sections []DataSection) (map[string]*ebpf.MapSpec, map[string]MapDescriptor, error) {
	resultMaps := make(map[string]*ebpf.MapSpec, len(maps))
	for name, spec := range maps {
		resultMaps[name] = spec.Copy()
	}
	resultDescs := make(map[string]MapDescriptor, len(descs))
	for name, desc := range descs {
		resultDescs[name] = desc
	}
	if len(resultMaps) != len(resultDescs) {
		return nil, nil, diag.Errorf("ruraq: map specs and map metadata differ in size")
	}
	for _, section := range sections {
		data := section.Data
		if SectionSize(section) == 0 || section.NoBits && len(data) != 0 || !section.NoBits && uint64(len(data)) != SectionSize(section) {
			return nil, nil, diag.Errorf("ruraq: build %s: data section is empty", section.Name)
		}
		spec := resultMaps[section.Name]
		desc, ok := resultDescs[section.Name]
		if spec == nil || !ok || !desc.DataSection {
			return nil, nil, diag.Errorf("ruraq: %s data section has no matching map metadata", section.Name)
		}
		if SectionSize(section) > uint64(^uint32(0)) {
			return nil, nil, diag.Errorf("ruraq: %s data exceeds the map value limit", section.Name)
		}
		const readonlyProgram = uint32(1 << 7)
		spec.ValueSize = uint32(SectionSize(section))
		spec.MaxEntries = 1
		spec.Contents = nil
		if !section.NoBits {
			spec.Contents = []ebpf.MapKV{{Key: uint32(0), Value: data}}
		}
		if strings.HasPrefix(section.Name, ".rodata") {
			spec.Flags |= readonlyProgram
		} else {
			spec.Flags &^= readonlyProgram
		}
		desc.MaxEntries = 1
		resultDescs[section.Name] = desc
	}
	return resultMaps, resultDescs, nil
}

// WriteELFObject writes a Cilium and libbpf compatible ELF object for one
// program, its maps, and its BPF subprograms.
func WriteELFObject(program *ebpf.ProgramSpec, hasContract bool, structOpsTable string, functionSymbols []string, maps map[string]*ebpf.MapSpec, mapDescs map[string]MapDescriptor, dataSections []DataSection, byteOrder binary.ByteOrder, includeBTF bool, coreRelocations []CORERelocation, btfTypes []btf.Type, btfSources map[string]SourceLocation, sourcePackagePath string, structOps *btf.Struct, slogSiteLists ...[]SlogSite) ([]byte, error) {
	var slogSites []SlogSite
	if len(slogSiteLists) != 0 {
		slogSites = slogSiteLists[0]
	}
	return WriteELFPrograms([]Program{{
		Program:         program,
		HasContract:     hasContract,
		StructOpsTable:  structOpsTable,
		FunctionSymbols: functionSymbols,
		DataSections:    dataSections,
		IncludeBTF:      includeBTF,
		CORERelocations: coreRelocations,
		BTFTypes:        btfTypes,
		BTFSources:      btfSources,
		StructOps:       structOps,
		SlogSites:       slogSites,
	}}, maps, mapDescs, byteOrder, includeBTF, sourcePackagePath)
}

// WriteELFPrograms writes a Cilium and libbpf compatible ELF object for one or
// more programs, their shared maps, data sections, and BTF/CO-RE metadata.
func WriteELFPrograms(programs []Program, maps map[string]*ebpf.MapSpec, mapDescs map[string]MapDescriptor, byteOrder binary.ByteOrder, includeBTF bool, sourcePackagePath string) ([]byte, error) {
	if len(programs) == 0 {
		return nil, diag.Errorf("ruraq: object has no programs")
	}
	if programs[0].Program == nil {
		return nil, diag.Errorf("ruraq: cannot write an empty program object")
	}
	if len(maps) != len(mapDescs) {
		return nil, diag.Errorf("ruraq: map specs and map metadata differ in size")
	}
	license := programs[0].Program.License
	if strings.ContainsRune(license, '\x00') {
		return nil, diag.Errorf("ruraq: license contains a NUL byte")
	}

	sectionOrder := make([]string, 0, len(programs))
	sectionSet := make(map[string]struct{}, len(programs))
	programNames := make(map[string]struct{}, len(programs))
	var functions []Function
	var allCoreRelocations []CORERelocation
	var allBTFTypes []btf.Type
	btfFuncsByName := make(map[string]*btf.Func)
	for _, item := range programs {
		for _, typ := range item.BTFTypes {
			if fn, ok := typ.(*btf.Func); ok && fn.Name != "" {
				btfFuncsByName[fn.Name] = fn
			}
		}
	}
	dataSections, err := MergeDataSections(programs)
	if err != nil {
		return nil, err
	}
	objectMaps, objectMapDescs, err := NormalizeDataSectionMaps(maps, mapDescs, dataSections)
	if err != nil {
		return nil, err
	}
	structOpsTables, structOpsDatasec, err := buildStructOpsTables(programs, objectMaps)
	if err != nil {
		return nil, err
	}
	if structOpsDatasec != nil {
		allBTFTypes = append(allBTFTypes, structOpsDatasec)
		includeBTF = true
	}
	dataBTFTypes, err := BuildDataSectionBTF(dataSections)
	if err != nil {
		return nil, err
	}
	if len(dataBTFTypes) != 0 {
		allBTFTypes = append(allBTFTypes, dataBTFTypes...)
		includeBTF = true
	}
	for _, item := range programs {
		program := item.Program
		if program == nil || len(program.Instructions) == 0 {
			return nil, diag.Errorf("ruraq: cannot write an empty program object")
		}
		if program.License != license {
			return nil, diag.Errorf("ruraq: programs in one ELF must use the same license")
		}
		if program.Type == ebpf.LSM && !GPLCompatibleLicense(program.License) {
			return nil, diag.Errorf("ruraq: LSM programs require a GPL-compatible BPF object license")
		}
		if program.Type == ebpf.StructOps {
			if !GPLCompatibleLicense(program.License) {
				return nil, diag.Errorf("ruraq: struct_ops requires a GPL-compatible BPF object license")
			}
		}
		if err := ValidateKernelHelperLicense(program.Instructions, item.CORERelocations, program.License); err != nil {
			return nil, err
		}
		isTextLibrary := program.SectionName == ".text" && !item.HasContract
		if program.SectionName == "" || (program.SectionName == ".text" && item.HasContract) {
			return nil, diag.Errorf("ruraq: program section is empty or reserved")
		}
		if len(item.FunctionSymbols) == 0 {
			return nil, diag.Errorf("ruraq: object has no entry function symbol")
		}
		entryName := program.Name
		if isTextLibrary && entryName == "" {
			entryName = item.FunctionSymbols[0]
		}
		if strings.ContainsRune(entryName, '\x00') || entryName == "" {
			return nil, diag.Errorf("ruraq: program name is empty or contains a NUL byte")
		}
		if _, exists := programNames[entryName]; exists {
			return nil, diag.Errorf("ruraq: duplicate program name %q", entryName)
		}
		programNames[entryName] = struct{}{}
		if !isTextLibrary {
			if _, exists := sectionSet[program.SectionName]; !exists {
				sectionSet[program.SectionName] = struct{}{}
				sectionOrder = append(sectionOrder, program.SectionName)
			}
		}
		part, err := SplitObjectFunctions(program.Instructions, item.FunctionSymbols, entryName, item.BTFSources)
		if err != nil {
			return nil, err
		}
		for index := range part {
			if index == 0 {
				part[index].Section = program.SectionName
			} else {
				part[index].Section = ".text"
			}
			isHookEntry := index == 0 && !isTextLibrary
			part[index].Global = resolveFunctionGlobal(part[index], isHookEntry, btfFuncsByName)
		}
		functions = append(functions, part...)
		allCoreRelocations = append(allCoreRelocations, item.CORERelocations...)
		allBTFTypes = append(allBTFTypes, item.BTFTypes...)
		includeBTF = includeBTF || item.IncludeBTF
	}

	sectionCode := make(map[string][]byte, len(sectionOrder)+1)
	sectionOffsets := make(map[string]uint64, len(sectionOrder)+1)
	seenFunctionSymbols := make(map[string]struct{}, len(functions))
	for index := range functions {
		function := &functions[index]
		if _, exists := seenFunctionSymbols[function.Symbol]; exists {
			return nil, diag.Errorf("ruraq: duplicate object function symbol %q", function.Symbol)
		}
		seenFunctionSymbols[function.Symbol] = struct{}{}
		function.Value = sectionOffsets[function.Section]
		sectionOffsets[function.Section] += function.Instructions.Size()
	}

	mapData, mapSymbols, err := EncodeMapDefinitions(objectMapDescs, sourcePackagePath)
	if err != nil {
		return nil, diag.Wrap("ruraq: encode BTF map definitions", err)
	}
	kfuncSet := make(map[string]struct{})
	for _, item := range programs {
		for _, name := range ReferencedKfuncNames(item.Program.Instructions) {
			kfuncSet[name] = struct{}{}
		}
	}
	kfuncNames := slices.Sorted(stdmaps.Keys(kfuncSet))
	layout := planELFSymbolLayout(functions, dataSections, mapSymbols, kfuncNames, structOpsTables)
	sectionRelocations := make(map[string][]Relocation, len(sectionOrder)+1)
	var metadataSections []Section
	localTypeIDs := make(map[string]uint32)
	if len(allCoreRelocations) != 0 && !includeBTF {
		return nil, diag.Errorf("ruraq: CO-RE relocations require BTF metadata")
	}
	if includeBTF {
		btfData, extData, resolvedTypeIDs, err := BuildBTFObjectSections(functions, allCoreRelocations, allBTFTypes, kfuncNames, objectMapDescs, byteOrder, sourcePackagePath)
		if err != nil {
			return nil, diag.Wrap("ruraq: generate BTF metadata", err)
		}
		localTypeIDs = resolvedTypeIDs
		metadataSections = append(metadataSections,
			Section{Name: ".BTF", Type: elf.SHT_PROGBITS, Data: btfData, Align: 4},
			Section{Name: ".BTF.ext", Type: elf.SHT_PROGBITS, Data: extData, Align: 4},
		)
	}
	if err := applyLocalTypeIDRelocations(programs, functions, allCoreRelocations, localTypeIDs); err != nil {
		return nil, err
	}
	funcTargets := make(map[string]functionRelocTarget, len(functions))
	for _, function := range functions {
		if function.Global {
			funcTargets[function.Symbol] = functionRelocTarget{
				SymbolIndex: layout.functionSymbolIndexes[function.Symbol],
				Value:       function.Value,
				Local:       false,
			}
		} else {
			funcTargets[function.Symbol] = functionRelocTarget{
				SymbolIndex: layout.codeSectionSymbolIndexes[function.Section],
				Value:       function.Value,
				Local:       true,
			}
		}
	}
	entrySymbol := ""
	if functions[0].Section != ".text" {
		entrySymbol = functions[0].Symbol
	}
	for index := range functions {
		function := &functions[index]
		var relocations []Relocation
		function.Code, relocations, err = marshalObjectFunction(*function, funcTargets, layout.mapSymbolIndexes, layout.dataSymbolIndexes, layout.kfuncSymbolIndexes, entrySymbol, function.Value, byteOrder)
		if err != nil {
			return nil, diag.Wrap(fmt.Sprintf("ruraq: encode function %s", function.Name), err)
		}
		sectionCode[function.Section] = append(sectionCode[function.Section], function.Code...)
		sectionRelocations[function.Section] = append(sectionRelocations[function.Section], relocations...)
	}
	object, err := buildELFPrograms(programs, functions, layout, sectionOrder, sectionCode, sectionRelocations, mapData, mapSymbols, dataSections, kfuncNames, metadataSections, byteOrder, structOpsTables)
	if err != nil {
		return nil, err
	}
	wantPrograms := make(map[string]*ebpf.ProgramSpec, len(programs))
	for _, item := range programs {
		if item.Program.SectionName != ".text" {
			wantPrograms[item.Program.Name] = item.Program
		}
	}
	wantObjectMaps := expectedCiliumObjectMaps(objectMaps, objectMapDescs, dataSections, layout.dataSymbolIndexes, sectionRelocations)
	for _, tbl := range structOpsTables {
		wantObjectMaps[tbl.MapName] = &ebpf.MapSpec{
			Type: ebpf.StructOpsMap, KeySize: 4, ValueSize: tbl.BTFStruct.Size, MaxEntries: 1, Flags: BPFFlagLink,
		}
	}
	if err := ValidateCiliumProgramsObject(object, wantPrograms, wantObjectMaps); err != nil {
		return nil, err
	}
	return object, nil
}

func resolveFunctionGlobal(fn Function, isHookEntry bool, btfFuncs map[string]*btf.Func) bool {
	if fn.Global {
		return true
	}
	if len(fn.Instructions) > 0 {
		if metadata := btf.FuncMetadata(&fn.Instructions[0]); metadata != nil {
			if metadata.Linkage == btf.GlobalFunc {
				return true
			}
			if metadata.Linkage == btf.StaticFunc {
				return isHookEntry
			}
		}
	}
	if btfFunc := btfFuncs[fn.Name]; btfFunc != nil {
		if btfFunc.Linkage == btf.GlobalFunc {
			return true
		}
		if btfFunc.Linkage == btf.StaticFunc {
			return isHookEntry
		}
	}
	if btfFunc := btfFuncs[fn.Symbol]; btfFunc != nil {
		if btfFunc.Linkage == btf.GlobalFunc {
			return true
		}
		if btfFunc.Linkage == btf.StaticFunc {
			return isHookEntry
		}
	}
	return isHookEntry
}

type elfSymbolLayout struct {
	codeSectionSymbols       []string
	localFunctions           []int
	globalFunctions          []int
	dataSymbolIndexes        map[string]uint32
	codeSectionSymbolIndexes map[string]uint32
	functionSymbolIndexes    map[string]uint32
	functionSymbolByName     map[string]uint32
	mapSymbolIndexes         map[string]uint32
	kfuncSymbolIndexes       map[string]uint32
	shInfo                   uint32
	dataVariableCount        int
	symbolCount              int
}

func planELFSymbolLayout(functions []Function, dataSections []DataSection, mapSymbols []MapSymbol, kfuncNames []string, structOpsTables []StructOpsTableEmission) elfSymbolLayout {
	layout := elfSymbolLayout{
		dataSymbolIndexes:        make(map[string]uint32, len(dataSections)),
		codeSectionSymbolIndexes: make(map[string]uint32),
		functionSymbolIndexes:    make(map[string]uint32, len(functions)),
		functionSymbolByName:     make(map[string]uint32, len(functions)),
		mapSymbolIndexes:         make(map[string]uint32, len(mapSymbols)),
		kfuncSymbolIndexes:       make(map[string]uint32, len(kfuncNames)),
	}
	for index, fn := range functions {
		if fn.Global {
			layout.globalFunctions = append(layout.globalFunctions, index)
		} else {
			layout.localFunctions = append(layout.localFunctions, index)
		}
	}

	// Slot 0 is STN_UNDEF; slots 1..S are STB_LOCAL STT_SECTION symbols for
	// data and code sections needing relocations.
	next := uint32(1)
	for _, section := range dataSections {
		layout.dataSymbolIndexes[section.Name] = next
		layout.dataVariableCount += len(section.Variables)
		next++
	}
	for _, fnIndex := range layout.localFunctions {
		sectionName := functions[fnIndex].Section
		if _, exists := layout.codeSectionSymbolIndexes[sectionName]; exists {
			continue
		}
		layout.codeSectionSymbols = append(layout.codeSectionSymbols, sectionName)
		layout.codeSectionSymbolIndexes[sectionName] = next
		next++
	}

	// Slots S+1..S+L are STB_LOCAL STT_FUNC private helper functions.
	for _, fnIndex := range layout.localFunctions {
		fn := functions[fnIndex]
		layout.functionSymbolIndexes[fn.Symbol] = next
		layout.functionSymbolByName[fn.Name] = next
		next++
	}

	// ELF64 SHT_SYMTAB invariant: sh_info is the index of the first non-local symbol.
	layout.shInfo = next

	// Slots sh_info.. are STB_GLOBAL symbols: data variables, global functions,
	// maps, kfunc externs, and struct_ops tables.
	next += uint32(layout.dataVariableCount)
	for _, fnIndex := range layout.globalFunctions {
		fn := functions[fnIndex]
		layout.functionSymbolIndexes[fn.Symbol] = next
		layout.functionSymbolByName[fn.Name] = next
		next++
	}
	for _, symbol := range mapSymbols {
		layout.mapSymbolIndexes[symbol.Name] = next
		next++
	}
	for _, name := range kfuncNames {
		layout.kfuncSymbolIndexes[name] = next
		next++
	}
	next += uint32(len(structOpsTables))
	layout.symbolCount = int(next)
	return layout
}

// expectedCiliumObjectMaps returns maps the ELF reader materializes. Explicit
// BPF maps are represented in .maps. Data sections are materialized when they
// have a variable symbol or a relocation from program code; unreferenced
// anonymous sections are discarded by the Cilium ELF reader.
func expectedCiliumObjectMaps(maps map[string]*ebpf.MapSpec, descs map[string]MapDescriptor, dataSections []DataSection, dataSectionSymbols map[string]uint32, relocations map[string][]Relocation) map[string]*ebpf.MapSpec {
	referencedSymbols := make(map[uint32]bool)
	for _, sectionRelocations := range relocations {
		for _, relocation := range sectionRelocations {
			referencedSymbols[relocation.SymbolIndex] = true
		}
	}
	dataSectionsByName := make(map[string]DataSection, len(dataSections))
	for _, section := range dataSections {
		dataSectionsByName[section.Name] = section
	}

	want := make(map[string]*ebpf.MapSpec, len(maps))
	for name, spec := range maps {
		desc, ok := descs[name]
		if !ok {
			continue
		}
		if !desc.DataSection {
			want[name] = spec
			continue
		}
		section := dataSectionsByName[name]
		if len(section.Variables) != 0 || referencedSymbols[dataSectionSymbols[name]] {
			want[name] = spec
		}
	}
	return want
}

func applyLocalTypeIDRelocations(programs []Program, functions []Function, relocations []CORERelocation, localTypeIDs map[string]uint32) error {
	for _, relocation := range relocations {
		if !relocation.UsesTypeIDImmediate() {
			continue
		}
		localTypeID, ok := localTypeIDs[relocation.Symbol]
		if !ok || localTypeID == 0 {
			return diag.Errorf("ruraq: local type-ID relocation %q has no BTF type ID", relocation.Symbol)
		}
		functionMatches := 0
		for functionIndex := range functions {
			for instructionIndex := range functions[functionIndex].Instructions {
				instruction := &functions[functionIndex].Instructions[instructionIndex]
				if instruction.Symbol() != relocation.Symbol {
					continue
				}
				if !instruction.OpCode.IsDWordLoad() {
					return diag.Errorf("ruraq: local type-ID relocation %q does not name a 64-bit immediate load", relocation.Symbol)
				}
				instruction.Constant = int64(localTypeID)
				functionMatches++
			}
		}
		if functionMatches != 1 {
			return diag.Errorf("ruraq: local type-ID relocation %q names %d object instructions, want one", relocation.Symbol, functionMatches)
		}
		programMatches := 0
		for _, program := range programs {
			for instructionIndex := range program.Program.Instructions {
				instruction := &program.Program.Instructions[instructionIndex]
				if instruction.Symbol() != relocation.Symbol {
					continue
				}
				instruction.Constant = int64(localTypeID)
				programMatches++
			}
		}
		if programMatches != 1 {
			return diag.Errorf("ruraq: local type-ID relocation %q appears in %d program instruction streams, want one", relocation.Symbol, programMatches)
		}
	}
	return nil
}

// ReferencedKfuncNames returns the sorted, deduplicated kfunc symbol names
// referenced by instructions.
func ReferencedKfuncNames(instructions asm.Instructions) []string {
	set := make(map[string]struct{})
	for _, instruction := range instructions {
		if instruction.IsKfuncCall() && instruction.Reference() != "" {
			set[instruction.Reference()] = struct{}{}
		}
	}
	return slices.Sorted(stdmaps.Keys(set))
}

// SplitObjectFunctions partitions a flat instruction stream into entry and
// subprogram Function slices according to symbols.
func SplitObjectFunctions(instructions asm.Instructions, symbols []string, entryName string, btfSources map[string]SourceLocation) ([]Function, error) {
	known := make(map[string]struct{}, len(symbols))
	for index, symbol := range symbols {
		if symbol == "" {
			return nil, diag.Errorf("ruraq: empty function symbol at index %d", index)
		}
		if _, exists := known[symbol]; exists {
			return nil, diag.Errorf("ruraq: duplicate function symbol %q", symbol)
		}
		known[symbol] = struct{}{}
	}

	starts := make([]int, 0, len(symbols))
	startByName := make(map[string]int, len(symbols))
	for index, instruction := range instructions {
		if _, ok := known[instruction.Symbol()]; !ok {
			continue
		}
		name := instruction.Symbol()
		if _, exists := startByName[name]; exists {
			return nil, diag.Errorf("ruraq: function symbol %q occurs more than once", name)
		}
		startByName[name] = index
		starts = append(starts, index)
	}
	if len(starts) != len(symbols) {
		return nil, diag.Errorf("ruraq: instruction stream has %d function symbols, expected %d", len(starts), len(symbols))
	}
	for _, name := range symbols {
		if _, ok := startByName[name]; !ok {
			return nil, diag.Errorf("ruraq: function symbol %q is missing from instruction stream", name)
		}
	}
	if startByName[symbols[0]] != 0 {
		return nil, diag.Errorf("ruraq: entry function is not first in instruction stream")
	}
	for index := 1; index < len(starts); index++ {
		if starts[index-1] >= starts[index] {
			return nil, diag.Errorf("ruraq: function symbols are not ordered in instruction stream")
		}
	}

	endByName := make(map[string]int, len(symbols))
	for index, start := range starts {
		end := len(instructions)
		if index+1 < len(starts) {
			end = starts[index+1]
		}
		endByName[instructions[start].Symbol()] = end
	}

	functions := make([]Function, len(symbols))
	for index, name := range symbols {
		start := startByName[name]
		end := endByName[name]
		functions[index] = Function{
			Name:         name,
			Symbol:       name,
			Instructions: instructions[start:end],
			Source:       btfSources[name],
		}
	}
	functions[0].Name = entryName
	return functions, nil
}

type functionRelocTarget struct {
	SymbolIndex uint32
	Value       uint64
	Local       bool
}

// MarshalObjectFunction encodes one Function's BPF instructions and collects
// its ELF relocations.
func MarshalObjectFunction(function Function, functionIndexes map[string]uint32, functionValues map[string]uint64, mapSymbols, dataSymbols, kfuncSymbols map[string]uint32, entrySymbol string, sectionOffset uint64, byteOrder binary.ByteOrder) ([]byte, []Relocation, error) {
	funcTargets := make(map[string]functionRelocTarget, len(functionIndexes))
	for symbol, index := range functionIndexes {
		funcTargets[symbol] = functionRelocTarget{
			SymbolIndex: index,
			Value:       functionValues[symbol],
			Local:       false,
		}
	}
	return marshalObjectFunction(function, funcTargets, mapSymbols, dataSymbols, kfuncSymbols, entrySymbol, sectionOffset, byteOrder)
}

func marshalObjectFunction(function Function, funcTargets map[string]functionRelocTarget, mapSymbols, dataSymbols, kfuncSymbols map[string]uint32, entrySymbol string, sectionOffset uint64, byteOrder binary.ByteOrder) ([]byte, []Relocation, error) {
	code := append(asm.Instructions(nil), function.Instructions...)
	emittedName := function.Name
	var relocations []Relocation
	iterator := code.Iterate()
	for iterator.Next() {
		instruction := *iterator.Ins
		if instruction.Symbol() == function.Symbol && emittedName != function.Symbol {
			code[iterator.Index] = instruction.WithSymbol(emittedName)
			instruction = code[iterator.Index]
		}
		reference := instruction.Reference()
		if reference == "" {
			continue
		}
		if instruction.IsKfuncCall() {
			symbolIndex, ok := kfuncSymbols[reference]
			if !ok {
				return nil, nil, diag.Errorf("kfunc call references unknown symbol %q", reference)
			}
			relocations = append(relocations, Relocation{
				Offset:      sectionOffset + iterator.Offset.Bytes(),
				SymbolIndex: symbolIndex,
				TypeID:      BPFRel64_32,
			})
			code[iterator.Index] = instruction.WithReference("")
			continue
		}
		if instruction.IsFunctionReference() && instruction.Src == asm.PseudoFunc {
			target, ok := funcTargets[reference]
			if !ok {
				return nil, nil, diag.Errorf("callback reference names unknown subprogram %q", reference)
			}
			if target.Local {
				if target.Value > math.MaxInt64 {
					return nil, nil, diag.Errorf("callback reference %q has no representable instruction offset", reference)
				}
				instruction.Constant = int64(target.Value)
			} else {
				instruction.Constant = 0
			}
			relocations = append(relocations, Relocation{
				Offset:      sectionOffset + iterator.Offset.Bytes(),
				SymbolIndex: target.SymbolIndex,
				TypeID:      BPFRel64_64,
			})
			code[iterator.Index] = instruction.WithReference("")
			continue
		}
		if instruction.OpCode.JumpOp() == asm.Call {
			target, ok := funcTargets[reference]
			if !ok || (entrySymbol != "" && reference == entrySymbol) {
				return nil, nil, diag.Errorf("call references unknown or invalid subprogram %q", reference)
			}
			if target.Local {
				if target.Value%asm.InstructionSize != 0 || target.Value/asm.InstructionSize > math.MaxInt32 {
					return nil, nil, diag.Errorf("call target %q has no representable instruction offset", reference)
				}
				instruction.Constant = int64(target.Value/asm.InstructionSize) - 1
			}
			relocations = append(relocations, Relocation{
				Offset:      sectionOffset + iterator.Offset.Bytes(),
				SymbolIndex: target.SymbolIndex,
				TypeID:      BPFRel64_32,
			})
			code[iterator.Index] = instruction.WithReference("")
			continue
		}
		if instruction.IsLoadFromMap() {
			symbolIndex, ok := dataSymbols[reference]
			if !ok {
				symbolIndex, ok = mapSymbols[reference]
			}
			if !ok {
				return nil, nil, diag.Errorf("map or data load references unknown symbol %q", reference)
			}
			relocations = append(relocations, Relocation{
				Offset:      sectionOffset + iterator.Offset.Bytes(),
				SymbolIndex: symbolIndex,
				TypeID:      BPFRel64_64,
			})
			code[iterator.Index] = instruction.WithReference("")
			continue
		}
		if reference == function.Symbol && emittedName != function.Symbol {
			code[iterator.Index] = instruction.WithReference(emittedName)
		}
	}

	// Work around cilium/ebpf asm.Instruction.Marshal reading ins.Constant
	// before extracting the atomic sub-op immediate from ins.OpCode.
	for i := range code {
		if atomic := code[i].OpCode.AtomicOp(); atomic != asm.InvalidAtomic {
			code[i].Constant = int64(atomic >> 8)
		}
	}

	var encoded bytes.Buffer
	if err := code.Marshal(&encoded, byteOrder); err != nil {
		return nil, nil, err
	}
	if encoded.Len() == 0 || encoded.Len()%8 != 0 {
		return nil, nil, diag.Errorf("encoded instruction stream has invalid size %d", encoded.Len())
	}
	encodedCode := encoded.Bytes()
	if err := RestoreArenaAddressSpaceCasts(code, encodedCode, byteOrder); err != nil {
		return nil, nil, err
	}
	return encodedCode, relocations, nil
}

func isArenaAddressSpaceCast(instruction asm.Instruction) bool {
	return instruction.OpCode == asm.Mov.Reg(instruction.Dst, instruction.Dst).OpCode &&
		instruction.Dst == instruction.Src && instruction.Offset == 1 && instruction.Constant == 1
}

// RestoreArenaAddressSpaceCasts restores the reserved instruction fields that
// Cilium's asm encoder normalizes as ordinary MOV fields. The object writer
// emits the kernel ABI instruction directly so fixture modules that select
// their own Cilium version still produce a loadable arena object.
func RestoreArenaAddressSpaceCasts(code asm.Instructions, encoded []byte, byteOrder binary.ByteOrder) error {
	iterator := code.Iterate()
	for iterator.Next() {
		instruction := *iterator.Ins
		if !isArenaAddressSpaceCast(instruction) {
			continue
		}

		offset := iterator.Offset.Bytes()
		end := offset + asm.InstructionSize
		if end > uint64(len(encoded)) {
			return diag.Errorf("arena address-space cast at instruction %d exceeds encoded stream", iterator.Index)
		}
		if instruction.Constant < 0 || instruction.Constant > math.MaxUint32 {
			return diag.Errorf("arena address-space cast has invalid address-space encoding %d", instruction.Constant)
		}

		byteOrder.PutUint16(encoded[offset+2:offset+4], uint16(instruction.Offset))
		byteOrder.PutUint32(encoded[offset+4:offset+8], uint32(instruction.Constant))
	}
	return nil
}

func buildELFPrograms(programs []Program, functions []Function, layout elfSymbolLayout, programSections []string, code map[string][]byte, relocations map[string][]Relocation, mapData []byte, mapSymbols []MapSymbol, dataSections []DataSection, kfuncNames []string, metadataSections []Section, byteOrder binary.ByteOrder, structOpsTables []StructOpsTableEmission) ([]byte, error) {
	for section, instructions := range code {
		if section == "" || len(instructions)%8 != 0 {
			return nil, diag.Errorf("ruraq: encoded instruction stream for %q has invalid size %d", section, len(instructions))
		}
	}
	if len(programs) == 0 || programs[0].Program == nil {
		return nil, diag.Errorf("ruraq: object has no programs")
	}
	sections := []Section{
		{},
		{Name: "license", Type: elf.SHT_PROGBITS, Flags: elf.SHF_ALLOC, Data: append([]byte(programs[0].Program.License), 0), Align: 1},
	}
	sectionIndexes := make(map[string]uint16, len(programSections)+1)
	for _, name := range programSections {
		sectionIndexes[name] = uint16(len(sections))
		sections = append(sections, Section{Name: name, Type: elf.SHT_PROGBITS, Flags: elf.SHF_ALLOC | elf.SHF_EXECINSTR, Data: code[name], Align: 8})
	}
	if textCode := code[".text"]; len(textCode) != 0 {
		sectionIndexes[".text"] = uint16(len(sections))
		sections = append(sections, Section{Name: ".text", Type: elf.SHT_PROGBITS, Flags: elf.SHF_ALLOC | elf.SHF_EXECINSTR, Data: textCode, Align: 8})
	}
	dataIndexes := make(map[string]uint16, len(dataSections))
	for _, dataSection := range dataSections {
		if SectionSize(dataSection) == 0 || dataSection.NoBits && len(dataSection.Data) != 0 || !dataSection.NoBits && uint64(len(dataSection.Data)) != SectionSize(dataSection) {
			return nil, diag.Errorf("ruraq: encode %s: empty data section", dataSection.Name)
		}
		dataIndexes[dataSection.Name] = uint16(len(sections))
		typ := elf.SHT_PROGBITS
		flags := elf.SHF_ALLOC
		if dataSection.Writable {
			flags |= elf.SHF_WRITE
		}
		if dataSection.NoBits {
			typ = elf.SHT_NOBITS
		}
		sections = append(sections, Section{
			Name: dataSection.Name, Type: typ, Flags: flags, Data: dataSection.Data,
			Size: SectionSize(dataSection), Align: max(uint64(1), dataSection.Align),
		})
	}
	mapSectionIndex := uint16(0)
	if len(mapSymbols) != 0 {
		mapSectionIndex = uint16(len(sections))
		sections = append(sections, Section{Name: ".maps", Type: elf.SHT_PROGBITS, Flags: elf.SHF_ALLOC | elf.SHF_WRITE, Data: mapData, Align: 8})
	}
	relocatableSections := append(append([]string(nil), programSections...), ".text")
	if len(structOpsTables) != 0 {
		var totalSize uint32
		var tableRelocs []Relocation
		for _, tbl := range structOpsTables {
			if end := tbl.Offset + tbl.BTFStruct.Size; end > totalSize {
				totalSize = end
			}
			for _, rel := range tbl.Relocs {
				symIdx, ok := layout.functionSymbolByName[rel.EntryName]
				if !ok {
					return nil, diag.Errorf("ruraq: struct_ops callback %q has no ELF function symbol", rel.EntryName)
				}
				tableRelocs = append(tableRelocs, Relocation{
					Offset:      uint64(tbl.Offset) + rel.MemberOffset,
					SymbolIndex: symIdx,
					TypeID:      BPFRel64Abs64,
				})
			}
		}
		sectionIndexes[StructOpsLinkSection] = uint16(len(sections))
		sections = append(sections, Section{
			Name: StructOpsLinkSection, Type: elf.SHT_PROGBITS, Flags: elf.SHF_ALLOC | elf.SHF_WRITE,
			Data: make([]byte, totalSize), Align: 8,
		})
		relocations[StructOpsLinkSection] = tableRelocs
		relocatableSections = append(relocatableSections, StructOpsLinkSection)
	}
	sectionsByName := make(map[string]uint32, len(programSections)+1)
	for _, section := range relocatableSections {
		if len(relocations[section]) == 0 {
			continue
		}
		sectionsByName[section] = uint32(len(sections))
		sections = append(sections, Section{Name: ".rel" + section, Type: elf.SHT_REL, Data: EncodeRelocations(relocations[section], byteOrder), Align: 8, EntrySize: ELFRelSize})
	}
	sections = append(sections, metadataSections...)

	stringTable := []byte{0}
	stringOffsets := make(map[string]uint32, len(functions)+len(mapSymbols)+len(kfuncNames)+layout.dataVariableCount)
	addString := func(name string) uint32 {
		if offset, exists := stringOffsets[name]; exists {
			return offset
		}
		offset := uint32(len(stringTable))
		stringOffsets[name] = offset
		stringTable = append(stringTable, name...)
		stringTable = append(stringTable, 0)
		return offset
	}
	for _, function := range functions {
		if _, exists := stringOffsets[function.Name]; exists {
			return nil, diag.Errorf("ruraq: duplicate object symbol %q", function.Name)
		}
		addString(function.Name)
	}
	for _, dataSection := range dataSections {
		for _, variable := range dataSection.Variables {
			if _, exists := stringOffsets[variable.Name]; exists {
				return nil, diag.Errorf("ruraq: duplicate data variable symbol %q", variable.Name)
			}
			addString(variable.Name)
		}
	}
	for _, mapSymbol := range mapSymbols {
		if _, exists := stringOffsets[mapSymbol.Name]; exists {
			return nil, diag.Errorf("ruraq: duplicate object symbol %q", mapSymbol.Name)
		}
		addString(mapSymbol.Name)
	}
	for _, name := range kfuncNames {
		addString(name)
	}
	for _, tbl := range structOpsTables {
		if _, exists := stringOffsets[tbl.MapName]; exists {
			return nil, diag.Errorf("ruraq: duplicate struct_ops symbol %q", tbl.MapName)
		}
		addString(tbl.MapName)
	}
	strtabIndex := uint32(len(sections))
	sections = append(sections, Section{Name: ".strtab", Type: elf.SHT_STRTAB, Data: stringTable, Align: 1})
	symtabIndex := uint32(len(sections))

	symbolTable := make([]byte, layout.symbolCount*ELFSymbolSize)
	writeSymbol := func(index uint32) []byte {
		return symbolTable[int(index)*ELFSymbolSize : (int(index)+1)*ELFSymbolSize]
	}

	// Slots 1..S: STB_LOCAL STT_SECTION symbols for data and code sections.
	nextSym := uint32(1)
	for _, dataSection := range dataSections {
		symbol := writeSymbol(nextSym)
		symbol[4] = elf.ST_INFO(elf.STB_LOCAL, elf.STT_SECTION)
		byteOrder.PutUint16(symbol[6:8], dataIndexes[dataSection.Name])
		nextSym++
	}
	for _, secName := range layout.codeSectionSymbols {
		sectionIndex := sectionIndexes[secName]
		if sectionIndex == 0 {
			return nil, diag.Errorf("ruraq: missing ELF section %q for local symbol relocations", secName)
		}
		symbol := writeSymbol(nextSym)
		symbol[4] = elf.ST_INFO(elf.STB_LOCAL, elf.STT_SECTION)
		byteOrder.PutUint16(symbol[6:8], sectionIndex)
		nextSym++
	}

	// Slots S+1..S+L: STB_LOCAL STT_FUNC private helper functions.
	for _, fnIndex := range layout.localFunctions {
		function := functions[fnIndex]
		symbol := writeSymbol(nextSym)
		byteOrder.PutUint32(symbol[0:4], stringOffsets[function.Name])
		symbol[4] = elf.ST_INFO(elf.STB_LOCAL, elf.STT_FUNC)
		sectionIndex := sectionIndexes[function.Section]
		if sectionIndex == 0 {
			return nil, diag.Errorf("ruraq: function %q refers to missing ELF section %q", function.Name, function.Section)
		}
		byteOrder.PutUint16(symbol[6:8], sectionIndex)
		byteOrder.PutUint64(symbol[8:16], function.Value)
		byteOrder.PutUint64(symbol[16:24], uint64(len(function.Code)))
		nextSym++
	}

	// Slots sh_info..: STB_GLOBAL symbols (data variables, global functions,
	// maps, kfunc externs, and struct_ops tables).
	for _, dataSection := range dataSections {
		for _, variable := range dataSection.Variables {
			symbol := writeSymbol(nextSym)
			byteOrder.PutUint32(symbol[0:4], stringOffsets[variable.Name])
			symbol[4] = elf.ST_INFO(elf.STB_GLOBAL, elf.STT_OBJECT)
			byteOrder.PutUint16(symbol[6:8], dataIndexes[dataSection.Name])
			byteOrder.PutUint64(symbol[8:16], uint64(variable.Offset))
			byteOrder.PutUint64(symbol[16:24], uint64(variable.Size))
			nextSym++
		}
	}
	for _, fnIndex := range layout.globalFunctions {
		function := functions[fnIndex]
		symbol := writeSymbol(nextSym)
		byteOrder.PutUint32(symbol[0:4], stringOffsets[function.Name])
		symbol[4] = elf.ST_INFO(elf.STB_GLOBAL, elf.STT_FUNC)
		sectionIndex := sectionIndexes[function.Section]
		if sectionIndex == 0 {
			return nil, diag.Errorf("ruraq: function %q refers to missing ELF section %q", function.Name, function.Section)
		}
		byteOrder.PutUint16(symbol[6:8], sectionIndex)
		byteOrder.PutUint64(symbol[8:16], function.Value)
		byteOrder.PutUint64(symbol[16:24], uint64(len(function.Code)))
		nextSym++
	}
	for _, mapSymbol := range mapSymbols {
		symbol := writeSymbol(nextSym)
		byteOrder.PutUint32(symbol[0:4], stringOffsets[mapSymbol.Name])
		symbol[4] = elf.ST_INFO(elf.STB_GLOBAL, elf.STT_OBJECT)
		byteOrder.PutUint16(symbol[6:8], mapSectionIndex)
		byteOrder.PutUint64(symbol[8:16], mapSymbol.Offset)
		byteOrder.PutUint64(symbol[16:24], mapSymbol.Size)
		nextSym++
	}
	for _, name := range kfuncNames {
		symbol := writeSymbol(nextSym)
		byteOrder.PutUint32(symbol[0:4], stringOffsets[name])
		symbol[4] = elf.ST_INFO(elf.STB_GLOBAL, elf.STT_NOTYPE)
		// SHN_UNDEF (zero) keeps the kfunc as a linker-resolved kernel symbol.
		nextSym++
	}
	for _, tbl := range structOpsTables {
		symbol := writeSymbol(nextSym)
		byteOrder.PutUint32(symbol[0:4], stringOffsets[tbl.MapName])
		symbol[4] = elf.ST_INFO(elf.STB_GLOBAL, elf.STT_OBJECT)
		byteOrder.PutUint16(symbol[6:8], sectionIndexes[StructOpsLinkSection])
		byteOrder.PutUint64(symbol[8:16], uint64(tbl.Offset))
		byteOrder.PutUint64(symbol[16:24], uint64(tbl.BTFStruct.Size))
		nextSym++
	}
	sections[strtabIndex].Data = stringTable
	sections = append(sections, Section{Name: ".symtab", Type: elf.SHT_SYMTAB, Data: symbolTable, Align: 8, Link: strtabIndex, Info: layout.shInfo, EntrySize: ELFSymbolSize})
	for section, relocationIndex := range sectionsByName {
		sections[relocationIndex].Link = symtabIndex
		sections[relocationIndex].Info = uint32(sectionIndexes[section])
	}

	// Only emit a slog note when at least one program uses log/slog.
	// Programs without slog produce 100% standard BPF ELF objects.
	if sites, err := collectSlogSites(programs); err != nil {
		return nil, err
	} else if len(sites) > 0 {
		noteBytes, err := EncodeSlogNote(sites, byteOrder)
		if err != nil {
			return nil, err
		}
		sections = append(sections, Section{
			Name:  SlogNoteSection,
			Type:  elf.SHT_NOTE,
			Data:  noteBytes,
			Align: 4,
		})
	}

	sectionNameTable := []byte{0}
	sectionNameOffsets := make([]uint32, len(sections)+1)
	for index := 1; index < len(sections); index++ {
		sectionNameOffsets[index] = uint32(len(sectionNameTable))
		sectionNameTable = append(sectionNameTable, sections[index].Name...)
		sectionNameTable = append(sectionNameTable, 0)
	}
	sectionNameIndex := uint16(len(sections))
	sections = append(sections, Section{Name: ".shstrtab", Type: elf.SHT_STRTAB, Data: sectionNameTable, Align: 1})
	sectionNameOffsets[sectionNameIndex] = uint32(len(sectionNameTable))
	sectionNameTable = append(sectionNameTable, ".shstrtab"...)
	sectionNameTable = append(sectionNameTable, 0)
	sections[sectionNameIndex].Data = sectionNameTable

	file := make([]byte, ELFHeaderSize)
	for index := 1; index < len(sections); index++ {
		section := &sections[index]
		file = AlignBytes(file, section.Align)
		section.Offset = uint64(len(file))
		if section.Type != elf.SHT_NOBITS {
			file = append(file, section.Data...)
		}
	}
	file = AlignBytes(file, 8)
	sectionHeaderOffset := uint64(len(file))
	for index := range sections {
		file = AppendSectionHeader(file, sections[index], sectionNameOffsets[index], byteOrder)
	}
	WriteELFHeader(file[:ELFHeaderSize], sectionHeaderOffset, uint16(len(sections)), sectionNameIndex, byteOrder)
	if err := ValidateELFReader(bytes.NewReader(file)); err != nil {
		return nil, err
	}
	return file, nil
}

// EncodeRelocations serializes relocations into raw 64-bit ELF SHT_REL entries.
func EncodeRelocations(relocations []Relocation, byteOrder binary.ByteOrder) []byte {
	data := make([]byte, 0, len(relocations)*ELFRelSize)
	for _, relocation := range relocations {
		var entry [ELFRelSize]byte
		byteOrder.PutUint64(entry[0:8], relocation.Offset)
		// The symbol table starts with the null symbol, then the entry function.
		// Helper symbols therefore have indices starting at 2.
		byteOrder.PutUint64(entry[8:16], uint64(relocation.SymbolIndex)<<32|uint64(relocation.TypeID))
		data = append(data, entry[:]...)
	}
	return data
}

// AlignBytes appends zero padding bytes to data until its length is a multiple
// of alignment.
func AlignBytes(data []byte, alignment uint64) []byte {
	if alignment <= 1 {
		return data
	}
	padding := (int(alignment) - len(data)%int(alignment)) % int(alignment)
	return append(data, make([]byte, padding)...)
}

// AppendSectionHeader appends one 64-bit ELF section header for section to data.
func AppendSectionHeader(data []byte, section Section, nameOffset uint32, byteOrder binary.ByteOrder) []byte {
	var header [ELFSectionSize]byte
	byteOrder.PutUint32(header[0:4], nameOffset)
	byteOrder.PutUint32(header[4:8], uint32(section.Type))
	byteOrder.PutUint64(header[8:16], uint64(section.Flags))
	byteOrder.PutUint64(header[24:32], section.Offset)
	size := section.Size
	if size == 0 {
		size = uint64(len(section.Data))
	}
	byteOrder.PutUint64(header[32:40], size)
	byteOrder.PutUint32(header[40:44], section.Link)
	byteOrder.PutUint32(header[44:48], section.Info)
	byteOrder.PutUint64(header[48:56], section.Align)
	byteOrder.PutUint64(header[56:64], section.EntrySize)
	return append(data, header[:]...)
}

// WriteELFHeader populates a 64-byte relocatable BPF ELF file header in header.
func WriteELFHeader(header []byte, sectionOffset uint64, sectionCount, sectionNameIndex uint16, byteOrder binary.ByteOrder) {
	copy(header[:4], []byte{0x7f, 'E', 'L', 'F'})
	header[elf.EI_CLASS] = byte(elf.ELFCLASS64)
	header[elf.EI_DATA] = byte(elf.ELFDATA2LSB)
	header[elf.EI_VERSION] = byte(elf.EV_CURRENT)
	header[elf.EI_OSABI] = byte(elf.ELFOSABI_NONE)
	byteOrder.PutUint16(header[16:18], uint16(elf.ET_REL))
	byteOrder.PutUint16(header[18:20], uint16(elf.EM_BPF))
	byteOrder.PutUint32(header[20:24], uint32(elf.EV_CURRENT))
	byteOrder.PutUint64(header[40:48], sectionOffset)
	byteOrder.PutUint16(header[52:54], ELFHeaderSize)
	byteOrder.PutUint16(header[58:60], ELFSectionSize)
	byteOrder.PutUint16(header[60:62], sectionCount)
	byteOrder.PutUint16(header[62:64], sectionNameIndex)
}

// ValidateELFReader verifies that reader contains a structurally valid ELF file.
func ValidateELFReader(reader io.ReaderAt) error {
	if _, err := elf.NewFile(reader); err != nil {
		return diag.Wrap("ruraq: generated invalid ELF", err)
	}
	return nil
}

// ValidateCiliumProgramsObject verifies that object parses with Cilium's
// collection loader and preserves all expected programs, maps, and subprogram
// references.
func ValidateCiliumProgramsObject(object []byte, want map[string]*ebpf.ProgramSpec, wantMaps map[string]*ebpf.MapSpec) error {
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		return diag.Wrap("ruraq: generated ELF is not readable by Cilium", err)
	}
	if len(collection.Programs) != len(want) || len(collection.Maps) != len(wantMaps) {
		return diag.Errorf("ruraq: generated ELF has %d programs and maps %v, want %d programs and maps %v", len(collection.Programs), mapNames(collection.Maps), len(want), mapNames(wantMaps))
	}
	for name, expected := range wantMaps {
		actual := collection.Maps[name]
		valueMatches := actual != nil && (actual.ValueSize == expected.ValueSize || (expected.Type == ebpf.PerfEventArray && actual.ValueSize == 0))
		if actual == nil || actual.Type != expected.Type || actual.KeySize != expected.KeySize || !valueMatches || actual.MaxEntries != expected.MaxEntries {
			return diag.Errorf("ruraq: generated ELF did not preserve map %q metadata (got %+v, want type=%v key=%d val=%d max=%d)",
				name, actual, expected.Type, expected.KeySize, expected.ValueSize, expected.MaxEntries)
		}
		if expected.Type == ebpf.StructOpsMap && actual.Flags != expected.Flags {
			return diag.Errorf("ruraq: generated ELF did not preserve struct_ops map %q link flags", name)
		}
	}
	for name, expected := range want {
		program := collection.Programs[name]
		if program == nil || program.Type != expected.Type || program.SectionName != expected.SectionName || program.License != expected.License {
			return diag.Errorf("ruraq: generated ELF did not preserve program metadata for %q", name)
		}
		if program.AttachTo != expected.AttachTo || program.AttachType != expected.AttachType || program.Flags != expected.Flags {
			return diag.Errorf("ruraq: generated ELF did not preserve attach target, attach type, or flags for %q", name)
		}
		symbols, err := program.Instructions.SymbolOffsets()
		if err != nil {
			return diag.Wrap(fmt.Sprintf("ruraq: generated ELF program %q has duplicate instruction symbols", name), err)
		}
		for _, reference := range program.Instructions.FunctionReferences() {
			if _, ok := symbols[reference]; !ok {
				return diag.Errorf("ruraq: generated ELF program %q has unresolved subprogram reference %q", name, reference)
			}
		}
	}
	return nil
}

func mapNames(specs map[string]*ebpf.MapSpec) []string {
	return slices.Sorted(stdmaps.Keys(specs))
}

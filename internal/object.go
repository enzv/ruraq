// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # ELF sections and relocations
//
// [CompilePackageELFs] emits 64-bit little-endian relocatable BPF ELF objects consumed
// by cilium/ebpf and other BPF loaders. Emission does not
// claim that a kernel has accepted or executed the program. Each entry keeps its own
// ELF function symbol and program section, while helper subprograms remain namespaced
// per entry. Package-level maps and .data/.bss globals used by multiple entries are
// emitted once in deterministic declaration order.
//
// The object uses these ELF sections:
//
//	xdp, classifier, raw_tp/...   entry bytecode and reachable subprograms
//	.maps                         static map definitions
//	.struct_ops.link              struct_ops callback maps
//	.data, .rodata, .bss          package globals (initialized, read-only, zero)
//	.BTF, .BTF.ext                type graph, function prototypes, line info, CO-RE
//	license                       program license (for example, GPL)
//
// Relocations follow the Linux BPF ELF ABI:
//
//	R_BPF_64_64     (1)   wide map pointers and function references
//	R_BPF_64_ABS64  (2)   absolute addresses such as .struct_ops.link callbacks
//	R_BPF_64_32    (10)   PC-relative subprogram and kfunc calls
//
// # Typed value interoperability
//
// Generating ebpf-go loading scaffolding does not by itself define a cross-domain binary
// layout proof for Go map keys, map values, or ring-buffer records. Typed value
// interoperability governs field alignment, host byte order, signedness, 1-byte bool
// encoding, fixed-length arrays, and zeroed canonical padding, explicitly accounting
// for differences between encoding/binary.Size and unsafe.Sizeof.
//
// Types containing Go pointers, slices, strings, maps, channels, interfaces, or
// kernel-only pointers ([ruraq.Kptr]) are not binary-interchangeable userspace values,
// though they remain valid inside compiled BPF programs wherever permitted by this
// specification. [netip.AddrPort] and error use private compiler representations and
// are not portable map values; userspace configuration maps must use explicit
// fixed-width pointer-free structs.
package internal

import (
	"bytes"
	"crypto/sha256"
	"debug/elf"
	"encoding/hex"
	"encoding/binary"
	"encoding/json"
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
)

const (
	elfHeaderSize  = 64
	elfSectionSize = 64
	elfSymbolSize  = 24
	elfRelSize     = 16
	bpfRel64_32    = 10
	bpfRel64_64    = 1
	bpfRel64Abs64  = 2

	structOpsLinkSection = ".struct_ops.link"
	structOpsMapName     = "ruraq_ops"

	slogNoteSection = ".note.slog"
	slogNoteOwner   = "ruraq"
	slogNoteType    = 1
	slogNoteVersion = 1
	maxSlogNoteSize = 1 << 20
)

// SlogNote records static log/slog call-site schemas in the conditional
// .note.slog ELF note section emitted only when a program uses log/slog.
type SlogNote struct {
	Version int        `json:"version"`
	Sites   []SlogSite `json:"slog_sites,omitempty"`
}

// SlogField describes one fixed-layout value in a compiler-generated slog
// record. Offsets are relative to the beginning of the record.
type SlogField struct {
	Key       string   `json:"key"`
	GroupPath []string `json:"group_path,omitempty"`
	Kind      string   `json:"kind"`
	Offset    uint16   `json:"offset"`
	Size      uint16   `json:"size"`
}

// SlogSite is the static schema for one slog call site. Messages, keys, and
// source locations remain in the ELF slog note and are never sent in the
// ring buffer record.
type SlogSite struct {
	ID         uint16      `json:"id"`
	Level      int32       `json:"level"`
	Message    string      `json:"message"`
	File       string      `json:"file"`
	Line       int         `json:"line"`
	RecordSize uint16      `json:"record_size"`
	Fields     []SlogField `json:"fields,omitempty"`
}

func collectSlogSites(programs []objectProgram) ([]SlogSite, error) {
	slogByID := make(map[uint16]SlogSite)
	var sites []SlogSite
	for _, item := range programs {
		if item.contract == nil || item.program == nil {
			continue
		}
		for _, site := range item.slogSites {
			if previous, ok := slogByID[site.ID]; ok {
				if !equalSlogSite(previous, site) {
					return nil, FormatError("ruraq: slog site ID %d identifies more than one call site", site.ID)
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

func equalSlogSite(left, right SlogSite) bool {
	if left.ID != right.ID || left.Level != right.Level || left.Message != right.Message || left.File != right.File ||
		left.Line != right.Line || left.RecordSize != right.RecordSize || len(left.Fields) != len(right.Fields) {
		return false
	}
	for i := range left.Fields {
		a, b := left.Fields[i], right.Fields[i]
		if a.Key != b.Key || a.Kind != b.Kind || a.Offset != b.Offset || a.Size != b.Size || len(a.GroupPath) != len(b.GroupPath) {
			return false
		}
		for j := range a.GroupPath {
			if a.GroupPath[j] != b.GroupPath[j] {
				return false
			}
		}
	}
	return true
}

func encodeSlogNote(sites []SlogSite, byteOrder binary.ByteOrder) ([]byte, error) {
	payload, err := json.Marshal(SlogNote{Version: slogNoteVersion, Sites: sites})
	if err != nil {
		return nil, WrapError("ruraq: encode slog note", err)
	}
	if len(payload) > maxSlogNoteSize {
		return nil, FormatError("ruraq: slog note exceeds maximum size")
	}
	owner := append([]byte(slogNoteOwner), 0)
	var header [12]byte
	byteOrder.PutUint32(header[0:4], uint32(len(owner)))
	byteOrder.PutUint32(header[4:8], uint32(len(payload)))
	byteOrder.PutUint32(header[8:12], slogNoteType)
	var out []byte
	out = append(out, header[:]...)
	out = append(out, owner...)
	out = alignBytes(out, 4)
	out = append(out, payload...)
	out = alignBytes(out, 4)
	return out, nil
}

// ParseSlogSites extracts and validates the conditional .note.slog section
// from an ELF object. It returns (nil, nil) when the ELF has no slog note.
func ParseSlogSites(object []byte) ([]SlogSite, error) {
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		return nil, WrapError("ruraq: parse ELF for slog note", err)
	}
	defer func() { _ = file.Close() }()
	section := file.Section(slogNoteSection)
	if section == nil {
		return nil, nil
	}
	if section.Type != elf.SHT_NOTE {
		return nil, FormatError("ruraq: %s section has type %s, want SHT_NOTE", slogNoteSection, section.Type)
	}
	if section.Size > maxSlogNoteSize+64 {
		return nil, FormatError("ruraq: %s section exceeds maximum size", slogNoteSection)
	}
	data, err := section.Data()
	if err != nil {
		return nil, WrapError("ruraq: read slog note", err)
	}
	if len(data) < 12 {
		return nil, FormatError("ruraq: truncated slog note header")
	}
	nameSz := file.ByteOrder.Uint32(data[0:4])
	descSz := file.ByteOrder.Uint32(data[4:8])
	noteType := file.ByteOrder.Uint32(data[8:12])
	if noteType != slogNoteType {
		return nil, FormatError("ruraq: unsupported slog note type %d", noteType)
	}
	nameStart := uint64(12)
	nameEnd := nameStart + uint64(nameSz)
	descStart := (nameEnd + 3) &^ 3
	descEnd := descStart + uint64(descSz)
	if descEnd > uint64(len(data)) || nameSz == 0 {
		return nil, FormatError("ruraq: malformed slog note bounds")
	}
	owner := strings.TrimRight(string(data[nameStart:nameEnd]), "\x00")
	if owner != slogNoteOwner {
		return nil, FormatError("ruraq: unexpected slog note owner %q", owner)
	}
	var note SlogNote
	if err := json.Unmarshal(data[descStart:descEnd], &note); err != nil {
		return nil, WrapError("ruraq: decode slog note JSON", err)
	}
	if note.Version != slogNoteVersion {
		return nil, FormatError("ruraq: unsupported slog note version %d", note.Version)
	}
	return note.Sites, nil
}

type objectSection struct {
	name      string
	typ       elf.SectionType
	flags     elf.SectionFlag
	data      []byte
	size      uint64
	align     uint64
	link      uint32
	info      uint32
	entrySize uint64
	offset    uint64
}

type objectFunction struct {
	name         string
	symbol       string
	section      string
	value        uint64
	code         []byte
	instructions asm.Instructions
	source       btfSourceLocation
}

type objectProgram struct {
	program         *ebpf.ProgramSpec
	contract        *programContract
	functionSymbols []string
	dataSections    []objectDataSection
	includeBTF      bool
	coreRelocations []coreRelocation
	btfTypes        []btf.Type
	btfSources      map[string]btfSourceLocation
	structOps       *btf.Struct
	slogSites       []SlogSite
}

type objectRelocation struct {
	offset      uint64
	symbolIndex uint32
	typeID      uint32
}

type objectMapSymbol struct {
	name   string
	offset uint64
	size   uint64
}

type objectDataSection struct {
	name      string
	data      []byte
	size      uint64
	writable  bool
	noBits    bool
	align     uint64
	variables []objectDataVariable
}

type objectDataVariable struct {
	name     string
	offset   uint32
	size     uint32
	typeName string
	typ      btf.Type
}

type structOpsReloc struct {
	memberOffset uint64
	entryName    string
}

type structOpsTableEmission struct {
	mapName   string
	btfStruct *btf.Struct
	offset    uint32
	relocs    []structOpsReloc
}

func buildStructOpsTables(programs []objectProgram, objectMaps map[string]*ebpf.MapSpec) ([]structOpsTableEmission, *btf.Datasec, error) {
	type tableBuilder struct {
		mapName string
		btfName string
		members []btf.Member
		relocs  []structOpsReloc
	}
	builders := make(map[string]*tableBuilder)
	var order []string
	for _, item := range programs {
		if item.program == nil || item.program.Type != ebpf.StructOps {
			continue
		}
		if item.structOps == nil || len(item.structOps.Members) != 1 {
			return nil, nil, FormatError("ruraq: struct_ops requires a resolved callback member")
		}
		tableName := structOpsMapName
		if item.contract != nil && item.contract.target.table != "" {
			tableName = item.contract.target.table
		}
		b := builders[tableName]
		if b == nil {
			if _, exists := objectMaps[tableName]; exists {
				return nil, nil, FormatError("ruraq: map name %q is reserved by struct_ops table", tableName)
			}
			b = &tableBuilder{mapName: tableName, btfName: item.structOps.Name}
			builders[tableName] = b
			order = append(order, tableName)
		}
		if b.btfName != item.structOps.Name {
			return nil, nil, FormatError("ruraq: struct_ops table %q has conflicting BTF types %q and %q", tableName, b.btfName, item.structOps.Name)
		}
		member := item.structOps.Members[0]
		memberOffsetBytes := uint64(len(b.members) * 8)
		member.Offset = btf.Bits(memberOffsetBytes * 8)
		b.members = append(b.members, member)
		b.relocs = append(b.relocs, structOpsReloc{
			memberOffset: memberOffsetBytes,
			entryName:    item.program.Name,
		})
	}
	if len(order) == 0 {
		return nil, nil, nil
	}
	slices.Sort(order)
	tables := make([]structOpsTableEmission, 0, len(order))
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
		tables = append(tables, structOpsTableEmission{
			mapName:   b.mapName,
			btfStruct: st,
			offset:    currentOffset,
			relocs:    b.relocs,
		})
		vars = append(vars, btf.VarSecinfo{
			Type:   &btf.Var{Name: b.mapName, Type: st, Linkage: btf.GlobalVar},
			Offset: currentOffset,
			Size:   size,
		})
		currentOffset += size
	}
	datasec := &btf.Datasec{
		Name: structOpsLinkSection,
		Size: currentOffset,
		Vars: vars,
	}
	return tables, datasec, nil
}

func normalizeObjectDataSection(section objectDataSection) objectDataSection {
	if section.size == 0 {
		section.size = uint64(len(section.data))
	}
	if section.align == 0 {
		section.align = 1
	}
	if strings.HasPrefix(section.name, ".rodata") {
		section.writable = false
	} else if strings.HasPrefix(section.name, ".bss") {
		section.writable = true
	}
	return section
}

func buildDataSectionBTF(sections []objectDataSection) ([]btf.Type, error) {
	var result []btf.Type
	for _, section := range sections {
		if len(section.variables) == 0 {
			continue
		}
		if sectionSize(section) > math.MaxUint32 {
			return nil, FormatError("ruraq: data section %s exceeds the BTF size limit", section.name)
		}
		vars := make([]btf.VarSecinfo, 0, len(section.variables))
		for _, variable := range section.variables {
			if variable.typ == nil {
				return nil, FormatError("ruraq: data variable %q has no BTF type", variable.name)
			}
			vars = append(vars, btf.VarSecinfo{
				Type:   &btf.Var{Name: variable.name, Type: variable.typ, Linkage: btf.GlobalVar},
				Offset: variable.offset,
				Size:   variable.size,
			})
		}
		result = append(result, &btf.Datasec{
			Name: section.name,
			Size: uint32(sectionSize(section)),
			Vars: vars,
		})
	}
	return result, nil
}

func validObjectDataSectionName(name string) bool {
	return name == ".data" || name == ".bss" || strings.HasPrefix(name, ".rodata") || strings.HasPrefix(name, ".bss.")
}

func sectionSize(section objectDataSection) uint64 {
	if section.size != 0 {
		return section.size
	}
	return uint64(len(section.data))
}

func equalDataSections(left, right objectDataSection) bool {
	if left.name != right.name || sectionSize(left) != sectionSize(right) || left.writable != right.writable ||
		left.noBits != right.noBits || left.align != right.align || !bytes.Equal(left.data, right.data) ||
		len(left.variables) != len(right.variables) {
		return false
	}
	for index, variable := range left.variables {
		other := right.variables[index]
		if variable.name != other.name || variable.offset != other.offset || variable.size != other.size || variable.typeName != other.typeName {
			return false
		}
	}
	return true
}

func mergeObjectDataSections(programs []objectProgram) ([]objectDataSection, error) {
	merged := make(map[string]objectDataSection)
	for _, program := range programs {
		for _, section := range program.dataSections {
			section = normalizeObjectDataSection(section)
			if !validObjectDataSectionName(section.name) {
				return nil, FormatError("ruraq: unsupported data section %q", section.name)
			}
			if sectionSize(section) == 0 || section.noBits && len(section.data) != 0 || !section.noBits && uint64(len(section.data)) != sectionSize(section) {
				return nil, FormatError("ruraq: data section %s is empty", section.name)
			}
			if previous, exists := merged[section.name]; exists {
				if !equalDataSections(previous, section) {
					return nil, FormatError("ruraq: data section %q has conflicting contents", section.name)
				}
				continue
			}
			section.data = append([]byte(nil), section.data...)
			merged[section.name] = section
		}
	}

	sections := make([]objectDataSection, 0, len(merged))
	for _, section := range merged {
		sections = append(sections, section)
	}
	sort.Slice(sections, func(i, j int) bool { return sections[i].name < sections[j].name })
	return sections, nil
}

func normalizeDataSectionMaps(maps map[string]*ebpf.MapSpec, resources map[string]mapResource, sections []objectDataSection) (map[string]*ebpf.MapSpec, map[string]mapResource, error) {
	resultMaps := make(map[string]*ebpf.MapSpec, len(maps))
	for name, spec := range maps {
		resultMaps[name] = spec.Copy()
	}
	resultResources := make(map[string]mapResource, len(resources))
	for name, resource := range resources {
		resultResources[name] = resource
	}
	if len(resultMaps) != len(resultResources) {
		return nil, nil, FormatError("ruraq: map specs and map metadata differ in size")
	}
	for _, section := range sections {
		data := section.data
		if sectionSize(section) == 0 || section.noBits && len(data) != 0 || !section.noBits && uint64(len(data)) != sectionSize(section) {
			return nil, nil, FormatError("ruraq: build %s: data section is empty", section.name)
		}
		spec := resultMaps[section.name]
		resource, ok := resultResources[section.name]
		if spec == nil || !ok || !resource.dataSection {
			return nil, nil, FormatError("ruraq: %s data section has no matching map metadata", section.name)
		}
		if sectionSize(section) > uint64(^uint32(0)) {
			return nil, nil, FormatError("ruraq: %s data exceeds the map value limit", section.name)
		}
		const readonlyProgram = uint32(1 << 7)
		spec.ValueSize = uint32(sectionSize(section))
		spec.MaxEntries = 1
		spec.Contents = nil
		if !section.noBits {
			spec.Contents = []ebpf.MapKV{{Key: uint32(0), Value: data}}
		}
		if strings.HasPrefix(section.name, ".rodata") {
			spec.Flags |= readonlyProgram
		} else {
			spec.Flags &^= readonlyProgram
		}
		resource.valueSize = int(sectionSize(section))
		resource.maxEntries = 1
		resultResources[section.name] = resource
	}
	return resultMaps, resultResources, nil
}

// writeELFObject writes a Cilium and libbpf compatible ELF object for one
// tracepoint, XDP, or TC program, its maps, and its BPF subprograms.
func writeELFObject(program *ebpf.ProgramSpec, contract *programContract, functionSymbols []string, maps map[string]*ebpf.MapSpec, mapResources map[string]mapResource, dataSections []objectDataSection, byteOrder binary.ByteOrder, includeBTF bool, coreRelocations []coreRelocation, btfTypes []btf.Type, btfSources map[string]btfSourceLocation, sourcePackagePath string, structOps *btf.Struct, slogSiteLists ...[]SlogSite) ([]byte, error) {
	var slogSites []SlogSite
	if len(slogSiteLists) != 0 {
		slogSites = slogSiteLists[0]
	}
	return writeELFPrograms([]objectProgram{{
		program: program, contract: contract, functionSymbols: functionSymbols,
		dataSections: dataSections,
		includeBTF:   includeBTF, coreRelocations: coreRelocations, btfTypes: btfTypes, btfSources: btfSources,
		structOps: structOps,
		slogSites: slogSites,
	}}, maps, mapResources, byteOrder, includeBTF, sourcePackagePath)
}

func writeELFPrograms(programs []objectProgram, maps map[string]*ebpf.MapSpec, mapResources map[string]mapResource, byteOrder binary.ByteOrder, includeBTF bool, sourcePackagePath string) ([]byte, error) {
	if len(programs) == 0 {
		return nil, FormatError("ruraq: object has no programs")
	}
	if len(maps) != len(mapResources) {
		return nil, FormatError("ruraq: map specs and map metadata differ in size")
	}
	license := programs[0].program.License
	if strings.ContainsRune(license, '\x00') {
		return nil, FormatError("ruraq: license contains a NUL byte")
	}

	sectionOrder := make([]string, 0, len(programs))
	sectionSet := make(map[string]struct{}, len(programs))
	programNames := make(map[string]struct{}, len(programs))
	var functions []objectFunction
	var allCoreRelocations []coreRelocation
	var allBTFTypes []btf.Type
	dataSections, err := mergeObjectDataSections(programs)
	if err != nil {
		return nil, err
	}
	objectMaps, objectMapResources, err := normalizeDataSectionMaps(maps, mapResources, dataSections)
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
	dataBTFTypes, err := buildDataSectionBTF(dataSections)
	if err != nil {
		return nil, err
	}
	if len(dataBTFTypes) != 0 {
		allBTFTypes = append(allBTFTypes, dataBTFTypes...)
		includeBTF = true
	}
	for _, item := range programs {
		program := item.program
		if program == nil || len(program.Instructions) == 0 {
			return nil, FormatError("ruraq: cannot write an empty program object")
		}
		if program.License != license {
			return nil, FormatError("ruraq: programs in one ELF must use the same license")
		}
		if program.Type == ebpf.LSM && !gplCompatibleLicense(program.License) {
			return nil, FormatError("ruraq: LSM programs require a GPL-compatible BPF object license")
		}
		if program.Type == ebpf.StructOps {
			if !gplCompatibleLicense(program.License) {
				return nil, FormatError("ruraq: struct_ops requires a GPL-compatible BPF object license")
			}
		}
		if err := validateKernelHelperLicense(program.Instructions, item.coreRelocations, program.License); err != nil {
			return nil, err
		}
		if strings.ContainsRune(program.Name, '\x00') || program.Name == "" {
			return nil, FormatError("ruraq: program name is empty or contains a NUL byte")
		}
		if _, exists := programNames[program.Name]; exists {
			return nil, FormatError("ruraq: duplicate program name %q", program.Name)
		}
		programNames[program.Name] = struct{}{}
		if program.SectionName == "" || program.SectionName == ".text" {
			return nil, FormatError("ruraq: program section is empty or reserved")
		}
		if _, exists := sectionSet[program.SectionName]; !exists {
			sectionSet[program.SectionName] = struct{}{}
			sectionOrder = append(sectionOrder, program.SectionName)
		}
		if len(item.functionSymbols) == 0 {
			return nil, FormatError("ruraq: object has no entry function symbol")
		}
		part, err := splitObjectFunctions(program.Instructions, item.functionSymbols, program.Name, item.btfSources)
		if err != nil {
			return nil, err
		}
		for index := range part {
			if index == 0 {
				part[index].section = program.SectionName
			} else {
				part[index].section = ".text"
			}
		}
		functions = append(functions, part...)
		allCoreRelocations = append(allCoreRelocations, item.coreRelocations...)
		allBTFTypes = append(allBTFTypes, item.btfTypes...)
		includeBTF = includeBTF || item.includeBTF
	}

	sectionCode := make(map[string][]byte, len(sectionOrder)+1)
	sectionOffsets := make(map[string]uint64, len(sectionOrder)+1)
	dataSymbolIndexes := make(map[string]uint32)
	dataSymbolCount := 0
	dataVariableCount := 0
	for _, section := range dataSections {
		dataSymbolCount++
		dataVariableCount += len(section.variables)
		dataSymbolIndexes[section.name] = uint32(dataSymbolCount)
	}
	functionIndexes := make(map[string]uint32, len(functions))
	functionValues := make(map[string]uint64, len(functions))
	for index := range functions {
		function := &functions[index]
		if _, exists := functionIndexes[function.symbol]; exists {
			return nil, FormatError("ruraq: duplicate object function symbol %q", function.symbol)
		}
		functionIndexes[function.symbol] = uint32(dataSymbolCount + dataVariableCount + index + 1)
		function.value = sectionOffsets[function.section]
		functionValues[function.symbol] = function.value
		sectionOffsets[function.section] += function.instructions.Size()
	}

	mapData, mapSymbols, err := encodeMapDefinitions(objectMapResources, sourcePackagePath)
	if err != nil {
		return nil, WrapError("ruraq: encode BTF map definitions", err)
	}
	kfuncSet := make(map[string]struct{})
	for _, item := range programs {
		for _, name := range referencedKfuncNames(item.program.Instructions) {
			kfuncSet[name] = struct{}{}
		}
	}
	kfuncNames := slices.Sorted(stdmaps.Keys(kfuncSet))
	mapSymbolIndexes := make(map[string]uint32, len(mapSymbols))
	for index, symbol := range mapSymbols {
		mapSymbolIndexes[symbol.name] = uint32(dataSymbolCount + dataVariableCount + len(functions) + index + 1)
	}
	kfuncSymbolIndexes := make(map[string]uint32, len(kfuncNames))
	for index, name := range kfuncNames {
		kfuncSymbolIndexes[name] = uint32(dataSymbolCount + dataVariableCount + len(functions) + len(mapSymbols) + index + 1)
	}
	sectionRelocations := make(map[string][]objectRelocation, len(sectionOrder)+1)
	var metadataSections []objectSection
	localTypeIDs := make(map[string]uint32)
	if len(allCoreRelocations) != 0 && !includeBTF {
		return nil, FormatError("ruraq: CO-RE relocations require BTF metadata")
	}
	if includeBTF {
		btfData, extData, resolvedTypeIDs, err := buildBTFObjectSections(functions, allCoreRelocations, allBTFTypes, kfuncNames, objectMapResources, byteOrder, sourcePackagePath)
		if err != nil {
			return nil, WrapError("ruraq: generate BTF metadata", err)
		}
		localTypeIDs = resolvedTypeIDs
		metadataSections = append(metadataSections,
			objectSection{name: ".BTF", typ: elf.SHT_PROGBITS, data: btfData, align: 4},
			objectSection{name: ".BTF.ext", typ: elf.SHT_PROGBITS, data: extData, align: 4},
		)
	}
	if err := applyLocalTypeIDRelocations(programs, functions, allCoreRelocations, localTypeIDs); err != nil {
		return nil, err
	}
	for index := range functions {
		function := &functions[index]
		var relocations []objectRelocation
		function.code, relocations, err = marshalObjectFunction(*function, functionIndexes, functionValues, mapSymbolIndexes, dataSymbolIndexes, kfuncSymbolIndexes, functions[0].symbol, function.value, byteOrder)
		if err != nil {
			return nil, WrapError(fmt.Sprintf("ruraq: encode function %s", function.name), err)
		}
		sectionCode[function.section] = append(sectionCode[function.section], function.code...)
		sectionRelocations[function.section] = append(sectionRelocations[function.section], relocations...)
	}
	object, err := buildELFPrograms(programs, functions, sectionOrder, sectionCode, sectionRelocations, mapData, mapSymbols, dataSections, kfuncNames, metadataSections, byteOrder, structOpsTables)
	if err != nil {
		return nil, err
	}
	wantPrograms := make(map[string]*ebpf.ProgramSpec, len(programs))
	for _, item := range programs {
		wantPrograms[item.program.Name] = item.program
	}
	wantObjectMaps := expectedCiliumObjectMaps(objectMaps, objectMapResources, dataSections, sectionRelocations)
	for _, tbl := range structOpsTables {
		wantObjectMaps[tbl.mapName] = &ebpf.MapSpec{
			Type: ebpf.StructOpsMap, KeySize: 4, ValueSize: tbl.btfStruct.Size, MaxEntries: 1, Flags: bpfFlagLink,
		}
	}
	if err := validateCiliumProgramsObject(object, wantPrograms, wantObjectMaps); err != nil {
		return nil, err
	}
	return object, nil
}

// expectedCiliumObjectMaps returns maps the ELF reader materializes. Explicit
// BPF maps are represented in .maps. Data sections are materialized when they
// have a variable symbol or a relocation from program code; unreferenced
// anonymous sections are discarded by the Cilium ELF reader.
func expectedCiliumObjectMaps(maps map[string]*ebpf.MapSpec, resources map[string]mapResource, dataSections []objectDataSection, relocations map[string][]objectRelocation) map[string]*ebpf.MapSpec {
	dataSectionSymbols := make(map[string]uint32, len(dataSections))
	for index, section := range dataSections {
		dataSectionSymbols[section.name] = uint32(index + 1)
	}
	referencedSymbols := make(map[uint32]bool)
	for _, sectionRelocations := range relocations {
		for _, relocation := range sectionRelocations {
			referencedSymbols[relocation.symbolIndex] = true
		}
	}
	dataSectionsByName := make(map[string]objectDataSection, len(dataSections))
	for _, section := range dataSections {
		dataSectionsByName[section.name] = section
	}

	want := make(map[string]*ebpf.MapSpec, len(maps))
	for name, spec := range maps {
		resource, ok := resources[name]
		if !ok {
			continue
		}
		if !resource.dataSection {
			want[name] = spec
			continue
		}
		section := dataSectionsByName[name]
		if len(section.variables) != 0 || referencedSymbols[dataSectionSymbols[name]] {
			want[name] = spec
		}
	}
	return want
}

func applyLocalTypeIDRelocations(programs []objectProgram, functions []objectFunction, relocations []coreRelocation, localTypeIDs map[string]uint32) error {
	for _, relocation := range relocations {
		if !relocation.usesTypeIDImmediate() {
			continue
		}
		localTypeID, ok := localTypeIDs[relocation.symbol]
		if !ok || localTypeID == 0 {
			return FormatError("ruraq: local type-ID relocation %q has no BTF type ID", relocation.symbol)
		}
		functionMatches := 0
		for functionIndex := range functions {
			for instructionIndex := range functions[functionIndex].instructions {
				instruction := &functions[functionIndex].instructions[instructionIndex]
				if instruction.Symbol() != relocation.symbol {
					continue
				}
				if !instruction.OpCode.IsDWordLoad() {
					return FormatError("ruraq: local type-ID relocation %q does not name a 64-bit immediate load", relocation.symbol)
				}
				instruction.Constant = int64(localTypeID)
				functionMatches++
			}
		}
		if functionMatches != 1 {
			return FormatError("ruraq: local type-ID relocation %q names %d object instructions, want one", relocation.symbol, functionMatches)
		}
		programMatches := 0
		for _, program := range programs {
			for instructionIndex := range program.program.Instructions {
				instruction := &program.program.Instructions[instructionIndex]
				if instruction.Symbol() != relocation.symbol {
					continue
				}
				instruction.Constant = int64(localTypeID)
				programMatches++
			}
		}
		if programMatches != 1 {
			return FormatError("ruraq: local type-ID relocation %q appears in %d program instruction streams, want one", relocation.symbol, programMatches)
		}
	}
	return nil
}

func referencedKfuncNames(instructions asm.Instructions) []string {
	set := make(map[string]struct{})
	for _, instruction := range instructions {
		if instruction.IsKfuncCall() && instruction.Reference() != "" {
			set[instruction.Reference()] = struct{}{}
		}
	}
	return slices.Sorted(stdmaps.Keys(set))
}

func splitObjectFunctions(instructions asm.Instructions, symbols []string, entryName string, btfSources map[string]btfSourceLocation) ([]objectFunction, error) {
	known := make(map[string]struct{}, len(symbols))
	for index, symbol := range symbols {
		if symbol == "" {
			return nil, FormatError("ruraq: empty function symbol at index %d", index)
		}
		if _, exists := known[symbol]; exists {
			return nil, FormatError("ruraq: duplicate function symbol %q", symbol)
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
			return nil, FormatError("ruraq: function symbol %q occurs more than once", name)
		}
		startByName[name] = index
		starts = append(starts, index)
	}
	if len(starts) != len(symbols) {
		return nil, FormatError("ruraq: instruction stream has %d function symbols, expected %d", len(starts), len(symbols))
	}
	for _, name := range symbols {
		if _, ok := startByName[name]; !ok {
			return nil, FormatError("ruraq: function symbol %q is missing from instruction stream", name)
		}
	}
	if startByName[symbols[0]] != 0 {
		return nil, FormatError("ruraq: entry function is not first in instruction stream")
	}
	for index := 1; index < len(starts); index++ {
		if starts[index-1] >= starts[index] {
			return nil, FormatError("ruraq: function symbols are not ordered in instruction stream")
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

	functions := make([]objectFunction, len(symbols))
	for index, name := range symbols {
		start := startByName[name]
		end := endByName[name]
		functions[index] = objectFunction{
			name:         name,
			symbol:       name,
			instructions: instructions[start:end],
			source:       btfSources[name],
		}
	}
	functions[0].name = entryName
	return functions, nil
}

func marshalObjectFunction(function objectFunction, functionIndexes map[string]uint32, functionValues map[string]uint64, mapSymbols, dataSymbols, kfuncSymbols map[string]uint32, entrySymbol string, sectionOffset uint64, byteOrder binary.ByteOrder) ([]byte, []objectRelocation, error) {
	code := append(asm.Instructions(nil), function.instructions...)
	emittedName := function.name
	var relocations []objectRelocation
	iterator := code.Iterate()
	for iterator.Next() {
		instruction := *iterator.Ins
		if instruction.Symbol() == function.symbol && emittedName != function.symbol {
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
				return nil, nil, FormatError("kfunc call references unknown symbol %q", reference)
			}
			relocations = append(relocations, objectRelocation{
				offset:      sectionOffset + iterator.Offset.Bytes(),
				symbolIndex: symbolIndex,
				typeID:      bpfRel64_32,
			})
			code[iterator.Index] = instruction.WithReference("")
			continue
		}
		if instruction.IsFunctionReference() && instruction.Src == asm.PseudoFunc {
			symbolIndex, ok := functionIndexes[reference]
			if !ok {
				return nil, nil, FormatError("callback reference names unknown subprogram %q", reference)
			}
			functionOffset, ok := functionValues[reference]
			if !ok || functionOffset > math.MaxInt64 {
				return nil, nil, FormatError("callback reference %q has no representable instruction offset", reference)
			}
			instruction.Constant = int64(functionOffset)
			relocations = append(relocations, objectRelocation{
				offset:      sectionOffset + iterator.Offset.Bytes(),
				symbolIndex: symbolIndex,
				typeID:      bpfRel64_64,
			})
			code[iterator.Index] = instruction.WithReference("")
			continue
		}
		if instruction.OpCode.JumpOp() == asm.Call {
			symbolIndex, ok := functionIndexes[reference]
			if !ok || reference == entrySymbol {
				return nil, nil, FormatError("call references unknown or invalid subprogram %q", reference)
			}
			relocations = append(relocations, objectRelocation{
				offset:      sectionOffset + iterator.Offset.Bytes(),
				symbolIndex: symbolIndex,
				typeID:      bpfRel64_32,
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
				return nil, nil, FormatError("map or data load references unknown symbol %q", reference)
			}
			relocations = append(relocations, objectRelocation{
				offset:      sectionOffset + iterator.Offset.Bytes(),
				symbolIndex: symbolIndex,
				typeID:      bpfRel64_64,
			})
			code[iterator.Index] = instruction.WithReference("")
			continue
		}
		if reference == function.symbol && emittedName != function.symbol {
			code[iterator.Index] = instruction.WithReference(emittedName)
		}
	}

	var encoded bytes.Buffer
	if err := code.Marshal(&encoded, byteOrder); err != nil {
		return nil, nil, err
	}
	if encoded.Len() == 0 || encoded.Len()%8 != 0 {
		return nil, nil, FormatError("encoded instruction stream has invalid size %d", encoded.Len())
	}
	encodedCode := encoded.Bytes()
	if err := restoreArenaAddressSpaceCasts(code, encodedCode, byteOrder); err != nil {
		return nil, nil, err
	}
	return encodedCode, relocations, nil
}

// restoreArenaAddressSpaceCasts restores the reserved instruction fields that
// Cilium's asm encoder normalizes as ordinary MOV fields. The object writer
// emits the kernel ABI instruction directly so fixture modules that select
// their own Cilium version still produce a loadable arena object.
func restoreArenaAddressSpaceCasts(code asm.Instructions, encoded []byte, byteOrder binary.ByteOrder) error {
	iterator := code.Iterate()
	for iterator.Next() {
		instruction := *iterator.Ins
		if !isArenaAddressSpaceCast(instruction) {
			continue
		}

		offset := iterator.Offset.Bytes()
		end := offset + asm.InstructionSize
		if end > uint64(len(encoded)) {
			return FormatError("arena address-space cast at instruction %d exceeds encoded stream", iterator.Index)
		}
		if instruction.Constant < 0 || instruction.Constant > math.MaxUint32 {
			return FormatError("arena address-space cast has invalid address-space encoding %d", instruction.Constant)
		}

		byteOrder.PutUint16(encoded[offset+2:offset+4], uint16(instruction.Offset))
		byteOrder.PutUint32(encoded[offset+4:offset+8], uint32(instruction.Constant))
	}
	return nil
}

func buildELFPrograms(programs []objectProgram, functions []objectFunction, programSections []string, code map[string][]byte, relocations map[string][]objectRelocation, mapData []byte, mapSymbols []objectMapSymbol, dataSections []objectDataSection, kfuncNames []string, metadataSections []objectSection, byteOrder binary.ByteOrder, structOpsTables []structOpsTableEmission) ([]byte, error) {
	for section, instructions := range code {
		if section == "" || len(instructions)%8 != 0 {
			return nil, FormatError("ruraq: encoded instruction stream for %q has invalid size %d", section, len(instructions))
		}
	}
	if len(programs) == 0 || programs[0].program == nil {
		return nil, FormatError("ruraq: object has no programs")
	}
	dataVariableCount := 0
	for _, dataSection := range dataSections {
		dataVariableCount += len(dataSection.variables)
	}
	sections := []objectSection{
		{},
		{name: "license", typ: elf.SHT_PROGBITS, flags: elf.SHF_ALLOC, data: append([]byte(programs[0].program.License), 0), align: 1},
	}
	sectionIndexes := make(map[string]uint16, len(programSections)+1)
	for _, name := range programSections {
		sectionIndexes[name] = uint16(len(sections))
		sections = append(sections, objectSection{name: name, typ: elf.SHT_PROGBITS, flags: elf.SHF_ALLOC | elf.SHF_EXECINSTR, data: code[name], align: 8})
	}
	if textCode := code[".text"]; len(textCode) != 0 {
		sectionIndexes[".text"] = uint16(len(sections))
		sections = append(sections, objectSection{name: ".text", typ: elf.SHT_PROGBITS, flags: elf.SHF_ALLOC | elf.SHF_EXECINSTR, data: textCode, align: 8})
	}
	dataIndexes := make(map[string]uint16, len(dataSections))
	for _, dataSection := range dataSections {
		if sectionSize(dataSection) == 0 || dataSection.noBits && len(dataSection.data) != 0 || !dataSection.noBits && uint64(len(dataSection.data)) != sectionSize(dataSection) {
			return nil, FormatError("ruraq: encode %s: empty data section", dataSection.name)
		}
		dataIndexes[dataSection.name] = uint16(len(sections))
		typ := elf.SHT_PROGBITS
		flags := elf.SHF_ALLOC
		if dataSection.writable {
			flags |= elf.SHF_WRITE
		}
		if dataSection.noBits {
			typ = elf.SHT_NOBITS
		}
		sections = append(sections, objectSection{
			name: dataSection.name, typ: typ, flags: flags, data: dataSection.data,
			size: sectionSize(dataSection), align: max(uint64(1), dataSection.align),
		})
	}
	mapSectionIndex := uint16(0)
	if len(mapSymbols) != 0 {
		mapSectionIndex = uint16(len(sections))
		sections = append(sections, objectSection{name: ".maps", typ: elf.SHT_PROGBITS, flags: elf.SHF_ALLOC | elf.SHF_WRITE, data: mapData, align: 8})
	}
	relocatableSections := append(append([]string(nil), programSections...), ".text")
	if len(structOpsTables) != 0 {
		funcSymByName := make(map[string]uint32, len(functions))
		for index, fn := range functions {
			funcSymByName[fn.name] = uint32(len(dataSections) + dataVariableCount + 1 + index)
		}
		var totalSize uint32
		var tableRelocs []objectRelocation
		for _, tbl := range structOpsTables {
			if end := tbl.offset + tbl.btfStruct.Size; end > totalSize {
				totalSize = end
			}
			for _, rel := range tbl.relocs {
				symIdx, ok := funcSymByName[rel.entryName]
				if !ok {
					return nil, FormatError("ruraq: struct_ops callback %q has no ELF function symbol", rel.entryName)
				}
				tableRelocs = append(tableRelocs, objectRelocation{
					offset:      uint64(tbl.offset) + rel.memberOffset,
					symbolIndex: symIdx,
					typeID:      bpfRel64Abs64,
				})
			}
		}
		sectionIndexes[structOpsLinkSection] = uint16(len(sections))
		sections = append(sections, objectSection{
			name: structOpsLinkSection, typ: elf.SHT_PROGBITS, flags: elf.SHF_ALLOC | elf.SHF_WRITE,
			data: make([]byte, totalSize), align: 8,
		})
		relocations[structOpsLinkSection] = tableRelocs
		relocatableSections = append(relocatableSections, structOpsLinkSection)
	}
	sectionsByName := make(map[string]uint32, len(programSections)+1)
	for _, section := range relocatableSections {
		if len(relocations[section]) == 0 {
			continue
		}
		sectionsByName[section] = uint32(len(sections))
		sections = append(sections, objectSection{name: ".rel" + section, typ: elf.SHT_REL, data: encodeRelocations(relocations[section], byteOrder), align: 8, entrySize: elfRelSize})
	}
	sections = append(sections, metadataSections...)

	stringTable := []byte{0}
	stringOffsets := make(map[string]uint32, len(functions)+len(mapSymbols)+len(kfuncNames)+dataVariableCount)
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
		if _, exists := stringOffsets[function.name]; exists {
			return nil, FormatError("ruraq: duplicate object symbol %q", function.name)
		}
		addString(function.name)
	}
	for _, dataSection := range dataSections {
		for _, variable := range dataSection.variables {
			if _, exists := stringOffsets[variable.name]; exists {
				return nil, FormatError("ruraq: duplicate data variable symbol %q", variable.name)
			}
			addString(variable.name)
		}
	}
	for _, mapSymbol := range mapSymbols {
		if _, exists := stringOffsets[mapSymbol.name]; exists {
			return nil, FormatError("ruraq: duplicate object symbol %q", mapSymbol.name)
		}
		addString(mapSymbol.name)
	}
	for _, name := range kfuncNames {
		addString(name)
	}
	for _, tbl := range structOpsTables {
		if _, exists := stringOffsets[tbl.mapName]; exists {
			return nil, FormatError("ruraq: duplicate struct_ops symbol %q", tbl.mapName)
		}
		addString(tbl.mapName)
	}
	strtabIndex := uint32(len(sections))
	sections = append(sections, objectSection{name: ".strtab", typ: elf.SHT_STRTAB, data: stringTable, align: 1})
	symtabIndex := uint32(len(sections))

	dataSymbolCount := len(dataSections)
	symbolCount := 1 + dataSymbolCount + dataVariableCount + len(functions) + len(mapSymbols) + len(kfuncNames) + len(structOpsTables)
	symbolTable := make([]byte, symbolCount*elfSymbolSize)
	for index, dataSection := range dataSections {
		symbolIndex := index + 1
		symbol := symbolTable[symbolIndex*elfSymbolSize : (symbolIndex+1)*elfSymbolSize]
		symbol[4] = elf.ST_INFO(elf.STB_LOCAL, elf.STT_SECTION)
		byteOrder.PutUint16(symbol[6:8], dataIndexes[dataSection.name])
	}
	dataVariableStart := dataSymbolCount + 1
	dataVariableIndex := 0
	for _, dataSection := range dataSections {
		for _, variable := range dataSection.variables {
			symbolIndex := dataVariableStart + dataVariableIndex
			symbol := symbolTable[symbolIndex*elfSymbolSize : (symbolIndex+1)*elfSymbolSize]
			byteOrder.PutUint32(symbol[0:4], stringOffsets[variable.name])
			symbol[4] = elf.ST_INFO(elf.STB_GLOBAL, elf.STT_OBJECT)
			byteOrder.PutUint16(symbol[6:8], dataIndexes[dataSection.name])
			byteOrder.PutUint64(symbol[8:16], uint64(variable.offset))
			byteOrder.PutUint64(symbol[16:24], uint64(variable.size))
			dataVariableIndex++
		}
	}
	for index, function := range functions {
		symbolIndex := dataSymbolCount + dataVariableCount + index + 1
		symbol := symbolTable[symbolIndex*elfSymbolSize : (symbolIndex+1)*elfSymbolSize]
		byteOrder.PutUint32(symbol[0:4], stringOffsets[function.name])
		symbol[4] = elf.ST_INFO(elf.STB_GLOBAL, elf.STT_FUNC)
		sectionIndex := sectionIndexes[function.section]
		if sectionIndex == 0 {
			return nil, FormatError("ruraq: function %q refers to missing ELF section %q", function.name, function.section)
		}
		byteOrder.PutUint16(symbol[6:8], sectionIndex)
		byteOrder.PutUint64(symbol[8:16], function.value)
		byteOrder.PutUint64(symbol[16:24], uint64(len(function.code)))
	}
	for index, mapSymbol := range mapSymbols {
		symbolIndex := dataSymbolCount + dataVariableCount + len(functions) + index + 1
		symbol := symbolTable[symbolIndex*elfSymbolSize : (symbolIndex+1)*elfSymbolSize]
		byteOrder.PutUint32(symbol[0:4], stringOffsets[mapSymbol.name])
		symbol[4] = elf.ST_INFO(elf.STB_GLOBAL, elf.STT_OBJECT)
		byteOrder.PutUint16(symbol[6:8], mapSectionIndex)
		byteOrder.PutUint64(symbol[8:16], mapSymbol.offset)
		byteOrder.PutUint64(symbol[16:24], mapSymbol.size)
	}
	kfuncStart := dataSymbolCount + dataVariableCount + len(functions) + len(mapSymbols) + 1
	for index, name := range kfuncNames {
		symbol := symbolTable[(kfuncStart+index)*elfSymbolSize : (kfuncStart+index+1)*elfSymbolSize]
		byteOrder.PutUint32(symbol[0:4], stringOffsets[name])
		symbol[4] = elf.ST_INFO(elf.STB_GLOBAL, elf.STT_NOTYPE)
		// SHN_UNDEF (zero) keeps the kfunc as a linker-resolved kernel symbol.
	}
	structOpsStart := kfuncStart + len(kfuncNames)
	for index, tbl := range structOpsTables {
		symbol := symbolTable[(structOpsStart+index)*elfSymbolSize : (structOpsStart+index+1)*elfSymbolSize]
		byteOrder.PutUint32(symbol[0:4], stringOffsets[tbl.mapName])
		symbol[4] = elf.ST_INFO(elf.STB_GLOBAL, elf.STT_OBJECT)
		byteOrder.PutUint16(symbol[6:8], sectionIndexes[structOpsLinkSection])
		byteOrder.PutUint64(symbol[8:16], uint64(tbl.offset))
		byteOrder.PutUint64(symbol[16:24], uint64(tbl.btfStruct.Size))
	}
	sections[strtabIndex].data = stringTable
	sections = append(sections, objectSection{name: ".symtab", typ: elf.SHT_SYMTAB, data: symbolTable, align: 8, link: strtabIndex, info: uint32(dataSymbolCount + 1), entrySize: elfSymbolSize})
	for section, relocationIndex := range sectionsByName {
		sections[relocationIndex].link = symtabIndex
		sections[relocationIndex].info = uint32(sectionIndexes[section])
	}

	// Only emit a slog note when at least one program uses log/slog.
	// Programs without slog produce 100% standard BPF ELF objects.
	if sites, err := collectSlogSites(programs); err != nil {
		return nil, err
	} else if len(sites) > 0 {
		noteBytes, err := encodeSlogNote(sites, byteOrder)
		if err != nil {
			return nil, err
		}
		sections = append(sections, objectSection{
			name:  slogNoteSection,
			typ:   elf.SHT_NOTE,
			data:  noteBytes,
			align: 4,
		})
	}

	sectionNameTable := []byte{0}
	sectionNameOffsets := make([]uint32, len(sections)+1)
	for index := 1; index < len(sections); index++ {
		sectionNameOffsets[index] = uint32(len(sectionNameTable))
		sectionNameTable = append(sectionNameTable, sections[index].name...)
		sectionNameTable = append(sectionNameTable, 0)
	}
	sectionNameIndex := uint16(len(sections))
	sections = append(sections, objectSection{name: ".shstrtab", typ: elf.SHT_STRTAB, data: sectionNameTable, align: 1})
	sectionNameOffsets[sectionNameIndex] = uint32(len(sectionNameTable))
	sectionNameTable = append(sectionNameTable, ".shstrtab"...)
	sectionNameTable = append(sectionNameTable, 0)
	sections[sectionNameIndex].data = sectionNameTable

	file := make([]byte, elfHeaderSize)
	for index := 1; index < len(sections); index++ {
		section := &sections[index]
		file = alignBytes(file, section.align)
		section.offset = uint64(len(file))
		if section.typ != elf.SHT_NOBITS {
			file = append(file, section.data...)
		}
	}
	file = alignBytes(file, 8)
	sectionHeaderOffset := uint64(len(file))
	for index := range sections {
		file = appendSectionHeader(file, sections[index], sectionNameOffsets[index], byteOrder)
	}
	writeELFHeader(file[:elfHeaderSize], sectionHeaderOffset, uint16(len(sections)), sectionNameIndex, byteOrder)
	if err := validateELFReader(bytes.NewReader(file)); err != nil {
		return nil, err
	}
	return file, nil
}

func encodeRelocations(relocations []objectRelocation, byteOrder binary.ByteOrder) []byte {
	data := make([]byte, 0, len(relocations)*elfRelSize)
	for _, relocation := range relocations {
		var entry [elfRelSize]byte
		byteOrder.PutUint64(entry[0:8], relocation.offset)
		// The symbol table starts with the null symbol, then the entry function.
		// Helper symbols therefore have indices starting at 2.
		byteOrder.PutUint64(entry[8:16], uint64(relocation.symbolIndex)<<32|uint64(relocation.typeID))
		data = append(data, entry[:]...)
	}
	return data
}

func alignBytes(data []byte, alignment uint64) []byte {
	if alignment <= 1 {
		return data
	}
	padding := (int(alignment) - len(data)%int(alignment)) % int(alignment)
	return append(data, make([]byte, padding)...)
}

func appendSectionHeader(data []byte, section objectSection, nameOffset uint32, byteOrder binary.ByteOrder) []byte {
	var header [elfSectionSize]byte
	byteOrder.PutUint32(header[0:4], nameOffset)
	byteOrder.PutUint32(header[4:8], uint32(section.typ))
	byteOrder.PutUint64(header[8:16], uint64(section.flags))
	byteOrder.PutUint64(header[24:32], section.offset)
	size := section.size
	if size == 0 {
		size = uint64(len(section.data))
	}
	byteOrder.PutUint64(header[32:40], size)
	byteOrder.PutUint32(header[40:44], section.link)
	byteOrder.PutUint32(header[44:48], section.info)
	byteOrder.PutUint64(header[48:56], section.align)
	byteOrder.PutUint64(header[56:64], section.entrySize)
	return append(data, header[:]...)
}

func writeELFHeader(header []byte, sectionOffset uint64, sectionCount, sectionNameIndex uint16, byteOrder binary.ByteOrder) {
	copy(header[:4], []byte{0x7f, 'E', 'L', 'F'})
	header[elf.EI_CLASS] = byte(elf.ELFCLASS64)
	header[elf.EI_DATA] = byte(elf.ELFDATA2LSB)
	header[elf.EI_VERSION] = byte(elf.EV_CURRENT)
	header[elf.EI_OSABI] = byte(elf.ELFOSABI_NONE)
	byteOrder.PutUint16(header[16:18], uint16(elf.ET_REL))
	byteOrder.PutUint16(header[18:20], uint16(elf.EM_BPF))
	byteOrder.PutUint32(header[20:24], uint32(elf.EV_CURRENT))
	byteOrder.PutUint64(header[40:48], sectionOffset)
	byteOrder.PutUint16(header[52:54], elfHeaderSize)
	byteOrder.PutUint16(header[58:60], elfSectionSize)
	byteOrder.PutUint16(header[60:62], sectionCount)
	byteOrder.PutUint16(header[62:64], sectionNameIndex)
}

func validateELFReader(reader io.ReaderAt) error {
	if _, err := elf.NewFile(reader); err != nil {
		return WrapError("ruraq: generated invalid ELF", err)
	}
	return nil
}

func validateCiliumProgramsObject(object []byte, want map[string]*ebpf.ProgramSpec, wantMaps map[string]*ebpf.MapSpec) error {
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		return WrapError("ruraq: generated ELF is not readable by Cilium", err)
	}
	if len(collection.Programs) != len(want) || len(collection.Maps) != len(wantMaps) {
		return FormatError("ruraq: generated ELF has %d programs and maps %v, want %d programs and maps %v", len(collection.Programs), mapNames(collection.Maps), len(want), mapNames(wantMaps))
	}
	for name, expected := range wantMaps {
		actual := collection.Maps[name]
		valueMatches := actual != nil && (actual.ValueSize == expected.ValueSize || (expected.Type == ebpf.PerfEventArray && actual.ValueSize == 0))
		if actual == nil || actual.Type != expected.Type || actual.KeySize != expected.KeySize || !valueMatches || actual.MaxEntries != expected.MaxEntries {
			return FormatError("ruraq: generated ELF did not preserve map %q metadata (got %+v, want type=%v key=%d val=%d max=%d)",
				name, actual, expected.Type, expected.KeySize, expected.ValueSize, expected.MaxEntries)
		}
		if expected.Type == ebpf.StructOpsMap && actual.Flags != expected.Flags {
			return FormatError("ruraq: generated ELF did not preserve struct_ops map %q link flags", name)
		}
	}
	for name, expected := range want {
		program := collection.Programs[name]
		if program == nil || program.Type != expected.Type || program.SectionName != expected.SectionName || program.License != expected.License {
			return FormatError("ruraq: generated ELF did not preserve program metadata for %q", name)
		}
		if program.AttachTo != expected.AttachTo || program.AttachType != expected.AttachType || program.Flags != expected.Flags {
			return FormatError("ruraq: generated ELF did not preserve attach target, attach type, or flags for %q", name)
		}
		symbols, err := program.Instructions.SymbolOffsets()
		if err != nil {
			return WrapError(fmt.Sprintf("ruraq: generated ELF program %q has duplicate instruction symbols", name), err)
		}
		for _, reference := range program.Instructions.FunctionReferences() {
			if _, ok := symbols[reference]; !ok {
				return FormatError("ruraq: generated ELF program %q has unresolved subprogram reference %q", name, reference)
			}
		}
	}
	return nil
}

func mapNames(specs map[string]*ebpf.MapSpec) []string {
	return slices.Sorted(stdmaps.Keys(specs))
}

type ELFSectionInfo struct {
	Name string `json:"name"`
	Type string `json:"type"`
	Size uint64 `json:"size"`
}

// ELFProgramInfo describes a loadable BPF entry recovered by Cilium's ELF
// reader. Its instruction metrics cover the entry and its linked subprograms.
type ELFProgramInfo struct {
	Name             string `json:"name"`
	Section          string `json:"section"`
	ProgramType      string `json:"programType"`
	Instructions     int    `json:"instructions"`
	InstructionSlots uint64 `json:"instructionSlots"`
	// RegisterMoves counts register-to-register MOV32 and MOV64.
	RegisterMoves int `json:"registerMoves"`
	// FramePointerLoads and FramePointerStores count memory operations with
	// R10 as the direct base. Atomic read-modify-write counts as a store.
	FramePointerLoads  int                     `json:"framePointerLoads"`
	FramePointerStores int                     `json:"framePointerStores"`
	Capabilities       []CapabilityRequirement `json:"capabilities,omitempty"`
}

func (info *ELFProgramInfo) measureInstructions(instructions asm.Instructions) {
	info.Instructions = len(instructions)
	info.InstructionSlots = instructions.Size() / asm.InstructionSize
	// Cilium encodes load-acquire in the atomic store class, with the
	// memory base in Src like other loads.
	loadAcquire := asm.LoadAcquire(asm.R0, asm.R0, asm.Word, 0).OpCode.AtomicOp()
	for _, instruction := range instructions {
		opcode := instruction.OpCode
		if opcode.ALUOp() == asm.Mov && opcode.Source() == asm.RegSource {
			info.RegisterMoves++
		}
		class, mode := opcode.Class(), opcode.Mode()
		switch {
		case class == asm.LdXClass && (mode == asm.MemMode || mode == asm.MemSXMode),
			opcode.AtomicOp() == loadAcquire:
			if instruction.Src == asm.R10 {
				info.FramePointerLoads++
			}
		case class == asm.StClass && mode == asm.MemMode,
			class == asm.StXClass && (mode == asm.MemMode || mode == asm.AtomicMode):
			if instruction.Dst == asm.R10 {
				info.FramePointerStores++
			}
		}
	}
}

// ELFMapInfo describes one map definition recovered from the object.
type ELFMapInfo struct {
	Name       string `json:"name"`
	Type       string `json:"type"`
	KeySize    uint32 `json:"keySize"`
	ValueSize  uint32 `json:"valueSize"`
	MaxEntries uint32 `json:"maxEntries"`
}

// ELFInspection is a structural summary of an object; it does not claim that
// any kernel accepted or executed the object.
type ELFInspection struct {
	ELFSHA256 string           `json:"elfSHA256"`
	BTFSHA256 string           `json:"btfSHA256,omitempty"`
	Sections  []ELFSectionInfo `json:"sections"`
	Programs  []ELFProgramInfo `json:"programs"`
	Maps      []ELFMapInfo     `json:"maps"`
}

func sha256Hex(contents []byte) string {
	digest := sha256.Sum256(contents)
	return hex.EncodeToString(digest[:])
}

// InspectELF parses an object with both the standard ELF reader and Cilium's
// collection parser, then reports sections, entries, maps, and digests.
func InspectELF(object []byte) (ELFInspection, error) {
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		return ELFInspection{}, WrapError("ruraq: parse ELF", err)
	}
	defer func() { _ = file.Close() }()
	inspection := ELFInspection{ELFSHA256: sha256Hex(object)}
	if section := file.Section(".BTF"); section != nil {
		contents, err := section.Data()
		if err != nil {
			return ELFInspection{}, WrapError("ruraq: read ELF .BTF section", err)
		}
		inspection.BTFSHA256 = sha256Hex(contents)
	}
	for _, section := range file.Sections {
		inspection.Sections = append(inspection.Sections, ELFSectionInfo{
			Name: section.Name,
			Type: section.Type.String(),
			Size: section.Size,
		})
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		return ELFInspection{}, WrapError("ruraq: parse BPF collection from ELF", err)
	}
	for name, program := range collection.Programs {
		info := ELFProgramInfo{
			Name: name, Section: program.SectionName, ProgramType: ProgramTypeName(program.Type),
			Capabilities: RequirementsForProgram(program, collection.Maps),
		}
		info.measureInstructions(program.Instructions)
		inspection.Programs = append(inspection.Programs, info)
	}
	sort.Slice(inspection.Programs, func(i, j int) bool { return inspection.Programs[i].Name < inspection.Programs[j].Name })
	for name, spec := range collection.Maps {
		if spec == nil {
			continue
		}
		inspection.Maps = append(inspection.Maps, ELFMapInfo{
			Name: name, Type: spec.Type.String(), KeySize: spec.KeySize,
			ValueSize: spec.ValueSize, MaxEntries: spec.MaxEntries,
		})
	}
	sort.Slice(inspection.Maps, func(i, j int) bool { return inspection.Maps[i].Name < inspection.Maps[j].Name })
	sort.Slice(inspection.Sections, func(i, j int) bool { return inspection.Sections[i].Name < inspection.Sections[j].Name })
	return inspection, nil
}

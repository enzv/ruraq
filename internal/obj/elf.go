// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package obj implements BPF ELF object assembly primitives, data-section
// management, slog note encoding, and ELF inspection.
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

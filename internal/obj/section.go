// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package obj

import (
	"bytes"
	"encoding/binary"
	"go/types"
	"math"
	"strings"

	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
)

// MaxRodataBlobBytes caps the byte size of any single interned .rodata blob
// (such as a promoted constant scalar array or folded lookup table).
const MaxRodataBlobBytes = 256 * 1024

// DataVariable describes one global variable laid out inside a BPF data section.
type DataVariable struct {
	Name     string
	Offset   uint32
	Size     uint32
	TypeName string
	Type     btf.Type
}

// DataSection describes a .data, .rodata, or .bss section emitted into a BPF ELF.
type DataSection struct {
	Name      string
	Data      []byte
	Size      uint64
	Writable  bool
	NoBits    bool
	Align     uint64
	Variables []DataVariable
}

type rodataKey struct {
	align uint8
	bytes string
}

// RodataBuilder interns read-only constant strings and constant scalar arrays
// into a single naturally aligned, content-addressed .rodata section.
type RodataBuilder struct {
	buf       []byte
	maxAlign  uint64
	offsets   map[rodataKey]uint32
	variables []DataVariable
}

// NewRodataBuilder initializes a RodataBuilder, optionally seeding it with an
// existing .rodata DataSection.
func NewRodataBuilder(existing *DataSection) *RodataBuilder {
	b := &RodataBuilder{
		maxAlign: 1,
		offsets:  make(map[rodataKey]uint32),
	}
	if existing != nil && len(existing.Data) > 0 {
		b.buf = append([]byte(nil), existing.Data...)
		if existing.Align > b.maxAlign {
			b.maxAlign = existing.Align
		}
		b.variables = append([]DataVariable(nil), existing.Variables...)
	}
	return b
}

// Intern adds raw bytes aligned to align into the builder's .rodata buffer,
// returning the byte offset. Identical (align, raw) payloads are deduplicated.
func (b *RodataBuilder) Intern(align uint8, raw []byte) (uint32, error) {
	if align == 0 {
		align = 1
	}
	payload := raw
	if len(payload) == 0 {
		payload = []byte{0}
	}
	key := rodataKey{align: align, bytes: string(payload)}
	if offset, ok := b.offsets[key]; ok {
		return offset, nil
	}
	if rem := len(b.buf) % int(align); rem != 0 {
		b.buf = append(b.buf, make([]byte, int(align)-rem)...)
	}
	if uint64(len(b.buf)) > math.MaxUint32 || uint64(len(b.buf))+uint64(len(payload)) > math.MaxUint32 {
		return 0, diag.Errorf("ruraq: .rodata section exceeds the 32-bit BPF map value limit")
	}
	offset := uint32(len(b.buf))
	b.buf = append(b.buf, payload...)
	if uint64(align) > b.maxAlign {
		b.maxAlign = uint64(align)
	}
	b.offsets[key] = offset
	return offset, nil
}

// Section returns the finalized .rodata DataSection, or (DataSection{}, false)
// when the builder is nil or empty.
func (b *RodataBuilder) Section() (DataSection, bool) {
	if b == nil || len(b.buf) == 0 {
		return DataSection{}, false
	}
	return DataSection{
		Name:      ".rodata",
		Data:      b.buf,
		Size:      uint64(len(b.buf)),
		Align:     b.maxAlign,
		Variables: b.variables,
	}, true
}

// NormalizeDataSection fills default Size, Align, and Writable attributes for
// a DataSection based on its name and byte contents.
func NormalizeDataSection(section DataSection) DataSection {
	if section.Size == 0 {
		section.Size = uint64(len(section.Data))
	}
	if section.Align == 0 {
		section.Align = 1
	}
	if strings.HasPrefix(section.Name, ".rodata") {
		section.Writable = false
	} else if strings.HasPrefix(section.Name, ".bss") {
		section.Writable = true
	}
	return section
}

// BuildDataSectionBTF constructs BTF Datasec definitions for every data
// section that carries global variable metadata.
func BuildDataSectionBTF(sections []DataSection) ([]btf.Type, error) {
	var result []btf.Type
	for _, section := range sections {
		if len(section.Variables) == 0 {
			continue
		}
		if SectionSize(section) > math.MaxUint32 {
			return nil, diag.Errorf("ruraq: data section %s exceeds the BTF size limit", section.Name)
		}
		vars := make([]btf.VarSecinfo, 0, len(section.Variables))
		for _, variable := range section.Variables {
			if variable.Type == nil {
				return nil, diag.Errorf("ruraq: data variable %q has no BTF type", variable.Name)
			}
			vars = append(vars, btf.VarSecinfo{
				Type:   &btf.Var{Name: variable.Name, Type: variable.Type, Linkage: btf.GlobalVar},
				Offset: variable.Offset,
				Size:   variable.Size,
			})
		}
		result = append(result, &btf.Datasec{
			Name: section.Name,
			Size: uint32(SectionSize(section)),
			Vars: vars,
		})
	}
	return result, nil
}

// ValidDataSectionName reports whether name is a supported BPF data section name.
func ValidDataSectionName(name string) bool {
	return name == ".data" || name == ".bss" || strings.HasPrefix(name, ".rodata") || strings.HasPrefix(name, ".bss.")
}

// SectionSize returns section.Size when non-zero, or len(section.Data) otherwise.
func SectionSize(section DataSection) uint64 {
	if section.Size != 0 {
		return section.Size
	}
	return uint64(len(section.Data))
}

// EqualDataSections reports whether two DataSection descriptors have identical
// metadata, bytes, and variable layouts.
func EqualDataSections(left, right DataSection) bool {
	if left.Name != right.Name || SectionSize(left) != SectionSize(right) || left.Writable != right.Writable ||
		left.NoBits != right.NoBits || left.Align != right.Align || !bytes.Equal(left.Data, right.Data) ||
		len(left.Variables) != len(right.Variables) {
		return false
	}
	for index, variable := range left.Variables {
		other := right.Variables[index]
		if variable.Name != other.Name || variable.Offset != other.Offset || variable.Size != other.Size || variable.TypeName != other.TypeName {
			return false
		}
	}
	return true
}

// RodataScalarElementSize returns the byte width of an integer scalar type
// eligible for .rodata constant array serialization.
func RodataScalarElementSize(typ types.Type) (uint8, bool) {
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return 0, false
	}
	switch basic.Kind() {
	case types.Int8, types.Uint8:
		return 1, true
	case types.Int16, types.Uint16:
		return 2, true
	case types.Int32, types.Uint32:
		return 4, true
	case types.Int64, types.Uint64:
		return 8, true
	default:
		return 0, false
	}
}

// SerializeRodataScalarArray encodes values as a packed little- or big-endian
// byte slice according to elemType and returns the bytes and element alignment.
func SerializeRodataScalarArray(elemType types.Type, values []int64, byteOrder binary.ByteOrder) ([]byte, uint8, bool) {
	elemSize, ok := RodataScalarElementSize(elemType)
	if !ok {
		return nil, 0, false
	}
	if byteOrder == nil {
		byteOrder = binary.LittleEndian
	}
	out := make([]byte, len(values)*int(elemSize))
	for i, v := range values {
		off := i * int(elemSize)
		switch elemSize {
		case 1:
			out[off] = byte(v)
		case 2:
			byteOrder.PutUint16(out[off:off+2], uint16(v))
		case 4:
			byteOrder.PutUint32(out[off:off+4], uint32(v))
		case 8:
			byteOrder.PutUint64(out[off:off+8], uint64(v))
		}
	}
	return out, elemSize, true
}

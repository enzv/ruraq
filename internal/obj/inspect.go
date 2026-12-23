// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package obj

import (
	"bytes"
	"crypto/sha256"
	"debug/elf"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"sort"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
)

const (
	SlogNoteSection = ".note.slog"
	SlogNoteOwner   = "ruraq"
	SlogNoteType    = 1
	SlogNoteVersion = 1
	MaxSlogNoteSize = 1 << 20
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

// EqualSlogSite reports whether two slog call-site schemas are identical.
func EqualSlogSite(left, right SlogSite) bool {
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

// EncodeSlogNote encodes slog call-site schemas into an ELF SHT_NOTE payload.
func EncodeSlogNote(sites []SlogSite, byteOrder binary.ByteOrder) ([]byte, error) {
	payload, err := json.Marshal(SlogNote{Version: SlogNoteVersion, Sites: sites})
	if err != nil {
		return nil, diag.Wrap("ruraq: encode slog note", err)
	}
	if len(payload) > MaxSlogNoteSize {
		return nil, diag.Errorf("ruraq: slog note exceeds maximum size")
	}
	owner := append([]byte(SlogNoteOwner), 0)
	var header [12]byte
	byteOrder.PutUint32(header[0:4], uint32(len(owner)))
	byteOrder.PutUint32(header[4:8], uint32(len(payload)))
	byteOrder.PutUint32(header[8:12], SlogNoteType)
	var out []byte
	out = append(out, header[:]...)
	out = append(out, owner...)
	out = AlignBytes(out, 4)
	out = append(out, payload...)
	out = AlignBytes(out, 4)
	return out, nil
}

// ParseSlogSites extracts and validates the conditional .note.slog section
// from an ELF object. It returns (nil, nil) when the ELF has no slog note.
func ParseSlogSites(object []byte) ([]SlogSite, error) {
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		return nil, diag.Wrap("ruraq: parse ELF for slog note", err)
	}
	defer func() { _ = file.Close() }()
	section := file.Section(SlogNoteSection)
	if section == nil {
		return nil, nil
	}
	if section.Type != elf.SHT_NOTE {
		return nil, diag.Errorf("ruraq: %s section has type %s, want SHT_NOTE", SlogNoteSection, section.Type)
	}
	if section.Size > MaxSlogNoteSize+64 {
		return nil, diag.Errorf("ruraq: %s section exceeds maximum size", SlogNoteSection)
	}
	data, err := section.Data()
	if err != nil {
		return nil, diag.Wrap("ruraq: read slog note", err)
	}
	if len(data) < 12 {
		return nil, diag.Errorf("ruraq: truncated slog note header")
	}
	nameSz := file.ByteOrder.Uint32(data[0:4])
	descSz := file.ByteOrder.Uint32(data[4:8])
	noteType := file.ByteOrder.Uint32(data[8:12])
	if noteType != SlogNoteType {
		return nil, diag.Errorf("ruraq: unsupported slog note type %d", noteType)
	}
	nameStart := uint64(12)
	nameEnd := nameStart + uint64(nameSz)
	descStart := (nameEnd + 3) &^ 3
	descEnd := descStart + uint64(descSz)
	if descEnd > uint64(len(data)) || nameSz == 0 {
		return nil, diag.Errorf("ruraq: malformed slog note bounds")
	}
	owner := strings.TrimRight(string(data[nameStart:nameEnd]), "\x00")
	if owner != SlogNoteOwner {
		return nil, diag.Errorf("ruraq: unexpected slog note owner %q", owner)
	}
	var note SlogNote
	if err := json.Unmarshal(data[descStart:descEnd], &note); err != nil {
		return nil, diag.Wrap("ruraq: decode slog note JSON", err)
	}
	if note.Version != SlogNoteVersion {
		return nil, diag.Errorf("ruraq: unsupported slog note version %d", note.Version)
	}
	return note.Sites, nil
}

// SectionInfo describes one section in an ELF object.
type SectionInfo struct {
	Name string `json:"name"`
	Type string `json:"type"`
	Size uint64 `json:"size"`
}

// ProgramInfo describes a loadable BPF entry recovered by Cilium's ELF
// reader. Its instruction metrics cover the entry and its linked subprograms.
type ProgramInfo struct {
	Name             string `json:"name"`
	Section          string `json:"section"`
	ProgramType      string `json:"programType"`
	Instructions     int    `json:"instructions"`
	InstructionSlots uint64 `json:"instructionSlots"`
	// RegisterMoves counts register-to-register MOV32 and MOV64.
	RegisterMoves int `json:"registerMoves"`
	// FramePointerLoads and FramePointerStores count memory operations with
	// R10 as the direct base. Atomic read-modify-write counts as a store.
	FramePointerLoads  int               `json:"framePointerLoads"`
	FramePointerStores int               `json:"framePointerStores"`
	Capabilities       []isa.Requirement `json:"capabilities,omitempty"`
}

func (info *ProgramInfo) MeasureInstructions(instructions asm.Instructions) {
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

// MapInfo describes one map definition recovered from the object.
type MapInfo struct {
	Name       string `json:"name"`
	Type       string `json:"type"`
	KeySize    uint32 `json:"keySize"`
	ValueSize  uint32 `json:"valueSize"`
	MaxEntries uint32 `json:"maxEntries"`
}

// Inspection is a structural summary of an object; it does not claim that
// any kernel accepted or executed the object.
type Inspection struct {
	ELFSHA256 string        `json:"elfSHA256"`
	BTFSHA256 string        `json:"btfSHA256,omitempty"`
	Sections  []SectionInfo `json:"sections"`
	Programs  []ProgramInfo `json:"programs"`
	Maps      []MapInfo     `json:"maps"`
}

// SHA256Hex returns the lowercase hexadecimal SHA-256 digest of contents.
func SHA256Hex(contents []byte) string {
	digest := sha256.Sum256(contents)
	return hex.EncodeToString(digest[:])
}

// Inspect parses an object with both the standard ELF reader and Cilium's
// collection parser, then reports sections, entries, maps, and digests.
func Inspect(object []byte) (Inspection, error) {
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		return Inspection{}, diag.Wrap("ruraq: parse ELF", err)
	}
	defer func() { _ = file.Close() }()
	inspection := Inspection{ELFSHA256: SHA256Hex(object)}
	if section := file.Section(".BTF"); section != nil {
		contents, err := section.Data()
		if err != nil {
			return Inspection{}, diag.Wrap("ruraq: read ELF .BTF section", err)
		}
		inspection.BTFSHA256 = SHA256Hex(contents)
	}
	for _, section := range file.Sections {
		inspection.Sections = append(inspection.Sections, SectionInfo{
			Name: section.Name,
			Type: section.Type.String(),
			Size: section.Size,
		})
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		return Inspection{}, diag.Wrap("ruraq: parse BPF collection from ELF", err)
	}
	for name, program := range collection.Programs {
		info := ProgramInfo{
			Name: name, Section: program.SectionName, ProgramType: programTypeName(program.Type),
			Capabilities: isa.RequirementsForProgram(program, collection.Maps),
		}
		info.MeasureInstructions(program.Instructions)
		inspection.Programs = append(inspection.Programs, info)
	}
	sort.Slice(inspection.Programs, func(i, j int) bool { return inspection.Programs[i].Name < inspection.Programs[j].Name })
	for name, spec := range collection.Maps {
		if spec == nil {
			continue
		}
		inspection.Maps = append(inspection.Maps, MapInfo{
			Name: name, Type: spec.Type.String(), KeySize: spec.KeySize,
			ValueSize: spec.ValueSize, MaxEntries: spec.MaxEntries,
		})
	}
	sort.Slice(inspection.Maps, func(i, j int) bool { return inspection.Maps[i].Name < inspection.Maps[j].Name })
	sort.Slice(inspection.Sections, func(i, j int) bool { return inspection.Sections[i].Name < inspection.Sections[j].Name })
	return inspection, nil
}

func programTypeName(kind ebpf.ProgramType) string {
	switch kind {
	case ebpf.TracePoint:
		return "tracepoint"
	case ebpf.PerfEvent:
		return "perf_event"
	case ebpf.Kprobe:
		return "kprobe"
	case ebpf.RawTracepoint:
		return "raw_tracepoint"
	case ebpf.RawTracepointWritable:
		return "raw_tracepoint_writable"
	case ebpf.XDP:
		return "xdp"
	case ebpf.SchedACT:
		return "action"
	case ebpf.SchedCLS:
		return "tc"
	case ebpf.SocketFilter:
		return "socket"
	case ebpf.CGroupSKB:
		return "cgroup_skb"
	case ebpf.LWTIn:
		return "lwt_in"
	case ebpf.LWTOut:
		return "lwt_out"
	case ebpf.LWTXmit:
		return "lwt_xmit"
	case ebpf.LWTSeg6Local:
		return "lwt_seg6local"
	case ebpf.CGroupDevice:
		return "cgroup_device"
	case ebpf.CGroupSysctl:
		return "cgroup_sysctl"
	case ebpf.CGroupSock:
		return "cgroup_sock"
	case ebpf.CGroupSockAddr:
		return "cgroup_sock_addr"
	case ebpf.CGroupSockopt:
		return "cgroup_sockopt"
	case ebpf.SockOps:
		return "sockops"
	case ebpf.SkLookup:
		return "sk_lookup"
	case ebpf.SkReuseport:
		return "sk_reuseport"
	case ebpf.SkSKB:
		return "sk_skb"
	case ebpf.SkMsg:
		return "sk_msg"
	case ebpf.FlowDissector:
		return "flow_dissector"
	case ebpf.LircMode2:
		return "lirc_mode2"
	case ebpf.Syscall:
		return "syscall"
	case ebpf.Netfilter:
		return "netfilter"
	case ebpf.Tracing:
		return "tracing"
	case ebpf.LSM:
		return "lsm"
	case ebpf.Extension:
		return "extension"
	case ebpf.StructOps:
		return "struct_ops"
	default:
		return strings.ToLower(kind.String())
	}
}

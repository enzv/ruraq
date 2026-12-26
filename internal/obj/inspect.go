// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package obj

import (
	"bytes"
	"cmp"
	"crypto/sha256"
	"debug/elf"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"slices"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"

	"ruraq.dev/internal/isa"
)

const (
	SlogNoteSection = ".note.slog"
	SlogNoteOwner   = "ruraq"
	SlogNoteType    = 1
	SlogNoteVersion = 1
	MaxSlogNoteSize = 1 << 20
)

type SlogNote struct {
	Version int        `json:"version"`
	Sites   []SlogSite `json:"slog_sites,omitempty"`
}

type SlogField struct {
	Key       string   `json:"key"`
	GroupPath []string `json:"group_path,omitempty"`
	Kind      string   `json:"kind"`
	Offset    uint16   `json:"offset"`
	Size      uint16   `json:"size"`
}

type SlogSite struct {
	ID         uint16      `json:"id"`
	Level      int32       `json:"level"`
	Message    string      `json:"message"`
	File       string      `json:"file"`
	Line       int         `json:"line"`
	RecordSize uint16      `json:"record_size"`
	Fields     []SlogField `json:"fields,omitempty"`
}

func EqualSlogSite(l, r SlogSite) bool {
	return l.ID == r.ID && l.Level == r.Level && l.Message == r.Message && l.File == r.File && l.Line == r.Line && l.RecordSize == r.RecordSize &&
		slices.EqualFunc(l.Fields, r.Fields, func(a, b SlogField) bool {
			return a.Key == b.Key && a.Kind == b.Kind && a.Offset == b.Offset && a.Size == b.Size && slices.Equal(a.GroupPath, b.GroupPath)
		})
}

func EncodeSlogNote(sites []SlogSite, bo binary.ByteOrder) ([]byte, error) {
	p, err := json.Marshal(SlogNote{SlogNoteVersion, sites})
	if err != nil {
		return nil, wrap("encode slog note", err)
	}
	if len(p) > MaxSlogNoteSize {
		return nil, errf("slog note exceeds max size")
	}
	own := append([]byte(SlogNoteOwner), 0)
	h := putU32s(bo, uint32(len(own)), uint32(len(p)), SlogNoteType)
	return AlignBytes(append(AlignBytes(append(h, own...), 4), p...), 4), nil
}

func ParseSlogSites(obj []byte) ([]SlogSite, error) {
	f, err := elf.NewFile(bytes.NewReader(obj))
	if err != nil {
		return nil, wrap("parse ELF", err)
	}
	defer func() { _ = f.Close() }()
	sec := f.Section(SlogNoteSection)
	if sec == nil {
		return nil, nil
	}
	if sec.Type != elf.SHT_NOTE || sec.Size > MaxSlogNoteSize+64 {
		return nil, errf("invalid %s", SlogNoteSection)
	}
	d, err := sec.Data()
	if err != nil || len(d) < 12 {
		return nil, errf("read slog note: %v", err)
	}
	bo := f.ByteOrder
	nsz, dsz, nt := bo.Uint32(d[0:]), bo.Uint32(d[4:]), bo.Uint32(d[8:])
	nEnd := 12 + uint64(nsz)
	dStart := (nEnd + 3) &^ 3
	if nt != SlogNoteType || nsz == 0 || dStart+uint64(dsz) > uint64(len(d)) || strings.TrimRight(string(d[12:nEnd]), "\x00") != SlogNoteOwner {
		return nil, errf("malformed slog note")
	}
	var note SlogNote
	if err := json.Unmarshal(d[dStart:dStart+uint64(dsz)], &note); err != nil {
		return nil, wrap("decode slog note", err)
	}
	if note.Version != SlogNoteVersion {
		return nil, errf("unsupported slog note version %d", note.Version)
	}
	return note.Sites, nil
}

type SectionInfo struct {
	Name string `json:"name"`
	Type string `json:"type"`
	Size uint64 `json:"size"`
}

type ProgramInfo struct {
	Name               string            `json:"name"`
	Section            string            `json:"section"`
	ProgramType        string            `json:"programType"`
	Instructions       int               `json:"instructions"`
	InstructionSlots   uint64            `json:"instructionSlots"`
	RegisterMoves      int               `json:"registerMoves"`
	FramePointerLoads  int               `json:"framePointerLoads"`
	FramePointerStores int               `json:"framePointerStores"`
	Capabilities       []isa.Requirement `json:"capabilities,omitempty"`
}

func (i *ProgramInfo) MeasureInstructions(insns asm.Instructions) {
	i.Instructions, i.InstructionSlots = len(insns), insns.Size()/asm.InstructionSize
	la := asm.LoadAcquire(asm.R0, asm.R0, asm.Word, 0).OpCode.AtomicOp()
	for _, ins := range insns {
		op := ins.OpCode
		if op.ALUOp() == asm.Mov && op.Source() == asm.RegSource {
			i.RegisterMoves++
		}
		c, m := op.Class(), op.Mode()
		if ((c == asm.LdXClass && (m == asm.MemMode || m == asm.MemSXMode)) || op.AtomicOp() == la) && ins.Src == asm.R10 {
			i.FramePointerLoads++
		} else if ((c == asm.StClass && m == asm.MemMode) || (c == asm.StXClass && (m == asm.MemMode || m == asm.AtomicMode))) && ins.Dst == asm.R10 {
			i.FramePointerStores++
		}
	}
}

type MapInfo struct {
	Name       string `json:"name"`
	Type       string `json:"type"`
	KeySize    uint32 `json:"keySize"`
	ValueSize  uint32 `json:"valueSize"`
	MaxEntries uint32 `json:"maxEntries"`
}

type Inspection struct {
	ELFSHA256 string        `json:"elfSHA256"`
	BTFSHA256 string        `json:"btfSHA256,omitempty"`
	Sections  []SectionInfo `json:"sections"`
	Programs  []ProgramInfo `json:"programs"`
	Maps      []MapInfo     `json:"maps"`
}

func SHA256Hex(b []byte) string {
	d := sha256.Sum256(b)
	return hex.EncodeToString(d[:])
}

func Inspect(obj []byte) (Inspection, error) {
	f, err := elf.NewFile(bytes.NewReader(obj))
	if err != nil {
		return Inspection{}, wrap("parse ELF", err)
	}
	defer func() { _ = f.Close() }()
	res := Inspection{ELFSHA256: SHA256Hex(obj)}
	if s := f.Section(".BTF"); s != nil {
		b, err := s.Data()
		if err != nil {
			return Inspection{}, wrap("read .BTF", err)
		}
		res.BTFSHA256 = SHA256Hex(b)
	}
	for _, s := range f.Sections {
		res.Sections = append(res.Sections, SectionInfo{s.Name, s.Type.String(), s.Size})
	}
	col, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		return Inspection{}, wrap("parse BPF collection", err)
	}
	for n, p := range col.Programs {
		pi := ProgramInfo{Name: n, Section: p.SectionName, ProgramType: programTypeName(p.Type), Capabilities: isa.RequirementsForProgram(p, col.Maps)}
		pi.MeasureInstructions(p.Instructions)
		res.Programs = append(res.Programs, pi)
	}
	for n, m := range col.Maps {
		if m != nil {
			res.Maps = append(res.Maps, MapInfo{
				Name:       n,
				Type:       m.Type.String(),
				KeySize:    m.KeySize,
				ValueSize:  m.ValueSize,
				MaxEntries: m.MaxEntries,
			})
		}
	}
	slices.SortFunc(res.Programs, func(a, b ProgramInfo) int { return cmp.Compare(a.Name, b.Name) })
	slices.SortFunc(res.Maps, func(a, b MapInfo) int { return cmp.Compare(a.Name, b.Name) })
	slices.SortFunc(res.Sections, func(a, b SectionInfo) int { return cmp.Compare(a.Name, b.Name) })
	return res, nil
}

func programTypeName(k ebpf.ProgramType) string {
	if s, ok := map[ebpf.ProgramType]string{
		ebpf.TracePoint: "tracepoint", ebpf.SchedACT: "action", ebpf.SchedCLS: "tc",
		ebpf.SocketFilter: "socket", ebpf.SockOps: "sockops", ebpf.LWTSeg6Local: "lwt_seg6local",
	}[k]; ok {
		return s
	}
	s := strings.Replace(k.String(), "CGroup", "Cgroup", 1)
	var b strings.Builder
	for i := range len(s) {
		c := s[i]
		if c >= 'A' && c <= 'Z' {
			if i > 0 && ((s[i-1] >= 'a' && s[i-1] <= 'z') || (i+1 < len(s) && s[i+1] >= 'a' && s[i+1] <= 'z')) {
				b.WriteByte('_')
			}
			c += 'a' - 'A'
		}
		b.WriteByte(c)
	}
	return b.String()
}

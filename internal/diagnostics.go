// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Compiler diagnostics
//
// Diagnostics preserve source positions and wrap lower-level causes so both the analyzer
// and the build command can report actionable errors. [FormatError] creates
// compiler-owned errors. [WrapError] adds operation context to an existing error. Build
// output shortens source paths without changing the underlying diagnostic.
//
// # Rejection categories
//
// Semantic validation classifies failures into four categories. It also reports the
// source position and reachable call path.
//
//   - requires Go runtime semantics means the operation depends on runtime
//     facilities such as garbage collection, goroutine scheduling, reflection, or general
//     panic unwinding.
//   - is not implemented by this compiler means the operation has a defined
//     contract, but the compiler does not lower it yet.
//   - is not supported by the selected eBPF target means the selected program
//     type or target capability forbids the operation.
//   - cannot be proven safe means static analysis cannot establish a bound,
//     non-nil value, nonzero divisor, ownership rule, or termination condition.
//
// For example:
//
//	# example.org/filter
//	./filter.go:18:14: map lookup result dereferenced without nil check (cannot be proven safe)
package internal

import (
	"bytes"
	"context"
	"crypto/sha256"
	"debug/elf"
	"encoding/hex"
	"errors"
	"fmt"
	"go/token"
	"io"
	"log/slog"
	"path/filepath"
	"sort"
	"strings"
	"sync"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

// DiagnosticSpec describes one compiler rejection category used by semantic
// validation and command-line diagnostics.
type DiagnosticSpec struct {
	Code        string `json:"code"`
	Category    string `json:"category"`
	Description string `json:"description"`
}

var diagnosticSpecs = []DiagnosticSpec{
	{Code: "runtime-semantics", Category: "requires Go runtime semantics", Description: "The operation depends on runtime facilities such as heap allocation, goroutine scheduling, reflection, or general panic unwinding."},
	{Code: "compiler-unsupported", Category: "is not implemented by this compiler", Description: "The operation has a defined semantic contract, but this compiler does not yet lower it."},
	{Code: "target-unsupported", Category: "is not supported by the selected eBPF target", Description: "The selected program type or target capability does not permit the operation."},
	{Code: "safety-unproven", Category: "cannot be proven safe", Description: "Static analysis cannot establish a required bound, non-null value, ownership rule, or termination condition."},
	{Code: "package-load", Category: "package loading failed", Description: "The Go package could not be loaded or type-checked."},
	{Code: "invalid-directive", Category: "invalid compiler directive", Description: "A compiler directive is malformed or conflicts with its declaration."},
	{Code: "internal-invariant", Category: "compiler invariant failed", Description: "The compiler encountered an internal state that violates a required invariant."},
}

// Phase identifies one stage of loading or compiling a BPF program.
type Phase string

const (
	PhaseLoad     Phase = "load"
	PhaseMIR      Phase = "mir"
	PhaseAnalyze  Phase = "analyze"
	PhaseLower    Phase = "lower"
	PhaseRegalloc Phase = "regalloc"
	PhaseEmit     Phase = "emit"
	PhaseVerify   Phase = "verify"
)

// Diagnostics returns the rejection categories used by semantic validation.
func Diagnostics() []DiagnosticSpec { return diagnosticSpecs }

type diagnosticError struct {
	pos         token.Pos
	position    *token.Position
	packagePath string
	operation   string
	message     string
	phase       Phase
	code        string
	cause       error
	call        *diagnosticCall
}

type diagnosticCall struct {
	name     string
	position token.Position
}

func (err *diagnosticError) Error() string {
	message := err.message
	if err.operation != "" {
		message = err.operation + ": " + message
	}
	if err.position != nil {
		message = err.position.String() + ": " + message
	}
	if err.call != nil {
		message += "\n  called from " + err.call.name + " at " + err.call.position.String()
	}
	return message
}

func (err *diagnosticError) Unwrap() error { return err.cause }

// LogValue returns structured diagnostic fields for slog handlers.
func (err *diagnosticError) LogValue() slog.Value {
	if err == nil {
		return slog.Value{}
	}
	phase, code, packagePath := err.phase, err.code, err.packagePath
	position, call := err.position, err.call
	seen := map[*diagnosticError]bool{err: true}
	for cause := err.cause; cause != nil; {
		var nested *diagnosticError
		if !errors.As(cause, &nested) || nested == nil {
			break
		}
		if seen[nested] {
			break
		}
		seen[nested] = true
		if phase == "" {
			phase = nested.phase
		}
		if code == "" {
			code = nested.code
		}
		if packagePath == "" {
			packagePath = nested.packagePath
		}
		if position == nil {
			position = nested.position
		}
		if call == nil {
			call = nested.call
		}
		cause = nested.cause
	}
	attrs := make([]slog.Attr, 0, 6)
	if phase != "" {
		attrs = append(attrs, slog.String("phase", string(phase)))
	}
	if code != "" {
		attrs = append(attrs, slog.String("code", code))
	}
	if packagePath != "" {
		attrs = append(attrs, slog.String("package", packagePath))
	}
	if position != nil {
		attrs = append(attrs, slog.String("pos", position.String()))
	}
	if call != nil {
		attrs = append(attrs, slog.Group("called_from",
			slog.String("func", call.name),
			slog.String("pos", call.position.String()),
		))
	}
	return slog.GroupValue(attrs...)
}

// DiagnosticCode returns the first non-empty compiler diagnostic code in err's
// unwrap chain. It returns an empty string for errors without a compiler code.
func DiagnosticCode(err error) string {
	seen := make(map[*diagnosticError]bool)
	for err != nil {
		var diagnostic *diagnosticError
		if errors.As(err, &diagnostic) {
			if diagnostic == nil || seen[diagnostic] {
				return ""
			}
			seen[diagnostic] = true
			if diagnostic.code != "" {
				return diagnostic.code
			}
			err = diagnostic.cause
			continue
		}
		return ""
	}
	return ""
}

// NewLogger constructs an isolated compiler logger. A nil writer disables all
// output. Phase filters suppress informational and debug records outside the
// selected phases while leaving warnings and errors visible.
func NewLogger(w io.Writer, level slog.Level, jsonFormat bool, phases ...Phase) *slog.Logger {
	if w == nil {
		return slog.New(slog.DiscardHandler)
	}
	writer := &synchronizedWriter{writer: w}
	opts := &slog.HandlerOptions{
		Level: level,
		ReplaceAttr: func(groups []string, attr slog.Attr) slog.Attr {
			if !jsonFormat && len(groups) == 0 && attr.Key == slog.TimeKey {
				return slog.Attr{}
			}
			return attr
		},
	}
	var handler slog.Handler
	if jsonFormat {
		handler = slog.NewJSONHandler(writer, opts)
	} else {
		text := slog.NewTextHandler(writer, opts)
		handler = &compilerTextHandler{writer: writer, text: text}
	}
	if len(phases) != 0 {
		allowed := make(map[Phase]struct{}, len(phases))
		for _, phase := range phases {
			allowed[phase] = struct{}{}
		}
		handler = &phaseFilterHandler{next: handler, allowed: allowed}
	}
	return slog.New(handler)
}

type synchronizedWriter struct {
	mu     sync.Mutex
	writer io.Writer
}

func (w *synchronizedWriter) Write(p []byte) (int, error) {
	w.mu.Lock()
	defer w.mu.Unlock()
	return w.writer.Write(p)
}

type compilerTextHandler struct {
	writer io.Writer
	text   slog.Handler
}

func (h *compilerTextHandler) Enabled(ctx context.Context, level slog.Level) bool {
	return h.text.Enabled(ctx, level)
}

func (h *compilerTextHandler) Handle(ctx context.Context, record slog.Record) error {
	if record.Level >= slog.LevelWarn {
		_, err := io.WriteString(h.writer, record.Message+"\n")
		return err
	}
	return h.text.Handle(ctx, record)
}

func (h *compilerTextHandler) WithAttrs(attrs []slog.Attr) slog.Handler {
	return &compilerTextHandler{writer: h.writer, text: h.text.WithAttrs(attrs)}
}

func (h *compilerTextHandler) WithGroup(name string) slog.Handler {
	return &compilerTextHandler{writer: h.writer, text: h.text.WithGroup(name)}
}

type phaseFilterHandler struct {
	next     slog.Handler
	allowed  map[Phase]struct{}
	phase    Phase
	hasPhase bool
}

func (h *phaseFilterHandler) Enabled(ctx context.Context, level slog.Level) bool {
	if !h.next.Enabled(ctx, level) {
		return false
	}
	if level >= slog.LevelWarn {
		return true
	}
	if !h.hasPhase {
		return false
	}
	_, ok := h.allowed[h.phase]
	return ok
}

func (h *phaseFilterHandler) Handle(ctx context.Context, record slog.Record) error {
	if !h.Enabled(ctx, record.Level) {
		return nil
	}
	return h.next.Handle(ctx, record)
}

func (h *phaseFilterHandler) WithAttrs(attrs []slog.Attr) slog.Handler {
	filtered := *h
	for _, attr := range attrs {
		if attr.Key == "phase" && attr.Value.Kind() == slog.KindString {
			filtered.phase = Phase(attr.Value.String())
			filtered.hasPhase = true
		}
	}
	filtered.next = h.next.WithAttrs(attrs)
	return &filtered
}

func (h *phaseFilterHandler) WithGroup(name string) slog.Handler {
	filtered := *h
	filtered.next = h.next.WithGroup(name)
	return &filtered
}

// FormatError makes a diagnostic from a formatted message.
func FormatError(format string, args ...any) error {
	return &diagnosticError{message: fmt.Sprintf(format, args...)}
}

// WrapError adds operation context to a non-nil cause.
func WrapError(operation string, cause error) error {
	diagnostic := &diagnosticError{operation: operation, message: fmt.Sprint(cause), cause: cause}
	if strings.Contains(operation, "load package") || strings.Contains(operation, "package load") {
		diagnostic.phase = PhaseLoad
		diagnostic.code = "package-load"
	}
	return diagnostic
}

func wrapPackageDiagnostic(packagePath, operation string, cause error) error {
	return &diagnosticError{
		packagePath: packagePath,
		operation:   operation,
		message:     fmt.Sprint(cause),
		phase:       PhaseLoad,
		code:        "package-load",
		cause:       cause,
	}
}

// FormatBuildError prepares a compiler error for display by ruraq build.
func FormatBuildError(dir string, err error) error {
	var diagFailure *diagnosticError
	if errors.As(err, &diagFailure) {
		if diagFailure.packagePath != "" {
			if message, ok := formatSourceDiagnostic(dir, diagFailure.cause); ok {
				return &diagnosticError{message: "# " + diagFailure.packagePath + "\n" + message, phase: diagFailure.phase, code: diagFailure.code, cause: err}
			}
		}
		return err
	}
	var loadFailure *packageLoadError
	if errors.As(err, &loadFailure) {
		if message, ok := loadFailure.formatBuild(dir); ok {
			return &diagnosticError{message: message, phase: PhaseLoad, code: "package-load", cause: err}
		}
	}
	return err
}

func formatSourceDiagnostic(dir string, err error) (string, bool) {
	var diagnostic *diagnosticError
	if !errors.As(err, &diagnostic) {
		return "", false
	}
	if diagnostic.position != nil {
		return shortDiagnosticPosition(dir, *diagnostic.position) + ": " + diagnostic.message, true
	}
	var note string
	switch {
	case diagnostic.call != nil:
		call := diagnostic.call
		note = "called from " + call.name + " at " + shortDiagnosticPosition(dir, call.position)
	case diagnostic.operation != "":
		note = strings.TrimPrefix(diagnostic.operation, "ruraq: ")
	default:
		return "", false
	}
	message, ok := formatSourceDiagnostic(dir, diagnostic.cause)
	if !ok {
		return "", false
	}
	return message + "\n\t" + note, true
}

func shortDiagnosticPosition(dir string, position token.Position) string {
	position.Filename = shortDiagnosticPath(dir, position.Filename)
	return position.String()
}

func shortDiagnosticPath(dir, filename string) string {
	if !filepath.IsAbs(filename) {
		return filename
	}
	relative, err := filepath.Rel(dir, filename)
	if err != nil {
		return filename
	}
	relative = filepath.ToSlash(relative)
	if relative != ".." && !strings.Contains(relative, "/") {
		relative = "./" + relative
	}
	if len(relative) < len(filename) {
		return relative
	}
	return filename
}

// ELFSectionInfo describes one section in a compiled ELF object.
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

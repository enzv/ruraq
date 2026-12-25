// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package diag

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"go/token"
	"io"
	"log/slog"
	"path/filepath"
	"slices"
	"strings"
	"sync"
)

// Code identifies a typed compiler rejection category.
type Code uint16

const (
	CodeUnknown Code = iota
	CodeBounds
	CodeLoopBound
	CodeStackBudget
	CodeCallDepth
	CodeMapPlan
	CodeEscape
	CodeABI
	CodeTypeLayout
	CodeUnsupported
	CodeConcurrency
	CodeOwnership
	CodeCapability
	CodeDirective
	CodeVerifier
)

var codeNames = [...]string{
	"unknown", "bounds", "loop-bound", "stack-budget", "call-depth",
	"map-plan", "escape", "abi", "type-layout", "unsupported",
	"concurrency", "ownership", "capability", "directive", "verifier",
}

func (c Code) String() string {
	if int(c) < len(codeNames) {
		return codeNames[c]
	}
	return fmt.Sprintf("code(%d)", c)
}

// CodedError attaches a typed [Code] to an error.
type CodedError struct {
	Code Code
	Err  error
}

func (e *CodedError) Error() string {
	if e == nil {
		return ""
	}
	if e.Err != nil {
		return e.Err.Error()
	}
	return e.Code.String()
}

func (e *CodedError) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.Err
}

func (e *CodedError) Is(target error) bool {
	t, ok := target.(*CodedError) //nolint:errorlint
	return e != nil && ok && t != nil && e.Code == t.Code && (t.Err == nil || errors.Is(e.Err, t.Err))
}

func WrapCode(code Code, err error) error {
	if err == nil || code == CodeUnknown {
		return err
	}
	return &CodedError{Code: code, Err: err}
}

func walkErr(err error, fn func(Code, *Error) bool) bool {
	seen := map[any]bool{}
	var w func(error) bool
	w = func(e error) bool {
		for ; e != nil; e = errors.Unwrap(e) {
			c, _ := e.(*CodedError) //nolint:errorlint
			d, _ := e.(*Error)      //nolint:errorlint
			if c != nil || d != nil {
				if seen[e] {
					return false
				}
				seen[e] = true
				if (c != nil && c.Code != CodeUnknown && fn(c.Code, nil)) || (d != nil && fn(0, d)) {
					return true
				}
			}
			if u, ok := e.(interface{ Unwrap() []error }); ok {
				return slices.ContainsFunc(u.Unwrap(), w)
			}
		}
		return false
	}
	return w(err)
}

func CodeOf(err error) (c Code) {
	walkErr(err, func(k Code, _ *Error) bool { c = k; return k != 0 })
	return c
}

func HasCode(err error, code Code) bool {
	return code != 0 && walkErr(err, func(k Code, _ *Error) bool { return k == code })
}

func CodeString(err error) string {
	var s string
	walkErr(err, func(k Code, d *Error) bool {
		if k != 0 {
			s = k.String()
			return true
		}
		s = cmp.Or(s, d.Code)
		return false
	})
	return s
}

// Spec describes a compiler rejection category.
type Spec struct {
	Code        string `json:"code"`
	Category    string `json:"category"`
	Description string `json:"description"`
}

var specs = []Spec{
	{"runtime-semantics", "requires Go runtime semantics", "Depends on runtime facilities such as heap allocation, goroutines, reflection, or panic unwinding."},
	{"compiler-unsupported", "is not implemented by this compiler", "Defined semantic contract not yet lowered by this compiler."},
	{"target-unsupported", "is not supported by the selected eBPF target", "Disallowed by the selected program type or target capability."},
	{"safety-unproven", "cannot be proven safe", "Static analysis cannot prove a required bound, non-null value, ownership rule, or termination."},
	{"package-load", "package loading failed", "The Go package could not be loaded or type-checked."},
	{"invalid-directive", "invalid compiler directive", "A compiler directive is malformed or conflicts with its declaration."},
	{"internal-invariant", "compiler invariant failed", "An internal compiler invariant was violated."},
}

func Specs() []Spec { return slices.Clone(specs) }

// Call identifies one call site in a diagnostic call chain.
type Call struct {
	Name     string
	Position token.Position
}

// Error is a structured compiler diagnostic.
type Error struct {
	Code        string
	Phase       Phase
	Pos         token.Pos
	Position    token.Position
	PackagePath string
	Operation   string
	Message     string
	Calls       []Call
	Cause       error
}

func hasPos(p token.Position) bool { return p.IsValid() || p.Filename != "" }

func (e *Error) Error() string {
	m := e.Message
	if e.Operation != "" {
		m = e.Operation + ": " + m
	}
	if hasPos(e.Position) {
		m = e.Position.String() + ": " + m
	}
	for _, c := range e.Calls {
		m += "\n  called from " + c.Name + " at " + c.Position.String()
	}
	return m
}

func (e *Error) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.Cause
}

func (e *Error) LogValue() slog.Value {
	if e == nil {
		return slog.Value{}
	}
	var d Error
	walkErr(e, func(k Code, n *Error) bool {
		if k != 0 {
			d.Code = cmp.Or(d.Code, k.String())
			return false
		}
		d.Phase, d.Code, d.PackagePath = cmp.Or(d.Phase, n.Phase), cmp.Or(d.Code, n.Code), cmp.Or(d.PackagePath, n.PackagePath)
		if !hasPos(d.Position) {
			d.Position = n.Position
		}
		if len(d.Calls) == 0 {
			d.Calls = n.Calls
		}
		return false
	})
	var pos string
	if hasPos(d.Position) {
		pos = d.Position.String()
	}
	var a []slog.Attr
	for _, kv := range [][2]string{{"phase", string(d.Phase)}, {"code", d.Code}, {"package", d.PackagePath}, {"pos", pos}} {
		if kv[1] != "" {
			a = append(a, slog.String(kv[0], kv[1]))
		}
	}
	if len(d.Calls) > 0 {
		ca := make([]slog.Attr, len(d.Calls))
		for i, c := range d.Calls {
			ca[i] = slog.Group(fmt.Sprintf("%d", i), "func", c.Name, "pos", c.Position.String())
		}
		v := slog.GroupValue(ca...)
		if len(ca) == 1 {
			v = ca[0].Value
		}
		a = append(a, slog.Attr{Key: "called_from", Value: v})
	}
	return slog.GroupValue(a...)
}

func Errorf(format string, args ...any) error { return &Error{Message: fmt.Sprintf(format, args...)} }

func Wrap(op string, cause error) error {
	d := &Error{Operation: op, Message: fmt.Sprint(cause), Cause: cause}
	if strings.Contains(op, "load package") || strings.Contains(op, "package load") {
		d.Phase, d.Code = Load, "package-load"
	}
	return d
}

func WrapPackage(pkg, op string, cause error) error {
	return &Error{PackagePath: pkg, Operation: op, Message: fmt.Sprint(cause), Phase: Load, Code: "package-load", Cause: cause}
}

func FormatBuild(dir string, err error) error {
	if d, ok := errors.AsType[*Error](err); ok {
		if msg, ok := formatSource(dir, d.Cause); d.PackagePath != "" && ok {
			return &Error{Message: "# " + d.PackagePath + "\n" + msg, Phase: d.Phase, Code: d.Code, Cause: err}
		}
		return err
	}
	var bf interface{ FormatBuild(string) (string, bool) }
	if errors.As(err, &bf) {
		if msg, ok := bf.FormatBuild(dir); ok {
			return &Error{Message: msg, Phase: Load, Code: "package-load", Cause: err}
		}
	}
	return err
}

func formatSource(dir string, err error) (string, bool) {
	d, ok := errors.AsType[*Error](err)
	if !ok {
		return "", false
	}
	pos := func(p token.Position) string { p.Filename = ShortPath(dir, p.Filename); return p.String() }
	if hasPos(d.Position) {
		return pos(d.Position) + ": " + d.Message, true
	}
	var suffix string
	for _, c := range d.Calls {
		suffix += "\n\tcalled from " + c.Name + " at " + pos(c.Position)
	}
	if suffix == "" && d.Operation != "" {
		suffix = "\n\t" + strings.TrimPrefix(d.Operation, "ruraq: ")
	}
	if suffix != "" {
		if msg, ok := formatSource(dir, d.Cause); ok {
			return msg + suffix, true
		}
	}
	return "", false
}

func ShortPath(dir, name string) string {
	rel, err := filepath.Rel(dir, name)
	if !filepath.IsAbs(name) || err != nil {
		return name
	}
	if rel = filepath.ToSlash(rel); rel != ".." && !strings.Contains(rel, "/") {
		rel = "./" + rel
	}
	if len(rel) < len(name) {
		return rel
	}
	return name
}

// Phase identifies a compiler pipeline stage.
type Phase string

const Load, MIR, Analyze, Lower, Regalloc, Emit, Verify Phase = "load", "mir", "analyze", "lower", "regalloc", "emit", "verify"

// NewLogger returns an isolated compiler logger; a nil writer disables output.
func NewLogger(w io.Writer, level slog.Level, jsonFormat bool, phases ...Phase) *slog.Logger {
	if w == nil {
		return slog.New(slog.DiscardHandler)
	}
	sw, opts := &syncWriter{w: w}, &slog.HandlerOptions{Level: level}
	d := &diagHandler{phases: slices.Clone(phases)}
	if jsonFormat {
		d.Handler = slog.NewJSONHandler(sw, opts)
	} else {
		opts.ReplaceAttr = func(g []string, a slog.Attr) slog.Attr {
			if len(g) == 0 && a.Key == slog.TimeKey {
				return slog.Attr{}
			}
			return a
		}
		d.Handler, d.plain = slog.NewTextHandler(sw, opts), sw
	}
	return slog.New(d)
}

type syncWriter struct {
	sync.Mutex
	w io.Writer
}

func (s *syncWriter) Write(p []byte) (int, error) {
	s.Lock()
	defer s.Unlock()
	return s.w.Write(p)
}

type diagHandler struct {
	slog.Handler
	plain  io.Writer
	phases []Phase
	phase  Phase
}

func (h *diagHandler) Enabled(ctx context.Context, lvl slog.Level) bool {
	return h.Handler.Enabled(ctx, lvl) && (len(h.phases) == 0 || lvl >= slog.LevelWarn || slices.Contains(h.phases, h.phase))
}

func (h *diagHandler) Handle(ctx context.Context, r slog.Record) error {
	if !h.Enabled(ctx, r.Level) {
		return nil
	}
	if h.plain != nil && r.Level >= slog.LevelWarn {
		_, err := io.WriteString(h.plain, r.Message+"\n")
		return err
	}
	return h.Handler.Handle(ctx, r)
}

func (h *diagHandler) WithAttrs(attrs []slog.Attr) slog.Handler {
	c := *h
	for _, a := range attrs {
		if a.Key == "phase" && a.Value.Kind() == slog.KindString {
			c.phase = Phase(a.Value.String())
		}
	}
	c.Handler = h.Handler.WithAttrs(attrs)
	return &c
}

func (h *diagHandler) WithGroup(name string) slog.Handler {
	c := *h
	c.Handler = h.Handler.WithGroup(name)
	return &c
}

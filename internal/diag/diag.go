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
package diag

import (
	"errors"
	"fmt"
	"go/token"
	"log/slog"
	"path/filepath"
	"slices"
	"strings"
)

// Spec describes one compiler rejection category used by semantic
// validation and command-line diagnostics.
type Spec struct {
	Code        string `json:"code"`
	Category    string `json:"category"`
	Description string `json:"description"`
}

var specs = []Spec{
	{Code: "runtime-semantics", Category: "requires Go runtime semantics", Description: "The operation depends on runtime facilities such as heap allocation, goroutine scheduling, reflection, or general panic unwinding."},
	{Code: "compiler-unsupported", Category: "is not implemented by this compiler", Description: "The operation has a defined semantic contract, but this compiler does not yet lower it."},
	{Code: "target-unsupported", Category: "is not supported by the selected eBPF target", Description: "The selected program type or target capability does not permit the operation."},
	{Code: "safety-unproven", Category: "cannot be proven safe", Description: "Static analysis cannot establish a required bound, non-null value, ownership rule, or termination condition."},
	{Code: "package-load", Category: "package loading failed", Description: "The Go package could not be loaded or type-checked."},
	{Code: "invalid-directive", Category: "invalid compiler directive", Description: "A compiler directive is malformed or conflicts with its declaration."},
	{Code: "internal-invariant", Category: "compiler invariant failed", Description: "The compiler encountered an internal state that violates a required invariant."},
}

// Specs returns the rejection categories used by semantic validation.
func Specs() []Spec { return slices.Clone(specs) }

// Call identifies one call site in a diagnostic call chain.
type Call struct {
	Name     string
	Position token.Position
}

// Error is a structured compiler diagnostic with optional source position,
// phase, code, call chain, and wrapped cause.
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

func hasPosition(pos token.Position) bool {
	return pos.IsValid() || pos.Filename != ""
}

func (err *Error) Error() string {
	message := err.Message
	if err.Operation != "" {
		message = err.Operation + ": " + message
	}
	if hasPosition(err.Position) {
		message = err.Position.String() + ": " + message
	}
	for _, call := range err.Calls {
		message += "\n  called from " + call.Name + " at " + call.Position.String()
	}
	return message
}

func (err *Error) Unwrap() error { return err.Cause }

// LogValue returns structured diagnostic fields for slog handlers.
func (err *Error) LogValue() slog.Value {
	if err == nil {
		return slog.Value{}
	}
	phase, code, packagePath := err.Phase, err.Code, err.PackagePath
	position, calls := err.Position, err.Calls
	seen := map[*Error]bool{err: true}
	for cause := err.Cause; cause != nil; {
		var nested *Error
		if !errors.As(cause, &nested) || nested == nil {
			break
		}
		if seen[nested] {
			break
		}
		seen[nested] = true
		if phase == "" {
			phase = nested.Phase
		}
		if code == "" {
			code = nested.Code
		}
		if packagePath == "" {
			packagePath = nested.PackagePath
		}
		if !hasPosition(position) {
			position = nested.Position
		}
		if len(calls) == 0 {
			calls = nested.Calls
		}
		cause = nested.Cause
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
	if hasPosition(position) {
		attrs = append(attrs, slog.String("pos", position.String()))
	}
	if len(calls) == 1 {
		attrs = append(attrs, slog.Group("called_from",
			slog.String("func", calls[0].Name),
			slog.String("pos", calls[0].Position.String()),
		))
	} else if len(calls) > 1 {
		callAttrs := make([]slog.Attr, 0, len(calls))
		for i, call := range calls {
			callAttrs = append(callAttrs, slog.Group(fmt.Sprintf("%d", i),
				slog.String("func", call.Name),
				slog.String("pos", call.Position.String()),
			))
		}
		attrs = append(attrs, slog.Attr{Key: "called_from", Value: slog.GroupValue(callAttrs...)})
	}
	return slog.GroupValue(attrs...)
}

// Code returns the first non-empty compiler diagnostic code in err's
// unwrap chain. It returns an empty string for errors without a compiler code.
func Code(err error) string {
	seen := make(map[*Error]bool)
	for err != nil {
		var diagnostic *Error
		if errors.As(err, &diagnostic) {
			if diagnostic == nil || seen[diagnostic] {
				return ""
			}
			seen[diagnostic] = true
			if diagnostic.Code != "" {
				return diagnostic.Code
			}
			err = diagnostic.Cause
			continue
		}
		return ""
	}
	return ""
}

// Errorf makes a diagnostic from a formatted message.
func Errorf(format string, args ...any) error {
	return &Error{Message: fmt.Sprintf(format, args...)}
}

// Wrap adds operation context to a non-nil cause.
func Wrap(operation string, cause error) error {
	diagnostic := &Error{Operation: operation, Message: fmt.Sprint(cause), Cause: cause}
	if strings.Contains(operation, "load package") || strings.Contains(operation, "package load") {
		diagnostic.Phase = Load
		diagnostic.Code = "package-load"
	}
	return diagnostic
}

// WrapPackage wraps a diagnostic with package path and operation context.
func WrapPackage(packagePath, operation string, cause error) error {
	return &Error{
		PackagePath: packagePath,
		Operation:   operation,
		Message:     fmt.Sprint(cause),
		Phase:       Load,
		Code:        "package-load",
		Cause:       cause,
	}
}

type buildFormatter interface {
	FormatBuild(dir string) (string, bool)
}

// FormatBuild prepares a compiler error for display by ruraq build.
func FormatBuild(dir string, err error) error {
	var diagFailure *Error
	if errors.As(err, &diagFailure) {
		if diagFailure.PackagePath != "" {
			if message, ok := formatSourceDiagnostic(dir, diagFailure.Cause); ok {
				return &Error{Message: "# " + diagFailure.PackagePath + "\n" + message, Phase: diagFailure.Phase, Code: diagFailure.Code, Cause: err}
			}
		}
		return err
	}
	var loadFailure buildFormatter
	if errors.As(err, &loadFailure) {
		if message, ok := loadFailure.FormatBuild(dir); ok {
			return &Error{Message: message, Phase: Load, Code: "package-load", Cause: err}
		}
	}
	return err
}

func formatSourceDiagnostic(dir string, err error) (string, bool) {
	var diagnostic *Error
	if !errors.As(err, &diagnostic) {
		return "", false
	}
	if hasPosition(diagnostic.Position) {
		return shortDiagnosticPosition(dir, diagnostic.Position) + ": " + diagnostic.Message, true
	}
	var notes []string
	switch {
	case len(diagnostic.Calls) > 0:
		for _, call := range diagnostic.Calls {
			notes = append(notes, "called from "+call.Name+" at "+shortDiagnosticPosition(dir, call.Position))
		}
	case diagnostic.Operation != "":
		notes = append(notes, strings.TrimPrefix(diagnostic.Operation, "ruraq: "))
	default:
		return "", false
	}
	message, ok := formatSourceDiagnostic(dir, diagnostic.Cause)
	if !ok {
		return "", false
	}
	for _, note := range notes {
		message += "\n\t" + note
	}
	return message, true
}

func shortDiagnosticPosition(dir string, position token.Position) string {
	position.Filename = ShortPath(dir, position.Filename)
	return position.String()
}

// ShortPath returns a concise path relative to dir when shorter than filename.
func ShortPath(dir, filename string) string {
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

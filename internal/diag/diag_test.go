// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package diag

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/token"
	"log/slog"
	"path/filepath"
	"strings"
	"testing"
)

func TestSpecs(t *testing.T) {
	got := Specs()
	if len(got) == 0 {
		t.Fatal("Specs() returned empty slice")
	}
	wantCodes := []string{
		"runtime-semantics",
		"compiler-unsupported",
		"target-unsupported",
		"safety-unproven",
		"package-load",
		"invalid-directive",
		"internal-invariant",
	}
	seen := make(map[string]Spec, len(got))
	for _, spec := range got {
		if spec.Code == "" || spec.Category == "" || spec.Description == "" {
			t.Fatalf("Spec %+v has empty field", spec)
		}
		seen[spec.Code] = spec
	}
	for _, code := range wantCodes {
		if _, ok := seen[code]; !ok {
			t.Errorf("Specs() missing code %q", code)
		}
	}

	// Mutating the returned slice must not affect subsequent calls.
	orig := got[0].Code
	got[0].Code = "mutated"
	if Specs()[0].Code != orig {
		t.Fatalf("Specs() did not return an isolated copy")
	}
}

func TestErrorfAndWrap(t *testing.T) {
	err := Errorf("bad value %d", 42)
	var d *Error
	if !errors.As(err, &d) {
		t.Fatalf("Errorf() returned %T, want *Error", err)
	}
	if err.Error() != "bad value 42" {
		t.Fatalf("Error() = %q, want %q", err.Error(), "bad value 42")
	}
	if d.Unwrap() != nil {
		t.Fatalf("Unwrap() = %v, want nil", d.Unwrap())
	}

	root := errors.New("boom")
	wrapped := Wrap("ruraq: lower", root)
	if !errors.Is(wrapped, root) {
		t.Fatalf("Wrap() does not unwrap to root")
	}
	if wrapped.Error() != "ruraq: lower: boom" {
		t.Fatalf("Wrap().Error() = %q, want %q", wrapped.Error(), "ruraq: lower: boom")
	}
	if got := Code(wrapped); got != "" {
		t.Fatalf("Code(Wrap(lower)) = %q, want empty", got)
	}

	loadWrapped := Wrap("ruraq: load package foo", root)
	if got := Code(loadWrapped); got != "package-load" {
		t.Fatalf("Code(Wrap(load package)) = %q, want package-load", got)
	}
	var loadErr *Error
	if !errors.As(loadWrapped, &loadErr) || loadErr.Phase != Load {
		t.Fatalf("Wrap(load package) phase = %q, want %q", loadErr.Phase, Load)
	}

	pkgWrapped := WrapPackage("example.org/filter", "ruraq: compile", root)
	if !errors.Is(pkgWrapped, root) {
		t.Fatalf("WrapPackage() does not unwrap to root")
	}
	if got := Code(pkgWrapped); got != "package-load" {
		t.Fatalf("Code(WrapPackage) = %q, want package-load", got)
	}
}

func TestCode(t *testing.T) {
	if got := Code(nil); got != "" {
		t.Fatalf("Code(nil) = %q, want empty", got)
	}
	if got := Code(errors.New("plain")); got != "" {
		t.Fatalf("Code(plain) = %q, want empty", got)
	}

	inner := &Error{Code: "safety-unproven", Phase: Analyze, Message: "unbounded loop"}
	outer := &Error{Message: "outer", Cause: fmt.Errorf("std wrap: %w", inner)}
	if got := Code(outer); got != "safety-unproven" {
		t.Fatalf("Code(outer) = %q, want safety-unproven", got)
	}

	// Cyclic cause must terminate safely.
	a := &Error{Message: "a"}
	b := &Error{Message: "b", Cause: a}
	a.Cause = b
	if got := Code(a); got != "" {
		t.Fatalf("Code(cycle) = %q, want empty", got)
	}
}

func TestErrorFormattingAndCalls(t *testing.T) {
	err := &Error{
		Code:     "safety-unproven",
		Phase:    Analyze,
		Position: token.Position{Filename: "/work/filter.go", Line: 18, Column: 14},
		Message:  "nil dereference",
		Calls: []Call{
			{Name: "entry", Position: token.Position{Filename: "/work/filter.go", Line: 10, Column: 2}},
		},
	}
	want := "/work/filter.go:18:14: nil dereference\n  called from entry at /work/filter.go:10:2"
	if got := err.Error(); got != want {
		t.Fatalf("Error() = %q, want %q", got, want)
	}
}

type stubBuildFormatter struct {
	msg string
	ok  bool
}

func (s *stubBuildFormatter) Error() string { return "stub" }

func (s *stubBuildFormatter) FormatBuild(dir string) (string, bool) {
	return s.msg, s.ok
}

func TestFormatBuild(t *testing.T) {
	dir := t.TempDir()
	file := filepath.Join(dir, "filter.go")

	leaf := &Error{
		Code:     "safety-unproven",
		Phase:    Analyze,
		Position: token.Position{Filename: file, Line: 18, Column: 14},
		Message:  "nil dereference",
	}
	withCall := &Error{
		Calls: []Call{{Name: "entry", Position: token.Position{Filename: file, Line: 9, Column: 5}}},
		Cause: leaf,
	}
	wrapped := WrapPackage("example.org/filter", "ruraq: compile example.org/filter.entry", withCall)

	formatted := FormatBuild(dir, wrapped)
	want := "# example.org/filter\n./filter.go:18:14: nil dereference\n\tcalled from entry at ./filter.go:9:5"
	if got := formatted.Error(); got != want {
		t.Fatalf("FormatBuild() = %q, want %q", got, want)
	}
	if !errors.Is(formatted, leaf) {
		t.Fatalf("FormatBuild() did not preserve unwrap chain")
	}

	// Non-package *Error is returned unchanged.
	if got := FormatBuild(dir, leaf); !errors.Is(got, leaf) {
		t.Fatalf("FormatBuild(leaf) = %v, want %v", got, leaf)
	}

	// Custom buildFormatter error.
	stub := &stubBuildFormatter{msg: "# example.org/bad\n./bad.go:1:1: syntax error", ok: true}
	stubFormatted := FormatBuild(dir, stub)
	if stubFormatted.Error() != stub.msg {
		t.Fatalf("FormatBuild(stub) = %q, want %q", stubFormatted.Error(), stub.msg)
	}
	if got := Code(stubFormatted); got != "package-load" {
		t.Fatalf("Code(FormatBuild(stub)) = %q, want package-load", got)
	}

	// Plain error is returned unchanged.
	plain := errors.New("plain")
	if got := FormatBuild(dir, plain); !errors.Is(got, plain) {
		t.Fatalf("FormatBuild(plain) = %v, want %v", got, plain)
	}
}

func TestErrorLogValue(t *testing.T) {
	var nilErr *Error
	if v := nilErr.LogValue(); v.Kind() != slog.KindAny || v.Any() != nil {
		t.Fatalf("nil.LogValue() = %v, want zero value", v)
	}

	inner := &Error{
		Code:     "safety-unproven",
		Phase:    Analyze,
		Position: token.Position{Filename: "filter.go", Line: 12, Column: 3},
		Message:  "oob",
		Calls: []Call{
			{Name: "main", Position: token.Position{Filename: "filter.go", Line: 4, Column: 1}},
		},
	}
	var outer *Error
	if !errors.As(WrapPackage("example.org/filter", "", inner), &outer) {
		t.Fatal("WrapPackage did not return *Error")
	}
	outer.Phase = ""
	outer.Code = ""

	var buf bytes.Buffer
	logger := NewLogger(&buf, slog.LevelInfo, true)
	logger.Error("compile failed", "diag", outer)

	var record map[string]any
	if err := json.Unmarshal(buf.Bytes(), &record); err != nil {
		t.Fatalf("json.Unmarshal: %v (raw: %s)", err, buf.String())
	}
	diagMap, ok := record["diag"].(map[string]any)
	if !ok {
		t.Fatalf("diag attr = %#v, want object", record["diag"])
	}
	if diagMap["phase"] != string(Analyze) {
		t.Errorf("phase = %v, want %q", diagMap["phase"], Analyze)
	}
	if diagMap["code"] != "safety-unproven" {
		t.Errorf("code = %v, want safety-unproven", diagMap["code"])
	}
	if diagMap["package"] != "example.org/filter" {
		t.Errorf("package = %v, want example.org/filter", diagMap["package"])
	}
	if diagMap["pos"] != "filter.go:12:3" {
		t.Errorf("pos = %v, want filter.go:12:3", diagMap["pos"])
	}
	calledFrom, ok := diagMap["called_from"].(map[string]any)
	if !ok || calledFrom["func"] != "main" || calledFrom["pos"] != "filter.go:4:1" {
		t.Errorf("called_from = %#v, want {func:main pos:filter.go:4:1}", diagMap["called_from"])
	}
}

func TestNewLoggerPhaseFiltering(t *testing.T) {
	// Nil writer must not panic.
	discard := NewLogger(nil, slog.LevelDebug, false, Analyze)
	discard.Info("ignored")

	// Text format with phase filter: only selected phase info/debug are emitted,
	// while warnings and errors always pass through as plain lines.
	var textBuf bytes.Buffer
	textLogger := NewLogger(&textBuf, slog.LevelDebug, false, Analyze, Lower)

	textLogger.Info("no phase info")
	textLogger.With("phase", string(Load)).Info("load info")
	textLogger.With("phase", string(Analyze)).Debug("analyze debug")
	textLogger.With("phase", string(Lower)).WithGroup("g").Info("lower info", "k", "v")
	textLogger.With("phase", string(Load)).Warn("load warning")
	textLogger.Error("unphased error")

	out := textBuf.String()
	if strings.Contains(out, "no phase info") {
		t.Errorf("expected unphased info to be filtered, got:\n%s", out)
	}
	if strings.Contains(out, "load info") {
		t.Errorf("expected load info to be filtered, got:\n%s", out)
	}
	if !strings.Contains(out, "analyze debug") {
		t.Errorf("expected analyze debug in output, got:\n%s", out)
	}
	if !strings.Contains(out, "lower info") || !strings.Contains(out, "g.k=v") {
		t.Errorf("expected lower info with group attr in output, got:\n%s", out)
	}
	if !strings.Contains(out, "load warning\n") {
		t.Errorf("expected plain warning line in output, got:\n%s", out)
	}
	if !strings.Contains(out, "unphased error\n") {
		t.Errorf("expected plain error line in output, got:\n%s", out)
	}
	if strings.Contains(out, "time=") {
		t.Errorf("expected text format to omit time key, got:\n%s", out)
	}

	// JSON format preserves structured fields and respects phase filter.
	var jsonBuf bytes.Buffer
	jsonLogger := NewLogger(&jsonBuf, slog.LevelInfo, true, Emit)
	jsonLogger.With("phase", string(MIR)).Info("filtered")
	jsonLogger.With("phase", string(Emit)).Info("emitted", "bytes", 64)

	lines := strings.Split(strings.TrimSpace(jsonBuf.String()), "\n")
	if len(lines) != 1 {
		t.Fatalf("got %d JSON lines, want 1:\n%s", len(lines), jsonBuf.String())
	}
	var entry map[string]any
	if err := json.Unmarshal([]byte(lines[0]), &entry); err != nil {
		t.Fatalf("json.Unmarshal: %v", err)
	}
	if entry["msg"] != "emitted" || entry["phase"] != string(Emit) {
		t.Errorf("unexpected JSON entry: %#v", entry)
	}
}

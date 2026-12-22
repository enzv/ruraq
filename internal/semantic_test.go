// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"log/slog"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

func TestSemanticPacketSliceUsesPacketBounds(t *testing.T) {
	program, err := testCompileFile("testdata/xdp.go", "XDPFilterMarker", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(XDPFilterMarker) = %v, want packet slice bounds to be accepted", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(XDPFilterMarker) = %#v, want a nonempty program", program)
	}
}

func TestCompileDirectClosures(t *testing.T) {
	for _, entry := range []string{
		"ClosureCapture", "ClosureCaptureAfterMutation",
		"ClosureMutatesCapture", "ClosureSharedCapture", "ClosureMutatesStruct", "ClosureSharedStruct",
		"ClosureMutatesArray", "ClosurePassedToFunctionParameter",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
			}
		})
	}
	program, err := testCompileFile("testdata/calls.go", "ClosureInvalidatesNonZeroProof", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "division or remainder by zero is not proven unreachable") {
		t.Fatalf("CompileFile() = (%v, %v), want memory mutation to invalidate the divisor proof", program, err)
	}
	if got := closurePassedToFunctionParameterHostReference(5); got != 9 {
		t.Fatalf("native Go reference = %d, want 9", got)
	}
}

func closurePassedToFunctionParameterHostReference(input uint8) uint32 {
	base := uint32(input)
	read := func() uint32 { return base }
	base += 4
	consume := func(function func() uint32) uint32 { return function() }
	return consume(read)
}

func TestCompileStaticDefer(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "DeferLIFO", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
	}
	program, err = testCompileFile("testdata/unwind.go", "DeferArgumentTiming", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() for defer argument timing error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("defer timing CompileFile() = %#v, want a nonempty program", program)
	}
	program, err = testCompileFile("testdata/unwind.go", "TCDeferStore", ebpf.SchedCLS)
	if err != nil {
		t.Fatalf("CompileFile() for a deferred TC packet store error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("TC CompileFile() = %#v, want a nonempty program", program)
	}
	for _, entry := range []string{"DeferInBranch", "DeferConditionalOrder", "DeferMultipleReturns"} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/unwind.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
			}
		})
	}
	t.Run("DeferInLoop", func(t *testing.T) {
		program, err := compileTestProgram(t, "testdata/unwind.go", "DeferInLoop", ebpf.XDP)
		if err != nil {
			t.Fatalf("CompileFile() error = %v", err)
		}
		if len(program.Instructions) == 0 {
			t.Fatal("CompileFile() returned an empty program")
		}
	})
	t.Run("DeferEightCalls", func(t *testing.T) {
		program, err := compileTestProgram(t, "testdata/unwind.go", "DeferEightCalls", ebpf.XDP)
		if err != nil {
			t.Fatalf("CompileFile() error = %v", err)
		}
		if len(program.Instructions) == 0 {
			t.Fatal("CompileFile() returned an empty program")
		}
	})
	program, err = testCompileFile("testdata/unwind.go", "DeferLoopOverCapacityRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "defer requires a statically ordered normal-return path") {
		t.Fatalf("CompileFile() = (%v, %v), want rejection for more than eight deferred invocations", program, err)
	}
}

func TestCompileStaticallyResolvedInterfaceCalls(t *testing.T) {
	for _, entry := range []string{
		"StaticInterfaceCall", "StaticInterfaceCallAfterMutation", "StaticInterfacePhiCall", "DynamicInterfaceTarget", "StaticPointerInterfaceCall",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := compileTestProgram(t, "testdata/calls.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", program)
			}
		})
	}
	program, err := compileTestProgram(t, "testdata/calls.go", "DynamicInterfaceTarget", ebpf.XDP)
	if err != nil || program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(DynamicInterfaceTarget) = (%v, %v), want a statically dispatched multi-target interface call", program, err)
	}
	var dispatchBranch bool
	methodCalls := 0
	for _, instruction := range program.Instructions {
		if instruction.OpCode.Class().IsJump() && instruction.OpCode.JumpOp() == asm.JEq && instruction.Reference() != "" {
			dispatchBranch = true
		}
		if instruction.OpCode.Class().IsJump() && instruction.OpCode.JumpOp() == asm.Call && instruction.Reference() != "" {
			methodCalls++
		}
	}
	if !dispatchBranch || methodCalls < 2 {
		t.Fatalf("multi-target interface lowering has dispatch=%v method calls=%d; want one tag branch and both concrete targets", dispatchBranch, methodCalls)
	}
	program, err = testCompileFile("testdata/calls.go", "NilPointerInterfaceCall", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "pointer receiver must reference proven non-nil local stack storage") {
		t.Fatalf("CompileFile() = (%v, %v), want an unproved nil interface receiver rejection", program, err)
	}
	program, err = testCompileFile("testdata/calls.go", "OpenInterfaceTargetRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "interface-valued subprogram parameters require call-site specialization over a closed concrete type set") {
		t.Fatalf("CompileFile(OpenInterfaceTargetRejected) = (%v, %v), want a source-located open-world interface ABI rejection", program, err)
	}
}

func TestCompileFileRejectsLoops(t *testing.T) {
	for _, entry := range []string{"LoopEarlyReturn", "LoopMutatedBound", "LoopAddressedBound", "LoopLEQAtMaximum", "LoopGotoBypassesPost"} {
		t.Run(entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/control_flow.go", entry, ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), "cannot prove loop termination") {
				t.Fatalf("CompileFile() = (%v, %v), want loop proof error", spec, err)
			}
		})
	}
}

func TestCompileXDPBoundedLoopControlFlow(t *testing.T) {
	program, err := compileTestProgram(t, "testdata/control_flow.go", "LoopControl", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile() error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want nonempty program", program)
	}
	swap, err := compileTestProgram(t, "testdata/control_flow.go", "LoopCarriedSwap", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(LoopCarriedSwap) error = %v", err)
	}
	var savedPhiCycle bool
	for _, instruction := range swap.Instructions {
		if instruction.OpCode == asm.LoadMemOp(asm.DWord) && instruction.Dst == asm.R5 && instruction.Src == asm.R10 {
			savedPhiCycle = true
			break
		}
	}
	if !savedPhiCycle {
		t.Fatal("loop swap did not exercise a parallel Phi-copy cycle")
	}

	for _, test := range []struct {
		file  string
		entry string
	}{
		{file: "testdata/control_flow.go", entry: "LabeledLoop"},
		{file: "testdata/control_flow.go", entry: "LabeledContinue"},
		{file: "testdata/control_flow.go", entry: "FallthroughSwitch"},
		{file: "testdata/control_flow.go", entry: "NestedLoops"},
		{file: "testdata/control_flow.go", entry: "DynamicBoundedLoop"},
		{file: "testdata/control_flow.go", entry: "DynamicForLoopBoundCompileOnly"},
		{file: "testdata/control_flow.go", entry: "SignedNonzeroStartLoop"},
		{file: "testdata/control_flow.go", entry: "DynamicIntegerRange"},
	} {
		labeled, err := compileTestProgram(t, test.file, test.entry, ebpf.XDP)
		if err != nil || labeled == nil || len(labeled.Instructions) == 0 {
			t.Fatalf("CompileFile(%s) = (%v, %v), want compiled control flow", test.entry, labeled, err)
		}
	}
}

func TestFormatError(t *testing.T) {
	err := FormatError("program %q has %d instructions", "probe", 42)
	var diagnostic *diagnosticError
	if !errors.As(err, &diagnostic) {
		t.Fatalf("FormatError() returns %T, want *diagnosticError", err)
	}
	if want := `program "probe" has 42 instructions`; err.Error() != want {
		t.Errorf("FormatError() = %q, want %q", err, want)
	}
	if cause := errors.Unwrap(err); cause != nil {
		t.Errorf("errors.Unwrap(FormatError()) = %v, want nil", cause)
	}
}

func TestDiagnosticWrapping(t *testing.T) {
	fset := token.NewFileSet()
	file := fset.AddFile("probe.go", -1, 16)
	file.AddLine(6)
	pos := file.Pos(8)
	cause := &fs.PathError{Op: "open", Path: "missing.go", Err: fs.ErrNotExist}
	const (
		location = "probe.go:2:3"
		message  = "ruraq: open missing.go: file does not exist"
		suffix   = " (cannot be proven safe)"
	)
	tests := []struct {
		name     string
		err      error
		want     string
		position string
	}{
		{
			name: "operation",
			err:  WrapError("ruraq", cause),
			want: message,
		},
		{
			name:     "source with position",
			err:      wrapSourceError(fset, pos, cause),
			want:     location + ": " + message,
			position: location,
		},
		{
			name: "source without position",
			err:  wrapSourceError(fset, token.NoPos, cause),
			want: message,
		},
		{
			name:     "semantic with position",
			err:      wrapSemanticError(fset, pos, rejectProof, cause),
			want:     location + ": " + message + suffix,
			position: location,
		},
		{
			name: "semantic without position",
			err:  wrapSemanticError(fset, token.NoPos, rejectProof, cause),
			want: message + suffix,
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if test.err == nil {
				t.Fatalf("wrapped error is nil, want %q", test.want)
			}
			if got := test.err.Error(); got != test.want {
				t.Errorf("diagnostic = %q, want %q", got, test.want)
			}
			var diagnostic *diagnosticError
			if !errors.As(test.err, &diagnostic) {
				t.Fatalf("diagnostic = %T, want *diagnosticError", test.err)
			}
			var position string
			if diagnostic.position != nil {
				position = diagnostic.position.String()
			}
			if position != test.position || diagnostic.operation != "ruraq" {
				t.Errorf("position and operation = (%q, %q), want (%q, ruraq)", position, diagnostic.operation, test.position)
			}
			if got := errors.Unwrap(test.err); got != cause { //nolint:errorlint // intentionally verifies direct unwrap identity
				t.Errorf("errors.Unwrap() = %v, want original cause %v", got, cause)
			}
			if !errors.Is(test.err, fs.ErrNotExist) {
				t.Errorf("errors.Is(%v, fs.ErrNotExist) = false, want true", test.err)
			}
			var pathErr *fs.PathError
			if !errors.As(test.err, &pathErr) || pathErr != cause {
				t.Errorf("unwrapped path error = %p, want original %p", pathErr, cause)
			}
		})
	}
}

func TestSemanticValidationRejectsRuntimeOperations(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "ReachableGoroutine", want: "asynchronous work requires an XDP or TC entry"},
		{entry: "ReachableChannelReceive", want: "channel receive may block unless a local buffered channel has proven queued data or closed state"},
		{entry: "ReachableSelect", want: "blocking select requires channel suspension"},
		{entry: "ReachablePanic", want: "panic requires Go panic and recovery semantics"},
		{entry: "ReachablePrint", want: "print supports at most three integer arguments"},
		{entry: "ReachablePrintln", want: "print supports only constant strings and integers"},
		{entry: "ReachableDynamicInterface", want: "dynamic interface operation requires Go runtime type semantics"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/semantic.go", test.entry, ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want error containing %q", spec, err, test.want)
			}
			if !strings.Contains(err.Error(), "semantic.go:") {
				t.Fatalf("error %q does not identify a source position", err)
			}
		})
	}
}

func TestSemanticValidationIgnoresUnreachableRuntimeOperations(t *testing.T) {
	for _, entry := range []string{"ReachableEntryOnly", "SameNameAsIntrinsic", "ConstantDeadGoroutine", "ConstantComparisonDeadGoroutine"} {
		t.Run(entry, func(t *testing.T) {
			if _, err := testCompileFile("testdata/semantic.go", entry, ebpf.TracePoint); err != nil {
				t.Fatalf("CompileFile() error = %v, want success", err)
			}
		})
	}
}

func TestSemanticValidationDiagnosticIsDeterministic(t *testing.T) {
	var first string
	for attempt := 0; attempt < 2; attempt++ {
		_, err := testCompileFile("testdata/semantic.go", "ReachableDynamicInterface", ebpf.TracePoint)
		if err == nil {
			t.Fatal("CompileFile() error = nil, want unsupported-interface error")
		}
		if attempt == 0 {
			first = err.Error()
			continue
		}
		if got := err.Error(); got != first {
			t.Fatalf("second diagnostic = %q, want %q", got, first)
		}
	}
}

func TestNoGlobalLoggerOrPrintInInternal(t *testing.T) {
	t.Parallel()

	files, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	for _, file := range files {
		name := file.Name()
		if file.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		parsed, err := parser.ParseFile(token.NewFileSet(), name, nil, parser.ParseComments)
		if err != nil {
			t.Fatalf("parse %s: %v", name, err)
		}
		ast.Inspect(parsed, func(node ast.Node) bool {
			call, ok := node.(*ast.CallExpr)
			if !ok {
				return true
			}
			selector, ok := call.Fun.(*ast.SelectorExpr)
			if !ok {
				return true
			}
			pkg, ok := selector.X.(*ast.Ident)
			if !ok {
				return true
			}
			method := selector.Sel.Name
			banned := false
			switch pkg.Name {
			case "slog":
				switch method {
				case "Default", "Info", "Debug", "Warn", "Error":
					banned = true
				}
			case "log":
				banned = strings.HasPrefix(method, "Print") || strings.HasPrefix(method, "Fatal")
			case "fmt":
				banned = method == "Print" || method == "Printf" || method == "Println"
			}
			if banned {
				t.Errorf("%s uses package-level %s.%s; use an injected logger or return an error", filepath.Base(name), pkg.Name, method)
			}
			return true
		})
	}
}

func TestDiagnosticLogValuerAndHandlers(t *testing.T) {
	t.Parallel()

	ctx := context.Background()
	next := &diagnosticTestHandler{enabled: true}
	diagnostic := &diagnosticError{
		position:    &token.Position{Filename: "filter.go", Line: 18, Column: 14},
		packagePath: "example/filter",
		phase:       PhaseAnalyze,
		code:        "safety-unproven",
		message:     "index is not bounded",
	}
	if got := DiagnosticCode(fmt.Errorf("wrapped: %w", diagnostic)); got != "safety-unproven" {
		t.Fatalf("DiagnosticCode() = %q, want safety-unproven", got)
	}
	fields := make(map[string]slog.Value)
	for _, attr := range diagnostic.LogValue().Group() {
		fields[attr.Key] = attr.Value
	}
	if fields["phase"].String() != string(PhaseAnalyze) || fields["code"].String() != "safety-unproven" || fields["package"].String() != "example/filter" || fields["pos"].String() != "filter.go:18:14" {
		t.Fatalf("diagnostic LogValue fields = %#v", fields)
	}

	var text bytes.Buffer
	textHandler := &compilerTextHandler{writer: &text, text: next}
	if err := textHandler.Handle(ctx, slog.NewRecord(time.Time{}, slog.LevelError, "filter.go:18:14: index is not bounded", 0)); err != nil {
		t.Fatal(err)
	}
	if got := text.String(); got != "filter.go:18:14: index is not bounded\n" {
		t.Fatalf("text handler error output = %q, want positional diagnostic", got)
	}
	if err := textHandler.Handle(ctx, slog.NewRecord(time.Time{}, slog.LevelInfo, "delegate", 0)); err != nil {
		t.Fatal(err)
	}
	if len(next.records) != 1 || next.records[0].Message != "delegate" {
		t.Fatalf("text handler delegated records = %#v, want one info record", next.records)
	}

	filter := &phaseFilterHandler{next: next, allowed: map[Phase]struct{}{PhaseAnalyze: {}}}
	if filter.WithAttrs([]slog.Attr{slog.String("phase", string(PhaseLower))}).Enabled(ctx, slog.LevelDebug) {
		t.Fatal("phase filter enabled a disabled lower-phase debug event")
	}
	if !filter.WithAttrs([]slog.Attr{slog.String("phase", string(PhaseAnalyze))}).Enabled(ctx, slog.LevelDebug) {
		t.Fatal("phase filter disabled an enabled analyze-phase debug event")
	}
	if !filter.WithAttrs([]slog.Attr{slog.String("phase", string(PhaseLower))}).Enabled(ctx, slog.LevelWarn) {
		t.Fatal("phase filter disabled a warning")
	}
}

type diagnosticTestHandler struct {
	enabled bool
	records []slog.Record
}

func (h *diagnosticTestHandler) Enabled(context.Context, slog.Level) bool { return h.enabled }

func (h *diagnosticTestHandler) Handle(_ context.Context, record slog.Record) error {
	h.records = append(h.records, record)
	return nil
}

func (h *diagnosticTestHandler) WithAttrs([]slog.Attr) slog.Handler { return h }

func (h *diagnosticTestHandler) WithGroup(string) slog.Handler { return h }

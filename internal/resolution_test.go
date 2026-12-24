// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"encoding/binary"
	"errors"
	"go/types"
	"io"
	"math/bits"
	"path/filepath"
	"strings"
	"testing"

	"github.com/cilium/ebpf"

	"ruraq.dev/internal/loader"
)

func TestResolutionAdd32FourOrigins(t *testing.T) {
	root := materializeModule(t, "resolution_modules")
	appDir := filepath.Join(root, "app")
	for _, entry := range []string{"AddLocal", "AddSibling", "AddExternal", "AddStdlibAliased"} {
		t.Run(entry, func(t *testing.T) {
			objs, err := CompilePackageELFs(appDir, []string{"./add32"}, entry, &Options{License: "GPL"})
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			if len(objs) != 1 || len(objs[0].Object) == 0 {
				t.Fatalf("compile %s produced %d objects", entry, len(objs))
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
			if err != nil {
				t.Fatalf("load ELF %s: %v", entry, err)
			}
			if spec.Programs[entry] == nil || len(spec.Programs[entry].Instructions) == 0 {
				t.Fatalf("ELF missing program %s", entry)
			}
		})
	}
}

func TestResolutionTrimPrefixOrdinaryBody(t *testing.T) {
	spec, err := testCompileFile("testdata/resolution.go", "ResolutionTrimBounded", ebpf.XDP)
	if err != nil {
		t.Fatalf("compile strings.TrimPrefix via ordinary body: %v", err)
	}
	if spec == nil || len(spec.Instructions) == 0 {
		t.Fatal("expected non-empty compiled program for ResolutionTrimBounded")
	}

	// Verify strings.TrimPrefix and internal/stringslite.TrimPrefix were
	// resolved as ordinary FunctionIR bodies rather than catalog intrinsics.
	c := NewCompiler("ruraq.dev")
	loaded, err := c.loadPackage("testdata/resolution.go", nil)
	if err != nil {
		t.Fatalf("loadPackage(testdata/resolution.go): %v", err)
	}
	sources := loader.NewSourcePackageMap(loaded.Loaded)
	entryObj, ok := loaded.Root.Types.Scope().Lookup("ResolutionTrimBounded").(*types.Func)
	if !ok || entryObj == nil {
		t.Fatal("missing ResolutionTrimBounded function")
	}
	module, _, _, err := c.reachableModuleIR(loaded, entryObj, c.sourcePackagePath, sources)
	if err != nil {
		t.Fatalf("reachableModuleIR(ResolutionTrimBounded): %v", err)
	}
	sawStringsTrimPrefix := false
	sawStringsliteTrimPrefix := false
	for _, fn := range module.Functions {
		if fn.Object == nil || fn.Object.Pkg() == nil {
			continue
		}
		switch fn.Object.Pkg().Path() + "." + fn.Object.Name() {
		case "strings.TrimPrefix":
			sawStringsTrimPrefix = true
		case "internal/stringslite.TrimPrefix":
			sawStringsliteTrimPrefix = true
		}
	}
	if !sawStringsTrimPrefix || !sawStringsliteTrimPrefix {
		t.Fatalf("expected ordinary FunctionIR bodies for strings.TrimPrefix (%v) and internal/stringslite.TrimPrefix (%v)", sawStringsTrimPrefix, sawStringsliteTrimPrefix)
	}
}

func TestResolutionBodylessExternalRejectedWithCallPath(t *testing.T) {
	root := materializeModule(t, "resolution_modules")
	_, err := CompilePackageELFs(filepath.Join(root, "app"), []string{"./bodyless"}, "Entry", &Options{License: "GPL"})
	if err == nil {
		t.Fatal("expected body-less external declaration to be rejected")
	}
	msg := err.Error()
	for _, want := range []string{"Entry", "helper", "externalAsmStub", "source body"} {
		if !strings.Contains(msg, want) {
			t.Fatalf("error = %q, want %q in call-path diagnostic", msg, want)
		}
	}
}

func TestResolutionIdentity(t *testing.T) {
	root := materializeModule(t, "resolution_modules")
	objs, err := CompilePackageELFs(filepath.Join(root, "app"), []string{"./identity"}, "Entry", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile identity test: %v", err)
	}
	if len(objs) != 1 || len(objs[0].Object) == 0 {
		t.Fatalf("expected 1 compiled object, got %d", len(objs))
	}
}

func TestResolutionEdges(t *testing.T) {
	c := NewCompiler("ruraq.dev")
	loaded, err := c.loadPackage("testdata/resolution.go", nil)
	if err != nil {
		t.Fatal(err)
	}
	sources := loader.NewSourcePackageMap(loaded.Loaded)
	entryObj, ok := loaded.Root.Types.Scope().Lookup("ResolutionEdgesAdd32").(*types.Func)
	if !ok || entryObj == nil {
		t.Fatal("missing ResolutionEdgesAdd32 function")
	}
	module, _, _, err := c.reachableModuleIR(loaded, entryObj, c.sourcePackagePath, sources)
	if err != nil {
		t.Fatalf("reachableModuleIR: %v", err)
	}
	foundBody := false
	for _, fn := range module.Functions {
		if fn != nil && fn.PkgPath == "math/bits" && fn.Name == "Add32" {
			foundBody = true
			break
		}
	}
	if !foundBody {
		t.Fatal("expected math/bits.Add32 to have a resolved FunctionIR body before inlining")
	}
	foundEdge := false
	for _, edge := range module.CallEdges {
		if edge != nil && edge.Callee != nil && edge.Callee.PkgPath == "math/bits" && edge.Callee.Name == "Add32" {
			foundEdge = true
			break
		}
	}
	if !foundEdge {
		t.Fatal("expected a valid CallEdgeIR to math/bits.Add32 before inlining")
	}
}

func TestResolutionEffects(t *testing.T) {
	if _, err := testCompileFile("testdata/resolution.go", "ResolutionEffects", ebpf.XDP); err != nil {
		t.Fatalf("compile effects test: %v", err)
	}
}

func TestResolutionEscape(t *testing.T) {
	if _, err := testCompileFile("testdata/resolution.go", "ResolutionEscapeSafe", ebpf.XDP); err != nil {
		t.Fatalf("expected safe io.Writer implementation to compile: %v", err)
	}
	if _, err := testCompileFile("testdata/resolution.go", "ResolutionEscapeRetaining", ebpf.XDP); err == nil {
		t.Fatal("expected retaining io.Writer implementation to be rejected")
	}
	if _, err := testCompileFile("testdata/resolution.go", "ResolutionEscapeMixed", ebpf.XDP); err == nil {
		t.Fatal("expected mixed safe+retaining io.Writer call site to be conservatively rejected")
	}
}

func TestResolutionUnprovableStringSliceRuntimeChecked(t *testing.T) {
	prog, err := testCompileFile("testdata/resolution.go", "ResolutionUnprovableStringSlice", ebpf.XDP)
	if err != nil {
		t.Fatalf("expected runtime-checked string slice s[n:] to compile: %v", err)
	}
	if prog == nil || len(prog.Instructions) == 0 {
		t.Fatalf("expected non-empty program for runtime-checked string slice")
	}
}

func TestResolutionTypedNil(t *testing.T) {
	if _, err := testCompileFile("testdata/resolution.go", "ResolutionTypedNil", ebpf.XDP); err != nil {
		t.Fatalf("compile nil error check: %v", err)
	}
	if _, err := testCompileFile("testdata/resolution.go", "ResolutionTypedNilRejected", ebpf.XDP); err == nil {
		t.Fatal("expected typed-nil error interface (*resolutionTypedErr) to be rejected rather than silently treated as untyped nil")
	}
}

func TestResolutionContextCache(t *testing.T) {
	c := NewCompiler("ruraq.dev")
	for _, order := range [][2]struct {
		entry string
		kind  ebpf.ProgramType
	}{
		{{"ResolutionContextXDP", ebpf.XDP}, {"ResolutionContextTC", ebpf.SchedCLS}},
		{{"ResolutionContextTC", ebpf.SchedCLS}, {"ResolutionContextXDP", ebpf.XDP}},
	} {
		for _, item := range order {
			if _, err := c.CompileFile("testdata/resolution.go", item.entry, item.kind); err != nil {
				t.Fatalf("compile %s: %v", item.entry, err)
			}
		}
	}
}

func TestResolutionInit(t *testing.T) {
	root := materializeModule(t, "resolution_modules")
	appDir := filepath.Join(root, "app")
	if _, err := CompilePackageELFs(appDir, []string{"./constpkg"}, "ConstEntry", &Options{License: "GPL"}); err != nil {
		t.Fatalf("constant table entry failed: %v", err)
	}
	if _, err := CompilePackageELFs(appDir, []string{"./envpkg"}, "EnvEntry", &Options{License: "GPL"}); err == nil {
		t.Fatal("expected init-populated IO global to be rejected")
	}
}

func TestResolutionMandatoryBoundary(t *testing.T) {
	_, err := testCompileFile("testdata/resolution.go", "ResolutionBadXDPBoundary", ebpf.XDP)
	if err == nil {
		t.Fatal("expected forbidden mandatory boundary call to be rejected")
	}
	if strings.Contains(err.Error(), "panic") {
		t.Fatalf("mandatory boundary fell back to host panic stub: %v", err)
	}
}

func TestResolutionReachability(t *testing.T) {
	if _, err := testCompileFile("testdata/resolution.go", "ResolutionReachableOnly", ebpf.XDP); err != nil {
		t.Fatalf("unreachable incompatible function should not block compilation: %v", err)
	}
}

func TestResolutionBorrowedViews(t *testing.T) {
	if _, err := testCompileFile("testdata/resolution.go", "ResolutionValidView", ebpf.XDP); err != nil {
		t.Fatalf("ResolutionValidView failed: %v", err)
	}
	if _, err := testCompileFile("testdata/resolution.go", "ResolutionInvalidatedView", ebpf.XDP); err == nil {
		t.Fatal("expected packet view used after AdjustHead invalidation to be rejected")
	}
}

type failingTestWriter struct{ err error }

func (w failingTestWriter) Write([]byte) (int, error) { return 0, w.err }

type shortTestWriter struct{}

func (shortTestWriter) Write(p []byte) (int, error) { return len(p) - 1, nil }

func telemetrySendNative(w io.Writer, pid, uid uint32) error {
	var b [8]byte
	binary.BigEndian.PutUint32(b[:4], pid)
	binary.BigEndian.PutUint32(b[4:], uid)
	n, err := w.Write(b[:])
	if err != nil {
		return err
	}
	if n != len(b) {
		return io.ErrShortWrite
	}
	return nil
}

func TestResolutionTelemetryWriterNative(t *testing.T) {
	var buf bytes.Buffer
	if err := telemetrySendNative(&buf, 42, 1000); err != nil {
		t.Fatalf("buffer send: %v", err)
	}
	want := make([]byte, 8)
	binary.BigEndian.PutUint32(want[:4], 42)
	binary.BigEndian.PutUint32(want[4:], 1000)
	if !bytes.Equal(buf.Bytes(), want) {
		t.Fatalf("payload = %x, want %x", buf.Bytes(), want)
	}
	boom := errors.New("boom")
	if err := telemetrySendNative(failingTestWriter{err: boom}, 1, 2); !errors.Is(err, boom) {
		t.Fatalf("failing writer err = %v, want %v", err, boom)
	}
	if err := telemetrySendNative(shortTestWriter{}, 1, 2); !errors.Is(err, io.ErrShortWrite) {
		t.Fatalf("short writer err = %v, want io.ErrShortWrite", err)
	}
}

func TestResolutionTelemetryWriterBPF(t *testing.T) {
	root := materializeModule(t, "resolution_modules")
	objs, err := CompilePackageELFs(filepath.Join(root, "app"), []string{"./telemetryapp"}, "EmitTelemetry", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile cross-module io.Writer telemetry package: %v", err)
	}
	if len(objs) != 1 || len(objs[0].Object) == 0 {
		t.Fatalf("expected 1 compiled object, got %d", len(objs))
	}
}

func TestKernel_ResolutionAdd32(t *testing.T) {
	subject(t, SubjectSubprogramABI)
	requireKernelTests(t)
	root := materializeModule(t, "resolution_modules")
	appDir := filepath.Join(root, "app")
	vectors := []struct {
		x, y, c uint32
	}{
		{0, 0, 0},
		{0xffffffff, 0, 1},
		{0xffffffff, 0xffffffff, 1},
		{0x7fffffff, 1, 0},
	}
	for _, entry := range []string{"AddLocal", "AddSibling", "AddExternal", "AddStdlibAliased"} {
		t.Run(entry, func(t *testing.T) {
			objs, err := CompilePackageELFs(appDir, []string{"./add32"}, entry, &Options{License: "GPL"})
			if err != nil {
				t.Fatalf("compile %s: %v", entry, err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
			if err != nil {
				t.Fatalf("load spec %s: %v", entry, err)
			}
			coll, err := ebpf.NewCollection(spec)
			if err != nil {
				t.Fatalf("load collection %s: %v", entry, err)
			}
			defer coll.Close()
			prog := coll.Programs[entry]
			for _, v := range vectors {
				in := make([]byte, 16)
				binary.LittleEndian.PutUint32(in[0:4], v.x)
				binary.LittleEndian.PutUint32(in[4:8], v.y)
				binary.LittleEndian.PutUint32(in[8:12], v.c)
				ret, out, err := prog.Test(in)
				if err != nil {
					t.Fatalf("prog.Test(%#x,%#x,%d): %v", v.x, v.y, v.c, err)
				}
				if ret != 2 {
					t.Fatalf("ret = %d, want XDPPass (2)", ret)
				}
				wantSum, wantCarry := bits.Add32(v.x, v.y, v.c)
				gotSum := binary.LittleEndian.Uint32(out[0:4])
				gotCarry := binary.LittleEndian.Uint32(out[4:8])
				if gotSum != wantSum || gotCarry != wantCarry {
					t.Fatalf("(%#x,%#x,%d) = (%#x,%d), want (%#x,%d)", v.x, v.y, v.c, gotSum, gotCarry, wantSum, wantCarry)
				}
			}
		})
	}
}

func TestKernel_ResolutionTrimPrefix(t *testing.T) {
	subject(t, SubjectSubprogramABI)
	requireKernelTests(t)
	prog, err := KernelTestXDPProgram(t, "testdata/resolution.go", "ResolutionTrimBounded")
	if err != nil {
		t.Fatalf("load ResolutionTrimBounded: %v", err)
	}
	cases := []struct {
		in   string
		want uint32
	}{
		{"rq:ok123", 2},
		{"no:ok123", 1},
		{"rq:no123", 1},
	}
	for _, tc := range cases {
		in := make([]byte, 16)
		copy(in, tc.in)
		ret, _, err := prog.Test(in)
		if err != nil {
			t.Fatalf("prog.Test(%q): %v", tc.in, err)
		}
		if ret != tc.want {
			t.Fatalf("ResolutionTrimBounded(%q) = %d, want %d", tc.in, ret, tc.want)
		}
	}
}

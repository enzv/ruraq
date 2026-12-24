// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
)

func writeTempRuraqModule(t *testing.T, files map[string]string) string {
	t.Helper()
	root, err := filepath.Abs("..")
	if err != nil {
		t.Fatalf("abs root: %v", err)
	}
	rootMod, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		t.Fatalf("read go.mod: %v", err)
	}
	var modLines []string
	for line := range strings.SplitSeq(string(rootMod), "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "module ") {
			modLines = append(modLines, "module example.org/ruraqtest")
			continue
		}
		if strings.HasPrefix(trimmed, "tool ") {
			continue
		}
		modLines = append(modLines, line)
	}
	modLines = append(modLines, "", "require ruraq.dev v0.0.0", "replace ruraq.dev => "+root, "")

	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(strings.Join(modLines, "\n")), 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	if err := os.Symlink(filepath.Join(root, "go.sum"), filepath.Join(dir, "go.sum")); err != nil {
		t.Fatalf("symlink go.sum: %v", err)
	}
	for rel, content := range files {
		full := filepath.Join(dir, rel)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", rel, err)
		}
		if err := os.WriteFile(full, []byte(content), 0o600); err != nil {
			t.Fatalf("write %s: %v", rel, err)
		}
	}
	return dir
}

func TestEmbedFileLessOrder(t *testing.T) {
	// Directory-grouped order: entries in "." ("p", "q/", "w") precede entries in "q" ("q/r").
	if !embedFileLess("w", "q/r") {
		t.Fatalf("expected %q < %q in embed directory-grouped order", "w", "q/r")
	}
	if !embedFileLess("p", "q/") {
		t.Fatalf("expected %q < %q", "p", "q/")
	}
	if !embedFileLess("q/", "w") {
		t.Fatalf("expected %q < %q", "q/", "w")
	}
}

func TestCompileGoEmbedStringAndBytes(t *testing.T) {
	dir := writeTempRuraqModule(t, map[string]string{
		"sig/magic.bin": "RURAQ!",
		"prog.go": `package main

import (
	_ "embed"

	"ruraq.dev"
)

//go:embed sig/magic.bin
var magicStr string

//go:embed sig/magic.bin
var magicRO []byte

func FilterEmbed(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 8 {
		return ruraq.Pass
	}
	if len(magicRO) == 6 && pkt[0] == magicRO[0] && pkt[5] == magicRO[5] && len(magicStr) == 6 && magicStr[0] == 'R' {
		return ruraq.Drop
	}
	return ruraq.Pass
}
`,
	})
	obj, err := newCompiler().CompileObject(filepath.Join(dir, "prog.go"), "FilterEmbed", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("CompileObject(FilterEmbed) error = %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	if _, ok := spec.Maps[".rodata"]; !ok {
		t.Fatalf("expected frozen .rodata map for //go:embed globals, got maps %v", spec.Maps)
	}
}

func TestStructsHostLayoutBTFOmitsMarkersAndRejectsPointers(t *testing.T) {
	dir := writeTempRuraqModule(t, map[string]string{
		"prog.go": `package main

import (
	"structs"

	"ruraq.dev"
)

type WireEvent struct {
	_   structs.HostLayout
	_   [0]func()
	Src uint32
	Dst uint32
}

type BadWireEvent struct {
	_   structs.HostLayout
	Ptr *uint32
}

var events = make(map[uint32]WireEvent, 8)
var badEvents = make(map[uint32]BadWireEvent, 8)

func GoodHostLayout(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	events[1] = WireEvent{Src: uint32(pkt[0]), Dst: uint32(pkt[1])}
	return ruraq.Pass
}

func BadHostLayout(_ *ruraq.XDP) ruraq.Verdict {
	var v uint32
	badEvents[1] = BadWireEvent{Ptr: &v}
	return ruraq.Pass
}
`,
	})
	obj, err := newCompiler().CompileObject(filepath.Join(dir, "prog.go"), "GoodHostLayout", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("CompileObject(GoodHostLayout) error = %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	m := spec.Maps["events"]
	if m == nil || m.Value == nil {
		t.Fatalf("missing events map BTF value type")
	}
	st, ok := btf.UnderlyingType(m.Value).(*btf.Struct)
	if !ok {
		t.Fatalf("events value BTF = %T, want *btf.Struct", m.Value)
	}
	if len(st.Members) != 2 || st.Members[0].Name != "Src" || st.Members[1].Name != "Dst" {
		t.Fatalf("WireEvent BTF members = %#v, want only [Src Dst] without zero-sized markers", st.Members)
	}
	if st.Size != 8 {
		t.Fatalf("WireEvent BTF size = %d, want 8", st.Size)
	}

	if _, err := newCompiler().CompileObject(filepath.Join(dir, "prog.go"), "BadHostLayout", ebpf.XDP, &Options{License: "GPL", EnableBTF: true}); err == nil {
		t.Fatal("CompileObject(BadHostLayout) succeeded, want rejection for pointer-bearing structs.HostLayout")
	}
}

func TestUnsafeRodataWriteAndUintptrForgeryRejected(t *testing.T) {
	dir := writeTempRuraqModule(t, map[string]string{
		"prog.go": `package main

import (
	"unsafe"

	"ruraq.dev"
)

func WriteRodataString(_ *ruraq.XDP) ruraq.Verdict {
	s := "hello"
	b := unsafe.Slice(unsafe.StringData(s), len(s))
	b[0] = 'X'
	return ruraq.Pass
}

func ForgeUintptr(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	p := (*uint32)(unsafe.Pointer(uintptr(pkt[0]) + 1))
	if *p == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}
`,
	})
	if _, err := newCompiler().CompileObject(filepath.Join(dir, "prog.go"), "WriteRodataString", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("WriteRodataString compiled, want compile-time rejection for write through read-only slice")
	}
	if _, err := newCompiler().CompileObject(filepath.Join(dir, "prog.go"), "ForgeUintptr", ebpf.XDP, &Options{License: "GPL"}); err == nil {
		t.Fatal("ForgeUintptr compiled, want compile-time rejection for uintptr->unsafe.Pointer forgery")
	}
}

func TestIterPullRejectedAtCoroutineBoundary(t *testing.T) {
	dir := writeTempRuraqModule(t, map[string]string{
		"prog.go": `package main

import (
	"iter"

	"ruraq.dev"
)

func PullRejected(_ *ruraq.XDP) ruraq.Verdict {
	_, _ = iter.Pull[uint32](nil)
	return ruraq.Pass
}
`,
	})
	_, err := newCompiler().CompileObject(filepath.Join(dir, "prog.go"), "PullRejected", ebpf.XDP, &Options{License: "GPL"})
	if err == nil || !strings.Contains(err.Error(), "pull iterators require Go runtime stack-switching coroutines") {
		t.Fatalf("CompileObject(PullRejected) error = %v, want coroutine boundary diagnostic", err)
	}
}

func TestByteSwapPeepholeEmitsBPFEnd(t *testing.T) {
	spec, err := testCompileFile("testdata/stdlib_math.go", "StdlibAuditByteSwapPeephole", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(StdlibAuditByteSwapPeephole) error = %v", err)
	}
	foundSwap := false
	for _, ins := range spec.Instructions {
		if ins.OpCode.ALUOp() == asm.Swap {
			foundSwap = true
			break
		}
	}
	if !foundSwap {
		t.Fatalf("expected BPF_END byte-swap instruction in StdlibAuditByteSwapPeephole")
	}
}

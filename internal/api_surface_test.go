// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"go/types"
	"path/filepath"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"golang.org/x/tools/go/packages"
)

func TestPublicAPIInventory(t *testing.T) {
	cfg := &packages.Config{
		Mode: packages.NeedName | packages.NeedTypes | packages.NeedTypesInfo | packages.NeedSyntax,
		Dir:  "..",
	}
	pkgs, err := packages.Load(cfg, ".")
	if err != nil {
		t.Fatalf("packages.Load(.): %v", err)
	}
	if len(pkgs) != 1 || len(pkgs[0].Errors) != 0 {
		t.Fatalf("loaded root package with errors: %v", pkgs[0].Errors)
	}
	pkg := pkgs[0].Types
	scope := pkg.Scope()

	// 1. No case-insensitive exported identifier collisions.
	seenLower := make(map[string]string)
	for _, name := range scope.Names() {
		obj := scope.Lookup(name)
		if !obj.Exported() {
			continue
		}
		lower := strings.ToLower(name)
		if prev, dup := seenLower[lower]; dup {
			t.Errorf("case-insensitive exported symbol collision in package ruraq: %q vs %q", prev, name)
		}
		seenLower[lower] = name
	}

	// 2. Zero exported functions or methods with unexported named parameter or return types.
	checkUnexportedType := func(owner string, typ types.Type) {
		var walk func(types.Type)
		walk = func(cur types.Type) {
			switch u := cur.(type) {
			case *types.Named:
				if u.Obj() != nil && u.Obj().Pkg() == pkg && !u.Obj().Exported() {
					t.Errorf("%s exposes unexported type %s", owner, u.Obj().Name())
				}
			case *types.Pointer:
				walk(u.Elem())
			case *types.Slice:
				walk(u.Elem())
			case *types.Array:
				walk(u.Elem())
			case *types.Chan:
				walk(u.Elem())
			case *types.Map:
				walk(u.Key())
				walk(u.Elem())
			case *types.Signature:
				for i := range u.Params().Len() {
					walk(u.Params().At(i).Type())
				}
				for i := range u.Results().Len() {
					walk(u.Results().At(i).Type())
				}
			}
		}
		walk(typ)
	}

	for _, name := range scope.Names() {
		obj := scope.Lookup(name)
		if !obj.Exported() {
			continue
		}
		switch o := obj.(type) {
		case *types.Func:
			checkUnexportedType("func "+name, o.Type())
		case *types.TypeName:
			if named, ok := o.Type().(*types.Named); ok {
				for i := range named.NumMethods() {
					m := named.Method(i)
					if m.Exported() {
						checkUnexportedType(name+"."+m.Name(), m.Type())
					}
				}
			}
		}
	}

	// 3. Full retired symbol denylist.
	retired := []string{
		// 13 retired container types
		"HashMap", "PerCPUHashMap", "LRUHashMap", "LRUPerCPUHashMap",
		"Array", "PerCPUArray", "RingBuffer", "Channel", "Queue",
		"ProgramArray", "ArrayOfHashMaps", "HashOfHashMaps", "TaskStorage",
		// 4 retired UAPI wrapper types + 33 constants
		"SockOp", "SockOpVoid", "SockOpTimeoutInit", "SockOpRWNDInit", "SockOpTCPConnect",
		"SockOpActiveEstablished", "SockOpPassiveEstablished", "SockOpNeedsECN", "SockOpBaseRTT",
		"SockOpRTO", "SockOpRetrans", "SockOpState", "SockOpTCPListen", "SockOpRTT",
		"SockOpParseHeaderOptions", "SockOpHeaderOptionsLength", "SockOpWriteHeaderOptions",
		"SockFamily", "SockFamilyUnix", "SockFamilyInet", "SockFamilyInet6",
		"IPProto", "IPProtoICMP", "IPProtoIGMP", "IPProtoTCP", "IPProtoUDP",
		"IPProtoIPv6", "IPProtoICMPv6", "IPProtoSCTP",
		"SockType", "SockStream", "SockDgram", "SockRaw", "SockRDM",
		"SockSeqpacket", "SockDCCP", "SockPacket",
		// Renamed LSM type
		"Sockaddr",
	}
	for _, sym := range retired {
		if scope.Lookup(sym) != nil {
			t.Errorf("retired symbol ruraq.%s is still exported", sym)
		}
	}

	// 4. Retired methods on hook contexts.
	checkNoMethod := func(typeName string, methods ...string) {
		tn, ok := scope.Lookup(typeName).(*types.TypeName)
		if !ok {
			t.Fatalf("missing type ruraq.%s", typeName)
		}
		ptr := types.NewPointer(tn.Type())
		for _, m := range methods {
			if obj, _, _ := types.LookupFieldOrMethod(ptr, true, pkg, m); obj != nil {
				t.Errorf("retired method (*ruraq.%s).%s still exists", typeName, m)
			}
		}
	}
	checkNoMethod("Tracepoint", "PID", "TID", "UID", "GID")
	checkNoMethod("RawTracepoint", "PID", "TID", "UID", "GID")
	checkNoMethod("Tracing", "PID", "TID", "UID", "GID")
	checkNoMethod("Syscall", "PID", "TID", "UID", "GID")
	checkNoMethod("Probe", "PID", "TID", "UID", "GID")
	checkNoMethod("RetProbe", "PID", "TID", "UID", "GID")
	checkNoMethod("SockAddr", "PID", "TID", "UID", "GID", "Addr", "Port")
	checkNoMethod("SocketLookup", "Addr", "LocalPort")

	// 5. Netfilter.Packet() returns io.ReaderAt and Netfilter.PacketLen() returns uint32.
	nfTN, ok := scope.Lookup("Netfilter").(*types.TypeName)
	if !ok {
		t.Fatal("missing ruraq.Netfilter")
	}
	nfPtr := types.NewPointer(nfTN.Type())
	pktObj, _, _ := types.LookupFieldOrMethod(nfPtr, true, pkg, "Packet")
	if pktObj == nil {
		t.Fatal("missing (*ruraq.Netfilter).Packet")
	}
	pktSig := pktObj.Type().(*types.Signature)
	if pktSig.Results().Len() != 1 || pktSig.Results().At(0).Type().String() != "io.ReaderAt" {
		t.Errorf("(*ruraq.Netfilter).Packet() returns %v, want io.ReaderAt", pktSig.Results())
	}
	lenObj, _, _ := types.LookupFieldOrMethod(nfPtr, true, pkg, "PacketLen")
	if lenObj == nil {
		t.Fatal("missing (*ruraq.Netfilter).PacketLen")
	}
	lenSig := lenObj.Type().(*types.Signature)
	if lenSig.Results().Len() != 1 || lenSig.Results().At(0).Type().String() != "uint32" {
		t.Errorf("(*ruraq.Netfilter).PacketLen() returns %v, want uint32", lenSig.Results())
	}
}

func TestMapDirectiveGrammarAndAntiAbuse(t *testing.T) {
	valid := []struct {
		name     string
		src      string
		mapName  string
		wantType ebpf.MapType
		wantMax  uint32
	}{
		{
			name: "lru_map",
			src: `package testpkg
import "ruraq.dev"
//ruraq:map lru
var m = make(map[uint32]uint64, 32)
func Entry(_ *ruraq.XDP) ruraq.XDPAction { m[1] = 2; return ruraq.XDPPass }
`,
			mapName: "m", wantType: ebpf.LRUHash, wantMax: 32,
		},
		{
			name: "percpu_map",
			src: `package testpkg
import "ruraq.dev"
//ruraq:map percpu
var m = make(map[uint32]uint64, 16)
func Entry(_ *ruraq.XDP) ruraq.XDPAction { m[1]++; return ruraq.XDPPass }
`,
			mapName: "m", wantType: ebpf.PerCPUHash, wantMax: 16,
		},
		{
			name: "lru_percpu_map",
			src: `package testpkg
import "ruraq.dev"
//ruraq:map lru,percpu
var m = make(map[uint32]uint64, 64)
func Entry(_ *ruraq.XDP) ruraq.XDPAction { m[1] = 2; return ruraq.XDPPass }
`,
			mapName: "m", wantType: ebpf.LRUCPUHash, wantMax: 64,
		},
		{
			name: "percpu_array",
			src: `package testpkg
import "ruraq.dev"
//ruraq:map percpu
var a [8]uint64
func Entry(_ *ruraq.XDP) ruraq.XDPAction { a[0]++; return ruraq.XDPPass }
`,
			mapName: "a", wantType: ebpf.PerCPUArray, wantMax: 8,
		},
		{
			name: "max_only_on_map",
			src: `package testpkg
import "ruraq.dev"
//ruraq:map max=24
var m = make(map[uint32]uint64)
func Entry(_ *ruraq.XDP) ruraq.XDPAction { m[1] = 2; return ruraq.XDPPass }
`,
			mapName: "m", wantType: ebpf.Hash, wantMax: 24,
		},
	}
	for _, tc := range valid {
		t.Run("valid/"+tc.name, func(t *testing.T) {
			dir := writeTempRURAQModule(t, map[string]string{"entry.go": tc.src})
			obj, err := testCompileObject(filepath.Join(dir, "entry.go"), "Entry", ebpf.XDP, &Options{License: "GPL"})
			if err != nil {
				t.Fatalf("compile %s: %v", tc.name, err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
			if err != nil {
				t.Fatalf("load spec: %v", err)
			}
			ms := spec.Maps[tc.mapName]
			if ms == nil || ms.Type != tc.wantType || ms.MaxEntries != tc.wantMax {
				t.Fatalf("map %q = %+v, want type=%v max=%d", tc.mapName, ms, tc.wantType, tc.wantMax)
			}
		})
	}

	invalid := []struct {
		name string
		src  string
		want string
	}{
		{"semantic_lpm", "package p\nimport \"ruraq.dev\"\n//ruraq:map lpm\nvar m = make(map[uint32]uint64, 8)\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { m[1] = 1; return ruraq.XDPPass }\n", "unknown or unsupported option"},
		{"semantic_bloom", "package p\nimport \"ruraq.dev\"\n//ruraq:map bloom\nvar m = make(map[uint32]uint64, 8)\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { m[1] = 1; return ruraq.XDPPass }\n", "unknown or unsupported option"},
		{"redundant_hash", "package p\nimport \"ruraq.dev\"\n//ruraq:map hash\nvar m = make(map[uint32]uint64, 8)\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { m[1] = 1; return ruraq.XDPPass }\n", "unknown or unsupported option"},
		{"redundant_array", "package p\nimport \"ruraq.dev\"\n//ruraq:map array\nvar a [4]uint64\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { a[0]++; return ruraq.XDPPass }\n", "unknown or unsupported option"},
		{"dup_lru", "package p\nimport \"ruraq.dev\"\n//ruraq:map lru,lru\nvar m = make(map[uint32]uint64, 8)\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { m[1] = 1; return ruraq.XDPPass }\n", "duplicate option"},
		{"lru_on_array", "package p\nimport \"ruraq.dev\"\n//ruraq:map lru\nvar a [4]uint64\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { a[0]++; return ruraq.XDPPass }\n", "lru is not supported on array"},
		{"percpu_on_ringbuf", "package p\nimport \"ruraq.dev\"\n//ruraq:map percpu\nvar ev chan<- uint32 = make(chan uint32, 64)\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { select { case ev <- 1: default: }; return ruraq.XDPPass }\n", "not supported on channels"},
		{"lru_on_taskstorage", "package p\nimport \"ruraq.dev\"\n//ruraq:map lru\nvar ts = make(map[*ruraq.Task]uint64)\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { _ = ts; return ruraq.XDPPass }\n", "not supported on task storage"},
		{"max_conflict_make", "package p\nimport \"ruraq.dev\"\n//ruraq:map max=16\nvar m = make(map[uint32]uint64, 8)\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { m[1] = 1; return ruraq.XDPPass }\n", "conflicts|cannot be combined"},
		{"max_conflict_array", "package p\nimport \"ruraq.dev\"\n//ruraq:map max=16\nvar a [8]uint64\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { a[0]++; return ruraq.XDPPass }\n", "cannot be used on a fixed-size array"},
		{"on_func", "package p\nimport \"ruraq.dev\"\n//ruraq:map percpu\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { return ruraq.XDPPass }\n", "single package-level var"},
		{"on_var_block_header", "package p\nimport \"ruraq.dev\"\n//ruraq:map percpu\nvar (\n\ta [4]uint64\n\tb [4]uint64\n)\nfunc Entry(_ *ruraq.XDP) ruraq.XDPAction { a[0]++; return ruraq.XDPPass }\n", "single package-level var"},
	}
	for _, tc := range invalid {
		t.Run("invalid/"+tc.name, func(t *testing.T) {
			dir := writeTempRURAQModule(t, map[string]string{"entry.go": tc.src})
			_, err := testCompileObject(filepath.Join(dir, "entry.go"), "Entry", ebpf.XDP, &Options{License: "GPL"})
			if err == nil {
				t.Fatalf("compile %s unexpectedly succeeded", tc.name)
			}
			matched := false
			for _, part := range strings.Split(tc.want, "|") {
				if strings.Contains(err.Error(), part) {
					matched = true
					break
				}
			}
			if !matched {
				t.Fatalf("compile %s error = %v, want substring matching %q", tc.name, err, tc.want)
			}
		})
	}
}

func TestNativePointerMapValueAndTaskIdentity(t *testing.T) {
	// 1. map[K]*V: in-place mutation + &V{...} insert without heap escape.
	dir := writeTempRURAQModule(t, map[string]string{"entry.go": `package testpkg
import "ruraq.dev"
type Flow struct { Packets uint64 }
var flows = make(map[uint32]*Flow, 16)
var other = make(map[uint32]*Flow, 16)
func InPlace(_ *ruraq.XDP) ruraq.XDPAction {
	if f := flows[1]; f != nil {
		f.Packets++
		return ruraq.XDPPass
	}
	flows[1] = &Flow{Packets: 1}
	return ruraq.XDPPass
}
func RejectNilStore(_ *ruraq.XDP) ruraq.XDPAction {
	flows[1] = nil
	return ruraq.XDPPass
}
func RejectCrossMapStore(_ *ruraq.XDP) ruraq.XDPAction {
	if f := other[1]; f != nil {
		flows[1] = f
	}
	return ruraq.XDPPass
}
`})
	if _, err := testCompileObject(filepath.Join(dir, "entry.go"), "InPlace", ebpf.XDP, &Options{License: "GPL"}); err != nil {
		t.Fatalf("InPlace compile error: %v", err)
	}
	if _, err := testCompileObject(filepath.Join(dir, "entry.go"), "RejectNilStore", ebpf.XDP, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "nil") {
		t.Fatalf("RejectNilStore error = %v, want nil rejection", err)
	}
	if _, err := testCompileObject(filepath.Join(dir, "entry.go"), "RejectCrossMapStore", ebpf.XDP, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "local value address") {
		t.Fatalf("RejectCrossMapStore error = %v, want cross-map pointer rejection", err)
	}

	// 2. os.Getpid/Getuid/Getgid + unix.Gettid accepted in Tracepoint, rejected in XDP.
	idDir := writeTempRURAQModule(t, map[string]string{"id.go": `package testpkg
import (
	"os"
	"golang.org/x/sys/unix"
	"ruraq.dev"
)
var out [4]int32
func TaskHook(_ *ruraq.Tracepoint) {
	out[0] = int32(os.Getpid())
	out[1] = int32(os.Getuid())
	out[2] = int32(os.Getgid())
	out[3] = int32(unix.Gettid())
}
func BadXDP(_ *ruraq.XDP) ruraq.XDPAction {
	out[0] = int32(os.Getpid())
	return ruraq.XDPPass
}
`})
	if _, err := testCompileObject(filepath.Join(idDir, "id.go"), "TaskHook", ebpf.TracePoint, &Options{License: "GPL"}); err != nil {
		t.Fatalf("TaskHook compile error: %v", err)
	}
	if _, err := testCompileObject(filepath.Join(idDir, "id.go"), "BadXDP", ebpf.XDP, &Options{License: "GPL"}); err == nil || !strings.Contains(err.Error(), "task context") {
		t.Fatalf("BadXDP error = %v, want task-context rejection", err)
	}

	// 3. AddrPort().Port() dead-load elimination on cgroup/connect6 (no IPv6 address loads at offset 8..20).
	apDir := writeTempRURAQModule(t, map[string]string{"ap.go": `package testpkg
import "ruraq.dev"
//ruraq:section cgroup/connect6
func PortOnly(ctx *ruraq.SockAddr) bool {
	return ctx.AddrPort().Port() != 443
}
`})
	apObj, err := testCompileObject(filepath.Join(apDir, "ap.go"), "PortOnly", ebpf.CGroupSockAddr, &Options{License: "GPL", Section: "cgroup/connect6"})
	if err != nil {
		t.Fatalf("PortOnly compile error: %v", err)
	}
	apSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(apObj))
	if err != nil {
		t.Fatalf("load PortOnly spec: %v", err)
	}
	for _, ins := range apSpec.Programs["PortOnly"].Instructions {
		if ins.OpCode.Class() == asm.LdXClass && ins.OpCode.Mode() == asm.MemMode && ins.OpCode.Size() == asm.Word &&
			ins.Src == asm.R1 && ins.Offset >= 8 && ins.Offset <= 20 {
			t.Errorf("PortOnly emitted dead IPv6 address load: %v", ins)
		}
	}
}

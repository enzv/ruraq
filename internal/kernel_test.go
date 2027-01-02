// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal_test

import (
	"bytes"
	"context"
	"debug/elf"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"log/slog"
	"math"
	"math/bits"
	"math/rand/v2"
	"net"
	"net/netip"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
	"unsafe"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/features"
	"github.com/cilium/ebpf/link"
	"github.com/cilium/ebpf/ringbuf"
	"golang.org/x/sys/unix"
	"golang.org/x/tools/txtar"

	"ruraq.dev"
	"ruraq.dev/internal"
	"ruraq.dev/internal/check"
	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
	fixtures "ruraq.dev/internal/testdata"
	"ruraq.dev/internal/testenv"
)

type testCase struct {
	name    string
	subject testenv.Subject
	source  string
	src     string
	srcFile string
	fixture string
	entry   string
	kind    ebpf.ProgramType
	section string
	options *internal.Options

	wantErrCode diag.Code
	fn          any
	verify      func(t *testing.T, col *ebpf.Collection, raw []byte)
	checkInsns  func(t *testing.T, insns asm.Instructions)

	inputs      []any
	randomWords int
	rodata      map[string]any
	state       *parityState
	floats      []floatSpan
	kernelGate  func(t *testing.T)
}

type parityState struct {
	reset func()
	bind  map[string]any
}

type floatSpan struct {
	offset int
	count  int
	bits   int
	maxULP uint64
}

var (
	parityStateMu    sync.Mutex
	parityELFMem     sync.Map // cacheKey -> []byte
	parityCompilerMu sync.Mutex
	parityCompiler   *internal.Compiler
)

func sharedParityCompiler() *internal.Compiler {
	parityCompilerMu.Lock()
	defer parityCompilerMu.Unlock()
	if parityCompiler == nil {
		parityCompiler = internal.NewCompiler("ruraq.dev")
	}
	return parityCompiler
}

func compileParityELF(t testing.TB, source, entry string, kind ebpf.ProgramType, opts *internal.Options) []byte {
	t.Helper()
	license := "GPL"
	section := ""
	enableBTF := false
	enableCORE := false
	if opts != nil {
		if opts.License != "" {
			license = opts.License
		}
		section = opts.Section
		enableBTF = opts.EnableBTF
		enableCORE = opts.EnableCORE
	}
	useDiskCache := opts == nil || (opts.KernelBTF == nil && opts.ProbedFeatures == (isa.ProbedFeatures{}) && len(opts.Overlay) == 0 && len(opts.BuildTags) == 0)
	var key string
	if useDiskCache {
		key = testenv.ELFCacheKey(source, entry, kind, license, section, enableBTF, enableCORE)
		if cached, ok := parityELFMem.Load(key); ok {
			return cached.([]byte)
		}
		if raw, ok := testenv.ReadCachedELF(key); ok {
			parityELFMem.Store(key, raw)
			return raw
		}
	}
	compileOpts := &internal.Options{
		License:    license,
		Section:    section,
		EnableBTF:  enableBTF,
		EnableCORE: enableCORE,
	}
	if opts != nil {
		cp := *opts
		if cp.License == "" {
			cp.License = license
		}
		compileOpts = &cp
	}
	raw, err := sharedParityCompiler().CompileObject(source, entry, kind, compileOpts)
	if err != nil {
		if tt, ok := t.(*testing.T); ok {
			testenv.RecordCompileOutcome(tt, testenv.CompileOutcomeError)
		}
		t.Fatalf("CompileObject(%s, %s): %v", source, entry, err)
	}
	if useDiskCache {
		_ = testenv.WriteCachedELF(key, raw)
		parityELFMem.Store(key, raw)
	}
	return raw
}

type hookAdapter struct {
	kind           ebpf.ProgramType
	defaultSection string
	isPacket       bool
	runGC          func(input any) (ret uint32, out []byte, err error)
	makeVMCtx      func(input any, maps map[string]*isa.VMMap) (*isa.VMContext, error)
	extractVMOut   func(ctx *isa.VMContext) []byte
	runKernel      func(t *testing.T, prog *ebpf.Program, input any) (ret uint32, out []byte, err error)
}

func resolveHookAdapter(fn any, section string) (hookAdapter, error) {
	switch f := fn.(type) {
	case func(*ruraq.XDP) ruraq.Verdict:
		return hookAdapter{
			kind:           ebpf.XDP,
			defaultSection: "xdp",
			isPacket:       true,
			runGC: func(in any) (uint32, []byte, error) {
				pkt := slices.Clone(in.([]byte))
				ctx := &ruraq.XDP{Data: pkt}
				v := f(ctx)
				return xdpVerdictABI(v), ctx.Bytes(), nil
			},
			makeVMCtx: func(in any, maps map[string]*isa.VMMap) (*isa.VMContext, error) {
				return &isa.VMContext{Data: slices.Clone(in.([]byte)), Maps: maps, MaxSteps: 200000}, nil
			},
			extractVMOut: func(ctx *isa.VMContext) []byte { return ctx.Data },
			runKernel: func(t *testing.T, prog *ebpf.Program, in any) (uint32, []byte, error) {
				pkt := testenv.NetworkTestRunPacket(in.([]byte))
				return testenv.ProgramTest(t, prog, pkt)
			},
		}, nil

	case func(*ruraq.TC) ruraq.Verdict:
		sec := section
		if sec == "" {
			sec = "classifier"
		}
		return hookAdapter{
			kind:           ebpf.SchedCLS,
			defaultSection: sec,
			isPacket:       true,
			runGC: func(in any) (uint32, []byte, error) {
				pkt := slices.Clone(in.([]byte))
				ctx := &ruraq.TC{Data: pkt}
				v := f(ctx)
				return tcVerdictABI(v), ctx.Bytes(), nil
			},
			makeVMCtx: func(in any, maps map[string]*isa.VMMap) (*isa.VMContext, error) {
				return &isa.VMContext{Data: slices.Clone(in.([]byte)), Maps: maps, MaxSteps: 200000}, nil
			},
			extractVMOut: func(ctx *isa.VMContext) []byte { return ctx.Data },
			runKernel: func(t *testing.T, prog *ebpf.Program, in any) (uint32, []byte, error) {
				pkt := testenv.NetworkTestRunPacket(in.([]byte))
				return testenv.ProgramTest(t, prog, pkt)
			},
		}, nil

	case func(*ruraq.LWT) ruraq.Verdict:
		sec := section
		if sec == "" {
			sec = "lwt_in"
		}
		kind := ebpf.LWTIn
		switch sec {
		case "lwt_out":
			kind = ebpf.LWTOut
		case "lwt_xmit":
			kind = ebpf.LWTXmit
		case "lwt_seg6local":
			kind = ebpf.LWTSeg6Local
		}
		return hookAdapter{
			kind:           kind,
			defaultSection: sec,
			isPacket:       true,
			runGC: func(in any) (uint32, []byte, error) {
				pkt := slices.Clone(in.([]byte))
				ctx := &ruraq.LWT{Data: pkt}
				v := f(ctx)
				return tcVerdictABI(v), ctx.Bytes(), nil
			},
			makeVMCtx: func(in any, maps map[string]*isa.VMMap) (*isa.VMContext, error) {
				return &isa.VMContext{Data: slices.Clone(in.([]byte)), Maps: maps, MaxSteps: 200000}, nil
			},
			extractVMOut: func(ctx *isa.VMContext) []byte { return ctx.Data },
			runKernel: func(t *testing.T, prog *ebpf.Program, in any) (uint32, []byte, error) {
				pkt := testenv.NetworkTestRunPacket(in.([]byte))
				return testenv.ProgramTest(t, prog, pkt)
			},
		}, nil

	case func(*ruraq.CgroupSKB) ruraq.Verdict:
		sec := section
		if sec == "" {
			sec = "cgroup_skb/ingress"
		}
		return hookAdapter{
			kind:           ebpf.CGroupSKB,
			defaultSection: sec,
			isPacket:       true,
			runGC: func(in any) (uint32, []byte, error) {
				pkt := slices.Clone(in.([]byte))
				ctx := &ruraq.CgroupSKB{Data: pkt}
				v := f(ctx)
				var ret uint32
				if v == ruraq.Pass {
					ret = 1
				}
				return ret, ctx.Bytes(), nil
			},
			makeVMCtx: func(in any, maps map[string]*isa.VMMap) (*isa.VMContext, error) {
				return &isa.VMContext{Data: slices.Clone(in.([]byte)), Maps: maps, MaxSteps: 200000}, nil
			},
			extractVMOut: func(ctx *isa.VMContext) []byte { return ctx.Data },
			runKernel: func(t *testing.T, prog *ebpf.Program, in any) (uint32, []byte, error) {
				pkt := testenv.NetworkTestRunPacket(in.([]byte))
				return testenv.ProgramTest(t, prog, pkt)
			},
		}, nil

	case func(*ruraq.CgroupSKB) bool:
		sec := section
		if sec == "" {
			sec = "cgroup_skb/ingress"
		}
		return hookAdapter{
			kind:           ebpf.CGroupSKB,
			defaultSection: sec,
			isPacket:       true,
			runGC: func(in any) (uint32, []byte, error) {
				pkt := slices.Clone(in.([]byte))
				ctx := &ruraq.CgroupSKB{Data: pkt}
				var ret uint32
				if f(ctx) {
					ret = 1
				}
				return ret, ctx.Bytes(), nil
			},
			makeVMCtx: func(in any, maps map[string]*isa.VMMap) (*isa.VMContext, error) {
				return &isa.VMContext{Data: slices.Clone(in.([]byte)), Maps: maps, MaxSteps: 200000}, nil
			},
			extractVMOut: func(ctx *isa.VMContext) []byte { return ctx.Data },
			runKernel: func(t *testing.T, prog *ebpf.Program, in any) (uint32, []byte, error) {
				pkt := testenv.NetworkTestRunPacket(in.([]byte))
				return testenv.ProgramTest(t, prog, pkt)
			},
		}, nil

	case func(*ruraq.SocketFilter) int:
		return hookAdapter{
			kind:           ebpf.SocketFilter,
			defaultSection: "socket",
			isPacket:       true,
			runGC: func(in any) (uint32, []byte, error) {
				pkt := slices.Clone(in.([]byte))
				ctx := &ruraq.SocketFilter{Data: pkt}
				return uint32(f(ctx)), ctx.Bytes(), nil
			},
			makeVMCtx: func(in any, maps map[string]*isa.VMMap) (*isa.VMContext, error) {
				return &isa.VMContext{Data: slices.Clone(in.([]byte)), Maps: maps, MaxSteps: 200000}, nil
			},
			extractVMOut: func(ctx *isa.VMContext) []byte { return ctx.Data },
			runKernel: func(t *testing.T, prog *ebpf.Program, in any) (uint32, []byte, error) {
				pkt := testenv.NetworkTestRunPacket(in.([]byte))
				return testenv.ProgramTest(t, prog, pkt)
			},
		}, nil

	case func(*ruraq.SockAddr) bool:
		sec := section
		if sec == "" {
			sec = "cgroup/connect4"
		}
		return hookAdapter{
			kind:           ebpf.CGroupSockAddr,
			defaultSection: sec,
			runGC: func(in any) (uint32, []byte, error) {
				addr := in.(netip.AddrPort)
				var ctx ruraq.SockAddr
				_ = ctx.SetAddrPort(addr)
				var ret uint32
				if f(&ctx) {
					ret = 1
				}
				out := isa.EncodeSockAddrCtx(ctx.Family(), ctx.Type(), uint32(ctx.Protocol()), ctx.AddrPort())
				return ret, out, nil
			},
			makeVMCtx: func(in any, maps map[string]*isa.VMMap) (*isa.VMContext, error) {
				addr := in.(netip.AddrPort)
				fam := uint32(unix.AF_INET)
				if addr.Addr().Is6() {
					fam = uint32(unix.AF_INET6)
				}
				return &isa.VMContext{Ctx: isa.EncodeSockAddrCtx(fam, unix.SOCK_STREAM, unix.IPPROTO_TCP, addr), Maps: maps, MaxSteps: 200000}, nil
			},
			extractVMOut: func(ctx *isa.VMContext) []byte { return ctx.Ctx },
			runKernel: func(t *testing.T, prog *ebpf.Program, in any) (uint32, []byte, error) {
				addr := in.(netip.AddrPort)
				fam := uint32(unix.AF_INET)
				if addr.Addr().Is6() {
					fam = uint32(unix.AF_INET6)
				}
				ctxIn := isa.EncodeSockAddrCtx(fam, unix.SOCK_STREAM, unix.IPPROTO_TCP, addr)
				ctxOut := make([]byte, len(ctxIn))
				opts := &ebpf.RunOptions{Context: ctxIn, ContextOut: ctxOut}
				ret, err := testenv.ProgramRun(t, prog, opts)
				return ret, ctxOut, err
			},
		}, nil

	case func(*ruraq.FlowDissector) bool:
		return hookAdapter{
			kind:           ebpf.FlowDissector,
			defaultSection: "flow_dissector",
			isPacket:       true,
			runGC: func(in any) (uint32, []byte, error) {
				pkt := slices.Clone(in.([]byte))
				ctx := &ruraq.FlowDissector{Data: pkt}
				var ret uint32
				if f(ctx) {
					ret = 1
				}
				return ret, ctx.Bytes(), nil
			},
			makeVMCtx: func(in any, maps map[string]*isa.VMMap) (*isa.VMContext, error) {
				return &isa.VMContext{Data: slices.Clone(in.([]byte)), Maps: maps, MaxSteps: 200000}, nil
			},
			extractVMOut: func(ctx *isa.VMContext) []byte { return ctx.Data },
			runKernel: func(t *testing.T, prog *ebpf.Program, in any) (uint32, []byte, error) {
				pkt := testenv.NetworkTestRunPacket(in.([]byte))
				return testenv.ProgramTest(t, prog, pkt)
			},
		}, nil

	default:
		return hookAdapter{}, fmt.Errorf("unsupported parityCase fn signature %T", fn)
	}
}

func tcVerdictABI(v ruraq.Verdict) uint32 {
	switch v {
	case ruraq.Pass:
		return 0
	case ruraq.Drop:
		return 2
	case ruraq.Redirect:
		return 7
	case ruraq.Next:
		return ^uint32(0)
	default:
		return 2
	}
}

func verifyReferenceFunc(t testing.TB, fn any, entry string) {
	t.Helper()
	if fn == nil {
		t.Fatalf("parityCase(%s): nil fn", entry)
	}
	rv := reflect.ValueOf(fn)
	if rv.Kind() != reflect.Func {
		t.Fatalf("parityCase(%s): fn is %T, want func", entry, fn)
	}
	pc := rv.Pointer()
	rf := runtime.FuncForPC(pc)
	if rf == nil {
		t.Fatalf("parityCase(%s): unable to resolve runtime.FuncForPC", entry)
	}
	want := "ruraq.dev/internal/testdata." + entry
	if got := rf.Name(); got != want {
		t.Fatalf("parityCase(%s): fn resolves to %q, want %q (shadow reference functions are forbidden)", entry, got, want)
	}
}

func deterministicRandomPackets(entry string, words int) []any {
	if words <= 0 {
		return nil
	}
	var seed uint64 = 0x9e3779b97f4a7c15
	for i := range len(entry) {
		seed = seed*31 + uint64(entry[i])
	}
	rng := rand.New(rand.NewPCG(seed, seed^0xa5a5a5a55a5a5a5a))
	const count = 32
	out := make([]any, count)
	byteLen := max(words*4, 64)
	for i := range count {
		buf := make([]byte, byteLen)
		for w := 0; w < len(buf); w += 4 {
			binary.LittleEndian.PutUint32(buf[w:w+4], rng.Uint32())
		}
		out[i] = buf
	}
	return out
}

func equalOutput(got, want []byte, spans []floatSpan) (bool, string) {
	if len(got) != len(want) {
		// BPF_PROG_TEST_RUN pads packets to >=14 bytes; compare prefix when packet was padded.
		n := min(len(got), len(want))
		if n == 0 {
			return false, fmt.Sprintf("len mismatch: got %d, want %d", len(got), len(want))
		}
		got = got[:n]
		want = want[:n]
	}
	if len(spans) == 0 {
		if bytes.Equal(got, want) {
			return true, ""
		}
		return false, fmt.Sprintf("got %x, want %x", got, want)
	}
	inSpan := make([]bool, len(got))
	for _, sp := range spans {
		elemBytes := sp.bits / 8
		for i := range sp.count {
			off := sp.offset + i*elemBytes
			if off+elemBytes > len(got) {
				break
			}
			for b := range elemBytes {
				inSpan[off+b] = true
			}
			switch sp.bits {
			case 32:
				gb := binary.LittleEndian.Uint32(got[off : off+4])
				wb := binary.LittleEndian.Uint32(want[off : off+4])
				gf := math.Float32frombits(gb)
				wf := math.Float32frombits(wb)
				if math.IsNaN(float64(gf)) && math.IsNaN(float64(wf)) {
					continue
				}
				if gb == wb {
					continue
				}
				if sp.maxULP > 0 {
					if (math.IsNaN(float64(gf)) && math.IsInf(float64(wf), 0)) || (math.IsInf(float64(gf), 0) && math.IsNaN(float64(wf))) {
						continue
					}
					if !math.IsInf(float64(gf), 0) && !math.IsInf(float64(wf), 0) {
						if ulpDiff32(gb, wb) <= sp.maxULP {
							continue
						}
					}
				}
				return false, fmt.Sprintf("float32[%d]@%d: got %g (%#08x), want %g (%#08x)", i, off, gf, gb, wf, wb)
			case 64:
				gb := binary.LittleEndian.Uint64(got[off : off+8])
				wb := binary.LittleEndian.Uint64(want[off : off+8])
				gf := math.Float64frombits(gb)
				wf := math.Float64frombits(wb)
				if math.IsNaN(gf) && math.IsNaN(wf) {
					continue
				}
				if gb == wb {
					continue
				}
				if sp.maxULP > 0 {
					if (math.IsNaN(gf) && math.IsInf(wf, 0)) || (math.IsInf(gf, 0) && math.IsNaN(wf)) {
						continue
					}
					if !math.IsInf(gf, 0) && !math.IsInf(wf, 0) {
						if ulpDiff64(gb, wb) <= sp.maxULP {
							continue
						}
					}
				}
				return false, fmt.Sprintf("float64[%d]@%d: got %g (%#016x), want %g (%#016x)", i, off, gf, gb, wf, wb)
			}
		}
	}
	for i := range got {
		if !inSpan[i] && got[i] != want[i] {
			return false, fmt.Sprintf("byte[%d]: got %#02x, want %#02x", i, got[i], want[i])
		}
	}
	return true, ""
}

func ulpDiff32(a, b uint32) uint64 {
	ia := int32(a)
	if ia < 0 {
		ia = math.MinInt32 - ia
	}
	ib := int32(b)
	if ib < 0 {
		ib = math.MinInt32 - ib
	}
	d := int64(ia) - int64(ib)
	if d < 0 {
		d = -d
	}
	return uint64(d)
}

func ulpDiff64(a, b uint64) uint64 {
	ia := int64(a)
	if ia < 0 {
		ia = math.MinInt64 - ia
	}
	ib := int64(b)
	if ib < 0 {
		ib = math.MinInt64 - ib
	}
	if ia >= ib {
		return uint64(ia - ib)
	}
	return uint64(ib - ia)
}

type mapSnapshot struct {
	raw  []byte
	data map[string][]byte
}

func snapshotGoState(bind map[string]any) (map[string]mapSnapshot, error) {
	out := make(map[string]mapSnapshot, len(bind))
	for name, ptr := range bind {
		rv := reflect.ValueOf(ptr)
		if rv.Kind() != reflect.Pointer || rv.IsNil() {
			return nil, fmt.Errorf("state bind %q must be non-nil pointer, got %T", name, ptr)
		}
		elem := rv.Elem()
		switch elem.Kind() {
		case reflect.Array:
			var buf bytes.Buffer
			for i := range elem.Len() {
				if err := binary.Write(&buf, binary.LittleEndian, elem.Index(i).Interface()); err != nil {
					return nil, fmt.Errorf("encode array %s[%d]: %w", name, i, err)
				}
			}
			out[name] = mapSnapshot{raw: buf.Bytes()}
		case reflect.Map:
			m := make(map[string][]byte, elem.Len())
			iter := elem.MapRange()
			for iter.Next() {
				var kb, vb bytes.Buffer
				if err := binary.Write(&kb, binary.LittleEndian, iter.Key().Interface()); err != nil {
					return nil, fmt.Errorf("encode map key %s: %w", name, err)
				}
				if err := binary.Write(&vb, binary.LittleEndian, iter.Value().Interface()); err != nil {
					return nil, fmt.Errorf("encode map val %s: %w", name, err)
				}
				m[kb.String()] = vb.Bytes()
			}
			out[name] = mapSnapshot{data: m}
		default:
			return nil, fmt.Errorf("unsupported state bind %q kind %v", name, elem.Kind())
		}
	}
	return out, nil
}

func snapshotVMMaps(vmMaps map[string]*isa.VMMap, bind map[string]any) map[string]mapSnapshot {
	out := make(map[string]mapSnapshot, len(bind))
	for name := range bind {
		m := vmMaps[name]
		if m == nil {
			continue
		}
		if len(m.Raw) > 0 {
			out[name] = mapSnapshot{raw: slices.Clone(m.Raw)}
		} else {
			cp := make(map[string][]byte, len(m.Data))
			for k, v := range m.Data {
				cp[k] = slices.Clone(v)
			}
			out[name] = mapSnapshot{data: cp}
		}
	}
	return out
}

func snapshotKernelMaps(col *ebpf.Collection, bind map[string]any) (map[string]mapSnapshot, error) {
	out := make(map[string]mapSnapshot, len(bind))
	for name := range bind {
		m := col.Maps[name]
		if m == nil {
			return nil, fmt.Errorf("kernel collection missing map %q", name)
		}
		info, err := m.Info()
		if err != nil {
			return nil, err
		}
		if info.Type == ebpf.Array {
			raw := make([]byte, int(info.MaxEntries)*int(info.ValueSize))
			val := make([]byte, info.ValueSize)
			for i := range info.MaxEntries {
				k := i
				if err := m.Lookup(&k, &val); err != nil {
					return nil, fmt.Errorf("lookup array %s[%d]: %w", name, i, err)
				}
				copy(raw[int(i)*int(info.ValueSize):], val)
			}
			out[name] = mapSnapshot{raw: raw}
		} else {
			data := map[string][]byte{}
			k := make([]byte, info.KeySize)
			v := make([]byte, info.ValueSize)
			it := m.Iterate()
			for it.Next(&k, &v) {
				data[string(k)] = slices.Clone(v)
			}
			if err := it.Err(); err != nil {
				return nil, fmt.Errorf("iterate map %s: %w", name, err)
			}
			out[name] = mapSnapshot{data: data}
		}
	}
	return out, nil
}

func equalStateSnapshots(got, want map[string]mapSnapshot) (bool, string) {
	for name, ws := range want {
		gs, ok := got[name]
		if !ok {
			return false, fmt.Sprintf("missing map %q", name)
		}
		if ws.raw != nil {
			if !bytes.Equal(gs.raw, ws.raw) {
				return false, fmt.Sprintf("map %q array mismatch: got %x, want %x", name, gs.raw, ws.raw)
			}
			continue
		}
		if len(gs.data) != len(ws.data) {
			return false, fmt.Sprintf("map %q key count mismatch: got %d, want %d", name, len(gs.data), len(ws.data))
		}
		for k, wv := range ws.data {
			gv, ok := gs.data[k]
			if !ok || !bytes.Equal(gv, wv) {
				return false, fmt.Sprintf("map %q[%x]: got %x, want %x", name, []byte(k), gv, wv)
			}
		}
	}
	return true, ""
}

func runCases(t *testing.T, cases []testCase) {
	t.Helper()
	for _, tc := range cases {
		name := tc.name
		if name == "" {
			name = tc.entry
		}
		t.Run(name, func(t *testing.T) {
			if tc.subject != 0 {
				testenv.SetSubject(t, tc.subject)
			}
			modes := 0
			if tc.wantErrCode != diag.CodeUnknown {
				modes++
			}
			if tc.fn != nil {
				modes++
			}
			if tc.verify != nil {
				modes++
			}
			if modes != 1 {
				t.Fatalf("testCase(%s) must specify exactly one of wantErrCode, fn, or verify (got %d)", name, modes)
			}

			opts := tc.options
			if opts == nil {
				opts = &internal.Options{License: "GPL", Section: tc.section}
			} else if tc.section != "" && opts.Section == "" {
				cp := *opts
				cp.Section = tc.section
				opts = &cp
			}

			// Mode 1: expected compile-time rejection matched by typed diag.Code.
			if tc.wantErrCode != diag.CodeUnknown {
				var err error
				if tc.source != "" {
					_, err = internal.CompileTestObject(tc.source, tc.entry, tc.kind, opts)
				} else {
					file := tc.srcFile
					if file == "" {
						file = "bad.go"
					}
					dir := internal.WriteTempRuraqModule(t, map[string]string{file: tc.src})
					_, err = internal.CompilePackageELFs(dir, []string{"."}, tc.entry, opts)
				}
				if err == nil {
					testenv.RecordCompileOutcome(t, testenv.CompileOutcomeAccepted)
					t.Fatalf("unexpected compile success; want rejection code %v", tc.wantErrCode)
				}
				testenv.RecordCompileOutcome(t, testenv.CompileOutcomeRejected)
				if !diag.HasCode(err, tc.wantErrCode) {
					t.Fatalf("rejection code = %v, want %v (err: %v)", diag.CodeOf(err), tc.wantErrCode, err)
				}
				return
			}

			// Mode 3: kernel-only hook verification (compiles and validates ELF/BTF on host).
			if tc.verify != nil {
				elfBytes := compileParityELF(t, tc.source, tc.entry, tc.kind, opts)
				testenv.RecordCompileOutcome(t, testenv.CompileOutcomeAccepted)
				testenv.RecordKernelObjectRoute(t, "object")
				if tc.fixture != "" {
					testenv.RecordKernelObjectFixture(t, tc.fixture)
				} else {
					testenv.RecordKernelObjectSource(t, tc.source)
				}
				spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elfBytes))
				if err != nil {
					t.Fatalf("LoadCollectionSpecFromReader(%s): %v", tc.entry, err)
				}
				testenv.RecordCollection(t, spec)
				if spec.Programs[tc.entry] == nil {
					t.Fatalf("compiled ELF missing program %q", tc.entry)
				}
				testenv.RequireKernel(t)
				if tc.kernelGate != nil {
					tc.kernelGate(t)
				}
				testenv.RecordKernelObject(t, elfBytes, tc.entry)
				col, err := testenv.LoadCollectionFromELF(t, tc.entry, elfBytes, ebpf.ProgramOptions{})
				testenv.RecordVerifierOutcome(t, err)
				if err != nil {
					var ve *ebpf.VerifierError
					if errors.As(err, &ve) {
						t.Fatalf("verifier rejected %s:\n%+v", tc.entry, ve)
					}
					t.Fatalf("LoadCollectionFromELF(%s): %v", tc.entry, err)
				}
				if prog := col.Programs[tc.entry]; prog != nil {
					testenv.RecordVerifierStats(t, tc.entry, prog)
				}
				tc.verify(t, col, elfBytes)
				return
			}

			// Mode 2: 3-way differential parity (gc == isa.VM == Linux Kernel).
			verifyReferenceFunc(t, tc.fn, tc.entry)
			adapter, err := resolveHookAdapter(tc.fn, tc.section)
			if err != nil {
				t.Fatalf("resolveHookAdapter(%s): %v", tc.entry, err)
			}
			kind := adapter.kind
			if tc.kind != ebpf.UnspecifiedProgram {
				kind = tc.kind
			}
			elfBytes := compileParityELF(t, tc.source, tc.entry, kind, opts)
			testenv.RecordCompileOutcome(t, testenv.CompileOutcomeAccepted)
			testenv.RecordKernelObjectRoute(t, "object")
			if tc.fixture != "" {
				testenv.RecordKernelObjectFixture(t, tc.fixture)
			} else {
				testenv.RecordKernelObjectSource(t, tc.source)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elfBytes))
			if err != nil {
				t.Fatalf("LoadCollectionSpecFromReader(%s): %v", tc.entry, err)
			}
			for k, v := range tc.rodata {
				vs := spec.Variables[k]
				if vs == nil {
					t.Fatalf("%s missing .rodata variable %q", tc.entry, k)
				}
				if err := vs.Set(v); err != nil {
					t.Fatalf("VariableSpec(%s).Set(%v): %v", k, v, err)
				}
			}
			testenv.RecordCollection(t, spec)
			if spec.Programs[tc.entry] == nil {
				t.Fatalf("compiled ELF missing program %q", tc.entry)
			}
			if tc.checkInsns != nil {
				tc.checkInsns(t, spec.Programs[tc.entry].Instructions)
			}

			inputs := make([]any, 0, len(tc.inputs)+32)
			inputs = append(inputs, tc.inputs...)
			inputs = append(inputs, deterministicRandomPackets(tc.entry, tc.randomWords)...)
			if len(inputs) == 0 {
				t.Fatalf("testCase(%s) has no inputs", tc.entry)
			}

			gcRets := make([]uint32, len(inputs))
			gcOuts := make([][]byte, len(inputs))
			var gcState map[string]mapSnapshot
			if tc.state != nil {
				parityStateMu.Lock()
				if tc.state.reset != nil {
					tc.state.reset()
				}
				for i, in := range inputs {
					r, o, err := adapter.runGC(in)
					if err != nil {
						parityStateMu.Unlock()
						t.Fatalf("gc[%d]: %v", i, err)
					}
					gcRets[i], gcOuts[i] = r, o
				}
				gcState, err = snapshotGoState(tc.state.bind)
				parityStateMu.Unlock()
				if err != nil {
					t.Fatalf("snapshotGoState: %v", err)
				}
			} else {
				for i, in := range inputs {
					r, o, err := adapter.runGC(in)
					if err != nil {
						t.Fatalf("gc[%d]: %v", i, err)
					}
					gcRets[i], gcOuts[i] = r, o
				}
			}

			vmMaps := map[string]*isa.VMMap{}
			vmRets := make([]uint32, len(inputs))
			for i, in := range inputs {
				vmCtx, err := adapter.makeVMCtx(in, vmMaps)
				if err != nil {
					t.Fatalf("makeVMCtx[%d]: %v", i, err)
				}
				rawRet, err := isa.InterpretObject(elfBytes, tc.entry, vmCtx)
				if err != nil {
					testenv.RecordGoParity(t, false)
					t.Fatalf("isa.InterpretObject(%s)[%d]: %v", tc.entry, i, err)
				}
				vmRets[i] = uint32(rawRet)
				if vmRets[i] != gcRets[i] {
					testenv.RecordGoParity(t, false)
					t.Fatalf("gc != isa.VM return at vector[%d]: vm=%d, gc=%d", i, vmRets[i], gcRets[i])
				}
				vmOut := adapter.extractVMOut(vmCtx)
				if ok, diff := equalOutput(vmOut, gcOuts[i], tc.floats); !ok {
					testenv.RecordGoParity(t, false)
					t.Fatalf("gc != isa.VM output at vector[%d]: %s", i, diff)
				}
			}
			if tc.state != nil {
				vmSnap := snapshotVMMaps(vmMaps, tc.state.bind)
				if ok, diff := equalStateSnapshots(vmSnap, gcState); !ok {
					testenv.RecordGoParity(t, false)
					t.Fatalf("gc != isa.VM state: %s", diff)
				}
			}

			if !testenv.KernelEnabled() {
				testenv.RecordGoParity(t, true)
				return
			}
			if tc.kernelGate != nil {
				tc.kernelGate(t)
			}
			testenv.RecordKernelObject(t, elfBytes, tc.entry)
			col, err := testenv.LoadCollectionFromELF(t, tc.entry, elfBytes, ebpf.ProgramOptions{})
			testenv.RecordVerifierOutcome(t, err)
			if err != nil {
				var ve *ebpf.VerifierError
				if errors.As(err, &ve) {
					t.Fatalf("verifier rejected %s:\n%+v", tc.entry, ve)
				}
				t.Fatalf("LoadCollectionFromELF(%s): %v", tc.entry, err)
			}
			prog := col.Programs[tc.entry]
			if prog == nil {
				t.Fatalf("loaded collection missing program %q", tc.entry)
			}
			testenv.RecordVerifierStats(t, tc.entry, prog)
			for i, in := range inputs {
				kRet, kOut, err := adapter.runKernel(t, prog, in)
				testenv.RecordRunCall(t, err)
				if err != nil {
					t.Fatalf("kernel ProgramRun(%s)[%d]: %v", tc.entry, i, err)
				}
				if kRet != gcRets[i] || kRet != vmRets[i] {
					testenv.RecordGoParity(t, false)
					t.Fatalf("gc != isa.VM != kernel return at vector[%d]: kernel=%d, vm=%d, gc=%d", i, kRet, vmRets[i], gcRets[i])
				}
				if ok, diff := equalOutput(kOut, gcOuts[i], tc.floats); !ok {
					testenv.RecordGoParity(t, false)
					t.Fatalf("gc != kernel output at vector[%d]: %s", i, diff)
				}
			}
			if tc.state != nil {
				kSnap, err := snapshotKernelMaps(col, tc.state.bind)
				if err != nil {
					t.Fatalf("snapshotKernelMaps: %v", err)
				}
				if ok, diff := equalStateSnapshots(kSnap, gcState); !ok {
					testenv.RecordGoParity(t, false)
					t.Fatalf("gc != kernel state: %s", diff)
				}
			}
			testenv.RecordGoParity(t, true)
		})
	}
}

const minXDPPacketBytes = 14

func xdpVerdictABI(v ruraq.Verdict) uint32 {
	switch v {
	case ruraq.Aborted:
		return 0
	case ruraq.Drop:
		return 1
	case ruraq.Pass:
		return 2
	case ruraq.Tx:
		return 3
	case ruraq.Redirect:
		return 4
	default:
		return uint32(v)
	}
}

func TestABIFrames(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectSubprogramABI)
	t.Parallel()
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		input []uint32
		words int
	}{
		{entry: "ABIFrameTwelveArguments", fn: fixtures.ABIFrameTwelveArguments, words: 4},
		{entry: "ABIFrameMixedTuple", fn: fixtures.ABIFrameMixedTuple, words: 4},
		{entry: "ABIFrameZeroArguments", fn: fixtures.ABIFrameZeroArguments, words: 4},
		{entry: "ABIFrameOneArgument", fn: fixtures.ABIFrameOneArgument, input: []uint32{0, 0x12345678}},
		{entry: "ABIFrameTwoArguments", fn: fixtures.ABIFrameTwoArguments, input: []uint32{0, 0x12, 0x21}},
		{entry: "ABIFrameFourArguments", fn: fixtures.ABIFrameFourArguments, input: []uint32{0, 2, 3, 5, 7}},
		{entry: "ABIFrameFiveArguments", fn: fixtures.ABIFrameFiveArguments, input: []uint32{0, 1, 2, 3, 4, 5}},
		{entry: "ABIFrameSixArguments", fn: fixtures.ABIFrameSixArguments, input: []uint32{0, 1, 2, 3, 4, 5, 6}},
		{entry: "ABIFrameFiveResults", fn: fixtures.ABIFrameFiveResults, input: []uint32{0, 0, 0, 0, 0, 0, 0x12345678}, words: 12},
		{entry: "ABIFrameNestedCall", fn: fixtures.ABIFrameNestedCall, words: 6},
		{entry: "ABIFramePointerAlias", fn: fixtures.ABIFramePointerAlias, input: []uint32{0, 10}},
	}
	cases := make([]testCase, 0, len(tests))
	for _, tc := range tests {
		words := append([]uint32(nil), tc.input...)
		if len(words) < tc.words {
			words = append(words, make([]uint32, tc.words-len(words))...)
		}
		cases = append(cases, testCase{
			source: "testdata/calls.go",
			entry:  tc.entry,
			fn:     tc.fn,
			inputs: []any{testenv.XDPPacketWords(words...)},
		})
	}
	runCases(t, cases)
}

func TestABIMultipleResults(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMultipleReturns)
	t.Parallel()
	deferOutState := func() *parityState {
		return &parityState{
			reset: func() { fixtures.DeferOut = [1]uint32{} },
			bind:  map[string]any{"DeferOut": &fixtures.DeferOut},
		}
	}
	runCases(t, []testCase{
		{
			source: "testdata/calls.go",
			entry:  "MultiResultScalarForward",
			fn:     fixtures.MultiResultScalarForward,
			inputs: []any{testenv.XDPPacketWords(0, 0, 0x12345678)},
		},
		{
			source: "testdata/calls.go",
			entry:  "MultiResultAggregateLayout",
			fn:     fixtures.MultiResultAggregateLayout,
			inputs: []any{testenv.XDPPacketWords(0, 0, 0, 0, 0x12345678)},
		},
		{
			source: "testdata/calls.go",
			entry:  "MultiResultNamedReturns",
			fn:     fixtures.MultiResultNamedReturns,
			inputs: []any{testenv.XDPPacketWords(0, 0, 0x12345679)},
		},
		{
			source: "testdata/calls.go",
			entry:  "MultiResultBoundedString",
			fn:     fixtures.MultiResultBoundedString,
			inputs: []any{testenv.XDPPacketWords(0, 39)},
			state:  deferOutState(),
		},
		{
			name:   "deferred results are discarded after side effects",
			source: "testdata/calls.go",
			entry:  "MultiResultDeferredDiscard",
			fn:     fixtures.MultiResultDeferredDiscard,
			inputs: []any{testenv.XDPPacketWords(0, 0x89abcdef)},
			state:  deferOutState(),
		},
	})
}

func TestIntegersDivisionAndRemainder(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectIntegers)
	t.Parallel()
	entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		cases [][2]uint32
	}{
		{
			entry: "DivideUnsigned",
			fn:    fixtures.DivideUnsigned,
			cases: [][2]uint32{{0xffffffff, 3}, {17, 0}},
		},
		{
			entry: "RemainderUnsigned",
			fn:    fixtures.RemainderUnsigned,
			cases: [][2]uint32{{11, 3}, {17, 0}},
		},
		{
			entry: "DivideSigned",
			fn:    fixtures.DivideSigned,
			cases: [][2]uint32{{0xffffffef, 5}, {17, 0xfffffffb}, {17, 0}, {0x80000000, 0xffffffff}},
		},
		{
			entry: "RemainderSigned",
			fn:    fixtures.RemainderSigned,
			cases: [][2]uint32{{0xffffffef, 5}, {17, 0xfffffffb}, {17, 0}},
		},
	}
	rng := rand.New(rand.NewPCG(0x6469766d6f64, 0x32303236))
	cases := make([]testCase, 0, len(entries))
	for _, item := range entries {
		inputs := make([]any, 0, len(item.cases)+32)
		for _, pair := range item.cases {
			input := make([]byte, 8)
			binary.LittleEndian.PutUint32(input, pair[0])
			binary.LittleEndian.PutUint32(input[4:], pair[1])
			inputs = append(inputs, testenv.NetworkTestRunPacket(input))
		}
		for range 32 {
			input := make([]byte, 8)
			binary.LittleEndian.PutUint32(input, rng.Uint32())
			binary.LittleEndian.PutUint32(input[4:], rng.Uint32())
			inputs = append(inputs, testenv.NetworkTestRunPacket(input))
		}
		cases = append(cases, testCase{
			source: "testdata/numeric.go",
			entry:  item.entry,
			fn:     item.fn,
			inputs: inputs,
		})
	}
	runCases(t, cases)
}

func TestIntegersUnaryAndBitClear(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectIntegers)
	t.Parallel()
	tests := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		cases [][]uint32
	}{
		{
			entry: "UnaryIntegerOperators",
			fn:    fixtures.UnaryIntegerOperators,
			cases: [][]uint32{{0}, {1}, {0x7fffffff}, {0x80000000}, {0xffffffff}},
		},
		{
			entry: "BitClear32",
			fn:    fixtures.BitClear32,
			cases: [][]uint32{{0, 0xffffffff}, {0xaaaaaaaa, 0x55555555}},
		},
		{
			entry: "BitClear64",
			fn:    fixtures.BitClear64,
			cases: [][]uint32{{0x89abcdef, 0x01234567, 0xf0f0f0f0, 0x0ff00ff0}},
		},
	}
	rng := rand.New(rand.NewPCG(0x756e617279, 0x626974636c72))
	cases := make([]testCase, 0, len(tests))
	for _, tc := range tests {
		inputs := make([]any, 0, len(tc.cases)+16)
		for _, vec := range tc.cases {
			packet := make([]byte, len(vec)*4)
			for i, v := range vec {
				binary.LittleEndian.PutUint32(packet[i*4:], v)
			}
			inputs = append(inputs, testenv.NetworkTestRunPacket(packet))
		}
		nWords := len(tc.cases[0])
		for range 16 {
			packet := make([]byte, nWords*4)
			for i := range nWords {
				binary.LittleEndian.PutUint32(packet[i*4:], rng.Uint32())
			}
			inputs = append(inputs, testenv.NetworkTestRunPacket(packet))
		}
		cases = append(cases, testCase{
			source: "testdata/numeric.go",
			entry:  tc.entry,
			fn:     tc.fn,
			inputs: inputs,
		})
	}
	runCases(t, cases)
}

func TestIntegersBitwiseAndShortCircuit(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectIntegers)
	t.Parallel()
	entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
		cases [][]uint32
	}{
		{entry: "IntegerBitwiseMask", fn: fixtures.IntegerBitwiseMask, cases: [][]uint32{{0, 11, 13}}},
		{entry: "ShortCircuitAnd", fn: fixtures.ShortCircuitAnd, cases: [][]uint32{{0, 0, 0, 1}, {0, 0, 5, 1}, {0, 1, 5, 0}, {0, 2, 5, 1}}},
		{entry: "ShortCircuitOr", fn: fixtures.ShortCircuitOr, cases: [][]uint32{{0, 2, 5, 1}, {0, 0, 0, 1}, {0, 0, 5, 1}, {0, 1, 5, 0}}},
		{entry: "ShiftVariable", fn: fixtures.ShiftVariable, cases: [][]uint32{{0, 1, 0}, {0, 1, 31}, {0, 1, 32}}},
		{entry: "SignedShift", fn: fixtures.SignedShift, cases: [][]uint32{{0, 0x80000000, 1}, {0, 0x80000000, 32}, {0, 0x7fffffff, 31}}},
	}
	rng := rand.New(rand.NewPCG(0x7368696674, 0x626974776973))
	cases := make([]testCase, 0, len(entries))
	for _, item := range entries {
		inputs := make([]any, 0, len(item.cases)+32)
		for _, words := range item.cases {
			inputs = append(inputs, testenv.XDPPacketWords(words...))
		}
		if item.entry == "ShiftVariable" || item.entry == "SignedShift" {
			for range 32 {
				inputs = append(inputs, testenv.XDPPacketWords(0, rng.Uint32(), rng.Uint32()%65))
			}
		}
		cases = append(cases, testCase{
			source: "testdata/numeric.go",
			entry:  item.entry,
			fn:     item.fn,
			inputs: inputs,
		})
	}
	runCases(t, cases)
}

func TestLoweringScalarBoundariesAndPhi(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectIntegers)
	t.Parallel()
	runCases(t, []testCase{
		{
			source: "testdata/numeric.go",
			entry:  "ScalarBoundaries",
			fn:     fixtures.ScalarBoundaries,
			inputs: []any{
				testenv.XDPPacketWords(0, 0, 0, 0, 0),
				testenv.XDPPacketWords(0, 255, 127, 65535, 0x80000000),
				testenv.XDPPacketWords(0, 1, 127, 2, 0),
				testenv.XDPPacketWords(0, 1, 0, 65535, 0),
			},
		},
		{
			source: "testdata/control.go",
			entry:  "ParallelAssignmentCycle",
			fn:     fixtures.ParallelAssignmentCycle,
			inputs: []any{
				testenv.XDPPacketWords(0, 0),
				testenv.XDPPacketWords(0, 1),
				testenv.XDPPacketWords(0, 2),
				testenv.XDPPacketWords(0, 3),
			},
		},
	})
}

func TestLoweringStaticConstants(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectIntegers)
	t.Parallel()
	pkt := testenv.NetworkTestRunPacket([]byte{0xa5})
	runCases(t, []testCase{
		{source: "testdata/slices.go", entry: "StaticStringLength", fn: fixtures.StaticStringLength, inputs: []any{pkt}},
		{source: "testdata/slices.go", entry: "StaticStringComparison", fn: fixtures.StaticStringComparison, inputs: []any{pkt}},
		{source: "testdata/memory.go", entry: "StaticUnsafeLayout", fn: fixtures.StaticUnsafeLayout, inputs: []any{pkt}},
	})
}

func TestFloatComparison(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectFloat)
	t.Parallel()
	if testing.Short() {
		testenv.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	f32Pairs := [][2]uint32{
		{0x00000000, 0x80000000},
		{0x3f800000, 0x40000000},
		{0xbf800000, 0x00000000},
		{0xff800000, 0x7f800000},
		{0x00000001, 0x00000000},
		{0x7fc00001, 0x3f800000},
	}
	f32Inputs := make([]any, 0, len(f32Pairs))
	for _, p := range f32Pairs {
		pkt := make([]byte, 12)
		binary.NativeEndian.PutUint32(pkt[4:8], p[0])
		binary.NativeEndian.PutUint32(pkt[8:12], p[1])
		f32Inputs = append(f32Inputs, testenv.NetworkTestRunPacket(pkt))
	}
	f64Pairs := [][2]uint64{
		{0x0000000000000000, 0x8000000000000000},
		{0x3ff0000000000000, 0x4000000000000000},
		{0xbff0000000000000, 0x0000000000000000},
		{0xfff0000000000000, 0x7ff0000000000000},
		{0x0000000000000001, 0x0000000000000000},
		{0x7ff8000000000001, 0x3ff0000000000000},
	}
	f64Inputs := make([]any, 0, len(f64Pairs))
	for _, p := range f64Pairs {
		pkt := make([]byte, 24)
		binary.NativeEndian.PutUint64(pkt[8:16], p[0])
		binary.NativeEndian.PutUint64(pkt[16:24], p[1])
		f64Inputs = append(f64Inputs, testenv.NetworkTestRunPacket(pkt))
	}
	f32RTInputs := make([]any, 0, 2)
	for _, input := range []uint32{0x80000000, 0x7fc00001} {
		pkt := make([]byte, 8)
		binary.NativeEndian.PutUint32(pkt[4:8], input)
		f32RTInputs = append(f32RTInputs, testenv.NetworkTestRunPacket(pkt))
	}
	f64RTInputs := make([]any, 0, 2)
	for _, input := range []uint64{0x8000000000000000, 0x7ff8000000000001} {
		pkt := make([]byte, 16)
		binary.NativeEndian.PutUint64(pkt[8:16], input)
		f64RTInputs = append(f64RTInputs, testenv.NetworkTestRunPacket(pkt))
	}
	aggPkt := make([]byte, 32)
	binary.NativeEndian.PutUint32(aggPkt[16:20], 0x7fc00001)
	binary.NativeEndian.PutUint64(aggPkt[24:32], 0x8000000000000000)

	runCases(t, []testCase{
		{source: "testdata/numeric.go", entry: "Float32Equal", fn: fixtures.Float32Equal, inputs: f32Inputs},
		{source: "testdata/numeric.go", entry: "Float32NotEqual", fn: fixtures.Float32NotEqual, inputs: f32Inputs},
		{source: "testdata/numeric.go", entry: "Float32Less", fn: fixtures.Float32Less, inputs: f32Inputs},
		{source: "testdata/numeric.go", entry: "Float32LessEqual", fn: fixtures.Float32LessEqual, inputs: f32Inputs},
		{source: "testdata/numeric.go", entry: "Float32Greater", fn: fixtures.Float32Greater, inputs: f32Inputs},
		{source: "testdata/numeric.go", entry: "Float32GreaterEqual", fn: fixtures.Float32GreaterEqual, inputs: f32Inputs},
		{source: "testdata/numeric.go", entry: "Float64Equal", fn: fixtures.Float64Equal, inputs: f64Inputs},
		{source: "testdata/numeric.go", entry: "Float64NotEqual", fn: fixtures.Float64NotEqual, inputs: f64Inputs},
		{source: "testdata/numeric.go", entry: "Float64Less", fn: fixtures.Float64Less, inputs: f64Inputs},
		{source: "testdata/numeric.go", entry: "Float64LessEqual", fn: fixtures.Float64LessEqual, inputs: f64Inputs},
		{source: "testdata/numeric.go", entry: "Float64Greater", fn: fixtures.Float64Greater, inputs: f64Inputs},
		{source: "testdata/numeric.go", entry: "Float64GreaterEqual", fn: fixtures.Float64GreaterEqual, inputs: f64Inputs},
		{source: "testdata/numeric.go", entry: "Float32RoundTripBits", fn: fixtures.Float32RoundTripBits, inputs: f32RTInputs},
		{source: "testdata/numeric.go", entry: "Float64RoundTripBits", fn: fixtures.Float64RoundTripBits, inputs: f64RTInputs},
		{source: "testdata/numeric.go", entry: "FloatMultipleResults", fn: fixtures.FloatMultipleResults, inputs: []any{aggPkt}},
		{source: "testdata/numeric.go", entry: "FloatAggregateResult", fn: fixtures.FloatAggregateResult, inputs: []any{aggPkt}},
	})
}

func TestFloatNegation(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectFloat)
	t.Parallel()
	if testing.Short() {
		testenv.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	f32Vals := []uint32{
		0x00000000, 0x80000000, 0x3f800000, 0xbf800000,
		0x7f800000, 0xff800000, 0x00000001, 0x007fffff,
		0x7fc12345, 0x7f812345,
	}
	f32Inputs := make([]any, 0, len(f32Vals))
	for _, input := range f32Vals {
		pkt := make([]byte, 8)
		binary.NativeEndian.PutUint32(pkt[4:8], input)
		f32Inputs = append(f32Inputs, testenv.NetworkTestRunPacket(pkt))
	}
	f64Vals := []uint64{
		0x0000000000000000, 0x8000000000000000,
		0x3ff0000000000000, 0xbff0000000000000,
		0x7ff0000000000000, 0xfff0000000000000,
		0x0000000000000001, 0x000fffffffffffff,
		0x7ff8123456789abc, 0x7ff0123456789abc,
	}
	f64Inputs := make([]any, 0, len(f64Vals))
	for _, input := range f64Vals {
		pkt := make([]byte, 16)
		binary.NativeEndian.PutUint64(pkt[8:16], input)
		f64Inputs = append(f64Inputs, testenv.NetworkTestRunPacket(pkt))
	}
	runCases(t, []testCase{
		{
			source: "testdata/numeric.go",
			entry:  "Float32Negate",
			fn:     fixtures.Float32Negate,
			inputs: f32Inputs,
			floats: []floatSpan{{offset: 0, count: 1, bits: 32}},
		},
		{
			source: "testdata/numeric.go",
			entry:  "Float64Negate",
			fn:     fixtures.Float64Negate,
			inputs: f64Inputs,
			floats: []floatSpan{{offset: 0, count: 1, bits: 64}},
		},
	})
}

func TestFloatMinMax(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectFloat)
	t.Parallel()
	if testing.Short() {
		testenv.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	f32Pairs := [][2]uint32{
		{0x00000000, 0x80000000},
		{0x80000000, 0x3f800000},
		{0xbf800000, 0x80000000},
		{0x3fc00000, 0x3fc00000},
		{0xff800000, 0x7f800000},
		{0x00000001, 0x00000000},
		{0x7fc00001, 0x3f800000},
		{0x3f800000, 0x7fc00001},
		{0x7f800001, 0xff800001},
	}
	f32Inputs := make([]any, 0, len(f32Pairs))
	for _, p := range f32Pairs {
		pkt := make([]byte, 12)
		binary.NativeEndian.PutUint32(pkt[4:8], p[0])
		binary.NativeEndian.PutUint32(pkt[8:12], p[1])
		f32Inputs = append(f32Inputs, testenv.NetworkTestRunPacket(pkt))
	}
	f64Pairs := [][2]uint64{
		{0x0000000000000000, 0x8000000000000000},
		{0x8000000000000000, 0x3ff0000000000000},
		{0xbff0000000000000, 0x8000000000000000},
		{0x3ff8000000000000, 0x3ff8000000000000},
		{0xfff0000000000000, 0x7ff0000000000000},
		{0x0000000000000001, 0x0000000000000000},
		{0x7ff8000000000001, 0x3ff0000000000000},
		{0x3ff0000000000000, 0x7ff8000000000001},
		{0x7ff0000000000001, 0xfff0000000000001},
	}
	f64Inputs := make([]any, 0, len(f64Pairs))
	for _, p := range f64Pairs {
		pkt := make([]byte, 24)
		binary.NativeEndian.PutUint64(pkt[8:16], p[0])
		binary.NativeEndian.PutUint64(pkt[16:24], p[1])
		f64Inputs = append(f64Inputs, testenv.NetworkTestRunPacket(pkt))
	}
	runCases(t, []testCase{
		{source: "testdata/numeric.go", entry: "Float32Min", fn: fixtures.Float32Min, inputs: f32Inputs, floats: []floatSpan{{offset: 0, count: 1, bits: 32}}},
		{source: "testdata/numeric.go", entry: "Float32Max", fn: fixtures.Float32Max, inputs: f32Inputs, floats: []floatSpan{{offset: 0, count: 1, bits: 32}}},
		{source: "testdata/numeric.go", entry: "Float64Min", fn: fixtures.Float64Min, inputs: f64Inputs, floats: []floatSpan{{offset: 0, count: 1, bits: 64}}},
		{source: "testdata/numeric.go", entry: "Float64Max", fn: fixtures.Float64Max, inputs: f64Inputs, floats: []floatSpan{{offset: 0, count: 1, bits: 64}}},
	})
}

func TestFloatArithmetic(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectFloat)
	t.Parallel()
	if testing.Short() {
		testenv.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	rng := rand.New(rand.NewPCG(0x666c6f6174, 0x6172697468))
	f32Entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"Float32Add", fixtures.Float32Add},
		{"Float32Subtract", fixtures.Float32Subtract},
		{"Float32Multiply", fixtures.Float32Multiply},
		{"Float32Divide", fixtures.Float32Divide},
	}
	f32Inputs := internal.Float32ArithmeticInputs()
	cases := make([]testCase, 0, 8)
	for _, item := range f32Entries {
		inputs := make([]any, 0, len(f32Inputs)+32)
		for _, in := range f32Inputs {
			pkt := make([]byte, 16)
			binary.NativeEndian.PutUint32(pkt[4:8], uint32(in.Left))
			binary.NativeEndian.PutUint32(pkt[8:12], uint32(in.Right))
			inputs = append(inputs, testenv.NetworkTestRunPacket(pkt))
		}
		for range 32 {
			pkt := make([]byte, 16)
			binary.NativeEndian.PutUint32(pkt[4:8], rng.Uint32())
			binary.NativeEndian.PutUint32(pkt[8:12], rng.Uint32())
			inputs = append(inputs, testenv.NetworkTestRunPacket(pkt))
		}
		cases = append(cases, testCase{
			source: "testdata/numeric.go",
			entry:  item.entry,
			fn:     item.fn,
			inputs: inputs,
			floats: []floatSpan{{offset: 0, count: 1, bits: 32}},
		})
	}
	f64Entries := []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"Float64Add", fixtures.Float64Add},
		{"Float64Subtract", fixtures.Float64Subtract},
		{"Float64Multiply", fixtures.Float64Multiply},
		{"Float64Divide", fixtures.Float64Divide},
	}
	f64Inputs := internal.Float64ArithmeticInputs()
	for _, item := range f64Entries {
		inputs := make([]any, 0, len(f64Inputs)+32)
		for _, in := range f64Inputs {
			pkt := make([]byte, 24)
			binary.NativeEndian.PutUint64(pkt[8:16], in.Left)
			binary.NativeEndian.PutUint64(pkt[16:24], in.Right)
			inputs = append(inputs, testenv.NetworkTestRunPacket(pkt))
		}
		for range 32 {
			pkt := make([]byte, 24)
			binary.NativeEndian.PutUint64(pkt[8:16], rng.Uint64())
			binary.NativeEndian.PutUint64(pkt[16:24], rng.Uint64())
			inputs = append(inputs, testenv.NetworkTestRunPacket(pkt))
		}
		cases = append(cases, testCase{
			source: "testdata/numeric.go",
			entry:  item.entry,
			fn:     item.fn,
			inputs: inputs,
			floats: []floatSpan{{offset: 0, count: 1, bits: 64}},
		})
	}
	runCases(t, cases)
}

func TestComplexArithmetic(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectComplex)
	t.Parallel()
	if testing.Short() {
		testenv.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	rng := rand.New(rand.NewPCG(0x636f6d706c65, 0x786172697468))
	c64Entries := []struct {
		entry  string
		fn     func(*ruraq.XDP) ruraq.Verdict
		maxULP uint64
	}{
		{"Complex64Add", fixtures.Complex64Add, 0},
		{"Complex64Subtract", fixtures.Complex64Subtract, 0},
		{"Complex64Multiply", fixtures.Complex64Multiply, 1},
		{"Complex64Divide", fixtures.Complex64Divide, 0},
	}
	cases := make([]testCase, 0, 8)
	for _, item := range c64Entries {
		inVecs := internal.Complex64Inputs(item.entry == "Complex64Divide")
		inputs := make([]any, 0, len(inVecs)+16)
		for _, in := range inVecs {
			pkt := make([]byte, 24)
			binary.NativeEndian.PutUint32(pkt[8:12], in.LeftReal)
			binary.NativeEndian.PutUint32(pkt[12:16], in.LeftImag)
			binary.NativeEndian.PutUint32(pkt[16:20], in.RightReal)
			binary.NativeEndian.PutUint32(pkt[20:24], in.RightImag)
			inputs = append(inputs, testenv.NetworkTestRunPacket(pkt))
		}
		for range 16 {
			pkt := make([]byte, 24)
			binary.NativeEndian.PutUint32(pkt[8:12], rng.Uint32())
			binary.NativeEndian.PutUint32(pkt[12:16], rng.Uint32())
			binary.NativeEndian.PutUint32(pkt[16:20], rng.Uint32())
			binary.NativeEndian.PutUint32(pkt[20:24], rng.Uint32())
			inputs = append(inputs, testenv.NetworkTestRunPacket(pkt))
		}
		cases = append(cases, testCase{
			source: "testdata/numeric.go",
			entry:  item.entry,
			fn:     item.fn,
			inputs: inputs,
			floats: []floatSpan{{offset: 0, count: 2, bits: 32, maxULP: item.maxULP}},
		})
	}
	c128Entries := []struct {
		entry  string
		fn     func(*ruraq.XDP) ruraq.Verdict
		maxULP uint64
	}{
		{"Complex128Add", fixtures.Complex128Add, 0},
		{"Complex128Subtract", fixtures.Complex128Subtract, 0},
		{"Complex128Multiply", fixtures.Complex128Multiply, 1},
		{"Complex128Divide", fixtures.Complex128Divide, 0},
	}
	for _, item := range c128Entries {
		inVecs := internal.Complex128Inputs(item.entry == "Complex128Divide")
		inputs := make([]any, 0, len(inVecs)+16)
		for _, in := range inVecs {
			pkt := make([]byte, 40)
			binary.NativeEndian.PutUint64(pkt[8:16], in.LeftReal)
			binary.NativeEndian.PutUint64(pkt[16:24], in.LeftImag)
			binary.NativeEndian.PutUint64(pkt[24:32], in.RightReal)
			binary.NativeEndian.PutUint64(pkt[32:40], in.RightImag)
			inputs = append(inputs, testenv.NetworkTestRunPacket(pkt))
		}
		for range 16 {
			pkt := make([]byte, 40)
			binary.NativeEndian.PutUint64(pkt[8:16], rng.Uint64())
			binary.NativeEndian.PutUint64(pkt[16:24], rng.Uint64())
			binary.NativeEndian.PutUint64(pkt[24:32], rng.Uint64())
			binary.NativeEndian.PutUint64(pkt[32:40], rng.Uint64())
			inputs = append(inputs, testenv.NetworkTestRunPacket(pkt))
		}
		cases = append(cases, testCase{
			source: "testdata/numeric.go",
			entry:  item.entry,
			fn:     item.fn,
			inputs: inputs,
			floats: []floatSpan{{offset: 0, count: 2, bits: 64, maxULP: item.maxULP}},
		})
	}
	runCases(t, cases)
}

func TestComplexWidthConversions(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectComplex)
	t.Parallel()
	if testing.Short() {
		testenv.SkipDisabled(t, "skipping kernel integration test in -short mode")
	}
	c64Vals := [][2]uint32{
		{0, 0x80000000},
		{1, 2},
		{0x007fffff, 0x00800000},
		{0x3fc00000, 0xc0000000},
		{0x7f7fffff, 0xff800000},
		{0x7fc00001, 0xff800001},
	}
	c64Inputs := make([]any, 0, len(c64Vals))
	for _, in := range c64Vals {
		pkt := make([]byte, 24)
		binary.NativeEndian.PutUint32(pkt[16:20], in[0])
		binary.NativeEndian.PutUint32(pkt[20:24], in[1])
		c64Inputs = append(c64Inputs, testenv.NetworkTestRunPacket(pkt))
	}
	c128Vals := [][2]uint64{
		{0, 0x8000000000000000},
		{1, 0x000fffffffffffff},
		{0x36a0000000000000, 0x3690000000000000},
		{0x3ff0000010000000, 0x3ff0000030000000},
		{math.Float64bits(float64(math.MaxFloat32)), 0x7ff0000000000000},
		{0x47effffff0000000, 0xc7effffff0000000},
		{0x47f0000000000000, 0xc7f0000000000000},
		{math.Float64bits(math.Ldexp(1, 276)), math.Float64bits(-math.Ldexp(1, 276))},
		{0x513fffffe0000000, 0xd13fffffe0000000},
		{math.Float64bits(math.MaxFloat64), math.Float64bits(-math.MaxFloat64)},
		{0x7ff8000000000001, 0xfff0000000000001},
	}
	c128Inputs := make([]any, 0, len(c128Vals))
	for _, in := range c128Vals {
		pkt := make([]byte, 32)
		binary.NativeEndian.PutUint64(pkt[16:24], in[0])
		binary.NativeEndian.PutUint64(pkt[24:32], in[1])
		c128Inputs = append(c128Inputs, testenv.NetworkTestRunPacket(pkt))
	}
	runCases(t, []testCase{
		{
			source: "testdata/numeric.go",
			entry:  "Complex64To128",
			fn:     fixtures.Complex64To128,
			inputs: c64Inputs,
			floats: []floatSpan{{offset: 0, count: 2, bits: 64}},
		},
		{
			source: "testdata/numeric.go",
			entry:  "Complex128To64",
			fn:     fixtures.Complex128To64,
			inputs: c128Inputs,
			floats: []floatSpan{{offset: 0, count: 2, bits: 32}},
		},
	})
}

func TestCallsMethodExpressions(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectCalls)
	t.Parallel()
	runCases(t, []testCase{
		{
			source: "testdata/calls.go",
			entry:  "MethodExpressionValueReceiver",
			fn:     fixtures.MethodExpressionValueReceiver,
			inputs: []any{testenv.XDPPacketWords(0, 7, 11)},
		},
		{
			source: "testdata/calls.go",
			entry:  "MethodExpressionPointerReceiver",
			fn:     fixtures.MethodExpressionPointerReceiver,
			inputs: []any{testenv.XDPPacketWords(0, 5)},
		},
		{
			source: "testdata/calls.go",
			entry:  "MethodExpressionFiniteTargetSet",
			fn:     fixtures.MethodExpressionFiniteTargetSet,
			inputs: []any{
				testenv.XDPPacketWords(0, 20, 5),
				testenv.XDPPacketWords(1, 20, 5),
			},
		},
	})
}

func TestCallsFunctionValueDispatch(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectCalls)
	t.Parallel()
	runCases(t, []testCase{
		{
			source: "testdata/calls.go",
			entry:  "IndirectFunctionStaticValue",
			fn:     fixtures.IndirectFunctionStaticValue,
			inputs: []any{testenv.XDPPacketWords(0, 41)},
		},
		{
			source: "testdata/calls.go",
			entry:  "IndirectFunctionClosedPhi",
			fn:     fixtures.IndirectFunctionClosedPhi,
			inputs: []any{
				testenv.XDPPacketWords(0, 7, 0),
				testenv.XDPPacketWords(0, 7, 1),
			},
		},
	})
}

func TestCallsMethodValues(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectCalls)
	t.Parallel()
	runCases(t, []testCase{
		{
			source: "testdata/calls.go",
			entry:  "MethodValueSavedValueReceiver",
			fn:     fixtures.MethodValueSavedValueReceiver,
			inputs: []any{testenv.XDPPacketWords(0, 7, 11)},
		},
		{
			source: "testdata/calls.go",
			entry:  "MethodValueSavedPointerReceiver",
			fn:     fixtures.MethodValueSavedPointerReceiver,
			inputs: []any{testenv.XDPPacketWords(0, 5)},
		},
	})
}

func TestCallsClosureCapture(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectCalls)
	t.Parallel()
	pkt5 := testenv.NetworkTestRunPacket([]byte{5})
	runCases(t, []testCase{
		{source: "testdata/calls.go", entry: "ClosureCapture", fn: fixtures.ClosureCapture, inputs: []any{pkt5}},
		{source: "testdata/calls.go", entry: "ClosureCaptureAfterMutation", fn: fixtures.ClosureCaptureAfterMutation, inputs: []any{pkt5}},
		{source: "testdata/calls.go", entry: "ClosurePassedToFunctionParameter", fn: fixtures.ClosurePassedToFunctionParameter, inputs: []any{pkt5}},
		{source: "testdata/calls.go", entry: "ClosureMutatesCapture", fn: fixtures.ClosureMutatesCapture, inputs: []any{pkt5}},
		{source: "testdata/calls.go", entry: "ClosureSharedCapture", fn: fixtures.ClosureSharedCapture, inputs: []any{pkt5}},
		{source: "testdata/calls.go", entry: "ClosureMutatesStruct", fn: fixtures.ClosureMutatesStruct, inputs: []any{testenv.XDPPacketWords(0, 1, 2, 3, 1)}},
		{source: "testdata/calls.go", entry: "ClosureSharedStruct", fn: fixtures.ClosureSharedStruct, inputs: []any{pkt5}},
		{
			source: "testdata/calls.go",
			entry:  "ClosureMutatesArray",
			fn:     fixtures.ClosureMutatesArray,
			inputs: []any{
				testenv.XDPPacketWords(0, 2, 3, 4, 0, 2),
				testenv.XDPPacketWords(0, 2, 3, 4, 3, 2),
			},
		},
	})
}

func TestCallsInterfaceDispatch(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectInterface)
	t.Parallel()
	inputs := []any{
		testenv.NetworkTestRunPacket([]byte{0, 0}),
		testenv.NetworkTestRunPacket([]byte{1, 1}),
		testenv.NetworkTestRunPacket([]byte{127, 127}),
		testenv.NetworkTestRunPacket([]byte{255, 255}),
	}
	runCases(t, []testCase{
		{source: "testdata/calls.go", entry: "StaticInterfaceCall", fn: fixtures.StaticInterfaceCall, inputs: inputs},
		{source: "testdata/calls.go", entry: "StaticInterfaceCallAfterMutation", fn: fixtures.StaticInterfaceCallAfterMutation, inputs: inputs},
		{source: "testdata/calls.go", entry: "StaticInterfacePhiCall", fn: fixtures.StaticInterfacePhiCall, inputs: inputs},
		{source: "testdata/calls.go", entry: "DynamicInterfaceTarget", fn: fixtures.DynamicInterfaceTarget, inputs: inputs},
		{source: "testdata/calls.go", entry: "StaticPointerInterfaceCall", fn: fixtures.StaticPointerInterfaceCall, inputs: inputs},
	})
}

func TestCallsTypeAssertionsAndSwitches(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectInterface)
	t.Parallel()
	runCases(t, []testCase{
		{
			source: "testdata/calls.go",
			entry:  "TypeAssertKnownSuccess",
			fn:     fixtures.TypeAssertKnownSuccess,
			inputs: []any{
				testenv.NetworkTestRunPacket([]byte{19}),
				testenv.NetworkTestRunPacket([]byte{255}),
			},
		},
		{
			source: "testdata/calls.go",
			entry:  "TypeAssertKnownFailureCommaOK",
			fn:     fixtures.TypeAssertKnownFailureCommaOK,
			inputs: []any{testenv.NetworkTestRunPacket([]byte{19})},
		},
		{
			source: "testdata/calls.go",
			entry:  "TypeAssertClosedWorldPhi",
			fn:     fixtures.TypeAssertClosedWorldPhi,
			inputs: []any{
				testenv.NetworkTestRunPacket([]byte{0, 19}),
				testenv.NetworkTestRunPacket([]byte{1, 19}),
			},
		},
		{
			source: "testdata/calls.go",
			entry:  "TypeSwitchClosedScalarSet",
			fn:     fixtures.TypeSwitchClosedScalarSet,
			inputs: []any{
				testenv.NetworkTestRunPacket([]byte{0, 19}),
				testenv.NetworkTestRunPacket([]byte{1, 19}),
				testenv.NetworkTestRunPacket([]byte{2, 19}),
			},
		},
		{
			source: "testdata/calls.go",
			entry:  "TypeSwitchGroupedScalarCases",
			fn:     fixtures.TypeSwitchGroupedScalarCases,
			inputs: []any{
				testenv.NetworkTestRunPacket([]byte{0, 19}),
				testenv.NetworkTestRunPacket([]byte{1, 19}),
				testenv.NetworkTestRunPacket([]byte{2, 19}),
			},
		},
	})
}

func TestCallsVariadic(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectVariadic)
	t.Parallel()
	w4 := testenv.XDPPacketWords(make([]uint32, 4)...)
	w6 := testenv.XDPPacketWords(make([]uint32, 6)...)
	runCases(t, []testCase{
		{source: "testdata/calls.go", entry: "VariadicZeroArguments", fn: fixtures.VariadicZeroArguments, inputs: []any{w4}},
		{source: "testdata/calls.go", entry: "VariadicZeroArgumentsIsNil", fn: fixtures.VariadicZeroArgumentsIsNil, inputs: []any{w4}},
		{source: "testdata/calls.go", entry: "VariadicPackedArguments", fn: fixtures.VariadicPackedArguments, inputs: []any{w4}},
		{source: "testdata/calls.go", entry: "VariadicPackedValues", fn: fixtures.VariadicPackedValues, inputs: []any{w4}},
		{source: "testdata/calls.go", entry: "VariadicSliceSpread", fn: fixtures.VariadicSliceSpread, inputs: []any{w4}},
		{source: "testdata/calls.go", entry: "VariadicSliceSpreadPreservesBacking", fn: fixtures.VariadicSliceSpreadPreservesBacking, inputs: []any{w6}},
		{source: "testdata/calls.go", entry: "VariadicEmptyNonNilSpread", fn: fixtures.VariadicEmptyNonNilSpread, inputs: []any{w4}},
		{source: "testdata/calls.go", entry: "VariadicPrefixAndSpread", fn: fixtures.VariadicPrefixAndSpread, inputs: []any{w4}},
		{source: "testdata/calls.go", entry: "VariadicArgumentsEvaluatedLeftToRight", fn: fixtures.VariadicArgumentsEvaluatedLeftToRight, inputs: []any{w4}},
		{source: "testdata/calls.go", entry: "VariadicNamedElementType", fn: fixtures.VariadicNamedElementType, inputs: []any{w4}},
	})
}

func TestGenericsMethods(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectGenerics)
	t.Parallel()
	runCases(t, []testCase{
		{source: "testdata/structs.go", entry: "GenericMethod", fn: fixtures.GenericMethod, inputs: []any{testenv.XDPPacketWords(5, 0)}},
		{source: "testdata/structs.go", entry: "GenericMethodDistinctTypeArgs", fn: fixtures.GenericMethodDistinctTypeArgs, inputs: []any{testenv.XDPPacketWords(5, 6, 0)}},
	})
}

func TestGenericsFunctionAssignment(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectGenerics)
	t.Parallel()
	runCases(t, []testCase{{
		source: "testdata/structs.go",
		entry:  "GenericFunctionAssignment",
		fn:     fixtures.GenericFunctionAssignment,
		inputs: []any{testenv.XDPPacketWords(0x12345678, 0)},
	}})
}

func TestGenericsAliases(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectGenerics)
	t.Parallel()
	runCases(t, []testCase{{
		source: "testdata/structs.go",
		entry:  "GenericAlias",
		fn:     fixtures.GenericAlias,
		inputs: []any{testenv.XDPPacketWords(77, 0)},
	}})
}

func TestControlFlowRangeAndValueSemantics(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectControlFlow)
	t.Parallel()
	pkt0 := testenv.NetworkTestRunPacket([]byte{0})
	runCases(t, []testCase{
		{source: "testdata/control.go", entry: "RangeArray", fn: fixtures.RangeArray, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "RangeArrayValueCopies", fn: fixtures.RangeArrayValueCopies, inputs: []any{testenv.XDPPacketWords(0, 1, 2, 3, 99)}},
		{source: "testdata/control.go", entry: "RangeArrayIndexOnlyExpressionEvaluatedOnce", fn: fixtures.RangeArrayIndexOnlyExpressionEvaluatedOnce, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "RangeArrayIndexOnlyConstantLengthSkipsExpression", fn: fixtures.RangeArrayIndexOnlyConstantLengthSkipsExpression, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "RangeArrayExpressionEvaluatedOnce", fn: fixtures.RangeArrayExpressionEvaluatedOnce, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "RangePointerArray", fn: fixtures.RangePointerArray, inputs: []any{testenv.XDPPacketWords(0, 1, 2, 3, 9)}},
		{source: "testdata/control.go", entry: "RangeIntegerMax", fn: fixtures.RangeIntegerMax, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "RangeIntegerTooLarge", fn: fixtures.RangeIntegerTooLarge, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "RangeFuncSum", fn: fixtures.RangeFuncSum, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "RangeFuncTwoValues", fn: fixtures.RangeFuncTwoValues, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "RangeFuncContinue", fn: fixtures.RangeFuncContinue, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "RangeFuncBreak", fn: fixtures.RangeFuncBreak, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "RangeFuncLabeledExit", fn: fixtures.RangeFuncLabeledExit, inputs: []any{pkt0}},
		{name: "range return exits the enclosing function", source: "testdata/control.go", entry: "RangeFuncReturn", fn: fixtures.RangeFuncReturn, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "SteppedAscendingLoop", fn: fixtures.SteppedAscendingLoop, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "SteppedDescendingLoop", fn: fixtures.SteppedDescendingLoop, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "SteppedInclusiveDescendingLoop", fn: fixtures.SteppedInclusiveDescendingLoop, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "ReversedConditionLoop", fn: fixtures.ReversedConditionLoop, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "ExactUnequalStrideLoop", fn: fixtures.ExactUnequalStrideLoop, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "BreakControlledAscendingLoop", fn: fixtures.BreakControlledAscendingLoop, inputs: []any{pkt0}},
		{source: "testdata/control.go", entry: "BreakControlledDescendingLoop", fn: fixtures.BreakControlledDescendingLoop, inputs: []any{pkt0}},
		{
			source: "testdata/control.go",
			entry:  "DescendingLoopWithRuntimeThreshold",
			fn:     fixtures.DescendingLoopWithRuntimeThreshold,
			inputs: []any{
				testenv.XDPPacketWords(15),
				testenv.XDPPacketWords(12),
				testenv.XDPPacketWords(0),
				testenv.XDPPacketWords(255),
			},
		},
		{source: "testdata/structs.go", entry: "StructCopy", fn: fixtures.StructCopy, inputs: []any{testenv.XDPPacketWords(0, 5, 9, 2)}},
		{source: "testdata/structs.go", entry: "StructArgument", fn: fixtures.StructArgument, inputs: []any{testenv.XDPPacketWords(0, 5, 9, 7)}},
		{source: "testdata/structs.go", entry: "StructResult", fn: fixtures.StructResult, inputs: []any{testenv.XDPPacketWords(0, 5, 9)}},
		{source: "testdata/slices.go", entry: "ArrayCopy", fn: fixtures.ArrayCopy, inputs: []any{testenv.XDPPacketWords(0, 5, 9, 2)}},
		{source: "testdata/slices.go", entry: "ArrayArgument", fn: fixtures.ArrayArgument, inputs: []any{testenv.XDPPacketWords(0, 5, 9, 7)}},
		{source: "testdata/slices.go", entry: "ArrayResult", fn: fixtures.ArrayResult, inputs: []any{testenv.XDPPacketWords(0, 5, 9)}},
		{source: "testdata/slices.go", entry: "ArrayStructValueIndex", fn: fixtures.ArrayStructValueIndex, inputs: []any{testenv.XDPPacketWords(0, 1, 10, 3, 20, 9)}},
		{
			source: "testdata/slices.go",
			entry:  "GuardedSignedIndex",
			fn:     fixtures.GuardedSignedIndex,
			inputs: []any{
				testenv.XDPPacketWords(0, 1),
				testenv.XDPPacketWords(0, 0xffffffff),
				testenv.XDPPacketWords(0, 0),
				testenv.XDPPacketWords(0, 2),
			},
		},
		{
			source: "testdata/slices.go",
			entry:  "GuardedOrIndex",
			fn:     fixtures.GuardedOrIndex,
			inputs: []any{
				testenv.XDPPacketWords(0, 0xffffffff),
				testenv.XDPPacketWords(0, 0),
				testenv.XDPPacketWords(0, 2),
			},
		},
		{
			source: "testdata/slices.go",
			entry:  "GuardedUnsignedIndex",
			fn:     fixtures.GuardedUnsignedIndex,
			inputs: []any{
				testenv.XDPPacketWords(0, 2),
				testenv.XDPPacketWords(0, 0),
				testenv.XDPPacketWords(0, 1),
				testenv.XDPPacketWords(0, 0xffffffff),
			},
		},
		{
			source: "testdata/slices.go",
			entry:  "JoinedIndex",
			fn:     fixtures.JoinedIndex,
			inputs: []any{
				testenv.XDPPacketWords(0, 9),
				testenv.XDPPacketWords(0, 0),
			},
		},
		{source: "testdata/slices.go", entry: "BoundedLoopIndex", fn: fixtures.BoundedLoopIndex, inputs: []any{testenv.XDPPacketWords(0, 1, 2, 3, 4)}},
		{
			source: "testdata/slices.go",
			entry:  "GuardedStructArrayIndex",
			fn:     fixtures.GuardedStructArrayIndex,
			inputs: []any{
				testenv.XDPPacketWords(0, 3, 4, 1),
				testenv.XDPPacketWords(0, 3, 4, 0),
				testenv.XDPPacketWords(0, 3, 4, 2),
			},
		},
		{
			source: "testdata/slices.go",
			entry:  "DynamicArrayIndex",
			fn:     fixtures.DynamicArrayIndex,
			inputs: []any{
				testenv.XDPPacketWords(0, 1, 3, 4),
				testenv.XDPPacketWords(0, 2, 3, 4),
				testenv.XDPPacketWords(0, 3, 3, 4),
			},
		},
		{source: "testdata/calls.go", entry: "MethodValue", fn: fixtures.MethodValue, inputs: []any{testenv.XDPPacketWords(0, 7, 11)}},
		{source: "testdata/calls.go", entry: "StructMethodValue", fn: fixtures.StructMethodValue, inputs: []any{testenv.XDPPacketWords(0, 5, 9)}},
		{source: "testdata/calls.go", entry: "PointerMethod", fn: fixtures.PointerMethod, inputs: []any{testenv.XDPPacketWords(0, 5)}},
		{source: "testdata/calls.go", entry: "PointerStructMethod", fn: fixtures.PointerStructMethod, inputs: []any{testenv.XDPPacketWords(0, 5, 9)}},
		{source: "testdata/structs.go", entry: "GenericMaxSigned", fn: fixtures.GenericMaxSigned, inputs: []any{testenv.XDPPacketWords(0, 0xfffffff9, 4)}},
		{source: "testdata/structs.go", entry: "GenericMaxUnsigned", fn: fixtures.GenericMaxUnsigned, inputs: []any{testenv.XDPPacketWords(0, 1, 0xffffffff)}},
	})
}

func TestControlFlowLoopsAndBranches(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectControlFlow)
	t.Parallel()
	runCases(t, []testCase{
		{
			source: "testdata/control.go",
			entry:  "LoopControl",
			fn:     fixtures.LoopControl,
			inputs: []any{
				testenv.NetworkTestRunPacket([]byte{0, 4}),
				testenv.NetworkTestRunPacket([]byte{4, 1}),
				testenv.NetworkTestRunPacket([]byte{8, 3}),
				testenv.NetworkTestRunPacket([]byte{5, 3}),
				testenv.NetworkTestRunPacket([]byte{255, 7}),
			},
		},
		{
			source: "testdata/control.go",
			entry:  "LoopCarriedSwap",
			fn:     fixtures.LoopCarriedSwap,
			inputs: []any{testenv.NetworkTestRunPacket(make([]byte, 64))},
		},
		{
			source: "testdata/control.go",
			entry:  "LabeledLoop",
			fn:     fixtures.LabeledLoop,
			inputs: []any{
				testenv.NetworkTestRunPacket([]byte{1, 2}),
				testenv.NetworkTestRunPacket([]byte{0, 0}),
				testenv.NetworkTestRunPacket([]byte{255, 255}),
			},
		},
		{
			source: "testdata/control.go",
			entry:  "LabeledContinue",
			fn:     fixtures.LabeledContinue,
			inputs: []any{
				testenv.NetworkTestRunPacket([]byte{1, 2}),
				testenv.NetworkTestRunPacket([]byte{0, 0}),
				testenv.NetworkTestRunPacket([]byte{255, 255}),
			},
		},
		{
			source: "testdata/control.go",
			entry:  "NestedLoops",
			fn:     fixtures.NestedLoops,
			inputs: []any{testenv.NetworkTestRunPacket([]byte{0})},
		},
		{
			source: "testdata/control.go",
			entry:  "DynamicBoundedLoop",
			fn:     fixtures.DynamicBoundedLoop,
			inputs: []any{
				testenv.NetworkTestRunPacket([]byte{0}),
				testenv.NetworkTestRunPacket([]byte{15}),
				testenv.NetworkTestRunPacket([]byte{2}),
				testenv.NetworkTestRunPacket([]byte{16}),
				testenv.NetworkTestRunPacket([]byte{17}),
				testenv.NetworkTestRunPacket([]byte{255}),
			},
		},
		{
			source: "testdata/control.go",
			entry:  "SignedNonzeroStartLoop",
			fn:     fixtures.SignedNonzeroStartLoop,
			inputs: []any{testenv.NetworkTestRunPacket([]byte{0})},
		},
		{
			source: "testdata/control.go",
			entry:  "DynamicIntegerRange",
			fn:     fixtures.DynamicIntegerRange,
			inputs: []any{
				testenv.NetworkTestRunPacket([]byte{0}),
				testenv.NetworkTestRunPacket([]byte{15}),
				testenv.NetworkTestRunPacket([]byte{2}),
				testenv.NetworkTestRunPacket([]byte{16}),
				testenv.NetworkTestRunPacket([]byte{17}),
				testenv.NetworkTestRunPacket([]byte{255}),
			},
		},
		{
			source: "testdata/control.go",
			entry:  "FallthroughSwitch",
			fn:     fixtures.FallthroughSwitch,
			inputs: []any{
				testenv.NetworkTestRunPacket([]byte{1}),
				testenv.NetworkTestRunPacket([]byte{2}),
			},
		},
	})
}

func TestStringsOperations(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStrings)
	t.Parallel()
	w4 := testenv.XDPPacketWords(make([]uint32, 4)...)
	runCases(t, []testCase{
		{name: "literal byte length", source: "testdata/slices.go", entry: "StringLiteralLength", fn: fixtures.StringLiteralLength, inputs: []any{w4}},
		{name: "byte to string copies backing", source: "testdata/slices.go", entry: "StringBytesConversionCopies", fn: fixtures.StringBytesConversionCopies, inputs: []any{w4}},
		{name: "invalid UTF-8 advances by one byte", source: "testdata/slices.go", entry: "StringRangeInvalidUTF8", fn: fixtures.StringRangeInvalidUTF8, inputs: []any{w4}},
		{name: "concatenation and equality", source: "testdata/slices.go", entry: "StringConcatAndCompare", fn: fixtures.StringConcatAndCompare, inputs: []any{w4}},
		{name: "byte index and substring", source: "testdata/slices.go", entry: "StringIndexAndSlice", fn: fixtures.StringIndexAndSlice, inputs: []any{w4}},
		{name: "range uses UTF-8 byte offsets", source: "testdata/slices.go", entry: "StringRangeUTF8Widths", fn: fixtures.StringRangeUTF8Widths, inputs: []any{w4}},
		{name: "rune conversion emits UTF-8", source: "testdata/slices.go", entry: "StringRuneToUTF8", fn: fixtures.StringRuneToUTF8, inputs: []any{w4}},
		{name: "invalid rune uses replacement character", source: "testdata/slices.go", entry: "StringInvalidRuneReplacement", fn: fixtures.StringInvalidRuneReplacement, inputs: []any{w4}},
		{name: "string to bytes is mutable and independent", source: "testdata/slices.go", entry: "StringToBytesCopies", fn: fixtures.StringToBytesCopies, inputs: []any{w4}},
		{name: "copy from string preserves remaining bytes", source: "testdata/slices.go", entry: "StringCopyFromString", fn: fixtures.StringCopyFromString, inputs: []any{w4}},
		{name: "copy from string truncates to destination", source: "testdata/slices.go", entry: "StringCopyTruncatesToDestination", fn: fixtures.StringCopyTruncatesToDestination, inputs: []any{w4}},
		{name: "min and max compare unsigned bytes", source: "testdata/slices.go", entry: "StringLexicographicMinMax", fn: fixtures.StringLexicographicMinMax, inputs: []any{w4}},
		{
			name:   "parameter and phi call path",
			source: "testdata/slices.go",
			entry:  "StringCallAndPhi",
			fn:     fixtures.StringCallAndPhi,
			inputs: []any{
				testenv.XDPPacketWords(0, 0),
				testenv.XDPPacketWords(0, 1),
			},
		},
		{name: "32-byte backing boundary", source: "testdata/slices.go", entry: "StringBoundary32", fn: fixtures.StringBoundary32, inputs: []any{w4}},
		{name: "64-byte backing boundaries", source: "testdata/slices.go", entry: "StringBoundary64", fn: fixtures.StringBoundary64, inputs: []any{w4}},
		{name: "128-byte backing boundaries", source: "testdata/slices.go", entry: "StringBoundary128", fn: fixtures.StringBoundary128, inputs: []any{w4}},
		{name: "bytes 0 through 63", source: "testdata/slices.go", entry: "StringByteSpectrum0", fn: fixtures.StringByteSpectrum0, inputs: []any{w4}},
		{name: "bytes 64 through 127", source: "testdata/slices.go", entry: "StringByteSpectrum1", fn: fixtures.StringByteSpectrum1, inputs: []any{w4}},
		{name: "bytes 128 through 191", source: "testdata/slices.go", entry: "StringByteSpectrum2", fn: fixtures.StringByteSpectrum2, inputs: []any{w4}},
		{name: "bytes 192 through 255", source: "testdata/slices.go", entry: "StringByteSpectrum3", fn: fixtures.StringByteSpectrum3, inputs: []any{w4}},
	})
}

func TestStdlibBinaryEndian(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStdlibBinary)
	t.Parallel()
	readInputs := make([]any, 0, 6)
	for mode := range uint32(6) {
		pkt := make([]byte, 24)
		binary.LittleEndian.PutUint32(pkt, mode)
		readInputs = append(readInputs, pkt)
	}
	writeInputs := make([]any, 0, 6)
	for mode := range uint32(6) {
		pkt := make([]byte, 24)
		binary.LittleEndian.PutUint64(pkt, 0x0123456789abcdef)
		binary.LittleEndian.PutUint32(pkt[8:], mode)
		writeInputs = append(writeInputs, pkt)
	}
	runCases(t, []testCase{
		{source: "testdata/stdlib.go", entry: "StdlibBinaryRead", fn: fixtures.StdlibBinaryRead, inputs: readInputs},
		{source: "testdata/stdlib.go", entry: "StdlibBinaryWrite", fn: fixtures.StdlibBinaryWrite, inputs: writeInputs},
	})
}

func TestStdlibByteSliceComparison(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStdlibBytes)
	t.Parallel()
	modePkt := func(mode uint32) []byte {
		pkt := make([]byte, 14)
		binary.LittleEndian.PutUint32(pkt, mode)
		return pkt
	}
	runCases(t, []testCase{
		{
			source: "testdata/stdlib.go",
			entry:  "StdlibBytesEqual",
			fn:     fixtures.StdlibBytesEqual,
			inputs: []any{modePkt(0), modePkt(1)},
		},
		{
			source: "testdata/stdlib.go",
			entry:  "StdlibBytesCompare",
			fn:     fixtures.StdlibBytesCompare,
			inputs: []any{modePkt(0), modePkt(1), modePkt(2), modePkt(3), modePkt(4)},
		},
		{
			source: "testdata/stdlib.go",
			entry:  "StdlibBytesNilEmpty",
			fn:     fixtures.StdlibBytesNilEmpty,
			inputs: []any{modePkt(0)},
		},
	})
}

func TestStdlibMathBits(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStdlibMathBits)
	t.Parallel()
	rotPkt := func(v uint8, k int32) []byte {
		p := make([]byte, 14)
		p[0] = v
		binary.LittleEndian.PutUint32(p[4:], uint32(k))
		return p
	}
	runCases(t, []testCase{
		{
			source: "testdata/stdlib.go",
			entry:  "StdlibBitsLeadingZeros32",
			fn:     fixtures.StdlibBitsLeadingZeros32,
			inputs: []any{
				testenv.XDPPacketWords(0x00102000),
				testenv.XDPPacketWords(0),
				testenv.XDPPacketWords(0x80000000),
			},
		},
		{
			source: "testdata/stdlib.go",
			entry:  "StdlibBitsTrailingZeros64",
			fn:     fixtures.StdlibBitsTrailingZeros64,
			inputs: []any{
				testenv.XDPPacketWords(0x00102000, 0),
				testenv.XDPPacketWords(0, 0),
				testenv.XDPPacketWords(1, 0),
			},
		},
		{
			source: "testdata/stdlib.go",
			entry:  "StdlibBitsLen16",
			fn:     fixtures.StdlibBitsLen16,
			inputs: []any{
				testenv.XDPPacketWords(0x0401),
				testenv.XDPPacketWords(0),
				testenv.XDPPacketWords(0xffff),
			},
		},
		{
			source: "testdata/stdlib.go",
			entry:  "StdlibBitsOnesCount32",
			fn:     fixtures.StdlibBitsOnesCount32,
			inputs: []any{
				testenv.XDPPacketWords(0xf0f00f0f),
				testenv.XDPPacketWords(0),
				testenv.XDPPacketWords(0xffffffff),
			},
		},
		{
			source: "testdata/stdlib.go",
			entry:  "StdlibBitsRotateLeft8",
			fn:     fixtures.StdlibBitsRotateLeft8,
			inputs: []any{
				rotPkt(0x96, -3),
				rotPkt(0x96, 3),
				rotPkt(0x96, 8),
				rotPkt(0x96, 11),
			},
		},
		{
			source: "testdata/stdlib.go",
			entry:  "StdlibBitsReverse16",
			fn:     fixtures.StdlibBitsReverse16,
			inputs: []any{
				testenv.XDPPacketWords(0x1234),
				testenv.XDPPacketWords(0),
				testenv.XDPPacketWords(1),
			},
		},
		{
			source: "testdata/stdlib.go",
			entry:  "StdlibBitsReverseBytes32",
			fn:     fixtures.StdlibBitsReverseBytes32,
			inputs: []any{
				testenv.XDPPacketWords(0x12345678),
				testenv.XDPPacketWords(0),
			},
		},
	})
}

func TestMemoryUnsafeSlices(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	u32Pkt := func(v uint32) []byte {
		pkt := make([]byte, 14)
		binary.LittleEndian.PutUint32(pkt, v)
		return pkt
	}
	runCases(t, []testCase{
		{source: "testdata/memory.go", entry: "UnsafeSliceDataOffset", fn: fixtures.UnsafeSliceDataOffset, inputs: []any{u32Pkt(9)}},
		{source: "testdata/memory.go", entry: "UnsafeSliceDataZeroLengthWithCapacity", fn: fixtures.UnsafeSliceDataZeroLengthWithCapacity, inputs: []any{u32Pkt(0)}},
		{source: "testdata/memory.go", entry: "UnsafeSliceDataMakeZeroLengthWithCapacity", fn: fixtures.UnsafeSliceDataMakeZeroLengthWithCapacity, inputs: []any{u32Pkt(12)}},
		{source: "testdata/memory.go", entry: "UnsafeSliceDataNil", fn: fixtures.UnsafeSliceDataNil, inputs: []any{u32Pkt(0)}},
		{source: "testdata/memory.go", entry: "UnsafeAddPositiveOffset", fn: fixtures.UnsafeAddPositiveOffset, inputs: []any{u32Pkt(9)}},
		{source: "testdata/memory.go", entry: "UnsafeAddNegativeOffset", fn: fixtures.UnsafeAddNegativeOffset, inputs: []any{u32Pkt(9)}},
		{source: "testdata/memory.go", entry: "UnsafeSliceLocalPrefix", fn: fixtures.UnsafeSliceLocalPrefix, inputs: []any{u32Pkt(9)}},
		{source: "testdata/memory.go", entry: "UnsafeSliceNilZero", fn: fixtures.UnsafeSliceNilZero, inputs: []any{u32Pkt(0)}},
		{source: "testdata/memory.go", entry: "UnsafeSliceZeroLengthNonNil", fn: fixtures.UnsafeSliceZeroLengthNonNil, inputs: []any{u32Pkt(0)}},
	})
}

func TestBuiltinsCopyClear(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	w4 := testenv.XDPPacketWords(make([]uint32, 4)...)
	w5 := testenv.XDPPacketWords(make([]uint32, 5)...)
	overlapInputs := []any{
		testenv.XDPPacketWords(9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
		testenv.XDPPacketWords(8, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
		testenv.XDPPacketWords(8, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
		testenv.XDPPacketWords(8, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0),
		testenv.XDPPacketWords(8, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0),
	}
	for arrayLength := uint32(0); arrayLength <= 8; arrayLength++ {
		for dstStart := uint32(0); dstStart <= arrayLength; dstStart++ {
			for dstEnd := dstStart; dstEnd <= arrayLength; dstEnd++ {
				for srcStart := uint32(0); srcStart <= arrayLength; srcStart++ {
					for srcEnd := srcStart; srcEnd <= arrayLength; srcEnd++ {
						overlapInputs = append(overlapInputs, testenv.XDPPacketWords(arrayLength, dstStart, dstEnd, srcStart, srcEnd, 0, 0, 0, 0, 0, 0, 0, 0, 0))
					}
				}
			}
		}
	}
	runCases(t, []testCase{
		{source: "testdata/memory.go", entry: "CopyOverlappingRight", fn: fixtures.CopyOverlappingRight, inputs: []any{w5}},
		{source: "testdata/memory.go", entry: "CopyOverlappingLeft", fn: fixtures.CopyOverlappingLeft, inputs: []any{w5}},
		{
			source: "testdata/memory.go",
			entry:  "CopyBoundedDynamicLength",
			fn:     fixtures.CopyBoundedDynamicLength,
			inputs: []any{
				testenv.XDPPacketWords(0, 0, 0, 0),
				testenv.XDPPacketWords(1, 0, 0, 0),
				testenv.XDPPacketWords(3, 0, 0, 0),
				testenv.XDPPacketWords(4, 0, 0, 0),
			},
		},
		{source: "testdata/memory.go", entry: "CopyAggregateElements", fn: fixtures.CopyAggregateElements, inputs: []any{w5}},
		{source: "testdata/memory.go", entry: "CopyZeroSizedElements", fn: fixtures.CopyZeroSizedElements, inputs: []any{w4}},
		{source: "testdata/memory.go", entry: "CopyNilSource", fn: fixtures.CopyNilSource, inputs: []any{w4}},
		{source: "testdata/memory.go", entry: "CopyNilDestination", fn: fixtures.CopyNilDestination, inputs: []any{w4}},
		{source: "testdata/memory.go", entry: "CopyBothNil", fn: fixtures.CopyBothNil, inputs: []any{w4}},
		{source: "testdata/memory.go", entry: "ClearNilMapNoop", fn: fixtures.ClearNilMapNoop, inputs: []any{w4}},
		{source: "testdata/memory.go", entry: "ClearOnlySliceLength", fn: fixtures.ClearOnlySliceLength, inputs: []any{w4}},
		{
			source: "testdata/memory.go",
			entry:  "ClearBoundedDynamicLength",
			fn:     fixtures.ClearBoundedDynamicLength,
			inputs: []any{
				testenv.XDPPacketWords(0, 0, 0, 0, 0),
				testenv.XDPPacketWords(2, 0, 0, 0, 0),
				testenv.XDPPacketWords(4, 0, 0, 0, 0),
				testenv.XDPPacketWords(5, 0, 0, 0, 0),
			},
		},
		{source: "testdata/memory.go", entry: "ClearAggregateElements", fn: fixtures.ClearAggregateElements, inputs: []any{w4}},
		{source: "testdata/memory.go", entry: "CopyOverlapAllRanges", fn: fixtures.CopyOverlapAllRanges, inputs: overlapInputs},
	})
}

func TestBuiltinsMinMax(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	w4 := testenv.XDPPacketWords(make([]uint32, 4)...)
	runCases(t, []testCase{
		{source: "testdata/memory.go", entry: "MinSignedValues", fn: fixtures.MinSignedValues, inputs: []any{testenv.XDPPacketWords(^uint32(8), 6, ^uint32(1), 0)}},
		{source: "testdata/memory.go", entry: "MaxSignedValues", fn: fixtures.MaxSignedValues, inputs: []any{testenv.XDPPacketWords(^uint32(9), ^uint32(1), ^uint32(6), 0)}},
		{source: "testdata/memory.go", entry: "MinUnsignedValues", fn: fixtures.MinUnsignedValues, inputs: []any{testenv.XDPPacketWords(0xffffffff, 0x7fffffff, 0x80000000, 0)}},
		{source: "testdata/memory.go", entry: "MaxUnsignedValues", fn: fixtures.MaxUnsignedValues, inputs: []any{testenv.XDPPacketWords(0xffffffff, 0x7fffffff, 0x80000000, 0)}},
		{source: "testdata/memory.go", entry: "MinNamedSignedValue", fn: fixtures.MinNamedSignedValue, inputs: []any{testenv.XDPPacketWords(^uint32(4), ^uint32(16), 0, 0)}},
		{source: "testdata/memory.go", entry: "MaxSingleValue", fn: fixtures.MaxSingleValue, inputs: []any{testenv.XDPPacketWords(0x12345678, 0, 0, 0)}},
		{source: "testdata/memory.go", entry: "MinArgumentsEvaluatedOnceInOrder", fn: fixtures.MinArgumentsEvaluatedOnceInOrder, inputs: []any{w4}},
		{source: "testdata/memory.go", entry: "StaticMinMixedConstants", fn: fixtures.StaticMinMixedConstants, inputs: []any{w4}},
		{source: "testdata/memory.go", entry: "StaticMaxIotaConstants", fn: fixtures.StaticMaxIotaConstants, inputs: []any{w4}},
	})
}

func TestBuiltinsNew(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	runCases(t, []testCase{
		{source: "testdata/memory.go", entry: "NewScalarZero", fn: fixtures.NewScalarZero, inputs: []any{testenv.XDPPacketWords()}},
		{source: "testdata/memory.go", entry: "NewScalarAliasMutation", fn: fixtures.NewScalarAliasMutation, inputs: []any{testenv.XDPPacketWords(0x12345678, 0)}},
		{source: "testdata/memory.go", entry: "NewAggregateZero", fn: fixtures.NewAggregateZero, inputs: []any{testenv.XDPPacketWords()}},
		{source: "testdata/memory.go", entry: "NewArrayIndex", fn: fixtures.NewArrayIndex, inputs: []any{testenv.XDPPacketWords(0x89abcdef, 0)}},
		{source: "testdata/memory.go", entry: "NewExpressionSnapshot", fn: fixtures.NewExpressionSnapshot, inputs: []any{testenv.XDPPacketWords(10, 0)}},
		{source: "testdata/memory.go", entry: "NewAggregateExpressionSnapshot", fn: fixtures.NewAggregateExpressionSnapshot, inputs: []any{testenv.XDPPacketWords(4, 0)}},
		{source: "testdata/memory.go", entry: "NewExpressionEvaluatedOnce", fn: fixtures.NewExpressionEvaluatedOnce, inputs: []any{testenv.XDPPacketWords(10, 0)}},
		{source: "testdata/memory.go", entry: "NewLoopAllocationReset", fn: fixtures.NewLoopAllocationReset, inputs: []any{testenv.XDPPacketWords()}},
	})
}

func TestMemoryUnsafeAlignof(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	pkt := testenv.NetworkTestRunPacket(make([]byte, 4))
	runCases(t, []testCase{
		{source: "testdata/memory.go", entry: "StaticAlignofScalar", fn: fixtures.StaticAlignofScalar, inputs: []any{pkt}},
		{source: "testdata/memory.go", entry: "StaticAlignofArray", fn: fixtures.StaticAlignofArray, inputs: []any{pkt}},
		{source: "testdata/memory.go", entry: "StaticAlignofStruct", fn: fixtures.StaticAlignofStruct, inputs: []any{pkt}},
		{source: "testdata/memory.go", entry: "StaticAlignofNamedAlias", fn: fixtures.StaticAlignofNamedAlias, inputs: []any{pkt}},
		{source: "testdata/memory.go", entry: "StaticAlignofGenericInstance", fn: fixtures.StaticAlignofGenericInstance, inputs: []any{pkt}},
		{source: "testdata/memory.go", entry: "StaticAlignofOperandNotEvaluated", fn: fixtures.StaticAlignofOperandNotEvaluated, inputs: []any{pkt}},
	})
}

func TestStructsPromotedFieldSelectors(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	runCases(t, []testCase{
		{source: "testdata/structs.go", entry: "PromotedSelectorNestedValue", fn: fixtures.PromotedSelectorNestedValue, inputs: []any{testenv.XDPPacketWords(5, 7, 11, 0)}},
		{source: "testdata/structs.go", entry: "PromotedSelectorShallowShadow", fn: fixtures.PromotedSelectorShallowShadow, inputs: []any{testenv.XDPPacketWords(11, 29, 0)}},
	})
}

func TestStructsPromotedFieldKeys(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	pkt := testenv.XDPPacketWords(99, 0)
	runCases(t, []testCase{
		{source: "testdata/structs.go", entry: "PromotedFieldKey", fn: fixtures.PromotedFieldKey, inputs: []any{pkt}},
		{source: "testdata/structs.go", entry: "PromotedFieldKeyNested", fn: fixtures.PromotedFieldKeyNested, inputs: []any{pkt}},
	})
}

func TestMemorySlices(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	pkt0 := testenv.NetworkTestRunPacket([]byte{0})
	bytePkts := func(vals ...uint8) []any {
		out := make([]any, 0, len(vals))
		for _, v := range vals {
			out = append(out, testenv.NetworkTestRunPacket([]byte{v}))
		}
		return out
	}
	runCases(t, []testCase{
		{source: "testdata/slices.go", entry: "SliceIndexSubprogramCall", fn: fixtures.SliceIndexSubprogramCall, inputs: []any{pkt0}},
		{source: "testdata/slices.go", entry: "StaticSlice", fn: fixtures.StaticSlice, inputs: []any{pkt0}},
		{source: "testdata/slices.go", entry: "SliceLiteralAlias", fn: fixtures.SliceLiteralAlias, inputs: []any{pkt0}},
		{source: "testdata/slices.go", entry: "SliceRange", fn: fixtures.SliceRange, inputs: []any{pkt0}},
		{source: "testdata/slices.go", entry: "SliceReslice", fn: fixtures.SliceReslice, inputs: []any{pkt0}},
		{source: "testdata/slices.go", entry: "SliceLengthCapacity", fn: fixtures.SliceLengthCapacity, inputs: []any{pkt0}},
		{source: "testdata/slices.go", entry: "SliceAppendNoGrowth", fn: fixtures.SliceAppendNoGrowth, inputs: []any{pkt0}},
		{source: "testdata/slices.go", entry: "SliceAppendOverlap", fn: fixtures.SliceAppendOverlap, inputs: []any{pkt0}},
		{source: "testdata/slices.go", entry: "SliceAppendFromOtherBacking", fn: fixtures.SliceAppendFromOtherBacking, inputs: []any{pkt0}},
		{source: "testdata/slices.go", entry: "BoundedDynamicByteSlice", fn: fixtures.BoundedDynamicByteSlice, inputs: bytePkts(0, 1, 5, 6, 255)},
		{source: "testdata/slices.go", entry: "BoundedDynamicMakeSlice", fn: fixtures.BoundedDynamicMakeSlice, inputs: bytePkts(0, 1, 255)},
		{source: "testdata/slices.go", entry: "DynamicMakeSliceReslice", fn: fixtures.DynamicMakeSliceReslice, inputs: bytePkts(0, 1, 255)},
		{source: "testdata/slices.go", entry: "DynamicAppendNoGrowth", fn: fixtures.DynamicAppendNoGrowth, inputs: bytePkts(0, 1, 4, 5, 255)},
		{source: "testdata/slices.go", entry: "SliceDescriptorPhi", fn: fixtures.SliceDescriptorPhi, inputs: bytePkts(0, 1, 255)},
		{source: "testdata/slices.go", entry: "SliceDescriptorSubprogramCall", fn: fixtures.SliceDescriptorSubprogramCall, inputs: bytePkts(0)},
		{source: "testdata/slices.go", entry: "SliceDescriptorAggregateResultCall", fn: fixtures.SliceDescriptorAggregateResultCall, inputs: bytePkts(0)},
		{source: "testdata/slices.go", entry: "SliceDescriptorDynamicSubprogramCall", fn: fixtures.SliceDescriptorDynamicSubprogramCall, inputs: bytePkts(0, 1, 4, 5, 255)},
	})
}

func TestRecursionFinite(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectRecursion)
	t.Parallel()
	factInputs := make([]any, 0, 14)
	for n := uint32(0); n <= 12; n++ {
		factInputs = append(factInputs, testenv.XDPPacketWords(n, 0xfeedface))
	}
	factInputs = append(factInputs, testenv.XDPPacketWords(13, 0))

	boundedFactInputs := make([]any, 0, 17)
	for n := uint32(0); n <= 15; n++ {
		boundedFactInputs = append(boundedFactInputs, testenv.XDPPacketWords(n, 0xfeedface))
	}
	boundedFactInputs = append(boundedFactInputs, testenv.XDPPacketWords(16, 0xfeedface))

	boundedMutualInputs := make([]any, 0, 10)
	for n := uint32(0); n <= 8; n++ {
		boundedMutualInputs = append(boundedMutualInputs, testenv.XDPPacketWords(n, 0xfeedface))
	}
	boundedMutualInputs = append(boundedMutualInputs, testenv.XDPPacketWords(9, 0xfeedface))

	runCases(t, []testCase{
		{source: "testdata/control.go", entry: "FactorialConstants", fn: fixtures.FactorialConstants, inputs: factInputs},
		{source: "testdata/control.go", entry: "FactorialBoundedInput", fn: fixtures.FactorialBoundedInput, inputs: boundedFactInputs},
		{source: "testdata/control.go", entry: "MutualRecursionConstants", fn: fixtures.MutualRecursionConstants, inputs: []any{testenv.XDPPacketWords(0)}},
		{source: "testdata/control.go", entry: "MutualRecursionBoundedInput", fn: fixtures.MutualRecursionBoundedInput, inputs: boundedMutualInputs},
	})
}

func TestUnwindRecoverOutsideDefer(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectDefer)
	t.Parallel()
	pkt := testenv.XDPPacketWords(0)
	runCases(t, []testCase{
		{source: "testdata/async.go", entry: "RecoverOutsideDefer", fn: fixtures.RecoverOutsideDefer, inputs: []any{pkt}},
		{source: "testdata/async.go", entry: "RecoverOutsideDeferCommaOk", fn: fixtures.RecoverOutsideDeferCommaOk, inputs: []any{pkt}},
	})
}

func TestUnwindRecoverExplicitPanic(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectDefer)
	t.Parallel()
	runCases(t, []testCase{{
		source: "testdata/async.go",
		entry:  "RecoverExplicitPanic",
		fn:     fixtures.RecoverExplicitPanic,
		inputs: []any{testenv.XDPPacketWords(0)},
	}})
}

func TestUnwindRecoverThreeDefers(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectDefer)
	t.Parallel()
	runCases(t, []testCase{{
		source: "testdata/async.go",
		entry:  "RecoverExplicitPanicThreeDefers",
		fn:     fixtures.RecoverExplicitPanicThreeDefers,
		inputs: []any{testenv.XDPPacketWords(0)},
	}})
}

func TestUnwindRecoverConditional(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectDefer)
	t.Parallel()
	pkt0 := make([]byte, 8)
	pkt1 := make([]byte, 8)
	pkt1[0] = 1
	runCases(t, []testCase{{
		source: "testdata/async.go",
		entry:  "RecoverExplicitPanicConditional",
		fn:     fixtures.RecoverExplicitPanicConditional,
		inputs: []any{
			testenv.NetworkTestRunPacket(pkt0),
			testenv.NetworkTestRunPacket(pkt1),
		},
	}})
}

func TestUnwindStaticDefer(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectDefer)
	t.Parallel()
	lifoIn := make([]byte, 8)
	binary.LittleEndian.PutUint32(lifoIn, 0x12345678)
	onesIn := make([]byte, 8)
	binary.LittleEndian.PutUint32(onesIn, 0xffffffff)
	runCases(t, []testCase{
		{source: "testdata/async.go", entry: "DeferLIFO", fn: fixtures.DeferLIFO, inputs: []any{testenv.NetworkTestRunPacket(lifoIn)}},
		{source: "testdata/async.go", entry: "DeferArgumentTiming", fn: fixtures.DeferArgumentTiming, inputs: []any{testenv.NetworkTestRunPacket(make([]byte, 8))}},
		{source: "testdata/async.go", entry: "DeferInLoop", fn: fixtures.DeferInLoop, inputs: []any{testenv.NetworkTestRunPacket(onesIn)}},
		{source: "testdata/async.go", entry: "DeferEightCalls", fn: fixtures.DeferEightCalls, inputs: []any{testenv.NetworkTestRunPacket(onesIn)}},
	})
}

func TestUnwindConditionalDefer(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectDefer)
	t.Parallel()
	pkt0 := make([]byte, 8)
	pkt1 := make([]byte, 8)
	pkt1[0] = 1
	inputs := []any{
		testenv.NetworkTestRunPacket(pkt0),
		testenv.NetworkTestRunPacket(pkt1),
	}
	runCases(t, []testCase{
		{source: "testdata/async.go", entry: "DeferInBranch", fn: fixtures.DeferInBranch, inputs: inputs},
		{source: "testdata/async.go", entry: "DeferConditionalOrder", fn: fixtures.DeferConditionalOrder, inputs: inputs},
		{source: "testdata/async.go", entry: "DeferMultipleReturns", fn: fixtures.DeferMultipleReturns, inputs: inputs},
	})
}

func TestUnwindDeferNamedResultClosures(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectDefer)
	t.Parallel()
	runCases(t, []testCase{{
		source: "testdata/async.go",
		entry:  "DeferNamedResultClosures",
		fn:     fixtures.DeferNamedResultClosures,
		inputs: []any{testenv.XDPPacketWords(0)},
	}})
}

func TestGoMapsOperations(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectGoMaps)
	t.Parallel()
	w4 := testenv.XDPPacketWords(make([]uint32, 4)...)
	runCases(t, []testCase{
		{source: "testdata/structs.go", entry: "NativeGoMapLookup", fn: fixtures.NativeGoMapLookup, inputs: []any{testenv.XDPPacketWords(11, 22, 0, 0)}},
		{source: "testdata/structs.go", entry: "NativeGoMapPaddedStructKey", fn: fixtures.NativeGoMapPaddedStructKey, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapPaddedStructKeyRange", fn: fixtures.NativeGoMapPaddedStructKeyRange, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapArrayKey", fn: fixtures.NativeGoMapArrayKey, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapFloatSignedZero", fn: fixtures.NativeGoMapFloatSignedZero, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapFloatNaNKey", fn: fixtures.NativeGoMapFloatNaNKey, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapOverwriteDelete", fn: fixtures.NativeGoMapOverwriteDelete, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapClearAndLength", fn: fixtures.NativeGoMapClearAndLength, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapAbsentValue", fn: fixtures.NativeGoMapAbsentValue, inputs: []any{w4}},
		{
			source: "testdata/structs.go",
			entry:  "NativeGoMapBranchBound",
			fn:     fixtures.NativeGoMapBranchBound,
			inputs: []any{
				testenv.XDPPacketWords(0, 0, 0, 0),
				testenv.XDPPacketWords(1, 0, 0, 0),
			},
		},
		{source: "testdata/structs.go", entry: "NativeGoMapIdentityThroughAlias", fn: fixtures.NativeGoMapIdentityThroughAlias, inputs: []any{testenv.XDPPacketWords(1, 0, 0, 0)}},
		{source: "testdata/structs.go", entry: "NativeGoMapReadOnlyRangeSum", fn: fixtures.NativeGoMapReadOnlyRangeSum, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapDeleteCurrentDuringRange", fn: fixtures.NativeGoMapDeleteCurrentDuringRange, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapDeleteFutureDuringRange", fn: fixtures.NativeGoMapDeleteFutureDuringRange, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapInsertDuringRange", fn: fixtures.NativeGoMapInsertDuringRange, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapUpdateCurrentDuringRange", fn: fixtures.NativeGoMapUpdateCurrentDuringRange, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapBoundedPopulation", fn: fixtures.NativeGoMapBoundedPopulation, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeGoMapBoundedLifecycle", fn: fixtures.NativeGoMapBoundedLifecycle, inputs: []any{w4}},
		{source: "testdata/structs.go", entry: "NativeNilGoMapReads", fn: fixtures.NativeNilGoMapReads, inputs: []any{w4}},
	})
}

func TestMemoryEffects(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	pkt := testenv.XDPPacketWords()
	runCases(t, []testCase{
		{source: "testdata/memory.go", entry: "CopyThenClearAliasedSlice", fn: fixtures.CopyThenClearAliasedSlice, inputs: []any{pkt}},
		{source: "testdata/memory.go", entry: "EffectsClearTailEntry", fn: fixtures.EffectsClearTailEntry, inputs: []any{pkt}},
		{source: "testdata/memory.go", entry: "EffectsAliasSameBackingEntry", fn: fixtures.EffectsAliasSameBackingEntry, inputs: []any{pkt}},
	})
}

func TestMemoryStackEscape(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	runCases(t, []testCase{{
		source: "testdata/memory.go",
		entry:  "EscapeNoEscapeEntry",
		fn:     fixtures.EscapeNoEscapeEntry,
		inputs: []any{testenv.XDPPacketWords(0)},
	}})
}

func TestAtomicsLocal(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAtomics)
	t.Parallel()
	empty := testenv.XDPPacketWords()
	runCases(t, []testCase{
		{source: "testdata/async.go", entry: "AtomicLocalStoreLoad", fn: fixtures.AtomicLocalStoreLoad, inputs: []any{empty}},
		{source: "testdata/async.go", entry: "AtomicLocalAdd", fn: fixtures.AtomicLocalAdd, inputs: []any{testenv.XDPPacketWords(0x89abcdef, 0x01234567, 5, 0)}},
		{source: "testdata/async.go", entry: "AtomicLocalSwap", fn: fixtures.AtomicLocalSwap, inputs: []any{testenv.XDPPacketWords(0, 23, 91)}},
		{source: "testdata/async.go", entry: "AtomicLocalCompareAndSwap", fn: fixtures.AtomicLocalCompareAndSwap, inputs: []any{empty}},
		{source: "testdata/async.go", entry: "AtomicLocalBitwise", fn: fixtures.AtomicLocalBitwise, inputs: []any{empty}},
		{source: "testdata/async.go", entry: "AtomicLocalTypedAdd", fn: fixtures.AtomicLocalTypedAdd, inputs: []any{empty}},
		{source: "testdata/async.go", entry: "AtomicLocalTypedInt32", fn: fixtures.AtomicLocalTypedInt32, inputs: []any{empty}},
		{source: "testdata/async.go", entry: "AtomicLocalTypedInt64", fn: fixtures.AtomicLocalTypedInt64, inputs: []any{empty}},
		{source: "testdata/async.go", entry: "AtomicLocalTypedUint32", fn: fixtures.AtomicLocalTypedUint32, inputs: []any{empty}},
		{source: "testdata/async.go", entry: "AtomicLocalTypedUintptr", fn: fixtures.AtomicLocalTypedUintptr, inputs: []any{empty}},
		{source: "testdata/async.go", entry: "AtomicLocalBool", fn: fixtures.AtomicLocalBool, inputs: []any{empty}},
		{source: "testdata/async.go", entry: "AtomicLocalWrap", fn: fixtures.AtomicLocalWrap, inputs: []any{empty}},
	})
}

func testCompileObject(path, entry string, kind ebpf.ProgramType, opts *internal.Options) ([]byte, error) {
	return internal.NewCompiler("ruraq.dev").CompileObject(path, entry, kind, opts)
}

func testCompileCollection(path, entry string, kind ebpf.ProgramType) (*ebpf.CollectionSpec, error) {
	return internal.NewCompiler("ruraq.dev").CompileCollection(path, entry, kind)
}

func TestPublicCompileRoundTrip(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectPackages)
	objects, err := ruraq.Compile(&ruraq.Options{
		Dir:     "testdata",
		Entry:   "XDPFilterMarker",
		License: "GPL",
	})
	if err != nil {
		t.Fatalf("ruraq.Compile(): %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("len(objects) = %d, want 1", len(objects))
	}
	for _, object := range objects {
		if _, err := elf.NewFile(bytes.NewReader(object)); err != nil {
			t.Fatalf("elf.NewFile(): %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader(): %v", err)
		}
		if spec.Programs["XDPFilterMarker"] == nil {
			t.Fatal("missing XDPFilterMarker program in compiled ELF")
		}
	}
}

type nativeSpinStats struct {
	mu    sync.Mutex
	count uint64
}

func TestGoNativeSpinLockCollections(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectChannels)
	queue := make(chan uint32, 2)
	queue <- 7
	select {
	case got := <-queue:
		if got != 7 {
			t.Fatalf("queue value = %d, want 7", got)
		}
	default:
		t.Fatal("buffered queue send was not available to receive")
	}

	var task *ruraq.Task
	tasks := make(map[*ruraq.Task]*nativeSpinStats)
	shared := &nativeSpinStats{}
	tasks[task] = shared
	if got, ok := tasks[task]; !ok || got != shared {
		t.Fatalf("task storage lookup = (%p, %t), want (%p, true)", got, ok, shared)
	}

	var arrays [1]map[uint32]uint64
	arrays[0] = make(map[uint32]uint64)
	arrays[0][9] = 11
	nested := make(map[uint32]map[uint32]uint64)
	nested[3] = make(map[uint32]uint64)
	nested[3][9] = 12
	if arrays[0][9] != 11 || nested[3][9] != 12 {
		t.Fatalf("nested Go maps = (%d, %d), want (11, 12)", arrays[0][9], nested[3][9])
	}

	flows := make(map[uint32]*nativeSpinStats)
	flows[1] = shared
	var slots [1]nativeSpinStats
	var workers sync.WaitGroup
	for range 8 {
		workers.Add(1)
		go func() {
			defer workers.Done()
			flow := flows[1]
			flow.mu.Lock()
			flow.count++
			flow.mu.Unlock()
			slot := &slots[0]
			slot.mu.Lock()
			slot.count++
			slot.mu.Unlock()
		}()
	}
	workers.Wait()
	if shared.count != 8 || slots[0].count != 8 {
		t.Fatalf("locked counts = (%d, %d), want (8, 8)", shared.count, slots[0].count)
	}
}

func TestCompileObjectCiliumRoundTrip(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracepoint)
	object, err := testCompileObject("testdata/tracing.go", "TracepointRingbufEvent", ebpf.TracePoint, &internal.Options{
		License: "GPL",
	})
	if err != nil {
		t.Fatal(err)
	}

	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse ELF: %v", err)
	}
	if file.Class != elf.ELFCLASS64 || file.Machine != elf.EM_BPF || file.Type != elf.ET_REL || file.ByteOrder != binary.LittleEndian {
		t.Fatalf("ELF header = class %s, machine %s, type %s, byte order %T", file.Class, file.Machine, file.Type, file.ByteOrder)
	}
	if file.Section("tracepoint") == nil || file.Section("license") == nil {
		t.Fatalf("ELF lacks tracepoint or license section")
	}

	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("Cilium ELF round trip: %v", err)
	}
	program := collection.Programs["TracepointRingbufEvent"]
	if program == nil {
		t.Fatalf("program names = %v, want TracepointRingbufEvent", collection.Programs)
	}
	if program.Type != ebpf.TracePoint || program.Name != "TracepointRingbufEvent" || program.SectionName != "tracepoint" || program.License != "GPL" {
		t.Fatalf("recovered program metadata = %#v", program)
	}
	if len(collection.Maps) != 1 {
		t.Fatalf("recovered maps = %v, want only HelloEvents", collection.Maps)
	}
	events := collection.Maps["HelloEvents"]
	if events == nil || events.Type != ebpf.RingBuf || events.MaxEntries != 1<<20 {
		t.Fatalf("recovered HelloEvents map = %#v, want a 1 MiB ring buffer", events)
	}

	inMemoryCollection, err := testCompileCollection("testdata/tracing.go", "TracepointRingbufEvent", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	inMemory := inMemoryCollection.Programs["TracepointRingbufEvent"]
	if inMemory == nil {
		t.Fatalf("in-memory collection programs = %v, want TracepointRingbufEvent", inMemoryCollection.Programs)
	}
	if got, want := marshalForTest(t, program.Instructions), marshalForTest(t, inMemory.Instructions); !bytes.Equal(got, want) {
		t.Fatalf("round-trip instructions differ:\n got %x\nwant %x", got, want)
	}
}

func TestCompileObjectTracepointAttachSection(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracepoint)
	const section = "tracepoint/sched/sched_process_exec"
	object, err := testCompileObject("testdata/tracing.go", "TracepointRingbufEvent", ebpf.TracePoint, &internal.Options{
		License: "GPL",
		Section: section,
	})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("Cilium ELF round trip: %v", err)
	}
	program := collection.Programs["TracepointRingbufEvent"]
	if program == nil || program.Type != ebpf.TracePoint || program.SectionName != section {
		t.Fatalf("recovered program = %#v, want tracepoint section %q", program, section)
	}
}

func TestCompileXDPObjectCiliumRoundTrip(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramXDP)
	object, err := testCompileObject("testdata/network.go", "XDPFilterMarker", ebpf.XDP, &internal.Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("Cilium ELF round trip: %v", err)
	}
	program := collection.Programs["XDPFilterMarker"]
	if program == nil || program.Type != ebpf.XDP || program.SectionName != "xdp" || program.License != "GPL" {
		t.Fatalf("recovered XDP program = %#v", program)
	}
}

func TestCompileObjectBTFMapsRoundTrip(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapHash)
	for _, test := range []struct {
		name       string
		file       string
		entry      string
		mapName    string
		kind       ebpf.MapType
		keySize    uint32
		valueSize  uint32
		maxEntries uint32
	}{
		{name: "array", file: "testdata/maps.go", entry: "ArrayUpdate", mapName: "Results", kind: ebpf.Array, keySize: 4, valueSize: 4, maxEntries: 8},
		{name: "ring buffer", file: "testdata/maps.go", entry: "EmitEvent", mapName: "Events", kind: ebpf.RingBuf, maxEntries: 1 << 20},
		{name: "program array", file: "testdata/calls.go", entry: "TCTailCaller", mapName: "TCProgramArray", kind: ebpf.ProgramArray, keySize: 4, valueSize: 4, maxEntries: 4},
	} {
		t.Run(test.name, func(t *testing.T) {
			programType := ebpf.TracePoint
			if test.kind == ebpf.ProgramArray {
				programType = ebpf.SchedCLS
			}
			object, err := testCompileObject(test.file, test.entry, programType, &internal.Options{License: "GPL"})
			if err != nil {
				t.Fatal(err)
			}
			elfFile, err := elf.NewFile(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("read ELF sections: %v", err)
			}
			defer elfFile.Close()
			mapsSection := elfFile.Section(".maps")
			if mapsSection == nil || mapsSection.Flags&elf.SHF_WRITE == 0 {
				t.Fatalf(".maps section = %#v, want writable section", mapsSection)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("read BTF map object with Cilium: %v", err)
			}
			mapSpec := collection.Maps[test.mapName]
			if mapSpec == nil || mapSpec.Type != test.kind || mapSpec.KeySize != test.keySize ||
				mapSpec.ValueSize != test.valueSize || mapSpec.MaxEntries != test.maxEntries {
				t.Fatalf("map spec = %#v, want type %v key %d value %d max entries %d", mapSpec, test.kind, test.keySize, test.valueSize, test.maxEntries)
			}
			var mapReference bool
			for _, instruction := range collection.Programs[test.entry].Instructions {
				mapReference = mapReference || (instruction.IsLoadFromMap() && instruction.Reference() == test.mapName)
			}
			if !mapReference {
				t.Fatalf("program has no relocation to map %q", test.mapName)
			}
		})
	}
}

func TestCompileObjectImplicitMapBTFMatchesExplicitBTF(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapHash)
	const source = "testdata/maps.go"
	const entry = "ArrayUpdate"
	options := &internal.Options{License: "GPL"}
	implicit, err := testCompileObject(source, entry, ebpf.TracePoint, options)
	if err != nil {
		t.Fatalf("compile object with implicit map BTF: %v", err)
	}

	explicit, err := testCompileObject(source, entry, ebpf.TracePoint, &internal.Options{
		License:   options.License,
		EnableBTF: true,
	})
	if err != nil {
		t.Fatalf("compile object with explicit BTF: %v", err)
	}
	if !bytes.Equal(implicit, explicit) {
		t.Fatal("implicit map BTF object differs from the explicit-BTF reference object")
	}
}

func TestCompileObjectPacketResultsDoNotAddMapDependencies(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramXDP)
	for _, test := range []struct {
		file  string
		entry string
	}{
		{file: "testdata/calls.go", entry: "StaticInterfaceCall"},
		{file: "testdata/calls.go", entry: "ClosureCapture"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(test.file, test.entry, ebpf.XDP, &internal.Options{
				License: "GPL",
			})
			if err != nil {
				t.Fatalf("compile packet-result object: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse packet-result object: %v", err)
			}
			if len(collection.Maps) != 0 {
				t.Fatalf("packet-result object has %d maps, want none", len(collection.Maps))
			}
			if collection.Programs[test.entry] == nil {
				t.Fatalf("packet-result object has no %q program", test.entry)
			}
		})
	}
}

func TestCompileObjectBTFMetadata(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectSubprogramABI)
	object, err := testCompileObject("testdata/calls.go", "CallABIRegisters", ebpf.TracePoint, &internal.Options{
		License:   "GPL",
		EnableBTF: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	localSpec, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read BTF metadata: %v", err)
	}
	if _, _, relos := extInfo.Section("tracepoint"); len(relos) != 0 {
		t.Fatalf("unexpected CO-RE metadata in BTF-only object: %v", relos)
	}
	entryFuncs, entryLines, _ := extInfo.Section("tracepoint")
	textFuncs, textLines, _ := extInfo.Section(".text")
	if len(entryFuncs) != 1 || len(textFuncs) != 1 {
		t.Fatalf("BTF function records = entry %d, text %d; want one each", len(entryFuncs), len(textFuncs))
	}
	if len(entryLines) != 1 || len(textLines) != 1 {
		t.Fatalf("BTF source records = entry %d, text %d; want one each", len(entryLines), len(textLines))
	}
	for _, function := range append(entryFuncs, textFuncs...) {
		if function.Func == nil || function.Func.Name == "" {
			t.Fatal("BTF function record has no function type")
		}
	}
	for _, line := range append(entryLines, textLines...) {
		if line.Line == nil || line.Line.FileName() == "" || line.Line.LineNumber() == 0 || line.Line.Line() == "" {
			t.Fatalf("BTF source record is incomplete: %#v", line)
		}
	}
	if _, err := localSpec.AnyTypeByName("task_struct"); err == nil {
		t.Fatal("BTF-only object unexpectedly contains task_struct")
	}
}

func TestCompileObjectCOREMetadataAndRelocation(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectCORE)
	if object, err := testCompileObject("testdata/objects.go", "CoreTaskPortability", ebpf.TracePoint, &internal.Options{
		License: "GPL",
	}); err == nil || object != nil ||
		!strings.Contains(err.Error(), "requires CompileObject with CompileOptions.EnableCORE") {
		t.Fatalf("CompileObject() without CO-RE = (%v, %v), want explicit CO-RE option error", object, err)
	}

	object, err := testCompileObject("testdata/objects.go", "CoreTaskPortability", ebpf.TracePoint, &internal.Options{
		License:    "GPL",
		EnableCORE: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	localSpec, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read BTF and CO-RE metadata: %v", err)
	}
	_, _, fields := extInfo.Section("tracepoint")
	_, _, registers := extInfo.Section(".text")
	if len(fields) != 2 || len(registers) != 1 {
		t.Fatalf("CO-RE relocations: entry=%d subprogram=%d, want PID and TGID in entry and instruction pointer in subprogram", len(fields), len(registers))
	}
	relos := append(append(btf.CORERelocationOffsets(nil), fields...), registers...)
	localTaskType, err := localSpec.AnyTypeByName("task_struct")
	if err != nil {
		t.Fatalf("find local task_struct BTF: %v", err)
	}

	targetTaskType := &btf.Struct{
		Name: "task_struct",
		Size: 16,
		Members: []btf.Member{
			{Name: "state", Type: &btf.Int{Name: "long", Size: 8, Encoding: btf.Signed}, Offset: 0},
			{Name: "tgid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}, Offset: 64},
			{Name: "pid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}, Offset: 96},
		},
	}
	targetRegisters := &btf.Struct{
		Name: "pt_regs",
		Size: 24,
		Members: []btf.Member{
			{Name: "sp", Type: &btf.Int{Name: "unsigned long", Size: 8}},
			{Name: "ip", Type: &btf.Int{Name: "unsigned long", Size: 8}, Offset: 128},
		},
	}
	targetBuilder, err := btf.NewBuilder([]btf.Type{targetTaskType, targetRegisters}, nil)
	if err != nil {
		t.Fatal(err)
	}
	targetSpec, err := targetBuilder.Spec()
	if err != nil {
		t.Fatal(err)
	}
	fixups, err := btf.CORERelocate(relocationTypes(relos), []*btf.Spec{targetSpec}, binary.LittleEndian, localSpec.TypeID)
	if err != nil {
		t.Fatalf("calculate CO-RE field offsets: %v", err)
	}
	if len(fixups) != 3 {
		t.Fatalf("CO-RE fixups = %d, want three", len(fixups))
	}
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	entry, err := file.Section("tracepoint").Data()
	if err != nil {
		t.Fatal(err)
	}
	text, err := file.Section(".text").Data()
	if err != nil {
		t.Fatal(err)
	}
	wantOffsets := []int16{12, 8, 16}
	for index, fixup := range fixups {
		var instruction asm.Instruction
		section := entry
		if index >= len(fields) {
			section = text
		}
		reader := bytes.NewReader(section[relos[index].Offset.Bytes():])
		if err := instruction.Unmarshal(reader, binary.LittleEndian, "linux"); err != nil {
			t.Fatal(err)
		}
		if err := fixup.Apply(&instruction); err != nil {
			t.Fatalf("apply CO-RE fixup %d: %v", index, err)
		}
		isAddImm := instruction.OpCode.Class() == asm.ALU64Class && instruction.OpCode.ALUOp() == asm.Add &&
			instruction.OpCode.Source() == asm.ImmSource && instruction.Constant == int64(wantOffsets[index])
		isLoadOff := instruction.OpCode.Class() == asm.LdXClass && instruction.Offset == wantOffsets[index]
		if !isAddImm && !isLoadOff {
			t.Errorf("CO-RE field %d instruction = %v, want an immediate add or load offset of %d (%v)", index, instruction, wantOffsets[index], fixup)
		}
	}
	if _, ok := localTaskType.(*btf.Struct); !ok {
		t.Fatalf("task_struct BTF type = %T, want struct", localTaskType)
	}
}

func TestCompileObjectCOREPortabilityMap(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectCORE)
	object, err := testCompileObject("testdata/objects.go", "CoreTaskPortability", ebpf.TracePoint, &internal.Options{
		License:    "GPL",
		EnableCORE: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse CO-RE portability object: %v", err)
	}
	if _, ok := spec.Programs["CoreTaskPortability"]; !ok {
		t.Fatalf("CO-RE portability program missing; got %v", spec.Programs)
	}
	mapSpec := spec.Maps["CoreTaskIDs"]
	if mapSpec == nil {
		t.Fatalf("CO-RE output map missing; got %v", spec.Maps)
	}
	if mapSpec.Type != ebpf.Array || mapSpec.KeySize != 4 || mapSpec.ValueSize != 4 || mapSpec.MaxEntries != 3 {
		t.Fatalf("CO-RE output map spec = %+v, want three-entry uint32 array", mapSpec)
	}
	localSpec, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read CO-RE portability BTF: %v", err)
	}
	_, _, fields := extInfo.Section("tracepoint")
	_, _, registers := extInfo.Section(".text")
	if len(fields) != 2 || len(registers) != 1 {
		t.Fatalf("CO-RE portability relocations: entry=%d subprogram=%d, want 2 and 1", len(fields), len(registers))
	}
	if _, err := localSpec.AnyTypeByName("task_struct"); err != nil {
		t.Fatalf("CO-RE portability object has no local task_struct BTF: %v", err)
	}
	if _, err := localSpec.AnyTypeByName("pt_regs"); err != nil {
		t.Fatalf("CO-RE portability object has no local pt_regs BTF: %v", err)
	}
}

func TestCompileKernelFieldProvenance(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectCORE)
	const source = "testdata/objects.go"
	options := &internal.Options{License: "GPL", EnableCORE: true}
	for _, test := range []struct {
		entry string
		want  string
	}{
		{entry: "CoreTaskUncheckedNil", want: "requires a non-nil borrowed reference"},
		{entry: "CoreTaskMixedProvenance", want: "Phi value has no supported scalar representation"},
		{entry: "CoreTaskWrite", want: "kernel fields are read-only"},
		{entry: "CoreTaskFabricated", want: "requires a trusted, non-nil borrowed reference"},
		{entry: "CoreTaskUnsafe", want: "unsafe.Pointer conversion requires a proven local stack pointer"},
		{entry: "CoreTaskAddressEscape", want: "kernel fields are read-only and their addresses cannot escape"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(source, test.entry, ebpf.TracePoint, options)
			if object != nil || err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v), want error containing %q", test.entry, len(object), err, test.want)
			}
		})
	}
	for _, test := range []struct {
		entry       string
		relocations int
	}{
		{entry: "CoreTaskLocalMemory", relocations: 0},
		{entry: "CoreTaskBranch", relocations: 1},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(source, test.entry, ebpf.TracePoint, options)
			if err != nil {
				t.Fatal(err)
			}
			_, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			_, _, relocations := extInfo.Section("tracepoint")
			if len(relocations) != test.relocations {
				t.Fatalf("CO-RE relocations = %d, want %d", len(relocations), test.relocations)
			}
		})
	}
}

func TestCompileKernelFieldReferenceBTF(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectCORE)
	const source, entry = "testdata/objects.go", "CoreTaskBranch"
	for _, member := range []btf.Member{
		{Name: "pid", Type: &btf.Int{Name: "long", Size: 8, Encoding: btf.Signed}},
		{Name: "pid", Type: &btf.Int{Name: "unsigned int", Size: 4}},
		{Name: "pid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}, BitfieldSize: 20},
	} {
		structure := &btf.Struct{Name: "task_struct", Size: 8, Members: []btf.Member{member}}
		builder, err := btf.NewBuilder([]btf.Type{structure}, nil)
		if err != nil {
			t.Fatal(err)
		}
		ref, err := builder.Spec()
		if err != nil {
			t.Fatal(err)
		}
		object, err := testCompileObject(source, entry, ebpf.TracePoint, &internal.Options{
			License: "GPL", EnableCORE: true, KernelBTF: ref,
		})
		if object != nil || err == nil || !strings.Contains(err.Error(), "incompatible width, signedness or encoding") {
			t.Errorf("CompileObject with %#v = (%d bytes, %v), want projection compatibility error", member, len(object), err)
		}
	}
	object, err := testCompileObject(source, entry, ebpf.TracePoint, &internal.Options{
		License: "Proprietary", EnableCORE: true,
	})
	if object != nil || err == nil || !strings.Contains(err.Error(), "requires a GPL-compatible BPF object license") {
		t.Errorf("CompileObject with incompatible license = (%d bytes, %v), want GPL error", len(object), err)
	}
}

func TestCompileNetfilterContextContract(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramNetfilter)
	const source = "testdata/network.go"
	options := &internal.Options{License: "GPL", EnableCORE: true}
	object, err := testCompileObject(source, "NetfilterPacketPolicy", ebpf.Netfilter, options)
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs["NetfilterPacketPolicy"]
	if program == nil || program.Type != ebpf.Netfilter || program.AttachType != ebpf.AttachNetfilter || program.SectionName != "netfilter" {
		t.Fatalf("loaded Netfilter contract = %+v", program)
	}
	for _, name := range []string{"bpf_nf_ctx", "sk_buff"} {
		if _, err := spec.Types.AnyTypeByName(name); err != nil {
			t.Errorf("object does not contain BTF projection root %s: %v", name, err)
		}
	}
}

func relocationTypes(relocations btf.CORERelocationOffsets) []*btf.CORERelocation {
	types := make([]*btf.CORERelocation, len(relocations))
	for index, relocation := range relocations {
		types[index] = relocation.Relo
	}
	return types
}

func TestCompileObjectDeterministic(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectTarget)
	options := &internal.Options{License: "GPL"}
	first, err := testCompileObject("testdata/tracing.go", "TracepointRingbufEvent", ebpf.TracePoint, options)
	if err != nil {
		t.Fatal(err)
	}
	second, err := testCompileObject("testdata/tracing.go", "TracepointRingbufEvent", ebpf.TracePoint, options)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(first, second) {
		t.Fatal("repeated object compilation returned different bytes")
	}
}

func TestCompileObjectOptions(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectTarget)
	tests := []struct {
		name    string
		path    string
		entry   string
		options *internal.Options
		wantErr string
	}{
		{
			name:    "missing license",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{},
			wantErr: "requires an explicit license",
		},
		{
			name:    "big endian",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", ByteOrder: binary.BigEndian},
			wantErr: "only little-endian",
		},
		{
			name:    "wrong section",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "xdp"},
			wantErr: "incompatible with tracepoint",
		},
		{
			name:    "incomplete tracepoint attachment section",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "tracepoint/sched"},
			wantErr: "incompatible with tracepoint",
		},
		{
			name:    "tracepoint section with empty event",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "tracepoint/sched/"},
			wantErr: "incompatible with tracepoint",
		},
		{
			name:    "section containing NUL",
			path:    "testdata/tracing.go",
			entry:   "TracepointRingbufEvent",
			options: &internal.Options{License: "GPL", Section: "tracepoint\x00/sched/exec"},
			wantErr: "section contains a NUL byte",
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			object, err := testCompileObject(test.path, test.entry, ebpf.TracePoint, test.options)
			if err == nil || object != nil || !strings.Contains(err.Error(), test.wantErr) {
				t.Fatalf("CompileObject() = (%d bytes, %v), want error containing %q", len(object), err, test.wantErr)
			}
		})
	}
}

func marshalForTest(t *testing.T, instructions []asm.Instruction) []byte {
	t.Helper()
	encoded := append(asm.Instructions(nil), instructions...)
	var buffer bytes.Buffer
	if err := encoded.Marshal(&buffer, binary.LittleEndian); err != nil {
		t.Fatalf("marshal instructions: %v", err)
	}
	return buffer.Bytes()
}

func TestComm(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStrings)
	for _, want := range []string{"", "abc", "0123456789abcdef"} {
		var c [16]byte
		copy(c[:], want)
		if len(want)+1 < len(c) {
			c[len(want)+1] = 'x'
		}
		trimmed, _, _ := bytes.Cut(c[:], []byte{0})
		if got := unix.ByteSliceToString(c[:]); got != want || string(trimmed) != want {
			t.Fatalf("Comm %x returned %q and %q, want %q", c[:], got, trimmed, want)
		}
	}
}

type dropEvent struct{ Protocol uint16 }

func inspect(pkt []byte, seen map[uint16]uint64, drops chan<- dropEvent) bool {
	if len(pkt) < 14 {
		return false
	}
	protocol := binary.BigEndian.Uint16(pkt[12:14])
	seen[protocol]++
	if protocol == 0x0800 {
		return true
	}
	select {
	case drops <- dropEvent{protocol}:
	default:
	}
	return false
}

func TestMapsInspect(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectGoMaps)
	seen := make(map[uint16]uint64, 64)
	drops := make(chan dropEvent, 1)
	pkt := make([]byte, 14)
	binary.BigEndian.PutUint16(pkt[12:], 0x0800)
	if !inspect(pkt, seen, drops) || len(drops) != 0 {
		t.Fatal("IPv4 packet dropped")
	}
	binary.BigEndian.PutUint16(pkt[12:], 0x86dd)
	firstDrop := inspect(pkt, seen, drops)
	secondDrop := inspect(pkt, seen, drops)
	if firstDrop || secondDrop || len(drops) != 1 || (<-drops).Protocol != 0x86dd || seen[0x86dd] != 2 {
		t.Fatal("unexpected IPv6 counters or event")
	}
	if inspect(pkt[:13], seen, drops) || len(seen) != 2 {
		t.Fatal("short packet affected counters")
	}
}

func TestResolutionDiffAdd32(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectSubprogramABI)
	t.Parallel()
	runCases(t, []testCase{{
		source:      "testdata/stdlib.go",
		entry:       "StdlibBitsAdd32Parity",
		fn:          fixtures.StdlibBitsAdd32Parity,
		randomWords: 4,
		inputs: []any{
			testenv.XDPPacketWords(0, 0, 0, 0),
			testenv.XDPPacketWords(0xffffffff, 0, 1, 0),
			testenv.XDPPacketWords(0xffffffff, 0xffffffff, 1, 0),
			testenv.XDPPacketWords(0x7fffffff, 1, 0, 0),
			make([]byte, minXDPPacketBytes),
		},
	}})
}

func TestResolutionDiffStrings(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectSubprogramABI)
	t.Parallel()
	makeStrPkt := func(in, prefix string) []byte {
		pkt := make([]byte, 16)
		pkt[0] = byte(len(in))
		pkt[1] = byte(len(prefix))
		copy(pkt[2:10], in)
		copy(pkt[10:14], prefix)
		return pkt
	}
	runCases(t, []testCase{{
		source: "testdata/stdlib.go",
		entry:  "StdlibStringVectors",
		fn:     fixtures.StdlibStringVectors,
		inputs: []any{
			makeStrPkt("hello", ""),
			makeStrPkt("rq:", "rq:"),
			makeStrPkt("rq:ok123", "rq:"),
			makeStrPkt("no:ok123", "rq:"),
			makeStrPkt("rq", "rq:x"),
			makeStrPkt("ñandú", "ñ"),
			makeStrPkt("\xff\xfe\xfd\x01", "\xff\xfe"),
			make([]byte, minXDPPacketBytes),
		},
	}})
}

func TestResolutionDiffEffects(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectSubprogramABI)
	t.Parallel()
	runCases(t, []testCase{{
		source: "testdata/memory.go",
		entry:  "EffectsDeferredMutation",
		fn:     fixtures.EffectsDeferredMutation,
		inputs: []any{
			make([]byte, minXDPPacketBytes),
			make([]byte, 16),
			make([]byte, 32),
			make([]byte, 64),
		},
	}})
}

func extractKernelTxtarModule(t *testing.T, archivePath string) string {
	t.Helper()
	repoRoot, err := testenv.RepositoryRoot()
	if err != nil {
		t.Fatalf("find repository root: %v", err)
	}
	ar, err := txtar.ParseFile(archivePath)
	if err != nil {
		t.Fatalf("parse %s: %v", archivePath, err)
	}
	root := t.TempDir()
	for _, f := range ar.Files {
		dst := filepath.Join(root, filepath.FromSlash(f.Name))
		if err := os.MkdirAll(filepath.Dir(dst), 0o700); err != nil {
			t.Fatalf("mkdir %s: %v", filepath.Dir(dst), err)
		}
		content := strings.ReplaceAll(string(f.Data), "__RURAQ_ROOT__", filepath.ToSlash(repoRoot))
		if err := os.WriteFile(dst, []byte(content), 0o600); err != nil {
			t.Fatalf("write %s: %v", dst, err)
		}
	}
	rootSum, err := os.ReadFile(filepath.Join(repoRoot, "go.sum"))
	if err != nil {
		t.Fatalf("read repository go.sum: %v", err)
	}
	if err := os.WriteFile(filepath.Join(root, "app", "go.sum"), rootSum, 0o600); err != nil {
		t.Fatalf("write app/go.sum: %v", err)
	}
	return filepath.Join(root, "app")
}

func TestInteropABI(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectSubprogramABI)
	t.Parallel()
	testenv.RequireKernel(t)

	appDir := extractKernelTxtarModule(t, filepath.Join("obj", "testdata", "interop_abi.txtar"))

	t.Run("rodata_override", func(t *testing.T) {
		object, err := internal.CompileObject(filepath.Join(appDir, "rodataapp", "app.go"), "RodataOverride", ebpf.XDP, &internal.Options{
			License: "GPL",
		})
		if err != nil {
			t.Fatalf("compile rodata_override: %v", err)
		}
		testenv.RecordKernelObject(t, object, "RodataOverride")

		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		testenv.RecordCollection(t, spec)

		maxBurst, ok := spec.Variables["MaxBurst"]
		if !ok || maxBurst == nil {
			t.Fatal("spec.Variables missing MaxBurst")
		}
		if maxBurst.SectionName != ".rodata" {
			t.Fatalf("MaxBurst section = %q, want .rodata", maxBurst.SectionName)
		}
		var defaultVal uint32
		if err := maxBurst.Get(&defaultVal); err != nil {
			t.Fatalf("MaxBurst.Get: %v", err)
		}
		if defaultVal != 32 {
			t.Fatalf("MaxBurst compile-time default = %d, want 32", defaultVal)
		}
		if err := maxBurst.Set(uint32(99)); err != nil {
			t.Fatalf("MaxBurst.Set(99): %v", err)
		}

		col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
		testenv.RecordVerifierOutcome(t, err)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP loading unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load rodata_override collection:\n%s", testenv.FormatKernelLoadError(err))
		}
		t.Cleanup(col.Close)

		prog := col.Programs["RodataOverride"]
		if prog == nil {
			t.Fatal("missing RodataOverride program in loaded collection")
		}
		testenv.RecordVerifierStats(t, "RodataOverride", prog)

		action, out, err := testenv.ProgramTest(t, prog, testenv.XDPPacketWords(0, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN: %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action = %d, want %d (XDP_PASS)", action, testenv.XDPPass)
		}
		if got := binary.LittleEndian.Uint32(out[:4]); got != 99 {
			t.Fatalf("datapath observed MaxBurst = %d, want overridden value 99 (default was 32)", got)
		}
	})

	t.Run("rodata_composite_override", func(t *testing.T) {
		object, err := internal.CompileObject(filepath.Join(appDir, "rodatacomposite", "app.go"), "RodataCompositeOverride", ebpf.XDP, &internal.Options{
			License: "GPL",
		})
		if err != nil {
			t.Fatalf("compile rodata_composite_override: %v", err)
		}
		testenv.RecordKernelObject(t, object, "RodataCompositeOverride")

		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		testenv.RecordCollection(t, spec)

		portsVar := spec.Variables["AllowedPorts"]
		if portsVar == nil || portsVar.SectionName != ".rodata" {
			t.Fatalf("AllowedPorts variable = %+v, want .rodata variable", portsVar)
		}
		var defaultPorts [4]uint16
		if err := portsVar.Get(&defaultPorts); err != nil {
			t.Fatalf("AllowedPorts.Get: %v", err)
		}
		if defaultPorts != [4]uint16{80, 443, 8080, 8443} {
			t.Fatalf("AllowedPorts default = %v, want [80 443 8080 8443]", defaultPorts)
		}
		if err := portsVar.Set([4]uint16{9000, 9001, 9002, 9003}); err != nil {
			t.Fatalf("AllowedPorts.Set: %v", err)
		}

		type netConfig struct {
			Limit uint32
			Debug bool
			Pad   [3]byte
		}
		cfgVar := spec.Variables["Cfg"]
		if cfgVar == nil || cfgVar.SectionName != ".rodata" {
			t.Fatalf("Cfg variable = %+v, want .rodata variable", cfgVar)
		}
		var defaultCfg netConfig
		if err := cfgVar.Get(&defaultCfg); err != nil {
			t.Fatalf("Cfg.Get: %v", err)
		}
		if defaultCfg.Limit != 32 || defaultCfg.Debug {
			t.Fatalf("Cfg default = %+v, want {Limit:32 Debug:false}", defaultCfg)
		}
		if err := cfgVar.Set(netConfig{Limit: 77, Debug: true}); err != nil {
			t.Fatalf("Cfg.Set: %v", err)
		}

		col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
		testenv.RecordVerifierOutcome(t, err)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP loading unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load rodata_composite_override collection:\n%s", testenv.FormatKernelLoadError(err))
		}
		t.Cleanup(col.Close)

		prog := col.Programs["RodataCompositeOverride"]
		if prog == nil {
			t.Fatal("missing RodataCompositeOverride program in loaded collection")
		}
		testenv.RecordVerifierStats(t, "RodataCompositeOverride", prog)

		// Pass pkt[0] = 2 so dynamic index selects AllowedPorts[2] (overridden to 9002).
		action, out, err := testenv.ProgramTest(t, prog, testenv.XDPPacketWords(2, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN: %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action = %d, want %d (XDP_PASS)", action, testenv.XDPPass)
		}
		if got := binary.LittleEndian.Uint32(out[0:4]); got != 9001 {
			t.Errorf("AllowedPorts[1] = %d, want overridden 9001 (default 443)", got)
		}
		if got := binary.LittleEndian.Uint32(out[4:8]); got != 9002 {
			t.Errorf("AllowedPorts[2] = %d, want overridden 9002 (default 8080)", got)
		}
		if got := binary.LittleEndian.Uint32(out[8:12]); got != 77 {
			t.Errorf("Cfg.Limit = %d, want overridden 77 (default 32)", got)
		}
		if got := binary.LittleEndian.Uint32(out[12:16]); got != 1 {
			t.Errorf("Cfg.Debug = %d, want overridden 1 (default 0)", got)
		}
	})

	t.Run("pinned_lru_map", func(t *testing.T) {
		object, err := internal.CompileObject(filepath.Join(appDir, "pinapp", "app.go"), "PinnedLRU", ebpf.XDP, &internal.Options{
			License: "GPL",
		})
		if err != nil {
			t.Fatalf("compile pinned_lru_map: %v", err)
		}
		testenv.RecordKernelObject(t, object, "PinnedLRU")

		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		flowsSpec := spec.Maps["Flows"]
		if flowsSpec == nil {
			t.Fatal("missing Flows map in compiled spec")
		}
		if flowsSpec.Type != ebpf.LRUHash || flowsSpec.Pinning != ebpf.PinByName {
			t.Fatalf("Flows spec = (type=%v, pinning=%v), want (LRUHash, PinByName)", flowsSpec.Type, flowsSpec.Pinning)
		}

		isolated := isa.IsolateSingleProgramSpec(spec, "PinnedLRU")
		if got := isolated.Maps["Flows"].Pinning; got != ebpf.PinNone {
			t.Fatalf("isolated Flows pinning = %v, want PinNone", got)
		}
		testenv.RecordCollection(t, isolated)

		col, err := ebpf.NewCollectionWithOptions(isolated, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
		testenv.RecordVerifierOutcome(t, err)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP loading unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load pinned_lru_map collection:\n%s", testenv.FormatKernelLoadError(err))
		}
		t.Cleanup(col.Close)

		prog := col.Programs["PinnedLRU"]
		if prog == nil {
			t.Fatal("missing PinnedLRU program in loaded collection")
		}
		testenv.RecordVerifierStats(t, "PinnedLRU", prog)

		for wantCount := uint32(1); wantCount <= 2; wantCount++ {
			action, out, err := testenv.ProgramTest(t, prog, testenv.XDPPacketWords(7, 0, 0, 0))
			if err != nil {
				t.Fatalf("BPF_PROG_TEST_RUN #%d: %v", wantCount, err)
			}
			if action != testenv.XDPPass {
				t.Fatalf("run #%d XDP action = %d, want %d", wantCount, action, testenv.XDPPass)
			}
			if got := binary.LittleEndian.Uint32(out[4:8]); got != wantCount {
				t.Fatalf("run #%d packet count = %d, want %d", wantCount, got, wantCount)
			}
		}

		type flowRecord struct {
			Count uint64
			Tag   uint32
			Flags uint32
		}
		var rec flowRecord
		if err := col.Maps["Flows"].Lookup(uint32(7), &rec); err != nil {
			t.Fatalf("Flows.Lookup(7): %v", err)
		}
		if rec.Count != 2 || rec.Tag != 0x55aa {
			t.Fatalf("Flows[7] = %+v, want {Count:2 Tag:0x55aa Flags:0}", rec)
		}
	})

	t.Run("export_library_text", func(t *testing.T) {
		objs, err := internal.CompilePackageELFs(appDir, []string{"./lib1"}, "", &internal.Options{
			License: "GPL",
		})
		if err != nil {
			t.Fatalf("CompilePackageELFs(lib1): %v", err)
		}
		if len(objs) != 1 || !objs[0].Library {
			t.Fatalf("CompilePackageELFs(lib1) = %d objects (library=%v), want 1 library object", len(objs), len(objs) > 0 && objs[0].Library)
		}
		raw := objs[0].Object
		testenv.RecordKernelObject(t, raw, "EvalPacket")

		ef, err := elf.NewFile(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("elf.NewFile: %v", err)
		}
		t.Cleanup(func() { _ = ef.Close() })

		if ef.Section(".text") == nil {
			t.Fatal("missing .text section in export library ELF")
		}
		symtab := ef.Section(".symtab")
		if symtab == nil {
			t.Fatal("missing .symtab section in export library ELF")
		}
		shInfo := symtab.Info
		syms, err := ef.Symbols()
		if err != nil {
			t.Fatalf("ef.Symbols: %v", err)
		}
		var sawGlobalExport bool
		var localMixSym elf.Symbol
		var sawLocalMix bool
		for i, sym := range syms {
			idx := uint32(i + 1)
			bind := elf.ST_BIND(sym.Info)
			typ := elf.ST_TYPE(sym.Info)
			if bind == elf.STB_LOCAL && idx >= shInfo {
				t.Errorf("local symbol %q at index %d >= sh_info %d", sym.Name, idx, shInfo)
			}
			if bind != elf.STB_LOCAL && idx < shInfo {
				t.Errorf("non-local symbol %q at index %d < sh_info %d", sym.Name, idx, shInfo)
			}
			if sym.Name == "EvalPacket" && bind == elf.STB_GLOBAL && typ == elf.STT_FUNC && sym.Size > 0 && idx >= shInfo {
				sawGlobalExport = true
			}
			if strings.Contains(sym.Name, "mix") && bind == elf.STB_LOCAL && typ == elf.STT_FUNC && sym.Size > 0 && idx < shInfo {
				localMixSym = sym
				sawLocalMix = true
			}
		}
		if !sawGlobalExport {
			t.Fatal("missing STB_GLOBAL STT_FUNC EvalPacket >= sh_info")
		}
		if !sawLocalMix {
			t.Fatal("missing STB_LOCAL STT_FUNC mix helper < sh_info")
		}

		btfSpec, extInfo, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("btf.LoadSpecAndExtInfosFromReader: %v", err)
		}
		var fnExport *btf.Func
		if err := btfSpec.TypeByName("EvalPacket", &fnExport); err != nil || fnExport.Linkage != btf.GlobalFunc {
			t.Fatalf("BTF EvalPacket = (%+v, %v), want GlobalFunc", fnExport, err)
		}
		textFuncs, textLines, _ := extInfo.Section(".text")
		if len(textFuncs) < 2 || len(textLines) == 0 {
			t.Fatalf(".BTF.ext .text records = (funcs=%d, lines=%d), want >=2 funcs and >=1 line", len(textFuncs), len(textLines))
		}
		var fnMix *btf.Func
		for _, f := range textFuncs {
			if f.Offset.Bytes() == localMixSym.Value {
				fnMix = f.Func
				break
			}
		}
		if fnMix == nil || fnMix.Linkage != btf.StaticFunc {
			t.Fatalf("BTF func_info at .text+%d (%s) = %+v, want StaticFunc", localMixSym.Value, localMixSym.Name, fnMix)
		}

		collSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		if len(collSpec.Programs) != 0 {
			t.Fatalf("expected 0 hook programs in .text-only library, got %d", len(collSpec.Programs))
		}

		btfSec := ef.Section(".BTF")
		if btfSec == nil {
			t.Fatal("missing .BTF section in export library ELF")
		}
		btfBytes, err := btfSec.Data()
		if err != nil {
			t.Fatalf("read .BTF section: %v", err)
		}
		handle, err := btf.NewHandleFromRawBTF(btfBytes)
		if err != nil && !errors.Is(err, btf.ErrNotSupported) {
			if testenv.PermissionUnavailable(err) {
				t.Fatalf("kernel BTF loading unavailable in the enabled integration job: %v", err)
			}
			t.Fatalf("kernel rejected export library .BTF via BPF_BTF_LOAD: %v", err)
		}
		if handle != nil {
			t.Cleanup(func() { _ = handle.Close() })
		}
	})
}

func TestIterNumLoops(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectControlFlow)
	t.Parallel()
	testenv.RequireKernel(t)

	kernelBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	if !check.HasIterNumBTF(kernelBTF, ebpf.XDP) {
		testenv.SkipUnsupported(t, "kfunc:bpf_iter_num", "kernel does not support bpf_iter_num")
	}

	srcPath := filepath.Join("testdata", "control.go")

	loadProg := func(t *testing.T, entry string) *ebpf.Program {
		t.Helper()
		raw, err := internal.CompileObject(srcPath, entry, ebpf.XDP, &internal.Options{
			License:   "GPL",
			KernelBTF: kernelBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(%s): %v", entry, err)
		}
		testenv.RecordKernelObject(t, raw, entry)
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader(%s): %v", entry, err)
		}
		testenv.RecordCollection(t, spec)
		col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
		testenv.RecordVerifierOutcome(t, err)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP loading unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load %s:\n%s", entry, testenv.FormatKernelLoadError(err))
		}
		t.Cleanup(col.Close)
		prog := col.Programs[entry]
		if prog == nil {
			t.Fatalf("missing program %q in loaded collection", entry)
		}
		testenv.RecordVerifierStats(t, entry, prog)
		return prog
	}

	t.Run("sum_50k", func(t *testing.T) {
		prog := loadProg(t, "IterNumSum50K")
		action, out, err := testenv.ProgramTest(t, prog, testenv.XDPPacketWords(0, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN: %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action = %d, want %d (XDP_PASS)", action, testenv.XDPPass)
		}
		const want uint64 = 49_999 * 50_000 / 2
		if got := binary.LittleEndian.Uint64(out[0:8]); got != want {
			t.Fatalf("sum(0..49999) = %d, want %d", got, want)
		}
	})

	t.Run("break_and_defer", func(t *testing.T) {
		prog := loadProg(t, "IterNumBreakDefer")

		// Case 1: limit = 50_000 hits break at i == 10_000, destroys iterator, runs defer.
		action, out, err := testenv.ProgramTest(t, prog, testenv.XDPPacketWords(50_000, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN(50000): %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action(50000) = %d, want %d", action, testenv.XDPPass)
		}
		const wantBreak uint32 = 9_999 * 10_000 / 2
		if got := binary.LittleEndian.Uint32(out[4:8]); got != wantBreak {
			t.Fatalf("break sum = %d, want %d", got, wantBreak)
		}
		if got := binary.LittleEndian.Uint32(out[8:12]); got != 0xdeadbeef {
			t.Fatalf("defer sentinel = %#x, want 0xdeadbeef", got)
		}

		// Case 2: limit = 200 completes normally, destroys iterator, runs defer.
		action, out, err = testenv.ProgramTest(t, prog, testenv.XDPPacketWords(200, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN(200): %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action(200) = %d, want %d", action, testenv.XDPPass)
		}
		const wantFull uint32 = 199 * 200 / 2
		if got := binary.LittleEndian.Uint32(out[4:8]); got != wantFull {
			t.Fatalf("full sum = %d, want %d", got, wantFull)
		}
		if got := binary.LittleEndian.Uint32(out[8:12]); got != 0xdeadbeef {
			t.Fatalf("defer sentinel = %#x, want 0xdeadbeef", got)
		}
	})
}

func TestIterNumHybrid(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectControlFlow)
	t.Parallel()
	testenv.RequireKernel(t)

	srcPath := filepath.Join("testdata", "control.go")

	loadProg := func(t *testing.T, entry string, kbtf *btf.Spec) *ebpf.Program {
		t.Helper()
		raw, err := internal.CompileObject(srcPath, entry, ebpf.XDP, &internal.Options{
			License:   "GPL",
			KernelBTF: kbtf,
		})
		if err != nil {
			t.Fatalf("CompileObject(%s): %v", entry, err)
		}
		testenv.RecordKernelObject(t, raw, entry)
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader(%s): %v", entry, err)
		}
		testenv.RecordCollection(t, spec)
		col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
		testenv.RecordVerifierOutcome(t, err)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP loading unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load %s:\n%s", entry, testenv.FormatKernelLoadError(err))
		}
		t.Cleanup(col.Close)
		prog := col.Programs[entry]
		if prog == nil {
			t.Fatalf("missing program %q in loaded collection", entry)
		}
		testenv.RecordVerifierStats(t, entry, prog)
		return prog
	}

	t.Run("classic_fallback_5_15", func(t *testing.T) {
		prog := loadProg(t, "HybridClassicSmall", nil)
		action, out, err := testenv.ProgramTest(t, prog, testenv.XDPPacketWords(0, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN: %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action = %d, want %d", action, testenv.XDPPass)
		}
		const want uint64 = 31 * 32 / 2
		if got := binary.LittleEndian.Uint64(out[0:8]); got != want {
			t.Fatalf("sum(0..31) = %d, want %d", got, want)
		}
	})

	t.Run("iternum_6_4_plus", func(t *testing.T) {
		kernelBTF, err := testenv.KernelBTF()
		if err != nil {
			testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
		}
		if !check.HasIterNumBTF(kernelBTF, ebpf.XDP) {
			testenv.SkipUnsupported(t, "kfunc:bpf_iter_num", "kernel does not support bpf_iter_num")
		}

		largeProg := loadProg(t, "HybridLargeIterNum", kernelBTF)
		action, out, err := testenv.ProgramTest(t, largeProg, testenv.XDPPacketWords(0, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN(large): %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action(large) = %d, want %d", action, testenv.XDPPass)
		}
		const wantLarge uint64 = 49_999 * 50_000 / 2
		if got := binary.LittleEndian.Uint64(out[0:8]); got != wantLarge {
			t.Fatalf("sum(0..49999) = %d, want %d", got, wantLarge)
		}

		dynProg := loadProg(t, "HybridDynamicBreakDefer", kernelBTF)
		action, out, err = testenv.ProgramTest(t, dynProg, testenv.XDPPacketWords(40_000, 0, 0, 0))
		if err != nil {
			t.Fatalf("BPF_PROG_TEST_RUN(dynamic): %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action(dynamic) = %d, want %d", action, testenv.XDPPass)
		}
		const wantBreak uint32 = 7_999 * 8_000 / 2
		if got := binary.LittleEndian.Uint32(out[4:8]); got != wantBreak {
			t.Fatalf("break sum = %d, want %d", got, wantBreak)
		}
		if got := binary.LittleEndian.Uint32(out[8:12]); got != 0xcafebabe {
			t.Fatalf("defer sentinel = %#x, want 0xcafebabe", got)
		}
	})
}

func TestPortableHelperBaseline(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectControlFlow)
	t.Parallel()
	testenv.RequireKernel(t)

	kernelBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}

	ar, err := txtar.ParseFile(filepath.Join("testdata", "packages.txtar"))
	if err != nil {
		t.Fatalf("parse packages.txtar: %v", err)
	}
	var portableSrc []byte
	for _, f := range ar.Files {
		if f.Name == "portable/portable.go" {
			portableSrc = f.Data
			break
		}
	}
	if len(portableSrc) == 0 {
		t.Fatal("packages.txtar missing portable/portable.go")
	}
	absDir, err := filepath.Abs("testdata")
	if err != nil {
		t.Fatalf("abs testdata: %v", err)
	}
	dirEntries, err := os.ReadDir(absDir)
	if err != nil {
		t.Fatalf("readdir testdata: %v", err)
	}
	ov := make(map[string][]byte, len(dirEntries))
	for _, e := range dirEntries {
		if filepath.Ext(e.Name()) == ".go" {
			ov[filepath.Join(absDir, e.Name())] = []byte("package portable\n")
		}
	}
	ov[filepath.Join(absDir, "async.go")] = portableSrc

	c := internal.NewCompiler("ruraq.dev")
	pkgs, err := c.CompilePackages(absDir, []string{"."}, "", false, &internal.Options{
		License:    "GPL",
		KernelBTF:  kernelBTF,
		EnableCORE: true,
		Overlay:    ov,
	})
	if err != nil {
		t.Fatalf("CompilePackages(portable): %v", err)
	}
	if len(pkgs) != 1 || len(pkgs[0].Objects) != 1 {
		t.Fatalf("unexpected compiled object count: %d", len(pkgs))
	}
	raw := pkgs[0].Objects[0].Object
	testenv.RecordKernelObject(t, raw, "KprobeCookieAndIP")
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	testenv.RecordCollection(t, spec)
	col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
		Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
	})
	testenv.RecordVerifierOutcome(t, err)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel loading unavailable: %v", err)
	}
	if err != nil {
		t.Fatalf("load portable baseline collection:\n%s", testenv.FormatKernelLoadError(err))
	}
	defer col.Close()
	for _, name := range []string{
		"KprobeCookieAndIP",
		"TracepointCookieAndTaskRegs",
		"PerfEventCookie",
		"CgroupNetnsCookie",
		"SockOpsNetnsAndOpt",
		"SockOptDelegate",
		"SKRedirectUnix",
		"TraceCharPrint",
	} {
		prog := col.Programs[name]
		if prog == nil {
			t.Fatalf("missing loaded program %q", name)
		}
		testenv.RecordVerifierStats(t, name, prog)
	}
}

func TestBPFLoopVprintkAndUserRingBuf(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectControlFlow)
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	target := isa.TargetForBTF(hostBTF)
	if !target.HasBPFLoop || !target.HasUserRingBuf {
		testenv.SkipUnavailable(t, "host kernel lacks bpf_loop or USER_RINGBUF capabilities (HasBPFLoop=%v HasUserRingBuf=%v)", target.HasBPFLoop, target.HasUserRingBuf)
	}

	loadXDP := func(file, entry string) (*ebpf.Collection, *ebpf.Program) {
		t.Helper()
		elfBytes, err := testCompileObject(file, entry, ebpf.XDP, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(%s:%s): %v", file, entry, err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elfBytes))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader(%s): %v", entry, err)
		}
		col, err := ebpf.NewCollection(spec)
		if err != nil {
			var ve *ebpf.VerifierError
			if errors.As(err, &ve) {
				t.Fatalf("verifier rejected %s:\n%+v", entry, ve)
			}
			t.Fatalf("ebpf.NewCollection(%s): %v", entry, err)
		}
		t.Cleanup(col.Close)
		prog := col.Programs[entry]
		if prog == nil {
			t.Fatalf("missing loaded program %q", entry)
		}
		testenv.RecordVerifierStats(t, entry, prog)
		return col, prog
	}

	// Live BPF_PROG_TEST_RUN of bpf_loop (500-iter bound + early break).
	_, loopProg := loadXDP("testdata/control.go", "BPFLoopLargeSum")
	pkt := make([]byte, minXDPPacketBytes)
	binary.LittleEndian.PutUint32(pkt[0:4], 200)
	binary.LittleEndian.PutUint32(pkt[4:8], 10)
	ret, out, err := loopProg.Test(pkt)
	if err != nil {
		t.Fatalf("BPFLoopLargeSum.Test: %v", err)
	}
	if ret != 2 { // XDP_PASS
		t.Fatalf("BPFLoopLargeSum ret = %d, want 2", ret)
	}
	if got := binary.LittleEndian.Uint32(out[8:12]); got != 45 {
		t.Fatalf("BPFLoopLargeSum sum(0..9) = %d, want 45", got)
	}

	// Live BPF_PROG_TEST_RUN of TAITime + bpf_trace_vprintk (>3 integer args).
	_, taiProg := loadXDP("testdata/tracing.go", "TraceTAITimeAndVprintk")
	taiPkt := make([]byte, minXDPPacketBytes)
	ret, out, err = taiProg.Test(taiPkt)
	if err != nil || ret != 2 {
		t.Fatalf("TraceTAITimeAndVprintk.Test = (%d, %v), want (2, nil)", ret, err)
	}
	if got := binary.LittleEndian.Uint64(out[0:8]); got == 0 {
		t.Fatalf("TraceTAITimeAndVprintk returned 0 TAI timestamp")
	}

	// Live kernel verifier check for BPF_MAP_TYPE_USER_RINGBUF + bpf_user_ringbuf_drain.
	_, urbProg := loadXDP("testdata/maps.go", "DrainUserCommands")
	urbPkt := make([]byte, minXDPPacketBytes)
	ret, out, err = urbProg.Test(urbPkt)
	if err != nil || ret != 2 {
		t.Fatalf("DrainUserCommands.Test = (%d, %v), want (2, nil)", ret, err)
	}
	if got := binary.LittleEndian.Uint32(out[0:4]); got != 0 {
		t.Fatalf("DrainUserCommands empty ring sum = %d, want 0", got)
	}
}

func TestELFTracepointAttach(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracepoint)
	testenv.RequireKernel(t)

	object, err := kernelTestObject(t, kernelProgramArtifact{
		source: "internal/testdata/tracing.go",
		entry:  "TracepointRingbufEvent",
		kind:   ebpf.TracePoint,
	}, &internal.Options{
		License: "GPL",
		Section: "tracepoint/sched/sched_process_exec",
	})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("load ELF object through Cilium: %v", err)
	}
	collection, err := ebpf.NewCollection(spec)
	testenv.RecordVerifierOutcome(t, err)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel program loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load recovered collection: %v", err)
	}
	t.Cleanup(func() { collection.Close() })

	attachment, err := link.Tracepoint("syscalls", "sys_enter_execve", collection.Programs["TracepointRingbufEvent"], nil)
	if testenv.PermissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
		t.Fatalf("tracepoint attachment is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer attachment.Close()

	reader, err := ringbuf.NewReader(collection.Maps["HelloEvents"])
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("tracepoint event reading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer reader.Close()

	command := exec.Command("true")
	if err := command.Start(); err != nil {
		t.Fatalf("start tracepoint trigger: %v", err)
	}
	wantPID := uint32(command.Process.Pid)
	if err := command.Wait(); err != nil {
		t.Fatalf("wait for tracepoint trigger: %v", err)
	}
	testenv.ReadSingleKernelTraceEvent(t, reader, testenv.KernelTraceEvent{PID: wantPID, Kind: 2, Value: 0x48454c4c4f})
}

func kernelTestCLIObject(t *testing.T) ([]byte, error) {
	t.Helper()
	const source = "internal/testdata/network.go"
	const entry = "XDPFilterMarker"
	path := filepath.Join(t.TempDir(), "filter.bpf.o")
	root, err := testenv.RepositoryRoot()
	if err != nil {
		return nil, err
	}
	started := time.Now()
	command := exec.CommandContext(t.Context(), "go", "tool", "ruraq", "build",
		"-elf-only", "-entry="+entry, "-o="+path, "./"+source)
	command.Dir = root
	if output, err := command.CombinedOutput(); err != nil {
		testenv.RecordCompileOutcome(t, testenv.CompileOutcomeError)
		return nil, fmt.Errorf("run go tool ruraq build: %w\n%s", err, output)
	}
	testenv.RecordCompileOutcome(t, testenv.CompileOutcomeAccepted)
	testenv.LogKernelPhase(t, "cli-compile", entry, time.Since(started))
	object, err := os.ReadFile(path)
	if err != nil {
		return nil, internal.WrapError(fmt.Sprintf("read %s CLI ELF", entry), err)
	}
	testenv.RecordKernelObject(t, object, entry)
	testenv.RecordKernelObjectRoute(t, "cli")
	testenv.RecordKernelObjectSource(t, source)
	return object, nil
}

func TestELFXDPSourceParity(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramXDP)
	testenv.RequireKernel(t)

	artifact, err := kernelTestCLIObject(t)
	if err != nil {
		t.Fatal(err)
	}
	collectionSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(artifact))
	if err != nil {
		t.Fatalf("read XDP artifact: %v", err)
	}
	testenv.RecordCollection(t, collectionSpec)
	artifactSpec := collectionSpec.Programs["XDPFilterMarker"]
	if artifactSpec == nil {
		t.Fatal("XDP artifact has no XDPFilterMarker program")
	}
	artifactProgram, err := ebpf.NewProgram(artifactSpec)
	testenv.RecordVerifierOutcome(t, err)
	if err != nil {
		t.Fatalf("load XDP artifact: %v", err)
	}
	t.Cleanup(func() { _ = artifactProgram.Close() })

	sourceSpec, err := internal.TestCompileFile("testdata/network.go", "XDPFilterMarker", ebpf.XDP)
	if err != nil {
		t.Fatalf("compile XDP source: %v", err)
	}
	sourceSpec.License = "GPL"
	sourceProgram, err := ebpf.NewProgram(sourceSpec)
	testenv.RecordVerifierOutcome(t, err)
	if err != nil {
		t.Fatalf("load direct source program: %v", err)
	}
	t.Cleanup(func() { _ = sourceProgram.Close() })

	matching := make([]byte, 18)
	binary.LittleEndian.PutUint32(matching[14:], 0x12345678)
	for _, test := range []struct {
		name   string
		packet []byte
		want   uint32
	}{
		{name: "truncated", packet: make([]byte, 14), want: testenv.XDPDrop},
		{name: "matching marker", packet: matching, want: testenv.XDPPass},
	} {
		t.Run(test.name, func(t *testing.T) {
			artifactAction, artifactOutput, err := testenv.ProgramTest(t, artifactProgram, testenv.NetworkTestRunPacket(test.packet))
			if err != nil {
				t.Fatalf("run AOT artifact: %v", err)
			}
			sourceAction, sourceOutput, err := testenv.ProgramTest(t, sourceProgram, testenv.NetworkTestRunPacket(test.packet))
			if err != nil {
				t.Fatalf("run direct source: %v", err)
			}
			if artifactAction != test.want || sourceAction != test.want || artifactAction != sourceAction {
				t.Errorf("AOT/source actions = %d/%d, want %d", artifactAction, sourceAction, test.want)
			}
			wantPacket := testenv.NetworkTestRunPacket(test.packet)
			if !bytes.Equal(artifactOutput, wantPacket) || !bytes.Equal(sourceOutput, wantPacket) {
				t.Errorf("AOT/source packet output = %x/%x, want unchanged %x", artifactOutput, sourceOutput, wantPacket)
			}
		})
	}
}

func TestHooksTracepointEvents(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracepoint)
	testenv.RequireKernel(t)

	// Tracepoint return values are not exposed by test-run. These entries have
	// observable event effects checked by the map and ring-buffer tests below.
	tests := []struct {
		file  string
		entry string
	}{
		{file: "internal/testdata/tracing.go", entry: "TracepointRingbufEvent"},
		{file: "internal/testdata/tracing.go", entry: "TracepointProcessEvent"},
	}
	programs := make(map[string]*ebpf.Program, len(tests))
	var processCollection *ebpf.Collection
	for _, test := range tests {
		var program *ebpf.Program
		var err error
		if test.entry == "TracepointRingbufEvent" || test.entry == "TracepointProcessEvent" {
			collection, loadErr := kernelTestCollection(t, test.file, test.entry, ebpf.TracePoint)
			err = loadErr
			if err == nil {
				program = collection.Programs[test.entry]
			}
			if test.entry == "TracepointProcessEvent" {
				processCollection = collection
			}
		} else {
			program, err = kernelTestProgram(t, test.file, test.entry, ebpf.TracePoint, ebpf.ProgramOptions{})
		}
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel program loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("prepare %s: %v", test.entry, err)
		}
		programs[test.entry] = program
	}

	attachment, err := link.Tracepoint("syscalls", "sys_enter_execve", programs["TracepointProcessEvent"], nil)
	if testenv.PermissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
		t.Fatalf("tracepoint attachment is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer attachment.Close()
	reader, err := ringbuf.NewReader(processCollection.Maps["ProcessEvents"])
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("tracepoint event reading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer reader.Close()

	command := exec.Command("true")
	if err := command.Start(); err != nil {
		t.Fatalf("start tracepoint trigger: %v", err)
	}
	wantPID := uint32(command.Process.Pid)
	if err := command.Wait(); err != nil {
		t.Fatalf("wait for tracepoint trigger: %v", err)
	}
	testenv.ReadSingleKernelTraceEvent(t, reader, testenv.KernelTraceEvent{PID: wantPID, Kind: 3, Value: 0x50524f43455353})
}

func TestHooksWritableRawTracepoint(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracepoint)
	testenv.RequireKernel(t)
	if err := features.HaveProgramType(ebpf.RawTracepointWritable); err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) {
			testenv.SkipUnsupported(t, "raw_tp.w/bpf_test_finish", "writable raw tracepoints are unavailable: %v", err)
		}
		t.Fatal(err)
	}
	const entry = "TracepointTestFinish"
	collection, err := kernelTestCollection(t, "internal/testdata/tracing.go", entry, ebpf.RawTracepointWritable)
	if err != nil {
		t.Fatal(err)
	}
	filter, err := kernelTestProgram(t, "internal/testdata/network.go", "SocketTrim", ebpf.SocketFilter, ebpf.ProgramOptions{})
	if err != nil {
		t.Fatal(err)
	}
	packet := tcUDPFrame([4]byte{127, 0, 0, 1}, 7777, [4]byte{127, 0, 0, 1}, 8888)
	run := func(wantStatus int) {
		t.Helper()
		// The test prefix of union bpf_attr ends at duration. Calling SYS_BPF
		// directly preserves a positive syscall return separately from Retval.
		attr := struct {
			ProgFD, Retval, DataSizeIn, DataSizeOut uint32
			DataIn, DataOut                         uint64
			Repeat, Duration                        uint32
		}{ProgFD: uint32(filter.FD()), DataSizeIn: uint32(len(packet)), DataIn: pointerValue(packet), Repeat: 1}
		status, err := bpfSyscall(unix.BPF_PROG_TEST_RUN, unsafe.Pointer(&attr), unsafe.Sizeof(attr))
		runtime.KeepAlive(packet)
		if err != nil || status != wantStatus {
			t.Errorf("BPF_PROG_TEST_RUN status = %d, error = %v, want %d", status, err, wantStatus)
		}
		// SocketTrim returns half of the 28-byte IP packet.
		if attr.Retval != 14 {
			t.Errorf("socket filter returned %d, want 14", attr.Retval)
		}
	}
	run(0)
	attachment, err := link.AttachRawTracepoint(link.RawTracepointOptions{
		Name: "bpf_test_finish", Program: collection.Programs[entry],
	})
	if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.ENOENT) {
		testenv.SkipUnsupported(t, "raw_tp.w/bpf_test_finish", "writable bpf_test_finish is unavailable: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	run(0)
	if err := attachment.Close(); err != nil {
		t.Fatal(err)
	}
	run(0)
}

func TestHooksRawTracepointSyscallNumber(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracepoint)
	testenv.RequireKernel(t)

	const entry = "TracepointSyscallNumber"
	collection, err := kernelTestCollection(t, "internal/testdata/tracing.go", entry, ebpf.RawTracepoint)
	if err != nil {
		t.Fatalf("load raw tracepoint: %v", err)
	}
	samples := collection.Maps["SyscallSamples"]
	if samples == nil {
		t.Fatal("raw tracepoint collection lacks SyscallSamples")
	}
	if err := samples.Put(uint32(0), int64(os.Getpid())); err != nil {
		t.Fatalf("set raw tracepoint PID filter: %v", err)
	}

	attachment, err := link.AttachRawTracepoint(link.RawTracepointOptions{
		Name:    "sys_enter",
		Program: collection.Programs[entry],
	})
	if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.ENOENT) {
		testenv.SkipUnsupported(t, "raw_tp/sys_enter", "raw syscall tracepoint is unavailable: %v", err)
	}
	if err != nil {
		t.Fatalf("attach raw sys_enter tracepoint: %v", err)
	}
	t.Cleanup(func() {
		if err := attachment.Close(); err != nil {
			t.Errorf("detach raw sys_enter tracepoint: %v", err)
		}
	})

	for _, test := range []struct {
		name   string
		number uintptr
	}{
		{name: "getpid", number: unix.SYS_GETPID},
		{name: "getpgid", number: unix.SYS_GETPGID},
	} {
		t.Run(test.name, func(t *testing.T) {
			const notObserved int64 = -1
			if err := samples.Put(uint32(1), int64(test.number)); err != nil {
				t.Fatalf("set syscall number filter: %v", err)
			}
			if err := samples.Put(uint32(2), notObserved); err != nil {
				t.Fatalf("reset observed syscall number: %v", err)
			}

			if _, _, errno := unix.RawSyscall(unix.SYS_GETPPID, 0, 0, 0); errno != 0 {
				t.Fatalf("trigger unrelated getppid syscall: %v", errno)
			}
			var observed int64
			if err := samples.Lookup(uint32(2), &observed); err != nil {
				t.Fatalf("read sample after unrelated syscall: %v", err)
			}
			if observed != notObserved {
				t.Fatalf("sample after unrelated syscall = %d, want %d", observed, notObserved)
			}

			if _, _, errno := unix.RawSyscall(test.number, 0, 0, 0); errno != 0 {
				t.Fatalf("trigger %s syscall: %v", test.name, errno)
			}
			if err := samples.Lookup(uint32(2), &observed); err != nil {
				t.Fatalf("read sample after %s: %v", test.name, err)
			}
			if observed != int64(test.number) {
				t.Errorf("observed syscall number = %d, want %d", observed, test.number)
			}
		})
	}
}

func TestHooksRawTracepointSyscallResult(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracepoint)
	testenv.RequireKernel(t)
	const entry = "TracepointSyscallResult"
	collection, err := kernelTestCollection(t, "internal/testdata/tracing.go", entry, ebpf.RawTracepoint,
		&internal.Options{Section: "raw_tp/sys_exit", License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	samples := collection.Maps["SyscallSamples"]
	for key, value := range []int64{int64(os.Getpid()), -int64(unix.EBADF), 1} {
		if err := samples.Put(uint32(key), value); err != nil {
			t.Fatal(err)
		}
	}
	attachment, err := link.AttachRawTracepoint(link.RawTracepointOptions{Name: "sys_exit", Program: collection.Programs[entry]})
	if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.ENOENT) {
		testenv.SkipUnsupported(t, "raw_tp/sys_exit", "attach raw sys_exit tracepoint: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer attachment.Close()
	if err := unix.Close(0x0cb0f123); !errors.Is(err, unix.EBADF) {
		t.Fatalf("close returned %v, want EBADF", err)
	}
	var observed int64
	if err := samples.Lookup(uint32(2), &observed); err != nil {
		t.Fatal(err)
	}
	if want := -int64(unix.EBADF); observed != want {
		t.Errorf("sys_exit result = %d, want %d", observed, want)
	}
}

func TestHooksTCXNetworkNamespace(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTC)
	testenv.RequireKernel(t)

	// Network namespaces are per-thread. Keep this goroutine on the isolated
	// thread until its cleanup has closed the TCX link and collection.
	runtime.LockOSThread()
	if err := unix.Unshare(unix.CLONE_NEWNET); err != nil {
		t.Fatalf("create isolated network namespace: %v", err)
	}
	if err := exec.Command("ip", "link", "set", "lo", "up").Run(); err != nil {
		t.Fatalf("bring up isolated loopback: %v", err)
	}

	collection, err := kernelTestCollection(t, "internal/testdata/network.go", "TCHook", ebpf.SchedCLS)
	if err != nil {
		t.Fatalf("load TC hook collection: %v", err)
	}

	attachment, err := link.AttachTCX(link.TCXOptions{
		Program:   collection.Programs["TCHook"],
		Attach:    ebpf.AttachTCXIngress,
		Interface: 1,
	})
	if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.EOPNOTSUPP) || errors.Is(err, unix.ENOTSUP) {
		testenv.SkipUnsupported(t, "tcx", "TCX ingress is unavailable on this kernel: %v", err)
	}
	if err != nil {
		t.Fatalf("attach TCX ingress to isolated loopback: %v", err)
	}
	t.Cleanup(func() { _ = attachment.Close() })

	server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = server.Close() })
	client, err := net.DialUDP("udp4", nil, server.LocalAddr().(*net.UDPAddr))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = client.Close() })
	if _, err := client.Write([]byte("tc-hook")); err != nil {
		t.Fatalf("send isolated loopback datagram: %v", err)
	}
	_ = server.SetReadDeadline(time.Now().Add(2 * time.Second))
	if _, _, err := server.ReadFromUDP(make([]byte, 32)); err != nil {
		t.Fatalf("receive isolated loopback datagram: %v", err)
	}
	var hits uint32
	if err := collection.Maps["TCHookHits"].Lookup(uint32(0), &hits); err != nil {
		t.Fatalf("read TC hook map: %v", err)
	}
	if hits != 1234 {
		t.Fatalf("TC hook map value = %d, want 1234", hits)
	}
}

func TestHooksXDPNetworkNamespace(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramXDP)
	testenv.RequireKernel(t)

	// The test thread stays in the disposable network namespace until exit.
	runtime.LockOSThread()
	if err := unix.Unshare(unix.CLONE_NEWNET); err != nil {
		t.Fatalf("create isolated network namespace: %v", err)
	}
	if out, err := exec.Command("ip", "link", "set", "lo", "up").CombinedOutput(); err != nil {
		t.Fatalf("bring up isolated loopback: %v\n%s", err, out)
	}
	testKernelXDPFrames(t, "lo", "lo", link.XDPGenericMode)
}

func TestHooksXDPDriverMode(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramXDP)
	testenv.RequireKernel(t)
	enterKernelTestNetNS(t)
	if output, err := exec.Command("ip", "link", "add", "xdp-source", "type", "veth", "peer", "name", "xdp-destination").CombinedOutput(); err != nil {
		if strings.Contains(string(output), "Operation not supported") || strings.Contains(string(output), "Unknown device type") {
			testenv.SkipUnavailable(t, "guest lacks a usable veth pair: %v: %s", err, output)
		}
		t.Fatalf("create veth pair: %v: %s", err, output)
	}
	for _, device := range []string{"xdp-source", "xdp-destination"} {
		if output, err := exec.Command("ip", "link", "set", device, "up").CombinedOutput(); err != nil {
			t.Fatalf("bring up %s: %v: %s", device, err, output)
		}
	}
	testKernelXDPFrames(t, "xdp-source", "xdp-destination", link.XDPDriverMode)
}

func testKernelXDPFrames(t *testing.T, sendingDevice, receivingDevice string, mode link.XDPAttachFlags) {
	t.Helper()
	source, err := net.InterfaceByName(sendingDevice)
	if err != nil {
		t.Fatal(err)
	}
	destination, err := net.InterfaceByName(receivingDevice)
	if err != nil {
		t.Fatal(err)
	}
	frame := func(marker uint32) []byte {
		packet := make([]byte, 64)
		copy(packet[:6], destination.HardwareAddr)
		copy(packet[6:12], source.HardwareAddr)
		binary.BigEndian.PutUint16(packet[12:14], 0x88b5) // Local experimental EtherType.
		binary.LittleEndian.PutUint32(packet[14:18], marker)
		return packet
	}
	passed, dropped := frame(0x12345678), frame(0x90abcdef)
	protocol := binary.NativeEndian.Uint16(passed[12:14])
	openSocket := func() int {
		t.Helper()
		fd, err := unix.Socket(unix.AF_PACKET, unix.SOCK_RAW|unix.SOCK_CLOEXEC, 0)
		if err != nil {
			t.Fatalf("create packet socket: %v", err)
		}
		t.Cleanup(func() { _ = unix.Close(fd) })
		return fd
	}
	sender, receiver := openSocket(), openSocket()
	sendAddr := &unix.SockaddrLinklayer{Protocol: protocol, Ifindex: source.Index}
	receiveAddr := &unix.SockaddrLinklayer{Protocol: protocol, Ifindex: destination.Index}
	if err := unix.SetsockoptInt(receiver, unix.SOL_PACKET, unix.PACKET_IGNORE_OUTGOING, 1); err != nil {
		t.Fatalf("restrict packet socket to ingress: %v", err)
	}
	if err := unix.Bind(receiver, receiveAddr); err != nil {
		t.Fatalf("bind packet receiver: %v", err)
	}
	send := func(packet []byte) {
		t.Helper()
		if err := unix.Sendto(sender, packet, 0, sendAddr); err != nil {
			t.Fatalf("send Ethernet frame: %v", err)
		}
	}
	receive := func(timeout time.Duration) ([]byte, error) {
		t.Helper()
		timeval := unix.NsecToTimeval(int64(timeout))
		if err := unix.SetsockoptTimeval(receiver, unix.SOL_SOCKET, unix.SO_RCVTIMEO, &timeval); err != nil {
			t.Fatalf("set packet receive timeout: %v", err)
		}
		packet := make([]byte, 128)
		for {
			n, _, err := unix.Recvfrom(receiver, packet, 0)
			if errors.Is(err, unix.EINTR) {
				continue
			}
			if err != nil {
				return nil, err
			}
			return packet[:n], nil
		}
	}
	requireFrame := func(stage string, want []byte) {
		t.Helper()
		got, err := receive(2 * time.Second)
		if err != nil || !bytes.Equal(got, want) {
			t.Fatalf("%s: received frame %x, want %x: %v", stage, got, want, err)
		}
	}

	send(dropped)
	requireFrame("before XDP attach", dropped)
	program, err := kernelTestXDPProgram(t, "internal/testdata/network.go", "XDPFilterMarker")
	if err != nil {
		t.Fatal(err)
	}
	attachment, err := link.AttachXDP(link.XDPOptions{
		Program:   program,
		Interface: destination.Index,
		Flags:     mode,
	})
	if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.EOPNOTSUPP) {
		testenv.SkipUnsupported(t, "xdp.link."+receivingDevice, "XDP link in mode %d on %s is unavailable: %v", mode, receivingDevice, err)
	}
	if err != nil {
		t.Fatalf("attach XDP mode %d to %s: %v", mode, receivingDevice, err)
	}
	t.Cleanup(func() { _ = attachment.Close() })

	send(dropped)
	send(passed)
	requireFrame("with XDP attached", passed)
	if packet, err := receive(200 * time.Millisecond); !errors.Is(err, unix.EAGAIN) {
		t.Fatalf("XDP drop check: received %x with %v, want receive timeout", packet, err)
	}
	if err := attachment.Close(); err != nil {
		t.Fatalf("detach XDP link: %v", err)
	}
	send(dropped)
	requireFrame("after XDP detach", dropped)
}

func TestPacketsXDPFilter(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramXDP)
	truncated, packet := internal.XDPFilterPackets()
	runCases(t, []testCase{
		{
			name:    "XDPFilterMarker",
			subject: testenv.SubjectProgramXDP,
			source:  "testdata/network.go",
			entry:   "XDPFilterMarker",
			fn:      fixtures.XDPFilterMarker,
			inputs:  []any{truncated, packet},
		},
	})
}

func TestPacketsTCPolicyAndRewrite(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTC)
	runCases(t, []testCase{
		{
			name:    "TCPolicy",
			subject: testenv.SubjectProgramTC,
			source:  "testdata/network.go",
			entry:   "TCPolicy",
			fn:      fixtures.TCPolicy,
			inputs: []any{
				tcUDPFrame([4]byte{10, 0, 0, 1}, 12345, [4]byte{10, 0, 0, 1}, 80),
				tcUDPFrame([4]byte{10, 0, 0, 1}, 12345, [4]byte{10, 0, 0, 1}, 22),
				make([]byte, 14),
			},
		},
		{
			name:    "TCDNAT",
			subject: testenv.SubjectProgramTC,
			source:  "testdata/network.go",
			entry:   "TCDNAT",
			fn:      fixtures.TCDNAT,
			inputs:  []any{tcUDPFrame([4]byte{10, 0, 0, 1}, 12345, [4]byte{10, 0, 0, 1}, 80)},
		},
		{
			name:    "TCReverseNAT",
			subject: testenv.SubjectProgramTC,
			source:  "testdata/network.go",
			entry:   "TCReverseNAT",
			fn:      fixtures.TCReverseNAT,
			inputs:  []any{tcUDPFrame([4]byte{10, 0, 0, 2}, 8080, [4]byte{10, 0, 0, 1}, 12345)},
		},
		{
			name:    "TCDeferStore",
			subject: testenv.SubjectProgramTC,
			source:  "testdata/async.go",
			entry:   "TCDeferStore",
			fn:      fixtures.TCDeferStore,
			inputs:  []any{make([]byte, 20)},
		},
	})
}

func TestPacketsSchedulerAction(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTC)
	testenv.RequireKernel(t)
	program, err := kernelTestProgram(t, "internal/testdata/network.go", "TCPolicy", ebpf.SchedACT, ebpf.ProgramOptions{})
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		port uint16
		want uint32
	}{
		{80, uint32(testenv.TCOK)},
		{22, uint32(testenv.TCShot)},
	} {
		input := tcUDPFrame([4]byte{10, 0, 0, 1}, 2000, [4]byte{10, 0, 0, 1}, test.port)
		got, output, err := testenv.ProgramTest(t, program, input)
		if err != nil || got != test.want || !bytes.Equal(output, input) {
			t.Errorf("TC action for UDP port %d returned %d and %x (%v), want %d and unchanged packet", test.port, got, output, err, test.want)
		}
	}
	t.Run("action chain", func(t *testing.T) {
		object, err := kernelTestObject(t, kernelProgramArtifact{
			source: "internal/testdata/network.go", entry: "TCDatagramAction", kind: ebpf.SchedACT,
		}, &internal.Options{License: "GPL"})
		if err != nil {
			t.Fatal(err)
		}
		path := filepath.Join(t.TempDir(), "action.o")
		if err := os.WriteFile(path, object, 0o600); err != nil {
			t.Fatal(err)
		}
		enterKernelTestNetNS(t)
		if output, err := exec.Command("tc", "qdisc", "add", "dev", "lo", "clsact").CombinedOutput(); err != nil {
			testenv.SkipUnavailable(t, "guest lacks a usable clsact qdisc: %v: %s", err, output)
		}
		cmd := exec.Command("tc", "filter", "add", "dev", "lo", "ingress", "matchall", "action", "bpf", "obj", path, "sec", "action")
		if output, err := cmd.CombinedOutput(); err != nil {
			if strings.Contains(string(output), "specified filter kind") || strings.Contains(string(output), "Failed to load TC action") ||
				strings.Contains(string(output), "Specified classifier kind is unknown") {
				testenv.SkipUnavailable(t, "guest lacks a usable matchall BPF action chain: %v: %s", err, output)
			}
			t.Fatalf("install BPF action chain: %v: %s", err, output)
		}
		server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		if err != nil {
			t.Fatal(err)
		}
		defer server.Close()
		client, err := net.DialUDP("udp4", nil, server.LocalAddr().(*net.UDPAddr))
		if err != nil {
			t.Fatal(err)
		}
		defer client.Close()
		for _, payload := range []string{"blocked", "allowed"} {
			if _, err := client.Write([]byte(payload)); err != nil {
				t.Fatal(err)
			}
		}
		if err := server.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
			t.Fatal(err)
		}
		var buffer [16]byte
		n, _, err := server.ReadFromUDP(buffer[:])
		if err != nil || string(buffer[:n]) != "allowed" {
			t.Fatalf("action delivered %q (%v), want allowed", buffer[:n], err)
		}
	})
}

func TestPacketsSocketFilter(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramSocket)
	runCases(t, []testCase{
		{
			name:    "SocketTrim",
			subject: testenv.SubjectProgramSocket,
			source:  "testdata/network.go",
			entry:   "SocketTrim",
			kind:    ebpf.SocketFilter,
			verify: func(t *testing.T, col *ebpf.Collection, _ []byte) {
				program := col.Programs["SocketTrim"]
				sockets, err := unix.Socketpair(unix.AF_UNIX, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, 0)
				if err != nil {
					t.Fatal(err)
				}
				defer unix.Close(sockets[0])
				defer unix.Close(sockets[1])
				if err := unix.SetsockoptInt(sockets[1], unix.SOL_SOCKET, unix.SO_ATTACH_BPF, program.FD()); err != nil {
					t.Fatalf("attach BPF socket filter: %v", err)
				}
				if err := unix.SetsockoptTimeval(sockets[1], unix.SOL_SOCKET, unix.SO_RCVTIMEO, &unix.Timeval{Sec: 2}); err != nil {
					t.Fatal(err)
				}
				for _, message := range []string{"abcdefgh", "0123456789ab"} {
					if _, err := unix.Write(sockets[0], []byte(message)); err != nil {
						t.Fatal(err)
					}
					var buf [16]byte
					n, err := unix.Read(sockets[1], buf[:])
					if err != nil {
						t.Fatal(err)
					}
					if got, want := string(buf[:n]), message[:len(message)/2]; got != want {
						t.Errorf("filtered datagram = %q, want %q", got, want)
					}
				}
			},
		},
	})
}

func TestPacketsCgroupEgress(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramCgroup)
	testenv.RequireKernel(t)
	collection, err := kernelTestCollection(t, "internal/testdata/network.go", "CgroupPacketPolicy", ebpf.CGroupSKB,
		&internal.Options{Section: "cgroup_skb/egress", License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path: leaf, Attach: ebpf.AttachCGroupInetEgress, Program: collection.Programs["CgroupPacketPolicy"],
	})
	if err != nil {
		t.Fatalf("attach cgroup egress policy: %v", err)
	}
	defer hook.Close()
	server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	defer server.Close()
	client, err := net.DialUDP("udp4", nil, server.LocalAddr().(*net.UDPAddr))
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	if _, err := client.Write([]byte("blocked")); !errors.Is(err, unix.EPERM) {
		t.Fatalf("egress write for blocked packet = %v, want EPERM", err)
	}
	if _, err := client.Write([]byte("allowed!")); err != nil {
		t.Fatalf("egress write for allowed packet: %v", err)
	}
	if err := server.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
		t.Fatal(err)
	}
	var buffer [64]byte
	n, _, err := server.ReadFromUDP(buffer[:])
	if err != nil || string(buffer[:n]) != "allowed!" {
		t.Fatalf("egress delivered %q (%v), want allowed!", buffer[:n], err)
	}
}

func enterKernelTestCgroup(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	if err := unix.Mount("none", root, "cgroup2", 0, ""); err != nil {
		testenv.SkipUnavailable(t, "mount guest cgroup v2: %v", err)
	}
	t.Cleanup(func() {
		if err := unix.Unmount(root, 0); err != nil {
			t.Errorf("unmount guest cgroup v2: %v", err)
		}
	})
	membership, err := os.ReadFile("/proc/self/cgroup")
	if err != nil {
		t.Fatal(err)
	}
	var group string
	for _, line := range strings.Split(string(membership), "\n") {
		if path, ok := strings.CutPrefix(line, "0::"); ok {
			group = path
			break
		}
	}
	if group == "" {
		testenv.SkipUnavailable(t, "guest has no cgroup v2 membership after mount (%q)", membership)
	}
	parent := filepath.Join(root, group)
	leaf, err := os.MkdirTemp(parent, "ruraq-test-")
	if err != nil {
		testenv.SkipUnavailable(t, "create guest cgroup: %v", err)
	}
	t.Cleanup(func() {
		if err := os.Remove(leaf); err != nil {
			t.Errorf("remove guest cgroup: %v", err)
		}
	})
	pid := []byte(fmt.Sprint(os.Getpid()))
	if err := os.WriteFile(filepath.Join(leaf, "cgroup.procs"), pid, 0); err != nil {
		t.Fatalf("enter guest cgroup: %v", err)
	}
	t.Cleanup(func() {
		if err := os.WriteFile(filepath.Join(parent, "cgroup.procs"), pid, 0); err != nil {
			t.Errorf("restore guest cgroup membership: %v", err)
		}
	})
	return leaf
}

func TestHooksCgroupDevice(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramCgroup)
	testenv.RequireKernel(t)
	collection, err := kernelTestCollection(t, "internal/testdata/network.go", "CgroupDevicePolicy", ebpf.CGroupDevice,
		&internal.Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{"/dev/null", "/dev/zero"} {
		file, err := os.Open(path)
		if err != nil {
			testenv.SkipUnavailable(t, "guest cannot open %s before attaching a policy: %v", path, err)
		}
		file.Close()
	}
	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path: leaf, Attach: ebpf.AttachCGroupDevice, Program: collection.Programs["CgroupDevicePolicy"],
	})
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	allowed, err := os.Open("/dev/null")
	if err != nil {
		t.Fatalf("open permitted device: %v", err)
	}
	allowed.Close()
	blocked, err := os.Open("/dev/zero")
	if blocked != nil {
		blocked.Close()
	}
	if !errors.Is(err, unix.EPERM) {
		t.Fatalf("open denied device = %v, want EPERM", err)
	}
}

func TestHooksCgroupSysctl(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramCgroup)
	testenv.RequireKernel(t)
	collection, err := kernelTestCollection(t, "internal/testdata/network.go", "CgroupSysctlPolicy", ebpf.CGroupSysctl,
		&internal.Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	allowed, err := os.Open("/proc/sys/kernel/hostname")
	if err != nil {
		testenv.SkipUnavailable(t, "open guest sysctl: %v", err)
	}
	defer allowed.Close()
	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path: leaf, Attach: ebpf.AttachCGroupSysctl, Program: collection.Programs["CgroupSysctlPolicy"],
	})
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	var value [1]byte
	if _, err := allowed.ReadAt(value[:], 0); err != nil {
		t.Fatalf("read sysctl at permitted offset: %v", err)
	}
	if _, err := allowed.ReadAt(value[:], 1); !errors.Is(err, unix.EPERM) {
		t.Fatalf("read sysctl at denied offset: %v, want EPERM", err)
	}
}

func TestHooksCgroupSocket(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramCgroup)
	runCases(t, []testCase{
		{
			name:    "CgroupSocketPolicy",
			subject: testenv.SubjectProgramCgroup,
			source:  "testdata/network.go",
			entry:   "CgroupSocketPolicy",
			kind:    ebpf.CGroupSock,
			section: "cgroup/sock_create",
			verify: func(t *testing.T, collection *ebpf.Collection, _ []byte) {
				leaf := enterKernelTestCgroup(t)
				hook, err := link.AttachCgroup(link.CgroupOptions{
					Path: leaf, Attach: ebpf.AttachCGroupInetSockCreate, Program: collection.Programs["CgroupSocketPolicy"],
				})
				if err != nil {
					t.Fatal(err)
				}
				defer hook.Close()
				stream, err := unix.Socket(unix.AF_INET, unix.SOCK_STREAM|unix.SOCK_CLOEXEC, 0)
				if err != nil {
					t.Fatalf("create permitted stream socket: %v", err)
				}
				defer unix.Close(stream)
				datagram, err := unix.Socket(unix.AF_INET, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, 0)
				if err == nil {
					unix.Close(datagram)
				}
				if !errors.Is(err, unix.EPERM) {
					t.Fatalf("create denied datagram socket = %v, want EPERM", err)
				}
			},
		},
	})
}

func TestHooksCgroupConnect(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramCgroup)
	runCases(t, []testCase{
		{
			name:    "CgroupConnectPolicy",
			subject: testenv.SubjectProgramCgroup,
			source:  "testdata/network.go",
			entry:   "CgroupConnectPolicy",
			kind:    ebpf.CGroupSockAddr,
			section: "cgroup/connect4",
			verify: func(t *testing.T, collection *ebpf.Collection, _ []byte) {
				servers := make([]*net.UDPConn, 2)
				for index := range servers {
					server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
					if err != nil {
						t.Fatal(err)
					}
					defer server.Close()
					servers[index] = server
				}
				port := uint32(servers[0].LocalAddr().(*net.UDPAddr).Port)
				if err := collection.Maps["DeniedPort"].Put(uint32(0), port); err != nil {
					t.Fatal(err)
				}
				leaf := enterKernelTestCgroup(t)
				hook, err := link.AttachCgroup(link.CgroupOptions{
					Path: leaf, Attach: ebpf.AttachCGroupInet4Connect, Program: collection.Programs["CgroupConnectPolicy"],
				})
				if err != nil {
					t.Fatal(err)
				}
				defer hook.Close()
				blocked, err := net.DialUDP("udp4", nil, servers[0].LocalAddr().(*net.UDPAddr))
				if blocked != nil {
					blocked.Close()
				}
				if !errors.Is(err, unix.EPERM) {
					t.Fatalf("connect to denied UDP port = %v, want EPERM", err)
				}
				allowed, err := net.DialUDP("udp4", nil, servers[1].LocalAddr().(*net.UDPAddr))
				if err != nil {
					t.Fatalf("connect to permitted UDP port: %v", err)
				}
				defer allowed.Close()
				const payload = "connected"
				if _, err := allowed.Write([]byte(payload)); err != nil {
					t.Fatal(err)
				}
				if err := servers[1].SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
					t.Fatal(err)
				}
				var buffer [16]byte
				n, _, err := servers[1].ReadFromUDP(buffer[:])
				if err != nil || string(buffer[:n]) != payload {
					t.Fatalf("read on permitted UDP socket = %q (%v), want %q", buffer[:n], err, payload)
				}
			},
		},
	})
}

func TestHooksCgroupSocketOption(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramCgroup)
	runCases(t, []testCase{
		{
			name:    "CgroupSocketOptionPolicy",
			subject: testenv.SubjectProgramCgroup,
			source:  "testdata/network.go",
			entry:   "CgroupSocketOptionPolicy",
			kind:    ebpf.CGroupSockopt,
			section: "cgroup/setsockopt",
			verify: func(t *testing.T, collection *ebpf.Collection, _ []byte) {
				leaf := enterKernelTestCgroup(t)
				hook, err := link.AttachCgroup(link.CgroupOptions{
					Path: leaf, Attach: ebpf.AttachCGroupSetsockopt, Program: collection.Programs["CgroupSocketOptionPolicy"],
				})
				if err != nil {
					t.Fatal(err)
				}
				defer hook.Close()
				socket, err := unix.Socket(unix.AF_INET, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, 0)
				if err != nil {
					t.Fatal(err)
				}
				defer unix.Close(socket)
				if err := unix.SetsockoptInt(socket, unix.SOL_SOCKET, unix.SO_REUSEADDR, 1); !errors.Is(err, unix.EPERM) {
					t.Fatalf("denied socket option = %v, want EPERM", err)
				}
				if err := unix.SetsockoptInt(socket, unix.SOL_SOCKET, unix.SO_BROADCAST, 1); err != nil {
					t.Fatalf("set allowed socket option: %v", err)
				}
				if value, err := unix.GetsockoptInt(socket, unix.SOL_SOCKET, unix.SO_BROADCAST); err != nil || value != 1 {
					t.Fatalf("allowed socket option = %d (%v), want 1", value, err)
				}
			},
		},
	})
}

func TestHooksSockOpsTCP(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramSocket)
	testenv.RequireKernel(t)
	const entry = "ObserveTCPConnect"
	collection, err := kernelTestCollection(t, "internal/testdata/network.go", entry, ebpf.SockOps,
		&internal.Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	listener, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	defer listener.Close()
	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path: leaf, Attach: ebpf.AttachCGroupSockOps, Program: collection.Programs[entry],
	})
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	client, err := net.DialTimeout("tcp4", listener.Addr().String(), 2*time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer client.Close()
	if err := listener.SetDeadline(time.Now().Add(2 * time.Second)); err != nil {
		t.Fatal(err)
	}
	server, err := listener.AcceptTCP()
	if err != nil {
		t.Fatal(err)
	}
	defer server.Close()
	var port uint32
	if err := collection.Maps["EstablishedPort"].Lookup(uint32(0), &port); err != nil {
		t.Fatal(err)
	}
	if want := uint32(client.LocalAddr().(*net.TCPAddr).Port); port != want {
		t.Fatalf("sockops local port = %d, want %d", port, want)
	}
}

func enterKernelTestNetNS(t *testing.T) {
	t.Helper()
	runtime.LockOSThread()
	original, err := unix.Open("/proc/thread-self/ns/net", unix.O_RDONLY|unix.O_CLOEXEC, 0)
	if err != nil {
		runtime.UnlockOSThread()
		t.Fatal(err)
	}
	t.Cleanup(func() {
		defer unix.Close(original)
		if err := unix.Setns(original, unix.CLONE_NEWNET); err != nil {
			t.Errorf("restore network namespace: %v", err)
			return
		}
		runtime.UnlockOSThread()
	})
	if err := unix.Unshare(unix.CLONE_NEWNET); err != nil {
		t.Fatal(err)
	}
	if output, err := exec.Command("ip", "link", "set", "lo", "up").CombinedOutput(); err != nil {
		t.Fatalf("bring up loopback: %v: %s", err, output)
	}
}

func TestHooksNetfilterPacket(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramNetfilter)
	testenv.RequireKernel(t)
	if err := features.HaveProgramType(ebpf.Netfilter); errors.Is(err, ebpf.ErrNotSupported) {
		testenv.SkipUnsupported(t, "netfilter.program_type", "kernel lacks the Netfilter BPF program type: %v", err)
	} else if err != nil {
		t.Fatalf("probe Netfilter BPF program type: %v", err)
	}
	const entry = "NetfilterPacketPolicy"
	collection, err := kernelTestCollection(t, "internal/testdata/network.go", entry, ebpf.Netfilter,
		&internal.Options{License: "GPL", EnableCORE: true})
	if err != nil {
		t.Fatal(err)
	}
	enterKernelTestNetNS(t)
	attachment, err := link.AttachNetfilter(link.NetfilterOptions{
		Program: collection.Programs[entry], ProtocolFamily: link.NetfilterProtoIPv4,
		Hook: link.NetfilterInetLocalOut, Priority: 10,
	})
	if errors.Is(err, unix.EOPNOTSUPP) {
		testenv.SkipUnsupported(t, "netfilter.link", "kernel lacks the Netfilter link facility: %v", err)
	}
	if err != nil {
		t.Fatalf("attach Netfilter IPv4 LOCAL_OUT link: %v", err)
	}
	defer attachment.Close()

	listener, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	defer listener.Close()
	sender, err := net.DialUDP("udp4", nil, listener.LocalAddr().(*net.UDPAddr))
	if err != nil {
		t.Fatal(err)
	}
	defer sender.Close()
	if _, err := sender.Write([]byte("blocked")); !errors.Is(err, unix.EPERM) {
		t.Fatalf("Netfilter drop from 35-byte skb = %v, want EPERM", err)
	}
	if _, err := sender.Write([]byte("permitted")); err != nil {
		t.Fatalf("send allowed UDP packet: %v", err)
	}
	if err := listener.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
		t.Fatal(err)
	}
	var packet [16]byte
	n, _, err := listener.ReadFromUDP(packet[:])
	if err != nil || string(packet[:n]) != "permitted" {
		t.Fatalf("receive UDP after Netfilter = %q (%v), want permitted", packet[:n], err)
	}
}

func TestHooksSocketLookup(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramSocket)
	testenv.RequireKernel(t)
	const entry = "DenySocketLookup"
	collection, err := kernelTestCollection(t, "internal/testdata/network.go", entry, ebpf.SkLookup,
		&internal.Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	enterKernelTestNetNS(t)
	ns, err := unix.Open("/proc/thread-self/ns/net", unix.O_RDONLY|unix.O_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(ns)
	hook, err := link.AttachNetNs(ns, collection.Programs[entry])
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	servers := make([]*net.UDPConn, 2)
	for index := range servers {
		server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		if err != nil {
			t.Fatal(err)
		}
		defer server.Close()
		servers[index] = server
	}
	port := uint32(servers[0].LocalAddr().(*net.UDPAddr).Port)
	if err := collection.Maps["DeniedPort"].Put(uint32(0), port); err != nil {
		t.Fatal(err)
	}
	for index, server := range servers {
		client, err := net.DialUDP("udp4", nil, server.LocalAddr().(*net.UDPAddr))
		if err != nil {
			t.Fatal(err)
		}
		defer client.Close()
		const payload = "lookup"
		if _, err := client.Write([]byte(payload)); err != nil {
			t.Fatal(err)
		}
		if err := server.SetReadDeadline(time.Now().Add(time.Second)); err != nil {
			t.Fatal(err)
		}
		var buffer [16]byte
		n, _, err := server.ReadFromUDP(buffer[:])
		if index == 0 {
			if !errors.Is(err, os.ErrDeadlineExceeded) {
				t.Fatalf("read on denied socket = %q (%v), want timeout", buffer[:n], err)
			}
		} else if err != nil || string(buffer[:n]) != payload {
			t.Fatalf("read on permitted socket = %q (%v), want %q", buffer[:n], err, payload)
		}
	}
}

func TestHooksReusePort(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramSocket)
	testenv.RequireKernel(t)
	const entry = "ReusePortPolicy"
	collection, err := kernelTestCollection(t, "internal/testdata/network.go", entry, ebpf.SkReuseport,
		&internal.Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	listener, err := unix.Socket(unix.AF_INET, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(listener)
	if err := unix.SetsockoptInt(listener, unix.SOL_SOCKET, unix.SO_REUSEPORT, 1); err != nil {
		t.Fatal(err)
	}
	if err := unix.Bind(listener, &unix.SockaddrInet4{Addr: [4]byte{127, 0, 0, 1}}); err != nil {
		t.Fatal(err)
	}
	addr, err := unix.Getsockname(listener)
	if err != nil {
		t.Fatal(err)
	}
	if err := unix.SetsockoptInt(listener, unix.SOL_SOCKET, unix.SO_ATTACH_REUSEPORT_EBPF, collection.Programs[entry].FD()); err != nil {
		t.Fatal(err)
	}
	if err := unix.SetsockoptTimeval(listener, unix.SOL_SOCKET, unix.SO_RCVTIMEO, &unix.Timeval{Sec: 2}); err != nil {
		t.Fatal(err)
	}
	sender, err := unix.Socket(unix.AF_INET, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(sender)
	for _, payload := range []string{"blocked", "allowed!"} {
		if err := unix.Sendto(sender, []byte(payload), 0, addr); err != nil {
			t.Fatal(err)
		}
	}
	var buffer [16]byte
	n, err := unix.Read(listener, buffer[:])
	if err != nil {
		t.Fatal(err)
	}
	if got := string(buffer[:n]); got != "allowed!" {
		t.Errorf("reuseport delivered %q, want allowed!", got)
	}
}

func TestHooksSocketMapPolicies(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramSocket)
	testenv.RequireKernel(t)
	for _, direction := range []string{"receive stream", "send message"} {
		t.Run(direction, func(t *testing.T) {
			socketMap, err := ebpf.NewMap(&ebpf.MapSpec{Type: ebpf.SockMap, KeySize: 4, ValueSize: 4, MaxEntries: 1})
			if err != nil {
				t.Fatal(err)
			}
			t.Cleanup(func() { _ = socketMap.Close() })
			hooks := []struct {
				entry   string
				section string
				kind    ebpf.ProgramType
				attach  ebpf.AttachType
			}{
				{"SocketFrameLength", "sk_skb/stream_parser", ebpf.SkSKB, ebpf.AttachSkSKBStreamParser},
				{"SocketStreamVerdict", "sk_skb/stream_verdict", ebpf.SkSKB, ebpf.AttachSkSKBStreamVerdict},
			}
			if direction == "send message" {
				hooks = hooks[:1]
				hooks[0].entry, hooks[0].section, hooks[0].kind, hooks[0].attach = "SocketMessageVerdict", "sk_msg", ebpf.SkMsg, ebpf.AttachSkMsgVerdict
			}
			for _, hook := range hooks {
				collection, err := kernelTestCollection(t, "internal/testdata/network.go", hook.entry, hook.kind,
					&internal.Options{License: "GPL", Section: hook.section})
				if err != nil {
					t.Fatal(err)
				}
				options := link.RawAttachProgramOptions{Target: socketMap.FD(), Program: collection.Programs[hook.entry], Attach: hook.attach}
				if err := link.RawAttachProgram(options); err != nil {
					t.Fatalf("attach %s to sockmap: %v", hook.entry, err)
				}
				t.Cleanup(func() {
					if err := link.RawDetachProgram(link.RawDetachProgramOptions(options)); err != nil {
						t.Errorf("detach %s from sockmap: %v", hook.entry, err)
					}
				})
			}
			listener, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
			if err != nil {
				t.Fatal(err)
			}
			defer listener.Close()
			client, err := net.DialTCP("tcp4", nil, listener.Addr().(*net.TCPAddr))
			if err != nil {
				t.Fatal(err)
			}
			defer client.Close()
			server, err := listener.AcceptTCP()
			if err != nil {
				t.Fatal(err)
			}
			defer server.Close()
			enrolled := server
			if direction == "send message" {
				enrolled = client
			}
			raw, err := enrolled.SyscallConn()
			if err != nil {
				t.Fatal(err)
			}
			var putErr error
			if err := raw.Control(func(fd uintptr) { putErr = socketMap.Put(uint32(0), uint32(fd)) }); err != nil {
				t.Fatal(err)
			}
			if putErr != nil {
				t.Fatal(putErr)
			}
			payload := "good"
			if direction == "receive stream" {
				payload = "goodgood"
			}
			if _, err := client.Write([]byte(payload)); err != nil {
				t.Fatal(err)
			}
			if err := server.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
				t.Fatal(err)
			}
			buffer := make([]byte, len(payload))
			if _, err := io.ReadFull(server, buffer); err != nil || string(buffer) != payload {
				t.Fatalf("sockmap delivered %q (%v), want %q", buffer, err, payload)
			}
			if direction == "send message" {
				if _, err := client.Write([]byte("blocked")); !errors.Is(err, unix.EACCES) {
					t.Fatalf("write denied message = %v, want EACCES", err)
				}
			} else {
				if _, err := client.Write([]byte("bad!")); err != nil {
					t.Fatal(err)
				}
				if n, err := server.Read(buffer); n != 0 || !errors.Is(err, os.ErrDeadlineExceeded) {
					t.Fatalf("sockmap delivered denied frame %q (%v), want read timeout", buffer[:n], err)
				}
			}
		})
	}
}

func TestHooksFlowDissector(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramSocket)
	testenv.RequireKernel(t)
	const entry = "SelectFlowDissector"
	collection, err := kernelTestCollection(t, "internal/testdata/network.go", entry, ebpf.FlowDissector,
		&internal.Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	enterKernelTestNetNS(t)
	ns, err := unix.Open("/proc/thread-self/ns/net", unix.O_RDONLY|unix.O_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(ns)
	program := collection.Programs[entry]
	hook, err := link.AttachNetNs(ns, program)
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	packet := tcUDPFrame([4]byte{10, 0, 0, 1}, 1234, [4]byte{10, 0, 0, 2}, 4321)
	accepted := &ebpf.RunOptions{Data: packet, DataOut: make([]byte, 128)}
	acceptResult, err := testenv.ProgramRun(t, program, accepted)
	if err != nil {
		t.Fatal(err)
	}
	keys := accepted.DataOut
	if len(keys) < 24 || binary.NativeEndian.Uint16(keys[2:4]) != 34 ||
		binary.NativeEndian.Uint16(keys[4:6]) != unix.ETH_P_IP || keys[9] != unix.IPPROTO_UDP ||
		binary.BigEndian.Uint16(keys[12:14]) != 1234 || binary.BigEndian.Uint16(keys[14:16]) != 4321 ||
		!bytes.Equal(keys[16:24], []byte{10, 0, 0, 1, 10, 0, 0, 2}) {
		t.Fatalf("IPv4 UDP flow keys = %x, want offset 34, UDP, ports 1234/4321 and both IPv4 addresses", keys)
	}
	binary.BigEndian.PutUint16(packet[12:], 0x0806)
	rejectResult, err := testenv.ProgramRun(t, program, &ebpf.RunOptions{Data: packet, DataOut: make([]byte, 128)})
	if err != nil {
		t.Fatal(err)
	}
	// Older kernels report a boolean parse result. Newer kernels return the
	// BPF verdict directly. The parsed flow keys are checked either way.
	if acceptResult == 1 && rejectResult == 0 {
		testenv.RecordFlowDissectorEncoding(t, "boolean")
	} else if acceptResult == 0 && rejectResult == 2 {
		testenv.RecordFlowDissectorEncoding(t, "bpf_verdict")
	} else {
		t.Fatalf("flow dissector results = %d/%d, want parse/reject", acceptResult, rejectResult)
	}
}

func TestHooksLIRCMode2(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramLIRC)
	testenv.RequireKernel(t)
	if err := features.HaveProgramType(ebpf.LircMode2); errors.Is(err, ebpf.ErrNotSupported) {
		testenv.SkipUnsupported(t, "lirc_mode2", "kernel LIRC_MODE2 feature probe: %v", err)
	} else if err != nil {
		t.Fatal(err)
	}
	const entry = "ObserveIRPulse"
	collection, err := kernelTestCollection(t, "internal/testdata/tracing.go", entry, ebpf.LircMode2,
		&internal.Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	devices, err := filepath.Glob("/sys/class/rc/rc*/uevent")
	if err != nil {
		t.Fatal(err)
	}
	var loopback string
	for _, device := range devices {
		driver, err := os.ReadFile(device)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Contains(driver, []byte("DRV_NAME=rc-loopback\n")) {
			continue
		}
		files, err := filepath.Glob(filepath.Join(filepath.Dir(device), "lirc*/uevent"))
		if err != nil {
			t.Fatal(err)
		}
		for _, file := range files {
			info, err := os.ReadFile(file)
			if err != nil {
				t.Fatal(err)
			}
			for _, line := range strings.Split(string(info), "\n") {
				if name, ok := strings.CutPrefix(line, "DEVNAME="); ok {
					loopback = filepath.Join("/dev", name)
				}
			}
		}
	}
	if loopback == "" {
		testenv.SkipUnavailable(t, "guest has no rc-loopback LIRC character device")
	}
	device, err := os.OpenFile(loopback, os.O_RDWR, 0)
	if err != nil {
		t.Fatal(err)
	}
	defer device.Close()
	options := link.RawAttachProgramOptions{
		Target: int(device.Fd()), Program: collection.Programs[entry], Attach: ebpf.AttachLircMode2,
	}
	if err := link.RawAttachProgram(options); err != nil {
		t.Fatal(err)
	}
	defer func() {
		if err := link.RawDetachProgram(link.RawDetachProgramOptions(options)); err != nil {
			t.Errorf("detach LIRC program: %v", err)
		}
	}()
	const pulse = uint32(1000)
	var duration [4]byte
	binary.NativeEndian.PutUint32(duration[:], pulse)
	if _, err := device.Write(duration[:]); err != nil {
		t.Fatal(err)
	}
	timer := time.NewTimer(2 * time.Second)
	defer timer.Stop()
	ticker := time.NewTicker(10 * time.Millisecond)
	defer ticker.Stop()
	var observed uint32
	for observed != pulse {
		select {
		case <-timer.C:
			t.Fatalf("observed LIRC pulse = %d, want %d", observed, pulse)
		case <-ticker.C:
			if err := collection.Maps["IRPulseLength"].Lookup(uint32(0), &observed); err != nil {
				t.Fatal(err)
			}
		}
	}
}

func TestHooksReplaceScalarFunction(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracing)
	testenv.RequireKernel(t)
	const symbol = "packet_verdict"
	signed := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	replaced := &btf.Func{
		Name: symbol, Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{Params: []btf.FuncParam{{Name: "mode", Type: signed}}, Return: signed},
	}
	entry := &btf.Func{
		Name: "dispatcher", Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Params: []btf.FuncParam{{Name: "ctx", Type: &btf.Pointer{Target: &btf.Struct{Name: "xdp_md"}}}},
			Return: signed,
		},
	}
	target, err := ebpf.NewProgram(&ebpf.ProgramSpec{
		Name: "dispatcher", Type: ebpf.XDP, License: "GPL",
		Instructions: asm.Instructions{
			btf.WithFuncMetadata(asm.Mov.Imm(asm.R1, 7).WithSymbol(entry.Name), entry),
			asm.Call.Label(symbol),
			asm.Return(),
			btf.WithFuncMetadata(asm.Mov.Imm(asm.R0, int32(testenv.XDPDrop)).WithSymbol(symbol), replaced),
			asm.Return(),
		},
	})
	if err != nil {
		t.Fatal(err)
	}
	defer target.Close()
	handle, err := target.Handle()
	if err != nil {
		t.Fatal(err)
	}
	defer handle.Close()
	reference, err := handle.Spec(nil)
	if err != nil {
		t.Fatal(err)
	}
	const replacementEntry = "ReplacePacketVerdict"
	object, err := kernelTestObject(t, kernelProgramArtifact{
		source: "internal/testdata/tracing.go", entry: replacementEntry, kind: ebpf.Extension,
	}, &internal.Options{License: "GPL", Section: "freplace/" + symbol, KernelBTF: reference})
	if err != nil {
		t.Fatal(err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	spec := collection.Programs[replacementEntry]
	if spec == nil || spec.Type != ebpf.Extension || spec.AttachTo != symbol {
		t.Fatalf("replacement metadata = %+v", spec)
	}
	spec.AttachTarget = target
	replacement, err := ebpf.NewProgram(spec)
	testenv.RecordVerifierOutcome(t, err)
	if err != nil {
		t.Fatal(err)
	}
	defer replacement.Close()
	packet := tcUDPFrame([4]byte{10, 0, 0, 1}, 1234, [4]byte{10, 0, 0, 2}, 4321)
	expect := func(want uint32) {
		t.Helper()
		if got, _, err := testenv.ProgramTest(t, target, packet); err != nil || got != want {
			t.Fatalf("dispatcher verdict = %d (%v), want %d", got, err, want)
		}
	}
	expect(testenv.XDPDrop)
	hook, err := link.AttachFreplace(nil, "", replacement)
	if err != nil {
		t.Fatal(err)
	}
	defer hook.Close()
	expect(testenv.XDPPass)
	if err := hook.Close(); err != nil {
		t.Fatal(err)
	}
	expect(testenv.XDPDrop)
}

func TestHooksBTFTrampolines(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracing)
	testenv.RequireKernel(t)
	reference, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		entry   string
		section string
		kind    uint32
		value   uint64
	}{
		{"TraceFEntry", "fentry/bpf_fentry_test2", 3, 2<<32 | 3},
		{"TraceFExit", "fexit/bpf_fentry_test2", 4, 2<<32 | 3<<16 | 5},
	} {
		t.Run(test.entry, func(t *testing.T) {
			opts := &internal.Options{Section: test.section, License: "GPL", KernelBTF: reference}
			collection, err := kernelTestCollection(t, "internal/testdata/tracing.go", test.entry, ebpf.Tracing, opts)
			if err != nil {
				t.Fatal(err)
			}
			reader, err := ringbuf.NewReader(collection.Maps["HelloEvents"])
			if err != nil {
				t.Fatal(err)
			}
			defer reader.Close()
			hook, err := link.AttachTracing(link.TracingOptions{Program: collection.Programs[test.entry]})
			if err != nil {
				t.Fatal(err)
			}
			defer hook.Close()
			// Linux invokes its own fentry fixtures from bpf_prog_test_run_tracing.
			if result, err := testenv.ProgramRun(t, collection.Programs[test.entry], &ebpf.RunOptions{}); err != nil || result != 0 {
				t.Fatalf("trigger the attached BTF trampoline: result %d, %v", result, err)
			}
			reader.SetDeadline(time.Now().Add(2 * time.Second))
			record, err := reader.Read()
			if err != nil {
				t.Fatal(err)
			}
			if len(record.RawSample) != 16 {
				t.Fatalf("event size = %d, want 16", len(record.RawSample))
			}
			pid := binary.NativeEndian.Uint32(record.RawSample)
			kind := binary.NativeEndian.Uint32(record.RawSample[4:])
			value := binary.NativeEndian.Uint64(record.RawSample[8:])
			if pid != uint32(os.Getpid()) || kind != test.kind || value != test.value {
				t.Errorf("event = {%d %d %#x}, want {%d %d %#x}", pid, kind, value, os.Getpid(), test.kind, test.value)
			}
		})
	}
}

func TestCallsTCTailCalls(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectCalls)
	testenv.RequireKernel(t)

	collection, err := kernelTestCollection(t, "internal/testdata/calls.go", "TCTailCaller", ebpf.SchedCLS)
	if err != nil {
		t.Fatalf("load tail-call collection: %v", err)
	}
	callee, err := kernelTestProgram(t, "internal/testdata/calls.go", "TCTailCallee", ebpf.SchedCLS, ebpf.ProgramOptions{})
	if err != nil {
		t.Fatalf("load tail-call target: %v", err)
	}

	program := collection.Programs["TCTailCaller"]
	packet := tcUDPFrame([4]byte{10, 0, 0, 1}, 12345, [4]byte{10, 0, 0, 1}, 80)
	wantPacket := testenv.NetworkTestRunPacket(packet)
	result, output, err := testenv.ProgramTest(t, program, wantPacket)
	if err != nil {
		t.Fatalf("run with empty program array: %v", err)
	}
	if result != uint32(testenv.TCShot) {
		t.Fatalf("empty tail-call slot returned %d, want fallback action %d", result, testenv.TCShot)
	}
	if !bytes.Equal(output, wantPacket) {
		t.Fatalf("empty tail-call packet output = %x, want unchanged %x", output, wantPacket)
	}
	if err := collection.Maps["TCProgramArray"].Put(uint32(0), callee); err != nil {
		t.Fatalf("populate program array: %v", err)
	}
	result, output, err = testenv.ProgramTest(t, program, wantPacket)
	if err != nil {
		t.Fatalf("run through tail call: %v", err)
	}
	if result != uint32(testenv.TCOK) {
		t.Fatalf("tail-call action = %d, want %d", result, testenv.TCOK)
	}
	if !bytes.Equal(output, wantPacket) {
		t.Fatalf("tail-call packet output = %x, want unchanged %x", output, wantPacket)
	}
}

func TestVerifierTCContextBounds(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectBounds)
	testenv.RequireKernel(t)

	_, err := ebpf.NewProgram(&ebpf.ProgramSpec{
		Name:    "badctx",
		Type:    ebpf.SchedCLS,
		License: "GPL",
		Instructions: asm.Instructions{
			asm.LoadMem(asm.R0, asm.R1, 4096, asm.Word),
			asm.Return(),
		},
	})
	testenv.RecordVerifierOutcome(t, err)
	if err == nil {
		t.Fatal("kernel verifier accepted a load outside the __sk_buff context")
	}
	var verifierError *ebpf.VerifierError
	if errors.As(err, &verifierError) {
		if !strings.Contains(strings.Join(verifierError.Log, "\n"), "invalid bpf_context access") {
			t.Fatalf("program was rejected for an unexpected verifier reason: %v", err)
		}
		return
	}
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("cannot test verifier rejection because program loading is unavailable: %v", err)
	}
	t.Fatalf("program failed before verifier rejection could be confirmed: %v", err)
}

func tcUDPFrame(source [4]byte, sourcePort uint16, destination [4]byte, destinationPort uint16) []byte {
	packet := make([]byte, 42)
	packet[12], packet[13] = 0x08, 0x00
	packet[14] = 0x45
	binary.BigEndian.PutUint16(packet[16:18], 28)
	packet[22], packet[23] = 64, 17
	copy(packet[26:30], source[:])
	copy(packet[30:34], destination[:])
	binary.BigEndian.PutUint16(packet[34:36], sourcePort)
	binary.BigEndian.PutUint16(packet[36:38], destinationPort)
	binary.BigEndian.PutUint16(packet[38:40], 8)
	binary.BigEndian.PutUint16(packet[24:26], ipv4Checksum(packet[14:34]))
	return packet
}

func ipv4Checksum(header []byte) uint16 {
	var sum uint32
	for index := 0; index+1 < len(header); index += 2 {
		sum += uint32(binary.BigEndian.Uint16(header[index : index+2]))
	}
	for sum>>16 != 0 {
		sum = sum&0xffff + sum>>16
	}
	return ^uint16(sum)
}

func TestPacketsLightweightRoutes(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramLWT)
	testenv.RequireKernel(t)
	for _, test := range []struct {
		attachment string
		entry      string
		kind       ebpf.ProgramType
	}{
		{"in", "LWTIPv4Verdict", ebpf.LWTIn},
		{"out", "LWTIPv4Out", ebpf.LWTOut},
		{"xmit", "LWTIPv4Xmit", ebpf.LWTXmit},
		{"seg6local", "LWTIPv6SegmentVerdict", ebpf.LWTSeg6Local},
	} {
		t.Run(test.attachment, func(t *testing.T) {
			runtime.LockOSThread()
			original, err := unix.Open("/proc/thread-self/ns/net", unix.O_RDONLY|unix.O_CLOEXEC, 0)
			if err != nil {
				runtime.UnlockOSThread()
				t.Fatal(err)
			}
			defer unix.Close(original)
			defer func() {
				if err := unix.Setns(original, unix.CLONE_NEWNET); err != nil {
					t.Errorf("restore network namespace: %v", err)
					return
				}
				runtime.UnlockOSThread()
			}()
			if err := unix.Unshare(unix.CLONE_NEWNET); err != nil {
				t.Fatal(err)
			}
			ip := func(args ...string) {
				t.Helper()
				if output, err := exec.Command("ip", args...).CombinedOutput(); err != nil {
					t.Fatalf("ip %s: %v: %s", strings.Join(args, " "), err, output)
				}
			}
			ip("link", "set", "lo", "up")

			collection, err := kernelTestCollection(t, "internal/testdata/network.go", test.entry, test.kind)
			if err != nil {
				t.Fatalf("load %s: %v", test.kind, err)
			}
			pinDir, err := os.MkdirTemp("/sys/fs/bpf", "ruraq-lwt-")
			if err != nil {
				t.Fatal(err)
			}
			defer os.Remove(pinDir)
			pin := filepath.Join(pinDir, "program")
			if err := collection.Programs[test.entry].Pin(pin); err != nil {
				t.Fatal(err)
			}
			defer os.Remove(pin)

			var route []string
			if test.kind == ebpf.LWTIn || test.kind == ebpf.LWTOut || test.kind == ebpf.LWTXmit || test.kind == ebpf.LWTSeg6Local {
				for _, iface := range []string{"all", "lo"} {
					sysctl := "/proc/sys/net/ipv6/conf/" + iface + "/seg6_enabled"
					if err := os.WriteFile(sysctl, []byte("1\n"), 0o644); err != nil {
						if errors.Is(err, os.ErrNotExist) {
							testenv.SkipUnsupported(t, "seg6local End.BPF", "guest has no SRv6 sysctl: %v", err)
						}
						t.Fatal(err)
					}
				}
				ip("-6", "addr", "add", "fd00::1/128", "dev", "lo", "nodad")
				route = []string{
					"-6", "route", "add", "local", "fd00::2/128", "table", "local",
					"encap", "seg6local", "action", "End.BPF", "endpoint", "pinned", pin, "count", "dev", "lo",
				}
			} else {
				route = []string{
					"-4", "route", "replace", "local", "127.0.0.1/32", "table", "local",
					"proto", "static", "scope", "host", "encap", "bpf", test.attachment, "pinned", pin, "dev", "lo",
				}
			}
			if output, err := exec.Command("ip", route...).CombinedOutput(); err != nil {
				if strings.Contains(string(output), "lwt encapsulation type not supported") {
					testenv.SkipUnsupported(t, test.kind.String(), "kernel rejected the %s route attachment: %s", test.kind, output)
				}
				t.Fatalf("attach %s to isolated route: %v: %s", test.kind, err, output)
			}
			if test.kind == ebpf.LWTIn || test.kind == ebpf.LWTOut || test.kind == ebpf.LWTXmit || test.kind == ebpf.LWTSeg6Local {
				requireLWTSegmentForwarding(t, ip)
				return
			}
			server, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
			if err != nil {
				t.Fatal(err)
			}
			defer server.Close()
			client, err := net.DialUDP("udp4", nil, server.LocalAddr().(*net.UDPAddr))
			if err != nil {
				t.Fatal(err)
			}
			defer client.Close()
			if _, err := client.Write([]byte("blocked")); err != nil && !errors.Is(err, unix.EPERM) {
				t.Fatalf("send rejected datagram: %v", err)
			}
			if _, err := client.Write([]byte("pass")); err != nil {
				t.Fatalf("send permitted datagram: %v", err)
			}

			if err := server.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
				t.Fatal(err)
			}
			var buffer [64]byte
			n, _, err := server.ReadFromUDP(buffer[:])
			if err != nil || string(buffer[:n]) != "pass" {
				t.Fatalf("%s route delivered %q (%v), want only permitted datagram", test.kind, buffer[:n], err)
			}
			// The rejected datagram must stay absent after the permitted one.
			if err := server.SetReadDeadline(time.Now().Add(50 * time.Millisecond)); err != nil {
				t.Fatal(err)
			}
			if n, _, err := server.ReadFromUDP(buffer[:]); !errors.Is(err, os.ErrDeadlineExceeded) {
				t.Fatalf("%s route delivered a second datagram %q (%v)", test.kind, buffer[:n], err)
			}
		})
	}
}

// End.BPF advances the segment and routes the packet to a non-loopback
// next hop. Observe the forwarded packet at the other end of a veth pair.
func requireLWTSegmentForwarding(t *testing.T, ip func(...string)) {
	t.Helper()
	if err := os.WriteFile("/proc/sys/net/ipv6/conf/all/forwarding", []byte("1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	ip("link", "add", "lwt-out", "type", "veth", "peer", "name", "lwt-peer")
	if err := os.WriteFile("/proc/sys/net/ipv6/conf/lwt-peer/disable_ipv6", []byte("1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	ip("link", "set", "lwt-peer", "address", "02:00:00:00:00:03")
	ip("link", "set", "lwt-peer", "up")
	ip("link", "set", "lwt-out", "up")
	ip("-6", "route", "add", "fd00::3/128", "dev", "lwt-out")
	ip("-6", "neigh", "add", "fd00::3", "lladdr", "02:00:00:00:00:03", "nud", "permanent", "dev", "lwt-out")

	iface, err := net.InterfaceByName("lwt-peer")
	if err != nil {
		t.Fatal(err)
	}
	protocol := binary.NativeEndian.Uint16([]byte{0x86, 0xdd})
	receiver, err := unix.Socket(unix.AF_PACKET, unix.SOCK_DGRAM|unix.SOCK_CLOEXEC, int(protocol))
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(receiver)
	if err := unix.Bind(receiver, &unix.SockaddrLinklayer{Ifindex: iface.Index, Protocol: protocol}); err != nil {
		t.Fatal(err)
	}
	if err := unix.SetsockoptTimeval(receiver, unix.SOL_SOCKET, unix.SO_RCVTIMEO, &unix.Timeval{Sec: 2}); err != nil {
		t.Fatal(err)
	}

	sender, err := unix.Socket(unix.AF_INET6, unix.SOCK_RAW|unix.SOCK_CLOEXEC, unix.IPPROTO_RAW)
	if err != nil {
		t.Fatal(err)
	}
	defer unix.Close(sender)
	var sid [16]byte
	copy(sid[:], net.ParseIP("fd00::2").To16())
	const port = 43210
	for _, payload := range []string{"blocked", "pass"} {
		if err := unix.Sendto(sender, lwtSegmentDatagram(port, payload), 0, &unix.SockaddrInet6{Addr: sid}); err != nil {
			t.Fatalf("send SRv6 datagram %q: %v", payload, err)
		}
	}
	want := lwtSegmentDatagram(port, "pass")
	copy(want[24:40], net.ParseIP("fd00::3").To16())
	want[7]-- // Hop limit
	want[43] = 0
	read := func() ([]byte, error) {
		for {
			var buf [256]byte
			n, _, err := unix.Recvfrom(receiver, buf[:], 0)
			if err != nil {
				return nil, err
			}
			// Link-local configuration can generate neighbor discovery packets.
			if n > 40 && buf[6] == unix.IPPROTO_ROUTING {
				return buf[:n], nil
			}
		}
	}
	got, err := read()
	if err != nil || !bytes.Equal(got, want) {
		counters, _ := exec.Command("ip", "-6", "-s", "route", "show", "table", "local", "fd00::2/128").CombinedOutput()
		t.Fatalf("End.BPF route forwarded %x (%v), want %x\n%s", got, err, want, counters)
	}
	timeout := unix.NsecToTimeval((50 * time.Millisecond).Nanoseconds())
	if err := unix.SetsockoptTimeval(receiver, unix.SOL_SOCKET, unix.SO_RCVTIMEO, &timeout); err != nil {
		t.Fatal(err)
	}
	if got, err := read(); !errors.Is(err, unix.EAGAIN) {
		t.Fatalf("End.BPF route forwarded a second packet %x (%v)", got, err)
	}
}

func lwtSegmentDatagram(port int, payload string) []byte {
	const (
		ipv6Size = 40
		srhSize  = 40
		udpSize  = 8
	)
	src, sid, dst := net.ParseIP("fd00::1").To16(), net.ParseIP("fd00::2").To16(), net.ParseIP("fd00::3").To16()
	packet := make([]byte, ipv6Size+srhSize+udpSize+len(payload))
	ip := packet[:ipv6Size]
	ip[0], ip[6], ip[7] = 6<<4, unix.IPPROTO_ROUTING, 64
	binary.BigEndian.PutUint16(ip[4:6], uint16(len(packet)-ipv6Size))
	copy(ip[8:24], src)
	copy(ip[24:40], sid)

	// Segment lists run in reverse traversal order. End.BPF advances from sid to dst.
	srh := packet[ipv6Size : ipv6Size+srhSize]
	srh[0], srh[1], srh[2], srh[3], srh[4] = unix.IPPROTO_UDP, srhSize/8-1, 4, 1, 1
	copy(srh[8:24], dst)
	copy(srh[24:40], sid)
	udp := packet[ipv6Size+srhSize:]
	binary.BigEndian.PutUint16(udp[0:2], 54321)
	binary.BigEndian.PutUint16(udp[2:4], uint16(port))
	binary.BigEndian.PutUint16(udp[4:6], uint16(len(udp)))
	copy(udp[udpSize:], payload)

	// The UDP pseudo-header uses the final destination, even before routing.
	sum := uint32(len(udp) + unix.IPPROTO_UDP)
	for _, part := range [][]byte{src, dst, udp} {
		for len(part) >= 2 {
			sum += uint32(binary.BigEndian.Uint16(part))
			part = part[2:]
		}
		if len(part) != 0 {
			sum += uint32(part[0]) << 8
		}
	}
	for sum>>16 != 0 {
		sum = sum&0xffff + sum>>16
	}
	checksum := ^uint16(sum)
	if checksum == 0 {
		checksum = 0xffff
	}
	binary.BigEndian.PutUint16(udp[6:8], checksum)
	return packet
}

func TestHooksExplicitContractsAndDirectives(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracing)
	testenv.RequireKernel(t)
	kernelBTF, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatalf("load running kernel BTF: %v", err)
	}
	dir, ov := internal.OverlaySinglePackageCase(t, "hooks", map[string]string{
		"hooks.go": internal.ReadTestdataCase(t, "packages", "hooks/hooks.go"),
	})
	objs, err := internal.CompilePackageELFs(dir, []string{"."}, "", &internal.Options{License: "GPL", EnableBTF: true, EnableCORE: true, KernelBTF: kernelBTF, Overlay: ov})
	if err != nil {
		t.Fatalf("CompilePackageELFs: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	coll, err := ebpf.NewCollection(spec)
	if err != nil {
		t.Fatalf("NewCollection: %v", err)
	}
	defer coll.Close()

	packet := testenv.NetworkTestRunPacket(make([]byte, 64))
	if ret, _, err := testenv.ProgramTest(t, coll.Programs["ExplicitTCX"], packet); err != nil || int32(ret) != 0 {
		t.Fatalf("ExplicitTCX = (%d, %v), want (0, nil)", int32(ret), err)
	}
	if ret, _, err := testenv.ProgramTest(t, coll.Programs["ExplicitCgroupIngress"], packet); err != nil || ret != 1 {
		t.Fatalf("ExplicitCgroupIngress = (%d, %v), want (1, nil)", ret, err)
	}
	if ret, _, err := testenv.ProgramTest(t, coll.Programs["ExplicitCgroupEgress"], packet); err != nil || ret != 3 {
		t.Fatalf("ExplicitCgroupEgress = (%d, %v), want (3, nil)", ret, err)
	}
	if ret, _, err := testenv.ProgramTest(t, coll.Programs["ExplicitSocketFilter"], packet); err != nil || ret != 64 {
		t.Fatalf("ExplicitSocketFilter = (%d, %v), want (64, nil)", ret, err)
	}

	// Attach VoidPrefixFentry and VoidFexit to bpf_fentry_test2 and trigger via BPF_PROG_TEST_RUN.
	fentryLink, err := link.AttachTracing(link.TracingOptions{Program: coll.Programs["VoidPrefixFentry"]})
	if err != nil {
		t.Fatalf("AttachTracing(VoidPrefixFentry): %v", err)
	}
	defer fentryLink.Close()
	fexitLink, err := link.AttachTracing(link.TracingOptions{Program: coll.Programs["VoidFexit"]})
	if err != nil {
		t.Fatalf("AttachTracing(VoidFexit): %v", err)
	}
	defer fexitLink.Close()

	if _, err := coll.Programs["VoidPrefixFentry"].Run(&ebpf.RunOptions{}); err != nil {
		t.Fatalf("Run(VoidPrefixFentry): %v", err)
	}
	var gotArg, gotRes int32
	if err := coll.Maps["Observed"].Lookup(uint32(0), &gotArg); err != nil {
		t.Fatalf("Lookup(0): %v", err)
	}
	if err := coll.Maps["Observed"].Lookup(uint32(1), &gotRes); err != nil {
		t.Fatalf("Lookup(1): %v", err)
	}
	// bpf_fentry_test2(2, 3) returns 2 + 3 = 5 in Linux net/bpf/test_run.c.
	if gotArg != 2 || gotRes != 5 {
		t.Fatalf("Observed = (arg0=%d, res=%d), want (2, 5)", gotArg, gotRes)
	}
}

type kernelProgramArtifact struct {
	source string
	entry  string
	kind   ebpf.ProgramType
}

func artifactNeedsNativeKernelBTF(artifact kernelProgramArtifact, options *internal.Options) bool {
	var section string
	var hasBTF bool
	if options != nil {
		section = options.Section
		hasBTF = options.KernelBTF != nil
	}
	return testenv.ArtifactNeedsNativeKernelBTF(artifact.source, artifact.kind, section, hasBTF)
}

func kernelELFCacheKey(artifact kernelProgramArtifact, options *internal.Options) string {
	var license, section string
	var enableBTF, enableCORE bool
	if options != nil {
		license = options.License
		section = options.Section
		enableBTF = options.EnableBTF
		enableCORE = options.EnableCORE
	}
	return testenv.ELFCacheKey(artifact.source, artifact.entry, artifact.kind, license, section, enableBTF, enableCORE)
}

func kernelTestObject(t *testing.T, artifact kernelProgramArtifact, options *internal.Options) ([]byte, error) {
	t.Helper()
	effectiveOptions := internal.Options{License: "GPL"}
	if options != nil {
		effectiveOptions = *options
		if effectiveOptions.License == "" {
			effectiveOptions.License = "GPL"
		}
	}
	if effectiveOptions.KernelBTF == nil && artifactNeedsNativeKernelBTF(artifact, &effectiveOptions) {
		if kernelBTF, err := testenv.KernelBTF(); err == nil {
			effectiveOptions.KernelBTF = kernelBTF
		}
	}
	useCache := !testenv.VMProfilesEnabled() && effectiveOptions.KernelBTF == nil && effectiveOptions.ProbedFeatures == (isa.ProbedFeatures{})
	if useCache {
		key := kernelELFCacheKey(artifact, &effectiveOptions)
		if cached, ok := testenv.ReadCachedELF(key); ok {
			testenv.RecordKernelObjectRoute(t, "object")
			testenv.RecordKernelObjectSource(t, artifact.source)
			testenv.RecordKernelObject(t, cached, artifact.entry)
			return cached, nil
		}
	}
	start := time.Now()
	object, err := internal.CompileTestObject(testenv.KernelCompilePath(artifact.source), artifact.entry, artifact.kind, &effectiveOptions)
	testenv.LogKernelPhase(t, "compile", artifact.entry, time.Since(start))
	if err != nil {
		return nil, err
	}
	if useCache {
		_ = testenv.WriteCachedELF(kernelELFCacheKey(artifact, &effectiveOptions), object)
	}
	testenv.RecordKernelObjectRoute(t, "object")
	testenv.RecordKernelObjectSource(t, artifact.source)
	testenv.RecordKernelObject(t, object, artifact.entry)
	logKernelObjectFootprint(t, artifact.entry, object)
	return object, nil
}

func packageObjectEntries(obj internal.PackageObject) []string {
	entries := make([]string, 0, len(obj.Programs))
	for _, program := range obj.Programs {
		if program.Entry != "" {
			entries = append(entries, program.Entry)
		}
	}
	return entries
}

func loadKernelTestCollection(t *testing.T, artifact kernelProgramArtifact, compilation *internal.Options, loading ebpf.ProgramOptions, cleanupOwner ...*testing.T) (*ebpf.Collection, error) {
	t.Helper()
	object, err := kernelTestObject(t, artifact, compilation)
	if err != nil {
		return nil, err
	}
	return testenv.LoadCollectionFromELF(t, artifact.entry, object, loading, cleanupOwner...)
}

func kernelTestProgram(t *testing.T, source, entry string, kind ebpf.ProgramType, options ebpf.ProgramOptions) (*ebpf.Program, error) {
	t.Helper()
	collection, err := loadKernelTestCollection(t, kernelProgramArtifact{source: source, entry: entry, kind: kind}, nil, options)
	if err != nil {
		return nil, err
	}
	program := collection.Programs[entry]
	if program == nil {
		return nil, fmt.Errorf("compiled collection is missing program %q", entry)
	}
	return program, nil
}

func kernelTestCollection(t *testing.T, source, entry string, kind ebpf.ProgramType, compilationOptions ...*internal.Options) (*ebpf.Collection, error) {
	t.Helper()
	var options *internal.Options
	if len(compilationOptions) > 0 {
		options = compilationOptions[0]
	}
	return loadKernelTestCollection(t, kernelProgramArtifact{source: source, entry: entry, kind: kind}, options, ebpf.ProgramOptions{})
}

func kernelTestXDPProgram(t *testing.T, source, entry string, cleanupOwner ...*testing.T) (*ebpf.Program, error) {
	t.Helper()
	collection, err := loadKernelTestCollection(t, kernelProgramArtifact{source: source, entry: entry, kind: ebpf.XDP}, nil, ebpf.ProgramOptions{}, cleanupOwner...)
	if err != nil {
		return nil, err
	}
	program := collection.Programs[entry]
	if program == nil {
		return nil, fmt.Errorf("compiled collection is missing XDP program %q", entry)
	}
	return program, nil
}

func logKernelObjectFootprint(t *testing.T, entry string, object []byte) {
	t.Helper()
	if os.Getenv(testenv.KernelVMProfilesEnv) == "" {
		return
	}
	inspection, err := internal.InspectELF(object)
	if err != nil {
		t.Logf("kernel_footprint entry=%s inspect_error=%v", entry, err)
		return
	}
	t.Logf("kernel_footprint entry=%s object_bytes=%d btf_bytes=%d btf_ext_bytes=%d maps=%d",
		entry, len(object), internal.InspectedSectionSize(inspection.Sections, ".BTF"),
		internal.InspectedSectionSize(inspection.Sections, ".BTF.ext"), len(inspection.Maps))
}

const asyncStateOffset = check.AsyncStateOffset

const asyncStateUninitialized = check.AsyncStateUninitialized

const asyncStateIdle = check.AsyncStateIdle

const asyncStateBusy = check.AsyncStateBusy

const bpfResLockKfunc = check.BPFResLockKfunc

const bpfResUnlockKfunc = check.BPFResUnlockKfunc

const bpfResSpinLockTypeName = check.BPFResSpinLockTypeName

func TestABIPerfEventSamplePeriod(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramPerfEvent)
	testenv.RequireKernel(t)
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()

	const samplePeriod = uint64(250_000)
	attr := unix.PerfEventAttr{
		Type:   unix.PERF_TYPE_SOFTWARE,
		Size:   uint32(unsafe.Sizeof(unix.PerfEventAttr{})),
		Config: unix.PERF_COUNT_SW_CPU_CLOCK,
		Sample: samplePeriod,
		Bits:   unix.PerfBitDisabled,
	}
	fd, err := unix.PerfEventOpen(&attr, unix.Gettid(), -1, -1, unix.PERF_FLAG_FD_CLOEXEC)
	switch {
	case errors.Is(err, unix.EPERM), errors.Is(err, unix.EACCES):
		testenv.SkipPermissionDenied(t, "open thread CPU clock perf event: %v", err)
	case errors.Is(err, unix.ENODEV), errors.Is(err, unix.ENOENT), errors.Is(err, unix.ENOSYS), errors.Is(err, unix.EOPNOTSUPP):
		testenv.SkipUnsupported(t, "perf_event.cpu_clock", "thread CPU clock perf event cannot be opened: %v", err)
	case err != nil:
		t.Fatalf("open thread CPU clock perf event: %v", err)
	}
	defer unix.Close(fd)

	const entry = "MeasurePerfSample"
	collection, err := kernelTestCollection(t, "internal/testdata/tracing.go", entry, ebpf.PerfEvent)
	if err != nil {
		t.Fatal(err)
	}
	defer collection.Close()
	program := collection.Programs[entry]
	if err := unix.IoctlSetInt(fd, unix.PERF_EVENT_IOC_SET_BPF, program.FD()); err != nil {
		t.Fatalf("attach BPF program to thread CPU clock perf event: %v", err)
	}
	reader, err := ringbuf.NewReader(collection.Maps["HelloEvents"])
	if err != nil {
		t.Fatal(err)
	}
	defer reader.Close()

	if err := unix.IoctlSetInt(fd, unix.PERF_EVENT_IOC_ENABLE, 0); err != nil {
		t.Fatalf("enable thread CPU clock perf event: %v", err)
	}
	for deadline := time.Now().Add(100 * time.Millisecond); time.Now().Before(deadline); {
	}
	if err := unix.IoctlSetInt(fd, unix.PERF_EVENT_IOC_DISABLE, 0); err != nil {
		t.Fatalf("disable thread CPU clock perf event: %v", err)
	}
	reader.SetDeadline(time.Now().Add(3 * time.Second))
	record, err := reader.Read()
	if err != nil {
		t.Fatal(err)
	}
	if len(record.RawSample) != 16 {
		t.Fatalf("perf sample record size = %d, want 16", len(record.RawSample))
	}
	pid := binary.NativeEndian.Uint32(record.RawSample)
	kind := binary.NativeEndian.Uint32(record.RawSample[4:])
	period := binary.NativeEndian.Uint64(record.RawSample[8:])
	if pid != uint32(os.Getpid()) || kind != 5 || period != samplePeriod {
		t.Errorf("perf record (pid, kind, period) = (%d, %d, %d), want (%d, 5, %d)", pid, kind, period, os.Getpid(), samplePeriod)
	}
}

func TestABIKprobeInstructionPointer(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramKprobe)
	testenv.RequireKernel(t)
	if runtime.GOARCH != "amd64" {
		testenv.SkipUnavailable(t, "the kprobe fixture uses the x86-64 syscall and register ABI")
	}
	var previousIP uint64
	for _, test := range []struct {
		name string
		call uintptr
	}{
		{name: "sys_getpgid", call: unix.SYS_GETPGID},
		{name: "sys_getsid", call: unix.SYS_GETSID},
	} {
		t.Run(test.name, func(t *testing.T) {
			const entry = "MeasureKprobeIP"
			symbol := link.SyscallWrapper(test.name)
			opts := &internal.Options{Section: "kprobe/" + symbol, License: "GPL"}
			collection, err := kernelTestCollection(t, "internal/testdata/tracing.go", entry, ebpf.Kprobe, opts)
			if err != nil {
				t.Fatal(err)
			}
			defer collection.Close()
			reader, err := ringbuf.NewReader(collection.Maps["HelloEvents"])
			if err != nil {
				t.Fatal(err)
			}
			defer reader.Close()
			probe, err := link.Kprobe(symbol, collection.Programs[entry], nil)
			if errors.Is(err, unix.EPERM) || errors.Is(err, unix.EACCES) {
				testenv.SkipPermissionDenied(t, "attach kprobe to %s: %v", symbol, err)
			}
			if errors.Is(err, link.ErrNotSupported) {
				testenv.SkipUnsupported(t, "kprobe.attach", "attach kprobe to %s: %v", symbol, err)
			}
			if err != nil {
				t.Fatalf("attach kprobe to %s: %v", symbol, err)
			}
			defer probe.Close()
			if _, _, errno := unix.RawSyscall(test.call, 0, 0, 0); errno != 0 {
				t.Fatalf("trigger %s: %v", symbol, errno)
			}
			reader.SetDeadline(time.Now().Add(3 * time.Second))
			for {
				record, err := reader.Read()
				if err != nil {
					t.Fatalf("read kprobe event for %s: %v", symbol, err)
				}
				if len(record.RawSample) != 16 {
					t.Fatalf("kprobe record size = %d, want 16", len(record.RawSample))
				}
				if pid := binary.NativeEndian.Uint32(record.RawSample); pid != uint32(os.Getpid()) {
					continue
				}
				if kind := binary.NativeEndian.Uint32(record.RawSample[4:]); kind != 6 {
					t.Fatalf("kprobe event kind = %d, want 6", kind)
				}
				ip := binary.NativeEndian.Uint64(record.RawSample[8:])
				if ip == 0 || ip == previousIP {
					t.Fatalf("%s did not report a distinct, nonzero probe instruction pointer", symbol)
				}
				previousIP = ip
				break
			}
		})
	}
}

func TestABILSMMmapAddr(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramLSM)
	testenv.RequireKernel(t)
	reference, err := testenv.KernelBTF()
	if err != nil {
		t.Fatal(err)
	}
	var target *btf.Func
	if err := reference.TypeByName("bpf_lsm_mmap_addr", &target); errors.Is(err, btf.ErrNotFound) {
		testenv.SkipUnsupported(t, "lsm.mmap_addr.btf", "kernel BTF does not expose bpf_lsm_mmap_addr: %v", err)
	} else if err != nil {
		t.Fatal(err)
	}

	const source = "internal/testdata/tracing.go"
	opts := &internal.Options{Section: "lsm/mmap_addr", License: "GPL", KernelBTF: reference}
	first, err := kernelTestCollection(t, source, "LSMMmapDeny", ebpf.LSM, opts)
	if err != nil {
		t.Fatal(err)
	}
	defer first.Close()
	second, err := kernelTestCollection(t, source, "LSMMmapDenyAccess", ebpf.LSM, opts)
	if err != nil {
		t.Fatal(err)
	}
	defer second.Close()

	// The BPF LSM can be built and accept a trampoline while the boot
	// security policy leaves its hooks inactive.
	lsmPath := "/sys/kernel/security/lsm"
	if _, err := os.Stat(lsmPath); errors.Is(err, os.ErrNotExist) {
		root := t.TempDir()
		if err := unix.Mount("none", root, "securityfs", 0, ""); err == nil {
			defer unix.Unmount(root, 0)
			lsmPath = root + "/lsm"
		} else {
			t.Logf("active LSM list could not be mounted: %v", err)
		}
	}
	if active, err := os.ReadFile(lsmPath); err == nil {
		testenv.RecordKernelLSMActive(t, string(active))
		if !strings.Contains(","+strings.TrimSpace(string(active))+",", ",bpf,") {
			testenv.SkipUnsupported(t, "lsm.inactive", "bpf is absent from the active LSM list %q", strings.TrimSpace(string(active)))
		}
	}

	pageSize := os.Getpagesize()
	mapping, err := unix.Mmap(-1, 0, 3*pageSize, unix.PROT_NONE, unix.MAP_PRIVATE|unix.MAP_ANONYMOUS)
	if err != nil {
		t.Fatalf("reserve addresses for mmap_addr fixture: %v", err)
	}
	base := uintptr(unsafe.Pointer(&mapping[0]))
	if err := unix.Munmap(mapping); err != nil {
		t.Fatal(err)
	}
	for _, item := range []struct {
		name       string
		collection *ebpf.Collection
		address    uintptr
	}{
		{"LSMMmapDeny", first, base},
		{"LSMMmapDenyAccess", second, base + uintptr(pageSize)},
	} {
		policy := struct {
			Address uint64
			PID     uint32
			_       uint32
		}{Address: uint64(item.address), PID: uint32(os.Getpid())}
		if err := item.collection.Maps["MmapPolicy"].Put(uint32(0), policy); err != nil {
			t.Fatalf("configure %s: %v", item.name, err)
		}
		hook, err := link.AttachLSM(link.LSMOptions{Program: item.collection.Programs[item.name]})
		if err != nil {
			t.Fatalf("attach %s: %v", item.name, err)
		}
		defer hook.Close()
	}

	for _, test := range []struct {
		address uintptr
		want    unix.Errno
	}{
		{base, unix.EPERM},
		{base + uintptr(pageSize), unix.EACCES},
		{base + 2*uintptr(pageSize), 0},
	} {
		address, _, errno := unix.Syscall6(unix.SYS_MMAP, test.address, uintptr(pageSize), unix.PROT_NONE,
			unix.MAP_PRIVATE|unix.MAP_ANONYMOUS|unix.MAP_FIXED_NOREPLACE, ^uintptr(0), 0)
		if errno == 0 {
			if _, _, unmapErr := unix.Syscall(unix.SYS_MUNMAP, address, uintptr(pageSize), 0); unmapErr != 0 {
				t.Fatalf("release mmap_addr fixture: %v", unmapErr)
			}
		}
		if errno != test.want {
			t.Errorf("mmap_addr result for page %d = %v, want %v", (test.address-base)/uintptr(pageSize), errno, test.want)
		}
	}
}

func TestABICallRegisters(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectSubprogramABI)
	testenv.RequireKernel(t)
	collection, err := kernelTestCollection(t, "internal/testdata/calls.go", "CallABIRegisters", ebpf.TracePoint)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel tracepoint collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load call-ABI collection: %v", err)
	}
	var initial uint32
	if err := collection.Maps["CallABIResults"].Lookup(uint32(0), &initial); err != nil {
		t.Fatalf("read initial call-ABI result: %v", err)
	}
	if initial != 0 {
		t.Fatalf("initial call-ABI result = %d, want zero", initial)
	}
	attachment, err := link.Tracepoint("syscalls", "sys_enter_execve", collection.Programs["CallABIRegisters"], nil)
	if testenv.PermissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
		t.Fatalf("call-ABI tracepoint attachment is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("attach call-ABI program: %v", err)
	}
	defer attachment.Close()

	command := exec.Command("true")
	if err := command.Start(); err != nil {
		t.Fatalf("trigger execve tracepoint: %v", err)
	}
	wantPID := uint32(command.Process.Pid)
	if err := command.Wait(); err != nil {
		t.Fatalf("wait for tracepoint trigger: %v", err)
	}
	var got uint32
	if err := collection.Maps["CallABIResults"].Lookup(uint32(0), &got); err != nil {
		t.Fatalf("read call-ABI result: %v", err)
	}
	want := uint32(uint64(wantPID)*6 + 10)
	if got != want {
		t.Fatalf("call-ABI result for PID %d = %d, want %d", wantPID, got, want)
	}
}

const (
	workqueueMapName       = "WorkItems"
	workqueueTriggerName   = "WorkqueueTrigger"
	workqueueCallbackName  = "workqueue_callback"
	workqueueInputOffset   = 16
	workqueueResultOffset  = 20
	workqueueCountOffset   = 24
	workqueueValueSize     = 32
	workqueueItemCount     = 3
	workqueueCallbackLimit = 5 * time.Second
)

// TestAsyncWorkqueueCallbacks verifies that three separately initialized
// BPF work items execute their callback and publish their own input exactly
// once. The matrix kernels before workqueue support skip this case.
func TestAsyncWorkqueueCallbacks(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatalf("load kernel BTF for workqueue kfunc resolution: %v", err)
	}
	kfuncIDs, err := resolveWorkqueueKfuncIDs(kernelTypes)
	if errors.Is(err, btf.ErrNotFound) {
		testenv.SkipUnsupported(t, "workqueue", "kernel does not expose the BPF workqueue kfuncs: %v", err)
	}
	if err != nil {
		t.Fatalf("resolve BPF workqueue kfuncs from kernel BTF: %v", err)
	}
	t.Logf("kernel workqueue kfunc BTF IDs: init=%d %s=%d start=%d",
		kfuncIDs.init, kfuncIDs.setCallbackName, kfuncIDs.setCallback, kfuncIDs.start)

	spec := workqueueCollectionSpec(kfuncIDs)
	testenv.RecordCollection(t, spec)
	collection, err := ebpf.NewCollection(spec)
	testenv.RecordVerifierOutcome(t, err)
	if err != nil {
		t.Fatalf("load BPF workqueue program and map: %s", formatKernelLoadError(err))
	}
	defer collection.Close()

	items := collection.Maps[workqueueMapName]
	inputs := [...]uint32{11, 22, 33}
	for index, input := range inputs {
		value := make([]byte, workqueueValueSize)
		binary.NativeEndian.PutUint32(value[workqueueInputOffset:], input)
		if err := items.Update(int32(index), value, ebpf.UpdateAny); err != nil {
			t.Fatalf("seed work item %d: %v", index, err)
		}
	}

	packet := testenv.NetworkTestRunPacket(nil)
	program := collection.Programs[workqueueTriggerName]
	gotAction, err := testenv.ProgramRun(t, program, &ebpf.RunOptions{Data: packet})
	if err != nil {
		t.Fatalf("run workqueue trigger: %v", err)
	}
	if gotAction != testenv.TCOK {
		t.Fatalf("trigger action = %d, want TC_ACT_OK (%d)", gotAction, testenv.TCOK)
	}

	deadline := time.Now().Add(workqueueCallbackLimit)
	results := make([][]byte, workqueueItemCount)
	for {
		complete := true
		for index := range results {
			results[index] = make([]byte, workqueueValueSize)
			if err := items.Lookup(int32(index), &results[index]); err != nil {
				t.Fatalf("read work item %d: %v", index, err)
			}
			result := binary.NativeEndian.Uint32(results[index][workqueueResultOffset:])
			count := binary.NativeEndian.Uint32(results[index][workqueueCountOffset:])
			if count != 1 || result != inputs[index] {
				complete = false
			}
		}
		if complete {
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("callback results after %s = %+v, want one result for each input %v", workqueueCallbackLimit, results, inputs)
		}
		time.Sleep(time.Millisecond)
	}

	for index, result := range results {
		resultValue := binary.NativeEndian.Uint32(result[workqueueResultOffset:])
		count := binary.NativeEndian.Uint32(result[workqueueCountOffset:])
		if resultValue != inputs[index] || count != 1 {
			t.Errorf("work item %d result/count = %d/%d, want %d/1", index, resultValue, count, inputs[index])
		}
	}
}

type asyncKernelCase struct {
	name       string
	packet     []byte
	wantResult map[uint32]uint32
	wantCalls  map[uint32]uint32
}

func TestAsyncWorkqueueLaunches(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelWorkqueueSupport(t)
	tests := []struct {
		entry string
		cases []asyncKernelCase
	}{
		{
			entry: "AsyncDirectNoArgs",
			cases: []asyncKernelCase{{
				name:       "publishes one result",
				packet:     testenv.NetworkTestRunPacket(nil),
				wantResult: map[uint32]uint32{0: 101},
				wantCalls:  map[uint32]uint32{0: 1},
			}},
		},
		{
			entry: "AsyncScalarArgument",
			cases: []asyncKernelCase{
				{
					name:       "preserves zero",
					packet:     asyncPacketWords(0),
					wantResult: map[uint32]uint32{1: 0},
					wantCalls:  map[uint32]uint32{1: 1},
				},
				{
					name:       "preserves mixed bits",
					packet:     asyncPacketWords(0x78563412),
					wantResult: map[uint32]uint32{1: 0x78563412},
					wantCalls:  map[uint32]uint32{1: 1},
				},
				{
					name:       "preserves all data bits",
					packet:     asyncPacketWords(0xffffffff),
					wantResult: map[uint32]uint32{1: 0xffffffff},
					wantCalls:  map[uint32]uint32{1: 1},
				},
			},
		},
		{
			entry: "AsyncHelperLaunch",
			cases: []asyncKernelCase{{
				name:       "forwards the packet value through a helper",
				packet:     asyncPacketWords(0x10293847),
				wantResult: map[uint32]uint32{1: 0x10293847},
				wantCalls:  map[uint32]uint32{1: 1},
			}},
		},
		{
			entry: "AsyncScalarClosure",
			cases: []asyncKernelCase{
				{
					name:       "captures zero",
					packet:     asyncPacketWords(0),
					wantResult: map[uint32]uint32{2: 0},
					wantCalls:  map[uint32]uint32{2: 1},
				},
				{
					name:       "captures mixed bits",
					packet:     asyncPacketWords(0xabcdef01),
					wantResult: map[uint32]uint32{2: 0xabcdef01},
					wantCalls:  map[uint32]uint32{2: 1},
				},
			},
		},
		{
			entry: "AsyncDistinctCallSites",
			cases: []asyncKernelCase{{
				name:       "publishes the complete result set",
				packet:     testenv.NetworkTestRunPacket(nil),
				wantResult: map[uint32]uint32{3: 11, 4: 22, 5: 33},
				wantCalls:  map[uint32]uint32{3: 1, 4: 1, 5: 1},
			}},
		},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := kernelTestCollection(t, "internal/testdata/async.go", test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("load %s: %s", test.entry, formatKernelLoadError(err))
			}
			program := collection.Programs[test.entry]
			for _, testCase := range test.cases {
				t.Run(testCase.name, func(t *testing.T) {
					runAsyncKernelCase(t, collection, program, testCase, testenv.XDPPass)
				})
			}
		})
	}
}

func TestAsyncTimers(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	tests := []struct {
		entry       string
		wantResults map[uint32]uint32
		wantCalls   map[uint32]uint32
	}{
		{
			entry:       "AsyncAfterFunc",
			wantResults: map[uint32]uint32{10: 73},
			wantCalls:   map[uint32]uint32{10: 1},
		},
		{
			entry:       "AsyncAfterFuncDistinctSites",
			wantResults: map[uint32]uint32{10: 73, 11: 83, 12: 93},
			wantCalls:   map[uint32]uint32{10: 1, 11: 1, 12: 1},
		},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := kernelTestCollection(t, "internal/testdata/async.go", test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("load %s: %s", test.entry, formatKernelLoadError(err))
			}
			runAsyncKernelCase(t, collection, collection.Programs[test.entry], asyncKernelCase{
				name:       "timer callback publishes the exact record once",
				packet:     testenv.NetworkTestRunPacket(nil),
				wantResult: test.wantResults,
				wantCalls:  test.wantCalls,
			}, testenv.XDPPass)
		})
	}
}

func TestAsyncTimerAdmissionFailure(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	for _, test := range []struct {
		name  string
		setup func(*testing.T, *ebpf.Map)
	}{
		{
			name: "no free timer slot",
			setup: func(t *testing.T, timerMap *ebpf.Map) {
				setAsyncWorkItemPoolBusy(t, timerMap)
			},
		},
		{
			name: "start on an uninitialized timer",
			setup: func(t *testing.T, timerMap *ebpf.Map) {
				value := make([]byte, timerMap.ValueSize())
				binary.NativeEndian.PutUint32(value[asyncStateOffset:], asyncStateIdle)
				if err := timerMap.Update(uint32(0), value, ebpf.UpdateAny); err != nil {
					t.Fatalf("seed idle uninitialized timer: %v", err)
				}
			},
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncAfterFunc", ebpf.XDP)
			if err != nil {
				t.Fatalf("load AsyncAfterFunc: %s", formatKernelLoadError(err))
			}
			resetAsyncObservations(t, collection)
			timerMap := generatedWorkItemMap(t, collection)
			test.setup(t, timerMap)
			action, err := testenv.ProgramRun(t, collection.Programs["AsyncAfterFunc"], &ebpf.RunOptions{Data: testenv.NetworkTestRunPacket(nil)})
			if err != nil {
				t.Fatalf("run timer admission failure case: %v", err)
			}
			if action != testenv.XDPDrop {
				t.Fatalf("timer admission failure action = %d, want XDP_DROP (%d)", action, testenv.XDPDrop)
			}
			waitForAsyncObservations(t, collection, test.name, nil, nil)
			if test.name == "no free timer slot" {
				if got := readAsyncWorkItemStates(t, timerMap); !slices.Equal(got, repeatedAsyncState(asyncStateBusy)) {
					t.Fatalf("timer states after pool exhaustion = %v, want all busy", got)
				}
			} else {
				states := readAsyncWorkItemStates(t, timerMap)
				if states[0] != asyncStateIdle || !slices.Equal(states[1:], repeatedAsyncState(asyncStateUninitialized)[:internal.AsyncWorkItemCount-1]) {
					t.Fatalf("timer states after start failure = %v, want reserved slot released and remaining slots uninitialized", states)
				}
			}
		})
	}
}

func runAsyncKernelCase(t *testing.T, collection *ebpf.Collection, program *ebpf.Program, testCase asyncKernelCase, wantAction uint32) {
	t.Helper()
	resetAsyncObservations(t, collection)
	action, err := testenv.ProgramRun(t, program, &ebpf.RunOptions{Data: testCase.packet})
	if err != nil {
		t.Fatalf("run with packet % x: %v", testCase.packet, err)
	}
	if action != wantAction {
		t.Fatalf("action for packet % x = %d, want %d", testCase.packet, action, wantAction)
	}
	caseDescription := fmt.Sprintf("%s packet % x", testCase.name, testCase.packet)
	waitForAsyncObservations(t, collection, caseDescription, testCase.wantResult, testCase.wantCalls)
	waitForAsyncWorkItemPoolsIdle(t, collection)
}

func formatKernelLoadError(err error) string {
	var verifierError *ebpf.VerifierError
	if errors.As(err, &verifierError) {
		return fmt.Sprintf("%v\n%s", err, strings.Join(verifierError.Log, "\n"))
	}
	return fmt.Sprintf("%+v", err)
}

func TestAsyncWorkqueueTC(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelWorkqueueSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncTCNoArgs", ebpf.SchedCLS)
	if err != nil {
		t.Fatalf("load internal/testdata/async.go:AsyncTCNoArgs: %s", formatKernelLoadError(err))
	}
	resetAsyncObservations(t, collection)
	packet := testenv.NetworkTestRunPacket(nil)
	action, err := testenv.ProgramRun(t, collection.Programs["AsyncTCNoArgs"], &ebpf.RunOptions{Data: packet})
	if err != nil {
		t.Fatalf("run TC entry with packet % x: %v", packet, err)
	}
	if action != testenv.TCOK {
		t.Fatalf("TC action with packet % x = %d, want TC_ACT_OK (%d)", packet, action, testenv.TCOK)
	}
	waitForAsyncObservations(t, collection, fmt.Sprintf("TC packet % x", packet), map[uint32]uint32{0: 101}, map[uint32]uint32{0: 1})
	waitForAsyncWorkItemPoolsIdle(t, collection)
}

func TestAsyncWorkqueueConcurrentTriggers(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelWorkqueueSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncConcurrentEvents", ebpf.XDP)
	if err != nil {
		t.Fatalf("load internal/testdata/async.go:AsyncConcurrentEvents: %s", formatKernelLoadError(err))
	}
	program := collection.Programs["AsyncConcurrentEvents"]
	resetAsyncObservations(t, collection)
	const launchCount = internal.AsyncWorkItemCount
	var wait sync.WaitGroup
	runErrors := make(chan error, launchCount)
	start := make(chan struct{})
	wait.Add(launchCount)
	for index := range launchCount {
		index := uint32(index)
		value := 0x1000 + index*17
		go func() {
			defer wait.Done()
			<-start
			packet := asyncPacketWords(index, value)
			result, err := program.Run(&ebpf.RunOptions{Data: packet})
			if err != nil {
				runErrors <- internal.WrapError(fmt.Sprintf("run event for key %d value %#x", index, value), err)
				return
			}
			if result != testenv.XDPPass {
				runErrors <- internal.FormatError("event key %d value %#x action = %d, want XDP_PASS (%d)", index, value, result, testenv.XDPPass)
			}
		}()
	}
	close(start)
	wait.Wait()
	close(runErrors)
	for err := range runErrors {
		t.Error(err)
	}
	want := make(map[uint32]uint32, launchCount)
	for index := range launchCount {
		key := uint32(index)
		want[key] = 0x1000 + key*17
	}
	wantCalls := make(map[uint32]uint32, launchCount)
	for index := range launchCount {
		wantCalls[uint32(index)] = 1
	}
	waitForAsyncObservations(t, collection, fmt.Sprintf("concurrent packets with expected values %#v", want), want, wantCalls)
	waitForAsyncWorkItemPoolsIdle(t, collection)
}

func TestAsyncWorkqueueRepeatedScheduling(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelWorkqueueSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncRepeatedScheduling", ebpf.XDP)
	if err != nil {
		t.Fatalf("load internal/testdata/async.go:AsyncRepeatedScheduling: %s", formatKernelLoadError(err))
	}
	program := collection.Programs["AsyncRepeatedScheduling"]
	resetAsyncObservations(t, collection)
	for expected := uint32(1); expected <= 20; expected++ {
		result, err := testenv.ProgramRun(t, program, &ebpf.RunOptions{Data: testenv.NetworkTestRunPacket(nil)})
		if err != nil {
			t.Fatalf("run scheduling attempt %d: %v", expected, err)
		}
		if result != testenv.XDPPass {
			t.Fatalf("scheduling attempt %d for index 7 returned %d, want XDP_PASS (%d); work-item states: %v", expected, result, testenv.XDPPass, readAsyncWorkItemStates(t, generatedWorkItemMap(t, collection)))
		}
		want := map[uint32]uint32{7: expected}
		waitForAsyncObservations(t, collection, fmt.Sprintf("sequential launch %d for key 7", expected), want, want)
		workMap := generatedWorkItemMap(t, collection)
		waitForAsyncWorkItemPoolIdle(t, workMap)
	}
}

func TestAsyncWorkqueueELF(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelWorkqueueSupport(t)
	artifact := kernelProgramArtifact{
		source: "internal/testdata/async.go",
		entry:  "AsyncScalarClosure",
		kind:   ebpf.XDP,
	}
	object, err := kernelTestObject(t, artifact, &internal.Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile async ELF object: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse async ELF object: %v", err)
	}
	collection, err := ebpf.NewCollection(spec)
	testenv.RecordVerifierOutcome(t, err)
	if err != nil {
		t.Fatalf("load async ELF object on kernel: %s", formatKernelLoadError(err))
	}
	closed := false
	t.Cleanup(func() {
		if !closed {
			collection.Close()
		}
	})
	runAsyncKernelCase(t, collection, collection.Programs["AsyncScalarClosure"], asyncKernelCase{
		name:       "ELF closure capture",
		packet:     asyncPacketWords(0x76543210),
		wantResult: map[uint32]uint32{2: 0x76543210},
		wantCalls:  map[uint32]uint32{2: 1},
	}, testenv.XDPPass)
	collection.Close()
	closed = true
}

func TestAsyncWorkqueueOccupiedPool(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelWorkqueueSupport(t)
	for _, test := range []struct {
		entry      string
		program    ebpf.ProgramType
		packet     []byte
		wantAction uint32
	}{
		{entry: "AsyncScalarArgument", program: ebpf.XDP, packet: asyncPacketWords(0xfeed), wantAction: testenv.XDPDrop},
		{entry: "AsyncTCNoArgs", program: ebpf.SchedCLS, packet: testenv.NetworkTestRunPacket(nil), wantAction: testenv.TCShot},
	} {
		t.Run(test.entry, func(t *testing.T) {
			collection, err := kernelTestCollection(t, "internal/testdata/async.go", test.entry, test.program)
			if err != nil {
				t.Fatalf("load %s: %s", test.entry, formatKernelLoadError(err))
			}
			resetAsyncObservations(t, collection)
			workMaps := generatedWorkItemMaps(t, collection)
			if len(workMaps) != 1 {
				t.Fatalf("generated work maps = %d, want 1 for %s", len(workMaps), test.entry)
			}
			setAsyncWorkItemPoolBusy(t, workMaps[0])
			action, err := testenv.ProgramRun(t, collection.Programs[test.entry], &ebpf.RunOptions{Data: test.packet})
			if err != nil {
				t.Fatalf("run %s with packet % x: %v", test.entry, test.packet, err)
			}
			if action != test.wantAction {
				t.Fatalf("%s action with all slots busy = %d, want %d", test.entry, action, test.wantAction)
			}
			waitForAsyncObservations(t, collection, fmt.Sprintf("%s packet % x with all slots busy", test.entry, test.packet), nil, nil)
			if got := readAsyncWorkItemStates(t, workMaps[0]); !slices.Equal(got, repeatedAsyncState(asyncStateBusy)) {
				t.Fatalf("work item states after rejected launch = %v, want all busy", got)
			}
		})
	}
}

func TestAsyncWorkqueueStartFailure(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelWorkqueueSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncScalarArgument", ebpf.XDP)
	if err != nil {
		t.Fatalf("load internal/testdata/async.go:AsyncScalarArgument: %s", formatKernelLoadError(err))
	}
	workMap := generatedWorkItemMap(t, collection)
	resetAsyncObservations(t, collection)
	value := make([]byte, workMap.ValueSize())
	binary.NativeEndian.PutUint32(value[asyncStateOffset:], asyncStateIdle)
	if err := workMap.Update(uint32(0), value, ebpf.UpdateAny); err != nil {
		t.Fatalf("seed uninitialized work item: %v", err)
	}
	packet := asyncPacketWords(0xfeed)
	action, err := testenv.ProgramRun(t, collection.Programs["AsyncScalarArgument"], &ebpf.RunOptions{Data: packet})
	if err != nil {
		t.Fatalf("run entry with packet % x and an uninitialized idle work item: %v", packet, err)
	}
	if action != testenv.XDPDrop {
		t.Fatalf("entry action after bpf_wq_start failure = %d, want XDP_DROP (%d)", action, testenv.XDPDrop)
	}
	states := readAsyncWorkItemStates(t, workMap)
	if states[0] != asyncStateIdle {
		t.Fatalf("failed work item state = %d, want idle (%d)", states[0], asyncStateIdle)
	}
	waitForAsyncObservations(t, collection, fmt.Sprintf("start-failure packet % x", packet), nil, nil)
	waitForAsyncWorkItemPoolIdle(t, workMap)
}

func TestAsyncWorkqueuePartialAdmission(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelWorkqueueSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/async.go", "AsyncEarlierSubmissionSurvivesLaterFailure", ebpf.XDP)
	if err != nil {
		t.Fatalf("load partial-admission entry: %s", formatKernelLoadError(err))
	}
	resetAsyncObservations(t, collection)
	workMaps := generatedWorkItemMaps(t, collection)
	if len(workMaps) != 2 {
		t.Fatalf("generated work maps = %d, want one for each launch site", len(workMaps))
	}
	setAsyncWorkItemPoolBusy(t, workMaps[1])
	packet := testenv.NetworkTestRunPacket(nil)
	action, err := testenv.ProgramRun(t, collection.Programs["AsyncEarlierSubmissionSurvivesLaterFailure"], &ebpf.RunOptions{Data: packet})
	if err != nil {
		t.Fatalf("run partial-admission entry with packet % x: %v", packet, err)
	}
	if action != testenv.XDPDrop {
		t.Fatalf("action after second launch site found a busy pool = %d, want XDP_DROP (%d)", action, testenv.XDPDrop)
	}
	waitForAsyncObservations(t, collection, fmt.Sprintf("partial-admission packet % x", packet), map[uint32]uint32{8: 41}, map[uint32]uint32{8: 1})
	waitForAsyncWorkItemPoolIdle(t, workMaps[0])
	if got := readAsyncWorkItemStates(t, workMaps[1]); !slices.Equal(got, repeatedAsyncState(asyncStateBusy)) {
		t.Fatalf("second launch site's states = %v, want all busy", got)
	}
}

func generatedWorkItemMap(t *testing.T, collection *ebpf.Collection) *ebpf.Map {
	t.Helper()
	workMaps := generatedWorkItemMaps(t, collection)
	if len(workMaps) != 1 {
		t.Fatalf("generated work maps = %d, want 1", len(workMaps))
	}
	return workMaps[0]
}

func generatedWorkItemMaps(t *testing.T, collection *ebpf.Collection) []*ebpf.Map {
	t.Helper()
	names := make([]string, 0, len(collection.Maps))
	for name := range collection.Maps {
		if strings.HasPrefix(name, internal.AsyncMapNamePrefix) {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	if len(names) == 0 {
		t.Fatalf("collection maps %v contain no generated work map", collection.Maps)
	}
	workMaps := make([]*ebpf.Map, 0, len(names))
	for _, name := range names {
		workMaps = append(workMaps, collection.Maps[name])
	}
	return workMaps
}

// setAsyncWorkItemPoolBusy injects allocator state for deterministic failure tests.
// It does not model callbacks that are active in the kernel workqueue.
func setAsyncWorkItemPoolBusy(t *testing.T, workMap *ebpf.Map) {
	t.Helper()
	for key := range internal.AsyncWorkItemCount {
		value := make([]byte, workMap.ValueSize())
		binary.NativeEndian.PutUint32(value[asyncStateOffset:], asyncStateBusy)
		if err := workMap.Update(uint32(key), value, ebpf.UpdateAny); err != nil {
			t.Fatalf("set generated work item %d busy: %v", key, err)
		}
	}
}

func repeatedAsyncState(state uint32) []uint32 {
	states := make([]uint32, internal.AsyncWorkItemCount)
	for index := range states {
		states[index] = state
	}
	return states
}

func waitForAsyncWorkItemPoolIdle(t *testing.T, workMap *ebpf.Map) {
	t.Helper()
	deadline := time.Now().Add(workqueueCallbackLimit)
	for {
		idle := true
		for _, state := range readAsyncWorkItemStates(t, workMap) {
			if state != asyncStateUninitialized && state != asyncStateIdle {
				idle = false
			}
		}
		if idle {
			return
		}
		if time.Now().After(deadline) {
			t.Fatalf("generated work item pool did not become idle after callback completion; states: %v", readAsyncWorkItemStates(t, workMap))
		}
		time.Sleep(time.Millisecond)
	}
}

func waitForAsyncWorkItemPoolsIdle(t *testing.T, collection *ebpf.Collection) {
	t.Helper()
	for _, workMap := range generatedWorkItemMaps(t, collection) {
		waitForAsyncWorkItemPoolIdle(t, workMap)
	}
}

func readAsyncWorkItemStates(t *testing.T, workMap *ebpf.Map) []uint32 {
	t.Helper()
	states := make([]uint32, internal.AsyncWorkItemCount)
	for key := range internal.AsyncWorkItemCount {
		value := make([]byte, workMap.ValueSize())
		if err := workMap.Lookup(uint32(key), &value); err != nil {
			t.Fatalf("read generated work item %d: %v", key, err)
		}
		states[key] = binary.NativeEndian.Uint32(value[asyncStateOffset:])
	}
	return states
}

func requireKernelWorkqueueSupport(t *testing.T) {
	t.Helper()
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatalf("load kernel BTF for workqueue kfunc resolution: %v", err)
	}
	if _, err := internal.ResolveAsyncKfuncIDs(kernelTypes); err != nil {
		if errors.Is(err, btf.ErrNotFound) {
			testenv.SkipUnsupported(t, "workqueue", "kernel does not expose the required BPF workqueue kfuncs: %v", err)
		}
		t.Fatalf("resolve BPF workqueue kfuncs: %v", err)
	}
}

func asyncPacketWords(words ...uint32) []byte {
	packet := make([]byte, 14+4*len(words))
	for index, word := range words {
		binary.LittleEndian.PutUint32(packet[14+4*index:], word)
	}
	return packet
}

const asyncUnwrittenResult uint32 = 0xdeadbeef

func resetAsyncObservations(t *testing.T, collection *ebpf.Collection) {
	t.Helper()
	resultMap := collection.Maps["AsyncResults"]
	countMap := collection.Maps["AsyncCalls"]
	if resultMap == nil || countMap == nil {
		t.Fatalf("async output maps are missing: results=%v call-counts=%v", resultMap, countMap)
	}
	for index := range internal.AsyncWorkItemCount {
		key := uint32(index)
		if err := resultMap.Update(key, asyncUnwrittenResult, ebpf.UpdateAny); err != nil {
			t.Fatalf("seed async result %d: %v", key, err)
		}
		if err := countMap.Update(key, uint32(0), ebpf.UpdateAny); err != nil {
			t.Fatalf("reset callback count %d: %v", key, err)
		}
	}
}

func waitForAsyncObservations(t *testing.T, collection *ebpf.Collection, caseDescription string, wantResults, wantCalls map[uint32]uint32) {
	t.Helper()
	resultMap := collection.Maps["AsyncResults"]
	countMap := collection.Maps["AsyncCalls"]
	if resultMap == nil || countMap == nil {
		t.Fatalf("async output maps are missing for %s: results=%v call-counts=%v", caseDescription, resultMap, countMap)
	}
	wantResultSnapshot := asyncObservationSnapshot(t, wantResults, asyncUnwrittenResult)
	wantCallSnapshot := asyncObservationSnapshot(t, wantCalls, 0)
	deadline := time.Now().Add(workqueueCallbackLimit)
	for {
		gotResults := readAsyncObservationMap(t, resultMap, caseDescription+" result")
		gotCalls := readAsyncObservationMap(t, countMap, caseDescription+" callback count")
		if slices.Equal(gotResults, wantResultSnapshot) && slices.Equal(gotCalls, wantCallSnapshot) {
			return
		}
		if time.Now().After(deadline) {
			t.Fatalf("async observations for %s = results %#v, callback counts %#v; want results %#v, callback counts %#v", caseDescription, gotResults, gotCalls, wantResultSnapshot, wantCallSnapshot)
		}
		time.Sleep(time.Millisecond)
	}
}

func asyncObservationSnapshot(t *testing.T, values map[uint32]uint32, defaultValue uint32) []uint32 {
	t.Helper()
	snapshot := make([]uint32, internal.AsyncWorkItemCount)
	for index := range snapshot {
		snapshot[index] = defaultValue
	}
	for index, value := range values {
		if index >= internal.AsyncWorkItemCount {
			t.Fatalf("async observation index %d exceeds the result array", index)
		}
		snapshot[index] = value
	}
	return snapshot
}

func readAsyncObservationMap(t *testing.T, observationMap *ebpf.Map, label string) []uint32 {
	t.Helper()
	values := make([]uint32, internal.AsyncWorkItemCount)
	for index := range values {
		if err := observationMap.Lookup(uint32(index), &values[index]); err != nil {
			t.Fatalf("read async %s at index %d: %v", label, index, err)
		}
	}
	return values
}

type workqueueKfuncIDs struct {
	init            btf.TypeID
	setCallback     btf.TypeID
	setCallbackName string
	start           btf.TypeID
}

func resolveWorkqueueKfuncIDs(kernelTypes *btf.Spec) (workqueueKfuncIDs, error) {
	lookup := func(name string) (btf.TypeID, error) {
		var function *btf.Func
		if err := kernelTypes.TypeByName(name, &function); err != nil {
			return 0, internal.WrapError(fmt.Sprintf("look up %s", name), err)
		}
		return kernelTypes.TypeID(function)
	}

	initID, err := lookup("bpf_wq_init")
	if err != nil {
		return workqueueKfuncIDs{}, err
	}
	setCallbackName := "bpf_wq_set_callback"
	setCallbackID, err := lookup(setCallbackName)
	if errors.Is(err, btf.ErrNotFound) {
		// Kernels before v7.0 expose the implementation kfunc directly. The
		// public wrapper was added later; both have the same three explicit
		// arguments because the implementation's program argument is implicit.
		setCallbackName = "bpf_wq_set_callback_impl"
		setCallbackID, err = lookup(setCallbackName)
	}
	if err != nil {
		return workqueueKfuncIDs{}, err
	}
	startID, err := lookup("bpf_wq_start")
	if err != nil {
		return workqueueKfuncIDs{}, err
	}
	return workqueueKfuncIDs{
		init:            initID,
		setCallback:     setCallbackID,
		setCallbackName: setCallbackName,
		start:           startID,
	}, nil
}

func workqueueCollectionSpec(kfuncIDs workqueueKfuncIDs) *ebpf.CollectionSpec {
	uint32Type := &btf.Int{Name: "unsigned int", Size: 4, Encoding: btf.Unsigned}
	int32Type := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	uint64Type := &btf.Int{Name: "unsigned long long", Size: 8, Encoding: btf.Unsigned}
	workqueueType := &btf.Struct{
		Name: "bpf_wq",
		Size: 16,
		Members: []btf.Member{{
			Name:   "__opaque",
			Type:   &btf.Array{Index: int32Type, Type: uint64Type, Nelems: 2},
			Offset: 0,
		}},
	}
	valueType := &btf.Struct{
		Name: "workqueue_test_value",
		Size: workqueueValueSize,
		Members: []btf.Member{
			{Name: "work", Type: workqueueType, Offset: 0},
			{Name: "input", Type: uint32Type, Offset: btf.Bits(workqueueInputOffset * 8)},
			{Name: "result", Type: uint32Type, Offset: btf.Bits(workqueueResultOffset * 8)},
			{Name: "count", Type: uint32Type, Offset: btf.Bits(workqueueCountOffset * 8)},
		},
	}
	workItems := &ebpf.MapSpec{
		Name:       workqueueMapName,
		Type:       ebpf.Array,
		KeySize:    4,
		ValueSize:  workqueueValueSize,
		MaxEntries: workqueueItemCount,
		Key:        int32Type,
		Value:      valueType,
	}
	trigger := &ebpf.ProgramSpec{
		Name:         "wq_trigger",
		Type:         ebpf.SchedCLS,
		SectionName:  "tc",
		License:      "GPL",
		Instructions: workqueueInstructions(kfuncIDs),
	}
	return &ebpf.CollectionSpec{
		Maps:     map[string]*ebpf.MapSpec{workqueueMapName: workItems},
		Programs: map[string]*ebpf.ProgramSpec{workqueueTriggerName: trigger},
	}
}

func workqueueInstructions(kfuncIDs workqueueKfuncIDs) asm.Instructions {
	var instructions asm.Instructions
	for index := range workqueueItemCount {
		instructions = append(instructions,
			asm.StoreImm(asm.RFP, -4, int64(index), asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference(workqueueMapName),
			asm.Mov.Reg(asm.R2, asm.RFP),
			asm.Add.Imm(asm.R2, -4),
			asm.FnMapLookupElem.Call(),
			asm.JEq.Imm(asm.R0, 0, "workqueue_setup_failed"),
			asm.Mov.Reg(asm.R6, asm.R0),
			asm.Mov.Reg(asm.R1, asm.R6),
			asm.LoadMapPtr(asm.R2, 0).WithReference(workqueueMapName),
			asm.Mov.Imm(asm.R3, 0),
			workqueueKfuncCall(kfuncIDs.init),
			asm.JNE.Imm(asm.R0, 0, "workqueue_setup_failed"),
			asm.Mov.Reg(asm.R1, asm.R6),
		)

		callback := asm.LoadImm(asm.R2, -1, asm.DWord).WithReference(workqueueCallbackName)
		callback.Src = asm.PseudoFunc
		instructions = append(instructions,
			callback,
			asm.Mov.Imm(asm.R3, 0),
			workqueueKfuncCall(kfuncIDs.setCallback),
			asm.JNE.Imm(asm.R0, 0, "workqueue_setup_failed"),
			asm.Mov.Reg(asm.R1, asm.R6),
			asm.Mov.Imm(asm.R2, 0),
			workqueueKfuncCall(kfuncIDs.start),
			asm.JNE.Imm(asm.R0, 0, "workqueue_setup_failed"),
		)
	}

	instructions[0] = instructions[0].WithSymbol(workqueueTriggerName)
	instructions[0] = btf.WithFuncMetadata(instructions[0], workqueueEntryBTF())
	instructions = append(instructions, asm.Mov.Imm(asm.R0, testenv.TCOK), asm.Return())

	failed := asm.Mov.Imm(asm.R0, testenv.TCShot).WithSymbol("workqueue_setup_failed")
	instructions = append(instructions, failed, asm.Return())

	callback := asm.LoadMem(asm.R4, asm.R3, workqueueInputOffset, asm.Word).WithSymbol(workqueueCallbackName)
	callback = btf.WithFuncMetadata(callback, workqueueCallbackBTF())
	instructions = append(instructions,
		callback,
		asm.StoreMem(asm.R3, workqueueResultOffset, asm.R4, asm.Word),
		asm.LoadMem(asm.R4, asm.R3, workqueueCountOffset, asm.Word),
		asm.Add.Imm(asm.R4, 1),
		asm.StoreMem(asm.R3, workqueueCountOffset, asm.R4, asm.Word),
		asm.Mov.Imm(asm.R0, 0),
		asm.Return(),
	)
	return instructions
}

func workqueueKfuncCall(id btf.TypeID) asm.Instruction {
	return asm.Instruction{
		OpCode:   asm.OpCode(asm.JumpClass).SetJumpOp(asm.Call),
		Src:      asm.PseudoKfuncCall,
		Constant: int64(id),
	}
}

func workqueueEntryBTF() *btf.Func {
	return &btf.Func{
		Name:    workqueueTriggerName,
		Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Return: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
			Params: []btf.FuncParam{{Name: "ctx", Type: &btf.Pointer{Target: &btf.Void{}}}},
		},
	}
}

func workqueueCallbackBTF() *btf.Func {
	intType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	voidPointer := &btf.Pointer{Target: &btf.Void{}}
	return &btf.Func{
		Name:    workqueueCallbackName,
		Linkage: btf.StaticFunc,
		Type: &btf.FuncProto{
			Return: intType,
			Params: []btf.FuncParam{
				{Name: "map", Type: voidPointer},
				{Name: "key", Type: &btf.Pointer{Target: intType}},
				{Name: "value", Type: voidPointer},
			},
		},
	}
}

func TestBPFMapsArrayUpdate(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapArray)
	t.Parallel()
	testenv.RequireKernel(t)

	collection, err := kernelTestCollection(t, "internal/testdata/maps.go", "ArrayUpdate", ebpf.TracePoint)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}

	attachment, err := link.Tracepoint("syscalls", "sys_enter_execve", collection.Programs["ArrayUpdate"], nil)
	if testenv.PermissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
		t.Fatalf("tracepoint attachment is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer attachment.Close()

	command := exec.Command("true")
	if err := command.Start(); err != nil {
		t.Fatalf("trigger execve tracepoint: %v", err)
	}
	wantPID := uint32(command.Process.Pid)
	if err := command.Wait(); err != nil {
		t.Fatalf("wait for tracepoint trigger: %v", err)
	}
	var results [8]uint32
	for index := range results {
		if err := collection.Maps["Results"].Lookup(uint32(index), &results[index]); err != nil {
			t.Fatalf("read result map entry %d: %v", index, err)
		}
	}
	wantResults := [8]uint32{}
	wantResults[1] = wantPID
	if results != wantResults {
		t.Fatalf("result map = %v, want %v", results, wantResults)
	}
}

func TestBPFMapsHashLookup(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapHash)
	t.Parallel()
	testenv.RequireKernel(t)
	collection, err := kernelTestCollection(t, "internal/testdata/maps.go", "HashLookup", ebpf.XDP)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load hash lookup collection: %v", err)
	}
	program := collection.Programs["HashLookup"]
	if err := collection.Maps["Counts"].Update(uint32(7), uint64(0x1_0000_002a), ebpf.UpdateAny); err != nil {
		t.Fatalf("seed hash map: %v", err)
	}
	for _, test := range []struct {
		name string
		key  uint32
		want uint32
	}{
		{name: "present key truncates to packet width", key: 7, want: 42},
		{name: "missing key returns zero", key: 99, want: 0},
	} {
		t.Run(test.name, func(t *testing.T) {
			got, err := testenv.ProgramResult(t, program, testenv.XDPPacketWords(0, test.key))
			if err != nil {
				t.Fatalf("run hash lookup: %v", err)
			}
			if got != test.want {
				t.Fatalf("packet result = %d, want %d", got, test.want)
			}
		})
	}
}

func TestBPFMapsCollectionIsolation(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapArray)
	t.Parallel()
	testenv.RequireKernel(t)

	load := func(t *testing.T) (*ebpf.Collection, *ebpf.Program) {
		t.Helper()
		collection, err := kernelTestCollection(t, "internal/testdata/maps.go", "ArrayUpdateXDP", ebpf.XDP)
		if err != nil {
			t.Fatalf("load isolated collection: %v", err)
		}
		return collection, collection.Programs["ArrayUpdateXDP"]
	}

	first, firstProgram := load(t)
	second, secondProgram := load(t)
	var value uint32
	if err := second.Maps["Results"].Lookup(uint32(2), &value); err != nil {
		t.Fatal(err)
	}
	if value != 0 {
		t.Fatalf("new collection map value = %d, want zero", value)
	}
	packet := testenv.NetworkTestRunPacket(make([]byte, 14))
	if action, output, err := testenv.ProgramTest(t, firstProgram, packet); err != nil || action != testenv.XDPPass {
		t.Fatalf("run first collection: action=%d error=%v", action, err)
	} else if !bytes.Equal(output, packet) {
		t.Fatalf("first collection packet output = %x, want unchanged %x", output, packet)
	}
	if err := first.Maps["Results"].Lookup(uint32(2), &value); err != nil {
		t.Fatal(err)
	}
	if value != 42 {
		t.Fatalf("first collection map value = %d, want 42", value)
	}
	if err := second.Maps["Results"].Lookup(uint32(2), &value); err != nil {
		t.Fatal(err)
	}
	if value != 0 {
		t.Fatalf("second collection map value = %d after first run, want zero", value)
	}
	if action, output, err := testenv.ProgramTest(t, secondProgram, packet); err != nil || action != testenv.XDPPass {
		t.Fatalf("run second collection: action=%d error=%v", action, err)
	} else if !bytes.Equal(output, packet) {
		t.Fatalf("second collection packet output = %x, want unchanged %x", output, packet)
	}
}

func TestBPFMapsRingBuffer(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapRingBuffer)
	t.Parallel()
	testenv.RequireKernel(t)

	collection, err := kernelTestCollection(t, "internal/testdata/maps.go", "EmitEvent", ebpf.TracePoint)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}

	reader, err := ringbuf.NewReader(collection.Maps["Events"])
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("ring buffer reading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer reader.Close()

	attachment, err := link.Tracepoint("syscalls", "sys_enter_execve", collection.Programs["EmitEvent"], nil)
	if testenv.PermissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
		t.Fatalf("tracepoint attachment is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer attachment.Close()

	command := exec.Command("true")
	if err := command.Start(); err != nil {
		t.Fatalf("trigger execve tracepoint: %v", err)
	}
	wantPID := uint32(command.Process.Pid)
	if err := command.Wait(); err != nil {
		t.Fatalf("wait for tracepoint trigger: %v", err)
	}
	testenv.ReadSingleKernelTraceEvent(t, reader, testenv.KernelTraceEvent{PID: wantPID, Kind: 1, Value: 42})
}

func TestBPFMapsHashDelete(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapHash)
	t.Parallel()
	testenv.RequireKernel(t)
	coll, err := kernelTestCollection(t, "internal/testdata/maps.go", "HashDeleteOp", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	var key uint32 = 7
	var val uint64 = 123
	if err := coll.Maps["DelMap"].Put(key, val); err != nil {
		t.Fatal(err)
	}
	pkt := make([]byte, 64)
	pkt[0] = 7
	// Present key -> Delete returns true -> XDPDrop (1).
	if action, _, err := testenv.ProgramTest(t, coll.Programs["HashDeleteOp"], pkt); err != nil || action != 1 {
		t.Fatalf("delete present key: action=%d err=%v, want XDPDrop(1)", action, err)
	}
	// Absent key -> Delete returns false -> XDPPass (2).
	if action, _, err := testenv.ProgramTest(t, coll.Programs["HashDeleteOp"], pkt); err != nil || action != testenv.XDPPass {
		t.Fatalf("delete absent key: action=%d err=%v, want XDPPass(2)", action, err)
	}
}

func TestBPFMapsAggregateLayout(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapHash)
	t.Parallel()
	testenv.RequireKernel(t)
	coll, err := kernelTestCollection(t, "internal/testdata/maps.go", "AggregateMapOp", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	pkt := make([]byte, 64)
	if action, _, err := testenv.ProgramTest(t, coll.Programs["AggregateMapOp"], pkt); err != nil || action != testenv.XDPPass {
		t.Fatalf("aggregate map op: action=%d err=%v, want XDPPass(2)", action, err)
	}
}

func TestBPFMapsPerCPUAndLRU(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapHash)
	t.Parallel()
	testenv.RequireKernel(t)
	for _, entry := range []string{"PerCPUHashOp", "PerCPUArrayOp", "LRUHashOp", "LRUPerCPUHashOp"} {
		t.Run(entry, func(t *testing.T) {
			coll, err := kernelTestCollection(t, "internal/testdata/maps.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			pkt := make([]byte, 64)
			if action, _, err := testenv.ProgramTest(t, coll.Programs[entry], pkt); err != nil || action != testenv.XDPPass {
				t.Fatalf("%s: action=%d err=%v, want XDPPass(2)", entry, action, err)
			}
		})
	}
}

func TestBPFMapsLPMTrie(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapLPMTrie)
	t.Parallel()
	testenv.RequireKernel(t)
	coll, err := kernelTestCollection(t, "internal/testdata/maps.go", "LPMTrieIPv4Op", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	type lpmKey4 struct {
		PrefixLen uint32
		Addr      [4]byte
	}
	if err := coll.Maps["Routes4"].Put(lpmKey4{PrefixLen: 8, Addr: [4]byte{10, 0, 0, 0}}, uint32(testenv.XDPPass)); err != nil {
		t.Fatal(err)
	}
	pkt := make([]byte, 64)
	pkt[0] = 10 // 10.1.2.3 matches 10.0.0.0/8 route
	if action, _, err := testenv.ProgramTest(t, coll.Programs["LPMTrieIPv4Op"], pkt); err != nil || action != testenv.XDPPass {
		t.Fatalf("LPMTrie match: action=%d err=%v, want XDPPass(2)", action, err)
	}
	pkt[0] = 192 // 192.1.2.3 misses 10.0.0.0/8 route -> XDPDrop(1)
	if action, _, err := testenv.ProgramTest(t, coll.Programs["LPMTrieIPv4Op"], pkt); err != nil || action != 1 {
		t.Fatalf("LPMTrie miss: action=%d err=%v, want XDPDrop(1)", action, err)
	}
}

func TestBPFMapsQueueStackBloom(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapQueueStackBloom)
	t.Parallel()
	testenv.RequireKernel(t)
	for _, entry := range []string{"QueueOps", "StackOps", "BloomFilterOps"} {
		t.Run(entry, func(t *testing.T) {
			if entry == "BloomFilterOps" {
				m, probeErr := ebpf.NewMap(&ebpf.MapSpec{Type: ebpf.BloomFilter, ValueSize: 4, MaxEntries: 4})
				if probeErr != nil {
					testenv.SkipUnsupported(t, "map.bloom_filter", "kernel does not support BPF_MAP_TYPE_BLOOM_FILTER: %v", probeErr)
				}
				m.Close()
			}
			coll, err := kernelTestCollection(t, "internal/testdata/maps.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			pkt := make([]byte, 64)
			if action, _, err := testenv.ProgramTest(t, coll.Programs[entry], pkt); err != nil || action != testenv.XDPPass {
				t.Fatalf("%s: action=%d err=%v, want XDPPass(2)", entry, action, err)
			}
		})
	}
}

func TestBPFMapsRingSend(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapRingBuffer)
	t.Parallel()
	testenv.RequireKernel(t)
	coll, err := kernelTestCollection(t, "internal/testdata/maps.go", "RingSend", ebpf.XDP)
	if err != nil {
		t.Fatal(err)
	}
	reader, err := ringbuf.NewReader(coll.Maps["Events"])
	if err != nil {
		t.Fatal(err)
	}
	defer reader.Close()
	pkt := make([]byte, 64)
	if action, _, err := testenv.ProgramTest(t, coll.Programs["RingSend"], pkt); err != nil || action != testenv.XDPPass {
		t.Fatalf("RingSend: action=%d err=%v", action, err)
	}
	testenv.ReadSingleKernelTraceEvent(t, reader, testenv.KernelTraceEvent{PID: 1, Kind: 9, Value: 42})
}

func TestPacketsXDPAdjustHeadTail(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramXDP)
	t.Parallel()
	pkt := make([]byte, 64)
	pkt[4] = 1
	runCases(t, []testCase{
		{
			name:    "XDPAdjustHeadTail",
			subject: testenv.SubjectProgramXDP,
			source:  "testdata/network.go",
			entry:   "XDPAdjustHeadTail",
			fn:      fixtures.XDPAdjustHeadTail,
			inputs:  []any{pkt},
		},
	})
}

func TestPacketsXDPFragmentResize(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramXDP)
	testenv.RequireKernel(t)
	if err := features.HaveProgramHelper(ebpf.XDP, asm.FnXdpGetBuffLen); errors.Is(err, ebpf.ErrNotSupported) {
		testenv.SkipUnsupported(t, "xdp_get_buff_len", "kernel lacks bpf_xdp_get_buff_len: %v", err)
	} else if err != nil {
		t.Fatalf("probe bpf_xdp_get_buff_len: %v", err)
	}
	// BPF_PROG_TEST_RUN puts the bytes beyond the linear XDP head in fragments.
	pkt := make([]byte, 9000)
	for i := range pkt {
		pkt[i] = byte(i)
	}
	for _, tc := range []struct {
		entry string
		fn    func(*ruraq.XDP) ruraq.Verdict
	}{
		{"XDPDataFirst64", fixtures.XDPDataFirst64},
		{"XDPDataPrefixSlice", fixtures.XDPDataPrefixSlice},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			col, err := kernelTestCollection(t, "internal/testdata/network.go", tc.entry, ebpf.XDP, &internal.Options{Section: "xdp.frags"})
			if err != nil {
				t.Fatal(err)
			}
			ret, out, err := testenv.ProgramTest(t, col.Programs[tc.entry], pkt)
			if err != nil {
				t.Fatal(err)
			}
			want := &ruraq.XDP{Data: slices.Clone(pkt)}
			wantRet := xdpVerdictABI(tc.fn(want))
			if ret != wantRet || len(out) != len(want.Data) {
				t.Fatalf("verdict=%d len=%d, want verdict=%d len=%d", ret, len(out), wantRet, len(want.Data))
			}
			if !bytes.Equal(out, want.Data) {
				t.Fatalf("packet = %x, want %x", out, want.Data)
			}
		})
	}
}

// loadKernelKptrPackage loads a package ELF with one BTF handle shared by its
// maps and programs. Cilium's collection loader creates independent BTF handles
// for maps and programs, while kptr ownership requires both objects to use the
// same kernel BTF identity.
func loadKernelKptrPackage(t *testing.T) (map[string]*ebpf.Program, *ebpf.Map) {
	t.Helper()

	moduleRoot := internal.MaterializeModule(t, "kptr_runtime")
	packageDir := filepath.Join(moduleRoot, "app", "kernel")
	started := time.Now()
	options := &internal.Options{License: "GPL"}
	objects, err := internal.CompilePackageELFs(packageDir, nil, "", options)
	testenv.LogKernelPhase(t, "compile-package", "kptr_runtime", time.Since(started))
	if err != nil {
		t.Fatalf("compile kptr package ELF: %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("kptr package ELF count = %d, want one", len(objects))
	}
	object := objects[0].Object
	recordKernelPackageELF(t, "kptr_runtime", objects[0])

	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse kptr package ELF: %v", err)
	}
	if len(collection.Programs) != 2 {
		t.Fatalf("kptr package programs = %d, want two independent entries", len(collection.Programs))
	}
	mapSpec := collection.Maps["Roots"]
	if mapSpec == nil || len(collection.Maps) != 1 {
		t.Fatalf("kptr package maps = %v, want one Roots map", internal.MapsNames(collection.Maps))
	}

	sharedBTFBuilder, sharedTypes, err := buildSharedKptrBTF(collection.Maps["Roots"], collection.Programs)
	if err != nil {
		t.Fatalf("build compact package BTF: %v", err)
	}
	sharedBTF, err := btf.NewHandle(sharedBTFBuilder)
	if err != nil {
		t.Fatalf("load package BTF once for maps and programs: %v", err)
	}
	defer sharedBTF.Close()

	roots, err := createKernelMapWithBTF(mapSpec, sharedTypes, sharedBTF)
	if err != nil {
		t.Fatalf("create Roots map with shared BTF: %v", err)
	}
	t.Cleanup(func() { roots.Close() })
	verifyKernelKptrMapBTF(t, roots, mapSpec, sharedTypes)

	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatalf("load kernel BTF for kfunc relocations: %v", err)
	}
	programs := make(map[string]*ebpf.Program, len(collection.Programs))
	for _, entry := range []string{"SetAndReplace", "Clear"} {
		programSpec := collection.Programs[entry]
		if programSpec == nil {
			t.Fatalf("kptr package has no program %q", entry)
		}
		program, err := createKernelProgramWithBTF(programSpec, sharedTypes, kernelTypes, sharedBTF, roots, mapSpec)
		if err != nil {
			var loadErr *sharedBTFProgramLoadError
			if errors.As(err, &loadErr) {
				if loadErr.log != "" {
					testenv.RecordVerifierOutcome(t, &ebpf.VerifierError{})
				}
				if denied := internal.DeniedKernelKfuncLog(loadErr.log); denied != "" {
					testenv.SkipUnsupported(t, "syscall-kfunc-denied", "kernel BTF exposes %s but the verifier does not permit it from a sleepable syscall program", denied)
				}
				t.Fatalf("load %s with shared BTF: %v\nfull verifier log:\n%s", entry, err, loadErr.log)
			}
			if testenv.PermissionUnavailable(err) {
				t.Fatalf("kernel rejected the enabled kptr integration load: %v", err)
			}
			t.Fatalf("load %s with shared BTF: %v", entry, err)
		}
		programs[entry] = program
		t.Cleanup(func() { program.Close() })
	}
	testenv.RecordVerifierOutcome(t, nil)
	return programs, roots
}

func buildSharedKptrBTF(mapSpec *ebpf.MapSpec, programs map[string]*ebpf.ProgramSpec) (*btf.Builder, *btf.Spec, error) {
	var builder btf.Builder
	for _, typ := range []btf.Type{mapSpec.Key, mapSpec.Value} {
		if typ == nil {
			continue
		}
		if _, err := builder.Add(typ); err != nil {
			return nil, nil, internal.WrapError(fmt.Sprintf("add map BTF type %s", typ.TypeName()), err)
		}
	}

	for _, entry := range []string{"SetAndReplace", "Clear"} {
		program := programs[entry]
		if program == nil {
			return nil, nil, internal.FormatError("package ELF has no %s program", entry)
		}
		for instructionIndex := range program.Instructions {
			function := btf.FuncMetadata(&program.Instructions[instructionIndex])
			if function == nil {
				continue
			}
			if _, err := builder.Add(function); err != nil {
				return nil, nil, internal.WrapError(fmt.Sprintf("add %s BTF function %s", entry, function.Name), err)
			}
		}
	}

	types, err := builder.Spec()
	if err != nil {
		return nil, nil, internal.WrapError("parse compact BTF", err)
	}
	return &builder, types, nil
}

func verifyKernelKptrMapBTF(t *testing.T, mapObject *ebpf.Map, mapSpec *ebpf.MapSpec, localTypes *btf.Spec) {
	t.Helper()
	handle, err := mapObject.Handle()
	if err != nil {
		t.Fatalf("Roots map has no BTF handle: %v", err)
	}
	defer handle.Close()

	kernelTypes, err := handle.Spec(nil)
	if err != nil {
		t.Fatalf("read Roots map BTF: %v", err)
	}
	valueTypeID, err := sharedLocalTypeID(localTypes, mapSpec.Value)
	if err != nil {
		t.Fatalf("resolve Roots map value type ID: %v", err)
	}
	valueType, err := kernelTypes.TypeByID(valueTypeID)
	if err != nil {
		t.Fatalf("read Roots map value type ID %d: %v", valueTypeID, err)
	}
	value, ok := btf.UnderlyingType(valueType).(*btf.Struct)
	if !ok {
		t.Fatalf("Roots map value BTF = %T, want struct", valueType)
	}
	for _, member := range value.Members {
		if member.Name != "next" {
			continue
		}
		pointer, ok := member.Type.(*btf.Pointer)
		if !ok {
			t.Fatalf("Roots.next BTF = %v, want pointer", member.Type)
		}
		tag, ok := pointer.Target.(*btf.TypeTag)
		if !ok || tag.Value != "kptr" {
			t.Fatalf("Roots.next target BTF = %v, want kptr type tag", pointer.Target)
		}
		return
	}
	t.Fatal("Roots map value BTF has no next field")
}

func createKernelMapWithBTF(spec *ebpf.MapSpec, types *btf.Spec, sharedBTF *btf.Handle) (*ebpf.Map, error) {
	keyTypeID, err := sharedLocalTypeID(types, spec.Key)
	if err != nil {
		return nil, internal.WrapError("map key BTF type ID", err)
	}
	valueTypeID, err := sharedLocalTypeID(types, spec.Value)
	if err != nil {
		return nil, internal.WrapError("map value BTF type ID", err)
	}

	attr := bpfMapCreateAttr{
		MapType:        uint32(spec.Type),
		KeySize:        spec.KeySize,
		ValueSize:      spec.ValueSize,
		MaxEntries:     spec.MaxEntries,
		MapFlags:       spec.Flags,
		NumaNode:       spec.NumaNode,
		MapName:        kernelObjectName(spec.Name),
		BtfFd:          uint32(sharedBTF.FD()),
		BtfKeyTypeID:   uint32(keyTypeID),
		BtfValueTypeID: uint32(valueTypeID),
		MapExtra:       spec.MapExtra,
	}
	fd, err := bpfSyscall(unix.BPF_MAP_CREATE, unsafe.Pointer(&attr), unsafe.Sizeof(attr))
	runtime.KeepAlive(sharedBTF)
	if err != nil {
		return nil, internal.WrapError("BPF_MAP_CREATE", err)
	}

	mapObject, err := ebpf.NewMapFromFD(fd)
	if err != nil {
		unix.Close(fd)
		return nil, internal.WrapError("wrap map fd", err)
	}
	return mapObject, nil
}

func createKernelProgramWithBTF(
	spec *ebpf.ProgramSpec,
	localTypes *btf.Spec,
	kernelTypes *btf.Spec,
	sharedBTF *btf.Handle,
	mapObject *ebpf.Map,
	mapSpec *ebpf.MapSpec,
) (*ebpf.Program, error) {
	if spec.Type != ebpf.Syscall || spec.Flags&uint32(unix.BPF_F_SLEEPABLE) == 0 {
		return nil, internal.FormatError("program %s is %s with flags %#x, want a sleepable syscall program", spec.Name, spec.Type, spec.Flags)
	}

	instructions := make(asm.Instructions, len(spec.Instructions))
	copy(instructions, spec.Instructions)
	if err := instructions.AssociateMap("Roots", mapObject); err != nil {
		return nil, internal.WrapError("associate Roots map", err)
	}
	if err := resolveKernelKfuncIDs(instructions, kernelTypes); err != nil {
		return nil, err
	}
	if err := patchKptrObjectTypeIDs(instructions, localTypes, mapSpec); err != nil {
		return nil, err
	}

	funcInfo, err := marshalKernelFuncInfo(instructions, localTypes)
	if err != nil {
		return nil, err
	}
	var bytecode bytes.Buffer
	byteOrder := spec.ByteOrder
	if byteOrder == nil {
		byteOrder = nativeByteOrder()
	}
	if err := instructions.Marshal(&bytecode, byteOrder); err != nil {
		return nil, internal.WrapError("marshal program instructions", err)
	}
	license := append([]byte(spec.License), 0)
	verifierLog := make([]byte, 1<<20)
	attr := bpfProgLoadAttr{
		ProgType:           uint32(spec.Type),
		InsnCnt:            uint32(bytecode.Len() / asm.InstructionSize),
		Insns:              pointerValue(bytecode.Bytes()),
		License:            pointerValue(license),
		LogLevel:           1,
		LogSize:            uint32(len(verifierLog)),
		LogBuf:             pointerValue(verifierLog),
		KernVersion:        spec.KernelVersion,
		ProgFlags:          spec.Flags,
		ProgName:           kernelObjectName(spec.Name),
		ProgIfindex:        spec.Ifindex,
		ExpectedAttachType: uint32(spec.AttachType),
		ProgBtfFd:          uint32(sharedBTF.FD()),
		FuncInfoRecSize:    btf.FuncInfoSize,
		FuncInfo:           pointerValue(funcInfo),
		FuncInfoCnt:        uint32(len(funcInfo)) / btf.FuncInfoSize,
	}
	fd, err := bpfSyscall(unix.BPF_PROG_LOAD, unsafe.Pointer(&attr), unsafe.Sizeof(attr))
	runtime.KeepAlive(bytecode)
	runtime.KeepAlive(license)
	runtime.KeepAlive(verifierLog)
	runtime.KeepAlive(funcInfo)
	runtime.KeepAlive(sharedBTF)
	if err != nil {
		return nil, &sharedBTFProgramLoadError{err: err, log: strings.TrimRight(string(verifierLog), "\x00")}
	}

	program, err := ebpf.NewProgramFromFD(fd)
	if err != nil {
		unix.Close(fd)
		return nil, internal.WrapError("wrap program fd", err)
	}
	return program, nil
}

func (err *sharedBTFProgramLoadError) Error() string {
	return fmt.Sprintf("BPF_PROG_LOAD: %v", err.err)
}

func (err *sharedBTFProgramLoadError) Unwrap() error {
	return err.err
}

func nativeByteOrder() binary.ByteOrder {
	var value [2]byte
	binary.NativeEndian.PutUint16(value[:], 1)
	if value[0] == 1 {
		return binary.LittleEndian
	}
	return binary.BigEndian
}

func patchKptrObjectTypeIDs(instructions asm.Instructions, types *btf.Spec, mapSpec *ebpf.MapSpec) error {
	target, err := kptrMapTargetType(mapSpec)
	if err != nil {
		return err
	}
	targetID, err := sharedLocalTypeID(types, target)
	if err != nil {
		return internal.WrapError("resolve compact BTF ID for kptr target", err)
	}

	var patched int
	for callIndex := range instructions {
		if !instructions[callIndex].IsKfuncCall() || instructions[callIndex].Reference() != "bpf_obj_new_impl" {
			continue
		}
		first := max(0, callIndex-3)
		for argumentIndex := callIndex - 1; argumentIndex >= first; argumentIndex-- {
			argument := &instructions[argumentIndex]
			if argument.OpCode.IsDWordLoad() && argument.Dst == asm.R1 {
				argument.Constant = int64(targetID)
				patched++
				break
			}
		}
	}
	if patched == 0 && containsKfuncCall(instructions, "bpf_obj_new_impl") {
		return errors.New("bpf_obj_new_impl has no local type ID argument to relocate")
	}
	return nil
}

func sharedLocalTypeID(types *btf.Spec, typ btf.Type) (btf.TypeID, error) {
	if typ == nil {
		return 0, errors.New("cannot resolve a nil local BTF type")
	}

	resolved := typ
	if err := types.TypeByName(typ.TypeName(), &resolved); err != nil {
		return 0, internal.WrapError(fmt.Sprintf("resolve %s in shared BTF", typ.TypeName()), err)
	}
	return types.TypeID(resolved)
}

func containsKfuncCall(instructions asm.Instructions, name string) bool {
	for index := range instructions {
		if instructions[index].IsKfuncCall() && instructions[index].Reference() == name {
			return true
		}
	}
	return false
}

func kptrMapTargetType(mapSpec *ebpf.MapSpec) (btf.Type, error) {
	value, ok := btf.UnderlyingType(mapSpec.Value).(*btf.Struct)
	if !ok {
		return nil, internal.FormatError("map %s BTF value is %T, want struct", mapSpec.Name, mapSpec.Value)
	}
	for _, member := range value.Members {
		if member.Name != "next" {
			continue
		}
		pointer, ok := member.Type.(*btf.Pointer)
		if !ok {
			return nil, internal.FormatError("map %s field next is %T, want pointer", mapSpec.Name, member.Type)
		}
		tag, ok := pointer.Target.(*btf.TypeTag)
		if !ok || tag.Value != "kptr" {
			return nil, internal.FormatError("map %s field next target is %v, want kptr type tag", mapSpec.Name, pointer.Target)
		}
		return tag.Type, nil
	}
	return nil, internal.FormatError("map %s has no next kptr field", mapSpec.Name)
}

func resolveKernelKfuncIDs(instructions asm.Instructions, kernelTypes *btf.Spec) error {
	for index := range instructions {
		instruction := &instructions[index]
		if !instruction.IsKfuncCall() {
			continue
		}
		name := instruction.Reference()
		if name == "" {
			return internal.FormatError("kfunc call at instruction %d has no relocation name", index)
		}
		var function *btf.Func
		if err := kernelTypes.TypeByName(name, &function); err != nil {
			return internal.WrapError(fmt.Sprintf("resolve kernel kfunc %s", name), err)
		}
		functionID, err := kernelTypes.TypeID(function)
		if err != nil {
			return internal.WrapError(fmt.Sprintf("resolve kernel kfunc %s type ID", name), err)
		}
		instruction.Constant = int64(functionID)
	}
	return nil
}

func marshalKernelFuncInfo(instructions asm.Instructions, types *btf.Spec) ([]byte, error) {
	var records bytes.Buffer
	iterator := instructions.Iterate()
	for iterator.Next() {
		function := btf.FuncMetadata(iterator.Ins)
		if function == nil {
			continue
		}
		if iterator.Offset > asm.RawInstructionOffset(^uint32(0)) {
			return nil, internal.FormatError("function %s offset %d exceeds BPF func_info limit", function.Name, iterator.Offset)
		}
		functionID, err := sharedLocalTypeID(types, function)
		if err != nil {
			return nil, internal.WrapError(fmt.Sprintf("resolve local BTF type ID for %s", function.Name), err)
		}
		var record [8]byte
		binary.NativeEndian.PutUint32(record[0:4], uint32(iterator.Offset))
		binary.NativeEndian.PutUint32(record[4:8], uint32(functionID))
		records.Write(record[:])
	}
	if records.Len() == 0 {
		return nil, errors.New("program ELF has no BTF function metadata")
	}
	return records.Bytes(), nil
}

func kernelObjectName(name string) [16]byte {
	var result [16]byte
	for index, char := range []byte(name) {
		if index == len(result)-1 {
			break
		}
		result[index] = char
	}
	return result
}

func pointerValue(value []byte) uint64 {
	if len(value) == 0 {
		return 0
	}
	return uint64(uintptr(unsafe.Pointer(&value[0])))
}

func bpfSyscall(command uintptr, attr unsafe.Pointer, size uintptr) (int, error) {
	fd, _, errno := unix.Syscall(unix.SYS_BPF, command, uintptr(attr), size)
	if errno != 0 {
		return -1, errno
	}
	return int(fd), nil
}

type sharedBTFProgramLoadError struct {
	err error
	log string
}

type bpfMapCreateAttr struct {
	MapType        uint32
	KeySize        uint32
	ValueSize      uint32
	MaxEntries     uint32
	MapFlags       uint32
	InnerMapFD     uint32
	NumaNode       uint32
	MapName        [16]byte
	MapIfindex     uint32
	BtfFd          uint32
	BtfKeyTypeID   uint32
	BtfValueTypeID uint32
	_              [4]byte
	MapExtra       uint64
	ValueTypeBtfFD int32
	MapTokenFD     int32
	ExclProgHash   uint64
	ExclProgHashSz uint32
	_              [4]byte
}

type bpfProgLoadAttr struct {
	ProgType           uint32
	InsnCnt            uint32
	Insns              uint64
	License            uint64
	LogLevel           uint32
	LogSize            uint32
	LogBuf             uint64
	KernVersion        uint32
	ProgFlags          uint32
	ProgName           [16]byte
	ProgIfindex        uint32
	ExpectedAttachType uint32
	ProgBtfFd          uint32
	FuncInfoRecSize    uint32
	FuncInfo           uint64
	FuncInfoCnt        uint32
	LineInfoRecSize    uint32
	LineInfo           uint64
	LineInfoCnt        uint32
	AttachBtfID        uint32
	AttachBtfObjFD     uint32
	CoreReloCnt        uint32
	FDArray            uint64
	CoreRelos          uint64
	CoreReloRecSize    uint32
	LogTrueSize        uint32
	ProgTokenFD        int32
	FDArrayCnt         uint32
	Signature          uint64
	SignatureSize      uint32
	KeyringID          int32
}

func readCOREArtifact(t *testing.T) []byte {
	t.Helper()
	const entry = "CoreTaskPortability"
	dir := os.Getenv("RURAQ_ARTIFACT_DIR")
	if dir == "" {
		object, err := kernelTestObject(t, kernelProgramArtifact{
			source: "internal/testdata/objects.go",
			entry:  entry,
			kind:   ebpf.TracePoint,
		}, &internal.Options{License: "GPL", EnableCORE: true})
		if err != nil {
			t.Fatal(err)
		}
		return object
	}

	object, err := os.ReadFile(filepath.Join(dir, "core.o"))
	if err != nil {
		t.Fatalf("read shared CO-RE artifact: %v", err)
	}
	testenv.RecordKernelObject(t, object, entry)
	return object
}

func TestBTFCOREPortability(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectCORE)
	testenv.RequireKernel(t)

	object := readCOREArtifact(t)
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse shared CO-RE object: %v", err)
	}
	testenv.RecordCollection(t, spec)
	if _, ok := spec.Programs["CoreTaskPortability"]; !ok {
		t.Fatalf("shared CO-RE object has no CoreTaskPortability program; programs: %v", internal.MapKeys(spec.Programs))
	}
	if _, ok := spec.Maps["CoreTaskIDs"]; !ok {
		t.Fatalf("shared CO-RE object has no CoreTaskIDs map; maps: %v", internal.MapKeys(spec.Maps))
	}
	if _, ok := spec.Maps["CoreTaskIP"]; !ok {
		t.Fatalf("shared CO-RE object has no CoreTaskIP map; maps: %v", internal.MapKeys(spec.Maps))
	}
	collection, err := ebpf.NewCollection(spec)
	testenv.RecordVerifierOutcome(t, err)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel CO-RE program loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load shared CO-RE object and apply target BTF relocations: %v", err)
	}
	defer collection.Close()

	attachment, err := link.Tracepoint("syscalls", "sys_enter_getpid", collection.Programs["CoreTaskPortability"], nil)
	if testenv.PermissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
		t.Fatalf("CO-RE tracepoint attachment is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("attach CO-RE program to sys_enter_getpid: %v", err)
	}
	defer attachment.Close()

	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	wantPID := uint32(unix.Gettid())
	wantTGID := uint32(os.Getpid())
	if err := collection.Maps["CoreTaskIDs"].Update(uint32(0), wantPID, ebpf.UpdateAny); err != nil {
		t.Fatalf("seed expected current thread ID: %v", err)
	}
	gotTGID, _, errno := unix.RawSyscall(unix.SYS_GETPID, 0, 0, 0)
	if errno != 0 {
		t.Fatalf("trigger sys_enter_getpid: %v", errno)
	}
	if uint32(gotTGID) != wantTGID {
		t.Fatalf("getpid syscall returned %d, want process ID %d", gotTGID, wantTGID)
	}

	var gotPID, gotTGIDFromMap uint32
	if err := collection.Maps["CoreTaskIDs"].Lookup(uint32(1), &gotPID); err != nil {
		t.Fatalf("read relocated task_struct.pid result: %v", err)
	}
	if err := collection.Maps["CoreTaskIDs"].Lookup(uint32(2), &gotTGIDFromMap); err != nil {
		t.Fatalf("read relocated task_struct.tgid result: %v", err)
	}
	if gotPID != wantPID {
		t.Errorf("CO-RE task_struct.pid = %d, want current thread ID %d", gotPID, wantPID)
	}
	if gotTGIDFromMap != wantTGID {
		t.Errorf("CO-RE task_struct.tgid = %d, want process ID %d", gotTGIDFromMap, wantTGID)
	}
	var instructionPointer uint64
	if err := collection.Maps["CoreTaskIP"].Lookup(uint32(0), &instructionPointer); err != nil {
		t.Fatalf("read relocated pt_regs.ip result: %v", err)
	}
	// The syscall instruction is in Go's raw syscall assembly, not in the
	// calling Go function. Resolve the reported PC using native runtime metadata.
	frame := runtime.FuncForPC(uintptr(instructionPointer))
	if frame == nil || !strings.Contains(frame.Name(), "Syscall6") {
		t.Errorf("CO-RE pt_regs.ip = %#x (%v), want an instruction in Go's Syscall6 stub", instructionPointer, frame)
	}
}

func TestBTFStructOpsRegistration(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramStructOps)
	testenv.RequireKernel(t)
	const module = "bpf_testmod"
	reference, err := btf.LoadKernelModuleSpec(module)
	if errors.Is(err, os.ErrNotExist) {
		if output, loadErr := exec.Command("modprobe", module).CombinedOutput(); loadErr != nil {
			if strings.Contains(string(output), "Module bpf_testmod not found") {
				testenv.SkipUnavailable(t, "kernel selftest module unavailable: %s", output)
			}
			t.Fatalf("load kernel selftest module: %v: %s", loadErr, output)
		}
		t.Cleanup(func() {
			// Linux releases BPF struct_ops module references asynchronously
			// after an RCU grace period following collection.Close().
			deadline := time.Now().Add(5 * time.Second)
			for {
				output, err := exec.Command("modprobe", "-r", module).CombinedOutput()
				if err == nil || strings.Contains(string(output), "not currently loaded") || strings.Contains(string(output), "not found") {
					return
				}
				if !strings.Contains(string(output), "is in use") || time.Now().After(deadline) {
					t.Errorf("unload kernel selftest module %q: %v: %s", module, err, output)
					return
				}
				time.Sleep(50 * time.Millisecond)
			}
		})
		reference, err = btf.LoadKernelModuleSpec(module)
	}
	if err != nil {
		t.Fatalf("resolve target module BTF: %v", err)
	}
	var operations *btf.Struct
	if err := reference.TypeByName("bpf_testmod_ops", &operations); errors.Is(err, btf.ErrNotFound) {
		testenv.SkipUnsupported(t, "bpf_testmod_ops", "kernel selftest module has no bpf_testmod_ops BTF: %v", err)
	} else if err != nil {
		t.Fatal(err)
	}

	artifact := kernelProgramArtifact{source: "internal/testdata/tracing.go", entry: "StructOpsRegister", kind: ebpf.StructOps}
	options := &internal.Options{License: "GPL", KernelBTF: reference}
	object, err := internal.CompileTestObject(testenv.KernelCompilePath(artifact.source), artifact.entry, artifact.kind, options)
	if err != nil {
		t.Fatal(err)
	}
	res, err := internal.VerifyObject(object, artifact.entry, nil)
	if err != nil {
		t.Fatalf("verify module-backed struct_ops object: %v", err)
	}
	if res.Mode != "kernel" {
		t.Fatalf("VerifyObject mode = %q, want kernel", res.Mode)
	}
	collection, err := loadKernelTestCollection(t, artifact, options, ebpf.ProgramOptions{})
	if err != nil {
		t.Fatalf("load struct_ops collection: %v", err)
	}
	// This test module's older verifier ops do not expose map helpers.
	// Exercise the callback with the same compiler-backed global state on
	// every kernel and locate that state in the data map by its initial value.
	state := collection.Maps[".data"]
	if state == nil {
		t.Fatal("struct_ops ELF has no initialized global data map")
	}
	data, err := state.LookupBytes(uint32(0))
	if err != nil {
		t.Fatal(err)
	}
	marker := binary.NativeEndian.AppendUint32(nil, 0x6b736f70)
	offset := bytes.Index(data, marker)
	if offset < 0 || offset != bytes.LastIndex(data, marker) || offset+8 > len(data) {
		t.Fatalf("cannot locate the callback's initial state in data map: %x", data)
	}
	if initial := binary.NativeEndian.Uint32(data[offset+4:]); initial != 0 {
		t.Fatalf("initial callback result = %d, want zero", initial)
	}
	for _, input := range []uint32{4, 27} {
		binary.NativeEndian.PutUint32(data[offset:], input)
		binary.NativeEndian.PutUint32(data[offset+4:], 0)
		if err := state.Put(uint32(0), data); err != nil {
			t.Fatal(err)
		}
		attachment, err := link.AttachStructOps(link.StructOpsOptions{Map: collection.Maps[internal.StructOpsMapName]})
		if err != nil {
			t.Fatal(err)
		}
		current, readErr := state.LookupBytes(uint32(0))
		if err := attachment.Close(); err != nil {
			t.Fatal(err)
		}
		if readErr != nil {
			t.Fatal(readErr)
		}
		if want := input*3 + 7; len(current) != len(data) || binary.NativeEndian.Uint32(current[offset:]) != input ||
			binary.NativeEndian.Uint32(current[offset+4:]) != want {
			t.Fatalf("registering struct_ops with input %d produced data %x, want input %d and result %d at offset %d", input, current, input, want, offset)
		}
	}
}

const channelLockProfileResultMap = "lprof_result"

func profileChannelLockAcquisition(t *testing.T) {
	t.Helper()
	if os.Getenv(testenv.KernelVMProfilesEnv) != "1" {
		return
	}
	requireKernelChannelLockSupport(t)

	object, err := internal.CompileTestObject("testdata/channels.go", "ChannelRoundTrip", ebpf.XDP, &internal.Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile resilient-lock profile fixture: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse resilient-lock profile fixture: %v", err)
	}
	var channelMapName string
	for name, mapSpec := range spec.Maps {
		if mapSpec.Type == ebpf.Array && len(name) >= 4 && name[:4] == "obc_" {
			if channelMapName != "" {
				t.Fatalf("lock profile fixture has multiple channel maps: %q and %q", channelMapName, name)
			}
			channelMapName = name
		}
	}
	if channelMapName == "" {
		t.Fatalf("lock profile fixture has no generated channel map: %v", internal.MapsNames(spec.Maps))
	}

	const keyOffset = int16(-4)
	const flagsOffset = int16(-8)
	lockPointer := func() asm.Instructions {
		return asm.Instructions{
			asm.Mov.Reg(asm.R1, asm.R6),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(flagsOffset)),
		}
	}
	instructions := asm.Instructions{
		asm.StoreImm(asm.R10, keyOffset, 0, asm.Word),
		asm.LoadMapPtr(asm.R1, 0).WithReference(channelMapName),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(keyOffset)),
		asm.FnMapLookupElem.Call(),
		asm.JEq.Imm(asm.R0, 0, "lock_profile_drop"),
		asm.Mov.Reg(asm.R6, asm.R0),
		asm.FnKtimeGetNs.Call(),
		asm.Mov.Reg(asm.R7, asm.R0),
	}
	instructions = append(instructions, lockPointer()...)
	instructions = append(instructions,
		internal.KfuncCall(bpfResLockKfunc),
		asm.JNE.Imm(asm.R0, 0, "lock_profile_drop"),
	)
	instructions = append(instructions, lockPointer()...)
	instructions = append(instructions,
		internal.KfuncCall(bpfResUnlockKfunc),
		asm.FnKtimeGetNs.Call(),
		asm.Sub.Reg(asm.R0, asm.R7),
		asm.Mov.Reg(asm.R8, asm.R0),
		asm.StoreImm(asm.R10, keyOffset, 0, asm.Word),
		asm.LoadMapPtr(asm.R1, 0).WithReference(channelLockProfileResultMap),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(keyOffset)),
		asm.FnMapLookupElem.Call(),
		asm.JEq.Imm(asm.R0, 0, "lock_profile_drop"),
		asm.StoreMem(asm.R0, 0, asm.R8, asm.DWord),
		asm.Mov.Imm(asm.R0, testenv.XDPPass),
		asm.Return(),
		asm.Mov.Imm(asm.R0, testenv.XDPDrop).WithSymbol("lock_profile_drop"),
		asm.Return(),
	)

	profileSpec := spec.Copy()
	profileSpec.Programs = map[string]*ebpf.ProgramSpec{
		"LockAcquireReleaseProfile": {
			Name:         "lock_profile",
			Type:         ebpf.XDP,
			SectionName:  "xdp",
			License:      "GPL",
			Instructions: instructions,
		},
	}
	profileSpec.Maps[channelLockProfileResultMap] = &ebpf.MapSpec{
		Name:       channelLockProfileResultMap,
		Type:       ebpf.Array,
		KeySize:    4,
		ValueSize:  8,
		MaxEntries: 1,
	}
	if err := internal.ResolveAsyncKfuncCalls(profileSpec.Programs["LockAcquireReleaseProfile"]); err != nil {
		t.Fatalf("resolve resilient channel lock kfuncs: %v", err)
	}
	collection, err := ebpf.NewCollection(profileSpec)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("load resilient-lock timing probe: %v", err)
	}
	if err != nil {
		t.Fatalf("load resilient-lock timing probe: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)
	program := collection.Programs["LockAcquireReleaseProfile"]
	const samples = 256
	latencies := make([]time.Duration, 0, samples)
	for range samples {
		packet := testenv.XDPPacketWords(0)
		output := make([]byte, len(packet))
		action, err := program.Run(&ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil || action != testenv.XDPPass {
			t.Fatalf("run resilient-lock timing probe action/error = %d/%v", action, err)
		}
		var elapsed uint64
		if err := collection.Maps[channelLockProfileResultMap].Lookup(uint32(0), &elapsed); err != nil {
			t.Fatalf("read resilient-lock timing sample: %v", err)
		}
		latencies = append(latencies, time.Duration(elapsed))
	}
	sort.Slice(latencies, func(i, j int) bool { return latencies[i] < latencies[j] })
	t.Logf("profile phase=resilient-lock-acquire-release samples=%d p50=%s p95=%s p99=%s scope=%q",
		len(latencies), latencyQuantile(latencies, 50), latencyQuantile(latencies, 95), latencyQuantile(latencies, 99),
		"bpf_ktime_get_ns around bpf_res_spin_lock_irqsave plus immediate bpf_res_spin_unlock_irqrestore; no critical-section work; excludes BPF_PROG_TEST_RUN overhead")
}

func latencyQuantile(sorted []time.Duration, percentile int) time.Duration {
	if len(sorted) == 0 {
		return 0
	}
	index := (len(sorted)*percentile+99)/100 - 1
	return sorted[index]
}

const (
	persistentChannelReferenceOK uint32 = iota
	persistentChannelReferenceFull
	persistentChannelReferenceEmpty
)

type persistentChannelTryOperation struct {
	entry string
	input uint32
}

type persistentChannelTryResult struct {
	value  uint32
	status uint32
}

func persistentChannelTryReference() []persistentChannelTryResult {
	queue := make(chan uint32, 2)
	operations := []persistentChannelTryOperation{
		{entry: "PersistentChannelReceive", input: 99},
		{entry: "PersistentChannelSend", input: 11},
		{entry: "PersistentChannelSend", input: 22},
		{entry: "PersistentChannelSend", input: 33},
		{entry: "PersistentChannelReceive", input: 77},
		{entry: "PersistentChannelSend", input: 44},
		{entry: "PersistentChannelReceive", input: 88},
		{entry: "PersistentChannelReceive", input: 66},
		{entry: "PersistentChannelReceive", input: 77},
	}
	results := make([]persistentChannelTryResult, 0, len(operations))
	for _, operation := range operations {
		if operation.entry == "PersistentChannelSend" {
			status := persistentChannelReferenceFull
			select {
			case queue <- operation.input:
				status = persistentChannelReferenceOK
			default:
			}
			results = append(results, persistentChannelTryResult{value: operation.input, status: status})
			continue
		}

		value := operation.input
		status := persistentChannelReferenceEmpty
		select {
		case value = <-queue:
			status = persistentChannelReferenceOK
		default:
		}
		results = append(results, persistentChannelTryResult{value: value, status: status})
	}
	return results
}

func TestChannelsPersistentTry(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectChannels)
	t.Parallel()
	testenv.RequireKernel(t)

	moduleRoot := internal.MaterializeModule(t, "channel_api_package")
	packageDir := filepath.Join(moduleRoot, "app", "kernel")
	options := &internal.Options{License: "GPL"}
	objects, err := internal.CompilePackageELFs(packageDir, nil, "", options)
	if err != nil {
		t.Fatalf("compile persistent channel package ELF: %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	recordKernelPackageELF(t, "channel_api_package", objects[0])
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("read persistent channel package ELF: %v", err)
	}
	if len(spec.Programs) != 2 || len(spec.Maps) != 1 || spec.Maps["PersistentWork"] == nil || spec.Maps["PersistentWork"].Type != ebpf.Queue {
		t.Fatalf("package ELF has %d programs and maps %v, want two entries sharing one BPF_MAP_TYPE_QUEUE", len(spec.Programs), internal.MapsNames(spec.Maps))
	}
	queueMap := "PersistentWork"
	for _, entry := range []string{"PersistentChannelSend", "PersistentChannelReceive"} {
		program := spec.Programs[entry]
		if program == nil || program.Type != ebpf.XDP || program.SectionName != "xdp" {
			t.Fatalf("program %q = %#v, want an independent XDP entry", entry, program)
		}
		foundQueue := false
		for _, instruction := range program.Instructions {
			foundQueue = foundQueue || instruction.IsLoadFromMap() && instruction.Reference() == queueMap
		}
		if !foundQueue {
			t.Errorf("entry %q does not reference the package's shared queue map %q", entry, queueMap)
		}
	}

	collection, err := ebpf.NewCollection(spec)
	testenv.RecordVerifierOutcome(t, err)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load persistent channel package ELF: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)

	want := persistentChannelTryReference()
	expectedValues := []uint32{99, 11, 22, 33, 11, 44, 22, 44, 77}
	expectedStatuses := []uint32{
		persistentChannelReferenceEmpty,
		persistentChannelReferenceOK,
		persistentChannelReferenceOK,
		persistentChannelReferenceFull,
		persistentChannelReferenceOK,
		persistentChannelReferenceOK,
		persistentChannelReferenceOK,
		persistentChannelReferenceOK,
		persistentChannelReferenceEmpty,
	}
	for index, operation := range []persistentChannelTryOperation{
		{entry: "PersistentChannelReceive", input: 99},
		{entry: "PersistentChannelSend", input: 11},
		{entry: "PersistentChannelSend", input: 22},
		{entry: "PersistentChannelSend", input: 33},
		{entry: "PersistentChannelReceive", input: 77},
		{entry: "PersistentChannelSend", input: 44},
		{entry: "PersistentChannelReceive", input: 88},
		{entry: "PersistentChannelReceive", input: 66},
		{entry: "PersistentChannelReceive", input: 77},
	} {
		packet := testenv.XDPPacketWords(operation.input, 0)
		output := make([]byte, len(packet))
		program := collection.Programs[operation.entry]
		action, err := testenv.ProgramRun(t, program, &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil || action != testenv.XDPPass {
			t.Fatalf("operation %d (%s, input %d) action/error = %d/%v, want XDP_PASS/nil", index, operation.entry, operation.input, action, err)
		}
		got := persistentChannelTryResult{
			value:  binary.NativeEndian.Uint32(output[:4]),
			status: binary.NativeEndian.Uint32(output[4:8]),
		}
		if got != want[index] {
			t.Errorf("operation %d (%s, input %d) result = %+v, want native Go result %+v", index, operation.entry, operation.input, got, want[index])
		}
		if got.value != expectedValues[index] || got.status != expectedStatuses[index] {
			t.Errorf("operation %d result = [%d %d], want [%d %d]", index, got.value, got.status, expectedValues[index], expectedStatuses[index])
		}
	}
}

func nativeLocalChannelDirectFIFO() [5]uint32 {
	queue := make(chan uint32, 2)
	queue <- 11
	queue <- 22
	first := <-queue
	queue <- 33
	second := <-queue
	third := <-queue
	return [5]uint32{first, second, third, uint32(len(queue)), uint32(cap(queue))}
}

func nativeLocalChannelDirectAggregate() [6]uint32 {
	queue := make(chan internal.LocalChannelOracleRecord, 1)
	source := internal.LocalChannelOracleRecord{Kind: 7, Sequence: 0x12345678, Pair: [2]uint16{12, 34}}
	queue <- source
	source = internal.LocalChannelOracleRecord{Kind: 99}
	_ = source
	received := <-queue
	return [6]uint32{
		uint32(received.Kind), received.Sequence, uint32(received.Pair[0]), uint32(received.Pair[1]),
		uint32(len(queue)), uint32(cap(queue)),
	}
}

func nativeLocalChannelDirectClosedDrain() [5]uint32 {
	queue := make(chan uint32, 1)
	queue <- 42
	close(queue)
	first, firstOK := <-queue
	second, secondOK := <-queue
	return [5]uint32{
		first, internal.BoolToUint32(firstOK), second, internal.BoolToUint32(secondOK), uint32(len(queue)),
	}
}

func requireKernelChannelLockSupport(t *testing.T) {
	t.Helper()
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatalf("load kernel BTF for resilient channel-lock resolution: %v", err)
	}
	var lock *btf.Struct
	if err := kernelTypes.TypeByName(bpfResSpinLockTypeName, &lock); err != nil {
		if errors.Is(err, btf.ErrNotFound) {
			testenv.SkipUnsupported(t, "channel-lock", "kernel does not expose %s: %v", bpfResSpinLockTypeName, err)
		}
		t.Fatalf("look up resilient channel lock type: %v", err)
	}
	for _, name := range []string{bpfResLockKfunc, bpfResUnlockKfunc} {
		var function *btf.Func
		if err := kernelTypes.TypeByName(name, &function); err != nil {
			if errors.Is(err, btf.ErrNotFound) {
				testenv.SkipUnsupported(t, "channel-lock", "kernel does not expose resilient channel-lock kfunc %s: %v", name, err)
			}
			t.Fatalf("look up resilient channel-lock kfunc %s: %v", name, err)
		}
	}
}

func TestChannelsBuffered(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectChannels)
	t.Parallel()
	testenv.RequireKernel(t)

	tests := []struct {
		entry      string
		name       string
		input      []uint32
		wantAction uint32
		wantWords  []uint32
	}{
		{entry: "ChannelRoundTrip", input: []uint32{0, 0x89abcdef}, wantAction: testenv.XDPPass, wantWords: []uint32{0x89abcdef, 0x89abcdef}},
		{entry: "ChannelSelectDefaultWhenFull", name: "SelectDefaultWhenFull", wantAction: testenv.XDPPass, wantWords: []uint32{3, 2}},
		{entry: "ChannelSelectDefaultWhenEmpty", name: "SelectDefaultWhenEmpty", wantAction: testenv.XDPPass, wantWords: []uint32{99}},
		{entry: "ChannelLengthCapacity", wantAction: testenv.XDPPass, wantWords: []uint32{0, 3, 1, 0}},
		{entry: "ChannelAliasIdentity", wantAction: testenv.XDPPass, wantWords: []uint32{41}},
		{entry: "ChannelLocalAliasIdentity", wantAction: testenv.XDPPass, wantWords: []uint32{43}},
		{entry: "ChannelCallsiteIdentity", wantAction: testenv.XDPPass, wantWords: []uint32{47}},
		{entry: "ChannelIndependentStorage", wantAction: testenv.XDPPass, wantWords: []uint32{11, 22}},
		{entry: "PersistentChannelFIFO", wantAction: testenv.XDPPass, wantWords: []uint32{11, 22, 33}},
		{entry: "ChannelPaddedSnapshot", wantAction: testenv.XDPPass, wantWords: []uint32{7, 0x12345678}},
		{entry: "ChannelNestedArraySnapshot", wantAction: testenv.XDPPass, wantWords: []uint32{0x77880003, 0x99aa0004}},
		{entry: "ChannelNilLengthCapacity", wantAction: testenv.XDPPass, wantWords: []uint32{0, 0}},
		{entry: "ChannelSendOperandEvaluationOrder", wantAction: testenv.XDPPass},
		{entry: "ChannelReceiveLHSSelected", wantAction: testenv.XDPPass, wantWords: []uint32{77, 5}},
		{entry: "ChannelReceiveLHSDefault", wantAction: testenv.XDPPass, wantWords: []uint32{0, 0}},
	}
	for _, test := range tests {
		name := test.name
		if name == "" {
			name = test.entry
		}
		t.Run(name, func(t *testing.T) {
			if test.entry != "ChannelNilLengthCapacity" {
				requireKernelChannelLockSupport(t)
			}
			collection, err := kernelTestCollection(t, "internal/testdata/channels.go", test.entry, ebpf.XDP)
			if testenv.PermissionUnavailable(err) {
				t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
			}
			if err != nil {
				t.Fatalf("load channel collection: %v", err)
			}
			packet := testenv.XDPPacketWords(test.input...)
			if outputSize := len(test.wantWords) * 4; len(packet) < outputSize {
				packet = append(packet, make([]byte, outputSize-len(packet))...)
			}
			output := make([]byte, len(packet))
			action, err := testenv.ProgramRun(t, collection.Programs[test.entry], &ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil {
				t.Fatalf("run channel entry: %v", err)
			}
			wantOutput := bytes.Clone(packet)
			for index, word := range test.wantWords {
				binary.NativeEndian.PutUint32(wantOutput[index*4:], word)
			}
			if action != test.wantAction || !bytes.Equal(output, wantOutput) {
				t.Fatalf("XDP action/output = %d/%x, want %d/%x", action, output, test.wantAction, wantOutput)
			}
			if test.entry == "ChannelSendOperandEvaluationOrder" || test.entry == "ChannelReceiveLHSSelected" || test.entry == "ChannelReceiveLHSDefault" {
				var sequence uint32
				if err := collection.Maps["ChanEffects"].Lookup(uint32(0), &sequence); err != nil {
					t.Fatalf("read channel operand evaluation sequence: %v", err)
				}
				wantSequence := uint32(1234)
				if test.entry == "ChannelReceiveLHSSelected" {
					wantSequence = 5
				} else if test.entry == "ChannelReceiveLHSDefault" {
					wantSequence = 0
				}
				if sequence != wantSequence {
					t.Fatalf("channel operand evaluation sequence = %d, want %d", sequence, wantSequence)
				}
			}
			if test.entry == "ChannelRoundTrip" && os.Getenv(testenv.KernelVMProfilesEnv) == "1" {
				latencies := profileKernelProgramRuns(t, test.entry, collection.Programs[test.entry], &ebpf.RunOptions{
					Data: packet, DataOut: output,
				}, test.wantAction, 512)
				logKernelLatencySummary(t, "xdp-channel-roundtrip", "BPF_PROG_TEST_RUN", 2, latencies)
			}
		})
	}

	t.Run("ChannelMultipleSelectCases", func(t *testing.T) {
		requireKernelChannelLockSupport(t)
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelMultipleSelectCases", ebpf.XDP)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load multicase channel collection: %v", err)
		}
		packet := testenv.XDPPacketWords(0, 0, 0)
		output := make([]byte, len(packet))
		action, err := testenv.ProgramRun(t, collection.Programs["ChannelMultipleSelectCases"], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run multicase select entry: %v", err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("XDP action = %d, want %d", action, testenv.XDPPass)
		}
		selected := binary.NativeEndian.Uint32(output[0:4])
		queueLength := binary.NativeEndian.Uint32(output[4:8])
		received := binary.NativeEndian.Uint32(output[8:12])
		switch selected {
		case 1:
			if queueLength != 0 || received != 1 {
				t.Fatalf("receive case result = len %d, value %d; want len 0, value 1", queueLength, received)
			}
		case 2:
			if queueLength != 2 || received != 0 {
				t.Fatalf("send case result = len %d, value %d; want len 2, value 0", queueLength, received)
			}
		default:
			t.Fatalf("selected case = %d, want receive case 1 or send case 2", selected)
		}
	})

	t.Run("ChannelAggregateSnapshot", func(t *testing.T) {
		requireKernelChannelLockSupport(t)
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelAggregateSnapshot", ebpf.XDP)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load aggregate channel collection: %v", err)
		}
		packet := testenv.XDPPacketWords(0, 0, 0)
		output := make([]byte, len(packet))
		action, err := testenv.ProgramRun(t, collection.Programs["ChannelAggregateSnapshot"], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run aggregate channel entry: %v", err)
		}
		wantOutput := bytes.Clone(packet)
		binary.NativeEndian.PutUint32(wantOutput[0:], 51)
		binary.NativeEndian.PutUint16(wantOutput[4:], 12)
		binary.NativeEndian.PutUint16(wantOutput[6:], 34)
		if action != testenv.XDPPass || !bytes.Equal(output, wantOutput) {
			t.Fatalf("XDP action/output = %d/%x, want %d/%x", action, output, testenv.XDPPass, wantOutput)
		}
	})

	t.Run("ChannelNilSendEvaluatesOperand", func(t *testing.T) {
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelNilSendEvaluatesOperand", ebpf.XDP)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load nil-channel collection: %v", err)
		}
		packet := testenv.XDPPacketWords(0)
		output := make([]byte, len(packet))
		action, err := testenv.ProgramRun(t, collection.Programs["ChannelNilSendEvaluatesOperand"], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run nil-channel entry: %v", err)
		}
		if action != testenv.XDPPass || !bytes.Equal(output, packet) {
			t.Fatalf("XDP action/output = %d/%x, want %d/unchanged packet", action, output, testenv.XDPPass)
		}
		var effect uint32
		if err := collection.Maps["ChanEffects"].Lookup(uint32(0), &effect); err != nil {
			t.Fatalf("read send operand effect: %v", err)
		}
		if effect != 0xc0ffee {
			t.Fatalf("send operand effect = %#x, want %#x", effect, uint32(0xc0ffee))
		}
	})

	t.Run("ChannelAsyncCallbackReceive", func(t *testing.T) {
		requireKernelWorkqueueSupport(t)
		requireKernelChannelLockSupport(t)
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelAsyncCallbackReceive", ebpf.XDP)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load callback channel collection: %s", formatKernelLoadError(err))
		}
		const wantValue = uint32(0x12345678)
		packet := testenv.XDPPacketWords(0, wantValue)
		output := make([]byte, len(packet))
		action, err := testenv.ProgramRun(t, collection.Programs["ChannelAsyncCallbackReceive"], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run callback channel entry: %v", err)
		}
		if action != testenv.XDPPass || !bytes.Equal(output, packet) {
			t.Fatalf("XDP action/output = %d/%x, want %d/unchanged packet", action, output, testenv.XDPPass)
		}
		deadline := time.Now().Add(5 * time.Second)
		for time.Now().Before(deadline) {
			var got uint32
			if err := collection.Maps["ChanAsync"].Lookup(uint32(0), &got); err != nil {
				t.Fatalf("read asynchronous channel result: %v", err)
			}
			if got == wantValue {
				return
			}
			time.Sleep(10 * time.Millisecond)
		}
		var got uint32
		if err := collection.Maps["ChanAsync"].Lookup(uint32(0), &got); err != nil {
			t.Fatalf("read asynchronous channel result after timeout: %v", err)
		}
		t.Fatalf("callback channel result = %#x, want %#x", got, wantValue)
	})

	t.Run("ChannelAsyncCallbackMultiSelect", func(t *testing.T) {
		requireKernelWorkqueueSupport(t)
		requireKernelChannelLockSupport(t)
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelAsyncCallbackMultiSelect", ebpf.XDP)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load multi-channel callback collection: %s", formatKernelLoadError(err))
		}
		program := collection.Programs["ChannelAsyncCallbackMultiSelect"]
		results := collection.Maps["ChanAsyncSelect"]
		if program == nil || results == nil {
			t.Fatalf("loaded multi-channel callback program/map = %v/%v, want both", program, results)
		}

		var seen [3]int
		latencies := make([]time.Duration, 0, 32)
		for request := uint32(1); request <= 32; request++ {
			packet := testenv.XDPPacketWords(0, request)
			output := make([]byte, len(packet))
			started := time.Now()
			action, err := program.Run(&ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil {
				t.Fatalf("run multi-channel callback entry for request %d: %v", request, err)
			}
			if action != testenv.XDPPass || !bytes.Equal(output, packet) {
				t.Fatalf("request %d entry action/output = %d/%x, want pass/unchanged packet", request, action, output)
			}

			deadline := time.Now().Add(5 * time.Second)
			var completed uint32
			for time.Now().Before(deadline) {
				if err := results.Lookup(uint32(5), &completed); err != nil {
					t.Fatalf("read callback completion marker for request %d: %v", request, err)
				}
				if completed == request {
					break
				}
				time.Sleep(time.Millisecond)
			}
			if completed != request {
				t.Fatalf("callback completion marker = %d after %s, want request %d", completed, 5*time.Second, request)
			}
			latencies = append(latencies, time.Since(started))

			var selected, low, high, left, right uint32
			for index, destination := range []*uint32{&selected, &low, &high, &left, &right} {
				if err := results.Lookup(uint32(index), destination); err != nil {
					t.Fatalf("read callback result index %d for request %d: %v", index, request, err)
				}
			}
			switch selected {
			case 1:
				seen[1]++
				if low != request || high != 0 || left != 0 || right != 1 {
					t.Fatalf("request %d selected left result = [%d %d %d %d], want [%d 0 0 1]", request, low, high, left, right, request)
				}
			case 2:
				seen[2]++
				if low != request^0xffffffff || high != request || left != 1 || right != 0 {
					t.Fatalf("request %d selected right result = [%d %d %d %d], want [%d %d 1 0]", request, low, high, left, right, request^0xffffffff, request)
				}
			default:
				seen[0]++
				t.Fatalf("request %d selected case = %d, want ready case 1 or 2", request, selected)
			}
		}
		if os.Getenv(testenv.KernelVMProfilesEnv) == "1" {
			logKernelLatencySummary(t, "callback-select-two-maps-end-to-end", "entry plus callback completion and userspace polling", 3, latencies)
		}
		if seen[1]+seen[2] != 32 {
			t.Fatalf("callback selected-case counts = %v, want 32 committed communications", seen)
		}
	})
	t.Run("ChannelLockAcquisitionProfile", profileChannelLockAcquisition)
}

func TestChannelsLocalBuffered(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectChannels)
	t.Parallel()
	testenv.RequireKernel(t)

	const localSource = "internal/testdata/channels.go"
	const closeSource = "internal/testdata/channels.go"
	run := func(t *testing.T, source, entry string, input, want []uint32) (*ebpf.Collection, []byte) {
		t.Helper()
		collection, err := kernelTestCollection(t, source, entry, ebpf.XDP)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load local channel collection: %v", err)
		}
		packet := testenv.XDPPacketWords(input...)
		if outputSize := len(want) * 4; len(packet) < outputSize {
			packet = append(packet, make([]byte, outputSize-len(packet))...)
		}
		output := make([]byte, len(packet))
		action, err := testenv.ProgramRun(t, collection.Programs[entry], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run local channel entry: %v", err)
		}
		wantOutput := bytes.Clone(packet)
		for index, word := range want {
			binary.NativeEndian.PutUint32(wantOutput[index*4:], word)
		}
		if action != testenv.XDPPass || !bytes.Equal(output, wantOutput) {
			t.Fatalf("XDP action/output = %d/%x, want %d/%x", action, output, testenv.XDPPass, wantOutput)
		}
		return collection, output
	}

	t.Run("LocalChannelRoundTrip", func(t *testing.T) {
		value := uint32(0x89abcdef)
		oracle := internal.NativeLocalChannelRoundTrip(value, func(source *uint32) { *source = 0 })
		if !oracle.OK || oracle.Received != value || oracle.InitialLength != 0 || oracle.Capacity != 1 || oracle.FinalLength != 0 {
			t.Fatalf("native Go round-trip oracle = %+v, want value %#x and state 0/1/0", oracle, value)
		}
		run(t, localSource, "LocalChannelRoundTrip", []uint32{0, value}, []uint32{oracle.Received, value})
	})
	t.Run("LocalChannelFIFO", func(t *testing.T) {
		oracle := nativeLocalChannelDirectFIFO()
		if want := [5]uint32{11, 22, 33, 0, 2}; oracle != want {
			t.Fatalf("native Go direct FIFO oracle = %v, want %v", oracle, want)
		}
		run(t, localSource, "LocalChannelFIFO", nil, oracle[:])
	})
	t.Run("LocalChannelDirectAggregate", func(t *testing.T) {
		oracle := nativeLocalChannelDirectAggregate()
		if want := [6]uint32{7, 0x12345678, 12, 34, 0, 1}; oracle != want {
			t.Fatalf("native Go direct aggregate oracle = %v, want %v", oracle, want)
		}
		run(t, localSource, "LocalChannelDirectAggregate", nil, oracle[:])
	})
	t.Run("LocalChannelDirectCloseDrain", func(t *testing.T) {
		oracle := nativeLocalChannelDirectClosedDrain()
		if want := [5]uint32{42, 1, 0, 0, 0}; oracle != want {
			t.Fatalf("native Go direct closed-drain oracle = %v, want %v", oracle, want)
		}
		run(t, closeSource, "LocalChannelDirectCloseDrain", nil, oracle[:])
	})
	t.Run("LocalChannelAliasIdentity", func(t *testing.T) {
		value := uint32(0x12345678)
		oracle := internal.NativeLocalChannelRoundTrip(value, func(source *uint32) { *source = 0 })
		if !oracle.OK || oracle.Received != value || oracle.FinalLength != 0 {
			t.Fatalf("native Go alias oracle = %+v, want value %#x and empty queue", oracle, value)
		}
		run(t, localSource, "LocalChannelAliasIdentity", []uint32{0, 0}, []uint32{oracle.Received, uint32(oracle.FinalLength)})
	})
	t.Run("LocalChannelLengthCapacity", func(t *testing.T) {
		observed := internal.NativeLocalChannelLengthCapacity()
		want := make([]uint32, len(observed))
		for index, value := range observed {
			want[index] = uint32(value)
		}
		run(t, localSource, "LocalChannelLengthCapacity", []uint32{0, 0, 0, 0}, want)
	})
	t.Run("LocalChannelAggregateSnapshot", func(t *testing.T) {
		source := internal.LocalChannelOracleRecord{Kind: 7, Sequence: 0x12345678, Pair: [2]uint16{12, 34}}
		oracle := internal.NativeLocalChannelRoundTrip(source, func(value *internal.LocalChannelOracleRecord) {
			value.Kind = 99
			value.Sequence = 0
			value.Pair = [2]uint16{}
		})
		if !oracle.OK || oracle.Received != source || oracle.Capacity != 1 || oracle.FinalLength != 0 {
			t.Fatalf("native Go aggregate snapshot oracle = %+v, want %+v", oracle, source)
		}
		want := []uint32{
			uint32(oracle.Received.Kind), oracle.Received.Sequence,
			uint32(oracle.Received.Pair[0]), uint32(oracle.Received.Pair[1]),
			uint32(oracle.FinalLength), uint32(oracle.Capacity),
		}
		run(t, localSource, "LocalChannelAggregateSnapshot", make([]uint32, 6), want)
	})
	t.Run("LocalChannelBoundedDynamicCapacity", func(t *testing.T) {
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "LocalChannelBoundedDynamicCapacity", ebpf.XDP)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load bounded dynamic local channel collection: %v", err)
		}
		for _, request := range []uint32{0, 1, 2, 3, 4, ^uint32(0)} {
			oracle := internal.NativeBoundedDynamicLocalChannel(request)
			packet := testenv.XDPPacketWords(0, request, 0, 0)
			output := make([]byte, len(packet))
			action, err := testenv.ProgramRun(t, collection.Programs["LocalChannelBoundedDynamicCapacity"], &ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil || action != testenv.XDPPass {
				t.Fatalf("request %d run action/error = %d/%v, want pass/nil", request, action, err)
			}
			for index, want := range oracle {
				if got := binary.NativeEndian.Uint32(output[index*4:]); got != want {
					t.Errorf("request %d output word %d = %d, want %d (Go oracle %v)", request, index, got, want, oracle)
				}
			}
		}
	})
	t.Run("LocalChannelAliasCloseDrain", func(t *testing.T) {
		oracle := internal.NativeLocalChannelCloseDrain()
		if want := [6]uint32{42, 1, 0, 0, 0, 1}; oracle != want {
			t.Fatalf("native Go close oracle = %v, want %v", oracle, want)
		}
		run(t, closeSource, "LocalChannelAliasCloseDrain", make([]uint32, 3), []uint32{oracle[2], oracle[3], oracle[4]})
	})
	t.Run("LocalChannelRangeClosedValues", func(t *testing.T) {
		oracle := internal.NativeLocalChannelRangeClosedValues()
		if want := [4]uint32{66, 3, 0, 3}; oracle != want {
			t.Fatalf("native Go closed-channel range oracle = %v, want %v", oracle, want)
		}
		run(t, closeSource, "LocalChannelRangeClosedValues", make([]uint32, 4), oracle[:])
	})
	t.Run("LocalChannelRangeClosedEmpty", func(t *testing.T) {
		oracle := internal.NativeLocalChannelRangeClosedEmpty()
		if want := [3]uint32{0, 0, 0}; oracle != want {
			t.Fatalf("native Go empty closed-channel range oracle = %v, want %v", oracle, want)
		}
		run(t, closeSource, "LocalChannelRangeClosedEmpty", make([]uint32, 3), oracle[:])
	})
	t.Run("LocalChannelMultipleReady", func(t *testing.T) {
		collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "LocalChannelMultipleReady", ebpf.XDP)
		if testenv.PermissionUnavailable(err) {
			t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
		}
		if err != nil {
			t.Fatalf("load multi-ready local channel collection: %v", err)
		}
		program := collection.Programs["LocalChannelMultipleReady"]
		var selectedCounts [2]int
		for range 256 {
			packet := testenv.XDPPacketWords(0, 0, 0, 0, 0, 0)
			output := make([]byte, len(packet))
			action, err := testenv.ProgramRun(t, program, &ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil || action != testenv.XDPPass {
				t.Fatalf("run multi-ready local select = action %d, err %v; want pass/nil", action, err)
			}
			words := [6]uint32{}
			for index := range words {
				words[index] = binary.NativeEndian.Uint32(output[index*4:])
			}
			if !internal.LocalChannelMultipleReadyIsValid(words) {
				t.Fatalf("local BPF select result = %v, violates native Go one-commit FIFO behavior", words)
			}
			switch words[0] {
			case 1:
				selectedCounts[0]++
			case 2:
				selectedCounts[1]++
			}
		}
		for index, count := range selectedCounts {
			if count < 96 || count > 160 {
				t.Errorf("local select case %d selected %d times in 256 runs; want [96, 160]", index+1, count)
			}
		}
	})
}

func TestChannelsSharedAcrossPrograms(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectChannels)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelChannelLockSupport(t)

	moduleRoot := internal.MaterializeModule(t, "package_elf")
	compileStarted := time.Now()
	options := &internal.Options{License: "GPL"}
	objects, err := internal.CompilePackageELFs(filepath.Join(moduleRoot, "app", "kernel"), nil, "", options)
	if err != nil {
		t.Fatalf("compile multi-program package ELF: %v", err)
	}
	testenv.LogKernelPhase(t, "compile-package", "package_elf", time.Since(compileStarted))
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	recordKernelPackageELF(t, "package_elf", objects[0])
	logKernelObjectFootprint(t, "package_elf", objects[0].Object)
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("read multi-program package ELF: %v", err)
	}
	if len(spec.Programs) != 12 || len(spec.Maps) != 7 || spec.Maps["ruraq_cdiag"] == nil {
		t.Fatalf("package ELF has %d programs and maps %v, want twelve separate programs, six shared channels, and their diagnostic map", len(spec.Programs), internal.MapsNames(spec.Maps))
	}
	loadStarted := time.Now()
	var collection *ebpf.Collection
	if os.Getenv(testenv.KernelVMProfilesEnv) == "1" {
		collection, err = ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
			Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
		})
	} else {
		collection, err = ebpf.NewCollection(spec)
	}
	testenv.RecordVerifierOutcome(t, err)
	testenv.LogKernelPhase(t, "load-package", "package_elf", time.Since(loadStarted))
	if err != nil {
		t.Fatalf("load multi-program package ELF: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)
	if os.Getenv(testenv.KernelVMProfilesEnv) == "1" {
		programNames := make([]string, 0, len(collection.Programs))
		for name := range collection.Programs {
			programNames = append(programNames, name)
		}
		sort.Strings(programNames)
		for _, name := range programNames {
			testenv.RecordVerifierStats(t, name, collection.Programs[name])
		}
	}

	run := func(name string, input []byte) (uint32, []byte, error) {
		program := collection.Programs[name]
		if program == nil {
			return 0, nil, internal.FormatError("collection has no independent program %q", name)
		}
		output := make([]byte, len(input))
		action, err := program.Run(&ebpf.RunOptions{Data: input, DataOut: output})
		return action, output, err
	}
	defaultAction, defaultOutput, err := run("SelectNoReadyAcrossChannels", testenv.XDPPacketWords(0, 0, 0, 0))
	if err != nil || defaultAction != testenv.XDPPass {
		t.Fatalf("no-ready multi-channel select action/error = %d/%v, want pass/nil", defaultAction, err)
	}
	defaultResult := []uint32{
		binary.NativeEndian.Uint32(defaultOutput),
		binary.NativeEndian.Uint32(defaultOutput[4:]),
		binary.NativeEndian.Uint32(defaultOutput[8:]),
		binary.NativeEndian.Uint32(defaultOutput[12:]),
	}
	if !slices.Equal(defaultResult, []uint32{3, 0xdeadbeef, 0, 0}) {
		t.Fatalf("no-ready multi-channel select result = %v, want [3 0xdeadbeef 0 0]", defaultResult)
	}
	onlyWideAction, _, err := run("SeedOnlyWide", testenv.XDPPacketWords(0))
	if err != nil || onlyWideAction != testenv.XDPPass {
		t.Fatalf("seed one-ready select action/error = %d/%v, want pass/nil", onlyWideAction, err)
	}
	onlyWideSelectAction, onlyWideOutput, err := run("SelectFourReady", testenv.XDPPacketWords(0, 0, 0, 0, 0, 0))
	if err != nil || onlyWideSelectAction != testenv.XDPPass {
		t.Fatalf("one-ready four-case select action/error = %d/%v, want pass/nil", onlyWideSelectAction, err)
	}
	onlyWideResult := []uint32{
		binary.NativeEndian.Uint32(onlyWideOutput),
		binary.NativeEndian.Uint32(onlyWideOutput[4:]),
		binary.NativeEndian.Uint32(onlyWideOutput[8:]),
		binary.NativeEndian.Uint32(onlyWideOutput[12:]),
		binary.NativeEndian.Uint32(onlyWideOutput[16:]),
		binary.NativeEndian.Uint32(onlyWideOutput[20:]),
	}
	if !slices.Equal(onlyWideResult, []uint32{2, 0x55667788, 0, 0, 0, 0}) {
		t.Fatalf("one-ready four-case select result = %v, want [2 0x55667788 0 0 0 0]", onlyWideResult)
	}
	for range 32 {
		input := testenv.XDPPacketWords(0, 0, 0)
		action, output, err := run("SelectCasesOnOneChannel", input)
		if err != nil || action != testenv.XDPPass {
			t.Fatalf("same-channel select action/error = %d/%v, want pass/nil", action, err)
		}
		selected, value, remaining := binary.NativeEndian.Uint32(output), binary.NativeEndian.Uint32(output[4:]), binary.NativeEndian.Uint32(output[8:])
		if (selected != 1 && selected != 2) || value != 73 || remaining != 0 {
			t.Fatalf("same-channel select result = case %d, value %d, len %d; want case 1 or 2, value 73, len 0", selected, value, remaining)
		}
	}

	const selectSamples = 256
	var selectedLeft, selectedRight int
	selectTwoLatencies := make([]time.Duration, 0, selectSamples)
	var selectTwoCaseLatencies [2][]time.Duration
	for range selectSamples {
		seedAction, _, err := run("SeedConcurrentSelect", testenv.XDPPacketWords(0, 0))
		if err != nil || seedAction != testenv.XDPPass {
			t.Fatalf("seed multi-channel select action/error = %d/%v, want pass/nil", seedAction, err)
		}
		input := testenv.XDPPacketWords(0, 0, 0, 0)
		started := time.Now()
		action, output, err := run("SelectAcrossChannels", input)
		elapsed := time.Since(started)
		selectTwoLatencies = append(selectTwoLatencies, elapsed)
		if err != nil || action != testenv.XDPPass {
			t.Fatalf("multi-channel select action/error = %d/%v, want pass/nil", action, err)
		}
		selected := binary.NativeEndian.Uint32(output)
		value := binary.NativeEndian.Uint32(output[4:])
		left := binary.NativeEndian.Uint32(output[8:])
		right := binary.NativeEndian.Uint32(output[12:])
		switch selected {
		case 1:
			selectedLeft++
			selectTwoCaseLatencies[0] = append(selectTwoCaseLatencies[0], elapsed)
			if value != 101 || left != 0 || right != 1 {
				t.Fatalf("left select result = value %d, lengths %d/%d; want 101, 0/1", value, left, right)
			}
		case 2:
			selectedRight++
			selectTwoCaseLatencies[1] = append(selectTwoCaseLatencies[1], elapsed)
			if value != 202 || left != 1 || right != 0 {
				t.Fatalf("right select result = value %d, lengths %d/%d; want 202, 1/0", value, left, right)
			}
		default:
			t.Fatalf("selected multi-channel case = %d, want 1 or 2", selected)
		}
	}
	if selectedLeft < 96 || selectedLeft > 160 || selectedRight < 96 || selectedRight > 160 {
		t.Fatalf("two-case selection counts = left %d, right %d across %d runs; want each count in [96, 160]", selectedLeft, selectedRight, selectSamples)
	}

	var selectedThree [3]int
	selectThreeLatencies := make([]time.Duration, 0, selectSamples)
	var selectThreeCaseLatencies [3][]time.Duration
	for range selectSamples {
		seedAction, _, err := run("SeedThreeReady", testenv.XDPPacketWords(0, 0, 0))
		if err != nil || seedAction != testenv.XDPPass {
			t.Fatalf("seed heterogeneous three-case select action/error = %d/%v, want pass/nil", seedAction, err)
		}
		started := time.Now()
		action, output, err := run("SelectThreeReady", testenv.XDPPacketWords(0, 0, 0, 0, 0))
		elapsed := time.Since(started)
		selectThreeLatencies = append(selectThreeLatencies, elapsed)
		if err != nil || action != testenv.XDPPass {
			t.Fatalf("heterogeneous three-case select action/error = %d/%v, want pass/nil", action, err)
		}
		selected := binary.NativeEndian.Uint32(output)
		value := binary.NativeEndian.Uint32(output[4:])
		left := binary.NativeEndian.Uint32(output[8:])
		wide := binary.NativeEndian.Uint32(output[12:])
		narrow := binary.NativeEndian.Uint32(output[16:])
		switch selected {
		case 1:
			selectedThree[0]++
			selectThreeCaseLatencies[0] = append(selectThreeCaseLatencies[0], elapsed)
			if value != 303 || left != 0 || wide != 1 || narrow != 1 {
				t.Fatalf("uint32 case result = value %#x, lengths %d/%d/%d; want %#x, 0/1/1", value, left, wide, narrow, 303)
			}
		case 2:
			selectedThree[1]++
			selectThreeCaseLatencies[1] = append(selectThreeCaseLatencies[1], elapsed)
			if value != 0x12345678 || left != 1 || wide != 0 || narrow != 1 {
				t.Fatalf("uint64 case result = value %#x, lengths %d/%d/%d; want %#x, 1/0/1", value, left, wide, narrow, 0x12345678)
			}
		case 3:
			selectedThree[2]++
			selectThreeCaseLatencies[2] = append(selectThreeCaseLatencies[2], elapsed)
			if value != 0x3456 || left != 1 || wide != 1 || narrow != 0 {
				t.Fatalf("uint16 case result = value %#x, lengths %d/%d/%d; want %#x, 1/1/0", value, left, wide, narrow, 0x3456)
			}
		default:
			t.Fatalf("selected heterogeneous case = %d, want 1, 2, or 3", selected)
		}
	}
	for index, count := range selectedThree {
		if count < 55 || count > 116 {
			t.Errorf("heterogeneous three-case case %d selected %d times across %d runs; want a count in [55, 116]", index+1, count, selectSamples)
		}
	}

	var selectedFour [4]int
	selectFourLatencies := make([]time.Duration, 0, selectSamples)
	var selectFourCaseLatencies [4][]time.Duration
	for range selectSamples {
		for range 4 {
			drainAction, _, err := run("DrainOneOfFourReady", testenv.XDPPacketWords(0))
			if err != nil || drainAction != testenv.XDPPass {
				t.Fatalf("drain heterogeneous four-case select action/error = %d/%v, want pass/nil", drainAction, err)
			}
		}
		for range 4 {
			seedAction, _, err := run("SeedOneOfFourReady", testenv.XDPPacketWords(0))
			if err != nil || seedAction != testenv.XDPPass {
				t.Fatalf("seed heterogeneous four-case select action/error = %d/%v, want pass/nil", seedAction, err)
			}
		}
		started := time.Now()
		action, output, err := run("SelectFourReady", testenv.XDPPacketWords(0, 0, 0, 0, 0, 0))
		elapsed := time.Since(started)
		selectFourLatencies = append(selectFourLatencies, elapsed)
		if err != nil || action != testenv.XDPPass {
			t.Fatalf("heterogeneous four-case select action/error = %d/%v, want pass/nil", action, err)
		}
		selected := binary.NativeEndian.Uint32(output)
		value := binary.NativeEndian.Uint32(output[4:])
		lengths := []uint32{
			binary.NativeEndian.Uint32(output[8:]),
			binary.NativeEndian.Uint32(output[12:]),
			binary.NativeEndian.Uint32(output[16:]),
			binary.NativeEndian.Uint32(output[20:]),
		}
		wantValues := []uint32{404, 0x55667788, 0x3456, 0xa5}
		if selected < 1 || selected > uint32(len(selectedFour)) {
			t.Fatalf("selected heterogeneous four-case select = %d, want 1 through 4", selected)
		}
		index := int(selected - 1)
		selectedFour[index]++
		selectFourCaseLatencies[index] = append(selectFourCaseLatencies[index], elapsed)
		wantLengths := []uint32{1, 1, 1, 1}
		wantLengths[index] = 0
		if value != wantValues[index] || !slices.Equal(lengths, wantLengths) {
			t.Fatalf("four-case result = case %d, value %#x, lengths %v; want value %#x, lengths %v", selected, value, lengths, wantValues[index], wantLengths)
		}
	}
	for index, count := range selectedFour {
		if count < 36 || count > 92 {
			t.Errorf("heterogeneous four-case case %d selected %d times across %d runs; want a count in [36, 92]", index+1, count, selectSamples)
		}
	}
	if os.Getenv(testenv.KernelVMProfilesEnv) == "1" {
		t.Logf("profile phase=select-distribution cases=2 samples=%d counts=%v", selectSamples, []int{selectedLeft, selectedRight})
		t.Logf("profile phase=select-distribution cases=3 samples=%d counts=%v", selectSamples, selectedThree)
		t.Logf("profile phase=select-distribution cases=4 samples=%d counts=%v", selectSamples, selectedFour)
		logKernelLatencySummary(t, "xdp-select-two-cases-two-distinct-locks", "BPF_PROG_TEST_RUN; one selected receive", 1, selectTwoLatencies)
		logKernelLatencySummary(t, "xdp-select-three-cases-three-distinct-locks-copy-bytes-2-4-8", "BPF_PROG_TEST_RUN; one selected receive", 1, selectThreeLatencies)
		logKernelLatencySummary(t, "xdp-select-four-cases-four-distinct-locks-copy-bytes-1-2-4-8", "BPF_PROG_TEST_RUN; one selected receive", 1, selectFourLatencies)
		for index, name := range []string{"uint32-4B", "uint64-8B", "uint16-2B"} {
			logKernelLatencySummary(t, "xdp-select-three-case-"+name, "BPF_PROG_TEST_RUN; one selected receive; three distinct locks", 1, selectThreeCaseLatencies[index])
		}
		for index, name := range []string{"uint32-4B", "uint64-8B", "uint16-2B", "uint8-1B"} {
			logKernelLatencySummary(t, "xdp-select-four-case-"+name, "BPF_PROG_TEST_RUN; one selected receive; four distinct locks", 1, selectFourCaseLatencies[index])
		}
		for index, name := range []string{"left-4B", "right-4B"} {
			logKernelLatencySummary(t, "xdp-select-two-case-"+name, "BPF_PROG_TEST_RUN; one selected receive; two distinct locks", 1, selectTwoCaseLatencies[index])
		}
	}

	seedAction, _, err := run("SeedConcurrentSelect", testenv.XDPPacketWords(0, 0))
	if err != nil || seedAction != testenv.XDPPass {
		t.Fatalf("seed reverse-order select action/error = %d/%v, want pass/nil", seedAction, err)
	}
	type selectResult struct {
		name   string
		action uint32
		value  uint32
		err    error
	}
	start := make(chan struct{})
	results := make(chan selectResult, 2)
	var workers sync.WaitGroup
	for _, name := range []string{"SelectLeftThenRight", "SelectRightThenLeft"} {
		name := name
		workers.Add(1)
		go func() {
			defer workers.Done()
			<-start
			input := testenv.XDPPacketWords(0)
			action, output, err := run(name, input)
			if err != nil {
				results <- selectResult{name: name, action: action, err: err}
				return
			}
			results <- selectResult{name: name, action: action, value: binary.NativeEndian.Uint32(output)}
		}()
	}
	close(start)
	workers.Wait()
	close(results)
	values := make([]uint32, 0, 2)
	for result := range results {
		if result.err != nil || result.action != testenv.XDPPass {
			t.Fatalf("concurrent %s action/error = %d/%v, want pass/nil", result.name, result.action, result.err)
		}
		values = append(values, result.value)
	}
	sort.Slice(values, func(i, j int) bool { return values[i] < values[j] })
	if !slices.Equal(values, []uint32{101, 202}) {
		t.Fatalf("concurrent opposite-order select results = %v, want [101 202]", values)
	}
}

func TestChannelsSharedAcrossPackages(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectChannels)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelChannelLockSupport(t)

	moduleRoot := internal.MaterializeModule(t, "channel_cross_package")
	options := &internal.Options{License: "GPL"}
	objects, err := internal.CompilePackageELFs(filepath.Join(moduleRoot, "app", "kernel"), nil, "", options)
	if err != nil {
		t.Fatalf("compile cross-package channel ELF: %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	recordKernelPackageELF(t, "channel_cross_package", objects[0])
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("read cross-package channel ELF: %v", err)
	}
	collection, err := ebpf.NewCollection(spec)
	testenv.RecordVerifierOutcome(t, err)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel XDP/TC collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load cross-package channel ELF: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)

	const want = uint32(0x12345678)
	packet := testenv.XDPPacketWords(want)
	output := make([]byte, len(packet))
	action, err := testenv.ProgramRun(t, collection.Programs["SendSharedQueue"], &ebpf.RunOptions{Data: packet, DataOut: output})
	if err != nil || action != testenv.XDPPass || !bytes.Equal(output, packet) {
		t.Fatalf("XDP shared-channel send action/output/error = %d/%x/%v, want pass/unchanged/nil", action, output, err)
	}
	tcPacket := testenv.NetworkTestRunPacket(bytes.Clone(packet))
	tcOutput := make([]byte, len(tcPacket))
	result, err := testenv.ProgramRun(t, collection.Programs["ReceiveSharedQueue"], &ebpf.RunOptions{Data: tcPacket, DataOut: tcOutput})
	if err != nil || result != testenv.TCOK || !bytes.Equal(tcOutput, tcPacket) {
		t.Fatalf("TC shared-channel receive result/output/error = %d/%x/%v, want TC_ACT_OK/unchanged/nil", result, tcOutput, err)
	}
	var got uint32
	if err := collection.Maps["Received"].Lookup(want, &got); err != nil {
		t.Fatalf("read cross-package channel result: %v", err)
	}
	if got != want {
		t.Fatalf("cross-package channel result = %#x, want %#x", got, want)
	}
	result, err = testenv.ProgramRun(t, collection.Programs["ReceiveSharedQueue"], &ebpf.RunOptions{Data: tcPacket, DataOut: tcOutput})
	if err != nil || result != testenv.TCShot {
		t.Fatalf("TC receive on empty shared queue result/error = %d/%v, want TC_ACT_SHOT/nil", result, err)
	}
	if err := collection.Maps["Received"].Lookup(want, &got); err != nil || got != want {
		t.Fatalf("empty receive changed shared result = %#x, lookup error %v; want %#x and no error", got, err, want)
	}

	values := []uint32{0xa001, 0xa002, 0xa003, 0xa004}
	type hookResult struct {
		hook    string
		value   uint32
		action  uint32
		elapsed time.Duration
		err     error
	}
	start := make(chan struct{})
	results := make(chan hookResult, len(values)*2)
	var workers sync.WaitGroup
	for _, value := range values {
		value := value
		workers.Add(1)
		go func() {
			defer workers.Done()
			<-start
			packet := testenv.XDPPacketWords(value)
			output := make([]byte, len(packet))
			started := time.Now()
			action, err := collection.Programs["SendSharedQueue"].Run(&ebpf.RunOptions{Data: packet, DataOut: output})
			results <- hookResult{hook: "xdp-send", value: value, action: action, elapsed: time.Since(started), err: err}
		}()
	}
	for range values {
		workers.Add(1)
		go func() {
			defer workers.Done()
			<-start
			packet := testenv.NetworkTestRunPacket(nil)
			var result hookResult
			result.hook = "tc-receive"
			deadline := time.Now().Add(2 * time.Second)
			completed := false
			for time.Now().Before(deadline) {
				output := make([]byte, len(packet))
				started := time.Now()
				action, err := collection.Programs["ReceiveSharedQueue"].Run(&ebpf.RunOptions{Data: packet, DataOut: output})
				result.elapsed += time.Since(started)
				if err != nil {
					result.err = err
					break
				}
				if action == testenv.TCOK {
					result.action = action
					completed = true
					break
				}
				if action != testenv.TCShot {
					result.err = internal.FormatError("unexpected TC action %d", action)
					break
				}
				time.Sleep(50 * time.Microsecond)
			}
			if !completed && result.err == nil {
				result.err = errors.New("no message received within two seconds of nonblocking retries")
			}
			results <- result
		}()
	}
	contentionStarted := time.Now()
	close(start)
	workers.Wait()
	contentionElapsed := time.Since(contentionStarted)
	close(results)
	var sendLatencies, receiveLatencies []time.Duration
	var sends, receives int
	for result := range results {
		if result.err != nil {
			t.Errorf("concurrent %s for %#x: %v", result.hook, result.value, result.err)
			continue
		}
		switch result.hook {
		case "xdp-send":
			sends++
			sendLatencies = append(sendLatencies, result.elapsed)
			if result.action != testenv.XDPPass {
				t.Errorf("concurrent XDP send %#x action = %d, want XDP_PASS", result.value, result.action)
			}
		case "tc-receive":
			receives++
			receiveLatencies = append(receiveLatencies, result.elapsed)
			if result.action != testenv.TCOK {
				t.Errorf("concurrent TC receive action = %d, want TC_ACT_OK", result.action)
			}
		}
	}
	if sends != len(values) || receives != len(values) {
		t.Fatalf("concurrent cross-hook completions = %d XDP sends/%d TC receives, want %d/%d", sends, receives, len(values), len(values))
	}
	for _, value := range values {
		var received uint32
		if err := collection.Maps["Received"].Lookup(value, &received); err != nil || received != value {
			t.Errorf("cross-hook concurrent message %#x = %#x, lookup error %v; want exact once", value, received, err)
		}
	}
	if os.Getenv(testenv.KernelVMProfilesEnv) == "1" {
		t.Logf("profile phase=cross-hook-concurrency producers=%d consumers=%d committed_messages=%d elapsed_ns=%d messages_per_second=%.2f",
			len(values), len(values), receives, contentionElapsed.Nanoseconds(), float64(receives)/contentionElapsed.Seconds())
		logKernelLatencySummary(t, "xdp-cross-package-channel-concurrent-send", "BPF_PROG_TEST_RUN; one committed enqueue", 1, sendLatencies)
		logKernelLatencySummary(t, "tc-cross-package-channel-concurrent-receive", "BPF_PROG_TEST_RUN; one committed dequeue; includes nonblocking retries", 1, receiveLatencies)
	}
	result, err = collection.Programs["ReceiveSharedQueue"].Run(&ebpf.RunOptions{Data: tcPacket, DataOut: tcOutput})
	if err != nil || result != testenv.TCShot {
		t.Fatalf("TC receive after concurrent drain result/error = %d/%v, want TC_ACT_SHOT/nil", result, err)
	}
}

func TestChannelsSelectLockFailure(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectChannels)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelChannelLockSupport(t)

	moduleRoot := internal.MaterializeModule(t, "package_elf")
	options := &internal.Options{License: "GPL"}
	objects, err := internal.CompilePackageELFs(filepath.Join(moduleRoot, "app", "kernel"), nil, "", options)
	if err != nil {
		t.Fatalf("compile package channel ELF: %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}
	recordKernelPackageELF(t, "package_elf", objects[0])
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("read package channel ELF: %v", err)
	}

	faultSpec := spec.Copy()
	program := faultSpec.Programs["SelectAcrossChannels"]
	if program == nil {
		t.Fatal("package ELF has no SelectAcrossChannels program")
	}
	program = program.Copy()
	firstLock := -1
	for index, instruction := range program.Instructions {
		if instruction.Src == asm.PseudoKfuncCall && instruction.Reference() == bpfResLockKfunc {
			firstLock = index
			break
		}
	}
	if firstLock < 0 {
		t.Fatal("SelectAcrossChannels has no resilient lock call")
	}
	var channelLookups []int
	for index := 0; index < firstLock; index++ {
		instruction := program.Instructions[index]
		if instruction.IsLoadFromMap() && strings.HasPrefix(instruction.Reference(), "obc_") {
			channelLookups = append(channelLookups, index)
		}
	}
	if len(channelLookups) != 2 {
		t.Fatalf("channel map lookups before first lock = %d at %v, want two distinct static channel maps", len(channelLookups), channelLookups)
	}
	firstReference := program.Instructions[channelLookups[0]].Reference()
	secondReference := program.Instructions[channelLookups[1]].Reference()
	if firstReference == secondReference {
		t.Fatalf("SelectAcrossChannels channel references = %q/%q, want distinct maps before injected failure", firstReference, secondReference)
	}
	program.Instructions[channelLookups[1]] = program.Instructions[channelLookups[1]].WithReference(firstReference)
	program.Name = "SelectAcrossChannelsLockFailure"
	faultSpec.Programs["SelectAcrossChannelsLockFailure"] = program

	collection, err := ebpf.NewCollection(faultSpec)
	testenv.RecordVerifierOutcome(t, err)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel channel-lock collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load deadlock-injection collection: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)

	fault := collection.Programs["SelectAcrossChannelsLockFailure"]
	if fault == nil {
		t.Fatal("loaded collection has no injected lock-failure entry")
	}
	packet := testenv.XDPPacketWords(0, 0, 0, 0)
	for attempt := range 2 {
		output := make([]byte, len(packet))
		action, err := testenv.ProgramRun(t, fault, &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil || action != testenv.XDPDrop || !bytes.Equal(output, packet) {
			t.Fatalf("injected deadlock attempt %d action/output/error = %d/%x/%v, want XDP_DROP/unchanged/nil", attempt+1, action, output, err)
		}
	}

	diagnostics := collection.Maps[internal.ChannelDiagnosticsMap]
	if diagnostics == nil {
		t.Fatal("loaded collection has no channel diagnostic map")
	}
	iterator := diagnostics.Iterate()
	var key uint32
	var errno int32
	entries := 0
	foundDeadlock := false
	for iterator.Next(&key, &errno) {
		entries++
		foundDeadlock = foundDeadlock || errno == -35
	}
	if err := iterator.Err(); err != nil {
		t.Fatalf("iterate channel diagnostics: %v", err)
	}
	if entries != 1 || !foundDeadlock {
		t.Fatalf("lock diagnostics contain %d entries and EDEADLK=%v, want one entry with -35", entries, foundDeadlock)
	}

	noReady := collection.Programs["SelectNoReadyAcrossChannels"]
	output := make([]byte, len(packet))
	action, err := testenv.ProgramRun(t, noReady, &ebpf.RunOptions{Data: packet, DataOut: output})
	if err != nil || action != testenv.XDPPass {
		t.Fatalf("post-failure no-ready select action/error = %d/%v, want XDP_PASS/nil", action, err)
	}
	want := bytes.Clone(packet)
	for index, value := range []uint32{3, 0xdeadbeef, 0, 0} {
		binary.NativeEndian.PutUint32(want[index*4:], value)
	}
	if !bytes.Equal(output, want) {
		t.Fatalf("post-failure queue state output = %x, want %x", output, want)
	}

	seed := collection.Programs["SeedConcurrentSelect"]
	if action, err := testenv.ProgramRun(t, seed, &ebpf.RunOptions{Data: packet, DataOut: make([]byte, len(packet))}); err != nil || action != testenv.XDPPass {
		t.Fatalf("post-failure queue seed action/error = %d/%v, want XDP_PASS/nil", action, err)
	}
	selectProgram := collection.Programs["SelectAcrossChannels"]
	output = make([]byte, len(packet))
	action, err = testenv.ProgramRun(t, selectProgram, &ebpf.RunOptions{Data: packet, DataOut: output})
	if err != nil || action != testenv.XDPPass {
		t.Fatalf("post-failure normal select action/error = %d/%v, want XDP_PASS/nil", action, err)
	}
	selected := binary.NativeEndian.Uint32(output)
	if selected != 1 && selected != 2 {
		t.Fatalf("post-failure normal select chose case %d, want 1 or 2", selected)
	}
}

func TestChannelsSendBeforeWorkqueueFailure(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectChannels)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelWorkqueueSupport(t)
	requireKernelChannelLockSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelSendThenLaunchFailure", ebpf.XDP)
	if err != nil {
		t.Fatalf("load channel/workqueue failure collection: %s", formatKernelLoadError(err))
	}
	workMap := generatedWorkItemMap(t, collection)
	setAsyncWorkItemPoolBusy(t, workMap)

	const wantValue = uint32(0x89abcdef)
	packet := testenv.XDPPacketWords(wantValue)
	output := make([]byte, len(packet))
	action, err := testenv.ProgramRun(t, collection.Programs["ChannelSendThenLaunchFailure"], &ebpf.RunOptions{
		Data:    packet,
		DataOut: output,
	})
	if err != nil {
		t.Fatalf("run send-then-failed-launch entry: %v", err)
	}
	if action != testenv.XDPDrop || !bytes.Equal(output, packet) {
		t.Fatalf("XDP action/output = %d/%x, want %d/unchanged packet", action, output, testenv.XDPDrop)
	}
	for index, want := range []uint32{1, wantValue, 1} {
		var got uint32
		if err := collection.Maps["ChanLaunchFail"].Lookup(uint32(index), &got); err != nil {
			t.Fatalf("read channel state observation %d: %v", index, err)
		}
		if got != want {
			t.Fatalf("channel state observation %d = %#x, want %#x", index, got, want)
		}
	}
	if states := readAsyncWorkItemStates(t, workMap); !slices.Equal(states, repeatedAsyncState(asyncStateBusy)) {
		t.Fatalf("failed launch changed seeded work-item state: %v", states)
	}
}

func TestChannelsConcurrentOperations(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectChannels)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelChannelLockSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelConcurrentOperations", ebpf.XDP)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load concurrent channel collection: %v", err)
	}
	program := collection.Programs["ChannelConcurrentOperations"]
	run := func(operation, value uint32) (uint32, []byte, error) {
		packet := testenv.XDPPacketWords(operation, value)
		output := make([]byte, len(packet))
		action, err := program.Run(&ebpf.RunOptions{Data: packet, DataOut: output})
		return action, output, err
	}
	for _, value := range []uint32{101, 102, 103, 104} {
		action, output, err := run(0, value)
		if err != nil || action != testenv.XDPPass || binary.NativeEndian.Uint32(output) != 1 {
			t.Fatalf("initial producer (%d) action/output/error = %d/%x/%v, want pass/1/nil", value, action, output[:4], err)
		}
	}

	type result struct {
		operation uint32
		action    uint32
		output    []byte
		err       error
	}
	type operationRequest struct {
		operation uint32
		value     uint32
	}
	requests := []operationRequest{
		{operation: 0, value: 201},
		{operation: 0, value: 202},
		{operation: 1},
		{operation: 1},
	}
	start := make(chan struct{})
	results := make(chan result, len(requests))
	var workers sync.WaitGroup
	for workerIndex, request := range requests {
		workers.Add(1)
		go func(workerIndex int, request operationRequest) {
			defer workers.Done()
			restoreAffinity := pinKernelWorkerToCPU(t, workerIndex)
			if restoreAffinity != nil {
				defer restoreAffinity()
			}
			<-start
			action, output, err := run(request.operation, request.value)
			results <- result{operation: request.operation, action: action, output: output, err: err}
		}(workerIndex, request)
	}
	started := time.Now()
	close(start)
	workers.Wait()
	contentionElapsed := time.Since(started)
	var contentionLatencies []time.Duration
	if os.Getenv(testenv.KernelVMProfilesEnv) == "1" {
		contentionLatencies = append(contentionLatencies, contentionElapsed)
		t.Logf("profile phase=contention-config entry=ChannelConcurrentOperations workers=%d go_max_procs=%d guest_cpus=%d cpu_pinning=alternating-guest-cpus",
			len(requests), runtime.GOMAXPROCS(0), runtime.NumCPU())
	}
	close(results)
	var consumed []uint32
	for result := range results {
		if result.err != nil || result.action != testenv.XDPPass {
			t.Fatalf("concurrent operation %d action/error = %d/%v, want pass/nil", result.operation, result.action, result.err)
		}
		if result.operation == 0 {
			if got := binary.NativeEndian.Uint32(result.output); got != 1 {
				t.Fatalf("concurrent producer result = %d, want 1", got)
			}
			continue
		}
		if got := binary.NativeEndian.Uint32(result.output[4:]); got != 1 {
			t.Fatalf("concurrent receive ok = %d, want 1", got)
		}
		consumed = append(consumed, binary.NativeEndian.Uint32(result.output))
	}
	for range 4 {
		action, output, err := run(1, 0)
		if err != nil || action != testenv.XDPPass || binary.NativeEndian.Uint32(output[4:]) != 1 {
			t.Fatalf("drain receive action/output/error = %d/%x/%v, want pass/ok/nil", action, output, err)
		}
		consumed = append(consumed, binary.NativeEndian.Uint32(output))
	}
	sort.Slice(consumed, func(i, j int) bool { return consumed[i] < consumed[j] })
	want := []uint32{101, 102, 103, 104, 201, 202}
	if !slices.Equal(consumed, want) {
		t.Fatalf("concurrently consumed values = %v, want %v", consumed, want)
	}
	action, output, err := run(2, 0)
	if err != nil || action != testenv.XDPPass {
		t.Fatalf("read remaining channel length action/error = %d/%v, want pass/nil", action, err)
	}
	remaining := binary.NativeEndian.Uint32(output)
	if remaining != 0 {
		t.Fatalf("remaining buffered messages = %d, want 0", remaining)
	}
	if accepted, completed := uint32(6), uint32(len(consumed)); accepted != completed+remaining {
		t.Fatalf("channel accounting = %d accepted, %d completed, %d remaining", accepted, completed, remaining)
	}
	if os.Getenv(testenv.KernelVMProfilesEnv) == "1" {
		for batch := range 31 {
			base := uint32(1000 + batch*10)
			for index := range 4 {
				value := base + uint32(index)
				action, output, err := run(0, value)
				if err != nil || action != testenv.XDPPass || binary.NativeEndian.Uint32(output) != 1 {
					t.Fatalf("profile batch %d seed %d action/output/error = %d/%x/%v, want pass/1/nil", batch, value, action, output[:4], err)
				}
			}

			batchRequests := []operationRequest{
				{operation: 0, value: base + 4},
				{operation: 0, value: base + 5},
				{operation: 1},
				{operation: 1},
			}
			batchStart := make(chan struct{})
			batchResults := make(chan result, len(batchRequests))
			for workerIndex, request := range batchRequests {
				workers.Add(1)
				go func(workerIndex int, request operationRequest) {
					defer workers.Done()
					restoreAffinity := pinKernelWorkerToCPU(t, workerIndex)
					if restoreAffinity != nil {
						defer restoreAffinity()
					}
					<-batchStart
					action, output, err := run(request.operation, request.value)
					batchResults <- result{operation: request.operation, action: action, output: output, err: err}
				}(workerIndex, request)
			}
			batchStarted := time.Now()
			close(batchStart)
			workers.Wait()
			contentionLatencies = append(contentionLatencies, time.Since(batchStarted))
			close(batchResults)

			batchValues := make([]uint32, 0, 6)
			for result := range batchResults {
				if result.err != nil || result.action != testenv.XDPPass {
					t.Fatalf("profile batch %d concurrent operation %d action/error = %d/%v, want pass/nil", batch, result.operation, result.action, result.err)
				}
				if result.operation == 0 {
					if got := binary.NativeEndian.Uint32(result.output); got != 1 {
						t.Fatalf("profile batch %d concurrent producer result = %d, want 1", batch, got)
					}
					continue
				}
				if got := binary.NativeEndian.Uint32(result.output[4:]); got != 1 {
					t.Fatalf("profile batch %d concurrent receive ok = %d, want 1", batch, got)
				}
				batchValues = append(batchValues, binary.NativeEndian.Uint32(result.output))
			}

			action, output, err := run(2, 0)
			if err != nil || action != testenv.XDPPass {
				t.Fatalf("profile batch %d read queue length action/error = %d/%v, want pass/nil", batch, action, err)
			}
			remaining := binary.NativeEndian.Uint32(output)
			for range remaining {
				action, output, err := run(1, 0)
				if err != nil || action != testenv.XDPPass || binary.NativeEndian.Uint32(output[4:]) != 1 {
					t.Fatalf("profile batch %d drain action/output/error = %d/%x/%v, want pass/ok/nil", batch, action, output, err)
				}
				batchValues = append(batchValues, binary.NativeEndian.Uint32(output))
			}
			sort.Slice(batchValues, func(i, j int) bool { return batchValues[i] < batchValues[j] })
			wantBatch := make([]uint32, 6)
			for index := range wantBatch {
				wantBatch[index] = base + uint32(index)
			}
			if !slices.Equal(batchValues, wantBatch) {
				t.Fatalf("profile batch %d consumed values = %v, want %v", batch, batchValues, wantBatch)
			}
		}
		logKernelLatencySummary(t, "xdp-channel-contention-four-workers", "four simultaneous BPF_PROG_TEST_RUN calls; workers pinned alternately across guest CPUs", 4, contentionLatencies)
	}
}

func TestChannelsTCBuffered(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectChannels)
	t.Parallel()
	testenv.RequireKernel(t)
	requireKernelChannelLockSupport(t)
	collection, err := kernelTestCollection(t, "internal/testdata/channels.go", "ChannelTCBuffered", ebpf.SchedCLS)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel TC collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load TC channel collection: %v", err)
	}
	packet := testenv.XDPPacketWords(0x12345678)
	output := make([]byte, len(packet))
	action, err := testenv.ProgramRun(t, collection.Programs["ChannelTCBuffered"], &ebpf.RunOptions{Data: packet, DataOut: output})
	if err != nil {
		t.Fatalf("run TC channel program: %v", err)
	}
	if action != testenv.TCOK || !bytes.Equal(output, packet) {
		t.Fatalf("TC action/output = %d/%x, want %d/unchanged packet", action, output, testenv.TCOK)
	}
	if os.Getenv(testenv.KernelVMProfilesEnv) == "1" {
		latencies := profileKernelProgramRuns(t, "ChannelTCBuffered", collection.Programs["ChannelTCBuffered"], &ebpf.RunOptions{
			Data: packet, DataOut: output,
		}, testenv.TCOK, 512)
		logKernelLatencySummary(t, "tc-channel-roundtrip", "BPF_PROG_TEST_RUN", 2, latencies)
	}
}

func logKernelLatencySummary(t *testing.T, entry, scope string, operationsPerSample uint64, samples []time.Duration) {
	t.Helper()
	if len(samples) == 0 || os.Getenv(testenv.KernelVMProfilesEnv) != "1" {
		return
	}
	sorted := slices.Clone(samples)
	sort.Slice(sorted, func(i, j int) bool { return sorted[i] < sorted[j] })
	percentile := func(percent int) time.Duration {
		index := (len(sorted)*percent+99)/100 - 1
		return sorted[max(0, index)]
	}
	var total time.Duration
	for _, sample := range samples {
		total += sample
	}
	throughput := float64(len(samples)) / total.Seconds()
	t.Logf("profile phase=run-distribution entry=%q samples=%d p50=%s p95=%s p99=%s invocations_per_second=%.1f channel_operations_per_second=%.1f scope=%q",
		entry, len(samples), percentile(50), percentile(95), percentile(99), throughput,
		throughput*float64(operationsPerSample), scope)
}

func profileKernelProgramRuns(t *testing.T, entry string, program *ebpf.Program, options *ebpf.RunOptions, wantAction uint32, iterations int) []time.Duration {
	t.Helper()
	if os.Getenv(testenv.KernelVMProfilesEnv) != "1" {
		return nil
	}
	latencies := make([]time.Duration, 0, iterations)
	for range iterations {
		started := time.Now()
		action, err := program.Run(options)
		latencies = append(latencies, time.Since(started))
		if err != nil {
			t.Fatalf("profile %s program run: %v", entry, err)
		}
		if action != wantAction {
			t.Fatalf("profile %s program action = %d, want %d", entry, action, wantAction)
		}
	}
	return latencies
}

func pinKernelWorkerToCPU(t *testing.T, worker int) func() {
	t.Helper()
	if os.Getenv(testenv.KernelVMProfilesEnv) != "1" {
		return nil
	}
	runtime.LockOSThread()
	var original unix.CPUSet
	if err := unix.SchedGetaffinity(0, &original); err != nil {
		runtime.UnlockOSThread()
		t.Fatalf("read profile worker CPU affinity: %v", err)
	}
	cpuCount := original.Count()
	if cpuCount < 2 {
		runtime.UnlockOSThread()
		return nil
	}
	cpu := 0
	for index := worker % cpuCount; ; cpu++ {
		if !original.IsSet(cpu) {
			continue
		}
		if index == 0 {
			break
		}
		index--
	}
	var target unix.CPUSet
	target.Set(cpu)
	if err := unix.SchedSetaffinity(0, &target); err != nil {
		runtime.UnlockOSThread()
		t.Fatalf("pin profile worker %d to CPU %d: %v", worker, cpu, err)
	}
	return func() {
		if err := unix.SchedSetaffinity(0, &original); err != nil {
			t.Errorf("restore profile worker CPU affinity: %v", err)
		}
		runtime.UnlockOSThread()
	}
}

func TestFloatConversions(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectFloat)
	t.Parallel()
	if testing.Short() {
		testenv.SkipDisabled(t, "skipping float conversion sweep in -short mode")
	}
	intToFloat := map[string]func(*ruraq.XDP) ruraq.Verdict{
		"Int32ToFloat32":  fixtures.Int32ToFloat32,
		"Uint32ToFloat32": fixtures.Uint32ToFloat32,
		"Int64ToFloat32":  fixtures.Int64ToFloat32,
		"Uint64ToFloat32": fixtures.Uint64ToFloat32,
		"Int32ToFloat64":  fixtures.Int32ToFloat64,
		"Uint32ToFloat64": fixtures.Uint32ToFloat64,
		"Int64ToFloat64":  fixtures.Int64ToFloat64,
		"Uint64ToFloat64": fixtures.Uint64ToFloat64,
		"Int8ToFloat32":   fixtures.Int8ToFloat32,
		"Uint8ToFloat32":  fixtures.Uint8ToFloat32,
		"Int16ToFloat32":  fixtures.Int16ToFloat32,
		"Uint16ToFloat32": fixtures.Uint16ToFloat32,
		"Int8ToFloat64":   fixtures.Int8ToFloat64,
		"Uint8ToFloat64":  fixtures.Uint8ToFloat64,
		"Int16ToFloat64":  fixtures.Int16ToFloat64,
		"Uint16ToFloat64": fixtures.Uint16ToFloat64,
	}
	vectors := internal.FloatConversionVectors()
	cases := make([]testCase, 0, len(internal.FloatNumericConversionEntries))
	for _, entry := range internal.FloatNumericConversionEntries {
		entryVectors := vectors[entry]
		if fn, ok := intToFloat[entry]; ok {
			inputs := make([]any, 0, len(entryVectors))
			for _, vector := range entryVectors {
				packet := make([]byte, 24)
				if vector.InputWidth == 4 {
					binary.NativeEndian.PutUint32(packet[vector.InputOffset:], uint32(vector.Input))
				} else {
					binary.NativeEndian.PutUint64(packet[vector.InputOffset:], vector.Input)
				}
				inputs = append(inputs, testenv.NetworkTestRunPacket(packet))
			}
			cases = append(cases, testCase{
				name:    entry,
				subject: testenv.SubjectFloat,
				source:  "testdata/numeric.go",
				entry:   entry,
				fn:      fn,
				inputs:  inputs,
			})
			continue
		}
		cases = append(cases, testCase{
			name:    entry,
			subject: testenv.SubjectFloat,
			source:  "testdata/numeric.go",
			entry:   entry,
			kind:    ebpf.XDP,
			verify: func(t *testing.T, col *ebpf.Collection, raw []byte) {
				program := col.Programs[entry]
				for _, vector := range entryVectors {
					packet := make([]byte, 24)
					if vector.InputWidth == 4 {
						binary.NativeEndian.PutUint32(packet[vector.InputOffset:], uint32(vector.Input))
					} else {
						binary.NativeEndian.PutUint64(packet[vector.InputOffset:], vector.Input)
					}
					pkt := testenv.NetworkTestRunPacket(packet)
					vmCtx := &isa.VMContext{Data: bytes.Clone(pkt), MaxSteps: 500000}
					vmRet, vmErr := isa.InterpretObject(raw, entry, vmCtx)
					if vmErr != nil || uint32(vmRet) != testenv.XDPPass {
						t.Fatalf("vm %s/%s: ret=%d err=%v", entry, vector.Name, vmRet, vmErr)
					}
					action, output, err := testenv.ProgramTest(t, program, pkt)
					if err != nil {
						t.Fatalf("run %s for %s (%#x): %v", entry, vector.Name, vector.Input, err)
					}
					if action != testenv.XDPPass || len(output) != len(packet) {
						t.Fatalf("%s/%s action/length = (%d, %d), want XDP_PASS and %d bytes", entry, vector.Name, action, len(output), len(packet))
					}
					if !bytes.Equal(output, vmCtx.Data) {
						t.Fatalf("%s/%s vm != kernel output: vm=%x kernel=%x", entry, vector.Name, vmCtx.Data, output)
					}
					var got uint64
					if vector.OutputWidth == 4 {
						got = uint64(binary.NativeEndian.Uint32(output[:4]))
					} else {
						got = binary.NativeEndian.Uint64(output[:8])
					}
					if got != vector.Want {
						t.Fatalf("%s/%s input %#x = %#x, want %#x", entry, vector.Name, vector.Input, got, vector.Want)
					}
					if !bytes.Equal(output[vector.OutputWidth:], packet[vector.OutputWidth:]) {
						t.Fatalf("%s/%s changed bytes outside output: got %x, want %x", entry, vector.Name, output[vector.OutputWidth:], packet[vector.OutputWidth:])
					}
				}
			},
		})
	}
	runCases(t, cases)
}

func TestGlobalsPackageState(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectGlobals)
	t.Parallel()
	testenv.RequireKernel(t)

	root := internal.MaterializeModule(t, "globals_package")
	directory := filepath.Join(root, "app", "kernel")
	options := &internal.Options{License: "GPL"}
	objects, err := internal.CompilePackageELFs(directory, nil, "", options)
	if err != nil {
		t.Fatalf("compile globals package ELF: %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("globals package ELF count = %d, want one", len(objects))
	}
	object := objects[0].Object
	recordKernelPackageELF(t, "globals_package", objects[0])
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse globals package ELF: %v", err)
	}
	collection, err := ebpf.NewCollection(spec)
	testenv.RecordVerifierOutcome(t, err)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %s", formatKernelLoadError(err))
	}
	if err != nil {
		t.Fatalf("load globals package ELF: %s", formatKernelLoadError(err))
	}
	t.Cleanup(collection.Close)

	run := func(entry string, input []uint32, want uint32) {
		t.Helper()
		packet := testenv.XDPPacketWords(input...)
		output := make([]byte, len(packet))
		action, err := testenv.ProgramRun(t, collection.Programs[entry], &ebpf.RunOptions{Data: packet, DataOut: output})
		if err != nil {
			t.Fatalf("run %s with input %v: %v", entry, input, err)
		}
		if action != testenv.XDPPass {
			t.Fatalf("%s action = %d, want XDP_PASS (%d)", entry, action, testenv.XDPPass)
		}
		if got := binary.NativeEndian.Uint32(output[:4]); got != want {
			t.Fatalf("%s output word 0 with input %v = %d, want %d", entry, input, got, want)
		}
	}

	// The Go reference initializes derived from initial and reads the aggregate
	// settings value. Keep the literal result so fixture drift is visible.
	nativeDerived := uint32(9) + 3
	limits := [2]uint16{3, 7}
	nativeRead := nativeDerived + uint32(limits[0])
	if nativeRead != 15 {
		t.Fatalf("native global reference = %d, want 15", nativeRead)
	}
	run("ReadGlobals", []uint32{0, 0, 0}, 15)
	policySeed, policyDerived := uint32(6), uint32(0)
	policyDerived = policySeed * 4
	rootImported := policyDerived
	if rootImported != 24 {
		t.Fatalf("native cross-package initialization reference = %d, want 24", rootImported)
	}
	run("ReadImported", []uint32{0, 0, 0}, rootImported)
	run("ReadPolicyGlobal", []uint32{0, 0, 0}, policyDerived)

	// These are separate BPF entries in one package ELF. They must observe the
	// same .bss-backed counter, with no cross-entry helper calls.
	run("WriteGlobals", []uint32{0, 3, 0}, 3)
	run("ReadCounter", []uint32{0, 0, 0}, 3)
	run("WriteGlobals", []uint32{0, 2, 0}, 5)
	run("ReadCounter", []uint32{0, 0, 0}, 5)
}

func TestMemoryMapPointerLifetime(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	testenv.RequireKernel(t)
	collection, err := kernelTestCollection(t, "internal/testdata/memory.go", "SafeMapValueAfterUnrelatedWrite", ebpf.XDP)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel XDP collection loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load map-pointer program: %v", err)
	}
	if err := collection.Maps["DynamicIndexMap"].Update(uint32(7), uint32(0xfedcba98), ebpf.UpdateAny); err != nil {
		t.Fatalf("seed looked-up map value: %v", err)
	}
	program := collection.Programs["SafeMapValueAfterUnrelatedWrite"]
	for _, test := range []struct {
		name       string
		key        uint32
		wantAction uint32
		wantValue  uint32
		wantWrite  uint32
	}{
		{name: "hit survives an update to another map", key: 7, wantAction: testenv.XDPPass, wantValue: 0xfedcba98, wantWrite: 1},
		{name: "miss does not publish or update", key: 9, wantAction: testenv.XDPDrop},
	} {
		t.Run(test.name, func(t *testing.T) {
			if err := collection.Maps["OtherIdxMap"].Update(uint32(0), uint32(0), ebpf.UpdateAny); err != nil {
				t.Fatalf("reset unrelated map: %v", err)
			}
			packet := testenv.XDPPacketWords(0, test.key)
			output := make([]byte, len(packet))
			gotAction, err := testenv.ProgramRun(t, program, &ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil {
				t.Fatalf("run map-pointer program: %v", err)
			}
			wantOutput := bytes.Clone(packet)
			binary.LittleEndian.PutUint32(wantOutput, test.wantValue)
			if gotAction != test.wantAction || !bytes.Equal(output, wantOutput) {
				t.Fatalf("XDP result/output = %d/%x, want %d/%x", gotAction, output, test.wantAction, wantOutput)
			}
			var gotWrite uint32
			if err := collection.Maps["OtherIdxMap"].Lookup(uint32(0), &gotWrite); err != nil {
				t.Fatalf("read unrelated map entry: %v", err)
			}
			if gotWrite != test.wantWrite {
				t.Fatalf("unrelated map value = %d, want %d", gotWrite, test.wantWrite)
			}
		})
	}
}

func TestObjectsTaskOwnership(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectOwnership)
	requireKernelObjectIntegration(t)
	requireKernelKfuncs(t, internal.TaskAcquireKfunc, internal.TaskReleaseKfunc)

	t.Run("TaskInferredKptrStore", func(t *testing.T) {
		art := kernelProgramArtifact{source: "internal/testdata/objects.go", entry: "TaskInferredKptrStore", kind: ebpf.Syscall}
		obj, err := kernelTestObject(t, art, &internal.Options{License: "GPL", EnableCORE: true})
		if err != nil {
			t.Fatalf("CompileObject(TaskInferredKptrStore): %v", err)
		}
		sp, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpec(TaskInferredKptrStore): %v", err)
		}
		col, err := ebpf.NewCollection(sp)
		if err != nil {
			var verifierError *ebpf.VerifierError
			if errors.As(err, &verifierError) && internal.DeniedKernelKfunc(verifierError) != "" {
				testenv.SkipUnsupported(t, "syscall-kfunc-denied", "kernel does not permit a task ownership kfunc in a syscall program: %+v", verifierError)
			}
			t.Fatalf("load TaskInferredKptrStore: %s", formatKernelLoadError(err))
		}
		defer col.Close()
		res, err := kernelSyscallProgramRun(t, col.Programs["TaskInferredKptrStore"])
		if err != nil || res != 0 {
			t.Fatalf("TaskInferredKptrStore.Run = (%d, %v), want (0, nil)", int32(res), err)
		}
	})

	requireKernelKfuncs(t, "bpf_task_from_vpid", internal.TaskReleaseKfunc)

	const entry = "TaskAcquireRelease"
	artifact := kernelProgramArtifact{source: "internal/testdata/objects.go", entry: entry, kind: ebpf.Syscall}
	object, err := kernelTestObject(t, artifact, &internal.Options{License: "GPL", EnableCORE: true})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	testenv.RecordCollection(t, spec)
	collection, err := ebpf.NewCollection(spec)
	testenv.RecordVerifierOutcome(t, err)
	if err != nil {
		var verifierError *ebpf.VerifierError
		if errors.As(err, &verifierError) && internal.DeniedKernelKfunc(verifierError) != "" {
			testenv.SkipUnsupported(t, "syscall-kfunc-denied", "kernel does not permit a task ownership kfunc in a syscall program: %+v", verifierError)
		}
		t.Fatalf("load a CO-RE task ownership program: %s", formatKernelLoadError(err))
	}
	defer collection.Close()

	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	want := uint32(os.Getpid())
	result, err := kernelSyscallProgramRun(t, collection.Programs[entry])
	if err != nil || result != 0 {
		t.Fatalf("task program = (%d, %v)", int32(result), err)
	}
	var pid uint32
	if err := collection.Maps["TaskPID"].Lookup(uint32(0), &pid); err != nil || pid != want {
		t.Fatalf("owned task PID after release = (%d, %v), want current thread %d", pid, err, want)
	}

	for _, entry := range []string{
		"TaskAutoReleaseEarlyReturn",
		"TaskAutoReleaseLoop",
		"TaskAutoReleaseConditionalTransfer",
	} {
		t.Run(entry, func(t *testing.T) {
			art := kernelProgramArtifact{source: "internal/testdata/objects.go", entry: entry, kind: ebpf.Syscall}
			obj, err := kernelTestObject(t, art, &internal.Options{License: "GPL", EnableCORE: true})
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", entry, err)
			}
			sp, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
			if err != nil {
				t.Fatalf("LoadCollectionSpec(%s): %v", entry, err)
			}
			col, err := ebpf.NewCollection(sp)
			if err != nil {
				t.Fatalf("load %s: %s", entry, formatKernelLoadError(err))
			}
			defer col.Close()
			res, err := kernelSyscallProgramRun(t, col.Programs[entry])
			if err != nil || res != 0 {
				t.Fatalf("%s.Run = (%d, %v), want (0, nil)", entry, int32(res), err)
			}
		})
	}
}

func TestObjectsKptrOwnership(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectOwnership)
	btfPath := internal.WriteSyntheticKsockBTF(t)
	opts := &internal.Options{License: "GPL", EnableBTF: true, KernelBTF: btfPath}
	runCases(t, []testCase{
		{
			name:        "forbidden LSM socket_sendmsg",
			subject:     testenv.SubjectOwnership,
			src:         internal.ReadTestdataCase(t, "rejections", "kptr/forbidden_lsm_socket_sendmsg.go"),
			options:     opts,
			wantErrCode: diag.CodeCapability,
		},
		{
			name:        "non-sleepable XDP Write rejected",
			subject:     testenv.SubjectOwnership,
			src:         internal.ReadTestdataCase(t, "rejections", "kptr/non_sleepable_xdp_write_rejected.go"),
			options:     opts,
			wantErrCode: diag.CodeCapability,
		},
		{
			name:        "opaque KernelSocket allocation rejected",
			subject:     testenv.SubjectOwnership,
			source:      "testdata/objects.go",
			entry:       "KptrSetOpaqueKernelSocketRejected",
			kind:        ebpf.Syscall,
			options:     opts,
			wantErrCode: diag.CodeOwnership,
		},
		{
			name:        "local stack Kptr rejected",
			subject:     testenv.SubjectOwnership,
			source:      "testdata/objects.go",
			entry:       "KptrLocalSlotRejected",
			kind:        ebpf.Syscall,
			options:     opts,
			wantErrCode: diag.CodeOwnership,
		},
		{
			name:        "manual release plus defer rejected",
			subject:     testenv.SubjectOwnership,
			src:         internal.ReadTestdataCase(t, "rejections", "kptr/manual_release_plus_defer_rejected.go"),
			options:     opts,
			wantErrCode: diag.CodeOwnership,
		},
		{
			name:        "defer after transfer rejected",
			subject:     testenv.SubjectOwnership,
			src:         internal.ReadTestdataCase(t, "rejections", "kptr/defer_after_transfer_rejected.go"),
			options:     opts,
			wantErrCode: diag.CodeOwnership,
		},
		{
			name:        "discarded Swap old reference rejected",
			subject:     testenv.SubjectOwnership,
			src:         internal.ReadTestdataCase(t, "rejections", "kptr/discarded_swap_old_reference_rejected.go"),
			options:     opts,
			wantErrCode: diag.CodeOwnership,
		},
		{
			name:        "unsupported Acquire on local dynamic object Kptr",
			subject:     testenv.SubjectOwnership,
			src:         internal.ReadTestdataCase(t, "rejections", "kptr/unsupported_acquire_on_local_dynamic_object_kptr.go"),
			options:     opts,
			wantErrCode: diag.CodeOwnership,
		},
		{
			name:        "unsupported dynamic error type rejected",
			subject:     testenv.SubjectError,
			src:         internal.ReadTestdataCase(t, "rejections", "kptr/unsupported_dynamic_error_type_rejected.go"),
			options:     opts,
			wantErrCode: diag.CodeTypeLayout,
		},
	})
	requireKernelObjectIntegration(t)
	requireKernelKfuncs(t, "bpf_obj_new_impl", "bpf_obj_drop_impl")
	programs, _ := loadKernelKptrPackage(t)
	for run := 1; run <= 2; run++ {
		result, err := kernelSyscallProgramRun(t, programs["SetAndReplace"])
		if err != nil {
			t.Fatalf("execute Kptr.Set replacement %d: %v", run, err)
		}
		if result != 0 {
			t.Fatalf("Kptr.Set replacement %d returned %d, want 0", run, result)
		}
	}

	result, err := kernelSyscallProgramRun(t, programs["Clear"])
	if err != nil {
		t.Fatalf("execute Kptr.Clear against the populated map: %v", err)
	}
	if result != 0 {
		t.Fatalf("Kptr.Clear returned %d, want 0", result)
	}
	result, err = kernelSyscallProgramRun(t, programs["Clear"])
	if err != nil {
		t.Fatalf("execute Kptr.Clear against an empty map: %v", err)
	}
	if result != 0 {
		t.Fatalf("idempotent Kptr.Clear returned %d, want 0", result)
	}
}

func TestObjectsArenaAllocation(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectArena)
	requireKernelObjectIntegration(t)
	requireKernelKfuncs(t, "bpf_arena_alloc_pages", "bpf_arena_free_pages")

	collection := loadKernelObjectCollection(t, "internal/testdata/objects.go", "ArenaAllocateRelease", nil)
	result, err := kernelSyscallProgramRun(t, collection.Programs["ArenaAllocateRelease"])
	if err != nil {
		t.Fatalf("execute arena allocation and release: %v", err)
	}
	if result != 0 {
		t.Fatalf("arena program returned %d, want 0 after allocation and release", result)
	}
}

func requireKernelObjectIntegration(t *testing.T) {
	t.Helper()
	testenv.RequireKernel(t)
}

func requireKernelKfuncs(t *testing.T, names ...string) {
	t.Helper()
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		t.Fatalf("load kernel BTF for object ownership integration: %v", err)
	}
	for _, name := range names {
		var function *btf.Func
		if err := kernelTypes.TypeByName(name, &function); err != nil {
			if errors.Is(err, btf.ErrNotFound) {
				testenv.SkipUnsupported(t, name, "kernel does not expose required kfunc %s", name)
			}
			t.Fatalf("look up kernel kfunc %s: %v", name, err)
		}
	}
}

func loadKernelObjectCollection(t *testing.T, source, entry string, replacements map[string]*ebpf.Map) *ebpf.Collection {
	t.Helper()
	artifact := kernelProgramArtifact{source: source, entry: entry, kind: ebpf.Syscall}
	object, err := kernelTestObject(t, artifact, &internal.Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile %s object: %v", entry, err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse %s ELF and BTF: %v", entry, err)
	}
	testenv.RecordCollection(t, spec)
	collection, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{MapReplacements: replacements})
	testenv.RecordVerifierOutcome(t, err)
	if err != nil {
		var verifierError *ebpf.VerifierError
		if errors.As(err, &verifierError) {
			if kfunc := internal.DeniedKernelKfunc(verifierError); kfunc != "" {
				testenv.SkipUnsupported(t, "syscall-kfunc-denied", "kernel BTF exposes %s but the verifier does not permit it from a sleepable syscall program\nfull verifier log:\n%s", kfunc, strings.Join(verifierError.Log, "\n"))
			}
			if entry == "ArenaAllocateRelease" && internal.VerifierHasUntypedArenaReturn(verifierError) {
				testenv.SkipUnsupported(t, "arena-pointer", "kernel exposes arena kfuncs but the verifier does not classify bpf_arena_alloc_pages as an arena pointer\nfull verifier log:\n%s", strings.Join(verifierError.Log, "\n"))
			}
			t.Fatalf("load %s object into kernel: %s", entry, formatKernelLoadError(err))
		}
	}
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel rejected the enabled object integration load: %v", err)
	}
	if err != nil {
		t.Fatalf("load %s object into kernel: %v", entry, err)
	}
	t.Cleanup(func() { collection.Close() })
	if collection.Programs[entry] == nil {
		t.Fatalf("loaded collection has no program %q", entry)
	}
	return collection
}

func kernelSyscallProgramRun(t *testing.T, program *ebpf.Program) (uint32, error) {
	t.Helper()
	return testenv.ProgramRun(t, program, &ebpf.RunOptions{Context: uint64(0)})
}

func requireKernelKsockSupport(t *testing.T) {
	t.Helper()
	requireKernelObjectIntegration(t)
	requireKernelKfuncs(t, "bpf_ksock_create", "bpf_ksock_connect", "bpf_ksock_acquire", "bpf_ksock_send", "bpf_ksock_release", "bpf_rcu_read_lock", "bpf_rcu_read_unlock")
}

type ksockPorts struct {
	UDP4     uint16
	Empty    uint16
	LSM1     uint16
	LSM2     uint16
	Pin      uint16
	Global   uint16
	Defer    uint16
	Swap     uint16
	SlogJSON uint16
	SlogText uint16
}

type ksockBundle struct {
	raw     []byte
	spec    *ebpf.CollectionSpec
	entries []string
}

var compiledKsockBundle = sync.OnceValues(func() (ksockBundle, error) {
	objs, err := internal.CompilePackageELFs("testdata", []string{"ksock.go"}, "", &internal.Options{
		License:    "GPL",
		EnableBTF:  true,
		EnableCORE: true,
	})
	if err != nil {
		return ksockBundle{}, err
	}
	if len(objs) != 1 {
		return ksockBundle{}, fmt.Errorf("CompilePackageELFs(ksock.go) returned %d objects, want 1", len(objs))
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		return ksockBundle{}, err
	}
	return ksockBundle{raw: objs[0].Object, spec: spec, entries: packageObjectEntries(objs[0])}, nil
})

func loadKsockPrograms(t *testing.T, vars map[string]any, keepProgs ...string) *ebpf.Collection {
	t.Helper()
	bundle, err := compiledKsockBundle()
	if err != nil {
		testenv.RecordCompileOutcome(t, testenv.CompileOutcomeError)
		t.Fatalf("CompilePackageELFs(ksock.go): %v", err)
	}
	testenv.RecordCompileOutcome(t, testenv.CompileOutcomeAccepted)
	testenv.RecordKernelObject(t, bundle.raw, bundle.entries...)
	testenv.RecordKernelObjectRoute(t, "object")
	testenv.RecordKernelObjectSource(t, "testdata/ksock.go")

	spec := bundle.spec.Copy()
	keep := make(map[string]bool, len(keepProgs))
	for _, name := range keepProgs {
		if spec.Programs[name] == nil {
			t.Fatalf("ksock.go spec missing program %q", name)
		}
		keep[name] = true
	}
	for name := range spec.Programs {
		if !keep[name] {
			delete(spec.Programs, name)
		}
	}
	for name, val := range vars {
		v := spec.Variables[name]
		if v == nil {
			t.Fatalf("ksock.go spec missing .rodata variable %q", name)
		}
		if err := v.Set(val); err != nil {
			t.Fatalf("VariableSpec(%s).Set(%v): %v", name, val, err)
		}
	}
	testenv.RecordCollection(t, spec)
	coll, err := ebpf.NewCollection(spec)
	testenv.RecordVerifierOutcome(t, err)
	if err != nil {
		var ve *ebpf.VerifierError
		if errors.As(err, &ve) {
			t.Fatalf("verifier rejected BPF collection:\n%+v", ve)
		}
		t.Fatalf("ebpf.NewCollection: %v", err)
	}
	t.Cleanup(coll.Close)
	return coll
}

func loadKernelFixturePackage(t *testing.T, dir, entry string, vars map[string]any, overlay ...map[string][]byte) *ebpf.Collection {
	t.Helper()
	opts := &internal.Options{
		License:    "GPL",
		EnableBTF:  true,
		EnableCORE: true,
	}
	if len(overlay) != 0 {
		opts.Overlay = overlay[0]
	}
	patterns := []string{"."}
	if strings.HasSuffix(dir, ".go") {
		patterns = []string{filepath.Base(dir)}
		dir = filepath.Dir(dir)
	}
	objs, err := internal.CompilePackageELFs(dir, patterns, entry, opts)
	if err != nil {
		testenv.RecordCompileOutcome(t, testenv.CompileOutcomeError)
		t.Fatalf("CompilePackageELFs(%s): %v", dir, err)
	}
	testenv.RecordCompileOutcome(t, testenv.CompileOutcomeAccepted)
	if len(objs) != 1 {
		t.Fatalf("CompilePackageELFs(%s) returned %d objects, want 1", dir, len(objs))
	}
	testenv.RecordKernelObject(t, objs[0].Object, packageObjectEntries(objs[0])...)
	testenv.RecordKernelObjectRoute(t, "object")
	testenv.RecordKernelObjectSource(t, dir)
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader(%s): %v", dir, err)
	}
	for name, val := range vars {
		v, ok := spec.Variables[name]
		if !ok || v == nil {
			t.Fatalf("fixture %s missing .rodata variable %q", dir, name)
		}
		if err := v.Set(val); err != nil {
			t.Fatalf("VariableSpec(%s).Set(%v): %v", name, val, err)
		}
	}
	testenv.RecordCollection(t, spec)
	coll, err := ebpf.NewCollection(spec)
	testenv.RecordVerifierOutcome(t, err)
	if err != nil {
		var ve *ebpf.VerifierError
		if errors.As(err, &ve) {
			t.Fatalf("verifier rejected BPF collection:\n%+v", ve)
		}
		t.Fatalf("ebpf.NewCollection: %v", err)
	}
	t.Cleanup(coll.Close)
	return coll
}

func TestObjectsKptrGlobal(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKptr)
	requireKernelKsockSupport(t)
	udpAddr, err := net.ResolveUDPAddr("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	conn, err := net.ListenUDP("udp4", udpAddr)
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := uint16(conn.LocalAddr().(*net.UDPAddr).Port)

	coll := loadKsockPrograms(t, map[string]any{"KsockCfg": ksockPorts{Global: port}}, "KptrGlobalCheckEmpty", "KptrGlobalInitAndVerify", "KptrGlobalClearSlot")
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KptrGlobalCheckEmpty"]); err != nil || res != 0 {
		t.Fatalf("KptrGlobalCheckEmpty() = (%d, %v), want (0, nil)", res, err)
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KptrGlobalInitAndVerify"]); err != nil || res != 0 {
		t.Fatalf("KptrGlobalInitAndVerify() = (%d, %v), want (0, nil)", res, err)
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KptrGlobalClearSlot"]); err != nil || res != 0 {
		t.Fatalf("KptrGlobalClearSlot() = (%d, %v), want (0, nil)", res, err)
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KptrGlobalCheckEmpty"]); err != nil || res != 0 {
		t.Fatalf("KptrGlobalCheckEmpty() after ClearSlot = (%d, %v), want (0, nil)", res, err)
	}
}

func TestObjectsKptrSwap(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKptr)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := uint16(conn.LocalAddr().(*net.UDPAddr).Port)

	coll := loadKsockPrograms(t, map[string]any{"KsockCfg": ksockPorts{Swap: port}}, "SwapLifecycle")
	if res, err := kernelSyscallProgramRun(t, coll.Programs["SwapLifecycle"]); err != nil || res != 0 {
		t.Fatalf("SwapLifecycle() = (%d, %v), want (0, nil)", res, err)
	}
}

func TestObjectsDeferredRelease(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectDefer)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := uint16(conn.LocalAddr().(*net.UDPAddr).Port)

	coll := loadKsockPrograms(t, map[string]any{"KsockCfg": ksockPorts{Defer: port}}, "KptrDeferSetup", "KptrDeferEarlyReturnAndLIFO")
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KptrDeferSetup"]); err != nil || res != 0 {
		t.Fatalf("KptrDeferSetup() = (%d, %v), want (0, nil)", res, err)
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KptrDeferEarlyReturnAndLIFO"]); err != nil || res != 0 {
		t.Fatalf("KptrDeferEarlyReturnAndLIFO() = (%d, %v), want (0, nil)", res, err)
	}
}

func TestKsockUDP4(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKernelSocket)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := uint16(conn.LocalAddr().(*net.UDPAddr).Port)

	coll := loadKsockPrograms(t, map[string]any{"KsockCfg": ksockPorts{UDP4: port}}, "RunUDP4")
	if res, err := kernelSyscallProgramRun(t, coll.Programs["RunUDP4"]); err != nil || res != 0 {
		t.Fatalf("RunUDP4() = (%d, %v), want (0, nil)", res, err)
	}
	_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
	buf := make([]byte, 64)
	n, _, err := conn.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("ReadFromUDP: %v", err)
	}
	want := []byte{1, 2, 3, 4, 5, 6, 7, 8}
	if !bytes.Equal(buf[:n], want) {
		t.Fatalf("UDP4 payload = %x (len %d), want %x", buf[:n], n, want)
	}
}

func TestKsockSlogJSONExport(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKernelSocket)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := uint16(conn.LocalAddr().(*net.UDPAddr).Port)

	coll := loadKsockPrograms(t, map[string]any{"KsockCfg": ksockPorts{SlogJSON: port}}, "KsockSlogJSONSetup", "KsockSlogJSONExport")
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockSlogJSONSetup"]); err != nil || res != 0 {
		t.Fatalf("KsockSlogJSONSetup() = (%d, %v), want (0, nil)", res, err)
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockSlogJSONExport"]); err != nil || res != 0 {
		t.Fatalf("KsockSlogJSONExport() = (%d, %v), want (0, nil)", res, err)
	}
	_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
	buf := make([]byte, 256)
	n, _, err := conn.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("ReadFromUDP: %v", err)
	}
	var wantBuf bytes.Buffer
	h := slog.NewJSONHandler(&wantBuf, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelWarn, "bind", 0)
	if err := h.Handle(context.Background(), r); err != nil {
		t.Fatalf("gc slog.JSONHandler.Handle: %v", err)
	}
	if !bytes.Equal(buf[:n], wantBuf.Bytes()) {
		t.Fatalf("UDP JSON payload = %q, want %q", buf[:n], wantBuf.Bytes())
	}
}

func TestKsockSlogTextExport(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKernelSocket)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := uint16(conn.LocalAddr().(*net.UDPAddr).Port)

	coll := loadKsockPrograms(t, map[string]any{"KsockCfg": ksockPorts{SlogText: port}}, "KsockSlogTextSetup", "KsockSlogTextExport")
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockSlogTextSetup"]); err != nil || res != 0 {
		t.Fatalf("KsockSlogTextSetup() = (%d, %v), want (0, nil)", res, err)
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockSlogTextExport"]); err != nil || res != 0 {
		t.Fatalf("KsockSlogTextExport() = (%d, %v), want (0, nil)", res, err)
	}
	_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
	buf := make([]byte, 256)
	n, _, err := conn.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("ReadFromUDP: %v", err)
	}
	var wantBuf bytes.Buffer
	h := slog.NewTextHandler(&wantBuf, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelInfo, "event", 0)
	if err := h.Handle(context.Background(), r); err != nil {
		t.Fatalf("gc slog.TextHandler.Handle: %v", err)
	}
	if !bytes.Equal(buf[:n], wantBuf.Bytes()) {
		t.Fatalf("UDP Text payload = %q, want %q", buf[:n], wantBuf.Bytes())
	}
}

func TestKsockUDP6(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKernelSocket)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp6", &net.UDPAddr{IP: net.IPv6loopback, Port: 0})
	if err != nil {
		testenv.SkipUnavailable(t, "IPv6 loopback unavailable in VM: %v", err)
	}
	defer conn.Close()
	port := uint16(conn.LocalAddr().(*net.UDPAddr).Port)

	coll := loadKernelFixturePackage(t, "testdata/objects.go", "RunUDP6", map[string]any{"KsockUDP6Port": port})
	if res, err := kernelSyscallProgramRun(t, coll.Programs["RunUDP6"]); err != nil || res != 0 {
		t.Fatalf("RunUDP6() = (%d, %v), want (0, nil)", res, err)
	}
	_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
	buf := make([]byte, 64)
	n, _, err := conn.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("ReadFromUDP(v6): %v", err)
	}
	want := []byte{0xde, 0xad, 0xbe, 0xef}
	if !bytes.Equal(buf[:n], want) {
		t.Fatalf("UDP6 payload = %x (len %d), want %x", buf[:n], n, want)
	}
}

func TestKsockInitFailure(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKernelSocket)
	requireKernelKsockSupport(t)
	coll := loadKernelFixturePackage(t, "testdata/objects.go", "KsockInvalidAddr", nil)
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockInvalidAddr"]); err != nil || res != 0 {
		t.Fatalf("KsockInvalidAddr() = (%d, %v), want (0, nil)", res, err)
	}
}

func TestKsockInvalidAddrReturnErr(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKernelSocket)
	requireKernelKsockSupport(t)
	const name = "KsockInvalidAddrReturnErr"
	coll := loadKernelFixturePackage(t, "testdata/objects.go", name, nil)
	res, err := kernelSyscallProgramRun(t, coll.Programs[name])
	if err != nil {
		t.Fatal(err)
	}
	if got, want := int32(res), -int32(unix.EINVAL); got != want {
		t.Fatalf("%s() = %d, want %d", name, got, want)
	}
}

func TestKsockSetupReturnErr(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKernelSocket)
	requireKernelKsockSupport(t)
	conn1, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn1.Close()
	port1 := uint16(conn1.LocalAddr().(*net.UDPAddr).Port)

	conn2, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn2.Close()
	port2 := uint16(conn2.LocalAddr().(*net.UDPAddr).Port)

	type dstCfg struct {
		IP   [4]byte
		Port uint16
	}
	coll := loadKsockPrograms(t, nil, "KsockSetupReturnErr", "KsockSetupSend")
	dstMap := coll.Maps["KsockSetupDst"]
	if dstMap == nil {
		t.Fatalf("missing KsockSetupDst map")
	}

	// Valid setup returns 0 and publishes a working UDP socket.
	if err := dstMap.Update(uint32(0), dstCfg{IP: [4]byte{127, 0, 0, 1}, Port: port1}, ebpf.UpdateAny); err != nil {
		t.Fatal(err)
	}
	res, err := kernelSyscallProgramRun(t, coll.Programs["KsockSetupReturnErr"])
	if err != nil {
		t.Fatal(err)
	}
	if int32(res) != 0 {
		t.Fatalf("KsockSetupReturnErr(valid1) = %d, want 0", int32(res))
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockSetupSend"]); err != nil || int32(res) != 0 {
		t.Fatalf("KsockSetupSend(1) = (%d, %v), want (0, nil)", int32(res), err)
	}
	_ = conn1.SetReadDeadline(time.Now().Add(2 * time.Second))
	buf := make([]byte, 16)
	n, _, err := conn1.ReadFromUDP(buf)
	if err != nil || string(buf[:n]) != "ping" {
		t.Fatalf("conn1 ReadFromUDP = (%q, %v), want %q", string(buf[:n]), err, "ping")
	}

	// Invalid destination returns -EINVAL and leaves the published socket unchanged.
	if err := dstMap.Update(uint32(0), dstCfg{}, ebpf.UpdateAny); err != nil {
		t.Fatal(err)
	}
	res, err = kernelSyscallProgramRun(t, coll.Programs["KsockSetupReturnErr"])
	if err != nil {
		t.Fatal(err)
	}
	if got, want := int32(res), -int32(unix.EINVAL); got != want {
		t.Fatalf("KsockSetupReturnErr(invalid) = %d, want %d", got, want)
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockSetupSend"]); err != nil || int32(res) != 0 {
		t.Fatalf("KsockSetupSend(after invalid) = (%d, %v), want (0, nil)", int32(res), err)
	}
	_ = conn1.SetReadDeadline(time.Now().Add(2 * time.Second))
	n, _, err = conn1.ReadFromUDP(buf)
	if err != nil || string(buf[:n]) != "ping" {
		t.Fatalf("conn1 ReadFromUDP(after invalid) = (%q, %v), want %q", string(buf[:n]), err, "ping")
	}

	// Replacement with a second valid destination returns 0 and swaps cleanly.
	if err := dstMap.Update(uint32(0), dstCfg{IP: [4]byte{127, 0, 0, 1}, Port: port2}, ebpf.UpdateAny); err != nil {
		t.Fatal(err)
	}
	res, err = kernelSyscallProgramRun(t, coll.Programs["KsockSetupReturnErr"])
	if err != nil {
		t.Fatal(err)
	}
	if int32(res) != 0 {
		t.Fatalf("KsockSetupReturnErr(valid2) = %d, want 0", int32(res))
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockSetupSend"]); err != nil || int32(res) != 0 {
		t.Fatalf("KsockSetupSend(2) = (%d, %v), want (0, nil)", int32(res), err)
	}
	_ = conn2.SetReadDeadline(time.Now().Add(2 * time.Second))
	n, _, err = conn2.ReadFromUDP(buf)
	if err != nil || string(buf[:n]) != "ping" {
		t.Fatalf("conn2 ReadFromUDP = (%q, %v), want %q", string(buf[:n]), err, "ping")
	}
}

func TestProbeReadUserNullReturnErr(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectError)
	requireKernelObjectIntegration(t)
	for _, name := range []string{"ProbeReadUserNullReturnErr", "ProbeReadUserWrappedReturnErr"} {
		t.Run(name, func(t *testing.T) {
			coll := loadKernelFixturePackage(t, "testdata/objects.go", name, nil)
			res, err := kernelSyscallProgramRun(t, coll.Programs[name])
			if err != nil {
				t.Fatal(err)
			}
			if got, want := int32(res), -int32(unix.EFAULT); got != want {
				t.Fatalf("%s() = %d, want %d", name, got, want)
			}
		})
	}
}

func TestKsockEmptyPayload(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKernelSocket)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := uint16(conn.LocalAddr().(*net.UDPAddr).Port)

	coll := loadKsockPrograms(t, map[string]any{"KsockCfg": ksockPorts{Empty: port}}, "KsockSendEmpty")
	res, err := kernelSyscallProgramRun(t, coll.Programs["KsockSendEmpty"])
	if err != nil {
		t.Fatalf("KsockSendEmpty() err = %v", err)
	}
	if res != 0 && int32(res) != -int32(unix.EIO) {
		t.Fatalf("KsockSendEmpty() = %d, want 0 (zero-len datagram accepted) or -EIO (explicit kernel error)", res)
	}
	if res == 0 {
		_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
		buf := make([]byte, 16)
		n, _, err := conn.ReadFromUDP(buf)
		if err != nil {
			t.Fatalf("ReadFromUDP(empty): %v", err)
		}
		if n != 0 {
			t.Fatalf("empty datagram len = %d, want 0", n)
		}
	}
}

func TestKsockLSMExport(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKernelSocket)
	requireKernelKsockSupport(t)
	conn1, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn1.Close()
	port1 := uint16(conn1.LocalAddr().(*net.UDPAddr).Port)

	conn2, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn2.Close()
	port2 := uint16(conn2.LocalAddr().(*net.UDPAddr).Port)

	coll := loadKsockPrograms(t, map[string]any{
		"KsockCfg": ksockPorts{LSM1: port1, LSM2: port2},
	}, "KsockLSMInit1", "KsockLSMInit2", "KsockLSMDisable", "KsockLSMAuditBind")

	// Attach sleepable LSM socket_bind.
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["KsockLSMAuditBind"]})
	if err != nil {
		t.Fatalf("AttachLSM(KsockLSMAuditBind): %v", err)
	}
	defer lsmLink.Close()

	// Point KsockLSMSock at collector 1.
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockLSMInit1"]); err != nil || res != 0 {
		t.Fatalf("KsockLSMInit1() = (%d, %v), want (0, nil)", res, err)
	}

	// Trigger socket_bind on a separate socket.
	ln, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("stimulus net.Listen: %v", err)
	}
	ln.Close()

	_ = conn1.SetReadDeadline(time.Now().Add(2 * time.Second))
	buf := make([]byte, 64)
	n, _, err := conn1.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("collector1 ReadFromUDP: %v", err)
	}
	if n != 20 {
		t.Fatalf("collector1 payload len = %d, want 20", n)
	}
	gotPID := binary.BigEndian.Uint32(buf[8:12])
	if gotPID != uint32(os.Getpid()) {
		t.Logf("observed PID=%d (test PID=%d)", gotPID, os.Getpid())
	}

	// Reconfigure KsockLSMSock to collector 2.
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockLSMInit2"]); err != nil || res != 0 {
		t.Fatalf("KsockLSMInit2() = (%d, %v), want (0, nil)", res, err)
	}
	ln2, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("stimulus2 net.Listen: %v", err)
	}
	ln2.Close()

	_ = conn2.SetReadDeadline(time.Now().Add(2 * time.Second))
	n2, _, err := conn2.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("collector2 ReadFromUDP: %v", err)
	}
	if n2 != 20 {
		t.Fatalf("collector2 payload len = %d, want 20", n2)
	}

	// Disable KsockLSMSock and verify no further datagrams arrive.
	if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockLSMDisable"]); err != nil || res != 0 {
		t.Fatalf("KsockLSMDisable() = (%d, %v), want (0, nil)", res, err)
	}
	ln3, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("stimulus3 net.Listen: %v", err)
	}
	ln3.Close()
	_ = conn2.SetReadDeadline(time.Now().Add(150 * time.Millisecond))
	if n3, _, err := conn2.ReadFromUDP(buf); err == nil {
		t.Fatalf("expected no datagram after KsockLSMDisable, got %d bytes", n3)
	}
}

func TestKsockPinnedLifecycle(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectKernelSocket)
	if os.Getenv("RURAQ_PINNED_BOOTSTRAP_CHILD") == "1" {
		// Child bootstrap process: load precompiled ELF, init transport, pin map + LSM link, then exit.
		pinDir := os.Getenv("RURAQ_PIN_DIR")
		elfPath := os.Getenv("RURAQ_PINNED_ELF_PATH")
		raw, err := os.ReadFile(elfPath)
		if err != nil {
			t.Fatalf("child read ELF %s: %v", elfPath, err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(raw))
		if err != nil {
			t.Fatalf("child LoadCollectionSpecFromReader: %v", err)
		}
		for name := range spec.Programs {
			if name != "KsockPinInit" && name != "KsockPinAuditBind" {
				delete(spec.Programs, name)
			}
		}
		if portStr := os.Getenv("RURAQ_KSOCK_PIN_PORT"); portStr != "" {
			portVal, err := strconv.ParseUint(portStr, 10, 16)
			if err != nil {
				t.Fatalf("child parse RURAQ_KSOCK_PIN_PORT %q: %v", portStr, err)
			}
			if err := spec.Variables["KsockCfg"].Set(ksockPorts{Pin: uint16(portVal)}); err != nil {
				t.Fatalf("child VariableSpec(KsockCfg).Set(%d): %v", portVal, err)
			}
		}
		coll, err := ebpf.NewCollection(spec)
		if err != nil {
			var ve *ebpf.VerifierError
			if errors.As(err, &ve) {
				t.Fatalf("child verifier rejected BPF collection:\n%+v", ve)
			}
			t.Fatalf("child ebpf.NewCollection: %v", err)
		}
		defer coll.Close()
		if res, err := kernelSyscallProgramRun(t, coll.Programs["KsockPinInit"]); err != nil || res != 0 {
			t.Fatalf("child KsockPinInit() = (%d, %v)", res, err)
		}
		if err := coll.Maps["KsockPinSock"].Pin(filepath.Join(pinDir, "transport_map")); err != nil {
			t.Fatalf("pin KsockPinSock map: %v", err)
		}
		lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["KsockPinAuditBind"]})
		if err != nil {
			t.Fatalf("child AttachLSM: %v", err)
		}
		if err := lsmLink.Pin(filepath.Join(pinDir, "audit_bind_link")); err != nil {
			lsmLink.Close()
			t.Fatalf("pin LSM link: %v", err)
		}
		lsmLink.Close()
		return
	}

	requireKernelKsockSupport(t)
	if _, err := os.Stat("/sys/fs/bpf"); err != nil {
		testenv.SkipUnavailable(t, "bpffs unavailable at /sys/fs/bpf: %v", err)
	}
	pinDir, err := os.MkdirTemp("/sys/fs/bpf", "ruraq-ksock-pin-*")
	if err != nil {
		testenv.SkipUnavailable(t, "cannot create pin directory in /sys/fs/bpf: %v", err)
	}
	defer func() {
		_ = os.Remove(filepath.Join(pinDir, "audit_bind_link"))
		_ = os.Remove(filepath.Join(pinDir, "transport_map"))
		_ = os.RemoveAll(pinDir)
	}()

	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := conn.LocalAddr().(*net.UDPAddr).Port

	bundle, err := compiledKsockBundle()
	if err != nil {
		testenv.RecordCompileOutcome(t, testenv.CompileOutcomeError)
		t.Fatalf("CompilePackageELFs(ksock.go) failed: %v", err)
	}
	testenv.RecordCompileOutcome(t, testenv.CompileOutcomeAccepted)
	testenv.RecordKernelObject(t, bundle.raw, bundle.entries...)
	testenv.RecordKernelObjectRoute(t, "object")
	testenv.RecordKernelObjectSource(t, "testdata/ksock.go")
	testenv.RecordCollection(t, bundle.spec)
	elfPath := filepath.Join(t.TempDir(), "pinned.o")
	if err := os.WriteFile(elfPath, bundle.raw, 0o600); err != nil {
		t.Fatalf("write pinned ELF: %v", err)
	}
	t.Setenv("RURAQ_KSOCK_PIN_PORT", strconv.Itoa(port))

	// Spawn separate bootstrap child process and wait for it to EXIT completely.
	cmd := exec.Command(os.Args[0], "-test.run=^TestKsockPinnedLifecycle$", "-test.v")
	cmd.Env = append(os.Environ(),
		"RURAQ_PINNED_BOOTSTRAP_CHILD=1",
		"RURAQ_PIN_DIR="+pinDir,
		"RURAQ_PINNED_ELF_PATH="+elfPath,
	)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("bootstrap child failed: %v\n%s", err, out)
	}
	testenv.RecordVerifierOutcome(t, nil)

	// Bootstrap child has exited (no FDs left). Stimulate socket_bind from parent.
	ln, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("stimulus net.Listen: %v", err)
	}
	ln.Close()

	_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
	buf := make([]byte, 64)
	n, _, err := conn.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("collector ReadFromUDP after bootstrap exit: %v", err)
	}
	if n != 20 {
		t.Fatalf("pinned lifecycle payload len = %d, want 20", n)
	}

	// Teardown: remove pins and verify attachment ceases.
	_ = os.Remove(filepath.Join(pinDir, "audit_bind_link"))
	_ = os.Remove(filepath.Join(pinDir, "transport_map"))
	// Drain any queued packets.
	for {
		_ = conn.SetReadDeadline(time.Now().Add(50 * time.Millisecond))
		if _, _, err := conn.ReadFromUDP(buf); err != nil {
			break
		}
	}
	ln2, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("post-teardown net.Listen: %v", err)
	}
	ln2.Close()
	_ = conn.SetReadDeadline(time.Now().Add(150 * time.Millisecond))
	if n2, _, err := conn.ReadFromUDP(buf); err == nil {
		t.Fatalf("expected no datagram after unpinning, got %d bytes", n2)
	}
}

func requireKernelFileDynptrSupport(t *testing.T) {
	t.Helper()
	requireKernelObjectIntegration(t)
	requireKernelKfuncs(t, "bpf_dynptr_from_file", "bpf_dynptr_file_discard")
}

// copySelfWithTrailer creates a temporary copy of the running test binary with
// optional appended or sparse-extended trailer bytes. Because ELF loaders only
// map PT_LOAD segments, the resulting file remains a valid executable.
func copySelfWithTrailer(t *testing.T, sparseOffset int64, trailer []byte) (path string, totalSize int64) {
	t.Helper()
	src, err := os.Open(os.Args[0])
	if err != nil {
		t.Fatalf("open self %q: %v", os.Args[0], err)
	}
	defer src.Close()

	path = filepath.Join(t.TempDir(), "probe.elf")
	dst, err := os.OpenFile(path, os.O_CREATE|os.O_RDWR|os.O_TRUNC, 0o755)
	if err != nil {
		t.Fatalf("create probe binary: %v", err)
	}
	defer dst.Close()

	baseSize, err := io.Copy(dst, src)
	if err != nil {
		t.Fatalf("copy self binary: %v", err)
	}
	if sparseOffset > 0 {
		if sparseOffset <= baseSize {
			t.Fatalf("sparseOffset %d must exceed base binary size %d", sparseOffset, baseSize)
		}
		if _, err := dst.WriteAt(trailer, sparseOffset); err != nil {
			t.Fatalf("WriteAt sparse trailer: %v", err)
		}
		totalSize = sparseOffset + int64(len(trailer))
	} else if len(trailer) > 0 {
		if _, err := dst.Write(trailer); err != nil {
			t.Fatalf("write trailer: %v", err)
		}
		totalSize = baseSize + int64(len(trailer))
	} else {
		totalSize = baseSize
	}
	if err := dst.Close(); err != nil {
		t.Fatalf("close probe binary: %v", err)
	}
	return path, totalSize
}

func runNoopProbeExec(path string) error {
	cmd := exec.Command(path, "-test.run=^$")
	return cmd.Run()
}

func TestFileReaderReadAt(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectFile)
	btfSpec := internal.WriteSyntheticFileReaderBTF(t, nil)
	baseOpts := func(license string, spec *btf.Spec) *internal.Options {
		if license == "" {
			license = "GPL"
		}
		if spec == nil {
			spec = btfSpec
		}
		return &internal.Options{License: license, EnableBTF: true, EnableCORE: true, KernelBTF: spec}
	}
	runCases(t, []testCase{
		{
			name:        "non_sleepable_lsm",
			subject:     testenv.SubjectFile,
			entry:       "Bad",
			src:         internal.ReadTestdataCase(t, "rejections", "filereader/non_sleepable_lsm.go"),
			srcFile:     "main.go",
			options:     baseOpts("", nil),
			wantErrCode: diag.CodeCapability,
		},
		{
			name:        "wrong_lsm_hook",
			subject:     testenv.SubjectFile,
			entry:       "Bad",
			src:         internal.ReadTestdataCase(t, "rejections", "filereader/wrong_lsm_hook.go"),
			srcFile:     "main.go",
			options:     baseOpts("", nil),
			wantErrCode: diag.CodeCapability,
		},
		{
			name:        "allocate_binary_parameters",
			subject:     testenv.SubjectFile,
			entry:       "Bad",
			src:         internal.ReadTestdataCase(t, "rejections", "filereader/allocate_binary_parameters.go"),
			srcFile:     "main.go",
			options:     baseOpts("", nil),
			wantErrCode: diag.CodeUnsupported,
		},
		{
			name:        "escape_reader_to_global",
			subject:     testenv.SubjectFile,
			entry:       "Bad",
			src:         internal.ReadTestdataCase(t, "rejections", "filereader/escape_reader_to_global.go"),
			srcFile:     "main.go",
			options:     baseOpts("", nil),
			wantErrCode: diag.CodeTypeLayout,
		},
		{
			name:        "ambiguous_reader_interface_param",
			subject:     testenv.SubjectFile,
			entry:       "Bad",
			src:         internal.ReadTestdataCase(t, "rejections", "filereader/ambiguous_reader_interface_param.go"),
			srcFile:     "main.go",
			options:     baseOpts("", nil),
			wantErrCode: diag.CodeUnsupported,
		},
		{
			name:        "non_gpl_license",
			subject:     testenv.SubjectFile,
			entry:       "Bad",
			src:         internal.ReadTestdataCase(t, "rejections", "filereader/non_gpl_license.go"),
			srcFile:     "main.go",
			options:     baseOpts("Proprietary", nil),
			wantErrCode: diag.CodeCapability,
		},
		{
			name:    "missing_from_file_btf",
			subject: testenv.SubjectFile,
			entry:   "Bad",
			src:     internal.ReadTestdataCase(t, "rejections", "filereader/missing_from_file_btf.go"),
			srcFile: "main.go",
			options: baseOpts("", internal.WriteSyntheticFileReaderBTF(t, func(types *[]btf.Type) {
				filtered := (*types)[:0]
				for _, typ := range *types {
					if fn, ok := typ.(*btf.Func); ok && fn.Name == "bpf_dynptr_from_file" {
						continue
					}
					filtered = append(filtered, typ)
				}
				*types = filtered
			})),
			wantErrCode: diag.CodeCapability,
		},
		{
			name:    "wrong_dynptr_size_btf",
			subject: testenv.SubjectFile,
			entry:   "Bad",
			src:     internal.ReadTestdataCase(t, "rejections", "filereader/wrong_dynptr_size_btf.go"),
			srcFile: "main.go",
			options: baseOpts("", internal.WriteSyntheticFileReaderBTF(t, func(types *[]btf.Type) {
				for _, typ := range *types {
					if st, ok := typ.(*btf.Struct); ok && st.Name == "bpf_dynptr" {
						st.Size = 8
					}
				}
			})),
			wantErrCode: diag.CodeTypeLayout,
		},
		{
			name:    "missing_discard_btf",
			subject: testenv.SubjectFile,
			entry:   "Bad",
			src:     internal.ReadTestdataCase(t, "rejections", "filereader/missing_discard_btf.go"),
			srcFile: "main.go",
			options: baseOpts("", internal.WriteSyntheticFileReaderBTF(t, func(types *[]btf.Type) {
				filtered := (*types)[:0]
				for _, typ := range *types {
					if fn, ok := typ.(*btf.Func); ok && fn.Name == "bpf_dynptr_file_discard" {
						continue
					}
					filtered = append(filtered, typ)
				}
				*types = filtered
			})),
			wantErrCode: diag.CodeCapability,
		},
		{
			name:        "unbounded_destination_slice",
			subject:     testenv.SubjectFile,
			entry:       "Bad",
			src:         internal.ReadTestdataCase(t, "rejections", "filereader/unbounded_destination_slice.go"),
			srcFile:     "main.go",
			options:     baseOpts("", nil),
			wantErrCode: diag.CodeBounds,
		},
		{
			name:        "escape_reader_to_ringbuf",
			subject:     testenv.SubjectFile,
			entry:       "Bad",
			src:         internal.ReadTestdataCase(t, "rejections", "filereader/escape_reader_to_ringbuf.go"),
			srcFile:     "main.go",
			options:     baseOpts("", nil),
			wantErrCode: diag.CodeTypeLayout,
		},
	})
	requireKernelFileDynptrSupport(t)

	trailer := []byte("RURAQREAD")
	binPath, totalSize := copySelfWithTrailer(t, 0, trailer)
	trailerOff := totalSize - int64(len(trailer))

	coll := loadKernelFixturePackage(t, "testdata", "CheckRead", map[string]any{"FileReadTrailerOff": trailerOff})
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["CheckRead"]})
	if err != nil {
		t.Fatalf("AttachLSM CheckRead: %v", err)
	}
	defer lsmLink.Close()

	if err := runNoopProbeExec(binPath); err != nil {
		t.Fatalf("runNoopProbeExec: %v", err)
	}
	var gotHdr, gotTail, gotFlag uint64
	if err := coll.Maps["FileReadResults"].Lookup(uint32(0), &gotHdr); err != nil {
		t.Fatal(err)
	}
	if err := coll.Maps["FileReadResults"].Lookup(uint32(1), &gotTail); err != nil {
		t.Fatal(err)
	}
	if err := coll.Maps["FileReadResults"].Lookup(uint32(2), &gotFlag); err != nil {
		t.Fatal(err)
	}
	wantHdr := uint64(binary.LittleEndian.Uint32([]byte{0x7f, 'E', 'L', 'F'}))
	wantTail := binary.LittleEndian.Uint64(trailer)
	if gotFlag != 1 || gotHdr != wantHdr || gotTail != wantTail {
		t.Fatalf("got (flag=%d, hdr=%#x, tail=%#x), want (1, %#x, %#x)", gotFlag, gotHdr, gotTail, wantHdr, wantTail)
	}
}

func TestFileReaderEOF(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStdlibIO)
	requireKernelFileDynptrSupport(t)

	trailer := []byte("END!")
	binPath, totalSize := copySelfWithTrailer(t, 0, trailer)
	partialOff := totalSize - 4

	coll := loadKernelFixturePackage(t, "testdata", "CheckEOF", map[string]any{
		"FileEOFPartialOff": partialOff,
		"FileEOFExactOff":   totalSize,
		"FileEOFPastOff":    totalSize + 64,
	})
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["CheckEOF"]})
	if err != nil {
		t.Fatalf("AttachLSM CheckEOF: %v", err)
	}
	defer lsmLink.Close()

	if err := runNoopProbeExec(binPath); err != nil {
		t.Fatalf("runNoopProbeExec: %v", err)
	}
	var gotWord, gotFlag uint64
	if err := coll.Maps["FileEOFResults"].Lookup(uint32(0), &gotWord); err != nil {
		t.Fatal(err)
	}
	if err := coll.Maps["FileEOFResults"].Lookup(uint32(1), &gotFlag); err != nil {
		t.Fatal(err)
	}
	wantWord := uint64(binary.LittleEndian.Uint32(trailer))
	if gotFlag != 1 || gotWord != wantWord {
		t.Fatalf("EOF check got (flag=%d, word=%#x), want (1, %#x)", gotFlag, gotWord, wantWord)
	}
}

func TestFileReaderOffset64(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectFile)
	requireKernelFileDynptrSupport(t)

	// Sparse offset strictly above 4 GiB to prove 64-bit offsets do not wrap to 32-bit.
	const highOffset int64 = (1 << 32) + 4096
	trailer := []byte("HIGH64OK")
	binPath, _ := copySelfWithTrailer(t, highOffset, trailer)

	coll := loadKernelFixturePackage(t, "testdata", "CheckOffset64", map[string]any{"FileOffset64High": highOffset})
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["CheckOffset64"]})
	if err != nil {
		t.Fatalf("AttachLSM CheckOffset64: %v", err)
	}
	defer lsmLink.Close()

	if err := runNoopProbeExec(binPath); err != nil {
		t.Fatalf("runNoopProbeExec sparse >4GiB: %v", err)
	}
	var gotVal, gotFlag uint64
	if err := coll.Maps["FileOff64Res"].Lookup(uint32(0), &gotVal); err != nil {
		t.Fatal(err)
	}
	if err := coll.Maps["FileOff64Res"].Lookup(uint32(1), &gotFlag); err != nil {
		t.Fatal(err)
	}
	wantVal := binary.LittleEndian.Uint64(trailer)
	if gotFlag != 1 || gotVal != wantVal {
		t.Fatalf("64-bit offset read got (flag=%d, val=%#x), want (1, %#x)", gotFlag, gotVal, wantVal)
	}
}

func TestFileReaderPageBoundary(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectFile)
	requireKernelFileDynptrSupport(t)

	binPath, _ := copySelfWithTrailer(t, 0, nil)
	// Read 16 bytes straddling the 4096-byte page boundary (offset 4088..4104)
	// directly in userspace as the reference oracle.
	f, err := os.Open(binPath)
	if err != nil {
		t.Fatal(err)
	}
	var want [16]byte
	if _, err := f.ReadAt(want[:], 4088); err != nil {
		f.Close()
		t.Fatalf("oracle ReadAt(4088): %v", err)
	}
	f.Close()

	coll := loadKernelFixturePackage(t, "testdata", "CheckPageBoundary", nil)
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["CheckPageBoundary"]})
	if err != nil {
		t.Fatalf("AttachLSM CheckPageBoundary: %v", err)
	}
	defer lsmLink.Close()

	if err := runNoopProbeExec(binPath); err != nil {
		t.Fatalf("runNoopProbeExec: %v", err)
	}
	var got0, got1, gotFlag uint64
	_ = coll.Maps["FilePageRes"].Lookup(uint32(0), &got0)
	_ = coll.Maps["FilePageRes"].Lookup(uint32(1), &got1)
	_ = coll.Maps["FilePageRes"].Lookup(uint32(2), &gotFlag)
	want0 := binary.LittleEndian.Uint64(want[:8])
	want1 := binary.LittleEndian.Uint64(want[8:16])
	if gotFlag != 1 || got0 != want0 || got1 != want1 {
		t.Fatalf("page boundary got (%d, %#x, %#x), want (1, %#x, %#x)", gotFlag, got0, got1, want0, want1)
	}
}

func TestFileReaderSharedParser(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStdlibIO)
	requireKernelFileDynptrSupport(t)

	binPath, _ := copySelfWithTrailer(t, 0, nil)

	files := map[string]string{
		"binaryinspect/elf.go": internal.ReadTestdataCase(t, "packages", "filereader/binaryinspect/elf.go"),
		"main.go":              internal.ReadTestdataCase(t, "packages", "filereader/kernel_main.go"),
	}
	dir := internal.WriteTempRuraqModule(t, files)
	coll := loadKernelFixturePackage(t, dir, "", nil)
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["CheckExec"]})
	if err != nil {
		t.Fatalf("AttachLSM CheckExec: %v", err)
	}
	defer lsmLink.Close()

	if err := runNoopProbeExec(binPath); err != nil {
		t.Fatalf("runNoopProbeExec: %v", err)
	}
	var observed uint64
	if err := coll.Maps["Observed"].Lookup(uint32(0), &observed); err != nil {
		t.Fatal(err)
	}
	if observed != 1 {
		t.Fatalf("Observed[0] = %d, want 1", observed)
	}
}

func TestFileReaderExecVerdict(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectFile)
	requireKernelFileDynptrSupport(t)

	allowPath, allowSize := copySelfWithTrailer(t, 0, []byte("ALLOWOK!"))
	denyPath, denySize := copySelfWithTrailer(t, 0, []byte("DENYME!!"))
	allowOff := allowSize - 8
	denyOff := denySize - 8

	coll := loadKernelFixturePackage(t, "testdata", "GateExec", map[string]any{
		"ExecDenyOff":  denyOff,
		"ExecDenyTag":  binary.LittleEndian.Uint64([]byte("DENYME!!")),
		"ExecAllowOff": allowOff,
		"ExecAllowTag": binary.LittleEndian.Uint64([]byte("ALLOWOK!")),
	})
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["GateExec"]})
	if err != nil {
		t.Fatalf("AttachLSM GateExec: %v", err)
	}
	defer lsmLink.Close()

	if err := runNoopProbeExec(allowPath); err != nil {
		t.Fatalf("allowed binary failed to exec: %v", err)
	}
	if err := runNoopProbeExec(denyPath); err == nil {
		t.Fatal("denied binary unexpectedly succeeded")
	} else if !errors.Is(err, unix.EACCES) {
		t.Fatalf("denied binary error = %v, want EACCES", err)
	}
	var deniedCount, allowedCount uint64
	_ = coll.Maps["ExecCounts"].Lookup(uint32(0), &deniedCount)
	_ = coll.Maps["ExecCounts"].Lookup(uint32(1), &allowedCount)
	if deniedCount != 1 || allowedCount != 1 {
		t.Fatalf("ExecCounts = (denied=%d, allowed=%d), want (1, 1)", deniedCount, allowedCount)
	}
}

func TestFileReaderRepeated(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectFile)
	requireKernelFileDynptrSupport(t)

	binPath, _ := copySelfWithTrailer(t, 0, nil)
	coll := loadKernelFixturePackage(t, "testdata", "CheckRepeated", nil)
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["CheckRepeated"]})
	if err != nil {
		t.Fatalf("AttachLSM CheckRepeated: %v", err)
	}
	defer lsmLink.Close()

	for range 5 {
		if err := runNoopProbeExec(binPath); err != nil {
			t.Fatalf("repeated exec failed: %v", err)
		}
	}
	var hits uint64
	if err := coll.Maps["FileRepHits"].Lookup(uint32(0), &hits); err != nil {
		t.Fatal(err)
	}
	if hits < 5 {
		t.Fatalf("FileRepHits = %d, want >= 5", hits)
	}
}

func TestFileReaderSocketExport(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectFile)
	requireKernelFileDynptrSupport(t)
	requireKernelKsockSupport(t)

	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := uint16(conn.LocalAddr().(*net.UDPAddr).Port)

	trailer := []byte("TELEM001")
	binPath, totalSize := copySelfWithTrailer(t, 0, trailer)
	trailerOff := totalSize - 8

	dir, ov := internal.OverlaySinglePackageCase(t, "filereadexport", map[string]string{
		"export.go": internal.ReadTestdataCase(t, "packages", "filereadexport/export.go"),
	})
	type exportConfig struct {
		TargetPort uint16
		_          [6]byte
		TrailerOff int64
		TrailerTag uint64
	}
	coll := loadKernelFixturePackage(t, dir, "", map[string]any{
		"ExportCfg": exportConfig{
			TargetPort: port,
			TrailerOff: trailerOff,
			TrailerTag: binary.LittleEndian.Uint64(trailer),
		},
	}, ov)
	if rc, err := kernelSyscallProgramRun(t, coll.Programs["InitTransport"]); err != nil || rc != 0 {
		t.Fatalf("InitTransport rc=%d err=%v", rc, err)
	}
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["AuditExec"]})
	if err != nil {
		t.Fatalf("AttachLSM AuditExec: %v", err)
	}
	defer lsmLink.Close()

	if err := runNoopProbeExec(binPath); err != nil {
		t.Fatalf("runNoopProbeExec: %v", err)
	}
	_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
	buf := make([]byte, 32)
	n, _, err := conn.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("UDP collector ReadFromUDP: %v", err)
	}
	if string(buf[:n]) != string(trailer) {
		t.Fatalf("received telemetry %q, want %q", buf[:n], trailer)
	}
}

func recordKernelPackageELF(t *testing.T, fixtureName string, object internal.PackageObject) {
	t.Helper()
	entries := packageObjectEntries(object)
	if len(entries) == 0 {
		entries = []string{fixtureName}
	}
	testenv.RecordKernelObject(t, object.Object, entries...)
	testenv.RecordKernelObjectRoute(t, "object")
	testenv.RecordKernelObjectSource(t, "module:"+object.PackagePath)
	testenv.RecordKernelObjectFixture(t, "internal/testdata/"+fixtureName+".txt")
}

func TestPackagesImportedModule(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectPackages)
	t.Parallel()
	testenv.RequireKernel(t)

	moduleRoot := internal.MaterializeModule(t, "module_import_external")
	packageDir := filepath.Join(moduleRoot, "app", "kernel")
	const entry = "ImportedObservableEntry"
	options := &internal.Options{License: "GPL"}
	objects, err := internal.CompilePackageELFs(packageDir, nil, entry, options)
	if err != nil {
		testenv.RecordCompileOutcome(t, testenv.CompileOutcomeError)
		t.Fatalf("compile imported-module package ELF: %v", err)
	}
	testenv.RecordCompileOutcome(t, testenv.CompileOutcomeAccepted)
	if len(objects) != 1 {
		t.Fatalf("imported-module package ELF count = %d, want one", len(objects))
	}
	object := objects[0].Object
	recordKernelPackageELF(t, "module_import_external", objects[0])
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse imported-module package ELF: %v", err)
	}
	testenv.RecordCollection(t, spec)
	collection, err := ebpf.NewCollection(spec)
	testenv.RecordVerifierOutcome(t, err)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel XDP program loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load imported-module package ELF: %v", err)
	}
	t.Cleanup(collection.Close)
	program := collection.Programs[entry]
	if program == nil {
		t.Fatalf("imported-module package ELF has no program %q", entry)
	}

	for _, test := range []struct {
		value uint32
		want  uint32
	}{
		{value: 39, want: 0},
		{value: 40, want: 1},
		{value: 120, want: 1},
		{value: 200, want: 1},
		{value: 201, want: 0},
	} {
		t.Run(strconv.FormatUint(uint64(test.value), 10), func(t *testing.T) {
			packet := testenv.XDPPacketWords(0, test.value)
			output := make([]byte, len(packet))
			action, err := testenv.ProgramRun(t, program, &ebpf.RunOptions{Data: packet, DataOut: output})
			if err != nil {
				t.Fatalf("run imported-module program: %v", err)
			}
			if action != testenv.XDPPass {
				t.Fatalf("XDP action = %d, want pass (%d)", action, testenv.XDPPass)
			}
			got := binary.NativeEndian.Uint32(output)
			if got != test.want {
				t.Fatalf("imported predicate result = %d for input %d, want %d", got, test.value, test.want)
			}
		})
	}
}

func TestResolutionAdd32(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectSubprogramABI)
	testenv.RequireKernel(t)
	root := internal.MaterializeModule(t, "resolution_modules")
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
			objs, err := internal.CompilePackageELFs(appDir, []string{"./add32"}, entry, &internal.Options{License: "GPL"})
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

func TestResolutionTrimPrefix(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectSubprogramABI)
	makePkt := func(s string) []byte {
		in := make([]byte, 16)
		copy(in, s)
		return in
	}
	runCases(t, []testCase{
		{
			name:    "StdlibTrimPrefixBounded",
			subject: testenv.SubjectSubprogramABI,
			source:  "testdata/stdlib.go",
			entry:   "StdlibTrimPrefixBounded",
			fn:      fixtures.StdlibTrimPrefixBounded,
			inputs: []any{
				makePkt("rq:ok123"),
				makePkt("no:ok123"),
				makePkt("rq:no123"),
			},
		},
	})
}

func TestTargetsKernelEnvironment(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectTarget)
	t.Parallel()
	testenv.RequireKernel(t)

	var uts unix.Utsname
	if err := unix.Uname(&uts); err != nil {
		t.Fatalf("read kernel release: %v", err)
	}
	release := unix.ByteSliceToString(uts.Release[:])
	arch := unix.ByteSliceToString(uts.Machine[:])
	testenv.RecordKernelEnvironment(t, release, arch, runtime.Version())
	if want := os.Getenv("RURAQ_KERNEL_RELEASE"); want != "" && !kernelReleaseMatches(release, want) {
		t.Fatalf("kernel release = %q, want %q", release, want)
	}
	if _, err := btf.LoadKernelSpec(); err != nil {
		t.Fatalf("read kernel BTF: %v", err)
	}
}

func kernelReleaseMatches(release, want string) bool {
	if release == want || release == want+".0" || strings.HasPrefix(release, want+"-") {
		return true
	}
	if before, after, ok := strings.Cut(want, "-"); ok && release == before+".0-"+after {
		return true
	}
	return false
}

func TestTargetsVerify(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectTarget)
	t.Parallel()
	testenv.RequireKernel(t)
	artifact := kernelProgramArtifact{
		source: "internal/testdata/network.go",
		entry:  "XDPFilterMarker",
		kind:   ebpf.XDP,
	}
	object, err := kernelTestObject(t, artifact, &internal.Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile verify fixture: %v", err)
	}
	res, err := internal.VerifyObject(object, "XDPFilterMarker", nil)
	testenv.RecordVerifierOutcome(t, err)
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("target verification probes are unavailable in the enabled kernel job: %v", err)
	}
	if err != nil {
		t.Fatalf("VerifyObject: %v", err)
	}
	if res.Entry != "XDPFilterMarker" || res.ProgramType != "xdp" || res.Mode != "kernel" {
		t.Fatalf("VerifyObject result = %+v, want entry=XDPFilterMarker type=xdp mode=kernel", res)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read verify fixture: %v", err)
	}
	testenv.RecordCollection(t, collection)
}

func TestUnwindRecoverClosedChannelSend(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectDefer)
	t.Parallel()
	testenv.RequireKernel(t)
	program, err := kernelTestXDPProgram(t, "internal/testdata/channels.go", "ChannelSendClosedRecovered")
	if testenv.PermissionUnavailable(err) {
		t.Fatalf("kernel XDP program loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("prepare ChannelSendClosedRecovered: %v", err)
	}
	want := internal.NativeRecoveredClosedChannelSend()
	got, err := testenv.ProgramResult(t, program, testenv.XDPPacketWords(0))
	if err != nil {
		t.Fatalf("run ChannelSendClosedRecovered: %v", err)
	}
	if got != want {
		t.Fatalf("packet result = %d, want %d from native Go send-to-closed panic recovery", got, want)
	}
}

// Probe each family separately so a partial backport never authorizes a
// different instruction or a verifier rule.
func probeCPUv4(t *testing.T) isa.ProbedFeatures {
	t.Helper()
	var supported isa.ProbedFeatures
	for _, tc := range []struct {
		name string
		flag *bool
		want int32
		code asm.Instructions
	}{
		{"MOVSX", &supported.HasMOVSX, -1, asm.Instructions{
			asm.Mov.Imm(asm.R2, 0xff),
			asm.MovSX8.Reg(asm.R2, asm.R2),
			asm.RSh.Imm(asm.R2, 48),
			asm.MovSX16.Reg(asm.R2, asm.R2),
			asm.RSh.Imm(asm.R2, 32),
			asm.MovSX32.Reg(asm.R2, asm.R2),
		}},
		{"MEMSX", &supported.HasMEMSX, -3, asm.Instructions{
			asm.StoreImm(asm.R10, -8, -1, asm.DWord),
			asm.LoadMemSX(asm.R2, asm.R10, -8, asm.Byte),
			asm.LoadMemSX(asm.R3, asm.R10, -8, asm.Half),
			asm.Add.Reg(asm.R2, asm.R3),
			asm.LoadMemSX(asm.R3, asm.R10, -8, asm.Word),
			asm.Add.Reg(asm.R2, asm.R3),
		}},
		{"BSWAP", &supported.HasBSWAP, 0x3412, asm.Instructions{
			asm.Mov.Imm(asm.R2, 0x1234),
			asm.BSwap(asm.R2, asm.Half),
			asm.BSwap(asm.R2, asm.Word),
			asm.BSwap(asm.R2, asm.DWord),
			asm.RSh.Imm(asm.R2, 32),
		}},
		{"SDIV", &supported.HasSDIV, -1, asm.Instructions{
			asm.Mov.Imm(asm.R2, -101),
			asm.Mov.Imm(asm.R3, 3),
			asm.SDiv.Reg(asm.R2, asm.R3),
			asm.Mov.Imm(asm.R3, 5),
			asm.SMod.Reg(asm.R2, asm.R3),
			asm.Mov.Imm(asm.R3, 2),
			asm.SDiv.Reg32(asm.R2, asm.R3),
			asm.SMod.Reg32(asm.R2, asm.R3),
			asm.LSh.Imm(asm.R2, 32),
			asm.ArSh.Imm(asm.R2, 32),
		}},
		{"GOTOL", &supported.HasGOTOL, 1, asm.Instructions{
			asm.Mov.Imm(asm.R2, 1),
			asm.JEq.Imm(asm.R2, 0, "alt"),
			asm.LongJump("check"),
			asm.Mov.Imm(asm.R2, 0).WithSymbol("alt"),
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			spec := &ebpf.ProgramSpec{
				Type:    ebpf.XDP,
				License: "GPL",
				Instructions: append(tc.code,
					asm.JEq.Imm(asm.R2, tc.want, "pass").WithSymbol("check"),
					asm.Mov.Imm(asm.R0, 1),
					asm.Return(),
					asm.Mov.Imm(asm.R0, 2).WithSymbol("pass"),
					asm.Return(),
				),
			}
			prog := requireProbeLoad(t, tc.name, spec)
			ret, _, err := testenv.ProgramTest(t, prog, make([]byte, 64))
			if err != nil {
				t.Fatalf("run %s probe: %v", tc.name, err)
			}
			if ret != testenv.XDPPass {
				testenv.SkipUnsupported(t, tc.name, "%s accepted but did not produce %d", tc.name, tc.want)
			}
			*tc.flag = true
		})
	}
	return supported
}

// Only interpret EINVAL as unsupported on these fixed, independent probes.
// A rejection of the compiler's output must fail the test.
func requireProbeLoad(t *testing.T, name string, spec *ebpf.ProgramSpec) *ebpf.Program {
	t.Helper()
	prog, err := ebpf.NewProgram(spec)
	if err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.EINVAL) || errors.Is(err, unix.EOPNOTSUPP) {
			testenv.SkipUnsupported(t, name, "%s probe unsupported: %v", name, err)
		}
		t.Fatalf("load %s probe: %+v", name, err)
	}
	t.Cleanup(func() { _ = prog.Close() })
	return prog
}

func TestCPUv4Parity(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectIntegers)
	t.Parallel()

	makePkt := func(a8 int8, a16 int16, a32, b32 int32, a64, b64 int64) []byte {
		p := make([]byte, 40)
		p[0] = byte(a8)
		binary.LittleEndian.PutUint16(p[2:4], uint16(a16))
		binary.LittleEndian.PutUint32(p[4:8], uint32(a32))
		binary.LittleEndian.PutUint32(p[8:12], uint32(b32))
		binary.LittleEndian.PutUint64(p[12:20], uint64(a64))
		binary.LittleEndian.PutUint64(p[20:28], uint64(b64))
		return p
	}

	run := func(name string, probed isa.ProbedFeatures) {
		runCases(t, []testCase{{
			name:    name,
			source:  "testdata/numeric.go",
			entry:   "CPUv4ArithAndSwap",
			fn:      fixtures.CPUv4ArithAndSwap,
			options: &internal.Options{License: "GPL", ProbedFeatures: probed},
			checkInsns: func(t *testing.T, insns asm.Instructions) {
				internal.CheckCPUv4Arith(t, insns, probed)
			},
			inputs: []any{
				makePkt(-5, -1000, -17, 5, -1000000000003, 7),
				makePkt(-128, -32768, math.MinInt32, -1, math.MinInt64, -1),
				makePkt(127, 32767, 100, -3, 999999999999, -11),
				makePkt(1, 2, 3, 0, 4, 5),
			},
		}})
	}
	run("SignedArithAndSwap", isa.ProbedFeatures{})
	v4 := isa.ProbedFeatures{HasMOVSX: true, HasMEMSX: true, HasBSWAP: true, HasSDIV: true, HasGOTOL: true}
	if testenv.KernelEnabled() {
		probed := probeCPUv4(t)
		if probed != v4 {
			// This fixture uses signed conversions, byte swaps and signed
			// arithmetic. GOTOL or MEMSX alone would repeat the portable ELF.
			if probed.HasMOVSX || probed.HasBSWAP || probed.HasSDIV {
				run("PartialCPUv4", probed)
			}
			t.Run("CPUv4", func(t *testing.T) {
				testenv.SkipUnsupported(t, "CPUv4", "incomplete CPUv4 probe results: %+v", probed)
			})
			return
		}
	}
	run("CPUv4", v4)
}

func TestSleepableSpinLock(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectGoMaps)
	testenv.RequireKernel(t)
	u32 := &btf.Int{Name: "u32", Size: 4}
	m, err := ebpf.NewMap(&ebpf.MapSpec{
		Type:       ebpf.Array,
		MaxEntries: 1,
		KeySize:    4,
		Key:        u32,
		ValueSize:  8,
		Value: &btf.Struct{Name: "locked", Size: 8, Members: []btf.Member{
			{Name: "lock", Type: &btf.Struct{Name: "bpf_spin_lock", Size: 4, Members: []btf.Member{{Name: "val", Type: u32}}}},
			{Name: "data", Type: u32, Offset: 32},
		}},
	})
	if err != nil {
		t.Fatalf("create spin-lock probe array: %v", err)
	}
	defer m.Close()
	requireProbeLoad(t, "sleepable-spin-lock", &ebpf.ProgramSpec{
		Type:    ebpf.Syscall,
		Flags:   unix.BPF_F_SLEEPABLE,
		License: "GPL",
		Instructions: asm.Instructions{
			asm.LoadMapPtr(asm.R1, m.FD()),
			asm.StoreImm(asm.R10, -4, 0, asm.Word),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, -4),
			asm.FnMapLookupElem.Call(),
			asm.JEq.Imm(asm.R0, 0, "done"),
			asm.Mov.Reg(asm.R6, asm.R0),
			asm.Mov.Reg(asm.R1, asm.R6),
			asm.FnSpinLock.Call(),
			asm.Mov.Reg(asm.R1, asm.R6),
			asm.FnSpinUnlock.Call(),
			asm.Mov.Imm(asm.R0, 0).WithSymbol("done"),
			asm.Return(),
		},
	})
	const entry = "SpinLockSleepable"
	obj, err := testCompileObject("testdata/maps.go", entry, ebpf.Syscall, &internal.Options{
		License:        "GPL",
		EnableBTF:      true,
		ProbedFeatures: isa.ProbedFeatures{HasSleepableSpinLock: true},
	})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := testenv.LoadCollectionFromELF(t, entry, obj, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats}); err != nil {
		t.Fatalf("load %s: %s", entry, testenv.FormatKernelLoadError(err))
	}
}

func TestMapElemCountAndCgroupID(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectGoMaps)
	t.Parallel()
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	target := isa.TargetForBTF(hostBTF)

	t.Run("CurrentCgroupIDRead", func(t *testing.T) {
		if !target.HasDynptrSlice {
			testenv.SkipUnavailable(t, "target kernel lacks bpf_get_current_cgroup_id in XDP")
		}
		elfBytes, err := testCompileObject("testdata/maps.go", "CurrentCgroupIDRead", ebpf.XDP, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(CurrentCgroupIDRead): %v", err)
		}
		col, err := testenv.LoadCollectionFromELF(t, "CurrentCgroupIDRead", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			t.Fatalf("load CurrentCgroupIDRead:\n%s", testenv.FormatKernelLoadError(err))
		}
		pkt := make([]byte, minXDPPacketBytes)
		ret, out, err := col.Programs["CurrentCgroupIDRead"].Test(pkt)
		if err != nil || ret != testenv.XDPPass {
			t.Fatalf("CurrentCgroupIDRead.Test = (%d, %v), want (%d, nil)", ret, err, testenv.XDPPass)
		}
		if binary.LittleEndian.Uint64(out[0:8]) == 0 {
			t.Fatalf("CurrentCgroupIDRead wrote 0 cgroup ID")
		}
	})

	t.Run("HashMapElemCount", func(t *testing.T) {
		if !target.HasMapElemCount {
			testenv.SkipUnavailable(t, "target kernel lacks bpf_map_sum_elem_count")
		}
		elfBytes, err := testCompileObject("testdata/maps.go", "HashMapElemCount", ebpf.XDP, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(HashMapElemCount): %v", err)
		}
		col, err := testenv.LoadCollectionFromELF(t, "HashMapElemCount", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			t.Fatalf("load HashMapElemCount:\n%s", testenv.FormatKernelLoadError(err))
		}
		pkt := make([]byte, minXDPPacketBytes)
		ret, out, err := col.Programs["HashMapElemCount"].Test(pkt)
		if err != nil || ret != testenv.XDPPass {
			t.Fatalf("HashMapElemCount.Test = (%d, %v), want (%d, nil)", ret, err, testenv.XDPPass)
		}
		if got := binary.LittleEndian.Uint64(out[0:8]); got != 1 {
			t.Fatalf("HashMapElemCount = %d, want 1", got)
		}
	})
}

func TestMapExtendedFlagsAndCgroupStorage(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectGoMaps)
	t.Parallel()
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	target := isa.TargetForBTF(hostBTF)

	for _, tc := range []struct {
		name         string
		entry        string
		kind         ebpf.ProgramType
		section      string
		supported    bool
		runXDP       bool
		mapName      string
		wantMapType  ebpf.MapType
		wantMapFlags uint32
	}{
		{name: "Exclusive", entry: "MapExclusiveFlag", kind: ebpf.XDP, supported: true, runXDP: true, mapName: "exclusiveHash", wantMapType: ebpf.Hash},
		{name: "Overwrite", entry: "MapOverwriteFlag", kind: ebpf.XDP, supported: target.HasRingbufOverwrite, runXDP: true, mapName: "overwriteRing", wantMapType: ebpf.RingBuf, wantMapFlags: mir.BPFFlagRBOverwrite},
		{name: "ResizableHash", entry: "MapResizableHash", kind: ebpf.XDP, supported: target.HasResizableHash, runXDP: true, mapName: "resizableHash", wantMapType: mir.MapTypeRHash},
		{name: "CgroupStorage", entry: "MapCgroupStorage", kind: ebpf.Tracing, section: "tp_btf/cgroup_mkdir", supported: target.HasCgroupStorage, mapName: "cgrpCounts", wantMapType: ebpf.CgroupStorage},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if !tc.supported {
				testenv.SkipUnavailable(t, "target kernel lacks capability for %s", tc.name)
			}
			elfBytes, err := testCompileObject("testdata/maps.go", tc.entry, tc.kind, &internal.Options{
				License:   "GPL",
				Section:   tc.section,
				EnableBTF: true,
				KernelBTF: hostBTF,
			})
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", tc.entry, err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elfBytes))
			if err != nil {
				t.Fatalf("LoadCollectionSpecFromReader(%s): %v", tc.entry, err)
			}
			mapSpec := spec.Maps[tc.mapName]
			if mapSpec == nil {
				t.Fatalf("%s: ELF missing map %q", tc.entry, tc.mapName)
			}
			if mapSpec.Type != tc.wantMapType {
				t.Fatalf("%s: ELF map %q type = %v (%d), want %v (%d)", tc.entry, tc.mapName, mapSpec.Type, uint32(mapSpec.Type), tc.wantMapType, uint32(tc.wantMapType))
			}
			if tc.wantMapFlags != 0 && mapSpec.Flags&tc.wantMapFlags != tc.wantMapFlags {
				t.Fatalf("%s: ELF map %q flags = %#x, want bits %#x", tc.entry, tc.mapName, mapSpec.Flags, tc.wantMapFlags)
			}
			col, err := testenv.LoadCollectionFromELF(t, tc.entry, elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
			if err != nil {
				if errors.Is(err, ebpf.ErrNotSupported) {
					testenv.SkipUnsupported(t, tc.name, "%s unsupported by running kernel: %v", tc.name, err)
				}
				t.Fatalf("load %s:\n%s", tc.entry, testenv.FormatKernelLoadError(err))
			}
			info, err := col.Maps[tc.mapName].Info()
			if err != nil {
				t.Fatalf("%s: map %q Info(): %v", tc.entry, tc.mapName, err)
			}
			if info.Type != tc.wantMapType {
				t.Fatalf("%s: kernel map %q type = %v (%d), want %v (%d)", tc.entry, tc.mapName, info.Type, uint32(info.Type), tc.wantMapType, uint32(tc.wantMapType))
			}
			if tc.wantMapFlags != 0 && info.Flags&tc.wantMapFlags != tc.wantMapFlags {
				t.Fatalf("%s: kernel map %q flags = %#x, want bits %#x", tc.entry, tc.mapName, info.Flags, tc.wantMapFlags)
			}
			if tc.runXDP {
				pkt := make([]byte, minXDPPacketBytes)
				binary.LittleEndian.PutUint32(pkt[0:4], 42)
				binary.LittleEndian.PutUint64(pkt[4:12], 0x1122334455667788)
				ret, out, err := col.Programs[tc.entry].Test(pkt)
				if err != nil || ret != testenv.XDPPass {
					t.Fatalf("%s.Test = (%d, %v), want (%d, nil)", tc.entry, ret, err, testenv.XDPPass)
				}
				if tc.entry != "MapOverwriteFlag" {
					if got := binary.LittleEndian.Uint64(out[4:12]); got != 0x1122334455667788 {
						t.Fatalf("%s roundtrip = %#x, want 0x1122334455667788", tc.entry, got)
					}
				}
			}
		})
	}
}

func TestAsyncSharedAcquireRelease(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAtomics)
	t.Parallel()

	makePkt := func(v uint64) []byte {
		p := make([]byte, minXDPPacketBytes)
		binary.LittleEndian.PutUint64(p[0:8], v)
		return p
	}
	runCases(t, []testCase{
		{
			name:   "SharedAcquireRelease",
			source: "testdata/async.go",
			entry:  "AtomicSharedAcquireRelease",
			fn:     fixtures.AtomicSharedAcquireRelease,
			inputs: []any{makePkt(0x0123456789abcdef), makePkt(0xfedcba9876543210)},
		},
	})
}

func TestControlBPFThrow(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectDefer)
	t.Parallel()
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	if !isa.TargetForBTF(hostBTF).HasBPFThrow {
		testenv.SkipUnavailable(t, "target kernel lacks bpf_throw")
	}
	elfBytes, err := testCompileObject("testdata/control.go", "ControlBPFThrow", ebpf.XDP, &internal.Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: hostBTF,
	})
	if err != nil {
		t.Fatalf("CompileObject(ControlBPFThrow): %v", err)
	}
	col, err := testenv.LoadCollectionFromELF(t, "ControlBPFThrow", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
	if err != nil {
		t.Fatalf("load ControlBPFThrow:\n%s", testenv.FormatKernelLoadError(err))
	}
	okPkt := make([]byte, minXDPPacketBytes)
	okPkt[0] = 0x12
	ret, out, err := col.Programs["ControlBPFThrow"].Test(okPkt)
	if err != nil || ret != testenv.XDPPass || out[1] != 0x12^0x5a {
		t.Fatalf("ControlBPFThrow(normal) = (%d, %#x, %v), want (%d, %#x, nil)", ret, out[1], err, testenv.XDPPass, byte(0x12^0x5a))
	}
}

func TestNetworkTCNetnsAndDynptrSlice(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTC)
	t.Parallel()
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	target := isa.TargetForBTF(hostBTF)

	t.Run("TCNetnsCookieRead", func(t *testing.T) {
		if err := features.HaveProgramHelper(ebpf.SchedCLS, asm.FnGetNetnsCookie); err != nil {
			testenv.SkipUnavailable(t, "target kernel lacks bpf_get_netns_cookie in SchedCLS: %v", err)
		}
		elfBytes, err := testCompileObject("testdata/network.go", "TCNetnsCookieRead", ebpf.SchedCLS, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(TCNetnsCookieRead): %v", err)
		}
		col, err := testenv.LoadCollectionFromELF(t, "TCNetnsCookieRead", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			t.Fatalf("load TCNetnsCookieRead:\n%s", testenv.FormatKernelLoadError(err))
		}
		pkt := make([]byte, minXDPPacketBytes)
		ret, _, err := col.Programs["TCNetnsCookieRead"].Test(pkt)
		if err != nil || ret != 0 {
			t.Fatalf("TCNetnsCookieRead.Test = (%d, %v), want (0, nil)", ret, err)
		}
	})

	t.Run("XDPDynptrSliceRead", func(t *testing.T) {
		if !target.HasDynptrSlice {
			testenv.SkipUnavailable(t, "target kernel lacks bpf_dynptr_slice")
		}
		elfBytes, err := testCompileObject("testdata/network.go", "XDPDynptrSliceRead", ebpf.XDP, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(XDPDynptrSliceRead): %v", err)
		}
		col, err := testenv.LoadCollectionFromELF(t, "XDPDynptrSliceRead", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			if errors.Is(err, ebpf.ErrNotSupported) {
				testenv.SkipUnsupported(t, "dynptr_slice", "XDP dynptr slice unsupported: %v", err)
			}
			t.Fatalf("load XDPDynptrSliceRead:\n%s", testenv.FormatKernelLoadError(err))
		}
		pkt := make([]byte, 32)
		pkt[0] = 0xaa
		pkt[1] = 0x55
		ret, out, err := col.Programs["XDPDynptrSliceRead"].Test(pkt)
		if err != nil || ret != testenv.XDPPass || out[16] != 0xff {
			t.Fatalf("XDPDynptrSliceRead.Test = (%d, %#x, %v), want (%d, 0xff, nil)", ret, out[16], err, testenv.XDPPass)
		}
	})
}

// Older kernels can reject an unknown attach type or sleepable flag with
// EINVAL. Require the same rejection from a trivial program with the same
// load attributes before treating a generated program's EINVAL as a skip.
func tracingControlUnsupported(t *testing.T, object []byte, entry string) bool {
	t.Helper()
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	p := spec.Programs[entry]
	if p == nil {
		t.Fatalf("missing tracing program %s", entry)
	}
	control, err := ebpf.NewProgram(&ebpf.ProgramSpec{
		Type: p.Type, AttachType: p.AttachType, AttachTo: p.AttachTo,
		Flags: p.Flags, License: p.License,
		Instructions: asm.Instructions{asm.Mov.Imm(asm.R0, 0), asm.Return()},
	})
	if err == nil {
		control.Close()
		return false
	}
	if errors.Is(err, unix.EINVAL) || errors.Is(err, ebpf.ErrNotSupported) {
		t.Logf("control for %s: %v", p.SectionName, err)
		return true
	}
	t.Errorf("load control for %s: %v", p.SectionName, err)
	return false
}

func TestTracingExtendedSectionsAndHelpers(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracing)
	t.Parallel()
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	target := isa.TargetForBTF(hostBTF)
	compiler := internal.NewCompiler("ruraq.dev")
	defer compiler.ReleaseSSA()

	for _, tc := range []struct {
		name         string
		entry        string
		kind         ebpf.ProgramType
		section      string
		prerequisite *bool
	}{
		{name: "TracingFuncArgCount", entry: "TracingFuncArgCount", kind: ebpf.Tracing, section: "fentry/bpf_fentry_test1", prerequisite: &target.HasBPFLoop},
		{name: "RawTracepointCookie", entry: "RawTracepointCookieRead", kind: ebpf.RawTracepoint, section: "raw_tp/sys_enter", prerequisite: &target.HasSessionProbe},
		{name: "KprobeSession", entry: "KprobeSessionHook", kind: ebpf.Kprobe, section: "kprobe.session/bpf_fentry_test1", prerequisite: &target.HasSessionProbe},
		{name: "UprobeSession", entry: "UprobeSessionHook", kind: ebpf.Kprobe, section: "uprobe.session/libc.so.6:malloc", prerequisite: &target.HasLoadAcqStoreRel},
		{name: "UprobeMultiSleepable", entry: "UprobeMultiSleepableHook", kind: ebpf.Kprobe, section: "uprobe.multi.s/libc.so.6:malloc", prerequisite: &target.HasSessionProbe},
		{name: "UretprobeMultiSleepable", entry: "UretprobeMultiSleepableHook", kind: ebpf.Kprobe, section: "uretprobe.multi.s/libc.so.6:malloc", prerequisite: &target.HasSessionProbe},
		{name: "Fsession", entry: "FsessionHook", kind: ebpf.Tracing, section: "fsession/bpf_fentry_test1"},
		{name: "FentryMulti", entry: "FentryMultiHook", kind: ebpf.Tracing, section: "fentry.multi/bpf_fentry_test1"},
		{name: "FexitMulti", entry: "FexitMultiHook", kind: ebpf.Tracing, section: "fexit.multi/bpf_fentry_test1"},
		{name: "FsessionMulti", entry: "FsessionMultiHook", kind: ebpf.Tracing, section: "fsession.multi/bpf_fentry_test1"},
		{name: "TracepointSleepable", entry: "TracepointSleepableHook", kind: ebpf.TracePoint, section: "tracepoint.s/sched/sched_switch"},
		{name: "RawTracepointSleepable", entry: "RawTracepointSleepableHook", kind: ebpf.RawTracepoint, section: "raw_tp.s/sys_enter"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if tc.prerequisite != nil && !*tc.prerequisite {
				testenv.SkipUnavailable(t, "target kernel lacks capability for %s", tc.name)
			}
			elfBytes, err := compiler.CompileObject("testdata/tracing.go", tc.entry, tc.kind, &internal.Options{
				License:   "GPL",
				Section:   tc.section,
				EnableBTF: true,
				KernelBTF: hostBTF,
			})
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", tc.entry, err)
			}
			if _, err := testenv.LoadCollectionFromELF(t, tc.entry, elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats}); err != nil {
				if errors.Is(err, ebpf.ErrNotSupported) ||
					(tc.prerequisite == nil && errors.Is(err, unix.EINVAL) && tracingControlUnsupported(t, elfBytes, tc.entry)) {
					testenv.SkipUnsupported(t, tc.name, "%s unsupported by running kernel: %v", tc.name, err)
				}
				t.Fatalf("load %s:\n%s", tc.entry, testenv.FormatKernelLoadError(err))
			}
		})
	}
}

func TestContextAndKfuncHelpers(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracing)
	t.Parallel()
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	target := isa.TargetForBTF(hostBTF)

	for _, tc := range []struct {
		name           string
		source         string
		entry          string
		kind           ebpf.ProgramType
		section        string
		supported      bool
		requiredKfuncs []string
		runXDP         bool
	}{
		{name: "TracingFuncArgAndRet", source: "testdata/tracing.go", entry: "TracingFuncArgAndRet", kind: ebpf.Tracing, section: "fexit/bpf_fentry_test1", supported: target.HasBPFLoop},
		{name: "TracingBPFStream", source: "testdata/tracing.go", entry: "TracingBPFStream", kind: ebpf.XDP, supported: true, runXDP: true},
		{name: "XDPPullData", source: "testdata/network.go", entry: "XDPPullData", kind: ebpf.XDP, section: "xdp.frags", supported: target.HasXDPPullData},
		{name: "ObjectsTaskVPIDAndReadUser", source: "testdata/objects.go", entry: "ObjectsTaskVPIDAndReadUser", kind: ebpf.Syscall, supported: true, requiredKfuncs: []string{"bpf_task_from_vpid"}},
		{name: "ObjectsTaskUnderCgroup", source: "testdata/objects.go", entry: "ObjectsTaskUnderCgroup", kind: ebpf.Syscall, supported: true, requiredKfuncs: []string{"bpf_task_from_vpid", "bpf_cgroup_from_id", "bpf_task_under_cgroup"}},
		{name: "ObjectsCgroupLifecycle", source: "testdata/objects.go", entry: "ObjectsCgroupLifecycle", kind: ebpf.Syscall, supported: target.HasGlobalArgTags, requiredKfuncs: []string{"bpf_cgroup_from_id"}},
		{name: "AsyncTaskSignal", source: "testdata/async.go", entry: "AsyncTaskSignal", kind: ebpf.Syscall, supported: true, requiredKfuncs: []string{"bpf_task_from_vpid", "bpf_send_signal_task"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if !tc.supported {
				testenv.SkipUnavailable(t, "target kernel lacks capability for %s", tc.name)
			}
			for _, kfunc := range tc.requiredKfuncs {
				var kf *btf.Func
				if err := hostBTF.TypeByName(kfunc, &kf); err != nil {
					testenv.SkipUnavailable(t, "host BTF lacks %s: %v", kfunc, err)
				}
			}
			elfBytes, err := testCompileObject(tc.source, tc.entry, tc.kind, &internal.Options{
				License:   "GPL",
				Section:   tc.section,
				EnableBTF: true,
				KernelBTF: hostBTF,
			})
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", tc.entry, err)
			}
			col, err := testenv.LoadCollectionFromELF(t, tc.entry, elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
			if err != nil {
				if errors.Is(err, ebpf.ErrNotSupported) {
					testenv.SkipUnsupported(t, tc.name, "%s unsupported by running kernel: %v", tc.name, err)
				}
				t.Fatalf("load %s:\n%s", tc.entry, testenv.FormatKernelLoadError(err))
			}
			if tc.runXDP {
				pkt := make([]byte, minXDPPacketBytes)
				ret, _, err := col.Programs[tc.entry].Test(pkt)
				if err != nil || ret != testenv.XDPPass {
					t.Fatalf("%s.Test = (%d, %v), want (%d, nil)", tc.entry, ret, err, testenv.XDPPass)
				}
			}
		})
	}
}

func TestKprobeSessionExecution(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracing)
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	if !isa.TargetForBTF(hostBTF).HasSessionProbe {
		testenv.SkipUnavailable(t, "target kernel lacks kprobe.session support")
	}

	// Load an fentry/bpf_fentry_test1 trigger program so BPF_PROG_RUN invokes
	// bpf_fentry_test1(1), which returns 2.
	triggerProg, err := ebpf.NewProgram(&ebpf.ProgramSpec{
		Name:       "trigger_fentry_test1",
		Type:       ebpf.Tracing,
		AttachType: ebpf.AttachTraceFEntry,
		AttachTo:   "bpf_fentry_test1",
		License:    "GPL",
		Instructions: asm.Instructions{
			asm.Mov.Imm(asm.R0, 0),
			asm.Return(),
		},
	})
	if err != nil {
		t.Fatalf("load fentry/bpf_fentry_test1 trigger: %v", err)
	}
	t.Cleanup(func() { _ = triggerProg.Close() })
	trigger := func(t *testing.T) {
		t.Helper()
		if _, err := triggerProg.Run(&ebpf.RunOptions{}); err != nil {
			t.Fatalf("trigger bpf_fentry_test1: %v", err)
		}
	}

	loadSession := func(t *testing.T, entry string) *ebpf.Collection {
		t.Helper()
		elfBytes, err := testCompileObject("testdata/tracing.go", entry, ebpf.Kprobe, &internal.Options{
			License:   "GPL",
			Section:   "kprobe.session/bpf_fentry_test1",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(%s): %v", entry, err)
		}
		col, err := testenv.LoadCollectionFromELF(t, entry, elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			if errors.Is(err, ebpf.ErrNotSupported) {
				testenv.SkipUnsupported(t, entry, "%s unsupported by running kernel: %v", entry, err)
			}
			t.Fatalf("load %s:\n%s", entry, testenv.FormatKernelLoadError(err))
		}
		return col
	}

	attachSession := func(t *testing.T, prog *ebpf.Program, cookie uint64) {
		t.Helper()
		lnk, err := link.KprobeMulti(prog, link.KprobeMultiOptions{
			Symbols: []string{"bpf_fentry_test1"},
			Cookies: []uint64{cookie},
			Session: true,
		})
		if err != nil {
			if errors.Is(err, ebpf.ErrNotSupported) {
				testenv.SkipUnsupported(t, "kprobe.session", "kprobe.session attach unsupported: %v", err)
			}
			t.Fatalf("attach kprobe.session: %v", err)
		}
		t.Cleanup(func() { _ = lnk.Close() })
	}

	readOutput := func(t *testing.T, col *ebpf.Collection, idx uint32) uint64 {
		t.Helper()
		var got uint64
		if err := col.Maps["HelperOutputs"].Lookup(idx, &got); err != nil {
			t.Fatalf("Lookup(HelperOutputs[%d]): %v", idx, err)
		}
		return got
	}

	t.Run("StateAndReturnNilSuppression", func(t *testing.T) {
		col := loadSession(t, "KprobeSessionState")
		attachSession(t, col.Programs["KprobeSessionState"], 0x1234)
		trigger(t)
		if got, want := readOutput(t, col, 0), uint64(0x1234^2); got != want {
			t.Fatalf("KprobeSessionState(cookie=0x1234): HelperOutputs[0] = %#x, want %#x", got, want)
		}

		// Attach with cookie=0 so entry returns nil and suppresses the return closure.
		colNil := loadSession(t, "KprobeSessionState")
		sentinel := uint64(0xdeadbeef)
		if err := colNil.Maps["HelperOutputs"].Put(uint32(0), sentinel); err != nil {
			t.Fatalf("Put(HelperOutputs[0]): %v", err)
		}
		attachSession(t, colNil.Programs["KprobeSessionState"], 0)
		trigger(t)
		if got := readOutput(t, colNil, 0); got != sentinel {
			t.Fatalf("KprobeSessionState(cookie=0) did not suppress return closure: got %#x, want sentinel %#x", got, sentinel)
		}
	})

	t.Run("EmptyCapture", func(t *testing.T) {
		col := loadSession(t, "KprobeSessionEmptyCapture")
		attachSession(t, col.Programs["KprobeSessionEmptyCapture"], 0x55aa)
		trigger(t)
		if got := readOutput(t, col, 0); got != 0x55aa {
			t.Fatalf("HelperOutputs[0] = %#x, want 0x55aa", got)
		}
		if got := readOutput(t, col, 1); got != 2 {
			t.Fatalf("HelperOutputs[1] = %d, want 2", got)
		}
	})

	t.Run("AggregateCapture", func(t *testing.T) {
		col := loadSession(t, "KprobeSessionAggregateCapture")
		attachSession(t, col.Programs["KprobeSessionAggregateCapture"], 0x100)
		trigger(t)
		if got, want := readOutput(t, col, 0), uint64(0x100+7+2); got != want {
			t.Fatalf("HelperOutputs[0] = %#x, want %#x", got, want)
		}
	})

	t.Run("MultiClosureSelection", func(t *testing.T) {
		for _, tc := range []struct {
			cookie uint64
			want   uint64
		}{
			{cookie: 100, want: 100 + 10 + 2},
			{cookie: 101, want: 101 + 20 + 2},
		} {
			col := loadSession(t, "KprobeSessionMultiClosure")
			attachSession(t, col.Programs["KprobeSessionMultiClosure"], tc.cookie)
			trigger(t)
			if got := readOutput(t, col, 0); got != tc.want {
				t.Fatalf("MultiClosure(cookie=%d): HelperOutputs[0] = %d, want %d", tc.cookie, got, tc.want)
			}
		}
	})

	t.Run("DeferEntryPhase", func(t *testing.T) {
		col := loadSession(t, "KprobeSessionDeferPhase")
		attachSession(t, col.Programs["KprobeSessionDeferPhase"], 0x777)
		trigger(t)
		if got := readOutput(t, col, 1); got != 0x777 {
			t.Fatalf("entry defer output HelperOutputs[1] = %#x, want 0x777", got)
		}
		if got, want := readOutput(t, col, 0), uint64(0x777^2); got != want {
			t.Fatalf("return closure output HelperOutputs[0] = %#x, want %#x", got, want)
		}
	})

	t.Run("ConcurrentIsolation", func(t *testing.T) {
		col := loadSession(t, "KprobeSessionState")
		attachSession(t, col.Programs["KprobeSessionState"], 0x2468)
		var wg sync.WaitGroup
		errCh := make(chan error, 4)
		for range 4 {
			wg.Add(1)
			go func() {
				defer wg.Done()
				for range 16 {
					if _, err := triggerProg.Run(&ebpf.RunOptions{}); err != nil {
						errCh <- err
						return
					}
				}
			}()
		}
		wg.Wait()
		close(errCh)
		for err := range errCh {
			t.Fatalf("concurrent trigger: %v", err)
		}
		if got, want := readOutput(t, col, 0), uint64(0x2468^2); got != want {
			t.Fatalf("concurrent KprobeSessionState: HelperOutputs[0] = %#x, want %#x", got, want)
		}
	})
}

func TestTCMetadataRead(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTC)
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}

	elfBytes, err := testCompileObject("testdata/network.go", "TCMetadataRead", ebpf.SchedCLS, &internal.Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: hostBTF,
	})
	if err != nil {
		t.Fatalf("CompileObject(TCMetadataRead): %v", err)
	}
	col, err := testenv.LoadCollectionFromELF(t, "TCMetadataRead", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
	if err != nil {
		t.Fatalf("load TCMetadataRead:\n%s", testenv.FormatKernelLoadError(err))
	}

	// Without preceding XDP metadata, len(meta) must be 0.
	pkt := make([]byte, minXDPPacketBytes)
	ret, _, err := col.Programs["TCMetadataRead"].Test(pkt)
	if err != nil || ret != 0 {
		t.Fatalf("TCMetadataRead.Test = (%d, %v), want (0, nil)", ret, err)
	}
	var seen, metaLen uint64
	if err := col.Maps["TCMetaResults"].Lookup(uint32(0), &seen); err != nil {
		t.Fatalf("Lookup(TCMetaResults[0]): %v", err)
	}
	if err := col.Maps["TCMetaResults"].Lookup(uint32(1), &metaLen); err != nil {
		t.Fatalf("Lookup(TCMetaResults[1]): %v", err)
	}
	if seen != 1 || metaLen != 0 {
		t.Fatalf("TCMetadataRead(no metadata): seen=%d len=%d, want (1, 0)", seen, metaLen)
	}

	// With a preceding XDP program on loopback that writes 4 bytes of metadata
	// via bpf_xdp_adjust_meta, TC ingress must observe len == 4 and 0xdeadbeef.
	enterKernelTestNetNS(t)
	if out, err := exec.Command("ip", "link", "set", "lo", "up").CombinedOutput(); err != nil {
		t.Fatalf("bring up lo: %v: %s", err, out)
	}
	loIface, err := net.InterfaceByName("lo")
	if err != nil {
		t.Fatalf("lookup lo: %v", err)
	}

	wantMeta := uint32(0xdeadbeef)
	xdpProducer, err := ebpf.NewProgram(&ebpf.ProgramSpec{
		Name:    "xdp_write_meta",
		Type:    ebpf.XDP,
		License: "GPL",
		Instructions: asm.Instructions{
			asm.Mov.Reg(asm.R6, asm.R1),
			asm.Mov.Imm(asm.R2, -4),
			asm.FnXdpAdjustMeta.Call(),
			asm.JNE.Imm(asm.R0, 0, "pass"),
			asm.LoadMem(asm.R1, asm.R6, 8, asm.Word), // data_meta
			asm.LoadMem(asm.R2, asm.R6, 0, asm.Word), // data
			asm.Mov.Reg(asm.R3, asm.R1),
			asm.Add.Imm(asm.R3, 4),
			asm.JGT.Reg(asm.R3, asm.R2, "pass"),
			asm.StoreImm(asm.R1, 0, int64(int32(wantMeta)), asm.Word),
			asm.Mov.Imm(asm.R0, testenv.XDPPass).WithSymbol("pass"),
			asm.Return(),
		},
	})
	if err != nil {
		t.Fatalf("load xdp_write_meta: %v", err)
	}
	t.Cleanup(func() { _ = xdpProducer.Close() })

	xdpLink, err := link.AttachXDP(link.XDPOptions{
		Program:   xdpProducer,
		Interface: loIface.Index,
		Flags:     link.XDPGenericMode,
	})
	if err != nil {
		t.Fatalf("attach XDP metadata producer: %v", err)
	}
	t.Cleanup(func() { _ = xdpLink.Close() })

	tcxLink, err := link.AttachTCX(link.TCXOptions{
		Interface: loIface.Index,
		Program:   col.Programs["TCMetadataRead"],
		Attach:    ebpf.AttachTCXIngress,
	})
	if err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) {
			t.Logf("TCX attach unsupported on this kernel; verified empty metadata path only: %v", err)
			return
		}
		t.Fatalf("attach TCX TCMetadataRead: %v", err)
	}
	t.Cleanup(func() { _ = tcxLink.Close() })

	for _, idx := range []uint32{0, 1, 2} {
		if err := col.Maps["TCMetaResults"].Put(idx, uint64(0)); err != nil {
			t.Fatalf("reset TCMetaResults[%d]: %v", idx, err)
		}
	}

	rxConn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatalf("listen UDP on lo: %v", err)
	}
	t.Cleanup(func() { _ = rxConn.Close() })
	udpConn, err := net.DialUDP("udp4", nil, rxConn.LocalAddr().(*net.UDPAddr))
	if err != nil {
		t.Fatalf("dial UDP on lo: %v", err)
	}
	t.Cleanup(func() { _ = udpConn.Close() })
	for range 3 {
		if _, err := udpConn.Write([]byte("ruraq-tc-metadata-test")); err != nil {
			t.Fatalf("send UDP packet on lo: %v", err)
		}
	}

	var gotMeta uint64
	deadline := time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		if err := col.Maps["TCMetaResults"].Lookup(uint32(0), &seen); err != nil {
			t.Fatalf("Lookup(TCMetaResults[0]): %v", err)
		}
		if err := col.Maps["TCMetaResults"].Lookup(uint32(1), &metaLen); err != nil {
			t.Fatalf("Lookup(TCMetaResults[1]): %v", err)
		}
		if err := col.Maps["TCMetaResults"].Lookup(uint32(2), &gotMeta); err != nil {
			t.Fatalf("Lookup(TCMetaResults[2]): %v", err)
		}
		if seen > 0 && metaLen == 4 && uint32(gotMeta) == wantMeta {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if seen == 0 || metaLen != 4 || uint32(gotMeta) != wantMeta {
		t.Fatalf("TCMetadataRead(veth XDP->TC): seen=%d len=%d val=%#x, want (>0, 4, %#x)", seen, metaLen, gotMeta, wantMeta)
	}
}

func TestRawTracepointFuncArg(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramTracing)
	t.Parallel()
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	elfBytes, err := testCompileObject("testdata/tracing.go", "RawTracepointFuncArg", ebpf.RawTracepoint, &internal.Options{
		License:   "GPL",
		Section:   "raw_tp/sys_enter",
		EnableBTF: true,
		KernelBTF: hostBTF,
	})
	if err != nil {
		t.Fatalf("CompileObject(RawTracepointFuncArg): %v", err)
	}
	col, err := testenv.LoadCollectionFromELF(t, "RawTracepointFuncArg", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
	if err != nil {
		t.Fatalf("load RawTracepointFuncArg:\n%s", testenv.FormatKernelLoadError(err))
	}
	attachment, err := link.AttachRawTracepoint(link.RawTracepointOptions{
		Name:    "sys_enter",
		Program: col.Programs["RawTracepointFuncArg"],
	})
	if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, unix.ENOENT) {
		testenv.SkipUnsupported(t, "raw_tp/sys_enter", "raw syscall tracepoint unavailable: %v", err)
	}
	if err != nil {
		t.Fatalf("attach raw_tp/sys_enter: %v", err)
	}
	t.Cleanup(func() { _ = attachment.Close() })

	// Issue a real getpid syscall (not cached by libc) so raw_tp/sys_enter observes SYS_GETPID.
	_, _, _ = unix.RawSyscall(unix.SYS_GETPID, 0, 0, 0)

	var gotArg, gotSeen uint64
	if err := col.Maps["HelperOutputs"].Lookup(uint32(0), &gotArg); err != nil {
		t.Fatalf("lookup HelperOutputs[0]: %v", err)
	}
	if err := col.Maps["HelperOutputs"].Lookup(uint32(1), &gotSeen); err != nil {
		t.Fatalf("lookup HelperOutputs[1]: %v", err)
	}
	if gotSeen != 1 || gotArg != uint64(unix.SYS_GETPID) {
		t.Fatalf("RawTracepointFuncArg observed (arg=%d, seen=%d), want (%d, 1)", gotArg, gotSeen, uint64(unix.SYS_GETPID))
	}
}

func TestXDPRXMetadata(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramXDP)
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	if !isa.TargetForBTF(hostBTF).HasXDPRXMetadata {
		testenv.SkipUnavailable(t, "target kernel lacks XDP RX metadata kfuncs")
	}

	enterKernelTestNetNS(t)
	if out, err := exec.Command("ip", "link", "add", "xdp-meta-tx", "type", "veth", "peer", "name", "xdp-meta-rx").CombinedOutput(); err != nil {
		if strings.Contains(string(out), "Operation not supported") || strings.Contains(string(out), "Unknown device type") {
			testenv.SkipUnavailable(t, "guest lacks veth support: %v: %s", err, out)
		}
		t.Fatalf("create veth pair: %v: %s", err, out)
	}
	if out, err := exec.Command("ip", "link", "add", "link", "xdp-meta-tx", "name", "xdp-meta-tx.100", "type", "vlan", "id", "100").CombinedOutput(); err != nil {
		if strings.Contains(string(out), "Operation not supported") || strings.Contains(string(out), "Unknown device type") {
			testenv.SkipUnavailable(t, "guest lacks 802.1Q VLAN support: %v: %s", err, out)
		}
		t.Fatalf("create VLAN subinterface: %v: %s", err, out)
	}
	for _, dev := range []string{"xdp-meta-tx", "xdp-meta-tx.100", "xdp-meta-rx"} {
		if out, err := exec.Command("ip", "link", "set", dev, "up").CombinedOutput(); err != nil {
			t.Fatalf("bring up %s: %v: %s", dev, err, out)
		}
	}

	rxIface, err := net.InterfaceByName("xdp-meta-rx")
	if err != nil {
		t.Fatalf("lookup xdp-meta-rx: %v", err)
	}

	elfBytes, err := testCompileObject("testdata/network.go", "XDPRXMetadata", ebpf.XDP, &internal.Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: hostBTF,
	})
	if err != nil {
		t.Fatalf("CompileObject(XDPRXMetadata): %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elfBytes))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader(XDPRXMetadata): %v", err)
	}
	progSpec := spec.Programs["XDPRXMetadata"]
	progSpec.Ifindex = uint32(rxIface.Index)
	progSpec.Flags |= unix.BPF_F_XDP_DEV_BOUND_ONLY

	col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
		Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
	})
	if err != nil {
		t.Fatalf("load dev-bound XDPRXMetadata (ifindex=%d):\n%s", rxIface.Index, testenv.FormatKernelLoadError(err))
	}
	t.Cleanup(col.Close)
	testenv.RecordVerifierStats(t, "XDPRXMetadata", col.Programs["XDPRXMetadata"])

	xdpLink, err := link.AttachXDP(link.XDPOptions{
		Program:   col.Programs["XDPRXMetadata"],
		Interface: rxIface.Index,
		Flags:     link.XDPDriverMode,
	})
	if err != nil {
		t.Fatalf("attach dev-bound XDP to xdp-meta-rx: %v", err)
	}
	t.Cleanup(func() { _ = xdpLink.Close() })

	// Configure IPv4 and static neighbor on xdp-meta-tx.100 so UDP traffic goes
	// through the IP/UDP stack, setting skb->hash (l4_hash) alongside VLAN 100
	// and RX timestamp metadata on xdp-meta-rx.
	if out, err := exec.Command("ip", "addr", "add", "10.0.0.1/24", "dev", "xdp-meta-tx.100").CombinedOutput(); err != nil {
		t.Fatalf("assign IP to xdp-meta-tx.100: %v: %s", err, out)
	}
	if out, err := exec.Command("ip", "neigh", "replace", "10.0.0.2", "lladdr", rxIface.HardwareAddr.String(), "dev", "xdp-meta-tx.100", "nud", "permanent").CombinedOutput(); err != nil {
		t.Fatalf("add static neighbor on xdp-meta-tx.100: %v: %s", err, out)
	}
	udpConn, err := net.DialUDP("udp4",
		&net.UDPAddr{IP: net.IPv4(10, 0, 0, 1), Port: 12345},
		&net.UDPAddr{IP: net.IPv4(10, 0, 0, 2), Port: 54321},
	)
	if err != nil {
		t.Fatalf("dial UDP on xdp-meta-tx.100: %v", err)
	}
	t.Cleanup(func() { _ = udpConn.Close() })
	for range 3 {
		if _, err := udpConn.Write([]byte("ruraq-xdp-metadata-test")); err != nil {
			t.Fatalf("send UDP VLAN datagram: %v", err)
		}
	}

	var seen, ts, hashVal, vlanVal, mask uint64
	deadline := time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		if err := col.Maps["XDPRXMetadataResults"].Lookup(uint32(0), &seen); err != nil {
			t.Fatalf("Lookup(XDPRXMetadataResults[0]): %v", err)
		}
		if err := col.Maps["XDPRXMetadataResults"].Lookup(uint32(4), &mask); err != nil {
			t.Fatalf("Lookup(XDPRXMetadataResults[4]): %v", err)
		}
		if seen > 0 && mask&(1<<0|1<<1|1<<2) == (1<<0|1<<1|1<<2) {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if err := col.Maps["XDPRXMetadataResults"].Lookup(uint32(1), &ts); err != nil {
		t.Fatalf("Lookup(XDPRXMetadataResults[1]): %v", err)
	}
	if err := col.Maps["XDPRXMetadataResults"].Lookup(uint32(2), &hashVal); err != nil {
		t.Fatalf("Lookup(XDPRXMetadataResults[2]): %v", err)
	}
	if err := col.Maps["XDPRXMetadataResults"].Lookup(uint32(3), &vlanVal); err != nil {
		t.Fatalf("Lookup(XDPRXMetadataResults[3]): %v", err)
	}
	if seen == 0 {
		t.Fatalf("XDPRXMetadata did not observe any packets on xdp-meta-rx")
	}
	if mask&(1<<0) == 0 || ts == 0 {
		t.Fatalf("XDPRXMetadata RXTimestamp not populated: mask=%#x ts=%d", mask, ts)
	}
	if mask&(1<<1) == 0 || hashVal == 0 {
		t.Fatalf("XDPRXMetadata RXHash not populated: mask=%#x hash=%#x", mask, hashVal)
	}
	if mask&(1<<2) == 0 || (vlanVal>>16)&0x0fff != 100 {
		t.Fatalf("XDPRXMetadata RXVLANTag not populated for VLAN 100: mask=%#x vlanVal=%#x", mask, vlanVal)
	}

	// Verify legitimate absence (-ENODATA) for VLAN tag on an untagged frame.
	txIface, err := net.InterfaceByName("xdp-meta-tx")
	if err != nil {
		t.Fatalf("lookup xdp-meta-tx: %v", err)
	}
	if err := col.Maps["XDPRXMetadataResults"].Put(uint32(4), uint64(0)); err != nil {
		t.Fatalf("reset XDPRXMetadataResults[4]: %v", err)
	}
	prevSeen := seen
	rawFD, err := unix.Socket(unix.AF_PACKET, unix.SOCK_RAW|unix.SOCK_CLOEXEC, 0)
	if err != nil {
		t.Fatalf("open AF_PACKET socket: %v", err)
	}
	t.Cleanup(func() { _ = unix.Close(rawFD) })
	rawFrame := make([]byte, 64)
	copy(rawFrame[0:6], rxIface.HardwareAddr)
	copy(rawFrame[6:12], txIface.HardwareAddr)
	binary.BigEndian.PutUint16(rawFrame[12:14], 0x0800)
	if err := unix.Sendto(rawFD, rawFrame, 0, &unix.SockaddrLinklayer{
		Protocol: binary.NativeEndian.Uint16(rawFrame[12:14]),
		Ifindex:  txIface.Index,
	}); err != nil {
		t.Fatalf("send untagged frame: %v", err)
	}
	deadline = time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		if err := col.Maps["XDPRXMetadataResults"].Lookup(uint32(0), &seen); err != nil {
			t.Fatalf("Lookup(XDPRXMetadataResults[0]): %v", err)
		}
		if seen > prevSeen {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if seen <= prevSeen {
		t.Fatalf("XDPRXMetadata did not observe untagged frame")
	}
	if err := col.Maps["XDPRXMetadataResults"].Lookup(uint32(4), &mask); err != nil {
		t.Fatalf("Lookup(XDPRXMetadataResults[4]): %v", err)
	}
	if mask&(1<<2) != 0 {
		t.Fatalf("XDPRXMetadata unexpectedly reported VLAN tag on untagged frame: mask=%#x", mask)
	}
	t.Logf("XDPRXMetadata ok: seen=%d ts=%d hash=%#x vlan=%#x", seen, ts, hashVal, vlanVal)
}

func TestSockAddrSetUnixPath(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramSocket)
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	if !isa.TargetForBTF(hostBTF).HasSockAddrSetSunPath {
		testenv.SkipUnavailable(t, "target kernel lacks bpf_sock_addr_set_sun_path")
	}

	const dstPath = "/tmp/ruraq_unix_dst.sock"
	const srcPath = "/tmp/ruraq_unix_src.sock"
	_ = os.Remove(dstPath)
	_ = os.Remove(srcPath)
	t.Cleanup(func() {
		_ = os.Remove(dstPath)
		_ = os.Remove(srcPath)
	})

	ln, err := net.Listen("unix", dstPath)
	if err != nil {
		t.Fatalf("listen %s: %v", dstPath, err)
	}
	t.Cleanup(func() { _ = ln.Close() })

	accepted := make(chan error, 1)
	go func() {
		c, err := ln.Accept()
		if err == nil {
			_ = c.Close()
		}
		accepted <- err
	}()

	elfBytes, err := testCompileObject("testdata/network.go", "SockAddrSetUnixPath", ebpf.CGroupSockAddr, &internal.Options{
		License:   "GPL",
		Section:   "cgroup/connect_unix",
		EnableBTF: true,
		KernelBTF: hostBTF,
	})
	if err != nil {
		t.Fatalf("CompileObject(SockAddrSetUnixPath): %v", err)
	}
	col, err := testenv.LoadCollectionFromELF(t, "SockAddrSetUnixPath", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
	if err != nil {
		t.Fatalf("load SockAddrSetUnixPath:\n%s", testenv.FormatKernelLoadError(err))
	}

	leaf := enterKernelTestCgroup(t)
	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path:    leaf,
		Attach:  ebpf.AttachCgroupUnixConnect,
		Program: col.Programs["SockAddrSetUnixPath"],
	})
	if err != nil {
		t.Fatalf("attach cgroup/connect_unix: %v", err)
	}
	t.Cleanup(func() { _ = hook.Close() })

	conn, err := net.DialTimeout("unix", srcPath, 2*time.Second)
	if err != nil {
		t.Fatalf("dial %s (expected rewrite to %s): %v", srcPath, dstPath, err)
	}
	_ = conn.Close()
	if err := <-accepted; err != nil {
		t.Fatalf("accept on rewritten destination %s: %v", dstPath, err)
	}
}

func TestKernelIteratorsAndArena(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectControlFlow)
	t.Parallel()
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	target := isa.TargetForBTF(hostBTF)

	t.Run("ControlMayGotoLoop", func(t *testing.T) {
		if !target.HasMayGoto {
			testenv.SkipUnavailable(t, "target kernel lacks may_goto")
		}
		elfBytes, err := testCompileObject("testdata/control.go", "ControlMayGotoLoop", ebpf.XDP, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(ControlMayGotoLoop): %v", err)
		}
		col, err := testenv.LoadCollectionFromELF(t, "ControlMayGotoLoop", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			t.Fatalf("load ControlMayGotoLoop:\n%s", testenv.FormatKernelLoadError(err))
		}
		pkt := make([]byte, minXDPPacketBytes)
		binary.LittleEndian.PutUint32(pkt[0:4], 100)
		ret, out, err := col.Programs["ControlMayGotoLoop"].Test(pkt)
		if err != nil || ret != testenv.XDPPass {
			t.Fatalf("ControlMayGotoLoop.Test = (%d, %v), want (%d, nil)", ret, err, testenv.XDPPass)
		}
		if got := binary.LittleEndian.Uint32(out[4:8]); got != 4950 {
			t.Fatalf("ControlMayGotoLoop sum(0..99) = %d, want 4950", got)
		}
	})

	hasKfunc := func(name string) bool {
		_, err := hostBTF.AnyTypeByName(name)
		return err == nil
	}
	for _, tc := range []struct {
		name      string
		source    string
		entry     string
		supported bool
	}{
		{name: "IterTasks", source: "testdata/control.go", entry: "ControlIterTasks", supported: hasKfunc("bpf_iter_task_new")},
		{name: "IterTaskThreads", source: "testdata/control.go", entry: "ControlIterTaskThreads", supported: hasKfunc("bpf_iter_task_new")},
		{name: "IterTaskVMAs", source: "testdata/control.go", entry: "ControlIterTaskVMAs", supported: hasKfunc("bpf_iter_task_vma_new")},
		{name: "IterCgroupTasks", source: "testdata/control.go", entry: "ControlIterCgroupTasks", supported: hasKfunc("bpf_iter_css_task_new")},
		{name: "IterCgroupDescendants", source: "testdata/control.go", entry: "ControlIterCgroupDescendants", supported: hasKfunc("bpf_iter_css_new")},
		{name: "IterBits", source: "testdata/control.go", entry: "ControlIterBits", supported: true},
		{name: "IterKmemCaches", source: "testdata/control.go", entry: "ControlIterKmemCaches", supported: hasKfunc("bpf_iter_kmem_cache_new")},
		{name: "IterDMABufs", source: "testdata/control.go", entry: "ControlIterDMABufs", supported: hasKfunc("bpf_iter_dmabuf_new")},
		{name: "ArenaSignedLoads", source: "testdata/memory.go", entry: "ArenaSignedLoads", supported: target.HasSignedArenaLoad},
		{name: "ArenaAcquireRelease", source: "testdata/memory.go", entry: "ArenaAcquireRelease", supported: target.HasLoadAcqStoreRel},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if !tc.supported {
				testenv.SkipUnavailable(t, "target kernel lacks capability for %s", tc.name)
			}
			elfBytes, err := testCompileObject(tc.source, tc.entry, ebpf.Syscall, &internal.Options{
				License:   "GPL",
				EnableBTF: true,
				KernelBTF: hostBTF,
			})
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", tc.entry, err)
			}
			col, err := testenv.LoadCollectionFromELF(t, tc.entry, elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
			if err != nil {
				t.Fatalf("load %s:\n%s", tc.entry, testenv.FormatKernelLoadError(err))
			}
			ret, err := col.Programs[tc.entry].Run(&ebpf.RunOptions{Context: make([]byte, 8)})
			if err != nil || ret != 0 {
				var counts [8]uint64
				if m := col.Maps["IterCounts"]; m != nil {
					for i := range counts {
						_ = m.Lookup(uint32(i), &counts[i])
					}
				}
				t.Fatalf("%s.Run = (%d, %v), want (0, nil) (IterCounts=%v)", tc.entry, ret, err, counts)
			}
		})
	}
}

func TestAsyncScheduleAndTimerCancel(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectAsync)
	t.Parallel()
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	target := isa.TargetForBTF(hostBTF)

	t.Run("TaskSchedule", func(t *testing.T) {
		if !target.HasLoadAcqStoreRel {
			testenv.SkipUnavailable(t, "target kernel lacks task_work capabilities")
		}
		elfBytes, err := testCompileObject("testdata/async.go", "AsyncTaskSchedule", ebpf.Syscall, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(AsyncTaskSchedule): %v", err)
		}
		col, err := testenv.LoadCollectionFromELF(t, "AsyncTaskSchedule", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			t.Fatalf("load AsyncTaskSchedule:\n%s", testenv.FormatKernelLoadError(err))
		}
		if ret, err := col.Programs["AsyncTaskSchedule"].Run(&ebpf.RunOptions{Context: make([]byte, 8)}); err != nil || ret != 0 {
			t.Fatalf("AsyncTaskSchedule.Run = (%d, %v), want (0, nil)", ret, err)
		}
	})

	t.Run("TimerCancelAsync", func(t *testing.T) {
		elfBytes, err := testCompileObject("testdata/async.go", "AsyncTimerCancel", ebpf.XDP, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(AsyncTimerCancel): %v", err)
		}
		col, err := testenv.LoadCollectionFromELF(t, "AsyncTimerCancel", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			t.Fatalf("load AsyncTimerCancel:\n%s", testenv.FormatKernelLoadError(err))
		}
		pkt := make([]byte, minXDPPacketBytes)
		if ret, _, err := col.Programs["AsyncTimerCancel"].Test(pkt); err != nil || ret != testenv.XDPPass {
			t.Fatalf("AsyncTimerCancel.Test = (%d, %v), want (%d, nil)", ret, err, testenv.XDPPass)
		}
		if target.HasImplicitArgs {
			var fn *btf.Func
			if err := hostBTF.TypeByName("bpf_timer_cancel_async", &fn); err != nil {
				t.Fatalf("host BTF missing bpf_timer_cancel_async: %v", err)
			}
		}
	})
}

func TestNetworkDynptrAndFlowParity(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectProgramXDP)
	t.Parallel()

	makeDynPkt := func(a, b byte) []byte {
		p := make([]byte, 32)
		for i := 0; i < 16; i++ {
			p[i] = a + byte(i)
		}
		p[1] = b
		return p
	}
	makeFlowPkt := func(proto byte) []byte {
		p := make([]byte, 32)
		p[0] = 0x45
		p[9] = proto
		return p
	}
	makeShrinkPkt := func(size int, head, tail byte) []byte {
		p := make([]byte, size)
		for i := range p {
			p[i] = byte(0x30 + i)
		}
		p[0] = head
		p[1] = tail
		return p
	}

	runCases(t, []testCase{
		{
			name:   "DynptrCopyAndMemset",
			source: "testdata/network.go",
			entry:  "XDPDynptrCopyAndMemset",
			fn:     fixtures.XDPDynptrCopyAndMemset,
			inputs: []any{makeDynPkt(0x21, 0x77), makeDynPkt(0x80, 0x0f)},
		},
		{
			name:   "FlowAndXFRM",
			source: "testdata/network.go",
			entry:  "XDPFlowAndXFRM",
			fn:     fixtures.XDPFlowAndXFRM,
			inputs: []any{makeFlowPkt(6), makeFlowPkt(17), makeFlowPkt(50)},
		},
		{
			name:   "ShrinkData",
			source: "testdata/network.go",
			entry:  "XDPShrinkData",
			fn:     fixtures.XDPShrinkData,
			inputs: []any{
				makeShrinkPkt(64, 1, 2),
				makeShrinkPkt(80, 3, 4),
				makeShrinkPkt(32, 0, 0),
			},
		},
		{
			name:   "DataPrefixSlice",
			source: "testdata/network.go",
			entry:  "XDPDataPrefixSlice",
			fn:     fixtures.XDPDataPrefixSlice,
			inputs: []any{
				makeShrinkPkt(32, 5, 6),
				makeShrinkPkt(20, 1, 1),
			},
		},
		{
			name:   "PacketOverlapCopyAndClear",
			source: "testdata/network.go",
			entry:  "XDPPacketOverlapCopyAndClear",
			fn:     fixtures.XDPPacketOverlapCopyAndClear,
			inputs: []any{makeDynPkt(0x11, 0x22), makeShrinkPkt(24, 0x05, 0x09)},
		},
		{
			name:   "PacketBackwardCopy",
			source: "testdata/network.go",
			entry:  "XDPPacketBackwardCopy",
			fn:     fixtures.XDPPacketBackwardCopy,
			inputs: []any{makeDynPkt(0x31, 0x44), makeShrinkPkt(24, 0x07, 0x0b)},
		},
		{
			name:   "StringAdversarialNULAndUnicode",
			source: "testdata/stdlib.go",
			entry:  "StdlibStringAdversarialNULAndUnicode",
			fn:     fixtures.StdlibStringAdversarialNULAndUnicode,
			inputs: []any{make([]byte, 32)},
		},
		{
			name:   "BitScanStable",
			source: "testdata/control.go",
			entry:  "ControlBitScanStable",
			fn:     fixtures.ControlBitScanStable,
			inputs: []any{
				func() []byte {
					b := make([]byte, 16)
					binary.LittleEndian.PutUint64(b[0:8], 0x5)
					binary.LittleEndian.PutUint64(b[8:16], 0xa)
					return b
				}(),
				make([]byte, 16),
			},
		},
		{
			name:   "BitScanMutated",
			source: "testdata/control.go",
			entry:  "ControlBitScanMutated",
			fn:     fixtures.ControlBitScanMutated,
			inputs: []any{
				func() []byte {
					b := make([]byte, 16)
					binary.LittleEndian.PutUint64(b[0:8], 0x5)
					binary.LittleEndian.PutUint64(b[8:16], 0xffffffffffffffff)
					return b
				}(),
			},
		},
	})

	t.Run("DynptrSliceWrite", func(t *testing.T) {
		testenv.RequireKernel(t)
		hostBTF, err := testenv.KernelBTF()
		if err != nil {
			testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
		}
		if !isa.TargetForBTF(hostBTF).HasDynptrSlice {
			testenv.SkipUnavailable(t, "target kernel lacks bpf_dynptr_slice")
		}
		elfBytes, err := testCompileObject("testdata/network.go", "XDPDynptrSliceWrite", ebpf.XDP, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(XDPDynptrSliceWrite): %v", err)
		}
		col, err := testenv.LoadCollectionFromELF(t, "XDPDynptrSliceWrite", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			t.Fatalf("load XDPDynptrSliceWrite:\n%s", testenv.FormatKernelLoadError(err))
		}
		pkt := makeDynPkt(0x10, 0xaa)
		ret, out, err := col.Programs["XDPDynptrSliceWrite"].Test(pkt)
		if err != nil || ret != testenv.XDPPass {
			t.Fatalf("XDPDynptrSliceWrite.Test = (%d, %v), want (%d, nil)", ret, err, testenv.XDPPass)
		}
		if out[0] != 0x10^0xff || out[1] != 0xaa^0x55 || out[16] != (0x10^0xff)^(0xaa^0x55) {
			t.Fatalf("XDPDynptrSliceWrite output mismatch: out[0]=%#x out[1]=%#x out[16]=%#x", out[0], out[1], out[16])
		}
	})

	t.Run("PacketDynptrCopyKfunc", func(t *testing.T) {
		testenv.RequireKernel(t)
		hostBTF, err := testenv.KernelBTF()
		if err != nil {
			testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
		}
		if !isa.TargetForBTF(hostBTF).HasDynptrCopy {
			testenv.SkipUnavailable(t, "target kernel lacks bpf_dynptr_copy and bpf_dynptr_memset")
		}
		elfBytes, err := testCompileObject("testdata/network.go", "XDPPacketOverlapCopyAndClear", ebpf.XDP, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(XDPPacketOverlapCopyAndClear): %v", err)
		}
		col, err := testenv.LoadCollectionFromELF(t, "XDPPacketOverlapCopyAndClear", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			t.Fatalf("load XDPPacketOverlapCopyAndClear (dynptr kfuncs):\n%s", testenv.FormatKernelLoadError(err))
		}
		input := makeDynPkt(0x11, 0x22)
		wantPkt := slices.Clone(input)
		wantVerdict := fixtures.XDPPacketOverlapCopyAndClear(&ruraq.XDP{Data: wantPkt})
		if wantVerdict != ruraq.Pass {
			t.Fatalf("native XDPPacketOverlapCopyAndClear = %v, want Pass", wantVerdict)
		}
		ret, out, err := col.Programs["XDPPacketOverlapCopyAndClear"].Test(slices.Clone(input))
		if err != nil || ret != testenv.XDPPass || !bytes.Equal(out, wantPkt) {
			t.Fatalf("XDPPacketOverlapCopyAndClear(dynptr kfuncs) = (%d, %x, %v), want (%d, %x, nil)", ret, out, err, testenv.XDPPass, wantPkt)
		}
	})
}

func TestMemoryUptrAndPerCPUKptr(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	target := isa.TargetForBTF(hostBTF)

	t.Run("UptrMapValue", func(t *testing.T) {
		if !target.HasUptr {
			testenv.SkipUnavailable(t, "target kernel lacks uptr capability")
		}
		elfBytes, err := testCompileObject("testdata/memory.go", "UptrMapValue", ebpf.XDP, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(UptrMapValue): %v", err)
		}
		col, err := testenv.LoadCollectionFromELF(t, "UptrMapValue", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			t.Fatalf("load UptrMapValue:\n%s", testenv.FormatKernelLoadError(err))
		}
		pkt := make([]byte, minXDPPacketBytes)
		binary.LittleEndian.PutUint32(pkt[0:4], 3)
		binary.LittleEndian.PutUint64(pkt[4:12], 0x40)
		ret, out, err := col.Programs["UptrMapValue"].Test(pkt)
		if err != nil || ret != testenv.XDPPass {
			t.Fatalf("UptrMapValue.Test = (%d, %v), want (%d, nil)", ret, err, testenv.XDPPass)
		}
		if got := binary.LittleEndian.Uint64(out[4:12]); got != 0x41 {
			t.Fatalf("UptrMapValue out = %#x, want 0x41", got)
		}
	})

	t.Run("PerCPUKptrMap", func(t *testing.T) {
		if !target.HasPercpuKptr {
			testenv.SkipUnavailable(t, "target kernel lacks percpu_kptr capability")
		}
		elfBytes, err := testCompileObject("testdata/maps.go", "PerCPUKptrMap", ebpf.XDP, &internal.Options{
			License:   "GPL",
			EnableBTF: true,
			KernelBTF: hostBTF,
		})
		if err != nil {
			t.Fatalf("CompileObject(PerCPUKptrMap): %v", err)
		}
		col, err := testenv.LoadCollectionFromELF(t, "PerCPUKptrMap", elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
		if err != nil {
			t.Fatalf("load PerCPUKptrMap:\n%s", testenv.FormatKernelLoadError(err))
		}
		pkt := make([]byte, minXDPPacketBytes)
		binary.LittleEndian.PutUint32(pkt[0:4], 1)
		binary.LittleEndian.PutUint64(pkt[4:12], 100)
		ret, out, err := col.Programs["PerCPUKptrMap"].Test(pkt)
		if err != nil || ret != testenv.XDPPass {
			t.Fatalf("PerCPUKptrMap.Test = (%d, %v), want (%d, nil)", ret, err, testenv.XDPPass)
		}
		if got := binary.LittleEndian.Uint64(out[4:12]); got != 101 {
			t.Fatalf("PerCPUKptrMap out = %d, want 101", got)
		}
	})
}

func TestObjectsGraphAndRefcount(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMemory)
	t.Parallel()
	testenv.RequireKernel(t)
	hostBTF, err := testenv.KernelBTF()
	if err != nil {
		testenv.SkipUnavailable(t, "kernel BTF unavailable: %v", err)
	}
	target := isa.TargetForBTF(hostBTF)

	for _, tc := range []struct {
		name           string
		entry          string
		supported      bool
		requiredKfuncs []string
	}{
		{name: "Cpumask", entry: "ObjectsCpumaskOps", supported: target.HasDynptrSlice, requiredKfuncs: []string{"bpf_cpumask_create"}},
		{name: "Rbtree", entry: "ObjectsRbtreeOps", supported: target.HasDynptrSlice, requiredKfuncs: []string{"bpf_rbtree_add_impl"}},
		{name: "IntrusiveList", entry: "ObjectsIntrusiveListOps", supported: target.HasDynptrSlice, requiredKfuncs: []string{"bpf_list_push_front_impl"}},
		{name: "RefcountAcquire", entry: "ObjectsRefcountAcquire", supported: target.HasSessionProbe, requiredKfuncs: []string{"bpf_task_from_vpid", "bpf_cgroup_from_id", "bpf_task_under_cgroup"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if !tc.supported {
				testenv.SkipUnavailable(t, "target kernel lacks capability for %s", tc.name)
			}
			for _, kfunc := range tc.requiredKfuncs {
				var kf *btf.Func
				if err := hostBTF.TypeByName(kfunc, &kf); err != nil {
					testenv.SkipUnavailable(t, "host BTF lacks %s: %v", kfunc, err)
				}
			}
			elfBytes, err := testCompileObject("testdata/objects.go", tc.entry, ebpf.Syscall, &internal.Options{
				License:   "GPL",
				EnableBTF: true,
				KernelBTF: hostBTF,
			})
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", tc.entry, err)
			}
			col, err := testenv.LoadCollectionFromELF(t, tc.entry, elfBytes, ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats})
			if err != nil {
				t.Fatalf("load %s:\n%s", tc.entry, testenv.FormatKernelLoadError(err))
			}
			if ret, err := col.Programs[tc.entry].Run(&ebpf.RunOptions{Context: make([]byte, 8)}); err != nil || ret != 0 {
				t.Fatalf("%s.Run = (%d, %v), want (0, nil)", tc.entry, ret, err)
			}
		})
	}
}

func TestBPFMapsRingPayload(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectMapRingBuffer)
	testenv.RequireKernel(t)
	for _, entry := range []string{"RingPayloadSend", "RingPayloadReused", "RingWordsSend"} {
		t.Run(entry, func(t *testing.T) {
			coll, err := kernelTestCollection(t, "internal/testdata/maps.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatal(err)
			}
			name, want := "RingPayloads", make([]byte, 48)
			binary.NativeEndian.PutUint64(want[16:], 3)
			binary.NativeEndian.PutUint32(want[24:], 4)
			binary.NativeEndian.PutUint32(want[28:], 5)
			copy(want[32:], "task")
			if entry == "RingPayloadSend" {
				binary.NativeEndian.PutUint64(want, 1)
			}
			if entry == "RingWordsSend" {
				name, want = "RingWords", make([]byte, 16)
				for i := range 2 {
					want[8*i] = byte(2*i + 1)
					binary.NativeEndian.PutUint32(want[8*i+4:], uint32(2*i+2))
				}
			}
			reader, err := ringbuf.NewReader(coll.Maps[name])
			if err != nil {
				t.Fatal(err)
			}
			defer reader.Close()
			run := func() uint32 {
				t.Helper()
				action, _, err := testenv.ProgramTest(t, coll.Programs[entry], make([]byte, 64))
				if err != nil {
					t.Fatal(err)
				}
				return action
			}
			if action := run(); action != testenv.XDPPass {
				t.Fatalf("action=%d", action)
			}
			reader.SetDeadline(time.Now().Add(time.Second))
			record, err := reader.Read()
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(record.RawSample, want) {
				t.Fatalf("record=%x want=%x", record.RawSample, want)
			}
			if entry == "RingPayloadSend" {
				var mutated uint64
				if err := coll.Maps["RingSendState"].Lookup(uint32(1), &mutated); err != nil {
					t.Fatal(err)
				}
				if mutated != 'x' {
					t.Fatalf("comm=%d, want x", mutated)
				}
				attempts := uint64(1)
				for attempts < 200 {
					attempts++
					if run() == testenv.XDPDrop {
						break
					}
				}
				var effects uint64
				if err := coll.Maps["RingSendState"].Lookup(uint32(0), &effects); err != nil {
					t.Fatal(err)
				}
				if attempts == 200 || effects != attempts {
					t.Fatalf("attempts=%d RHS effects=%d", attempts, effects)
				}
			}
		})
	}
}

func TestStdlibSlogHandlers(t *testing.T) {
	testenv.SetSubject(t, testenv.SubjectStdlibIO)
	in := make([]byte, 256)
	in[0] = 42
	in[1] = 7
	in[2] = 1
	in[3] = 5
	runCases(t, []testCase{
		{subject: testenv.SubjectStdlibIO, source: "testdata/stdlib.go", entry: "StdlibSlogJSONEmpty", fn: fixtures.StdlibSlogJSONEmpty, inputs: []any{make([]byte, 256)}},
		{subject: testenv.SubjectStdlibIO, source: "testdata/stdlib.go", entry: "StdlibSlogTextEmpty", fn: fixtures.StdlibSlogTextEmpty, inputs: []any{make([]byte, 256)}},
		{subject: testenv.SubjectStdlibIO, source: "testdata/stdlib.go", entry: "StdlibSlogJSONUint", fn: fixtures.StdlibSlogJSONUint, inputs: []any{in}},
		{subject: testenv.SubjectStdlibIO, source: "testdata/stdlib.go", entry: "StdlibSlogJSONBool", fn: fixtures.StdlibSlogJSONBool, inputs: []any{in}},
		{subject: testenv.SubjectStdlibIO, source: "testdata/stdlib.go", entry: "StdlibSlogJSONStrings", fn: fixtures.StdlibSlogJSONStrings, inputs: []any{in}},
		{subject: testenv.SubjectStdlibIO, source: "testdata/stdlib.go", entry: "StdlibSlogTextBool", fn: fixtures.StdlibSlogTextBool, inputs: []any{in}},
		{subject: testenv.SubjectStdlibIO, source: "testdata/stdlib.go", entry: "StdlibSlogTextQuoted", fn: fixtures.StdlibSlogTextQuoted, inputs: []any{in}},
		{subject: testenv.SubjectStdlibIO, source: "testdata/stdlib.go", entry: "StdlibSlogJSONLevelFilter", fn: fixtures.StdlibSlogJSONLevelFilter, inputs: []any{in}},
		{subject: testenv.SubjectStdlibIO, source: "testdata/stdlib.go", entry: "StdlibSlogTextLevelFilter", fn: fixtures.StdlibSlogTextLevelFilter, inputs: []any{in}},
	})
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"fmt"
	"go/types"
	"math/big"
	"path/filepath"
	"sort"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

type atomicLocalCase struct {
	entry string
	input []uint32
	want  []uint32
	run   func([]uint32) []uint32
}

var atomicLocalCases = []atomicLocalCase{
	{
		entry: "AtomicLocalStoreLoad",
		want:  []uint32{0x9abcdef0, 0x12345678},
		run: func([]uint32) []uint32 {
			var cell uint64
			atomic.StoreUint64(&cell, 0x123456789abcdef0)
			value := atomic.LoadUint64(&cell)
			return []uint32{uint32(value), uint32(value >> 32)}
		},
	},
	{
		entry: "AtomicLocalAdd",
		input: []uint32{0x89abcdef, 0x01234567, 5, 0},
		want:  []uint32{0x89abcdf4, 0x01234567, 0x89abcdf4, 0x01234567},
		run: func(input []uint32) []uint32 {
			initial := uint64(input[1])<<32 | uint64(input[0])
			delta := uint64(input[3])<<32 | uint64(input[2])
			var cell uint64
			atomic.StoreUint64(&cell, initial)
			updated := atomic.AddUint64(&cell, delta)
			return []uint32{uint32(updated), uint32(updated >> 32), uint32(atomic.LoadUint64(&cell)), uint32(atomic.LoadUint64(&cell) >> 32)}
		},
	},
	{
		entry: "AtomicLocalSwap",
		input: []uint32{0, 23, 91},
		want:  []uint32{23, 91},
		run: func(input []uint32) []uint32 {
			var cell uint32
			atomic.StoreUint32(&cell, input[1])
			old := atomic.SwapUint32(&cell, input[2])
			return []uint32{old, atomic.LoadUint32(&cell)}
		},
	},
	{
		entry: "AtomicLocalCompareAndSwap",
		want:  []uint32{1, 0x12345678},
		run: func([]uint32) []uint32 {
			var cell uint32
			atomic.StoreUint32(&cell, 7)
			first := atomic.CompareAndSwapUint32(&cell, 7, 0x12345678)
			second := atomic.CompareAndSwapUint32(&cell, 7, 0xabcdef01)
			var flags uint32
			if first {
				flags |= 1
			}
			if second {
				flags |= 2
			}
			return []uint32{flags, atomic.LoadUint32(&cell)}
		},
	},
	{
		entry: "AtomicLocalBitwise",
		want:  []uint32{0xf3, 0x30, 0xb0},
		run: func([]uint32) []uint32 {
			var cell uint32
			atomic.StoreUint32(&cell, 0xf3)
			oldAnd := atomic.AndUint32(&cell, 0x3c)
			oldOr := atomic.OrUint32(&cell, 0x80)
			return []uint32{oldAnd, oldOr, atomic.LoadUint32(&cell)}
		},
	},
	{
		entry: "AtomicLocalTypedAdd",
		want:  []uint32{6, 4, 6, 4},
		run: func([]uint32) []uint32 {
			var cell atomic.Uint64
			cell.Store(0x100000002)
			updated := cell.Add(0x300000004)
			loaded := cell.Load()
			return []uint32{uint32(updated), uint32(updated >> 32), uint32(loaded), uint32(loaded >> 32)}
		},
	},
	{
		entry: "AtomicLocalTypedInt32",
		want:  []uint32{0xfffffff0, 0xfffffff3},
		run: func([]uint32) []uint32 {
			var cell atomic.Int32
			cell.Store(-16)
			old := cell.Or(3)
			return []uint32{uint32(old), uint32(cell.Load())}
		},
	},
	{
		entry: "AtomicLocalTypedInt64",
		want:  []uint32{2, 0, 2, 0},
		run: func([]uint32) []uint32 {
			var cell atomic.Int64
			cell.Store(-2)
			updated := cell.Add(4)
			loaded := cell.Load()
			return []uint32{uint32(updated), uint32(uint64(updated) >> 32), uint32(loaded), uint32(uint64(loaded) >> 32)}
		},
	},
	{
		entry: "AtomicLocalTypedUint32",
		want:  []uint32{0x20, 0x20},
		run: func([]uint32) []uint32 {
			var cell atomic.Uint32
			cell.Store(0xfffffff0)
			updated := cell.Add(0x30)
			return []uint32{updated, cell.Load()}
		},
	},
	{
		entry: "AtomicLocalTypedUintptr",
		want:  []uint32{9, 17},
		run: func([]uint32) []uint32 {
			var cell atomic.Uintptr
			cell.Store(9)
			old := cell.Swap(17)
			return []uint32{uint32(old), uint32(cell.Load())}
		},
	},
	{
		entry: "AtomicLocalBool",
		want:  []uint32{3},
		run: func([]uint32) []uint32 {
			var cell atomic.Bool
			cell.Store(true)
			loaded := cell.Load()
			swapped := cell.CompareAndSwap(true, false)
			failed := cell.CompareAndSwap(true, true)
			current := cell.Load()
			var flags uint32
			if loaded {
				flags |= 1
			}
			if swapped {
				flags |= 2
			}
			if failed {
				flags |= 4
			}
			if current {
				flags |= 8
			}
			return []uint32{flags}
		},
	},
	{
		entry: "AtomicLocalWrap",
		want:  []uint32{1},
		run: func([]uint32) []uint32 {
			var cell uint32
			atomic.StoreUint32(&cell, ^uint32(0))
			return []uint32{atomic.AddUint32(&cell, 2)}
		},
	},
}

func TestAtomicLocalHostReference(t *testing.T) {
	for _, test := range atomicLocalCases {
		t.Run(test.entry, func(t *testing.T) {
			got := test.run(append([]uint32(nil), test.input...))
			if !equalUint32s(got, test.want) {
				t.Fatalf("host sync/atomic result = %#v, want %#v", got, test.want)
			}
		})
	}
}

func TestAtomicAddressRequiresFixedNaturalAlignment(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	if sizes == nil {
		t.Fatal("amd64 gc sizes are unavailable")
	}
	known := func(offset int64, alignment int) pointerFactIR {
		return pointerFactIR{
			kind:      pointerStack,
			offset:    integerRange{min: big.NewInt(offset), max: big.NewInt(offset)},
			alignment: alignment,
		}
	}
	for _, test := range []struct {
		name string
		fact pointerFactIR
		want bool
	}{
		{name: "aligned uint64", fact: known(0, 8), want: true},
		{name: "under-aligned uint64", fact: known(4, 4), want: false},
		{name: "unknown offset", fact: pointerFactIR{offset: integerRange{min: big.NewInt(0)}, alignment: 8}, want: false},
	} {
		t.Run(test.name, func(t *testing.T) {
			if got := atomicAddressAligned(test.fact, types.Typ[types.Uint64], sizes); got != test.want {
				t.Fatalf("atomicAddressAligned() = %t, want %t", got, test.want)
			}
		})
	}
}

func TestAtomicLocalEntriesCompileAndSharedStateRejects(t *testing.T) {
	for _, test := range atomicLocalCases {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/atomic.go", test.entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if spec == nil || len(spec.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty XDP program", spec)
			}
		})
	}

	spec, err := testCompileFile("testdata/atomic.go", "AtomicSharedGlobalUnsupported", ebpf.XDP)
	if err == nil || spec != nil || !strings.Contains(err.Error(), "requires a sync/atomic typed value") {
		t.Fatalf("legacy raw shared atomic CompileFile() = (%v, %v), want a typed-global requirement", spec, err)
	}
	if !strings.Contains(err.Error(), "atomic.go:") {
		t.Fatalf("legacy raw shared atomic diagnostic %q has no source location", err)
	}
}

func TestAtomicPackageGlobalsLowerTruraqAtomics(t *testing.T) {
	for _, entry := range []string{
		"AtomicGlobalAddDiscard",
		"AtomicGlobalAddReturn",
		"AtomicGlobalCompareAndSwap",
		"AtomicGlobalSwapAndBitwise",
		"AtomicGlobalInt32AndUint32",
	} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/atomic.go", entry, ebpf.TracePoint, &Options{License: "GPL"})
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", entry, err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse %s object: %v", entry, err)
			}
			program := collection.Programs[entry]
			if program == nil {
				t.Fatalf("object has no %s program", entry)
			}
			if data := collection.Maps[".bss"]; data == nil || data.ValueSize == 0 {
				t.Fatalf(".bss map = %#v, want package-global atomic storage", data)
			}
			for _, name := range []string{
				"AtomicGlobalDropped", "AtomicGlobalActive", "AtomicGlobalEnabled",
				"AtomicGlobalCount32", "AtomicGlobalLimit32",
			} {
				variable := collection.Variables[name]
				if variable == nil || variable.SectionName != ".bss" || variable.Constant() || variable.Type == nil {
					t.Fatalf("global atomic variable %q = %#v, want typed writable .bss metadata", name, variable)
				}
			}
			var foundAtomic bool
			for _, instruction := range program.Instructions {
				if instruction.OpCode.Class() == asm.StXClass && instruction.OpCode.Mode() == asm.AtomicMode {
					foundAtomic = true
					break
				}
			}
			if !foundAtomic {
				t.Fatalf("%s has no BPF_ATOMIC instruction", entry)
			}
		})
	}
}

type scOperation struct {
	write       string
	writeValue  int
	read        string
	readResult  string
	requireRead string
	require     int
}

func enumerateSequentiallyConsistent(programs [][]scOperation) map[string][]int {
	outcomes := make(map[string][]int)
	positions := make([]int, len(programs))
	reads := make(map[string]int)
	values := map[string]int{}
	var walk func()
	walk = func() {
		done := true
		for thread, program := range programs {
			if positions[thread] < len(program) {
				done = false
				operation := program[positions[thread]]
				if operation.requireRead != "" && reads[operation.requireRead] != operation.require {
					positions[thread]++
					walk()
					positions[thread]--
					continue
				}
				previous, hadPrevious := values[operation.write]
				if operation.write != "" {
					values[operation.write] = operation.writeValue
				}
				if operation.read != "" {
					reads[operation.readResult] = values[operation.read]
				}
				positions[thread]++
				walk()
				positions[thread]--
				if operation.write != "" {
					if hadPrevious {
						values[operation.write] = previous
					} else {
						delete(values, operation.write)
					}
				}
				if operation.read != "" {
					delete(reads, operation.readResult)
				}
			}
		}
		if done {
			keys := make([]string, 0, len(reads))
			for key := range reads {
				keys = append(keys, key)
			}
			sort.Strings(keys)
			outcome := make([]int, len(keys))
			for index, key := range keys {
				outcome[index] = reads[key]
			}
			outcomes[fmt.Sprint(outcome)] = outcome
		}
	}
	walk()
	return outcomes
}

func TestAtomicSequentialConsistencyLitmusOracle(t *testing.T) {
	tests := []struct {
		name     string
		programs [][]scOperation
		forbid   []int
		allow    [][]int
	}{
		{
			name: "store-buffering forbids both-zero",
			programs: [][]scOperation{
				{{write: "x", writeValue: 1}, {read: "y", readResult: "r0"}},
				{{write: "y", writeValue: 1}, {read: "x", readResult: "r1"}},
			},
			forbid: []int{0, 0},
			allow:  [][]int{{0, 1}, {1, 0}},
		},
		{
			name: "message-passing published flag implies payload",
			programs: [][]scOperation{
				{{write: "payload", writeValue: 42}, {write: "flag", writeValue: 1}},
				{{read: "flag", readResult: "flag"}, {read: "payload", readResult: "payload", requireRead: "flag", require: 1}},
			},
			forbid: []int{1, 0},
			allow:  [][]int{{0}, {1, 42}},
		},
		{
			name: "iriw forbids contradictory independent-read order",
			programs: [][]scOperation{
				{{write: "x", writeValue: 1}},
				{{write: "y", writeValue: 1}},
				{{read: "x", readResult: "r0x"}, {read: "y", readResult: "r0y"}},
				{{read: "y", readResult: "r1y"}, {read: "x", readResult: "r1x"}},
			},
			forbid: []int{1, 0, 0, 1},
			allow:  [][]int{{0, 0, 0, 0}},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			outcomes := enumerateSequentiallyConsistent(test.programs)
			if _, exists := outcomes[fmt.Sprint(test.forbid)]; exists {
				t.Fatalf("sequentially consistent model admitted forbidden outcome %v", test.forbid)
			}
			if len(outcomes) == 0 {
				t.Fatal("model produced no executions")
			}
			for _, allowed := range test.allow {
				if _, exists := outcomes[fmt.Sprint(allowed)]; !exists {
					t.Errorf("sequentially consistent model omitted allowed outcome %v", allowed)
				}
			}
		})
	}
}

func equalUint32s(left, right []uint32) bool {
	if len(left) != len(right) {
		return false
	}
	for index := range left {
		if left[index] != right[index] {
			return false
		}
	}
	return true
}

func TestSyncAtomicUsesPrivateStackSubsetAndRejectsPointerValues(t *testing.T) {
	supported := []string{
		"AtomicAddUint64", "AtomicTypedAdd", "AtomicAnd", "AtomicTypedOr",
		"AtomicCompareAndSwap", "AtomicTypedLoad", "AtomicTypedStore", "AtomicSwap", "AtomicTypedBool",
	}
	for _, entry := range supported {
		t.Run(entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/atomic.go", entry, ebpf.TracePoint)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if spec == nil || len(spec.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want a nonempty program", spec)
			}
		})
	}
	unsupported := []struct {
		entry string
		want  string
	}{
		{entry: "AtomicTypedPointer", want: "outside the scalar local subset"},
		{entry: "AtomicTypedValue", want: "outside the scalar local subset"},
		{entry: "AtomicLegacyPointer", want: "requires integer storage"},
	}
	for _, test := range unsupported {
		t.Run(test.entry, func(t *testing.T) {
			spec, err := testCompileFile("testdata/atomic.go", test.entry, ebpf.TracePoint)
			if err == nil || spec != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want error containing %q", spec, err, test.want)
			}
			if !strings.Contains(err.Error(), "atomic.go:") {
				t.Fatalf("error %q does not identify a source position", err)
			}
		})
	}
}

func TestSyncAtomicResolutionUsesDeclarationIdentity(t *testing.T) {
	spec, err := testCompileFile("testdata/atomic.go", "LocalAtomicLookalike", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileFile() error = %v", err)
	}
	if spec == nil || len(spec.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want a nonempty program", spec)
	}
}

func TestAtomicArrayAdd(t *testing.T) {
	dir := writeTempRURAQModule(t, map[string]string{"atomic.go": `package testpkg
import("sync/atomic";"ruraq.dev")
var counts=make(ruraq.Array[atomic.Uint64],4)
var signed=make(ruraq.Array[atomic.Int64],4)
func Count(*ruraq.Tracepoint){counts[1].Add(1);if signed[2].Add(-1)==0{counts[0].Add(1)}}
`})
	object, err := testCompileObject(filepath.Join(dir, "atomic.go"), "Count", ebpf.TracePoint, &Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	var add, fetch int
	for _, ins := range spec.Programs["Count"].Instructions {
		if ins.OpCode.Class() != asm.StXClass || ins.OpCode.Mode() != asm.AtomicMode {
			continue
		}
		switch ins.OpCode.AtomicOp() {
		case asm.AddAtomic:
			add++
		case asm.FetchAdd:
			fetch++
		}
	}
	if add != 2 || fetch != 1 {
		t.Fatalf("atomic add=%d fetch-add=%d", add, fetch)
	}
}

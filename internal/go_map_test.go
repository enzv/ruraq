// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"go/token"
	"go/types"
	"math"
	"reflect"
	"strings"
	"testing"

	"ruraq.dev/internal/bpf"
	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

func TestCompileBoundedNativeGoMaps(t *testing.T) {
	for _, entry := range []string{
		"NativeGoMapLookup",
		"NativeGoMapPaddedStructKey",
		"NativeGoMapPaddedStructKeyRange",
		"NativeGoMapArrayKey",
		"NativeGoMapFloatSignedZero",
		"NativeGoMapFloatNaNKey",
		"NativeGoMapOverwriteDelete",
		"NativeGoMapClearAndLength",
		"NativeGoMapAbsentValue",
		"NativeGoMapBranchBound",
		"NativeGoMapIdentityThroughAlias",
		"NativeGoMapReadOnlyRangeSum",
		"NativeGoMapDeleteCurrentDuringRange",
		"NativeGoMapDeleteFutureDuringRange",
		"NativeGoMapInsertDuringRange",
		"NativeGoMapUpdateCurrentDuringRange",
		"NativeGoMapBoundedPopulation",
		"NativeGoMapBoundedLifecycle",
		"NativeNilGoMapReads",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/go_map.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile bounded Go map entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileObjectNativeGoMapAggregateKeys(t *testing.T) {
	for _, entry := range []string{"NativeGoMapPaddedStructKey", "NativeGoMapPaddedStructKeyRange", "NativeGoMapArrayKey", "NativeGoMapFloatSignedZero", "NativeGoMapFloatNaNKey"} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/go_map.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			program := collection.Programs[entry]
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("object program = %#v, want non-empty entry %q", program, entry)
			}
			if len(collection.Maps) != 0 {
				t.Fatalf("object maps = %v, want invocation-local Go map storage", mapKeys(collection.Maps))
			}
			if _, err := collection.Types.AnyTypeByName("ruraq_func_0"); err != nil {
				t.Fatalf("object has no BTF entry function: %v", err)
			}
		})
	}
}

func TestCompileNativeGoMapRejectsUnboundedMutation(t *testing.T) {
	program, err := testCompileFile("testdata/go_map.go", "NativeGoMapUpdateInLoopRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "map cardinality is unbounded") || !strings.Contains(err.Error(), "go_map.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located unbounded map-growth rejection", program, err)
	}
}

func TestCompileNativeGoMapRejectsTableAboveStackBudget(t *testing.T) {
	program, err := testCompileFile("testdata/go_map.go", "NativeGoMapPopulationExceedsStackRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "native map table exceeds the 512-byte stack budget") || !strings.Contains(err.Error(), "go_map.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located map resource rejection", program, err)
	}
}

func TestCompileNilGoMapUpdateRejectsUnwinding(t *testing.T) {
	program, err := testCompileFile("testdata/go_map.go", "NativeNilGoMapUpdateRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "assignment to a nil Go map panics") || !strings.Contains(err.Error(), "go_map.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located nil-map panic rejection", program, err)
	}
}

func TestNativeGoMapBoundedPopulationHostReference(t *testing.T) {
	values := make(map[uint32]uint32, 1)
	for index := uint32(0); index < 32; index++ {
		values[index] = index + 1
	}
	want := []uint32{32, 32}
	got := []uint32{uint32(len(values)), values[31]}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("native Go map reference = %v, want %v", got, want)
	}
}

func TestNativeGoMapBoundedLifecycleHostReference(t *testing.T) {
	values := make(map[uint32]uint32, 1)
	for index := uint32(0); index < 32; index++ {
		values[index] = index + 1
	}
	if got := len(values); got != 32 {
		t.Fatalf("map length before delete = %d, want 32", got)
	}
	delete(values, 7)
	if _, present := values[7]; present {
		t.Fatal("deleted key 7 is still present")
	}
	clear(values)
	if got := uint32(len(values)); got != 0 {
		t.Fatalf("map length after clear = %d, want 0", got)
	}
	const wantOutput = uint32(0)
	if got := uint32(len(values)); got != wantOutput {
		t.Fatalf("host reference output = %d, want %d", got, wantOutput)
	}
}

func TestNativeGoMapRangeMutationHostReferences(t *testing.T) {
	t.Run("delete current entry", func(t *testing.T) {
		values := map[uint32]uint32{3: 30, 5: 50}
		var count, sum uint32
		for key, value := range values {
			count++
			sum += key + value
			delete(values, key)
		}
		if count != 2 || sum != 88 || len(values) != 0 {
			t.Fatalf("delete-current range = count %d, sum %d, len %d; want 2, 88, 0", count, sum, len(values))
		}
	})

	t.Run("delete not-yet-visited entry", func(t *testing.T) {
		for iteration := 0; iteration < 32; iteration++ {
			values := map[uint32]uint32{3: 30, 5: 50}
			var count, sum uint32
			for key := range values {
				count++
				sum += key
				if key == 3 {
					delete(values, 5)
				}
			}
			if (count != 1 && count != 2) || (sum != 3 && sum != 8) || len(values) != 1 {
				t.Fatalf("delete-future range = count %d, sum %d, len %d", count, sum, len(values))
			}
			if _, hasThree := values[3]; !hasThree {
				t.Fatal("delete-future range removed the wrong key")
			}
			if _, hasFive := values[5]; hasFive {
				t.Fatal("delete-future range retained deleted key 5")
			}
		}
	})

	t.Run("insert during range", func(t *testing.T) {
		for iteration := 0; iteration < 32; iteration++ {
			values := map[uint32]uint32{3: 30, 5: 50}
			var count, sum uint32
			for key, value := range values {
				count++
				sum += key + value
				if key == 3 {
					values[9] = 90
				}
			}
			if (count != 2 && count != 3) || (sum != 88 && sum != 187) || len(values) != 3 {
				t.Fatalf("insert-during range = count %d, sum %d, len %d", count, sum, len(values))
			}
		}
	})

	t.Run("update current entry", func(t *testing.T) {
		values := map[uint32]uint32{3: 30, 5: 50}
		var count, sum uint32
		for key, value := range values {
			values[key] = value + 1
			count++
			sum += values[key]
		}
		if count != 2 || sum != 82 || len(values) != 2 {
			t.Fatalf("update-current range = count %d, sum %d, len %d; want 2, 82, 2", count, sum, len(values))
		}
	})
}

func TestNativeGoMapPaddedStructKeyHostReference(t *testing.T) {
	values := make(map[struct {
		Prefix uint8
		Value  uint32
		Suffix int16
	}]uint32, 1)
	first := struct {
		Prefix uint8
		Value  uint32
		Suffix int16
	}{Prefix: 3, Value: 0x11223344, Suffix: -7}
	values[first] = 11
	second := struct {
		Prefix uint8
		Value  uint32
		Suffix int16
	}{}
	second.Suffix = -7
	second.Value = 0x11223344
	second.Prefix = 3
	values[second] = 22
	lookup := first
	value, present := values[lookup]
	presentWord := uint32(0)
	if present {
		presentWord = 1
	}
	got := []uint32{uint32(len(values)), value, presentWord}
	want := []uint32{1, 22, 1}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("native Go padded-key reference = %v, want %v", got, want)
	}
}

func TestNativeGoMapPaddedStructKeyRangeHostReference(t *testing.T) {
	type key struct {
		Prefix uint8
		Value  uint32
		Suffix int16
	}
	values := map[key]uint32{{Prefix: 3, Value: 7, Suffix: 2}: 11}
	var got uint32
	for item, value := range values {
		got += uint32(item.Prefix) + item.Value + uint32(item.Suffix) + value
	}
	const want = uint32(23)
	if got != want {
		t.Fatalf("native Go struct-key range sum = %d, want %d", got, want)
	}
}

func TestNativeGoMapArrayKeyHostReference(t *testing.T) {
	type key [2]uint16
	values := make(map[key]uint32, 1)
	lookup := key{3, 7}
	values[lookup] = 11
	alias := values
	lookup[0] = 99
	alias[key{3, 7}] = 22
	value, present := values[key{3, 7}]
	_, mutatedKeyPresent := values[lookup]
	presentWord, mutatedKeyPresentWord := uint32(0), uint32(0)
	if present {
		presentWord = 1
	}
	if mutatedKeyPresent {
		mutatedKeyPresentWord = 1
	}
	got := []uint32{uint32(len(values)), value, presentWord, mutatedKeyPresentWord}
	want := []uint32{1, 22, 1, 0}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("native Go array-key reference = %v, want %v", got, want)
	}
}

func TestNativeGoMapFloatSignedZeroHostReference(t *testing.T) {
	values := make(map[float32]uint32, 1)
	values[math.Float32frombits(0)] = 11
	values[math.Float32frombits(0x80000000)] = 22
	value, present := values[math.Float32frombits(0)]
	presentValue := uint32(0)
	if present {
		presentValue = 1
	}
	got := []uint32{uint32(len(values)), value, presentValue}
	want := []uint32{1, 22, 1}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("native Go signed-zero-key reference = %v, want %v", got, want)
	}
}

func TestNativeGoMapFloatNaNKeyHostReference(t *testing.T) {
	values := make(map[float64]uint32, 1)
	nan := math.Float64frombits(0x7ff8000000000001)
	values[nan] = 11
	values[nan] = 22
	value, present := values[nan]
	presentValue := uint32(0)
	if present {
		presentValue = 1
	}
	got := []uint32{uint32(len(values)), value, presentValue}
	want := []uint32{2, 0, 0}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("native Go NaN-key reference = %v, want %v", got, want)
	}
}

func TestPlanGoMapKeyPartsIncludesFloatFieldsAndExcludesPadding(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	keyType := types.NewStruct([]*types.Var{
		types.NewField(token.NoPos, nil, "Prefix", types.Typ[types.Uint8], false),
		types.NewField(token.NoPos, nil, "Small", types.Typ[types.Float32], false),
		types.NewField(token.NoPos, nil, "Large", types.Typ[types.Float64], false),
	}, []string{"", "", ""})

	parts, ok := bpf.PlanGoMapKeyParts(keyType, sizes)
	if !ok {
		t.Fatal("planGoMapKeyParts() rejected a comparable struct containing float32 and float64 fields")
	}
	want := []bpf.GoMapKeyPart{
		{Offset: 0, Size: 1, Typ: types.Typ[types.Uint8]},
		{Offset: 4, Size: 4, Typ: types.Typ[types.Float32]},
		{Offset: 8, Size: 8, Typ: types.Typ[types.Float64]},
	}
	if len(parts) != len(want) {
		t.Fatalf("key parts = %+v, want %+v", parts, want)
	}
	for index := range want {
		if parts[index].Offset != want[index].Offset || parts[index].Size != want[index].Size ||
			!types.Identical(parts[index].Typ, want[index].Typ) {
			t.Errorf("key part %d = %+v, want %+v", index, parts[index], want[index])
		}
	}
}

func TestPlanGoMapKeyPartsSupportsScalarFloatWidths(t *testing.T) {
	sizes := types.SizesFor("gc", "amd64")
	for _, typ := range []types.Type{types.Typ[types.Float32], types.Typ[types.Float64]} {
		parts, ok := bpf.PlanGoMapKeyParts(typ, sizes)
		if !ok || len(parts) != 1 || parts[0].Offset != 0 || parts[0].Size != scalarWidth(typ)/8 {
			t.Errorf("planGoMapKeyParts(%s) = (%+v, %t), want one width-matched part", typ, parts, ok)
		}
	}
}

func TestCompileNativeGoMapFloatKeyAvoidsCalleeSavedScratch(t *testing.T) {
	masks := map[int64]bool{
		0x7f800000:         true,
		0x007fffff:         true,
		0x7fffffff:         true,
		0x7ff0000000000000: true,
		0x000fffffffffffff: true,
		0x7fffffffffffffff: true,
	}
	for _, entry := range []string{"NativeGoMapFloatSignedZero", "NativeGoMapFloatNaNKey"} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/go_map.go", entry, ebpf.XDP, &Options{License: "GPL"})
			if err != nil {
				t.Fatal(err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			program := spec.Programs[entry]
			if program == nil {
				t.Fatalf("compiled object is missing %s", entry)
			}
			sawMask := false
			for _, ins := range program.Instructions {
				if !masks[ins.Constant] {
					continue
				}
				sawMask = true
				if ins.Dst >= asm.R6 && ins.Dst <= asm.R9 {
					t.Fatalf("float key mask load clobbers callee-saved register %s: %v", ins.Dst, ins)
				}
			}
			if !sawMask {
				t.Fatalf("expected IEEE-754 float key mask loads in %s", entry)
			}
		})
	}
}

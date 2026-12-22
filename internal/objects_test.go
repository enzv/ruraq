// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"
)

func TestKernel_Objects_TaskOwnership(t *testing.T) {
	subject(t, subjectOwnership)
	requireKernelObjectIntegration(t)
	requireKernelKfuncs(t, taskAcquireKfunc, taskReleaseKfunc)

	const entry = "TaskAcquireRelease"
	artifact := kernelProgramArtifact{source: "internal/testdata/objects.go", entry: entry, kind: ebpf.Syscall}
	object, err := kernelTestObject(t, artifact, &Options{License: "GPL", EnableCORE: true})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	recordCollection(t, spec)
	collection, err := ebpf.NewCollection(spec)
	recordKernelVerifierOutcome(t, err)
	if err != nil {
		var verifierError *ebpf.VerifierError
		if errors.As(err, &verifierError) && deniedKernelKfunc(verifierError) != "" {
			skipUnsupported(t, "syscall-kfunc-denied", "kernel does not permit a task ownership kfunc in a syscall program: %+v", verifierError)
		}
		t.Fatalf("load a CO-RE task ownership program: %s", formatKernelLoadError(err))
	}
	defer collection.Close()

	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	want := uint32(unix.Gettid())
	result, err := kernelSyscallProgramRun(t, collection.Programs[entry])
	if err != nil || result != 0 {
		t.Fatalf("task program = (%d, %v)", int32(result), err)
	}
	var pid uint32
	if err := collection.Maps["TaskPID"].Lookup(uint32(0), &pid); err != nil || pid != want {
		t.Fatalf("owned task PID after release = (%d, %v), want current thread %d", pid, err, want)
	}
}

func TestCompileTaskOwnershipRejectsInvalidUse(t *testing.T) {
	for _, test := range []struct {
		entry string
		want  string
	}{
		{"TaskReleaseBorrowed", "original owned reference returned by Acquire"},
		{"TaskAcquireLeak", "owned object is not released"},
		{"TaskDoubleRelease", "release the same object more than once"},
		{"TaskReadReleased", "live ownership reference"},
		{"TaskReleaseUnchecked", "requires a nil-check"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/objects.go", test.entry, ebpf.Syscall, &Options{License: "GPL", EnableCORE: true})
			if object != nil || err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v), want error containing %q", test.entry, len(object), err, test.want)
			}
		})
	}
}

func TestCompileKernelSocketOwnershipRejectsInvalidUse(t *testing.T) {
	for _, tc := range []struct{ entry, want string }{
		{"KernelSocketLeak", "owned object is not released"},
		{"KernelSocketDoubleClose", "release the same object more than once"},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/objects.go", tc.entry, ebpf.Syscall, &Options{License: "GPL"})
			if object != nil || err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v), want error containing %q", tc.entry, len(object), err, tc.want)
			}
		})
	}
}

func TestObjectKfuncExternLinkage(t *testing.T) {
	for _, test := range []struct {
		entry  string
		names  []string
		absent string
	}{
		{"TaskAcquireRelease", []string{taskAcquireKfunc, taskReleaseKfunc}, "bpf_obj_new_impl"},
		{"TaskDeferredClose", []string{taskAcquireKfunc, taskReleaseKfunc}, "bpf_obj_new_impl"},
		{"KptrSetAndClear", []string{"bpf_obj_new_impl", "bpf_obj_drop_impl"}, taskAcquireKfunc},
		{"ArenaAllocateRelease", []string{"bpf_arena_alloc_pages", "bpf_arena_free_pages"}, "bpf_obj_new_impl"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/objects.go", test.entry, ebpf.Syscall, &Options{License: "GPL", EnableCORE: true})
			if err != nil {
				t.Fatal(err)
			}
			spec, err := btf.LoadSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			if _, err := spec.AnyTypeByName(test.absent); !errors.Is(err, btf.ErrNotFound) {
				t.Errorf("unreferenced extern %s: got %v, want absent from BTF", test.absent, err)
			}
			var ksyms *btf.Datasec
			if err := spec.TypeByName(".ksyms", &ksyms); err != nil {
				t.Fatal(err)
			}
			for _, name := range test.names {
				var decl *btf.Func
				if err := spec.TypeByName(name, &decl); err != nil {
					t.Fatal(err)
				}
				if decl.Linkage != btf.ExternFunc {
					t.Errorf("%s BTF linkage = %v, want extern", name, decl.Linkage)
				}
				var found bool
				for _, symbol := range ksyms.Vars {
					if symbol.Type == decl {
						found = true
						break
					}
				}
				if !found {
					t.Errorf("extern %s is missing from .ksyms", name)
				}
			}
		})
	}
}

func TestKernel_Objects_KptrOwnership(t *testing.T) {
	subject(t, subjectOwnership)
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

func TestKernel_Objects_ArenaAllocation(t *testing.T) {
	subject(t, subjectArena)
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
	requireKernelTests(t)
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
				skipUnsupported(t, name, "kernel does not expose required kfunc %s", name)
			}
			t.Fatalf("look up kernel kfunc %s: %v", name, err)
		}
	}
}

func loadKernelObjectCollection(t *testing.T, source, entry string, replacements map[string]*ebpf.Map) *ebpf.Collection {
	t.Helper()
	artifact := kernelProgramArtifact{source: source, entry: entry, kind: ebpf.Syscall}
	object, err := kernelTestObject(t, artifact, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile %s object: %v", entry, err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse %s ELF and BTF: %v", entry, err)
	}
	recordCollection(t, spec)
	collection, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{MapReplacements: replacements})
	recordKernelVerifierOutcome(t, err)
	if err != nil {
		var verifierError *ebpf.VerifierError
		if errors.As(err, &verifierError) {
			if kfunc := deniedKernelKfunc(verifierError); kfunc != "" {
				skipUnsupported(t, "syscall-kfunc-denied", "kernel BTF exposes %s but the verifier does not permit it from a sleepable syscall program\nfull verifier log:\n%s", kfunc, strings.Join(verifierError.Log, "\n"))
			}
			if entry == "ArenaAllocateRelease" && verifierHasUntypedArenaReturn(verifierError) {
				skipUnsupported(t, "arena-pointer", "kernel exposes arena kfuncs but the verifier does not classify bpf_arena_alloc_pages as an arena pointer\nfull verifier log:\n%s", strings.Join(verifierError.Log, "\n"))
			}
			t.Fatalf("load %s object into kernel: %s", entry, formatKernelLoadError(err))
		}
	}
	if permissionUnavailable(err) {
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

func deniedKernelKfunc(verifierError *ebpf.VerifierError) string {
	if verifierError == nil {
		return ""
	}
	return deniedKernelKfuncLog(strings.Join(verifierError.Log, "\n"))
}

func deniedKernelKfuncLog(log string) string {
	for _, name := range []string{"bpf_obj_new_impl", "bpf_obj_drop_impl", "bpf_kptr_xchg", "bpf_arena_alloc_pages", "bpf_arena_free_pages", taskAcquireKfunc, taskReleaseKfunc} {
		if strings.Contains(log, "calling kernel function "+name+" is not allowed") {
			return name
		}
	}
	return ""
}

func verifierHasUntypedArenaReturn(verifierError *ebpf.VerifierError) bool {
	if verifierError == nil {
		return false
	}
	log := strings.Join(verifierError.Log, "\n")
	scalarReturn := strings.Contains(log, "R0=scalar()") || strings.Contains(log, "R0_w=scalar()")
	return strings.Contains(log, "call bpf_arena_alloc_pages") &&
		scalarReturn &&
		strings.Contains(log, "invalid mem access 'scalar'")
}

func TestDeniedKernelKfuncRequiresExactVerifierDiagnostic(t *testing.T) {
	tests := []struct {
		name string
		log  []string
		want string
	}{
		{
			name: "sleepable object allocation is unavailable",
			log:  []string{"calling kernel function bpf_obj_new_impl is not allowed"},
			want: "bpf_obj_new_impl",
		},
		{
			name: "arena free is unavailable",
			log:  []string{"processed 12 insns", "calling kernel function bpf_arena_free_pages is not allowed"},
			want: "bpf_arena_free_pages",
		},
		{
			name: "other verifier rejection is not a capability skip",
			log:  []string{"invalid mem access 'scalar'"},
		},
		{
			name: "similar diagnostic is not a capability skip",
			log:  []string{"calling kernel function bpf_obj_new_impl requires privilege"},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			got := deniedKernelKfunc(&ebpf.VerifierError{Log: test.log})
			if got != test.want {
				t.Fatalf("deniedKernelKfunc() = %q, want %q", got, test.want)
			}
		})
	}
}

func TestVerifierHasUntypedArenaReturnRequiresCompleteDiagnostic(t *testing.T) {
	tests := []struct {
		name string
		log  []string
		want bool
	}{
		{
			name: "wide register scalar return",
			log: []string{
				"call bpf_arena_alloc_pages#48755 ; R0_w=scalar()",
				"R1 invalid mem access 'scalar'",
			},
			want: true,
		},
		{
			name: "narrow register scalar return",
			log: []string{
				"call bpf_arena_alloc_pages#48755 ; R0=scalar()",
				"R1 invalid mem access 'scalar'",
			},
			want: true,
		},
		{
			name: "unrelated scalar rejection",
			log:  []string{"R1 invalid mem access 'scalar'"},
			want: false,
		},
		{
			name: "typed arena pointer rejection",
			log: []string{
				"call bpf_arena_alloc_pages#48755 ; R0=ptr_arena",
				"R1 invalid mem access 'scalar'",
			},
			want: false,
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			got := verifierHasUntypedArenaReturn(&ebpf.VerifierError{Log: test.log})
			if got != test.want {
				t.Fatalf("verifierHasUntypedArenaReturn() = %t, want %t", got, test.want)
			}
		})
	}
}

func kernelSyscallProgramRun(t *testing.T, program *ebpf.Program) (uint32, error) {
	t.Helper()
	return kernelProgramRun(t, program, &ebpf.RunOptions{Context: uint64(0)})
}

func TestKptrSetObjectMetadata(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "KptrSet", ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile Kptr.Set: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse Kptr.Set object and BTF: %v", err)
	}
	program := collection.Programs["KptrSet"]
	if program == nil {
		t.Fatalf("programs = %v, want KptrSet", collection.Programs)
	}
	mapSpec := collection.Maps["KptrRoots"]
	if mapSpec == nil || mapSpec.Type != ebpf.Array || mapSpec.ValueSize == 0 {
		t.Fatalf("KptrRoots spec = %#v, want an array map with a typed value", mapSpec)
	}
	mapValue, ok := btf.UnderlyingType(mapSpec.Value).(*btf.Struct)
	if !ok {
		t.Fatalf("map value BTF = %T, want struct", mapSpec.Value)
	}
	fieldType := mapValue.Members[0].Type
	pointer, ok := fieldType.(*btf.Pointer)
	if !ok {
		t.Fatalf("KptrRoots.Next BTF = %v, want a pointer to a __kptr-tagged type", fieldType)
	}
	taggedTarget, ok := pointer.Target.(*btf.TypeTag)
	if !ok || taggedTarget.Value != "kptr" {
		t.Fatalf("KptrRoots.Next target BTF = %v, want a __kptr type tag", pointer.Target)
	}
	mapObjectTypeID, err := collection.Types.TypeID(taggedTarget.Type)
	if err != nil {
		t.Fatalf("resolve KptrRoots.Next target type ID: %v", err)
	}
	var objectNew, objectDrop, kptrExchange int
	var allocatedObjectTypeID uint32
	for instructionIndex, instruction := range program.Instructions {
		if instruction.IsKfuncCall() {
			switch instruction.Reference() {
			case "bpf_obj_new_impl":
				objectNew++
				for _, argument := range program.Instructions[max(0, instructionIndex-3):instructionIndex] {
					if argument.OpCode.IsDWordLoad() && argument.Dst == asm.R1 && argument.Constant > 0 {
						allocatedObjectTypeID = uint32(argument.Constant)
					}
				}
			case "bpf_obj_drop_impl":
				objectDrop++
			}
		}
		if instruction.IsBuiltinCall() && asm.BuiltinFunc(instruction.Constant) == asm.FnKptrXchg {
			kptrExchange++
		}
	}
	if objectNew != 1 || objectDrop == 0 || kptrExchange != 1 {
		t.Fatalf("Kptr.Set operations = new:%d drop:%d kptr_xchg:%d, want one allocation, at least one release, and one exchange", objectNew, objectDrop, kptrExchange)
	}
	if allocatedObjectTypeID == 0 || btf.TypeID(allocatedObjectTypeID) != mapObjectTypeID {
		t.Fatalf("bpf_obj_new_impl local type ID = %d, KptrRoots.Next target type ID = %d; want the same BTF type", allocatedObjectTypeID, mapObjectTypeID)
	}
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse Kptr.Set ELF: %v", err)
	}
	defer file.Close()
	extension := file.Section(".BTF.ext")
	if extension == nil {
		t.Fatal("Kptr.Set object has no .BTF.ext section")
	}
	extensionData, err := extension.Data()
	if err != nil {
		t.Fatalf("read .BTF.ext: %v", err)
	}
	if !hasCoreRelocationKind(extensionData, coreTypeIDLocal) {
		t.Fatal("Kptr.Set .BTF.ext has no local type-ID CO-RE relocation")
	}
}

func TestKptrPackageObjectKeepsEntriesIndependentInOneBTFDomain(t *testing.T) {
	moduleRoot := materializeModule(t, "kptr_runtime")
	packageDir := filepath.Join(moduleRoot, "app", "kernel")
	objects, err := CompilePackageELFs(packageDir, nil, "", &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("CompilePackageELFs() error = %v", err)
	}
	if len(objects) != 1 {
		t.Fatalf("package ELF count = %d, want one", len(objects))
	}

	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objects[0].Object))
	if err != nil {
		t.Fatalf("parse package ELF: %v", err)
	}
	wantEntries := []string{"Clear", "SetAndReplace"}
	if len(collection.Programs) != len(wantEntries) {
		t.Fatalf("program count = %d, want %d independent entries", len(collection.Programs), len(wantEntries))
	}
	if len(collection.Maps) != 1 || collection.Maps["Roots"] == nil {
		t.Fatalf("package maps = %v, want one shared Roots map", mapsNames(collection.Maps))
	}

	mapTargetID := kptrMapTargetTypeID(t, collection.Types, collection.Maps["Roots"])
	for _, entry := range wantEntries {
		program := collection.Programs[entry]
		if program == nil || program.Type != ebpf.Syscall {
			t.Fatalf("program %q = %#v, want an independent syscall entry", entry, program)
		}
		if !programReferencesMap(program, "Roots") {
			t.Errorf("program %q has no relocation to shared Roots map", entry)
		}
	}

	set := collection.Programs["SetAndReplace"]
	var allocatedTypeID btf.TypeID
	for instructionIndex, instruction := range set.Instructions {
		if !instruction.IsKfuncCall() || instruction.Reference() != "bpf_obj_new_impl" {
			continue
		}
		for _, argument := range set.Instructions[max(0, instructionIndex-3):instructionIndex] {
			if argument.OpCode.IsDWordLoad() && argument.Dst == asm.R1 && argument.Constant > 0 {
				allocatedTypeID = btf.TypeID(argument.Constant)
			}
		}
	}
	if allocatedTypeID == 0 || allocatedTypeID != mapTargetID {
		t.Fatalf("bpf_obj_new_impl BTF type ID = %d, Roots kptr target type ID = %d; want one shared BTF type", allocatedTypeID, mapTargetID)
	}
}

func kptrMapTargetTypeID(t *testing.T, types *btf.Spec, mapSpec *ebpf.MapSpec) btf.TypeID {
	t.Helper()
	value, ok := btf.UnderlyingType(mapSpec.Value).(*btf.Struct)
	if !ok || len(value.Members) == 0 {
		t.Fatalf("map value BTF = %T, want a non-empty struct", mapSpec.Value)
	}
	pointer, ok := value.Members[0].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("map field %q BTF = %v, want a pointer", value.Members[0].Name, value.Members[0].Type)
	}
	tagged, ok := pointer.Target.(*btf.TypeTag)
	if !ok || tagged.Value != "kptr" {
		t.Fatalf("map field %q target BTF = %v, want a kptr type tag", value.Members[0].Name, pointer.Target)
	}
	typeID, err := types.TypeID(tagged.Type)
	if err != nil {
		t.Fatalf("resolve kptr target type ID: %v", err)
	}
	return typeID
}

func programReferencesMap(program *ebpf.ProgramSpec, mapName string) bool {
	for _, instruction := range program.Instructions {
		if instruction.IsLoadFromMap() && instruction.Reference() == mapName {
			return true
		}
	}
	return false
}

func TestKptrOwnershipRejectsLegacyUnsafeUse(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "KptrLocalSlotRejected", want: "slot must be a package-level Kptr variable"},
		{entry: "KptrMapUpdateRejected", want: "map Update is unavailable for values containing Kptr fields"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			_, err := testCompileObject("testdata/objects.go", test.entry, ebpf.Syscall, &Options{License: "GPL", EnableBTF: true})
			if err == nil {
				t.Fatal("CompileObject() succeeded; want an ownership or kptr-map rejection")
			}
			if !bytes.Contains([]byte(err.Error()), []byte(test.want)) {
				t.Fatalf("CompileObject() error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestKptrSetClearLowering(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "KptrSetAndClear", ebpf.Syscall, &Options{License: "GPL", EnableCORE: true})
	if err != nil {
		t.Fatalf("compile Kptr.Set/Clear fixture: %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse Kptr.Set/Clear object: %v", err)
	}
	program := collection.Programs["KptrSetAndClear"]
	if program == nil {
		t.Fatalf("programs = %v, want KptrSetAndClear", collection.Programs)
	}
	var allocate, release, exchange int
	for _, instruction := range program.Instructions {
		if instruction.IsKfuncCall() {
			switch instruction.Reference() {
			case "bpf_obj_new_impl":
				allocate++
			case "bpf_obj_drop_impl":
				release++
			}
		}
		if instruction.IsBuiltinCall() && asm.BuiltinFunc(instruction.Constant) == asm.FnKptrXchg {
			exchange++
		}
	}
	if allocate != 1 || release != 3 || exchange != 2 {
		t.Fatalf("Kptr.Set/Clear operations = new:%d drop:%d exchange:%d; want 1, 3, 2", allocate, release, exchange)
	}
}

func hasCoreRelocationKind(extension []byte, want uint32) bool {
	if len(extension) < 32 {
		return false
	}
	headerLength := binary.LittleEndian.Uint32(extension[4:8])
	relocationOffset := binary.LittleEndian.Uint32(extension[24:28])
	relocationLength := binary.LittleEndian.Uint32(extension[28:32])
	start := uint64(headerLength) + uint64(relocationOffset)
	end := start + uint64(relocationLength)
	if start > uint64(len(extension)) || end > uint64(len(extension)) || start > end {
		return false
	}
	if start+4 > end {
		return false
	}
	recordSize := uint64(binary.LittleEndian.Uint32(extension[start : start+4]))
	if recordSize < 16 {
		return false
	}
	for offset := start + 4; offset+8 <= end; {
		recordCount := binary.LittleEndian.Uint32(extension[offset+4 : offset+8])
		offset += 8
		for range recordCount {
			if offset+recordSize > end {
				return false
			}
			if binary.LittleEndian.Uint32(extension[offset+12:offset+16]) == want {
				return true
			}
			offset += recordSize
		}
	}
	return false
}

func TestKptrSetRequiresObjectOutput(t *testing.T) {
	program, err := testCompileFile("testdata/objects.go", "KptrSet", ebpf.Syscall)
	if err == nil || program != nil || !strings.Contains(err.Error(), "require CompileObject") {
		t.Fatalf("CompileFile() = (%#v, %v), want object-output rejection", program, err)
	}
}

func writeSyntheticKsockBTF(t *testing.T) *btf.Spec {
	t.Helper()
	u8 := &btf.Int{Name: "u8", Size: 1, Encoding: btf.Unsigned}
	u16 := &btf.Int{Name: "u16", Size: 2, Encoding: btf.Unsigned}
	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	voidPtr := &btf.Pointer{Target: &btf.Void{}}
	constVoidPtr := &btf.Pointer{Target: &btf.Const{Type: &btf.Void{}}}

	sockStruct := &btf.Struct{Name: "socket", Size: 128}
	sockaddrStruct := &btf.Struct{Name: "sockaddr", Size: 16}
	ksockStruct := &btf.Struct{
		Name: "bpf_ksock",
		Size: 72,
		Members: []btf.Member{
			{Name: "sock", Type: &btf.Pointer{Target: sockStruct}, Offset: 0},
		},
	}
	optsStruct := &btf.Struct{
		Name: "bpf_ksock_create_opts",
		Size: 4,
		Members: []btf.Member{
			{Name: "family", Type: u8, Offset: 0},
			{Name: "type", Type: u8, Offset: 8},
			{Name: "protocol", Type: u8, Offset: 16},
			{Name: "reserved", Type: u8, Offset: 24},
		},
	}
	inAddr := &btf.Struct{
		Name: "in_addr",
		Size: 4,
		Members: []btf.Member{
			{Name: "s_addr", Type: u32, Offset: 0},
		},
	}
	sinStruct := &btf.Struct{
		Name: "sockaddr_in",
		Size: 16,
		Members: []btf.Member{
			{Name: "sin_family", Type: u16, Offset: 0},
			{Name: "sin_port", Type: u16, Offset: 16},
			{Name: "sin_addr", Type: inAddr, Offset: 32},
			{Name: "__pad", Type: &btf.Array{Index: i32, Type: u8, Nelems: 8}, Offset: 64},
		},
	}
	in6Addr := &btf.Struct{
		Name: "in6_addr",
		Size: 16,
		Members: []btf.Member{
			{Name: "u6_addr8", Type: &btf.Array{Index: i32, Type: u8, Nelems: 16}, Offset: 0},
		},
	}
	sin6Struct := &btf.Struct{
		Name: "sockaddr_in6",
		Size: 28,
		Members: []btf.Member{
			{Name: "sin6_family", Type: u16, Offset: 0},
			{Name: "sin6_port", Type: u16, Offset: 16},
			{Name: "sin6_flowinfo", Type: u32, Offset: 32},
			{Name: "sin6_addr", Type: in6Addr, Offset: 64},
			{Name: "sin6_scope_id", Type: u32, Offset: 192},
		},
	}
	addrUnion := &btf.Union{
		Name: "bpf_ksock_addr",
		Size: 28,
		Members: []btf.Member{
			{Name: "sin", Type: sinStruct, Offset: 0},
			{Name: "sin6", Type: sin6Struct, Offset: 0},
		},
	}
	ksockPtr := &btf.Pointer{Target: ksockStruct}
	typesList := []btf.Type{
		ksockStruct,
		optsStruct,
		addrUnion,
		sockStruct,
		sockaddrStruct,
		&btf.Func{
			Name: "bpf_ksock_create",
			Type: &btf.FuncProto{
				Return: ksockPtr,
				Params: []btf.FuncParam{
					{Name: "opts", Type: constVoidPtr},
					{Name: "opts__sz", Type: u32},
					{Name: "err__uninit", Type: &btf.Pointer{Target: i32}},
				},
			},
		},
		&btf.Func{
			Name: "bpf_ksock_connect",
			Type: &btf.FuncProto{
				Return: i32,
				Params: []btf.FuncParam{
					{Name: "ks", Type: ksockPtr},
					{Name: "addr", Type: constVoidPtr},
					{Name: "addr__sz", Type: u32},
				},
			},
		},
		&btf.Func{
			Name: "bpf_ksock_acquire",
			Type: &btf.FuncProto{
				Return: ksockPtr,
				Params: []btf.FuncParam{{Name: "ks", Type: ksockPtr}},
			},
		},
		&btf.Func{
			Name: "bpf_ksock_send",
			Type: &btf.FuncProto{
				Return: i32,
				Params: []btf.FuncParam{
					{Name: "ks", Type: ksockPtr},
					{Name: "data", Type: voidPtr},
					{Name: "data__sz", Type: u32},
				},
			},
		},
		&btf.Func{
			Name: "bpf_ksock_release",
			Type: &btf.FuncProto{
				Return: &btf.Void{},
				Params: []btf.FuncParam{{Name: "ks", Type: ksockPtr}},
			},
		},
		&btf.Func{
			Name: "bpf_rcu_read_lock",
			Type: &btf.FuncProto{Return: &btf.Void{}},
		},
		&btf.Func{
			Name: "bpf_rcu_read_unlock",
			Type: &btf.FuncProto{Return: &btf.Void{}},
		},
		&btf.Func{
			Name: "bpf_lsm_socket_bind",
			Type: &btf.FuncProto{
				Return: i32,
				Params: []btf.FuncParam{
					{Name: "sock", Type: &btf.Pointer{Target: sockStruct}},
					{Name: "address", Type: &btf.Pointer{Target: sockaddrStruct}},
					{Name: "addrlen", Type: i32},
				},
			},
		},
		&btf.Func{
			Name: "bpf_lsm_socket_sendmsg",
			Type: &btf.FuncProto{
				Return: i32,
				Params: []btf.FuncParam{
					{Name: "sock", Type: &btf.Pointer{Target: sockStruct}},
					{Name: "msg", Type: &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}},
					{Name: "size", Type: i32},
				},
			},
		},
	}
	builder, err := btf.NewBuilder(typesList, nil)
	if err != nil {
		t.Fatalf("new synthetic BTF builder: %v", err)
	}
	raw, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("marshal synthetic BTF: %v", err)
	}
	spec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("load synthetic BTF: %v", err)
	}
	return spec
}

func TestCompileKfuncContractCompleteness(t *testing.T) {
	if err := validateKernelContractCatalog(); err != nil {
		t.Fatalf("validateKernelContractCatalog() = %v", err)
	}
	bad := kernelOperationContract{symbol: "bpf_bad", requiresGPL: true, abiVariant: "v1"}
	if err := validateKernelOperationContract("bpf_bad", bad); err == nil || !strings.Contains(err.Error(), "missing explicit memory effect") {
		t.Fatalf("expected missing memory effect error, got %v", err)
	}
	contradictory := kernelOperationContract{
		symbol: "bpf_bad2", memoryEffect: "none", abiVariant: "v1", requiresGPL: true,
		flags: kfAcquire, ownership: kfuncOwnershipNone, returnsVoid: true,
	}
	if err := validateKernelOperationContract("bpf_bad2", contradictory); err == nil || !strings.Contains(err.Error(), "contradictory acquire") {
		t.Fatalf("expected contradictory acquire error, got %v", err)
	}
}

func TestCompileKfuncRejectsInvalidDirective(t *testing.T) {
	cases := []struct {
		name  string
		entry string
		src   string
		want  string
	}{
		{
			name: "uncontracted symbol",
			src: `package p
import "ruraq.dev"
//ruraq:kfunc bpf_unknown_symbol
func bad() { panic("ruraq: bad is an eBPF compiler intrinsic") }
func Entry(ctx *ruraq.XDP) ruraq.XDPAction { return ruraq.XDPPass }
`,
			want: "no complete trusted kernel operation contract",
		},
		{
			name: "non-canonical package",
			src: `package p
import "ruraq.dev"
//ruraq:kfunc bpf_ksock_release
func bad(s *ruraq.KernelSocket) { panic("ruraq: bad is an eBPF compiler intrinsic") }
func Entry(ctx *ruraq.XDP) ruraq.XDPAction { return ruraq.XDPPass }
`,
			want: "restricted to the canonical ruraq package",
		},
		{
			name: "noncanonical stub body",
			src: `package p
import "ruraq.dev"
//ruraq:kfunc bpf_ksock_release
func bad(s *ruraq.KernelSocket) {}
func Entry(ctx *ruraq.XDP) ruraq.XDPAction { return ruraq.XDPPass }
`,
			want: "canonical intrinsic panic stub body",
		},
		{
			name: "wildcard symbol",
			src: `package p
import "ruraq.dev"
//ruraq:kfunc bpf_ksock_*
func bad() { panic("ruraq: bad is an eBPF compiler intrinsic") }
func Entry(ctx *ruraq.XDP) ruraq.XDPAction { return ruraq.XDPPass }
`,
			want: "must not contain wildcards",
		},
		{
			name: "missing arg",
			src: `package p
import "ruraq.dev"
//ruraq:kfunc
func bad() { panic("ruraq: bad is an eBPF compiler intrinsic") }
func Entry(ctx *ruraq.XDP) ruraq.XDPAction { return ruraq.XDPPass }
`,
			want: "requires exactly one external kernel symbol",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTempRURAQModule(t, map[string]string{"main.go": tc.src})
			_, err := CompilePackageELFs(dir, []string{"."}, "", &Options{License: "GPL"})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("CompilePackageELFs() err = %v, want substring %q", err, tc.want)
			}
		})
	}
}

func TestCompileGlobalKptrAndTelemetryPipeline(t *testing.T) {
	btfPath := writeSyntheticKsockBTF(t)
	src := `package telemetry

import (
	"encoding/binary"
	"net/netip"
	"time"
	"syscall"

	"ruraq.dev"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func Configure(addr netip.AddrPort) error {
	socket, err := ruraq.DialUDP(addr)
	if err != nil {
		return err
	}
	if err := Transport.Store(socket); err != nil {
		socket.Close()
		return err
	}
	return nil
}

func Export(payload []byte) error {
	socket, err := Transport.Acquire()
	if err != nil {
		return err
	}
	defer socket.Close()

	_, err = socket.Write(payload)
	return err
}

func InitTransport(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(
		netip.AddrFrom4([4]byte{192, 0, 2, 10}), 9000,
	)
	if err := Configure(addr); err != nil {
		return syscall.EIO
	}
	return nil
}

func DisableTransport(_ *ruraq.Syscall) error {
	if err := Transport.Store(nil); err != nil {
		return syscall.EIO
	}
	return nil
}

//ruraq:section lsm.s/socket_bind
func AuditBind(ctx *ruraq.Socket, _ *ruraq.Sockaddr, _ int32, previous int32) error {
	var payload [20]byte
	binary.BigEndian.PutUint64(payload[0:8], uint64(time.Since(time.Now())))
	binary.BigEndian.PutUint32(payload[8:12], ctx.PID())
	binary.BigEndian.PutUint32(payload[12:16], ctx.UID())
	binary.BigEndian.PutUint32(payload[16:20], uint32(previous))
	_ = Export(payload[:])
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}
`
	dir := writeTempRURAQModule(t, map[string]string{"telemetry.go": src})
	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: btfPath,
	})
	if err != nil {
		t.Fatalf("CompilePackageELFs(telemetry) failed: %v", err)
	}
	if len(objs) != 1 {
		t.Fatalf("compiled objects = %d, want 1", len(objs))
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	for _, progName := range []string{"InitTransport", "DisableTransport", "AuditBind"} {
		if spec.Programs[progName] == nil {
			t.Fatalf("missing program %s in compiled ELF", progName)
		}
	}
	transportMap := spec.Maps["Transport"]
	if transportMap == nil || transportMap.Type != ebpf.Array || transportMap.MaxEntries != 1 || transportMap.KeySize != 4 || transportMap.ValueSize != 8 {
		t.Fatalf("Transport map spec = %#v, want 1-entry Array(4, 8)", transportMap)
	}
	valStruct, ok := transportMap.Value.(*btf.Struct)
	if !ok || len(valStruct.Members) != 1 {
		t.Fatalf("Transport value BTF = %#v, want 1-member struct", transportMap.Value)
	}
	ptr, ok := valStruct.Members[0].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("Transport.ref BTF = %T, want *btf.Pointer", valStruct.Members[0].Type)
	}
	tag, ok := ptr.Target.(*btf.TypeTag)
	if !ok || tag.Value != "kptr" {
		t.Fatalf("Transport.ref target = %#v, want kptr TypeTag", ptr.Target)
	}
	st, ok := tag.Type.(*btf.Struct)
	if !ok || st.Name != "bpf_ksock" {
		t.Fatalf("Transport.ref kptr target = %#v, want Struct(bpf_ksock)", tag.Type)
	}
}

func TestCompileKptrAndKsockRejections(t *testing.T) {
	btfPath := writeSyntheticKsockBTF(t)
	cases := []struct {
		name  string
		entry string
		src   string
		want  string
	}{
		{
			name: "forbidden LSM socket_sendmsg",
			src: `package p

import (
	"ruraq.dev"
	"syscall"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

//ruraq:section lsm.s/socket_sendmsg
func Bad(_ *ruraq.Socket, _ uint64, _ int32, prev int32) error {
	s, err := Transport.Acquire()
	if err != nil {
		return syscall.Errno(-prev)
	}
	defer s.Close()
	var b [4]byte
	_, _ = s.Write(b[:])
	return syscall.Errno(-prev)
}
`,
			want: "not permitted for LSM hook socket_sendmsg",
		},
		{
			name: "non-sleepable XDP Write rejected",
			src: `package p
import "ruraq.dev"
var Transport ruraq.Kptr[ruraq.KernelSocket]
func Ingress(ctx *ruraq.XDP) ruraq.XDPAction {
	s, err := Transport.Acquire()
	if err != nil { return ruraq.XDPPass }
	defer s.Close()
	var b [4]byte
	_, _ = s.Write(b[:])
	return ruraq.XDPPass
}
`,
			want: "requires an admitted",
		},
		{
			name:  "opaque KernelSocket allocation rejected",
			entry: "KptrSetOpaqueKernelSocketRejected",
			want:  "cannot initialize opaque kernel type",
		},
		{
			name:  "local stack Kptr rejected",
			entry: "KptrLocalSlotRejected",
			want:  "slot must be a package-level Kptr",
		},
		{
			name: "manual release plus defer rejected",
			src: `package p

import (
	"ruraq.dev"
	"syscall"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func Bad(_ *ruraq.Syscall) error {
	s, err := Transport.Acquire()
	if err != nil {
		return syscall.EIO
	}
	defer s.Close()
	s.Close()
	return nil
}
`,
			want: "manual release conflicts with scheduled deferred release",
		},
		{
			name: "defer after transfer rejected",
			src: `package p

import (
	"ruraq.dev"
	"net/netip"
	"syscall"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func Bad(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), 9000)
	s, err := ruraq.DialUDP(addr)
	if err != nil {
		return syscall.EIO
	}
	defer s.Close()
	_ = Transport.Store(s)
	return nil
}
`,
			want: "deferred Close would consume it again",
		},
		{
			name: "discarded Swap old reference rejected",
			src: `package p
import "ruraq.dev"
var Transport ruraq.Kptr[ruraq.KernelSocket]
func Bad(_ *ruraq.Syscall) error {
	_, _ = Transport.Swap(nil)
	return nil
}
`,
			want: "not released",
		},
		{
			name: "unsupported Acquire on local dynamic object Kptr",
			src: `package p
import "ruraq.dev"
type Node struct { Val uint32 }
var Slot ruraq.Kptr[Node]
func Bad(_ *ruraq.Syscall) error {
	_, _ = Slot.Acquire()
	return nil
}
`,
			want: "no independent acquisition operation",
		},
		{
			name: "unsupported dynamic error type rejected",
			src: `package p

import (
	"errors"
	"ruraq.dev"
	"syscall"
)

var CustomErr = errors.New("custom")

func Bad(_ *ruraq.Syscall) error {
	if errors.Is(ruraq.ErrEmpty, CustomErr) {
		return syscall.EIO
	}
	return nil
}
`,
			want: "unsupported global storage type",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if strings.Contains(tc.name, "error") {
				subject(t, subjectError)
			} else {
				subject(t, subjectOwnership)
			}
			options := &Options{License: "GPL", EnableBTF: true, KernelBTF: btfPath}
			var err error
			if tc.entry != "" {
				_, err = testCompileObject("testdata/objects.go", tc.entry, ebpf.Syscall, options)
			} else {
				dir := writeTempRURAQModule(t, map[string]string{"bad.go": tc.src})
				_, err = CompilePackageELFs(dir, []string{"."}, "", options)
			}
			requireCompileRejection(t, err, tc.want)
		})
	}
}

func TestCompileErrorAndNetipSemantics(t *testing.T) {
	btfPath := writeSyntheticKsockBTF(t)
	src := `package p

import (
	"errors"
	"io"
	"net/netip"
	"syscall"

	"ruraq.dev"
)

func CheckErrorsAndNetip(_ *ruraq.Syscall) error {
	var e error = syscall.Errno(0)
	if e == nil {
		return syscall.EIO
	}
	if !errors.Is(e, syscall.Errno(0)) {
		return syscall.EIO
	}
	if errors.Is(ruraq.ErrEmpty, ruraq.ErrUnavailable) {
		return syscall.EIO
	}
	if !errors.Is(io.ErrShortWrite, io.ErrShortWrite) {
		return syscall.EIO
	}
	a4 := netip.AddrFrom4([4]byte{127, 0, 0, 1})
	if !a4.IsValid() || !a4.Is4() || a4.Is6() || a4.Is4In6() {
		return syscall.EIO
	}
	mapped := netip.AddrFrom16([16]byte{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 127, 0, 0, 1})
	if !mapped.IsValid() || !mapped.Is6() || !mapped.Is4In6() {
		return syscall.EIO
	}
	unmapped := mapped.Unmap()
	if !unmapped.Is4() || unmapped.Is4In6() {
		return syscall.EIO
	}
	var zero netip.AddrPort
	if zero.IsValid() || zero.Port() != 0 {
		return syscall.EIO
	}
	ap := netip.AddrPortFrom(a4, 9000)
	if !ap.IsValid() || ap.Port() != 9000 || !ap.Addr().Is4() {
		return syscall.EIO
	}
	return nil
}
`
	dir := writeTempRURAQModule(t, map[string]string{"check.go": src})
	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: btfPath,
	})
	if err != nil {
		t.Fatalf("CompilePackageELFs(CheckErrorsAndNetip) failed: %v", err)
	}
	if len(objs) != 1 {
		t.Fatalf("expected 1 object, got %d", len(objs))
	}
}

func TestCompileReferenceWriterInterface(t *testing.T) {
	btfPath := writeSyntheticKsockBTF(t)
	src := `package p

import (
	"io"
	"syscall"

	"ruraq.dev"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func SendViaWriter(_ *ruraq.Syscall) error {
	s, err := Transport.Acquire()
	if err != nil {
		return syscall.EIO
	}
	defer s.Close()
	var w io.Writer = s
 if _,err:=io.WriteString(w,"ready");err!=nil{return syscall.EIO}
 
	var buf [8]byte
	if _, err := w.Write(buf[:]); err != nil {
		return syscall.EIO
	}
	return nil
}
`
	dir := writeTempRURAQModule(t, map[string]string{"writer.go": src})
	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{
		License:   "GPL",
		EnableBTF: true,
		KernelBTF: btfPath,
	})
	if err != nil {
		t.Fatalf("CompilePackageELFs(SendViaWriter) failed: %v", err)
	}
	if len(objs) != 1 {
		t.Fatalf("expected 1 object, got %d", len(objs))
	}
}

func requireKernelKsockSupport(t *testing.T) {
	t.Helper()
	requireKernelObjectIntegration(t)
	requireKernelKfuncs(t, "bpf_ksock_create", "bpf_ksock_connect", "bpf_ksock_acquire", "bpf_ksock_send", "bpf_ksock_release", "bpf_rcu_read_lock", "bpf_rcu_read_unlock")
}

func loadKernelTempPackage(t *testing.T, files map[string]string) *ebpf.Collection {
	t.Helper()
	dir := writeTempRURAQModule(t, files)
	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{
		License:    "GPL",
		EnableBTF:  true,
		EnableCORE: true,
	})
	if err != nil {
		recordCompileOutcome(t, compileOutcomeError)
		t.Fatalf("CompilePackageELFs failed: %v", err)
	}
	recordCompileOutcome(t, compileOutcomeAccepted)
	if len(objs) != 1 {
		t.Fatalf("compiled %d objects, want 1", len(objs))
	}
	recordKernelObject(t, objs[0].Object, packageObjectEntries(objs[0])...)
	recordKernelObjectRoute(t, "object")
	recordKernelObjectSource(t, "temp:"+objs[0].PackagePath)
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	recordCollection(t, spec)
	coll, err := ebpf.NewCollection(spec)
	recordKernelVerifierOutcome(t, err)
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

func TestKernel_Objects_KptrGlobal(t *testing.T) {
	subject(t, subjectKptr)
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
	port := conn.LocalAddr().(*net.UDPAddr).Port

	src := fmt.Sprintf(`package kptrglobal

import (
 "syscall"
	"errors"
	"net/netip"

	"ruraq.dev"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func CheckEmpty(_ *ruraq.Syscall) error {
	s, err := Transport.Acquire()
	if err == nil {
		s.Close()
		return syscall.EIO
	}
	if !errors.Is(err, ruraq.ErrEmpty) {
		return syscall.EIO
	}
	return nil
}

func InitAndVerify(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), %d)
	s, err := ruraq.DialUDP(addr)
	if err != nil {
		return syscall.EIO
	}
	if err := Transport.Store(s); err != nil {
		s.Close()
		return syscall.EIO
	}
	a, err := Transport.Acquire()
	if err != nil {
		return syscall.EIO
	}
	defer a.Close()
	return nil
}

func ClearSlot(_ *ruraq.Syscall) error {
	if err := Transport.Store(nil); err != nil {
		return syscall.EIO
	}
	return nil
}
`, port)
	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
	if res, err := kernelSyscallProgramRun(t, coll.Programs["CheckEmpty"]); err != nil || res != 0 {
		t.Fatalf("CheckEmpty() = (%d, %v), want (0, nil)", res, err)
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["InitAndVerify"]); err != nil || res != 0 {
		t.Fatalf("InitAndVerify() = (%d, %v), want (0, nil)", res, err)
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["ClearSlot"]); err != nil || res != 0 {
		t.Fatalf("ClearSlot() = (%d, %v), want (0, nil)", res, err)
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["CheckEmpty"]); err != nil || res != 0 {
		t.Fatalf("CheckEmpty() after ClearSlot = (%d, %v), want (0, nil)", res, err)
	}
}

func TestKernel_Objects_KptrSwap(t *testing.T) {
	subject(t, subjectKptr)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := conn.LocalAddr().(*net.UDPAddr).Port

	src := fmt.Sprintf(`package kptrswap

import (
 "syscall"
	"net/netip"

	"ruraq.dev"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func SwapLifecycle(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), %d)
	s1, err := ruraq.DialUDP(addr)
	if err != nil {
		return syscall.EIO
	}
	old1, err := Transport.Swap(s1)
	if err != nil {
		s1.Close()
		return syscall.EIO
	}
	if old1 != nil {
		old1.Close()
		return syscall.EIO
	}
	s2, err := ruraq.DialUDP(addr)
	if err != nil {
		return syscall.EIO
	}
	old2, err := Transport.Swap(s2)
	if err != nil {
		s2.Close()
		return syscall.EIO
	}
	if old2 == nil {
		return syscall.EIO
	}
	old2.Close()
	old3, err := Transport.Swap(nil)
	if err != nil {
		return syscall.EIO
	}
	if old3 == nil {
		return syscall.EIO
	}
	old3.Close()
	return nil
}
`, port)
	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
	if res, err := kernelSyscallProgramRun(t, coll.Programs["SwapLifecycle"]); err != nil || res != 0 {
		t.Fatalf("SwapLifecycle() = (%d, %v), want (0, nil)", res, err)
	}
}

func TestKernel_Objects_DeferredRelease(t *testing.T) {
	subject(t, subjectDefer)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := conn.LocalAddr().(*net.UDPAddr).Port

	src := fmt.Sprintf(`package deferrel

import (
 "syscall"
	"net/netip"

	"ruraq.dev"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func Setup(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), %d)
	s, err := ruraq.DialUDP(addr)
	if err != nil {
		return syscall.EIO
	}
	if err := Transport.Store(s); err != nil {
		s.Close()
		return syscall.EIO
	}
	return nil
}

func EarlyReturnAndLIFO(_ *ruraq.Syscall) error {
	s1, err := Transport.Acquire()
	if err != nil {
		return syscall.EIO
	}
	defer s1.Close()
	s2, err := Transport.Acquire()
	if err != nil {
		return syscall.EIO
	}
	defer s2.Close()
	var buf [4]byte
	buf[0] = 0xab
	if _, err := s2.Write(buf[:]); err != nil {
		return syscall.EIO
	}
	return nil
}
`, port)
	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
	if res, err := kernelSyscallProgramRun(t, coll.Programs["Setup"]); err != nil || res != 0 {
		t.Fatalf("Setup() = (%d, %v), want (0, nil)", res, err)
	}
	if res, err := kernelSyscallProgramRun(t, coll.Programs["EarlyReturnAndLIFO"]); err != nil || res != 0 {
		t.Fatalf("EarlyReturnAndLIFO() = (%d, %v), want (0, nil)", res, err)
	}
}

func TestKernel_Ksock_UDP4(t *testing.T) {
	subject(t, subjectKernelSocket)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := conn.LocalAddr().(*net.UDPAddr).Port

	src := fmt.Sprintf(`package udp4

import (
 "syscall"
	"encoding/binary"
	"net/netip"

	"ruraq.dev"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func Export(payload []byte) error {
	socket, err := Transport.Acquire()
	if err != nil {
		return err
	}
	defer socket.Close()

	_, err = socket.Write(payload)
	return err
}

func RunUDP4(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), %d)
	s, err := ruraq.DialUDP(addr)
	if err != nil {
		return syscall.EIO
	}
	if err := Transport.Store(s); err != nil {
		s.Close()
		return syscall.EIO
	}
	var payload [8]byte
	binary.BigEndian.PutUint64(payload[:], 0x0102030405060708)
	if err := Export(payload[:]); err != nil {
		return syscall.EIO
	}
	return nil
}
`, port)
	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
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

func TestKernel_Ksock_UDP6(t *testing.T) {
	subject(t, subjectKernelSocket)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp6", &net.UDPAddr{IP: net.IPv6loopback, Port: 0})
	if err != nil {
		skipUnavailable(t, "IPv6 loopback unavailable in VM: %v", err)
	}
	defer conn.Close()
	port := conn.LocalAddr().(*net.UDPAddr).Port

	src := fmt.Sprintf(`package udp6

import (
 "syscall"
	"net/netip"

	"ruraq.dev"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func RunUDP6(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom16([16]byte{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}), %d)
	s, err := ruraq.DialUDP(addr)
	if err != nil {
		return syscall.EIO
	}
	defer s.Close()
	var payload [4]byte
	payload[0] = 0xde
	payload[1] = 0xad
	payload[2] = 0xbe
	payload[3] = 0xef
	n, err := s.Write(payload[:])
	if err != nil || n != 4 {
		return syscall.EIO
	}
	return nil
}
`, port)
	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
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

func TestKernel_Ksock_InitFailure(t *testing.T) {
	subject(t, subjectKernelSocket)
	requireKernelKsockSupport(t)
	src := `package initfail

import (
	"errors"
	"net/netip"
	"syscall"

	"ruraq.dev"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func InvalidAddr(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	s, err := ruraq.DialUDP(invalid)
	if err == nil {
		s.Close()
		return syscall.EIO
	}
	if !errors.Is(err, syscall.EINVAL) {
		return syscall.EIO
	}
	// Ensure slot remains empty.
	s2, err2 := Transport.Acquire()
	if err2 == nil {
		s2.Close()
		return syscall.EIO
	}
	if !errors.Is(err2, ruraq.ErrEmpty) {
		return syscall.EIO
	}
	return nil
}
`
	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
	if res, err := kernelSyscallProgramRun(t, coll.Programs["InvalidAddr"]); err != nil || res != 0 {
		t.Fatalf("InvalidAddr() = (%d, %v), want (0, nil)", res, err)
	}
}

func TestKernel_Ksock_EmptyPayload(t *testing.T) {
	subject(t, subjectKernelSocket)
	requireKernelKsockSupport(t)
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := conn.LocalAddr().(*net.UDPAddr).Port

	src := fmt.Sprintf(`package empty

import (
 "syscall"
	"net/netip"

	"ruraq.dev"
)

func SendEmpty(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), %d)
	s, err := ruraq.DialUDP(addr)
	if err != nil {
		return syscall.EIO
	}
	defer s.Close()
	n, err := s.Write(nil)
	if err != nil {
		return syscall.EIO
	}
	if n != 0 {
		return syscall.EIO
	}
	return nil
}
`, port)
	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
	res, err := kernelSyscallProgramRun(t, coll.Programs["SendEmpty"])
	if err != nil {
		t.Fatalf("SendEmpty() err = %v", err)
	}
	if res != 0 && int32(res) != -int32(unix.EIO) {
		t.Fatalf("SendEmpty() = %d, want 0 (zero-len datagram accepted) or -EIO (explicit kernel error)", res)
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

func TestKernel_Ksock_LSMExport(t *testing.T) {
	subject(t, subjectKernelSocket)
	requireKernelKsockSupport(t)
	conn1, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn1.Close()
	port1 := conn1.LocalAddr().(*net.UDPAddr).Port

	conn2, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn2.Close()
	port2 := conn2.LocalAddr().(*net.UDPAddr).Port

	src := fmt.Sprintf(`package telemetry

import (
 "syscall"
	"encoding/binary"
	"net/netip"
	"time"

	"ruraq.dev"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func Configure(addr netip.AddrPort) error {
	socket, err := ruraq.DialUDP(addr)
	if err != nil {
		return err
	}
	if err := Transport.Store(socket); err != nil {
		socket.Close()
		return err
	}
	return nil
}

func Export(payload []byte) error {
	socket, err := Transport.Acquire()
	if err != nil {
		return err
	}
	defer socket.Close()

	_, err = socket.Write(payload)
	return err
}

func InitTransport1(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), %d)
	if err := Configure(addr); err != nil {
		return syscall.EIO
	}
	return nil
}

func InitTransport2(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), %d)
	if err := Configure(addr); err != nil {
		return syscall.EIO
	}
	return nil
}

func DisableTransport(_ *ruraq.Syscall) error {
	if err := Transport.Store(nil); err != nil {
		return syscall.EIO
	}
	return nil
}

//ruraq:section lsm.s/socket_bind
func AuditBind(ctx *ruraq.Socket, _ *ruraq.Sockaddr, _ int32, previous int32) error {
	var payload [20]byte
	binary.BigEndian.PutUint64(payload[0:8], uint64(time.Since(time.Now())))
	binary.BigEndian.PutUint32(payload[8:12], ctx.PID())
	binary.BigEndian.PutUint32(payload[12:16], ctx.UID())
	binary.BigEndian.PutUint32(payload[16:20], uint32(previous))
	_ = Export(payload[:])
	if previous != 0 { return syscall.Errno(-previous) }
 return nil
}
`, port1, port2)
	coll := loadKernelTempPackage(t, map[string]string{"telemetry.go": src})

	// Attach sleepable LSM socket_bind.
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["AuditBind"]})
	if err != nil {
		t.Fatalf("AttachLSM(AuditBind): %v", err)
	}
	defer lsmLink.Close()

	// 1. Point Transport at collector 1.
	if res, err := kernelSyscallProgramRun(t, coll.Programs["InitTransport1"]); err != nil || res != 0 {
		t.Fatalf("InitTransport1() = (%d, %v), want (0, nil)", res, err)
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

	// 2. Reconfigure Transport to collector 2.
	if res, err := kernelSyscallProgramRun(t, coll.Programs["InitTransport2"]); err != nil || res != 0 {
		t.Fatalf("InitTransport2() = (%d, %v), want (0, nil)", res, err)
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

	// 3. Disable Transport and verify no further datagrams arrive.
	if res, err := kernelSyscallProgramRun(t, coll.Programs["DisableTransport"]); err != nil || res != 0 {
		t.Fatalf("DisableTransport() = (%d, %v), want (0, nil)", res, err)
	}
	ln3, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("stimulus3 net.Listen: %v", err)
	}
	ln3.Close()
	_ = conn2.SetReadDeadline(time.Now().Add(150 * time.Millisecond))
	if n3, _, err := conn2.ReadFromUDP(buf); err == nil {
		t.Fatalf("expected no datagram after DisableTransport, got %d bytes", n3)
	}
}

func TestKernel_Ksock_PinnedLifecycle(t *testing.T) {
	subject(t, subjectKernelSocket)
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
		coll, err := ebpf.NewCollection(spec)
		if err != nil {
			var ve *ebpf.VerifierError
			if errors.As(err, &ve) {
				t.Fatalf("child verifier rejected BPF collection:\n%+v", ve)
			}
			t.Fatalf("child ebpf.NewCollection: %v", err)
		}
		defer coll.Close()
		if res, err := kernelSyscallProgramRun(t, coll.Programs["Init"]); err != nil || res != 0 {
			t.Fatalf("child Init() = (%d, %v)", res, err)
		}
		if err := coll.Maps["Transport"].Pin(filepath.Join(pinDir, "transport_map")); err != nil {
			t.Fatalf("pin Transport map: %v", err)
		}
		lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["AuditBind"]})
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
		skipUnavailable(t, "bpffs unavailable at /sys/fs/bpf: %v", err)
	}
	pinDir, err := os.MkdirTemp("/sys/fs/bpf", "ruraq-ksock-pin-*")
	if err != nil {
		skipUnavailable(t, "cannot create pin directory in /sys/fs/bpf: %v", err)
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

	src := fmt.Sprintf(`package pinned
import (
 "syscall"
	"encoding/binary"
	"net/netip"
	"time"
	"ruraq.dev"
)
var Transport ruraq.Kptr[ruraq.KernelSocket]
func Export(payload []byte) error {
	socket, err := Transport.Acquire()
	if err != nil { return err }
	defer socket.Close()
	_, err = socket.Write(payload)
	return err
}
func Init(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), %d)
	s, err := ruraq.DialUDP(addr)
	if err != nil { return syscall.EIO }
	if err := Transport.Store(s); err != nil { s.Close(); return syscall.EIO }
	return nil
}
//ruraq:section lsm.s/socket_bind
func AuditBind(ctx *ruraq.Socket, _ *ruraq.Sockaddr, _ int32, previous int32) error {
	var payload [20]byte
	binary.BigEndian.PutUint64(payload[0:8], uint64(time.Since(time.Now())))
	binary.BigEndian.PutUint32(payload[8:12], ctx.PID())
	binary.BigEndian.PutUint32(payload[12:16], ctx.UID())
	binary.BigEndian.PutUint32(payload[16:20], uint32(previous))
	_ = Export(payload[:])
	if previous != 0 { return syscall.Errno(-previous) }
 return nil
}
`, port)
	dir := writeTempRURAQModule(t, map[string]string{"pinned.go": src})
	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{
		License:    "GPL",
		EnableBTF:  true,
		EnableCORE: true,
	})
	if err != nil {
		recordCompileOutcome(t, compileOutcomeError)
		t.Fatalf("CompilePackageELFs failed: %v", err)
	}
	recordCompileOutcome(t, compileOutcomeAccepted)
	if len(objs) != 1 {
		t.Fatalf("compiled %d objects, want 1", len(objs))
	}
	recordKernelObject(t, objs[0].Object, packageObjectEntries(objs[0])...)
	recordKernelObjectRoute(t, "object")
	recordKernelObjectSource(t, "temp:"+objs[0].PackagePath)
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	recordCollection(t, spec)
	elfPath := filepath.Join(t.TempDir(), "pinned.o")
	if err := os.WriteFile(elfPath, objs[0].Object, 0o600); err != nil {
		t.Fatalf("write pinned ELF: %v", err)
	}

	// Spawn separate bootstrap child process and wait for it to EXIT completely.
	cmd := exec.Command(os.Args[0], "-test.run=^TestKernel_Ksock_PinnedLifecycle$", "-test.v")
	cmd.Env = append(os.Environ(),
		"RURAQ_PINNED_BOOTSTRAP_CHILD=1",
		"RURAQ_PIN_DIR="+pinDir,
		"RURAQ_PINNED_ELF_PATH="+elfPath,
	)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("bootstrap child failed: %v\n%s", err, out)
	}
	recordKernelVerifierOutcome(t, nil)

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

func writeSyntheticFileReaderBTF(t *testing.T, mutate func(types *[]btf.Type)) *btf.Spec {
	t.Helper()
	u16 := &btf.Int{Name: "umode_t", Size: 2, Encoding: btf.Unsigned}
	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	u64 := &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	i64 := &btf.Int{Name: "loff_t", Size: 8, Encoding: btf.Signed}

	inodeStruct := &btf.Struct{
		Name: "inode",
		Size: 128,
		Members: []btf.Member{
			{Name: "i_mode", Type: u16, Offset: 0},
			{Name: "i_size", Type: i64, Offset: 640},
		},
	}
	fileStruct := &btf.Struct{
		Name: "file",
		Size: 128,
		Members: []btf.Member{
			{Name: "f_mode", Type: u32, Offset: 32},
			{Name: "f_inode", Type: &btf.Pointer{Target: inodeStruct}, Offset: 256},
		},
	}
	bprmStruct := &btf.Struct{
		Name: "linux_binprm",
		Size: 128,
		Members: []btf.Member{
			{Name: "file", Type: &btf.Pointer{Target: fileStruct}, Offset: 704},
		},
	}
	dynptrStruct := &btf.Struct{
		Name: "bpf_dynptr",
		Size: 16,
		Members: []btf.Member{
			{Name: "__opaque", Type: &btf.Array{Index: u32, Type: u64, Nelems: 2}, Offset: 0},
		},
	}

	bprmHook := &btf.Func{
		Name: "bpf_lsm_bprm_check_security",
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "bprm", Type: &btf.Pointer{Target: bprmStruct}},
			},
		},
	}
	fileOpenHook := &btf.Func{
		Name: "bpf_lsm_file_open",
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "file", Type: &btf.Pointer{Target: fileStruct}},
			},
		},
	}
	fromFile := &btf.Func{
		Name: "bpf_dynptr_from_file",
		Tags: []string{"bpf_kfunc"},
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "file", Type: &btf.Pointer{Target: fileStruct}},
				{Name: "flags", Type: u32},
				{Name: "ptr__uninit", Type: &btf.Pointer{Target: dynptrStruct}},
			},
		},
	}
	discardFile := &btf.Func{
		Name: "bpf_dynptr_file_discard",
		Tags: []string{"bpf_kfunc"},
		Type: &btf.FuncProto{
			Return: i32,
			Params: []btf.FuncParam{
				{Name: "dynptr", Type: &btf.Pointer{Target: dynptrStruct}},
			},
		},
	}

	allTypes := []btf.Type{inodeStruct, fileStruct, bprmStruct, dynptrStruct, bprmHook, fileOpenHook, fromFile, discardFile}
	if mutate != nil {
		mutate(&allTypes)
	}
	builder, err := btf.NewBuilder(allTypes, nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder: %v", err)
	}
	raw, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("btf.Builder.Marshal: %v", err)
	}
	spec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}
	return spec
}

func TestCompileFileReader(t *testing.T) {
	btfSpec := writeSyntheticFileReaderBTF(t, nil)

	cases := []struct {
		name  string
		files map[string]string
		entry string
	}{
		{
			name: "shared_package_is_elf",
			files: map[string]string{
				"binaryinspect/elf.go": `package binaryinspect

import "io"

func IsELF(r io.ReaderAt) (bool, error) {
	var magic [4]byte
	if _, err := r.ReadAt(magic[:], 0); err != nil {
		return false, err
	}
	return magic == [4]byte{0x7f, 'E', 'L', 'F'}, nil
}
`,
				"main.go": `package policy

import (
	"syscall"

	"example.com/testpkg/binaryinspect"
	"ruraq.dev"
)

//ruraq:section lsm.s/bprm_check_security
func CheckExec(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	ok, err := binaryinspect.IsELF(bprm.File())
	if err != nil || !ok {
		return syscall.EACCES
	}
	return nil
}
`,
			},
			entry: "CheckExec",
		},
		{
			name: "direct_alias_and_phi",
			files: map[string]string{
				"main.go": `package policy

import (
	"io"
	"syscall"

	"ruraq.dev"
)

//ruraq:section lsm.s/bprm_check_security
func CheckAliasPhi(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	r1 := bprm.File()
	var r io.ReaderAt
	if previous == 0 {
		r = r1
	} else {
		r = bprm.File()
	}
	var buf [8]byte
	n, err := r.ReadAt(buf[:], 0)
	if err != nil && err != io.EOF {
		return nil
	}
	if n == 0 {
		return nil
	}
	return nil
}
`,
			},
			entry: "CheckAliasPhi",
		},
		{
			name: "ordinary_concrete_reader_at_non_sleepable",
			files: map[string]string{
				"main.go": `package ordinary

import (
	"io"

	"ruraq.dev"
)

type memReader uint32

func (m memReader) ReadAt(p []byte, off int64) (int, error) {
	if off < 0 || off >= 4 {
		return 0, io.EOF
	}
	if len(p) == 0 {
		return 0, nil
	}
	p[0] = byte(m >> (uint(off) * 8))
	if len(p) > 1 {
		return 1, io.EOF
	}
	return 1, nil
}

func readFirst(r io.ReaderAt) byte {
	var out [1]byte
	_, _ = r.ReadAt(out[:], 0)
	return out[0]
}

func Filter(ctx *ruraq.XDP) ruraq.XDPAction {
	m := memReader(0x04030201)
	if readFirst(m) == 1 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}
`,
			},
			entry: "Filter",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTempRURAQModule(t, tc.files)
			objs, err := CompilePackageELFs(dir, []string{"."}, tc.entry, &Options{
				License:    "GPL",
				EnableBTF:  true,
				EnableCORE: true,
				KernelBTF:  btfSpec,
			})
			if err != nil {
				t.Fatalf("CompilePackageELFs failed: %v", err)
			}
			if len(objs) != 1 {
				t.Fatalf("compiled %d objects, want 1", len(objs))
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
			if err != nil {
				t.Fatalf("LoadCollectionSpecFromReader: %v", err)
			}
			prog := spec.Programs[tc.entry]
			if prog == nil {
				t.Fatalf("missing program %q", tc.entry)
			}
			if tc.name == "ordinary_concrete_reader_at_non_sleepable" {
				for _, ins := range prog.Instructions {
					if ins.Reference() == "bpf_dynptr_from_file" || ins.Reference() == "bpf_dynptr_file_discard" {
						t.Fatalf("ordinary concrete io.ReaderAt unexpectedly emitted file dynptr kfunc %q", ins.Reference())
					}
				}
			}
		})
	}
}

func TestCompileFileReaderBTFAndCleanup(t *testing.T) {
	btfSpec := writeSyntheticFileReaderBTF(t, nil)
	dir := writeTempRURAQModule(t, map[string]string{
		"main.go": `package policy

import (
	"io"
	"syscall"

	"ruraq.dev"
)

//ruraq:section lsm.s/bprm_check_security
func Inspect(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var buf [8]byte
	n, err := bprm.File().ReadAt(buf[:], 1<<33)
	if err == io.EOF || err == syscall.EINVAL || err == syscall.EFAULT || err == io.ErrShortWrite {
		return nil
	}
	if n > 0 && buf[0] == 0x7f {
		return nil
	}
	return nil
}
`,
	})
	objs, err := CompilePackageELFs(dir, []string{"."}, "Inspect", &Options{
		License:    "GPL",
		EnableBTF:  true,
		EnableCORE: true,
		KernelBTF:  btfSpec,
	})
	if err != nil {
		t.Fatalf("CompilePackageELFs failed: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	prog := spec.Programs["Inspect"]
	if prog == nil {
		t.Fatal("missing Inspect program")
	}
	if prog.Type != ebpf.LSM {
		t.Fatalf("program type = %v, want LSM", prog.Type)
	}
	if prog.AttachType != ebpf.AttachLSMMac {
		t.Fatalf("attach type = %v, want AttachLSMMac", prog.AttachType)
	}
	if prog.Flags&unix.BPF_F_SLEEPABLE == 0 {
		t.Fatalf("expected BPF_F_SLEEPABLE flag, got %#x", prog.Flags)
	}
	if prog.SectionName != "lsm.s/bprm_check_security" {
		t.Fatalf("section = %q, want lsm.s/bprm_check_security", prog.SectionName)
	}

	var sawFromFile, sawDiscard, sawDynptrRead int
	var fromIdx, readIdx, discardIdx int
	for idx, ins := range prog.Instructions {
		switch {
		case ins.Reference() == "bpf_dynptr_from_file":
			sawFromFile++
			fromIdx = idx
		case ins.Reference() == "bpf_dynptr_file_discard":
			sawDiscard++
			discardIdx = idx
		case ins.OpCode.JumpOp() == asm.Call && !ins.IsFunctionCall() && ins.Constant == int64(asm.FnDynptrRead):
			sawDynptrRead++
			readIdx = idx
		}
	}
	if sawFromFile != 1 || sawDiscard != 1 || sawDynptrRead != 1 {
		t.Fatalf("expected 1 from_file, 1 dynptr_read, 1 file_discard; got %d, %d, %d", sawFromFile, sawDynptrRead, sawDiscard)
	}
	if !(fromIdx < readIdx && readIdx < discardIdx) {
		t.Fatalf("expected order from_file (%d) < dynptr_read (%d) < file_discard (%d)", fromIdx, readIdx, discardIdx)
	}

	// Control-flow proof of the dynptr state machine over the emitted entry function.
	succ := instructionSuccessors(t, prog.Instructions)
	isRead := func(i int) bool { return i == readIdx }
	isDiscard := func(i int) bool { return i == discardIdx }
	isFrom := func(i int) bool { return i == fromIdx }
	isExit := func(i int) bool { return prog.Instructions[i].OpCode.JumpOp() == asm.Exit }

	// No discard is reachable from entry without first attempting the constructor.
	if reachable(succ, []int{0}, isFrom, isDiscard) {
		t.Fatal("file_discard is reachable before bpf_dynptr_from_file")
	}
	// A pre-constructor path reaches exit without initializing the dynptr.
	if !reachable(succ, []int{0}, isFrom, isExit) {
		t.Fatal("no pre-constructor exit path (negative offset, nil file, zero length, EOF)")
	}
	// Every continuation after the constructor reaches discard before exit.
	if reachable(succ, succ[fromIdx], isDiscard, isExit) {
		t.Fatal("a path after bpf_dynptr_from_file reaches exit without file_discard")
	}
	// The constructor-failure path reaches discard without executing the read.
	if !reachable(succ, succ[fromIdx], isRead, isDiscard) {
		t.Fatal("constructor failure path does not reach file_discard while skipping dynptr_read")
	}
	// The read reaches discard on both its success and failure continuations.
	if reachable(succ, succ[readIdx], isDiscard, isExit) {
		t.Fatal("a path after dynptr_read reaches exit without file_discard")
	}
	// Discard executes at most once per attempted constructor.
	if reachable(succ, succ[discardIdx], isFrom, isDiscard) {
		t.Fatal("file_discard can execute twice for one constructor")
	}
}

// instructionSuccessors builds an intra-function control-flow graph from
// linked BPF instructions, treating calls as fall-through.
func instructionSuccessors(t *testing.T, insns asm.Instructions) [][]int {
	t.Helper()
	rawToIndex := make(map[int]int, len(insns))
	raw := 0
	rawOffsets := make([]int, len(insns))
	for i, ins := range insns {
		rawToIndex[raw] = i
		rawOffsets[i] = raw
		raw += int(ins.Size() / asm.InstructionSize)
	}
	succ := make([][]int, len(insns))
	for i, ins := range insns {
		next := i + 1
		op := ins.OpCode
		if !op.Class().IsJump() {
			if next < len(insns) {
				succ[i] = []int{next}
			}
			continue
		}
		switch op.JumpOp() {
		case asm.Exit:
			continue
		case asm.Call:
			if next < len(insns) {
				succ[i] = []int{next}
			}
			continue
		}
		targetRaw := rawOffsets[i] + int(ins.Size()/asm.InstructionSize) + int(ins.Offset)
		target, ok := rawToIndex[targetRaw]
		if !ok {
			t.Fatalf("instruction %d (%v) jumps to unknown raw offset %d", i, ins, targetRaw)
		}
		if op.JumpOp() == asm.Ja {
			succ[i] = []int{target}
			continue
		}
		succ[i] = []int{target}
		if next < len(insns) {
			succ[i] = append(succ[i], next)
		}
	}
	return succ
}

// reachable reports whether any node satisfying goal is reachable from start
// without passing through a node satisfying stop (stop nodes are not expanded).
func reachable(succ [][]int, start []int, stop, goal func(int) bool) bool {
	seen := make(map[int]bool)
	work := append([]int(nil), start...)
	for len(work) > 0 {
		n := work[len(work)-1]
		work = work[:len(work)-1]
		if seen[n] {
			continue
		}
		seen[n] = true
		if goal(n) {
			return true
		}
		if stop(n) {
			continue
		}
		work = append(work, succ[n]...)
	}
	return false
}

func TestCompileFileReaderReachabilityAndStackBudget(t *testing.T) {
	// Combined BTF containing both ksock and file dynptr contracts.
	ksockSpec := writeSyntheticKsockBTF(t)
	fileSpec := writeSyntheticFileReaderBTF(t, nil)
	var combined []btf.Type
	seen := make(map[string]bool)
	for _, sp := range []*btf.Spec{ksockSpec, fileSpec} {
		for typ, err := range sp.All() {
			if err != nil {
				t.Fatalf("spec.All: %v", err)
			}
			if named, ok := typ.(interface{ TypeName() string }); ok && named.TypeName() != "" {
				key := fmt.Sprintf("%T:%s", typ, named.TypeName())
				if seen[key] {
					continue
				}
				seen[key] = true
			}
			combined = append(combined, typ)
		}
	}
	builder, err := btf.NewBuilder(combined, nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder: %v", err)
	}
	raw, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("Marshal combined BTF: %v", err)
	}
	combinedSpec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("LoadSpecFromReader combined BTF: %v", err)
	}

	dir := writeTempRURAQModule(t, map[string]string{
		"main.go": `package mixed

import (
	"ruraq.dev"
	"syscall"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func exportBytes(p []byte) error {
	sock, err := Transport.Acquire()
	if err != nil {
		return err
	}
	defer sock.Close()
	_, err = sock.Write(p)
	return err
}

//ruraq:section lsm.s/bprm_check_security
func FileAndSocket(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var magic [4]byte
	if _, err := bprm.File().ReadAt(magic[:], 0); err != nil {
		return nil
	}
	sock, err := Transport.Acquire()
	if err != nil {
		return nil
	}
	_, _ = sock.Write(magic[:])
	sock.Close()
	_ = exportBytes(magic[:])
	return nil
}
`,
	})
	objs, err := CompilePackageELFs(dir, []string{"."}, "FileAndSocket", &Options{
		License:    "GPL",
		EnableBTF:  true,
		EnableCORE: true,
		KernelBTF:  combinedSpec,
	})
	if err != nil {
		t.Fatalf("CompilePackageELFs mixed file+socket failed: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	prog := spec.Programs["FileAndSocket"]
	if prog == nil {
		t.Fatal("missing FileAndSocket program")
	}
	refs := make(map[string]bool)
	for _, ins := range prog.Instructions {
		if ref := ins.Reference(); ref != "" {
			refs[ref] = true
		}
	}
	for _, want := range []string{"bpf_dynptr_from_file", "bpf_dynptr_file_discard", "bpf_ksock_acquire", "bpf_ksock_send", "bpf_ksock_release"} {
		if !refs[want] {
			t.Fatalf("missing expected kfunc %q in mixed program (refs=%v)", want, refs)
		}
	}

	// The dynptr slot address passed to from_file (R3) and discard (R1) must be
	// the same 8-byte-aligned frame offset with 16 bytes inside the 512-byte frame.
	slotArg := func(at int, reg asm.Register) (int32, bool) {
		for i := at - 1; i >= 0 && i >= at-12; i-- {
			ins := prog.Instructions[i]
			if ins.Dst == reg && ins.OpCode.ALUOp() == asm.Add && ins.OpCode.Source() == asm.ImmSource && ins.OpCode.Class().IsALU() {
				return int32(ins.Constant), true
			}
		}
		return 0, false
	}
	var fromSlot, discardSlot int32
	var haveFrom, haveDiscard bool
	for idx, ins := range prog.Instructions {
		switch ins.Reference() {
		case "bpf_dynptr_from_file":
			fromSlot, haveFrom = slotArg(idx, asm.R3)
		case "bpf_dynptr_file_discard":
			discardSlot, haveDiscard = slotArg(idx, asm.R1)
		}
	}
	if !haveFrom || !haveDiscard {
		t.Fatalf("dynptr slot address not found (from=%v discard=%v)", haveFrom, haveDiscard)
	}
	if fromSlot != discardSlot {
		t.Fatalf("from_file slot %d differs from discard slot %d", fromSlot, discardSlot)
	}
	if fromSlot >= 0 || fromSlot%8 != 0 || fromSlot < -512 || fromSlot+16 > 0 {
		t.Fatalf("dynptr slot offset %d is not an aligned in-frame 16-byte slot", fromSlot)
	}
	// The slot must not overlap any socket scratch address passed to ksock kfuncs
	// within the same BPF function frame.
	funcOf := make([]int, len(prog.Instructions))
	fn, fromFunc := 0, -1
	for idx, ins := range prog.Instructions {
		if idx > 0 && ins.Symbol() != "" {
			fn++
		}
		funcOf[idx] = fn
		if ins.Reference() == "bpf_dynptr_from_file" {
			fromFunc = fn
		}
	}
	for idx, ins := range prog.Instructions {
		if !strings.HasPrefix(ins.Reference(), "bpf_ksock_") || funcOf[idx] != fromFunc {
			continue
		}
		for _, reg := range []asm.Register{asm.R1, asm.R2, asm.R3} {
			if off, ok := slotArg(idx, reg); ok && off < 0 && off < fromSlot+16 && fromSlot < off+8 {
				t.Fatalf("socket kfunc %s argument at fp%d overlaps dynptr slot fp%d", ins.Reference(), off, fromSlot)
			}
		}
	}
}

func TestCompileFileReaderRejectsInvalidUse(t *testing.T) {
	btfSpec := writeSyntheticFileReaderBTF(t, nil)

	cases := []struct {
		name    string
		src     string
		license string
		btfSpec *btf.Spec
		want    string
	}{
		{
			name: "non_sleepable_lsm",
			src: `package bad

import (
	"ruraq.dev"
	"syscall"
)

//ruraq:section lsm/bprm_check_security
func Bad(bprm *ruraq.BinaryParameters, previous int32) error {
	var buf [4]byte
	_, _ = bprm.File().ReadAt(buf[:], 0)
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}
`,
			want: "sleepable",
		},
		{
			name: "wrong_lsm_hook",
			src: `package bad

import (
	"ruraq.dev"
	"syscall"
)

//ruraq:section lsm.s/file_open
func Bad(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}
`,
			want: "is not struct linux_binprm *",
		},
		{
			name: "allocate_binary_parameters",
			src: `package bad

import (
	"ruraq.dev"
	"syscall"
)

//ruraq:section lsm.s/bprm_check_security
func Bad(bprm *ruraq.BinaryParameters, previous int32) error {
	var fake ruraq.BinaryParameters
	var buf [4]byte
	_, _ = fake.File().ReadAt(buf[:], 0)
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}
`,
			want: "allocated",
		},
		{
			name: "escape_reader_to_global",
			src: `package bad

import (
	"ruraq.dev"
	"io"
	"syscall"
)

var leaked io.ReaderAt

//ruraq:section lsm.s/bprm_check_security
func Bad(bprm *ruraq.BinaryParameters, previous int32) error {
	leaked = bprm.File()
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}
`,
			want: "global",
		},
		{
			name: "ambiguous_reader_interface_param",
			src: `package bad

import (
	"ruraq.dev"
	"io"
	"syscall"
)

type dummy struct{}

func (d *dummy) ReadAt(p []byte, off int64) (int, error) { return 0, io.EOF }
func inspect(r io.ReaderAt) int32 {
	var buf [4]byte
	_, _ = r.ReadAt(buf[:], 0)
	return 0
}

//ruraq:section lsm.s/bprm_check_security
func Bad(bprm *ruraq.BinaryParameters, previous int32) error {
	var d dummy
	_ = inspect(bprm.File()) + inspect(&d)
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}
`,
			want: "interface",
		},
		{
			name: "non_gpl_license",
			src: `package bad

import (
	"ruraq.dev"
	"syscall"
)

//ruraq:section lsm.s/bprm_check_security
func Bad(bprm *ruraq.BinaryParameters, previous int32) error {
	var buf [4]byte
	_, _ = bprm.File().ReadAt(buf[:], 0)
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}
`,
			license: "Proprietary",
			want:    "GPL",
		},
		{
			name: "missing_from_file_btf",
			src: `package bad

import (
	"ruraq.dev"
	"syscall"
)

//ruraq:section lsm.s/bprm_check_security
func Bad(bprm *ruraq.BinaryParameters, previous int32) error {
	var buf [4]byte
	_, _ = bprm.File().ReadAt(buf[:], 0)
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}
`,
			btfSpec: writeSyntheticFileReaderBTF(t, func(types *[]btf.Type) {
				filtered := (*types)[:0]
				for _, typ := range *types {
					if fn, ok := typ.(*btf.Func); ok && fn.Name == "bpf_dynptr_from_file" {
						continue
					}
					filtered = append(filtered, typ)
				}
				*types = filtered
			}),
			want: "bpf_dynptr_from_file",
		},
		{
			name: "wrong_dynptr_size_btf",
			src: `package bad

import (
	"ruraq.dev"
	"syscall"
)

//ruraq:section lsm.s/bprm_check_security
func Bad(bprm *ruraq.BinaryParameters, previous int32) error {
	var buf [4]byte
	_, _ = bprm.File().ReadAt(buf[:], 0)
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}
`,
			btfSpec: writeSyntheticFileReaderBTF(t, func(types *[]btf.Type) {
				for _, typ := range *types {
					if st, ok := typ.(*btf.Struct); ok && st.Name == "bpf_dynptr" {
						st.Size = 8
					}
				}
			}),
			want: "bpf_dynptr",
		},
		{
			name: "missing_discard_btf",
			src: `package bad

import (
	"ruraq.dev"
	"syscall"
)

//ruraq:section lsm.s/bprm_check_security
func Bad(bprm *ruraq.BinaryParameters, previous int32) error {
	var buf [4]byte
	_, _ = bprm.File().ReadAt(buf[:], 0)
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}
`,
			btfSpec: writeSyntheticFileReaderBTF(t, func(types *[]btf.Type) {
				filtered := (*types)[:0]
				for _, typ := range *types {
					if fn, ok := typ.(*btf.Func); ok && fn.Name == "bpf_dynptr_file_discard" {
						continue
					}
					filtered = append(filtered, typ)
				}
				*types = filtered
			}),
			want: "bpf_dynptr_file_discard",
		},
		{
			name: "unbounded_destination_slice",
			src: `package bad

import (
	"ruraq.dev"
	"syscall"
)

//ruraq:section lsm.s/bprm_check_security
func Bad(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var buf [600]byte
	_, _ = bprm.File().ReadAt(buf[:], 0)
	return nil
}
`,
			want: "stack",
		},
		{
			name: "escape_reader_to_ringbuf",
			src: `package bad

import (
	"ruraq.dev"
	"io"
	"syscall"
)

type ev struct {
	r io.ReaderAt
}

var events = make(ruraq.RingBuffer[ev], 32768)

//ruraq:section lsm.s/bprm_check_security
func Bad(bprm *ruraq.BinaryParameters, previous int32) error {
	e := ev{r: bprm.File()}
	select {case events<-e:default:}
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}
`,
			want: "fixed-size scalar fields",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeTempRURAQModule(t, map[string]string{"main.go": tc.src})
			lic := tc.license
			if lic == "" {
				lic = "GPL"
			}
			useBTF := btfSpec
			if tc.btfSpec != nil {
				useBTF = tc.btfSpec
			}
			_, err := CompilePackageELFs(dir, []string{"."}, "Bad", &Options{
				License:    lic,
				EnableBTF:  true,
				EnableCORE: true,
				KernelBTF:  useBTF,
			})
			requireCompileRejection(t, err, tc.want)
		})
	}
}

func TestFileReaderNativeOracle(t *testing.T) {
	isELF := func(r io.ReaderAt) (bool, error) {
		var magic [4]byte
		if _, err := r.ReadAt(magic[:], 0); err != nil {
			return false, err
		}
		return magic == [4]byte{0x7f, 'E', 'L', 'F'}, nil
	}

	if ok, err := isELF(bytes.NewReader([]byte{0x7f, 'E', 'L', 'F', 2, 1})); err != nil || !ok {
		t.Fatalf("bytes.Reader ELF = (%v, %v), want (true, nil)", ok, err)
	}
	if ok, err := isELF(bytes.NewReader([]byte("#!/bin/sh\n"))); err != nil || ok {
		t.Fatalf("bytes.Reader non-ELF = (%v, %v), want (false, nil)", ok, err)
	}
	if _, err := isELF(bytes.NewReader([]byte{0x7f, 'E'})); !errors.Is(err, io.ErrUnexpectedEOF) && !errors.Is(err, io.EOF) {
		t.Fatalf("bytes.Reader short = %v, want EOF", err)
	}

	tmp := filepath.Join(t.TempDir(), "sample.elf")
	if err := os.WriteFile(tmp, []byte{0x7f, 'E', 'L', 'F', 0, 0, 0, 0}, 0o600); err != nil {
		t.Fatal(err)
	}
	f, err := os.Open(tmp)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	if ok, err := isELF(f); err != nil || !ok {
		t.Fatalf("os.File ELF = (%v, %v), want (true, nil)", ok, err)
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

func TestKernel_FileReader_ReadAt(t *testing.T) {
	subject(t, subjectStdlibIO)
	requireKernelFileDynptrSupport(t)

	trailer := []byte("RURAQREAD")
	binPath, totalSize := copySelfWithTrailer(t, 0, trailer)
	trailerOff := totalSize - int64(len(trailer))

	src := fmt.Sprintf(`package fileread

import (
	"encoding/binary"
	"io"
	"syscall"

	"ruraq.dev"
)

var Results = make(ruraq.Array[uint64], 4)

//ruraq:section lsm.s/bprm_check_security
func CheckRead(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	r := bprm.File()
	var hdr [4]byte
	n0, err0 := r.ReadAt(hdr[:], 0)
	if err0 != nil || n0 != 4 {
		return nil
	}
	var tail [8]byte
	n1, err1 := r.ReadAt(tail[:], %d)
	if err1 != nil || n1 != 8 {
		return nil
	}
	// Verify zero-length read and negative offset contracts.
	var empty [0]byte
	nZero, errZero := r.ReadAt(empty[:], 0)
	nNeg, errNeg := r.ReadAt(hdr[:], -1)
	if nZero == 0 && errZero == nil && nNeg == 0 && errNeg == syscall.EINVAL {
		_ = Results.Update(0, uint64(binary.LittleEndian.Uint32(hdr[:])))
		_ = Results.Update(1, binary.LittleEndian.Uint64(tail[:]))
		_ = Results.Update(2, 1)
	}
	_ = io.EOF
	return nil
}
`, trailerOff)

	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["CheckRead"]})
	if err != nil {
		t.Fatalf("AttachLSM CheckRead: %v", err)
	}
	defer lsmLink.Close()

	if err := runNoopProbeExec(binPath); err != nil {
		t.Fatalf("runNoopProbeExec: %v", err)
	}
	var gotHdr, gotTail, gotFlag uint64
	if err := coll.Maps["Results"].Lookup(uint32(0), &gotHdr); err != nil {
		t.Fatal(err)
	}
	if err := coll.Maps["Results"].Lookup(uint32(1), &gotTail); err != nil {
		t.Fatal(err)
	}
	if err := coll.Maps["Results"].Lookup(uint32(2), &gotFlag); err != nil {
		t.Fatal(err)
	}
	wantHdr := uint64(binary.LittleEndian.Uint32([]byte{0x7f, 'E', 'L', 'F'}))
	wantTail := binary.LittleEndian.Uint64(trailer)
	if gotFlag != 1 || gotHdr != wantHdr || gotTail != wantTail {
		t.Fatalf("got (flag=%d, hdr=%#x, tail=%#x), want (1, %#x, %#x)", gotFlag, gotHdr, gotTail, wantHdr, wantTail)
	}
}

func TestKernel_FileReader_EOF(t *testing.T) {
	subject(t, subjectStdlibIO)
	requireKernelFileDynptrSupport(t)

	trailer := []byte("END!")
	binPath, totalSize := copySelfWithTrailer(t, 0, trailer)
	partialOff := totalSize - 4

	src := fmt.Sprintf(`package fileeof

import (
 "syscall"
	"encoding/binary"
	"io"

	"ruraq.dev"
)

var Results = make(ruraq.Array[uint64], 4)

//ruraq:section lsm.s/bprm_check_security
func CheckEOF(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	r := bprm.File()
	// Partial read straddling EOF: 8-byte buffer at size-4 => (4, io.EOF).
	var buf [8]byte
	nPart, errPart := r.ReadAt(buf[:], %d)
	// Exact EOF read: at size => (0, io.EOF).
	nExact, errExact := r.ReadAt(buf[:], %d)
	// Past EOF read: at size+64 => (0, io.EOF).
	nPast, errPast := r.ReadAt(buf[:], %d)

	if nPart == 4 && errPart == io.EOF &&
		nExact == 0 && errExact == io.EOF &&
		nPast == 0 && errPast == io.EOF {
		_ = Results.Update(0, uint64(binary.LittleEndian.Uint32(buf[:4])))
		_ = Results.Update(1, 1)
	}
	return nil
}
`, partialOff, totalSize, totalSize+64)

	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["CheckEOF"]})
	if err != nil {
		t.Fatalf("AttachLSM CheckEOF: %v", err)
	}
	defer lsmLink.Close()

	if err := runNoopProbeExec(binPath); err != nil {
		t.Fatalf("runNoopProbeExec: %v", err)
	}
	var gotWord, gotFlag uint64
	if err := coll.Maps["Results"].Lookup(uint32(0), &gotWord); err != nil {
		t.Fatal(err)
	}
	if err := coll.Maps["Results"].Lookup(uint32(1), &gotFlag); err != nil {
		t.Fatal(err)
	}
	wantWord := uint64(binary.LittleEndian.Uint32(trailer))
	if gotFlag != 1 || gotWord != wantWord {
		t.Fatalf("EOF check got (flag=%d, word=%#x), want (1, %#x)", gotFlag, gotWord, wantWord)
	}
}

func TestKernel_FileReader_Offset64(t *testing.T) {
	subject(t, subjectFile)
	requireKernelFileDynptrSupport(t)

	// Sparse offset strictly above 4 GiB to prove 64-bit offsets do not wrap to 32-bit.
	const highOffset int64 = (1 << 32) + 4096
	trailer := []byte("HIGH64OK")
	binPath, _ := copySelfWithTrailer(t, highOffset, trailer)

	src := fmt.Sprintf(`package fileoff64

import (
 "syscall"
	"encoding/binary"

	"ruraq.dev"
)

var Results = make(ruraq.Array[uint64], 4)

//ruraq:section lsm.s/bprm_check_security
func CheckOffset64(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var buf [8]byte
	n, err := bprm.File().ReadAt(buf[:], %d)
	if err == nil && n == 8 {
		_ = Results.Update(0, binary.LittleEndian.Uint64(buf[:]))
		_ = Results.Update(1, 1)
	}
	return nil
}
`, highOffset)

	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["CheckOffset64"]})
	if err != nil {
		t.Fatalf("AttachLSM CheckOffset64: %v", err)
	}
	defer lsmLink.Close()

	if err := runNoopProbeExec(binPath); err != nil {
		t.Fatalf("runNoopProbeExec sparse >4GiB: %v", err)
	}
	var gotVal, gotFlag uint64
	if err := coll.Maps["Results"].Lookup(uint32(0), &gotVal); err != nil {
		t.Fatal(err)
	}
	if err := coll.Maps["Results"].Lookup(uint32(1), &gotFlag); err != nil {
		t.Fatal(err)
	}
	wantVal := binary.LittleEndian.Uint64(trailer)
	if gotFlag != 1 || gotVal != wantVal {
		t.Fatalf("64-bit offset read got (flag=%d, val=%#x), want (1, %#x)", gotFlag, gotVal, wantVal)
	}
}

func TestKernel_FileReader_PageBoundary(t *testing.T) {
	subject(t, subjectFile)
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

	src := `package pagebound

import (
	"encoding/binary"
	"syscall"

	"ruraq.dev"
)

var Results = make(ruraq.Array[uint64], 4)

//ruraq:section lsm.s/bprm_check_security
func CheckPageBoundary(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var buf [16]byte
	n, err := bprm.File().ReadAt(buf[:], 4088)
	if err == nil && n == 16 {
		_ = Results.Update(0, binary.LittleEndian.Uint64(buf[:8]))
		_ = Results.Update(1, binary.LittleEndian.Uint64(buf[8:16]))
		_ = Results.Update(2, 1)
	}
	return nil
}
`
	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
	lsmLink, err := link.AttachLSM(link.LSMOptions{Program: coll.Programs["CheckPageBoundary"]})
	if err != nil {
		t.Fatalf("AttachLSM CheckPageBoundary: %v", err)
	}
	defer lsmLink.Close()

	if err := runNoopProbeExec(binPath); err != nil {
		t.Fatalf("runNoopProbeExec: %v", err)
	}
	var got0, got1, gotFlag uint64
	_ = coll.Maps["Results"].Lookup(uint32(0), &got0)
	_ = coll.Maps["Results"].Lookup(uint32(1), &got1)
	_ = coll.Maps["Results"].Lookup(uint32(2), &gotFlag)
	want0 := binary.LittleEndian.Uint64(want[:8])
	want1 := binary.LittleEndian.Uint64(want[8:16])
	if gotFlag != 1 || got0 != want0 || got1 != want1 {
		t.Fatalf("page boundary got (%d, %#x, %#x), want (1, %#x, %#x)", gotFlag, got0, got1, want0, want1)
	}
}

func TestKernel_FileReader_SharedParser(t *testing.T) {
	subject(t, subjectStdlibIO)
	requireKernelFileDynptrSupport(t)

	binPath, _ := copySelfWithTrailer(t, 0, nil)

	files := map[string]string{
		"binaryinspect/elf.go": `package binaryinspect

import "io"

func IsELF(r io.ReaderAt) (bool, error) {
	var magic [4]byte
	if _, err := r.ReadAt(magic[:], 0); err != nil {
		return false, err
	}
	return magic == [4]byte{0x7f, 'E', 'L', 'F'}, nil
}
`,
		"main.go": `package policy

import (
	"syscall"

	"example.com/testpkg/binaryinspect"
	"ruraq.dev"
)

var Observed = make(ruraq.Array[uint64], 4)

//ruraq:section lsm.s/bprm_check_security
func CheckExec(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	ok, err := binaryinspect.IsELF(bprm.File())
	if err != nil || !ok {
		return syscall.EACCES
	}
	_ = Observed.Update(0, 1)
	return nil
}
`,
	}

	coll := loadKernelTempPackage(t, files)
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

func TestKernel_FileReader_ExecVerdict(t *testing.T) {
	subject(t, subjectFile)
	requireKernelFileDynptrSupport(t)

	allowPath, allowSize := copySelfWithTrailer(t, 0, []byte("ALLOWOK!"))
	denyPath, denySize := copySelfWithTrailer(t, 0, []byte("DENYME!!"))
	allowOff := allowSize - 8
	denyOff := denySize - 8

	src := fmt.Sprintf(`package execverdict

import (
	"encoding/binary"
	"syscall"

	"ruraq.dev"
)

var Counts = make(ruraq.Array[uint64], 4)

//ruraq:section lsm.s/bprm_check_security
func GateExec(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var tag [8]byte
	n, err := bprm.File().ReadAt(tag[:], %d)
	if err == nil && n == 8 {
		v := binary.LittleEndian.Uint64(tag[:])
		if v == %d {
			_ = Counts.Update(0, 1)
			return syscall.EACCES
		}
	}
	n2, err2 := bprm.File().ReadAt(tag[:], %d)
	if err2 == nil && n2 == 8 {
		v := binary.LittleEndian.Uint64(tag[:])
		if v == %d {
			_ = Counts.Update(1, 1)
		}
	}
	return nil
}
`, denyOff, binary.LittleEndian.Uint64([]byte("DENYME!!")), allowOff, binary.LittleEndian.Uint64([]byte("ALLOWOK!")))

	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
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
	_ = coll.Maps["Counts"].Lookup(uint32(0), &deniedCount)
	_ = coll.Maps["Counts"].Lookup(uint32(1), &allowedCount)
	if deniedCount != 1 || allowedCount != 1 {
		t.Fatalf("Counts = (denied=%d, allowed=%d), want (1, 1)", deniedCount, allowedCount)
	}
}

func TestKernel_FileReader_Repeated(t *testing.T) {
	subject(t, subjectFile)
	requireKernelFileDynptrSupport(t)

	binPath, _ := copySelfWithTrailer(t, 0, nil)
	src := `package repeated

import (
	"ruraq.dev"
	"syscall"
)

var Hits = make(ruraq.Array[uint64], 4)

//ruraq:section lsm.s/bprm_check_security
func CheckRepeated(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	r := bprm.File()
	var a [4]byte
	var b [4]byte
	n1, err1 := r.ReadAt(a[:], 0)
	n2, err2 := r.ReadAt(b[:], 0)
	if err1 == nil && err2 == nil && n1 == 4 && n2 == 4 && a == b {
		if cur := Hits.Lookup(0); cur != nil {
			_ = Hits.Update(0, *cur+1)
		}
	}
	return nil
}
`
	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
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
	if err := coll.Maps["Hits"].Lookup(uint32(0), &hits); err != nil {
		t.Fatal(err)
	}
	if hits < 5 {
		t.Fatalf("Hits = %d, want >= 5", hits)
	}
}

func TestKernel_FileReader_SocketExport(t *testing.T) {
	subject(t, subjectFile)
	requireKernelFileDynptrSupport(t)
	requireKernelKsockSupport(t)

	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	port := conn.LocalAddr().(*net.UDPAddr).Port

	trailer := []byte("TELEM001")
	binPath, totalSize := copySelfWithTrailer(t, 0, trailer)
	trailerOff := totalSize - 8

	src := fmt.Sprintf(`package telemfile

import (
 "syscall"
	"encoding/binary"
	"net/netip"

	"ruraq.dev"
)

var Transport ruraq.Kptr[ruraq.KernelSocket]

func InitTransport(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), %d)
	sock, err := ruraq.DialUDP(addr)
	if err != nil {
		return syscall.EIO
	}
	if err := Transport.Store(sock); err != nil {
		sock.Close()
		return syscall.EIO
	}
	return nil
}

func Export(payload []byte) error {
	sock, err := Transport.Acquire()
	if err != nil {
		return err
	}
	defer sock.Close()
	_, err = sock.Write(payload)
	return err
}

//ruraq:section lsm.s/bprm_check_security
func AuditExec(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var tag [8]byte
	n, err := bprm.File().ReadAt(tag[:], %d)
	if err == nil && n == 8 && binary.LittleEndian.Uint64(tag[:]) == %d {
		_ = Export(tag[:])
	}
	return nil
}
`, port, trailerOff, binary.LittleEndian.Uint64(trailer))

	coll := loadKernelTempPackage(t, map[string]string{"main.go": src})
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

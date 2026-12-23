// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
	"unsafe"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"
	"golang.org/x/tools/txtar"
)

func TestKernelProjectionTaggedFields(t *testing.T) {
	pkg, fset := loadKernelProjectionFixture(t)
	if err := validateKernelProjectionDeclarations(pkg, fset, "ruraq.dev"); err != nil {
		t.Fatalf("validateKernelProjectionDeclarations: %v", err)
	}
	projection, err := kernelProjectionFromGoType(pkg.Scope().Lookup("TaggedKernelTask").Type(), "ruraq.dev", types.SizesFor("gc", "amd64"))
	if err != nil {
		t.Fatalf("kernelProjectionFromGoType: %v", err)
	}
	accessor, err := kernelProjectionFieldAccessor(projection, "real_parent.tgid")
	if err != nil || accessor != "0:1:0" {
		t.Fatalf("nested field accessor = %q, %v; want 0:1:0", accessor, err)
	}
	if _, err := btf.Sizeof(projection.root); err != nil {
		t.Fatalf("size nested local BTF projection: %v", err)
	}
	if err := (coreRelocation{accessor: accessor, kind: unix.BPF_CORE_FIELD_EXISTS, targetType: projection.root}).validateAccessor(); err != nil {
		t.Fatalf("validate nested FieldExists accessor: %v", err)
	}
}

func TestKernelProjectionRejectsMalformedDeclarations(t *testing.T) {
	for _, test := range []struct {
		name     string
		fixture  string
		fieldTag string
		want     string
	}{
		{name: "missing tag", fixture: "missing_tag.go", want: "missing its btf tag"},
		{name: "bad path", fixture: "bad_path.go", want: "invalid btf path"},
		{name: "unsupported type", fixture: "unsupported_type.go", want: "unsupported Go type"},
	} {
		t.Run(test.name, func(t *testing.T) {
			pkg, fset := loadKernelProjectionArchiveFixture(t, test.fixture)
			if err := validateKernelProjectionDeclarations(pkg, fset, "ruraq.dev"); err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("validate projection error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestKernelProjectionValidatesNestedReferenceFields(t *testing.T) {
	pkg, _ := loadKernelProjectionFixture(t)
	projection, err := kernelProjectionFromGoType(pkg.Scope().Lookup("TaggedKernelTask").Type(), "ruraq.dev", types.SizesFor("gc", "amd64"))
	if err != nil {
		t.Fatal(err)
	}
	accessor, err := kernelProjectionFieldAccessor(projection, "real_parent.tgid")
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		name    string
		parent  btf.Type
		wantErr string
	}{
		{
			name: "matching nested field",
			parent: &btf.Struct{Name: "task_parent", Size: 4, Members: []btf.Member{{
				Name: "tgid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
			}}},
		},
		{
			name: "missing nested field",
			parent: &btf.Struct{Name: "task_parent", Size: 4, Members: []btf.Member{{
				Name: "pid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
			}}},
			wantErr: "reference BTF has no field",
		},
		{
			name: "incompatible nested field",
			parent: &btf.Struct{Name: "task_parent", Size: 8, Members: []btf.Member{{
				Name: "tgid", Type: &btf.Int{Name: "long", Size: 8, Encoding: btf.Signed},
			}}},
			wantErr: "incompatible width",
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			root := &btf.Struct{Name: "task_struct", Size: 8, Members: []btf.Member{{
				Name: "real_parent", Type: &btf.Pointer{Target: test.parent},
			}}}
			reference := entryABIReference(t, root)
			err := validateKernelProjectionTypes([]coreRelocation{{
				targetType: projection.root, accessor: accessor, kind: coreFieldByteOffset, validateTarget: true,
			}}, reference)
			if test.wantErr == "" {
				if err != nil {
					t.Fatalf("validate nested reference field: %v", err)
				}
				return
			}
			if err == nil || !strings.Contains(err.Error(), test.wantErr) {
				t.Fatalf("validate nested reference field = %v, want %q", err, test.wantErr)
			}
		})
	}
}

func TestKernelProjectionReadsNestedBTFFields(t *testing.T) {
	parent := &btf.Struct{Name: "task_parent", Size: 4, Members: []btf.Member{{
		Name: "tgid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
	}}}
	task := &btf.Struct{Name: "task_struct", Size: 16, Members: []btf.Member{
		{Name: "real_parent", Type: &btf.Pointer{Target: parent}},
		{Name: "tgid", Offset: 64, Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}},
	}}
	socketCommon := &btf.Struct{Name: "sock_common", Size: 4, Members: []btf.Member{{
		Name: "skc_daddr", Type: &btf.Int{Name: "__be32", Size: 4, Encoding: btf.Unsigned},
	}}}
	socket := &btf.Struct{Name: "sock", Size: 4, Members: []btf.Member{{
		Name: "__sk_common", Type: socketCommon,
	}}}
	union := &btf.Union{Size: 4, Members: []btf.Member{{
		Name: "tgid", Type: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
	}}}
	unionTask := &btf.Struct{Name: "task_struct", Size: 4, Members: []btf.Member{{
		Type: union,
	}}}
	for _, test := range []struct {
		entry   string
		section string
		root    *btf.Struct
		name    string
	}{
		{entry: "KernelProjectionPointerRead", section: "fentry/wake_task", root: task, name: "wake_task"},
		{entry: "KernelProjectionInlineRead", section: "fentry/wake_sock", root: socket, name: "wake_sock"},
		{entry: "KernelProjectionUnionRead", section: "fentry/wake_union", root: unionTask, name: "wake_union"},
	} {
		t.Run(test.entry, func(t *testing.T) {
			reference := kernelProjectionEntryReference(t, test.name, test.root)
			object, err := testCompileObject("testdata/objects.go", test.entry, ebpf.Tracing, &Options{
				License: "GPL", Section: test.section, EnableBTF: true, EnableCORE: true, KernelBTF: reference,
			})
			if err != nil {
				t.Fatalf("CompileObject(%s): %v", test.entry, err)
			}
			file, err := elf.NewFile(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse object: %v", err)
			}
			defer file.Close()
			section := file.Section(".BTF.ext")
			if section == nil {
				t.Fatal("object has no .BTF.ext section")
			}
			data, err := section.Data()
			if err != nil {
				t.Fatalf("read .BTF.ext: %v", err)
			}
			if !hasCoreRelocationKind(data, unix.BPF_CORE_FIELD_BYTE_OFFSET) {
				t.Fatal(".BTF.ext has no BPF_CORE_FIELD_BYTE_OFFSET relocation")
			}
		})
	}
}

func kernelProjectionEntryReference(t *testing.T, name string, root *btf.Struct) *btf.Spec {
	t.Helper()
	return entryABIReference(t, &btf.Func{
		Name: name, Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Params: []btf.FuncParam{{Name: "value", Type: &btf.Pointer{Target: root}}},
			Return: &btf.Void{},
		},
	})
}

func TestKernelProjectionByValueIsRejected(t *testing.T) {
	_, err := testCompileFile("testdata/objects.go", "KernelProjectionByValueEntry", ebpf.TracePoint)
	if err == nil || !strings.Contains(err.Error(), "KernelType projection parameter") {
		t.Fatalf("compile KernelType projection passed by value error = %v, want pointer requirement", err)
	}
}

func loadKernelProjectionFixture(t *testing.T) (*types.Package, *token.FileSet) {
	t.Helper()
	loaded, err := newCompiler().loadPackage(filepath.Join("testdata", "objects.go"), nil)
	if err != nil {
		t.Fatalf("load testdata/objects.go: %v", err)
	}
	if loaded.root == nil || loaded.root.Types == nil || loaded.root.Fset == nil {
		t.Fatal("testdata/objects.go package has incomplete type information")
	}
	return loaded.root.Types, loaded.root.Fset
}

func loadKernelProjectionArchiveFixture(t *testing.T, name string) (*types.Package, *token.FileSet) {
	t.Helper()
	data, err := os.ReadFile(filepath.Join("obj", "testdata", "kernel_projection_validation.txtar"))
	if err != nil {
		t.Fatalf("read kernel projection fixtures: %v", err)
	}
	archive := txtar.Parse(data)
	for _, fixture := range archive.Files {
		if filepath.Base(fixture.Name) != name {
			continue
		}
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, fixture.Name, fixture.Data, parser.AllErrors)
		if err != nil {
			t.Fatalf("parse kernel projection fixture %s: %v", name, err)
		}
		pkg, err := new(types.Config).Check("ruraq.dev", fset, []*ast.File{file}, nil)
		if err != nil {
			t.Fatalf("type-check kernel projection fixture %s: %v", name, err)
		}
		return pkg, fset
	}
	t.Fatalf("kernel projection fixture %s is missing", name)
	return nil, nil
}

func TestKernelProjectionFieldExistsRelocation(t *testing.T) {
	object, err := testCompileObject("testdata/objects.go", "KernelProjectionFieldExists", ebpf.Syscall,
		&Options{License: "GPL", EnableCORE: true})
	if err != nil {
		t.Fatalf("CompileObject(KernelProjectionFieldExists): %v", err)
	}
	file, err := elf.NewFile(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse object: %v", err)
	}
	defer file.Close()
	section := file.Section(".BTF.ext")
	if section == nil {
		t.Fatal("object has no .BTF.ext section")
	}
	data, err := section.Data()
	if err != nil {
		t.Fatalf("read .BTF.ext: %v", err)
	}
	if !hasCoreRelocationKind(data, unix.BPF_CORE_FIELD_EXISTS) {
		t.Fatalf(".BTF.ext has no BPF_CORE_FIELD_EXISTS relocation (kind=%d)", unix.BPF_CORE_FIELD_EXISTS)
	}
}

// loadKernelKptrPackage loads a package ELF with one BTF handle shared by its
// maps and programs. Cilium's collection loader creates independent BTF handles
// for maps and programs, while kptr ownership requires both objects to use the
// same kernel BTF identity.
func loadKernelKptrPackage(t *testing.T) (map[string]*ebpf.Program, *ebpf.Map) {
	t.Helper()

	moduleRoot := materializeModule(t, "kptr_runtime")
	packageDir := filepath.Join(moduleRoot, "app", "kernel")
	started := time.Now()
	options := &Options{License: "GPL"}
	objects, err := CompilePackageELFs(packageDir, nil, "", options)
	logKernelPhase(t, "compile-package", "kptr_runtime", time.Since(started))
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
		t.Fatalf("kptr package maps = %v, want one Roots map", mapsNames(collection.Maps))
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
					recordKernelVerifierOutcome(t, &ebpf.VerifierError{})
				}
				if denied := deniedKernelKfuncLog(loadErr.log); denied != "" {
					skipUnsupported(t, "syscall-kfunc-denied", "kernel BTF exposes %s but the verifier does not permit it from a sleepable syscall program", denied)
				}
				t.Fatalf("load %s with shared BTF: %v\nfull verifier log:\n%s", entry, err, loadErr.log)
			}
			if permissionUnavailable(err) {
				t.Fatalf("kernel rejected the enabled kptr integration load: %v", err)
			}
			t.Fatalf("load %s with shared BTF: %v", entry, err)
		}
		programs[entry] = program
		t.Cleanup(func() { program.Close() })
	}
	recordKernelVerifierOutcome(t, nil)
	return programs, roots
}

func buildSharedKptrBTF(mapSpec *ebpf.MapSpec, programs map[string]*ebpf.ProgramSpec) (*btf.Builder, *btf.Spec, error) {
	var builder btf.Builder
	for _, typ := range []btf.Type{mapSpec.Key, mapSpec.Value} {
		if typ == nil {
			continue
		}
		if _, err := builder.Add(typ); err != nil {
			return nil, nil, WrapError(fmt.Sprintf("add map BTF type %s", typ.TypeName()), err)
		}
	}

	for _, entry := range []string{"SetAndReplace", "Clear"} {
		program := programs[entry]
		if program == nil {
			return nil, nil, FormatError("package ELF has no %s program", entry)
		}
		for instructionIndex := range program.Instructions {
			function := btf.FuncMetadata(&program.Instructions[instructionIndex])
			if function == nil {
				continue
			}
			if _, err := builder.Add(function); err != nil {
				return nil, nil, WrapError(fmt.Sprintf("add %s BTF function %s", entry, function.Name), err)
			}
		}
	}

	types, err := builder.Spec()
	if err != nil {
		return nil, nil, WrapError("parse compact BTF", err)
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
		return nil, WrapError("map key BTF type ID", err)
	}
	valueTypeID, err := sharedLocalTypeID(types, spec.Value)
	if err != nil {
		return nil, WrapError("map value BTF type ID", err)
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
		return nil, WrapError("BPF_MAP_CREATE", err)
	}

	mapObject, err := ebpf.NewMapFromFD(fd)
	if err != nil {
		unix.Close(fd)
		return nil, WrapError("wrap map fd", err)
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
		return nil, FormatError("program %s is %s with flags %#x, want a sleepable syscall program", spec.Name, spec.Type, spec.Flags)
	}

	instructions := make(asm.Instructions, len(spec.Instructions))
	copy(instructions, spec.Instructions)
	if err := instructions.AssociateMap("Roots", mapObject); err != nil {
		return nil, WrapError("associate Roots map", err)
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
		return nil, WrapError("marshal program instructions", err)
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
		return nil, WrapError("wrap program fd", err)
	}
	return program, nil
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
		return WrapError("resolve compact BTF ID for kptr target", err)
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
		return 0, WrapError(fmt.Sprintf("resolve %s in shared BTF", typ.TypeName()), err)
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
		return nil, FormatError("map %s BTF value is %T, want struct", mapSpec.Name, mapSpec.Value)
	}
	for _, member := range value.Members {
		if member.Name != "next" {
			continue
		}
		pointer, ok := member.Type.(*btf.Pointer)
		if !ok {
			return nil, FormatError("map %s field next is %T, want pointer", mapSpec.Name, member.Type)
		}
		tag, ok := pointer.Target.(*btf.TypeTag)
		if !ok || tag.Value != "kptr" {
			return nil, FormatError("map %s field next target is %v, want kptr type tag", mapSpec.Name, pointer.Target)
		}
		return tag.Type, nil
	}
	return nil, FormatError("map %s has no next kptr field", mapSpec.Name)
}

func resolveKernelKfuncIDs(instructions asm.Instructions, kernelTypes *btf.Spec) error {
	for index := range instructions {
		instruction := &instructions[index]
		if !instruction.IsKfuncCall() {
			continue
		}
		name := instruction.Reference()
		if name == "" {
			return FormatError("kfunc call at instruction %d has no relocation name", index)
		}
		var function *btf.Func
		if err := kernelTypes.TypeByName(name, &function); err != nil {
			return WrapError(fmt.Sprintf("resolve kernel kfunc %s", name), err)
		}
		functionID, err := kernelTypes.TypeID(function)
		if err != nil {
			return WrapError(fmt.Sprintf("resolve kernel kfunc %s type ID", name), err)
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
			return nil, FormatError("function %s offset %d exceeds BPF func_info limit", function.Name, iterator.Offset)
		}
		functionID, err := sharedLocalTypeID(types, function)
		if err != nil {
			return nil, WrapError(fmt.Sprintf("resolve local BTF type ID for %s", function.Name), err)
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

func (err *sharedBTFProgramLoadError) Error() string {
	return fmt.Sprintf("BPF_PROG_LOAD: %v", err.err)
}

func (err *sharedBTFProgramLoadError) Unwrap() error {
	return err.err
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
			source: "internal/testdata/core_task_portability.go",
			entry:  entry,
			kind:   ebpf.TracePoint,
		}, &Options{License: "GPL", EnableCORE: true})
		if err != nil {
			t.Fatal(err)
		}
		return object
	}

	object, err := os.ReadFile(filepath.Join(dir, "core.o"))
	if err != nil {
		t.Fatalf("read shared CO-RE artifact: %v", err)
	}
	recordKernelObject(t, object, entry)
	return object
}

func TestKernel_BTF_COREPortability(t *testing.T) {
	subject(t, subjectCORE)
	requireKernelTests(t)

	object := readCOREArtifact(t)
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse shared CO-RE object: %v", err)
	}
	recordCollection(t, spec)
	if _, ok := spec.Programs["CoreTaskPortability"]; !ok {
		t.Fatalf("shared CO-RE object has no CoreTaskPortability program; programs: %v", mapKeys(spec.Programs))
	}
	if _, ok := spec.Maps["CoreTaskIDs"]; !ok {
		t.Fatalf("shared CO-RE object has no CoreTaskIDs map; maps: %v", mapKeys(spec.Maps))
	}
	if _, ok := spec.Maps["CoreTaskIP"]; !ok {
		t.Fatalf("shared CO-RE object has no CoreTaskIP map; maps: %v", mapKeys(spec.Maps))
	}
	collection, err := ebpf.NewCollection(spec)
	recordKernelVerifierOutcome(t, err)
	if permissionUnavailable(err) {
		t.Fatalf("kernel CO-RE program loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("load shared CO-RE object and apply target BTF relocations: %v", err)
	}
	defer collection.Close()

	attachment, err := link.Tracepoint("syscalls", "sys_enter_getpid", collection.Programs["CoreTaskPortability"], nil)
	if permissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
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

func TestCOREObjectRelocationKinds(t *testing.T) {
	integer := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	samples := &btf.Struct{Size: 12, Members: []btf.Member{
		{Name: "samples", Type: &btf.Array{Index: integer, Type: integer, Nelems: 3}},
	}}
	local := &btf.Struct{Name: "core_fixture", Size: 20, Members: []btf.Member{
		{Name: "count", Type: integer, Offset: 0},
		{Type: samples, Offset: 32},
		{Name: "flags", Type: integer, Offset: 131, BitfieldSize: 5},
	}}
	target := &btf.Struct{Name: local.Name, Size: 32, Members: []btf.Member{
		{Name: "flags", Type: integer, Offset: 71, BitfieldSize: 7},
		{Name: "count", Type: integer, Offset: 128},
		{Type: samples, Offset: 160},
	}}
	localEnum := &btf.Enum{Name: "core_fixture_mode", Size: 8, Values: []btf.EnumValue{
		{Name: "IDLE", Value: 1}, {Name: "ACTIVE", Value: 1<<36 + 7},
	}}
	targetEnum := &btf.Enum{Name: localEnum.Name, Size: 8, Values: []btf.EnumValue{
		{Name: "ACTIVE", Value: 1<<40 + 11}, {Name: "IDLE", Value: 3},
	}}
	cases := []struct {
		name        string
		kind        uint32
		root        btf.Type
		accessor    string
		instruction asm.Instruction
		want        int64
	}{
		{"nested array offset", unix.BPF_CORE_FIELD_BYTE_OFFSET, local, "0:1:0:2", asm.LoadMem(asm.R0, asm.R6, 12, asm.Word), 28},
		{"field size", unix.BPF_CORE_FIELD_BYTE_SIZE, local, "0:0", asm.Mov.Imm(asm.R0, 4), 4},
		{"field exists", unix.BPF_CORE_FIELD_EXISTS, local, "0:0", asm.Mov.Imm(asm.R0, 1), 1},
		{"bitfield byte offset", unix.BPF_CORE_FIELD_BYTE_OFFSET, local, "0:2", asm.LoadMem(asm.R0, asm.R6, 16, asm.Word), 8},
		{"bitfield signedness", unix.BPF_CORE_FIELD_SIGNED, local, "0:2", asm.Mov.Imm(asm.R0, 1), 1},
		{"bitfield left shift", unix.BPF_CORE_FIELD_LSHIFT_U64, local, "0:2", asm.LSh.Imm(asm.R0, 56), 50},
		{"bitfield right shift", unix.BPF_CORE_FIELD_RSHIFT_U64, local, "0:2", asm.ArSh.Imm(asm.R0, 59), 57},
		{"local type ID", unix.BPF_CORE_TYPE_ID_LOCAL, local, "0", asm.LoadImm(asm.R0, 0, asm.DWord), 0},
		{"target type ID", unix.BPF_CORE_TYPE_ID_TARGET, localEnum, "0", asm.LoadImm(asm.R0, 0, asm.DWord), 0},
		{"type exists", unix.BPF_CORE_TYPE_EXISTS, local, "0", asm.Mov.Imm(asm.R0, 1), 1},
		{"type size", unix.BPF_CORE_TYPE_SIZE, local, "0", asm.Mov.Imm(asm.R0, 20), 32},
		{"enum value exists", unix.BPF_CORE_ENUMVAL_EXISTS, localEnum, "1", asm.Mov.Imm(asm.R0, 1), 1},
		{"enum64 value", unix.BPF_CORE_ENUMVAL_VALUE, localEnum, "1", asm.LoadImm(asm.R0, 1<<36+7, asm.DWord), 1<<40 + 11},
		{"type matches", unix.BPF_CORE_TYPE_MATCHES, localEnum, "0", asm.Mov.Imm(asm.R0, 1), 1},
	}
	instructions := asm.Instructions{asm.Mov.Reg(asm.R6, asm.R1).WithSymbol("fixture")}
	var relocations []coreRelocation
	for i, test := range cases {
		symbol := fmt.Sprintf("fixture_relocation_%d", i)
		instructions = append(instructions, test.instruction.WithSymbol(symbol))
		relocations = append(relocations, coreRelocation{
			symbol: symbol, accessor: test.accessor, kind: test.kind, targetType: test.root,
		})
	}
	instructions = append(instructions, asm.Return())
	program := &ebpf.ProgramSpec{
		Name: "COREFixture", Type: ebpf.XDP, AttachType: ebpf.AttachXDP, SectionName: "xdp", License: "GPL", Instructions: instructions,
	}
	source := map[string]btfSourceLocation{"fixture": {fileName: "btf_test.go", line: "COREFixture", lineCol: 1 << 10}}
	object, err := writeELFObject(program, nil, []string{"fixture"}, nil, nil, nil, binary.LittleEndian, true, relocations, nil, source, "", nil)
	if err != nil {
		t.Fatal(err)
	}
	again, err := writeELFObject(program, nil, []string{"fixture"}, nil, nil, nil, binary.LittleEndian, true, relocations, nil, source, "", nil)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(object, again) {
		t.Fatal("CO-RE emission changed across two builds")
	}
	localTypes, ext, err := btf.LoadSpecAndExtInfosFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	loaded, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	_, _, emitted := ext.Section("xdp")
	if len(emitted) != len(cases) {
		t.Fatalf("CO-RE records = %d, want %d", len(emitted), len(cases))
	}
	targetBuilder, err := btf.NewBuilder([]btf.Type{targetEnum, target}, nil)
	if err != nil {
		t.Fatal(err)
	}
	targetTypes, err := targetBuilder.Spec()
	if err != nil {
		t.Fatal(err)
	}
	loaders := make([]*btf.CORERelocation, len(emitted))
	for i, record := range emitted {
		loaders[i] = record.Relo
	}
	fixups, err := btf.CORERelocate(loaders, []*btf.Spec{targetTypes}, binary.LittleEndian, localTypes.TypeID)
	if err != nil {
		t.Fatal(err)
	}
	parsed := loaded.Programs[program.Name].Instructions
	iterator := parsed.Iterate()
	iterator.Next() // The entry label precedes all relocatable instructions.
	for i, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			if !iterator.Next() || emitted[i].Offset != iterator.Offset || btf.CORERelocationMetadata(iterator.Ins) == nil {
				t.Fatalf("CO-RE record has offset %v, want relocation at instruction offset %v", emitted[i].Offset, iterator.Offset)
			}
			instruction := *iterator.Ins
			if err := fixups[i].Apply(&instruction); err != nil {
				t.Fatal(err)
			}
			got := instruction.Constant
			want := test.want
			switch test.kind {
			case unix.BPF_CORE_FIELD_BYTE_OFFSET:
				got = int64(instruction.Offset)
			case unix.BPF_CORE_TYPE_ID_LOCAL:
				typ, err := localTypes.AnyTypeByName(local.Name)
				if err != nil {
					t.Fatal(err)
				}
				id, err := localTypes.TypeID(typ)
				if err != nil {
					t.Fatal(err)
				}
				want = int64(id)
			case unix.BPF_CORE_TYPE_ID_TARGET:
				typ, err := targetTypes.AnyTypeByName(targetEnum.Name)
				if err != nil {
					t.Fatal(err)
				}
				id, err := targetTypes.TypeID(typ)
				if err != nil {
					t.Fatal(err)
				}
				want = int64(id)
			}
			if got != want || instruction.OpCode != test.instruction.OpCode {
				t.Errorf("relocated instruction = %v with value %d, want %v with value %d", instruction, got, test.instruction.OpCode, want)
			}
		})
	}
	for _, test := range []struct {
		name    string
		members []btf.Member
	}{
		{"missing target field", []btf.Member{{Name: "count", Type: integer}}},
		{"incompatible array field", []btf.Member{{Name: "samples", Type: &btf.Pointer{Target: integer}}}},
	} {
		t.Run(test.name, func(t *testing.T) {
			target := &btf.Struct{Name: local.Name, Size: 8, Members: test.members}
			builder, err := btf.NewBuilder([]btf.Type{target}, nil)
			if err != nil {
				t.Fatal(err)
			}
			targetSpec, err := builder.Spec()
			if err != nil {
				t.Fatal(err)
			}
			fixups, err := btf.CORERelocate([]*btf.CORERelocation{emitted[0].Relo}, []*btf.Spec{targetSpec}, binary.LittleEndian, localTypes.TypeID)
			if err != nil {
				t.Fatal(err)
			}
			// A field offset that cannot relocate poisons the access rather
			// than loading bytes from the fallback offset in the local object.
			instruction := cases[0].instruction
			if err := fixups[0].Apply(&instruction); err != nil {
				t.Fatal(err)
			}
			if instruction.OpCode.JumpOp() != asm.Call || instruction.Constant != btf.COREBadRelocationSentinel {
				t.Errorf("incompatible field yielded %v, want a poisoned instruction", instruction)
			}
		})
	}
}

func TestCOREObjectPreservesRecordsAtSameOffset(t *testing.T) {
	order := binary.BigEndian
	integer := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	small := &btf.Struct{Name: "core_small", Size: 4, Members: []btf.Member{{Name: "field", Type: integer}}}
	large := &btf.Struct{Name: "core_large", Size: 16, Members: []btf.Member{{Name: "field", Type: integer}}}
	function := objectFunction{
		name: "fixture", section: ".text", value: 32,
		instructions: asm.Instructions{
			asm.LoadImm(asm.R0, 1<<32, asm.DWord),
			asm.Mov.Imm(asm.R0, 1).WithSymbol("shared"),
			asm.Return(),
		},
		source: btfSourceLocation{fileName: "btf_test.go"},
	}
	relocations := []coreRelocation{
		{symbol: "shared", accessor: "0", kind: unix.BPF_CORE_TYPE_EXISTS, targetType: small},
		{symbol: "shared", accessor: "0:0", kind: unix.BPF_CORE_FIELD_EXISTS, targetType: large},
	}
	data, extension, _, err := buildBTFObjectSections([]objectFunction{function}, relocations, nil, nil, nil, order, "")
	if err != nil {
		t.Fatal(err)
	}
	types, err := btf.LoadSpecFromReader(bytes.NewReader(data))
	if err != nil {
		t.Fatal(err)
	}
	start := btfExtHeaderLen + int(order.Uint32(extension[24:28]))
	section := extension[start:]
	// One record-size word, one section header, and two relocation records.
	if len(section) != 4+8+2*btfCoreReloSize || order.Uint32(section[:4]) != btfCoreReloSize || order.Uint32(section[8:12]) != 2 {
		t.Fatalf("unexpected CO-RE section encoding: %x", section)
	}
	for i, relocation := range relocations {
		record := section[12+i*btfCoreReloSize:]
		if got := order.Uint32(record[:4]); got != 48 {
			t.Errorf("record %d offset = %d, want function offset 32 plus two instruction slots", i, got)
		}
		typ, err := types.TypeByID(btf.TypeID(order.Uint32(record[4:8])))
		if err != nil {
			t.Fatal(err)
		}
		if typ.TypeName() != relocation.targetType.TypeName() || order.Uint32(record[12:16]) != relocation.kind {
			t.Errorf("record %d root %v kind %d, want %s kind %d", i, typ, order.Uint32(record[12:16]), relocation.targetType.TypeName(), relocation.kind)
		}
	}
}

func TestCOREObjectRejectsInvalidRelocation(t *testing.T) {
	root := &btf.Struct{Name: "core_fixture", Size: 4, Members: []btf.Member{
		{Name: "bits", Type: &btf.Int{Name: "int", Encoding: btf.Signed, Size: 4}, BitfieldSize: 5},
	}}
	secondRoot := &btf.Struct{Name: "other_fixture", Size: 4}
	instruction := asm.LoadImm(asm.R0, 0, asm.DWord).WithSymbol("fixup")
	for _, test := range []struct {
		name string
		root btf.Type
		kind uint32
		path string
		code asm.Instructions
		base uint64
		want string
	}{
		{name: "missing local type", kind: coreFieldByteOffset, path: "0:0", want: "missing local BTF root type"},
		{name: "undefined kind", root: root, kind: 13, path: "0", want: "unsupported relocation kind"},
		{name: "type path", root: root, kind: coreTypeIDLocal, path: "0:0", want: "must be 0"},
		{name: "enum root", root: root, kind: unix.BPF_CORE_ENUMVAL_EXISTS, path: "0", want: "local BTF enum"},
		{name: "field path", root: root, kind: coreFieldByteOffset, path: "0:-1", want: "invalid field relocation accessor"},
		{name: "field bounds", root: root, kind: coreFieldByteOffset, path: "0:1", want: "out of bounds"},
		{name: "bitfield boundary", root: root, kind: coreFieldByteOffset, path: "0:0:0", want: "descends into a bitfield"},
		{name: "no instruction", root: root, kind: coreTypeIDLocal, path: "0", code: asm.Instructions{asm.Return()}, want: "was not emitted"},
		{name: "duplicate instruction symbol", root: root, kind: coreTypeIDLocal, path: "0", code: asm.Instructions{instruction, instruction}, want: "more than one instruction"},
		{name: "unaligned offset", root: root, kind: coreTypeIDLocal, path: "0", base: 4, want: "invalid section-relative instruction offset"},
		{name: "offset overflow", root: root, kind: coreTypeIDLocal, path: "0", base: 1<<32 - 8, code: asm.Instructions{asm.LoadImm(asm.R0, 0, asm.DWord), instruction}, want: "invalid section-relative instruction offset"},
		{name: "wrong immediate width", root: root, kind: coreTypeIDLocal, path: "0", code: asm.Instructions{asm.Mov.Imm(asm.R0, 0).WithSymbol("fixup")}, want: "requires a 64-bit immediate"},
		{name: "wrong opcode", root: root, kind: coreFieldByteOffset, path: "0:0", code: asm.Instructions{asm.Mov.Reg(asm.R0, asm.R6).WithSymbol("fixup")}, want: "cannot carry relocation"},
	} {
		t.Run(test.name, func(t *testing.T) {
			code := test.code
			if code == nil {
				code = asm.Instructions{instruction}
			}
			functions := []objectFunction{{name: "fixture", section: "xdp", value: test.base,
				instructions: code, source: btfSourceLocation{fileName: "btf_test.go"},
			}}
			relocations := []coreRelocation{{symbol: "fixup", accessor: test.path, kind: test.kind, targetType: test.root}}
			_, _, _, err := buildBTFObjectSections(functions, relocations, nil, nil, nil, binary.LittleEndian, "")
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("buildBTFObjectSections() error = %v, want %q", err, test.want)
			}
		})
	}
	functions := []objectFunction{{
		name: "fixture", section: "xdp", instructions: asm.Instructions{instruction}, source: btfSourceLocation{fileName: "btf_test.go"},
	}}
	_, _, _, err := buildBTFObjectSections(functions, []coreRelocation{
		{symbol: "fixup", accessor: "0", kind: coreTypeIDLocal, targetType: root},
		{symbol: "fixup", accessor: "0", kind: coreTypeIDLocal, targetType: secondRoot},
	}, nil, nil, nil, binary.LittleEndian, "")
	if err == nil || !strings.Contains(err.Error(), "conflicting local type-ID") {
		t.Errorf("buildBTFObjectSections() error = %v, want conflicting local type-ID", err)
	}
}

func TestCompileStructOpsRegistration(t *testing.T) {
	integer := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	for _, test := range []struct {
		name string
		arg  []btf.FuncParam
		want string
	}{
		{name: "callback"},
		{name: "incompatible callback", arg: []btf.FuncParam{{Name: "value", Type: integer}}, want: "requires 1 BTF arguments"},
	} {
		t.Run(test.name, func(t *testing.T) {
			ops := &btf.Struct{Name: "bpf_testmod_ops", Size: 24, Members: []btf.Member{{
				Name: "test_1", Offset: 128,
				Type: &btf.Pointer{Target: &btf.FuncProto{Return: integer, Params: test.arg}},
			}}}
			builder, err := btf.NewBuilder([]btf.Type{ops}, nil)
			if err != nil {
				t.Fatal(err)
			}
			reference, err := builder.Spec()
			if err != nil {
				t.Fatal(err)
			}
			object, err := testCompileObject("testdata/struct_ops.go", "StructOpsRegister", ebpf.StructOps,
				&Options{License: "GPL", KernelBTF: reference})
			if test.want != "" {
				if err == nil || !strings.Contains(err.Error(), test.want) {
					t.Fatalf("CompileObject error = %v, want %q", err, test.want)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			program := spec.Programs["StructOpsRegister"]
			if _, err := spec.Types.AnyTypeByName(".maps"); !errors.Is(err, btf.ErrNotFound) {
				t.Fatalf("object with only global data and linked operations has unexpected .maps BTF: %v", err)
			}
			if program == nil || program.Type != ebpf.StructOps || program.AttachTo != "bpf_testmod_ops:test_1" {
				t.Fatalf("callback loader metadata = %+v", program)
			}
			operations := spec.Maps[structOpsMapName]
			if operations == nil || operations.Type != ebpf.StructOpsMap ||
				operations.Flags != unix.BPF_F_LINK || operations.ValueSize != 8 {
				t.Fatalf("linked operations map loader metadata = %+v", operations)
			}
			projection, ok := operations.Value.(*btf.Struct)
			if !ok || projection.Name != "bpf_testmod_ops" || len(projection.Members) != 1 ||
				projection.Members[0].Name != "test_1" || projection.Members[0].Offset != 0 {
				t.Fatalf("local operations projection = %+v", operations.Value)
			}
		})
	}
}

func TestKernel_BTF_StructOpsRegistration(t *testing.T) {
	subject(t, subjectProgramStructOps)
	requireKernelTests(t)
	const module = "bpf_testmod"
	reference, err := btf.LoadKernelModuleSpec(module)
	if errors.Is(err, os.ErrNotExist) {
		if output, loadErr := exec.Command("modprobe", module).CombinedOutput(); loadErr != nil {
			if strings.Contains(string(output), "Module bpf_testmod not found") {
				skipUnavailable(t, "kernel selftest module unavailable: %s", output)
			}
			t.Fatalf("load kernel selftest module: %v: %s", loadErr, output)
		}
		t.Cleanup(func() {
			if output, err := exec.Command("modprobe", "-r", module).CombinedOutput(); err != nil {
				t.Errorf("unload kernel selftest module: %v: %s", err, output)
			}
		})
		reference, err = btf.LoadKernelModuleSpec(module)
	}
	if err != nil {
		t.Fatalf("resolve target module BTF: %v", err)
	}
	var operations *btf.Struct
	if err := reference.TypeByName("bpf_testmod_ops", &operations); errors.Is(err, btf.ErrNotFound) {
		skipUnsupported(t, "bpf_testmod_ops", "kernel selftest module has no bpf_testmod_ops BTF: %v", err)
	} else if err != nil {
		t.Fatal(err)
	}

	artifact := kernelProgramArtifact{source: "internal/testdata/struct_ops.go", entry: "StructOpsRegister", kind: ebpf.StructOps}
	options := &Options{License: "GPL", KernelBTF: reference}
	object, _, err := compileKernelObject(artifact, options, false)
	if err != nil {
		t.Fatal(err)
	}
	res, err := VerifyObject(object, artifact.entry, nil)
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
		attachment, err := link.AttachStructOps(link.StructOpsOptions{Map: collection.Maps[structOpsMapName]})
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

func TestCompileMultiMemberStructOpsTables(t *testing.T) {
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	ops := &btf.Struct{
		Name: "example_ops",
		Size: 16,
		Members: []btf.Member{
			{Name: "init", Offset: 0, Type: &btf.Pointer{Target: &btf.FuncProto{Return: i32}}},
			{Name: "finish", Offset: 64, Type: &btf.Pointer{Target: &btf.FuncProto{
				Return: i32,
				Params: []btf.FuncParam{{Name: "val", Type: i32}},
			}}},
		},
	}
	builder, err := btf.NewBuilder([]btf.Type{ops}, nil)
	if err != nil {
		t.Fatal(err)
	}
	refBTF, err := builder.Spec()
	if err != nil {
		t.Fatal(err)
	}

	dir := writeTempRURAQModule(t, map[string]string{
		"ops.go": `package testpkg

import "ruraq.dev"

//ruraq:structopstable example_ops
var OpsA struct{}

//ruraq:section struct_ops/init
func InitA() int32 { return 0 }

//ruraq:section struct_ops/finish
func FinishA(val int32) int32 { return val + 1 }

func Ingress(ctx *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }
`,
	})
	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, KernelBTF: refBTF})
	if err != nil {
		t.Fatalf("CompilePackageELFs: %v", err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	if spec.Maps["OpsA"] == nil || spec.Maps["OpsA"].Type != ebpf.StructOpsMap || spec.Maps["OpsA"].ValueSize != 16 {
		t.Fatalf("OpsA map = %+v, want StructOpsMap with ValueSize 16", spec.Maps["OpsA"])
	}
	if spec.Programs["Ingress"] == nil || spec.Programs["Ingress"].Type != ebpf.XDP {
		t.Fatalf("mixed XDP program Ingress missing: %+v", spec.Programs["Ingress"])
	}

	// Partial selection via -entry and -split must be rejected for multi-member table OpsA.
	if _, err := CompilePackageELFs(dir, []string{"."}, "InitA", &Options{License: "GPL", EnableBTF: true, KernelBTF: refBTF}); err == nil || !strings.Contains(err.Error(), "cannot be partially selected") {
		t.Fatalf("partial -entry = %v, want partial selection error", err)
	}
	if _, err := newCompiler().CompilePackages(dir, []string{"."}, "", true, &Options{License: "GPL", EnableBTF: true, KernelBTF: refBTF}); err == nil || !strings.Contains(err.Error(), "cannot be split") {
		t.Fatalf("split multi-member table = %v, want split rejection error", err)
	}
}

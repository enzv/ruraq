// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"encoding/binary"
	"errors"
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
	"github.com/cilium/ebpf/ringbuf"
	"golang.org/x/sys/unix"
)

func TestCompilePerfEventContextABI(t *testing.T) {
	const source, entry = "testdata/tracepoint.go", "MeasurePerfSample"
	origHostBTF := hostKernelBTFPath
	hostKernelBTFPath = filepath.Join(t.TempDir(), "missing-vmlinux")
	t.Cleanup(func() { hostKernelBTFPath = origHostBTF })
	if _, err := testCompileObject(source, entry, ebpf.PerfEvent, &Options{License: "GPL"}); err == nil ||
		!strings.Contains(err.Error(), "default kernel BTF") || !strings.Contains(err.Error(), "-kernel-btf") {
		t.Fatalf("perf entry with missing default BTF = %v, want actionable missing-BTF diagnostic", err)
	}
	for _, test := range []struct {
		name   string
		offset int16
		size   uint32
		want   string
	}{
		{name: "reference layout", offset: 168, size: 8},
		{name: "reordered reference layout", offset: 192, size: 8},
		{name: "incompatible width", offset: 168, size: 4, want: "requires an unsigned 8-byte scalar"},
		{name: "unaligned field", offset: 172, size: 8, want: "outside the aligned BPF load range"},
	} {
		t.Run(test.name, func(t *testing.T) {
			typ := &btf.Struct{Name: "bpf_perf_event_data", Size: 216, Members: []btf.Member{{
				Name: "sample_period", Offset: btf.Bits(test.offset) * 8,
				Type: &btf.Int{Name: "sample_period_t", Size: test.size, Encoding: btf.Unsigned},
			}}}
			reference := entryABIReference(t, typ)
			options := &Options{License: "GPL", KernelBTF: reference}
			object, err := testCompileObject(source, entry, ebpf.PerfEvent, options)
			if test.want != "" {
				if err == nil || !strings.Contains(err.Error(), test.want) {
					t.Fatalf("compile perf entry with invalid BTF = %v, want %q", err, test.want)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if test.offset == 168 {
				_, err := testCompileObject(source, "PerfSampleFromFabricatedContext", ebpf.PerfEvent, options)
				if err == nil || !strings.Contains(err.Error(), "original entry context") {
					t.Fatalf("sample from Go allocation = %v, want context provenance diagnostic", err)
				}
			}
			specified, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			program := specified.Programs[entry]
			if program == nil || program.Type != ebpf.PerfEvent || program.SectionName != "perf_event" || program.AttachType != ebpf.AttachNone {
				t.Fatalf("loaded metadata = %+v, want perf_event without expected attach type", program)
			}
			for _, instruction := range program.Instructions {
				if instruction.OpCode == asm.LoadMemOp(asm.DWord) && instruction.Src == asm.R1 && instruction.Offset == test.offset {
					return
				}
			}
			t.Errorf("perf entry has no sample period load at reference BTF offset %d", test.offset)
		})
	}
}

func TestCompileKprobeContextABI(t *testing.T) {
	alias := &btf.Typedef{Name: "bpf_user_pt_regs_t", Type: &btf.Struct{Name: "pt_regs", Size: 168, Members: []btf.Member{{
		Name: "ip", Offset: 128 * 8,
		Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned},
	}}}}
	reference := entryABIReference(t, alias)
	const source, entry = "testdata/tracepoint.go", "MeasureKprobeIP"
	valid := &Options{Section: "kprobe/__x64_sys_getpgid", License: "GPL", KernelBTF: reference}
	object, err := testCompileObject(source, entry, ebpf.Kprobe, valid)
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs[entry]
	if program == nil || program.Type != ebpf.Kprobe || program.AttachType != ebpf.AttachNone ||
		program.SectionName != valid.Section || program.AttachTo != "__x64_sys_getpgid" {
		t.Fatalf("Cilium program = %+v, want kprobe of __x64_sys_getpgid", program)
	}
	for _, section := range []string{"kprobe", "kprobe.multi/__x64_sys_getpgid"} {
		if _, err := testCompileObject(source, entry, ebpf.Kprobe, &Options{Section: section, License: "GPL", KernelBTF: reference}); err == nil ||
			!strings.Contains(err.Error(), "is incompatible") {
			t.Errorf("compile %q = %v, want incompatible section error", section, err)
		}
	}
	for _, instruction := range program.Instructions {
		if instruction.OpCode == asm.LoadMemOp(asm.DWord) && instruction.Src == asm.R1 && instruction.Offset == 128 {
			return
		}
	}
	t.Errorf("kprobe entry has no unsigned register read at its reference BTF offset")
}

func entryABIReference(t *testing.T, typ btf.Type) *btf.Spec {
	t.Helper()
	builder, err := btf.NewBuilder([]btf.Type{typ}, nil)
	if err != nil {
		t.Fatal(err)
	}
	data, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	reference, err := btf.LoadSpecFromReader(bytes.NewReader(data))
	if err != nil {
		t.Fatal(err)
	}
	return reference
}

func TestCompileLSMMmapAddr(t *testing.T) {
	reference := entryABIReference(t, &btf.Func{
		Name: "bpf_lsm_mmap_addr", Linkage: btf.GlobalFunc,
		Type: &btf.FuncProto{
			Params: []btf.FuncParam{{Name: "addr", Type: &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}}},
			Return: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
		},
	})
	const source, section, entry = "testdata/tracepoint.go", "lsm/mmap_addr", "LSMMmapDeny"
	object, err := testCompileObject(source, entry, ebpf.LSM, &Options{Section: section, License: "GPL", KernelBTF: reference})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs[entry]
	if program == nil || program.Type != ebpf.LSM || program.AttachType != ebpf.AttachLSMMac ||
		program.SectionName != section || program.AttachTo != "mmap_addr" || program.Flags != 0 {
		t.Fatalf("Cilium program = %+v, want classic LSM MAC mmap_addr attachment", program)
	}
	for _, test := range []struct {
		entry   string
		section string
		license string
		want    string
	}{
		{entry, section, "Proprietary", "LSM programs require a GPL-compatible"},
		{entry, "lsm/file_mprotect", "GPL", "not found"},
		{"LSMMmapIgnoresPrevious", section, "GPL", "must preserve a nonzero previous decision"},
		{"LSMMmapBadErrno", section, "GPL", "entry error must be nil or syscall.Errno"},
		{"LSMMmapMissingPrevious", section, "GPL", "requires 2 BTF arguments"},
	} {
		t.Run(test.entry+"/"+test.section+"/"+test.license, func(t *testing.T) {
			opts := &Options{Section: test.section, License: test.license, KernelBTF: reference}
			if _, err := testCompileObject(source, test.entry, ebpf.LSM, opts); err == nil || !strings.Contains(err.Error(), test.want) {
				t.Errorf("compile %s = %v, want %q", test.entry, err, test.want)
			}
		})
	}
}

func TestKernel_ABI_PerfEventSamplePeriod(t *testing.T) {
	subject(t, subjectProgramPerfEvent)
	requireKernelTests(t)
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
		skipPermissionDenied(t, "open thread CPU clock perf event: %v", err)
	case errors.Is(err, unix.ENODEV), errors.Is(err, unix.ENOENT), errors.Is(err, unix.ENOSYS), errors.Is(err, unix.EOPNOTSUPP):
		skipUnsupported(t, "perf_event.cpu_clock", "thread CPU clock perf event cannot be opened: %v", err)
	case err != nil:
		t.Fatalf("open thread CPU clock perf event: %v", err)
	}
	defer unix.Close(fd)

	const entry = "MeasurePerfSample"
	collection, err := kernelTestCollection(t, "internal/testdata/tracepoint.go", entry, ebpf.PerfEvent)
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

func TestKernel_ABI_KprobeInstructionPointer(t *testing.T) {
	subject(t, subjectProgramKprobe)
	requireKernelTests(t)
	if runtime.GOARCH != "amd64" {
		skipUnavailable(t, "the kprobe fixture uses the x86-64 syscall and register ABI")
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
			opts := &Options{Section: "kprobe/" + symbol, License: "GPL"}
			collection, err := kernelTestCollection(t, "internal/testdata/tracepoint.go", entry, ebpf.Kprobe, opts)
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
				skipPermissionDenied(t, "attach kprobe to %s: %v", symbol, err)
			}
			if errors.Is(err, link.ErrNotSupported) {
				skipUnsupported(t, "kprobe.attach", "attach kprobe to %s: %v", symbol, err)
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

func TestKernel_ABI_LSMMmapAddr(t *testing.T) {
	subject(t, subjectProgramLSM)
	requireKernelTests(t)
	reference, err := testKernelBTF()
	if err != nil {
		t.Fatal(err)
	}
	var target *btf.Func
	if err := reference.TypeByName("bpf_lsm_mmap_addr", &target); errors.Is(err, btf.ErrNotFound) {
		skipUnsupported(t, "lsm.mmap_addr.btf", "kernel BTF does not expose bpf_lsm_mmap_addr: %v", err)
	} else if err != nil {
		t.Fatal(err)
	}

	const source = "internal/testdata/tracepoint.go"
	opts := &Options{Section: "lsm/mmap_addr", License: "GPL", KernelBTF: reference}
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
		recordKernelLSMActive(t, string(active))
		if !strings.Contains(","+strings.TrimSpace(string(active))+",", ",bpf,") {
			skipUnsupported(t, "lsm.inactive", "bpf is absent from the active LSM list %q", strings.TrimSpace(string(active)))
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

func TestCompileMultipleResultLayouts(t *testing.T) {
	for _, entry := range []string{
		"MultiResultScalarForward",
		"MultiResultAggregateLayout",
		"MultiResultNamedReturns",
		"MultiResultBoundedString",
		"MultiResultDeferredDiscard",
	} {
		t.Run(entry, func(t *testing.T) {
			collection, err := testCompileCollection("testdata/abi.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile multiple-result entry: %v", err)
			}
			program := collection.Programs[entry]
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileObjectMultipleResultStringUsesTypedFrame(t *testing.T) {
	object, err := testCompileObject("testdata/abi.go", "MultiResultBoundedString", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse compiled object: %v", err)
	}
	if len(collection.Maps) != 2 {
		t.Fatalf("object maps = %v, want exactly DeferOut and .rodata", mapKeys(collection.Maps))
	}
	for _, name := range []string{"DeferOut", ".rodata"} {
		if collection.Maps[name] == nil {
			t.Fatalf("object maps = %v, want explicit map and referenced read-only data map %q", mapKeys(collection.Maps), name)
		}
	}
	if collection.Maps[".rodata"].Flags&(1<<7) == 0 {
		t.Fatalf(".rodata map flags = %#x, want BPF_F_RDONLY_PROG", collection.Maps[".rodata"].Flags)
	}
	typ, err := collection.Types.AnyTypeByName("ruraq_func_1")
	if err != nil {
		t.Fatalf("look up helper BTF function: %v", err)
	}
	function, ok := typ.(*btf.Func)
	if !ok {
		t.Fatalf("helper BTF type = %T, want *btf.Func", typ)
	}
	prototype, ok := function.Type.(*btf.FuncProto)
	if !ok || len(prototype.Params) != 2 {
		t.Fatalf("helper BTF prototype = %#v, want argument and result frame pointers", function.Type)
	}
	if prototype.Params[0].Name != "args" || prototype.Params[1].Name != "results" {
		t.Fatalf("helper BTF parameters = %#v, want typed argument and result frames", prototype.Params)
	}
	resultPointer, ok := prototype.Params[1].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("result frame parameter = %T, want pointer", prototype.Params[1].Type)
	}
	results, ok := resultPointer.Target.(*btf.Struct)
	if !ok || len(results.Members) != 2 {
		t.Fatalf("result frame = %#v, want scalar and string descriptor fields", resultPointer.Target)
	}
	if results.Members[0].Offset != 0 || results.Members[1].Offset != 64 {
		t.Fatalf("result field offsets = %d/%d, want 0/64 bits", results.Members[0].Offset, results.Members[1].Offset)
	}
	descriptor, ok := results.Members[1].Type.(*btf.Struct)
	if !ok || len(descriptor.Members) != 2 {
		t.Fatalf("string result descriptor = %#v, want data pointer and byte length", results.Members[1].Type)
	}
	if _, ok := descriptor.Members[0].Type.(*btf.Pointer); !ok || descriptor.Members[1].Name != "len" {
		t.Fatalf("string descriptor fields = %#v, want typed data pointer and len", descriptor.Members)
	}
}

func TestCompileObjectMultipleResultUsesPointerBTFABI(t *testing.T) {
	object, err := testCompileObject("testdata/abi.go", "MultiResultAggregateLayout", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse compiled BPF object: %v", err)
	}
	typ, err := collection.Types.AnyTypeByName("ruraq_func_1")
	if err != nil {
		t.Fatalf("look up helper BTF function: %v", err)
	}
	function, ok := typ.(*btf.Func)
	if !ok {
		t.Fatalf("helper BTF type = %T, want *btf.Func", typ)
	}
	prototype, ok := function.Type.(*btf.FuncProto)
	if !ok {
		t.Fatalf("helper BTF prototype = %T, want *btf.FuncProto", function.Type)
	}
	if _, ok := prototype.Return.(*btf.Void); !ok {
		t.Fatalf("helper BTF return = %T, want void for the pointer result ABI", prototype.Return)
	}
	if len(prototype.Params) != 2 || prototype.Params[0].Name != "result" || prototype.Params[1].Name != "value" {
		t.Fatalf("helper BTF parameters = %#v, want hidden result pointer followed by value", prototype.Params)
	}
	resultPointer, ok := prototype.Params[0].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("hidden result parameter = %T, want *btf.Pointer", prototype.Params[0].Type)
	}
	resultStruct, ok := resultPointer.Target.(*btf.Struct)
	if !ok || len(resultStruct.Members) != 3 {
		t.Fatalf("hidden result target = %#v, want a three-field result struct", resultPointer.Target)
	}
	for index, wantOffset := range []btf.Bits{0, 32, 96} {
		if resultStruct.Members[index].Offset != wantOffset {
			t.Errorf("result field %d BTF offset = %d bits, want %d", index, resultStruct.Members[index].Offset, wantOffset)
		}
	}
}

func TestCompileObjectFiveResultABIMatchesTypedLayout(t *testing.T) {
	object, err := testCompileObject("testdata/abi.go", "ABIFrameFiveResults", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("CompileObject() error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("parse compiled object: %v", err)
	}
	typ, err := collection.Types.AnyTypeByName("ruraq_func_1")
	if err != nil {
		t.Fatalf("look up helper BTF function: %v", err)
	}
	function, ok := typ.(*btf.Func)
	if !ok {
		t.Fatalf("helper BTF type = %T, want *btf.Func", typ)
	}
	prototype, ok := function.Type.(*btf.FuncProto)
	if !ok || len(prototype.Params) != 2 {
		t.Fatalf("helper BTF prototype = %#v, want hidden result pointer and one source argument", function.Type)
	}
	if prototype.Params[0].Name != "result" || prototype.Params[1].Name != "seed" {
		t.Fatalf("helper BTF parameters = %#v, want result frame followed by seed", prototype.Params)
	}
	resultPointer, ok := prototype.Params[0].Type.(*btf.Pointer)
	if !ok {
		t.Fatalf("result parameter type = %T, want pointer", prototype.Params[0].Type)
	}
	results, ok := resultPointer.Target.(*btf.Struct)
	if !ok || len(results.Members) != 5 {
		t.Fatalf("result frame type = %#v, want five typed result fields", resultPointer.Target)
	}
	for index, wantOffset := range []btf.Bits{0, 64, 128, 192, 224} {
		if got := results.Members[index].Offset; got != wantOffset {
			t.Errorf("result field %d BTF offset = %d bits, want %d", index, got, wantOffset)
		}
	}
	pair, ok := btf.UnderlyingType(results.Members[2].Type).(*btf.Struct)
	if !ok || len(pair.Members) != 2 {
		t.Fatalf("third result type = %#v, want the padded two-field pair", results.Members[2].Type)
	}
	for index, wantOffset := range []btf.Bits{0, 32} {
		if got := pair.Members[index].Offset; got != wantOffset {
			t.Errorf("pair field %d BTF offset = %d bits, want %d", index, got, wantOffset)
		}
	}
}

func TestCompileObjectFrameABIUsesTypedFrames(t *testing.T) {
	tests := []struct {
		file            string
		entry           string
		kind            ebpf.ProgramType
		argumentOffsets []btf.Bits
		resultOffsets   []btf.Bits
		sliceDescriptor bool
		sliceField      int
		pointerArgument bool
	}{
		{
			file: "testdata/abi.go", entry: "CallABISixArguments", kind: ebpf.TracePoint,
			argumentOffsets: []btf.Bits{0, 32, 64, 96, 128, 160}, resultOffsets: []btf.Bits{0},
		},
		{
			file: "testdata/abi.go", entry: "MultipleResultsExceedArgumentRegisters", kind: ebpf.TracePoint,
			argumentOffsets: []btf.Bits{0, 32, 64, 96, 128}, resultOffsets: []btf.Bits{0, 32},
		},
		{
			file: "testdata/abi.go", entry: "ABIFrameTwelveArguments", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352}, resultOffsets: []btf.Bits{0},
		},
		{
			file: "testdata/abi.go", entry: "ABIFrameMixedTuple", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0, 64, 128, 192, 224}, resultOffsets: []btf.Bits{0, 64},
		},
		{
			file: "testdata/abi.go", entry: "ABIFrameSixArguments", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0, 32, 64, 96, 128, 160}, resultOffsets: []btf.Bits{0},
		},
		{
			file: "testdata/calls.go", entry: "VariadicPackedArguments", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0}, resultOffsets: []btf.Bits{0}, sliceDescriptor: true,
		},
		{
			file: "testdata/calls.go", entry: "VariadicPrefixAndSpread", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0, 64}, resultOffsets: []btf.Bits{0}, sliceDescriptor: true, sliceField: 1,
		},
		{
			file: "testdata/builtins.go", entry: "NewExpressionEvaluatedOnce", kind: ebpf.XDP,
			argumentOffsets: []btf.Bits{0, 64}, resultOffsets: []btf.Bits{0}, pointerArgument: true,
		},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			object, err := testCompileObject(test.file, test.entry, test.kind, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("CompileObject() error = %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse compiled object: %v", err)
			}
			typ, err := collection.Types.AnyTypeByName("ruraq_func_1")
			if err != nil {
				t.Fatalf("look up frame-ABI helper: %v", err)
			}
			function, ok := typ.(*btf.Func)
			if !ok {
				t.Fatalf("helper BTF type = %T, want *btf.Func", typ)
			}
			prototype, ok := function.Type.(*btf.FuncProto)
			if !ok || len(prototype.Params) != 2 {
				t.Fatalf("helper prototype = %#v, want args and results frame pointers", function.Type)
			}
			if _, ok := prototype.Return.(*btf.Void); !ok {
				t.Fatalf("helper BTF return = %T, want void for frame ABI", prototype.Return)
			}
			for index, wantOffsets := range [][]btf.Bits{test.argumentOffsets, test.resultOffsets} {
				pointer, ok := prototype.Params[index].Type.(*btf.Pointer)
				if !ok {
					t.Fatalf("frame parameter %d = %T, want pointer", index, prototype.Params[index].Type)
				}
				frame, ok := pointer.Target.(*btf.Struct)
				if !ok || len(frame.Members) != len(wantOffsets) {
					t.Fatalf("frame parameter %d target = %#v, want struct with %d fields", index, pointer.Target, len(wantOffsets))
				}
				for fieldIndex, field := range frame.Members {
					if field.Offset != wantOffsets[fieldIndex] {
						t.Errorf("frame %d field %d offset = %d, want %d bits", index, fieldIndex, field.Offset, wantOffsets[fieldIndex])
					}
				}
				if index == 0 && test.sliceDescriptor {
					descriptor, ok := frame.Members[test.sliceField].Type.(*btf.Struct)
					if !ok || len(descriptor.Members) != 3 {
						t.Fatalf("variadic slice field = %#v, want three-field descriptor", frame.Members[test.sliceField].Type)
					}
					for fieldIndex, offset := range []btf.Bits{0, 64, 128} {
						if descriptor.Members[fieldIndex].Offset != offset {
							t.Errorf("slice descriptor field %d offset = %d, want %d bits", fieldIndex, descriptor.Members[fieldIndex].Offset, offset)
						}
					}
				}
			}
			if test.pointerArgument {
				argumentFramePointer := prototype.Params[0].Type.(*btf.Pointer)
				argumentFrame := argumentFramePointer.Target.(*btf.Struct)
				pointer, ok := argumentFrame.Members[0].Type.(*btf.Pointer)
				if !ok {
					t.Fatalf("first argument field BTF type = %T, want a verifier-typed pointer", argumentFrame.Members[0].Type)
				}
				pointee, ok := pointer.Target.(*btf.Int)
				if !ok || pointee.Size != 4 {
					t.Fatalf("pointer argument target = %#v, want uint32 BTF type", pointer.Target)
				}
			}
		})
	}
}

func TestKernel_ABI_CallRegisters(t *testing.T) {
	subject(t, subjectSubprogramABI)
	requireKernelTests(t)
	collection, err := kernelTestCollection(t, "internal/testdata/abi.go", "CallABIRegisters", ebpf.TracePoint)
	if permissionUnavailable(err) {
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
	if permissionUnavailable(err) || errors.Is(err, unix.ENOENT) || errors.Is(err, unix.EOPNOTSUPP) {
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

func TestCompileTrampolineVariadicsAndPointers(t *testing.T) {
	u64 := &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	taskStruct := &btf.Struct{
		Name: "task_struct",
		Size: 16,
		Members: []btf.Member{
			{Name: "pid", Type: i32, Offset: 0},
			{Name: "tgid", Type: i32, Offset: 32},
		},
	}
	fnHomog := &btf.Func{Name: "process_values", Type: &btf.FuncProto{
		Return: i32,
		Params: []btf.FuncParam{{Name: "a", Type: u64}, {Name: "b", Type: u64}, {Name: "c", Type: u64}},
	}}
	fnHetero := &btf.Func{Name: "mixed_values", Type: &btf.FuncProto{
		Return: i32,
		Params: []btf.FuncParam{{Name: "a", Type: u64}, {Name: "b", Type: i32}},
	}}
	fnTask := &btf.Func{Name: "wake_task", Type: &btf.FuncProto{
		Return: i32,
		Params: []btf.FuncParam{{Name: "t", Type: &btf.Pointer{Target: taskStruct}}},
	}}
	builder, err := btf.NewBuilder([]btf.Type{fnHomog, fnHetero, fnTask}, nil)
	if err != nil {
		t.Fatal(err)
	}
	refBTF, err := builder.Spec()
	if err != nil {
		t.Fatal(err)
	}

	dir := writeTempRURAQModule(t, map[string]string{
		"trampoline.go": `package testpkg

import "ruraq.dev"

var Sums = make(ruraq.Array[uint64], 4)
var PIDs = make(ruraq.Array[int32], 4)

//ruraq:section fentry/process_values
func ObserveVariadic(values ...uint64) {
	var total uint64
	for _, v := range values {
		total += v
	}
	Sums.Update(0, total)
}

//ruraq:section fentry/process_values
func ObserveFixedAndVariadic(first uint64, rest ...uint64) {
	var total uint64 = first + uint64(len(rest))
	for _, v := range rest {
		total += v
	}
	Sums.Update(1, total)
}

//ruraq:section fentry/wake_task
func ObserveTask(task *ruraq.Task) {
	if task != nil {
		PIDs.Update(0, task.PID)
	}
}
`,
	})
	objs, err := CompilePackageELFs(dir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, EnableCORE: true, KernelBTF: refBTF})
	if err != nil {
		t.Fatalf("CompilePackageELFs: %v", err)
	}
	if len(objs) != 1 || len(objs[0].Programs) != 3 {
		t.Fatalf("got %d objects, want 1 with 3 programs", len(objs))
	}

	// Negative: heterogeneous variadic tail must be rejected.
	badDir := writeTempRURAQModule(t, map[string]string{
		"bad.go": `package testpkg
//ruraq:section fentry/mixed_values
func BadHetero(values ...uint64) {}
`,
	})
	if _, err := CompilePackageELFs(badDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, KernelBTF: refBTF}); err == nil || !strings.Contains(err.Error(), "homogeneous") {
		t.Fatalf("heterogeneous variadic = %v, want homogeneous error", err)
	}
}

func TestCompileBPFExportFreplaceAndPreflight(t *testing.T) {
	baseDir := writeTempRURAQModule(t, map[string]string{
		"base.go": `package testpkg

import "ruraq.dev"

//ruraq:export packet_verdict
func PacketVerdict(mode int32) int32 {
	return mode
}

func Ingress(ctx *ruraq.XDP) ruraq.XDPAction {
	if PacketVerdict(1) == 1 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}
`,
	})
	baseObjs, err := CompilePackageELFs(baseDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile base: %v", err)
	}
	baseELF := baseObjs[0].Object

	// Verify packet_verdict is emitted with GlobalFunc linkage in base ELF BTF.
	baseBTF, err := btf.LoadSpecFromReader(bytes.NewReader(baseELF))
	if err != nil {
		t.Fatalf("load base BTF: %v", err)
	}
	var exportedFn *btf.Func
	if err := baseBTF.TypeByName("packet_verdict", &exportedFn); err != nil {
		t.Fatalf("exported packet_verdict missing from BTF: %v", err)
	}
	if exportedFn.Linkage != btf.GlobalFunc {
		t.Fatalf("packet_verdict linkage = %v, want GlobalFunc", exportedFn.Linkage)
	}

	// Compile extension package referencing base.bpf.o via //ruraq:section freplace/packet_verdict.
	extDir := writeTempRURAQModule(t, map[string]string{
		"ext.go": `package testpkg

import "ruraq.dev"

//ruraq:section freplace/packet_verdict
func ReplaceVerdict(mode int32) int32 {
	return int32(ruraq.XDPPass)
}
`,
	})
	if err := os.WriteFile(filepath.Join(extDir, "base.bpf.o"), baseELF, 0o644); err != nil {
		t.Fatal(err)
	}
	extObjs, err := CompilePackageELFs(extDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile freplace extension: %v", err)
	}
	extSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(extObjs[0].Object))
	if err != nil {
		t.Fatalf("load ext spec: %v", err)
	}
	if prog := extSpec.Programs["ReplaceVerdict"]; prog == nil || prog.SectionName != "freplace/packet_verdict" {
		t.Fatalf("ext program = %+v, want freplace/packet_verdict", prog)
	}

	// Verify standard ELF program attributes decoded by cilium/ebpf.
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	goodBuilder, _ := btf.NewBuilder([]btf.Type{
		&btf.Func{Name: "bpf_fentry_test1", Type: &btf.FuncProto{Return: i32, Params: []btf.FuncParam{{Name: "a", Type: i32}}}},
	}, nil)
	goodBTF, _ := goodBuilder.Spec()

	trampDir := writeTempRURAQModule(t, map[string]string{
		"t.go": "package testpkg\n//ruraq:section fentry/bpf_fentry_test1\nfunc Enter(a int32) {}\n",
	})
	trampObjs, err := CompilePackageELFs(trampDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, KernelBTF: goodBTF})
	if err != nil {
		t.Fatalf("compile trampoline: %v", err)
	}
	trampSpec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(trampObjs[0].Object))
	if err != nil {
		t.Fatalf("LoadCollectionSpecFromReader: %v", err)
	}
	trampProg := trampSpec.Programs["Enter"]
	if trampProg == nil {
		t.Fatalf("missing Enter program in trampoline ELF")
	}
	if trampProg.Type != ebpf.Tracing || trampProg.AttachType != ebpf.AttachTraceFEntry || trampProg.AttachTo != "bpf_fentry_test1" || trampProg.Flags != 0 {
		t.Fatalf("trampoline program = (type=%v attach=%v to=%q flags=%#x)", trampProg.Type, trampProg.AttachType, trampProg.AttachTo, trampProg.Flags)
	}
}

func TestDefaultKernelBTFLazyAndOverride(t *testing.T) {
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	goodBuilder, err := btf.NewBuilder([]btf.Type{
		&btf.Func{Name: "bpf_fentry_test1", Type: &btf.FuncProto{Return: i32, Params: []btf.FuncParam{{Name: "a", Type: i32}}}},
	}, nil)
	if err != nil {
		t.Fatal(err)
	}
	goodBTFRaw, err := goodBuilder.Marshal(nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	goodBTF, err := goodBuilder.Spec()
	if err != nil {
		t.Fatal(err)
	}
	badBuilder, err := btf.NewBuilder([]btf.Type{
		&btf.Func{Name: "bpf_fentry_test1", Type: &btf.FuncProto{Return: i32, Params: []btf.FuncParam{{Name: "a", Type: u32}}}},
	}, nil)
	if err != nil {
		t.Fatal(err)
	}
	badBTFRaw, err := badBuilder.Marshal(nil, nil)
	if err != nil {
		t.Fatal(err)
	}

	tmp := t.TempDir()
	missingPath := filepath.Join(tmp, "missing-vmlinux")
	corruptPath := filepath.Join(tmp, "corrupt-vmlinux")
	goodPath := filepath.Join(tmp, "good-vmlinux")
	badProtoPath := filepath.Join(tmp, "bad-proto-vmlinux")
	if err := os.WriteFile(corruptPath, []byte("not-btf"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(goodPath, goodBTFRaw, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(badProtoPath, badBTFRaw, 0o644); err != nil {
		t.Fatal(err)
	}

	xdpDir := writeTempRURAQModule(t, map[string]string{
		"xdp.go": "package testpkg\nimport \"ruraq.dev\"\nfunc Pass(ctx *ruraq.XDP) ruraq.XDPAction { return ruraq.XDPPass }\n",
	})
	fentryDir := writeTempRURAQModule(t, map[string]string{
		"fentry.go": "package testpkg\n//ruraq:section fentry/bpf_fentry_test1\nfunc Enter(a int32) {}\n",
	})

	origHostBTF := hostKernelBTFPath
	t.Cleanup(func() { hostKernelBTFPath = origHostBTF })

	// 1. Non-BTF program must compile lazily even when default BTF is missing or corrupt.
	for _, path := range []string{missingPath, corruptPath} {
		hostKernelBTFPath = path
		if _, err := CompilePackageELFs(xdpDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true}); err != nil {
			t.Fatalf("XDP compile with default BTF %q = %v, want nil (lazy BTF)", path, err)
		}
	}

	// 2. BTF-dependent program with missing default BTF produces actionable diagnostic.
	hostKernelBTFPath = missingPath
	if _, err := CompilePackageELFs(fentryDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true}); err == nil ||
		!strings.Contains(err.Error(), "default kernel BTF") || !strings.Contains(err.Error(), "-kernel-btf") {
		t.Fatalf("fentry with missing default BTF = %v, want actionable diagnostic", err)
	}

	// 3. BTF-dependent program with corrupt default BTF produces load diagnostic.
	hostKernelBTFPath = corruptPath
	if _, err := CompilePackageELFs(fentryDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true}); err == nil ||
		!strings.Contains(err.Error(), "load kernel BTF") {
		t.Fatalf("fentry with corrupt default BTF = %v, want load diagnostic", err)
	}

	// 4. BTF-dependent program succeeds with valid default BTF and no explicit -kernel-btf.
	hostKernelBTFPath = goodPath
	if _, err := CompilePackageELFs(fentryDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true}); err != nil {
		t.Fatalf("fentry with valid default BTF = %v, want nil", err)
	}

	// 5. Explicit KernelBTF override takes precedence over an incompatible default BTF.
	hostKernelBTFPath = badProtoPath
	if _, err := CompilePackageELFs(fentryDir, []string{"."}, "", &Options{License: "GPL", EnableBTF: true, KernelBTF: goodBTF}); err != nil {
		t.Fatalf("fentry with explicit KernelBTF override = %v, want nil", err)
	}
}

func TestEntryErrnoABI(t *testing.T) {
	dir := writeTempRURAQModule(t, map[string]string{"entry.go": `package p

import (
	"errors"
	"io"
	"syscall"

	"ruraq.dev"
)

func Allow(*ruraq.Syscall) error { return nil }
func Deny(*ruraq.Syscall) error  { return syscall.EACCES }
func Variable(ctx *ruraq.Syscall) error {
	e := syscall.Errno(syscall.EACCES)
	if ctx.PID() == 1 {
		e = syscall.EPERM
	}
	return e
}
func Bad(*ruraq.Syscall) error { return errors.New("denied") }
func Mixed(ctx *ruraq.Syscall) error {
	var result error = syscall.EACCES
	if ctx.PID() == 1 {
		result = io.EOF
	}
	return result
}
func Observe(ctx *ruraq.Tracepoint) {
	if ctx.PID() == 1 {
		return
	}
	println("observed")
}
`})
	path := filepath.Join(dir, "entry.go")
	compiler := newCompiler()
	for _, name := range []string{"Allow", "Deny", "Variable", "Bad", "Mixed", "Observe"} {
		t.Run(name, func(t *testing.T) {
			kind := ebpf.Syscall
			if name == "Observe" {
				kind = ebpf.TracePoint
			}
			prog, err := compiler.CompileFile(path, name, kind)
			if name == "Bad" || name == "Mixed" {
				if err == nil || !(strings.Contains(err.Error(), "syscall.Errno") || strings.Contains(err.Error(), "errors.New")) {
					t.Fatalf("invalid entry error = %v", err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			exits := 0
			for i, ins := range prog.Instructions {
				if ins.OpCode != asm.Return().OpCode {
					continue
				}
				exits++
				if i == 0 {
					t.Fatal("exit without return value")
				}
				prev := prog.Instructions[i-1]
				want := asm.Neg.Imm(asm.R0, 0)
				if name == "Observe" {
					want = asm.Mov.Imm(asm.R0, 0)
				}
				if prev.OpCode != want.OpCode || prev.Dst != want.Dst || prev.Constant != want.Constant {
					t.Fatalf("before exit: %v, want %v", prev, want)
				}
			}
			if exits == 0 {
				t.Fatal("no exit instruction")
			}
		})
	}
}

func TestCompileFrameABIScalarFreeVarWidth(t *testing.T) {
	object, err := testCompileObject("testdata/calls.go", "MethodValueSavedValueReceiver", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatal(err)
	}
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatal(err)
	}
	program := spec.Programs["MethodValueSavedValueReceiver"]
	if program == nil {
		t.Fatal("compiled object is missing MethodValueSavedValueReceiver")
	}
	sawAlignedWordLoad := false
	for i := 0; i+1 < len(program.Instructions); i++ {
		add := program.Instructions[i]
		load := program.Instructions[i+1]
		if add.OpCode == asm.Add.Op(asm.ImmSource) && add.Dst == asm.R1 && add.Constant == 4 &&
			load.Src == asm.R1 && load.Offset == 0 {
			if load.OpCode == asm.LoadMemOp(asm.DWord) {
				t.Fatalf("frame ABI capture at +4 loaded with DWord (misaligned): %v; %v", add, load)
			}
			if load.OpCode == asm.LoadMemOp(asm.Word) {
				sawAlignedWordLoad = true
			}
		}
	}
	if !sawAlignedWordLoad {
		t.Fatal("expected 4-byte Word load for 4-byte scalar FreeVar at argument frame offset +4")
	}
}

func TestCompileBoolReturnMaskAndZeroAggregateReturn(t *testing.T) {
	t.Run("bool_defer_return_masked_to_1", func(t *testing.T) {
		objs, err := CompilePackageELFs("../examples/steer", []string{"."}, "LookupSocket", &Options{License: "GPL"})
		if err != nil {
			t.Fatal(err)
		}
		if len(objs) != 1 {
			t.Fatalf("compiled %d objects, want 1", len(objs))
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
		if err != nil {
			t.Fatal(err)
		}
		prog := spec.Programs["LookupSocket"]
		if prog == nil {
			t.Fatal("missing LookupSocket program")
		}
		for _, ins := range prog.Instructions {
			if ins.OpCode == asm.And.Op32(asm.ImmSource) && ins.Dst == asm.R0 && ins.Constant == 0xff {
				t.Fatalf("bool return normalized with 0xff instead of 1: %v", ins)
			}
		}
	})

	t.Run("zero_aggregate_multi_return", func(t *testing.T) {
		dir, err := os.MkdirTemp(".", ".zero-agg-return-*")
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { _ = os.RemoveAll(dir) })
		src := `package main

import (
	"net/netip"
	"ruraq.dev"
)

func parseAddr(pkt []byte) (netip.Addr, uint32, bool) {
	if len(pkt) < 4 {
		return netip.Addr{}, 0, false
	}
	return netip.AddrFrom4([4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}), uint32(len(pkt)), true
}

func Entry(p *ruraq.XDP) ruraq.XDPAction {
	addr, n, ok := parseAddr(p.Bytes())
	if !ok || !addr.Is4() || n == 0 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}
`
		if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
		objs, err := CompilePackageELFs(dir, []string{"."}, "Entry", &Options{License: "GPL"})
		if err != nil {
			t.Fatal(err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(objs[0].Object))
		if err != nil {
			t.Fatal(err)
		}
		prog := spec.Programs["Entry"]
		if prog == nil {
			t.Fatal("missing Entry program")
		}
		for i := 0; i+2 < len(prog.Instructions); i++ {
			a := prog.Instructions[i]
			c := prog.Instructions[i+2]
			if a.OpCode == asm.Mov.Op(asm.ImmSource) && a.Dst == asm.R1 && a.Constant == 0 &&
				c.OpCode == asm.LoadMemOp(asm.DWord) && c.Src == asm.R1 {
				t.Fatalf("zero aggregate return dereferenced null R1: %v .. %v", a, c)
			}
		}
	})
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"encoding/binary"
	"reflect"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
	"ruraq.dev/internal"
)

// CompileFile compiles an entry with a default execution contract into an
// eBPF program specification. Use CompileCollection when the entry depends
// on a declared map. Use CompileObject for entries that require an explicit
// section or reference BTF, and for operations such as arena allocation that
// require ELF metadata or kfunc relocations.
func CompileFile(path, entry string, kind ebpf.ProgramType) (*ebpf.ProgramSpec, error) {
	return newCompiler().CompileFile(path, entry, kind)
}

// CompileCollection compiles a supported entry and its statically referenced
// maps into a Cilium collection specification.
// The collection contains one program and only maps reachable from that
// program. It does not create kernel objects. Operations requiring ELF BTF or
// kfunc relocations, such as arena allocation, require CompileObject.
func CompileCollection(path, entry string, kind ebpf.ProgramType) (*ebpf.CollectionSpec, error) {
	return newCompiler().CompileCollection(path, entry, kind)
}

// CompileOptions configures ahead-of-time object compilation. A license is
// required. Objects support little-endian BPF programs with BTF-defined maps
// for supported map declarations.
type CompileOptions struct {
	// BuildTags selects source files using ordinary Go build-tag rules.
	BuildTags []string
	// Section is the ELF program section. The default is "tracepoint" for
	// tracepoint programs and "xdp" for XDP programs. A tracepoint section with
	// an auto-attach target uses "tracepoint/<category>/<event>".
	// Raw tracepoint programs use "raw_tp/sys_enter".
	Section string
	// License is the license string stored in the ELF object.
	License string
	// ByteOrder selects the eBPF target byte order. Nil defaults to little
	// endian; other byte orders are currently rejected.
	ByteOrder binary.ByteOrder
	// EnableBTF adds function and scalar type metadata to the ELF object.
	EnableBTF bool
	// EnableCORE enables the supported kernel field relocations and also
	// includes the local BTF required to apply them.
	EnableCORE bool
	// KernelBTF overrides the default kernel BTF source (/sys/kernel/btf/vmlinux)
	// for kernel types and hook prototypes. When nil, the default kernel BTF is
	// loaded lazily only if a reachable program requires it.
	KernelBTF *btf.Spec
}

// VerifyResult reports the outcome of VerifyObject against either the running
// kernel or an explicit reference *btf.Spec.
type VerifyResult = internal.VerifyResult

// CapabilityRequirement records one BPF helper, kfunc, map, BTF, lock, or
// callback context required by emitted code.
type CapabilityRequirement = internal.CapabilityRequirement

// ExecutionCapability identifies the attachment and flags of a verified load.
type ExecutionCapability = internal.ExecutionCapability

// CapabilityError reports a missing kernel capability.
type CapabilityError = internal.CapabilityError

// ELFSectionInfo describes one ELF section.
type ELFSectionInfo = internal.ELFSectionInfo

// ELFProgramInfo describes one BPF entry in an ELF object.
type ELFProgramInfo = internal.ELFProgramInfo

// ELFMapInfo describes one map definition in an ELF object.
type ELFMapInfo = internal.ELFMapInfo

// ELFInspection describes sections, programs, maps, and digests in an object.
type ELFInspection = internal.ELFInspection

// PackageELF is one relocatable ELF object containing the selected programs
// from a Go package and the maps they share.
type PackageELF struct {
	PackagePath string
	PackageName string
	SourceFiles []string
	Programs    []CompiledProgram
	Object      []byte
}

// CompiledProgram identifies one independently loadable program in a package ELF.
type CompiledProgram struct {
	Entry       string
	ProgramType ebpf.ProgramType
}

// CompilePackageELFs compiles supported entry functions in each selected Go
// package into one ELF object per package. Every entry remains a separate BPF
// program. Maps referenced by multiple entries are emitted once and shared.
// An empty patterns slice selects the package in dir; entry optionally limits
// compilation to one named entry. opts must provide a license.
func CompilePackageELFs(dir string, patterns []string, entry string, opts *CompileOptions) ([]PackageELF, error) {
	compiled, err := internal.CompilePackageELFs(dir, patterns, entry, compilerOptions(opts))
	if err != nil {
		return nil, err
	}
	objects := make([]PackageELF, len(compiled))
	for index, object := range compiled {
		programs := make([]CompiledProgram, len(object.Programs))
		for programIndex, program := range object.Programs {
			programs[programIndex] = CompiledProgram{Entry: program.Entry, ProgramType: program.ProgramType}
		}
		objects[index] = PackageELF{
			PackagePath: object.PackagePath,
			PackageName: object.PackageName,
			SourceFiles: append([]string(nil), object.SourceFiles...),
			Programs:    programs,
			Object:      object.Object,
		}
	}
	return objects, nil
}

// CompileObject compiles one supported entry into a standard ELF relocatable
// object. The object contains that program and the maps, BTF, and relocations
// required by its supported operations. opts must provide a license. The
// returned object is not loaded or attached to the kernel.
func CompileObject(path, entry string, kind ebpf.ProgramType, opts *CompileOptions) ([]byte, error) {
	return newCompiler().CompileObject(path, entry, kind, compilerOptions(opts))
}

func newCompiler() *internal.Compiler {
	return internal.NewCompiler(reflect.TypeOf(Tracepoint{}).PkgPath())
}

func compilerOptions(options *CompileOptions) *internal.Options {
	if options == nil {
		return nil
	}
	return &internal.Options{
		BuildTags:  options.BuildTags,
		Section:    options.Section,
		License:    options.License,
		ByteOrder:  options.ByteOrder,
		EnableBTF:  options.EnableBTF,
		EnableCORE: options.EnableCORE,
		KernelBTF:  options.KernelBTF,
	}
}

// VerifyObject verifies one ELF entry against the running kernel (when
// kernelBTF is nil) or validates its BTF and kfunc requirements offline
// against an explicit *btf.Spec.
func VerifyObject(object []byte, entry string, kernelBTF *btf.Spec) (*VerifyResult, error) {
	return internal.VerifyObject(object, entry, kernelBTF)
}

// InspectObject parses an ELF object and reports its BPF programs, maps,
// metadata sections, and content digests. It does not load the object.
func InspectObject(object []byte) (ELFInspection, error) {
	return internal.InspectELF(object)
}

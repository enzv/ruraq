// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Introduction
//
// This document is the specification for the ruraq Go-to-eBPF compiler. It defines the
// accepted Go language subset, the target BPF instruction encoding and conformance
// groups, the register and stack-frame model, pre-lowering safety proofs, the
// relocatable ELF object format, and package-native Go interoperability.
//
// ruraq loads and type-checks Go packages with the Go toolchain, constructs typed
// Static Single Assignment (SSA) graphs, follows calls reachable from each recognized
// entry function, proves safety and boundedness on reachable code, and emits
// little-endian 64-bit BPF machine code. A package may contain ordinary userspace
// code; only the reachable BPF call graph must fit the supported language subset.
// Parse and type errors still fail compilation.
//
// # Notation and conventions
//
// Normative requirements are stated in declarative present tense. Restrictions imposed
// by current compiler lowering, host platforms, or Linux verifier limits are marked
// explicitly as implementation restrictions.
//
// Target integer widths follow RFC 9669 notation. Signed N-bit integers are written sN
// and unsigned N-bit integers are written uN, where N is 8, 16, 32, or 64.
// Architectural registers are written R0 through R10. Negative offsets relative to
// the frame pointer R10 denote stack frame slots.
//
// Syntax and semantic rules are illustrated with code blocks. Comments mark accepted and
// rejected forms:
//
//	func divideChecked(a, b uint32) uint32 {
//		if b == 0 {
//			return 0
//		}
//		return a / b // valid: divisor is proven nonzero on this path
//	}
//
//	func divideUnchecked(a, b uint32) uint32 {
//		return a / b // invalid: cannot be proven safe (divisor may be zero)
//	}
//
// # Compilation model and reachability
//
// Ordinary Go calls are compiled from reachable code regardless of package origin.
// Package identity matters for Go semantics and exact intrinsic binding. A package
// path alone cannot justify rejection, omission of a call edge, or an assumption
// about memory effects.
//
// Compatibility is determined per reachable operation rather than per imported package.
// Standard library packages, external Go modules, and local packages are lowered
// identically through the Go frontend.
//
// Every reachable call resolves via its type-checked *types.Func identity, receiver
// type, and instantiated type arguments rather than source spelling or import aliases.
// Each resolved call follows one of three outcomes: an ordinary Go body is lowered
// with its reachable callees; a recognized semantic operation is checked against its
// contract and lowered directly; or an unsupported operation stops compilation with a
// source position and call chain.
//
// Declarations without a Go SSA body (assembly stubs or runtime-linked functions) are
// rejected unless they are explicitly recognized semantic operations. User-defined
// functions or methods sharing the name of a recognized operation remain ordinary Go
// calls.
//
// # Entry points and execution contracts
//
// An entry function binds a Go function to a Linux BPF program type through its Go
// signature and ELF section. Entry contracts define the program type, context type,
// return ABI, ELF section, target binding, and context-field permissions. Semantic
// validation and code generation consume the same registry; [ProgramContracts] exposes
// a JSON-ready projection of that registry for generated reference pages.
//
// The main function of package main is a userspace entry point and is rejected as a
// BPF hook.
//
// # Common entry contracts
//
// Common entries include:
//
//   - XDP: func(*ruraq.XDP) ruraq.Verdict, section xdp.
//   - TC classifier: func(*ruraq.TC) ruraq.Verdict, section classifier.
//   - Tracepoint: func(*ruraq.Tracepoint), section tracepoint.
//   - Raw syscall tracepoint: func(*ruraq.RawTracepoint), section
//     raw_tp/sys_enter.
//   - BPF syscall: func(*ruraq.Syscall) error, section syscall.
//
// Observation hooks return no value. XDP, TC, TCX, Netkit, socket, Netfilter, and
// cgroup verdict hooks return [ruraq.Verdict], validated at compile time against the
// enclosing hook's allowed verdict set and lowered to the Linux kernel ABI integer.
// Flow-dissector hooks return bool (true lowers to BPF_OK, false to BPF_DROP).
// Cgroup congestion and bind-capability modifiers are expressed via
// [ruraq.CgroupSKB.ReportCongestion] and [ruraq.SockAddr.BypassCap]. LSM and fmod_ret
// hooks return error; their errors must be nil or [syscall.Errno].
//
// Programmatic ahead-of-time compilation uses [ruraq.Compile] with [ruraq.Options].
//
// Contracts sharing an opaque context type are disambiguated by a //ruraq:section
// directive specifying the ELF section. The complete inventory of active program
// contracts is listed in Program contracts below.
//
// # Raw syscall tracepoints
//
// An entry of type func(*ruraq.RawTracepoint) compiles for the non-sleepable
// sys_enter raw tracepoint under section raw_tp/sys_enter or
// raw_tracepoint/sys_enter. Calling tp.SyscallNumber() reads the 64-bit syscall
// number on a 64-bit source ABI and 64-bit kernel while leaving the preceding register
// frame slot opaque. Selecting raw_tp/sys_exit or raw_tracepoint/sys_exit enables
// tp.SyscallResult().
//
// Implementation restriction: kfunc calls are rejected in raw syscall tracepoint entries.
//
// # BTF trampolines, extensions, LSM hooks, and struct_ops
//
// BTF-typed contracts resolve kernel prototypes lazily from /sys/kernel/btf/vmlinux by
// default, or from an explicit -kernel-btf override for cross-compilation and
// reproducible builds. Entry parameters must match the integer widths and signedness of
// the 8-byte trampoline slots in the reference BTF prototype.
//
//	//ruraq:section fexit/close_fd
//	func ObserveExit(fd uint32, result int32) int32 {
//		return 0
//	}
//
//	//ruraq:section lsm/mmap_addr
//	func RestrictMmap(addr uint64, prev int32) int32 {
//		if prev != 0 {
//			return prev // valid: propagates nonzero previous decision
//		}
//		if addr < 0x10000 {
//			return -1   // valid: negative errno when prev == 0
//		}
//		return 0
//	}
//
//	//ruraq:section struct_ops (bpf_testmod_ops:test_1)
//	func TestCallback() int32 {
//		return 1
//	}
//
// For freplace/<function>, reference BTF must come from the target BPF program, the
// target must have global BTF linkage, and its parameters must fit within the
// five-register BPF limit and return int32.
package internal

import (
	stdcontext "context"
	"encoding/binary"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	logslog "log/slog"
	"maps"
	"math"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/tools/go/packages"
)

// CallSiteIRPlan is the lowering contract for one statically resolved call.
// Its identities and operands are local to the caller's FunctionIR.
type CallSiteIRPlan struct {
	Site              *InstructionIR
	Callee            *FunctionIR
	Arguments         []ValueID
	Captures          []ValueID
	Layout            CallLayout
	FunctionParameter *ValueIR
}

// CallSitePlan is the resource planner's IR call-edge contract for backend
// lowering.
type CallSitePlan struct {
	Kind   CallKind
	Layout CallLayout

	IR                  CallSiteIRPlan
	CallSiteIR          *InstructionIR
	CalleeIR            *FunctionIR
	ArgumentsIR         []ValueID
	CapturesIR          []ValueID
	FunctionParameterIR *ValueIR
}

func populateCallSiteIRPlans(module *ModuleIR, plans map[*FunctionIR]FunctionPlan) error {
	if module == nil {
		return FormatError("ruraq: call-site IR planning requires a module")
	}
	if err := verifyInterfaceCallTargetEdgesIR(module); err != nil {
		return err
	}
	for caller, functionPlan := range plans {
		if caller == nil {
			return FormatError("ruraq: call-site plan has no caller function")
		}
		for index := range functionPlan.CallSites {
			callSite := &functionPlan.CallSites[index]
			if callSite.IR.Site == nil {
				callSite.IR.Site = callSite.CallSiteIR
			}
			if callSite.IR.Callee == nil {
				callSite.IR.Callee = callSite.CalleeIR
			}
			if len(callSite.IR.Arguments) == 0 && len(callSite.ArgumentsIR) != 0 {
				callSite.IR.Arguments = append([]ValueID(nil), callSite.ArgumentsIR...)
			}
			if len(callSite.IR.Captures) == 0 && len(callSite.CapturesIR) != 0 {
				callSite.IR.Captures = append([]ValueID(nil), callSite.CapturesIR...)
			}
			if callSite.IR.FunctionParameter == nil {
				callSite.IR.FunctionParameter = callSite.FunctionParameterIR
			}
			callSite.IR.Layout = callSite.Layout
			if callSite.IR.Site == nil || callSite.IR.Callee == nil {
				return FormatError("ruraq: call-site plan in %s has no matching IR call or callee", caller.Name)
			}
			if callSite.IR.Site.Block == nil || callSite.IR.Site.Block.Function != caller || callSite.IR.Site.Call == nil {
				return FormatError("ruraq: call-site plan in %s has an invalid call instruction", caller.Name)
			}
			call := callSite.IR.Site.Call
			if !callSiteHasMatchingModuleEdgeIR(module, caller, callSite) {
				siteTarget := "<dynamic>"
				if call.StaticCallee != nil {
					siteTarget = call.StaticCallee.RelName
				} else if call.StaticExt != nil {
					siteTarget = call.StaticExt.RelName
				}
				planTarget := "<nil>"
				if callSite.IR.Callee != nil {
					planTarget = callSite.IR.Callee.RelName
				}
				return FormatError("ruraq: call-site plan in %s does not match its IR call edge (site target %s, plan target %s)", caller.Name, siteTarget, planTarget)
			}
			callSite.CallSiteIR = callSite.IR.Site
			callSite.CalleeIR = callSite.IR.Callee
			callSite.ArgumentsIR = callSite.IR.Arguments
			callSite.CapturesIR = callSite.IR.Captures
			callSite.FunctionParameterIR = callSite.IR.FunctionParameter
		}
		plans[caller] = functionPlan
	}
	return nil
}

func verifyInterfaceCallTargetEdgesIR(module *ModuleIR) error {
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			if block == nil {
				continue
			}
			for _, instruction := range block.Instructions {
				if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
					!instruction.Call.IsInvoke || len(instruction.Call.ExternalTargets) != 0 || fnvReceiver(instruction) != nil {
					continue
				}
				if instruction.Call.Method != nil && instruction.Call.Method.Name() == "Write" &&
					isKernelSocketPointerType(objectConcreteValueType(module, function, instruction.Call.Value), module.SourcePackagePath) {
					continue
				}
				call := instruction.Call
				if len(call.StaticTargets) == 0 {
					return FormatError("ruraq: interface call in %s has no concrete MIR targets", function.Name)
				}
				edgeTargets := make(map[*FunctionIR]struct{}, len(call.StaticTargets))
				for _, edge := range module.CallEdges {
					if edge == nil || edge.Caller != function || edge.CallSite != instruction || edge.Kind != CallInterface ||
						edge.External || edge.Callee == nil {
						continue
					}
					if _, duplicate := edgeTargets[edge.Callee]; duplicate {
						return FormatError("ruraq: interface call in %s has duplicate MIR target edges", function.Name)
					}
					edgeTargets[edge.Callee] = struct{}{}
				}
				if len(edgeTargets) != len(call.StaticTargets) {
					return FormatError("ruraq: interface call target set in %s does not match its MIR call edges", function.Name)
				}
				seen := make(map[*FunctionIR]struct{}, len(call.StaticTargets))
				for _, target := range call.StaticTargets {
					if target == nil {
						return FormatError("ruraq: interface call in %s has a nil MIR target", function.Name)
					}
					if _, duplicate := seen[target]; duplicate {
						return FormatError("ruraq: interface call in %s has duplicate MIR targets", function.Name)
					}
					seen[target] = struct{}{}
					if _, ok := edgeTargets[target]; !ok {
						return FormatError("ruraq: interface call target %s in %s has no matching MIR call edge", target.RelName, function.Name)
					}
				}
			}
		}
	}
	return nil
}

func callSiteHasMatchingModuleEdgeIR(module *ModuleIR, caller *FunctionIR, plan *CallSitePlan) bool {
	if module == nil || caller == nil || plan == nil || plan.IR.Site == nil || plan.IR.Callee == nil {
		return false
	}
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Caller != caller || edge.CallSite != plan.IR.Site || edge.Callee != plan.IR.Callee ||
			edge.External || edge.Kind != plan.Kind || edge.FunctionParameter != plan.IR.FunctionParameter {
			continue
		}
		if slices.Equal(edge.Arguments, plan.IR.Arguments) && slices.Equal(edge.Captures, plan.IR.Captures) {
			return true
		}
	}
	return false
}

// CompileFile compiles a supported entry into an eBPF program specification.
// It returns an error if entry depends on a
// declared eBPF map; use CompileCollection for ordinary map-dependent
// programs. Operations requiring ELF BTF or kfunc relocations, such as arena
// allocation, require CompileObject.
func CompileFile(path, entry string, kind ebpf.ProgramType) (*ebpf.ProgramSpec, error) {
	compiler := newCompiler()
	defer compiler.ReleaseSSA()
	result, err := compiler.compileSource(path, entry, kind, false, nil, false, false)
	if err != nil {
		return nil, err
	}
	return result.program, nil
}

// CompileCollection compiles a supported entry and its statically referenced
// maps into a Cilium collection specification.
// The collection contains one program and only maps reachable from that
// program. It does not create kernel objects. Operations requiring ELF BTF or
// kfunc relocations, such as arena allocation, require CompileObject.
func CompileCollection(path, entry string, kind ebpf.ProgramType) (*ebpf.CollectionSpec, error) {
	compiler := newCompiler()
	defer compiler.ReleaseSSA()
	result, err := compiler.compileSource(path, entry, kind, true, nil, false, false)
	if err != nil {
		return nil, err
	}
	if err := resolveAsyncKfuncCalls(result.program); err != nil {
		return nil, err
	}
	return &ebpf.CollectionSpec{
		Programs: map[string]*ebpf.ProgramSpec{entry: result.program},
		Maps:     result.maps,
	}, nil
}

// CompileFile compiles one entry using this compiler's package state.
func (compiler *Compiler) CompileFile(path, entry string, kind ebpf.ProgramType) (*ebpf.ProgramSpec, error) {
	result, err := compiler.compileSource(path, entry, kind, false, nil, false, false)
	if err != nil {
		return nil, err
	}
	return result.program, nil
}

// CompileCollection compiles one entry and its reachable maps using this
// compiler's package state.
func (compiler *Compiler) CompileCollection(path, entry string, kind ebpf.ProgramType) (*ebpf.CollectionSpec, error) {
	result, err := compiler.compileSource(path, entry, kind, true, nil, false, false)
	if err != nil {
		return nil, err
	}
	if err := resolveAsyncKfuncCalls(result.program); err != nil {
		return nil, err
	}
	return &ebpf.CollectionSpec{
		Programs: map[string]*ebpf.ProgramSpec{entry: result.program},
		Maps:     result.maps,
	}, nil
}

// Options configures ahead-of-time object compilation. A license is
// required. Objects support little-endian BPF programs with BTF-defined maps
// for supported map declarations.
type Options struct {
	// Logger receives optional compiler phase events. Nil disables compiler output.
	Logger *logslog.Logger
	// BuildTags selects source files using ordinary Go build-tag rules.
	BuildTags []string
	// Section is the ELF program section. Defaults are "tracepoint" for
	// tracepoint programs, "xdp" for XDP, "tc" for TC, and "syscall" for
	// sleepable syscall programs. A tracepoint section with an auto-attach
	// target uses "tracepoint/<category>/<event>". Raw tracepoint programs use
	// "raw_tp/sys_enter".
	Section string
	// License is the license string stored in the ELF object.
	License string
	// ByteOrder selects the eBPF target byte order. Nil defaults to little
	// endian; other byte orders are currently rejected.
	ByteOrder binary.ByteOrder
	// EnableBTF adds function and scalar type metadata to the ELF object.
	EnableBTF bool
	// EnableCORE enables the supported current-task field relocations and also
	// includes the local BTF required to apply them.
	EnableCORE bool
	// KernelBTF supplies explicit reference BTF for kernel types, hook prototypes,
	// and target-specific native call ABIs.
	KernelBTF *btf.Spec
	// Overlay supplies in-memory file replacements for package loading.
	Overlay map[string][]byte
}

// BackendMetrics describes emitted instructions and stack use for one function.
type BackendMetrics struct {
	Function                  string
	InstructionCount          int
	InstructionSlots          int
	NormalizationRequests     int
	Normalizations            int
	NormalizationInstructions int
	NormalizationElided       int
	RegisterMoves             int
	StackLoads                int
	StackStores               int
	StackBytes                int
	MaxStackBytes             int
	SSAStackValues            int
	ScalarSpillValues         int
	ScalarSpillSlots          int
	SuperoptRulesApplied      int
}

// CompileObject compiles one supported entry into a standard ELF relocatable
// object. The object contains that program and the maps, BTF, and relocations
// required by its supported operations. opts must provide a license. The
// returned object is not loaded or attached to the kernel.
func CompileObject(path, entry string, kind ebpf.ProgramType, opts *Options) ([]byte, error) {
	compiler := newCompiler()
	defer compiler.ReleaseSSA()
	return compiler.compileObject(path, entry, kind, opts)
}

// CompileObject compiles one entry to an ELF object using this compiler's package state.
func (compiler *Compiler) CompileObject(path, entry string, kind ebpf.ProgramType, opts *Options) ([]byte, error) {
	return compiler.compileObject(path, entry, kind, opts)
}

// CompileObjectWithMetrics compiles an object and returns per-function backend metrics.
func (compiler *Compiler) CompileObjectWithMetrics(path, entry string, kind ebpf.ProgramType, opts *Options) ([]byte, []BackendMetrics, error) {
	object, metrics, err := compiler.compileObjectWithMetrics(path, entry, kind, opts)
	if err != nil {
		return nil, nil, err
	}
	result := make([]BackendMetrics, len(metrics))
	for index, metric := range metrics {
		result[index] = BackendMetrics{
			Function:                  metric.function,
			InstructionCount:          metric.instructionCount,
			InstructionSlots:          metric.instructionSlots,
			NormalizationRequests:     metric.normalizationRequests,
			Normalizations:            metric.normalizations,
			NormalizationInstructions: metric.normalizationInstructions,
			NormalizationElided:       metric.normalizationElided,
			RegisterMoves:             metric.registerMoves,
			StackLoads:                metric.stackLoads,
			StackStores:               metric.stackStores,
			StackBytes:                metric.stackBytes,
			MaxStackBytes:             metric.maxStackBytes,
			SSAStackValues:            metric.ssaStackValues,
			ScalarSpillValues:         metric.scalarSpillValues,
			ScalarSpillSlots:          metric.scalarSpillSlots,
			SuperoptRulesApplied:      metric.superoptRulesApplied,
		}
	}
	return object, result, nil
}

func (compiler *Compiler) compileObject(path, entry string, kind ebpf.ProgramType, opts *Options) ([]byte, error) {
	object, _, err := compiler.compileObjectInternal(path, entry, kind, opts, false)
	return object, err
}

func (compiler *Compiler) compileObjectWithMetrics(path, entry string, kind ebpf.ProgramType, opts *Options) ([]byte, []backendMetrics, error) {
	return compiler.compileObjectInternal(path, entry, kind, opts, true)
}

func (compiler *Compiler) compileObjectInternal(path, entry string, kind ebpf.ProgramType, opts *Options, collectMetrics bool) ([]byte, []backendMetrics, error) {
	if opts != nil && opts.Logger != nil {
		compiler.SetLogger(opts.Logger)
	}
	if opts == nil || strings.TrimSpace(opts.License) == "" {
		return nil, nil, FormatError("ruraq: object compilation requires an explicit license")
	}
	var contract programContract
	var err error
	if opts.Section == "" && len(programContractsForKind(kind)) > 1 {
		var inferred bool
		contract, inferred, err = compiler.inferSourceContract(path, entry, kind, opts.BuildTags)
		if err != nil {
			return nil, nil, err
		}
		if !inferred {
			contract, err = resolveProgram(kind, opts.Section)
		}
	} else {
		contract, err = resolveProgram(kind, opts.Section)
	}
	if err != nil {
		return nil, nil, err
	}
	contract.explicitUserSection = opts.Section != ""
	return compiler.compileProgramObject(path, entry, contract, opts, collectMetrics)
}

func (compiler *Compiler) inferSourceContract(path, entry string, kind ebpf.ProgramType, buildTags []string) (programContract, bool, error) {
	loaded, err := compiler.loadPackage(path, buildTags)
	if err != nil {
		return programContract{}, false, WrapError("ruraq: load package", err)
	}
	if loaded.root == nil || loaded.root.Types == nil {
		return programContract{}, false, FormatError("ruraq: source package has incomplete type information")
	}
	function, ok := loaded.root.Types.Scope().Lookup(entry).(*types.Func)
	if !ok {
		return programContract{}, false, nil
	}
	context := entryContext(function, compiler.sourcePackagePath)
	if context == "" || context == "Tracing" {
		return programContract{}, false, nil
	}
	contract, err := inferProgramForFunction(context, "", function, compiler.sourcePackagePath)
	if err != nil {
		return programContract{}, true, err
	}
	if contract.kind != kind {
		return programContract{}, true, FormatError("ruraq: entry %s uses *ruraq.%s (%s), not requested program type %s", entry, context, contract.name, kind)
	}
	return contract, true, nil
}

func (compiler *Compiler) compileProgramObject(path, entry string, contract programContract, opts *Options, collectMetrics bool) ([]byte, []backendMetrics, error) {
	started := time.Now()
	logger := compiler.log(PhaseEmit)
	byteOrder, err := objectByteOrder(opts.ByteOrder)
	if err != nil {
		return nil, nil, err
	}
	includeBTF := opts.EnableBTF || opts.EnableCORE
	contract.kernelBTF = opts.KernelBTF
	contract.btfLoader = &kernelBTFLoader{Explicit: opts.KernelBTF}
	result, err := compiler.compile(CompileRequest{
		Path:           path,
		Entry:          entry,
		Contract:       contract,
		AllowMaps:      true,
		BuildTags:      opts.BuildTags,
		IncludeBTF:     includeBTF,
		EnableCORE:     opts.EnableCORE,
		ImplicitMapBTF: true,
		CollectMetrics: collectMetrics,
	})
	if err != nil {
		return nil, nil, err
	}
	if err := resolveAsyncKfuncObjectReferences(result.program, opts.KernelBTF); err != nil {
		return nil, nil, err
	}
	result.program.License = opts.License
	result.contract.setELFMetadata(result.program)
	result.program.ByteOrder = byteOrder
	includeBTF = result.includeBTF || includeBTF
	object, err := writeELFObject(result.program, &result.contract, result.functionSymbols, result.maps, result.mapResources, result.dataSections, byteOrder, includeBTF, result.coreRelocations, result.btfTypes, result.btfSources, compiler.sourcePackagePath, result.contract.structOps, result.slogSites)
	if err != nil {
		return nil, nil, err
	}
	if logger.Enabled(stdcontext.Background(), logslog.LevelInfo) {
		logger.Info("object emitted", "entry", entry, "bytes", len(object), "programs", 1, "maps", len(result.maps), "btf_types", len(result.btfTypes), "duration_ms", time.Since(started).Milliseconds())
	}
	return object, result.backendMetrics, nil
}

func objectByteOrder(byteOrder binary.ByteOrder) (binary.ByteOrder, error) {
	if byteOrder == nil {
		return currentBPF.ByteOrder, nil
	}
	var sample [2]byte
	byteOrder.PutUint16(sample[:], 0x0102)
	if sample != [2]byte{0x02, 0x01} {
		return nil, FormatError("ruraq: only little-endian eBPF objects are supported")
	}
	return currentBPF.ByteOrder, nil
}

type compileResult struct {
	contract        programContract
	program         *ebpf.ProgramSpec
	maps            map[string]*ebpf.MapSpec
	mapResources    map[string]mapResource
	dataSections    []objectDataSection
	functionSymbols []string
	backendMetrics  []backendMetrics
	includeBTF      bool
	coreRelocations []coreRelocation
	btfTypes        []btf.Type
	btfSources      map[string]btfSourceLocation
	async           *asyncCompilation
	moduleIR        *ModuleIR
	effectSummaries map[*FunctionIR]EffectSummary
	escapeSummaries map[*FunctionIR]EscapeSummary
	resourcePlan    *resourcePlan
	globals         *globalLayout
	sourceFiles     []string
	slogSites       []SlogSite
}

func compileBTFTypes(dynamicObjects *dynamicObjectCompilation, arena *arenaCompilation, async *asyncCompilation, channels *channelCompilation) []btf.Type {
	types := asyncKfuncBTFTypes(async)
	types = append(types, channelKfuncBTFTypes(channels)...)
	if dynamicObjects != nil {
		types = append(types, dynamicObjectKfuncBTFTypes()...)
		if dynamicObjects.hasTaskOwnership {
			types = append(types, taskOwnershipBTFTypes()...)
		}
		if dynamicObjects.hasKernelSocket {
			types = append(types, ksockKfuncBTFTypes()...)
		}
		if dynamicObjects.hasFragmentReader {
			types = append(types, fragmentDynptrBTF())
		}
		if dynamicObjects.hasFileReader {
			types = append(types, fileDynptrKfuncBTFTypes()...)
		}
		if dynamicObjects.hasRCU {
			types = append(types, rcuKfuncBTFTypes()...)
		}
	}
	if arena != nil {
		types = append(types, arenaKfuncBTFTypes()...)
	}
	return types
}

func hasUserMapResources(resources map[string]mapResource) bool {
	for _, resource := range resources {
		if !resource.dataSection {
			return true
		}
	}
	return false
}

func addObjectDataSectionMap(specs map[string]*ebpf.MapSpec, resources map[string]mapResource, section objectDataSection) error {
	section = normalizeObjectDataSection(section)
	if !validObjectDataSectionName(section.Name) {
		return FormatError("ruraq: unsupported compiler data section %q", section.Name)
	}
	data := section.Data
	if sectionSize(section) == 0 || section.NoBits && len(data) != 0 || !section.NoBits && uint64(len(data)) != sectionSize(section) {
		return FormatError("ruraq: build %s: data section is empty", section.Name)
	}
	if sectionSize(section) > uint64(^uint32(0)) {
		return FormatError("ruraq: data section %s exceeds the BPF map value limit", section.Name)
	}
	const readonlyProgram = uint32(1 << 7)
	flags := uint32(0)
	if strings.HasPrefix(section.Name, ".rodata") {
		flags = readonlyProgram
	}
	var contents []ebpf.MapKV
	if !section.NoBits {
		contents = []ebpf.MapKV{{Key: uint32(0), Value: data}}
	}
	specs[section.Name] = &ebpf.MapSpec{
		Name:       section.Name,
		Type:       ebpf.Array,
		KeySize:    4,
		ValueSize:  uint32(sectionSize(section)),
		MaxEntries: 1,
		Flags:      flags,
		Contents:   contents,
	}
	resources[section.Name] = mapResource{
		name:        section.Name,
		dataSection: true,
		kind:        ebpf.Array,
		keySize:     4,
		valueSize:   int(sectionSize(section)),
		maxEntries:  1,
	}
	return nil
}

func compileSource(path, entry string, kind ebpf.ProgramType, allowMaps bool) (*compileResult, error) {
	return compileSourceWithTags(path, entry, kind, allowMaps, nil)
}

func compileSourceWithTags(path, entry string, kind ebpf.ProgramType, allowMaps bool, buildTags []string) (*compileResult, error) {
	return compileSourceWithFeatures(path, entry, kind, allowMaps, buildTags, false, false)
}

func compileSourceWithFeatures(path, entry string, kind ebpf.ProgramType, allowMaps bool, buildTags []string, includeBTF, enableCORE bool) (*compileResult, error) {
	compiler := newCompiler()
	defer compiler.ReleaseSSA()
	return compiler.compileSource(path, entry, kind, allowMaps, buildTags, includeBTF, enableCORE)
}

func bpfFunctionMetadataCompatibleIR(functions []*FunctionIR, sourcePackagePath string) bool {
	for _, function := range functions {
		if function == nil || !token.IsIdentifier(function.Name) || function.Signature == nil || function.Signature.Recv() != nil || function.Synthetic != "" || function.Signature.Results().Len() > 1 {
			return false
		}
		for index := range function.Signature.Params().Len() {
			if !bpfFunctionTypeCompatible(function.Signature.Params().At(index).Type(), sourcePackagePath) {
				return false
			}
		}
		if function.Signature.Results().Len() == 1 && !bpfScalarType(function.Signature.Results().At(0).Type()) {
			return false
		}
	}
	return true
}

func bpfFunctionTypeCompatible(typ types.Type, sourcePackagePath string) bool {
	typ = types.Unalias(typ)
	switch typ := typ.(type) {
	case *types.Named:
		return bpfFunctionTypeCompatible(typ.Underlying(), sourcePackagePath)
	case *types.Pointer:
		named, ok := types.Unalias(typ.Elem()).(*types.Named)
		return ok && namedContextType(named, sourcePackagePath)
	default:
		return bpfScalarType(typ)
	}
}

func bpfScalarType(typ types.Type) bool {
	typ = types.Unalias(typ)
	if named, ok := typ.(*types.Named); ok {
		typ = named.Underlying()
	}
	basic, ok := typ.(*types.Basic)
	return ok && basic.Info()&(types.IsInteger|types.IsBoolean) != 0
}

func (compiler *Compiler) compileSource(path, entry string, kind ebpf.ProgramType, allowMaps bool, buildTags []string, includeBTF, enableCORE bool) (*compileResult, error) {
	contracts := programContractsForKind(kind)
	if len(contracts) > 1 {
		inferred, found, err := compiler.inferSourceContract(path, entry, kind, buildTags)
		if err != nil {
			return nil, err
		}
		if found {
			return compiler.compile(CompileRequest{
				Path:       path,
				Entry:      entry,
				Contract:   inferred,
				AllowMaps:  allowMaps,
				BuildTags:  buildTags,
				IncludeBTF: includeBTF,
				EnableCORE: enableCORE,
			})
		}
	}
	contract, ok := selectProgramContract(contracts, "")
	if !ok {
		if err := validateSourceEntry(path, entry); err != nil {
			return nil, err
		}
		if len(contracts) == 0 {
			return nil, FormatError("ruraq: program type %s is not supported", kind)
		}
		return nil, FormatError("ruraq: %s programs require an explicit ELF section", contracts[0].name)
	}
	return compiler.compile(CompileRequest{
		Path:       path,
		Entry:      entry,
		Contract:   contract,
		AllowMaps:  allowMaps,
		BuildTags:  buildTags,
		IncludeBTF: includeBTF,
		EnableCORE: enableCORE,
	})
}

func validateSourceEntry(path, entry string) error {
	if strings.TrimSpace(path) == "" {
		return FormatError("ruraq: source path is empty")
	}
	if entry == "" {
		return FormatError("ruraq: entry name is empty")
	}
	return nil
}

// CompileRequest describes a single-entry compilation request routed through
// the unified compiler pipeline.
type CompileRequest struct {
	Path           string
	Entry          string
	Contract       programContract
	AllowMaps      bool
	BuildTags      []string
	IncludeBTF     bool
	EnableCORE     bool
	ImplicitMapBTF bool
	CollectMetrics bool
}

func (compiler *Compiler) compile(req CompileRequest) (*compileResult, error) {
	path := req.Path
	entry := req.Entry
	contract := req.Contract
	allowMaps := req.AllowMaps
	buildTags := req.BuildTags
	includeBTF := req.IncludeBTF
	enableCORE := req.EnableCORE
	implicitMapBTF := req.ImplicitMapBTF
	collectMetrics := req.CollectMetrics
	if err := validateSourceEntry(path, entry); err != nil {
		return nil, err
	}
	kind := contract.kind
	if contract.target.kind != targetFreplace || contract.target.reference == "" {
		if err := contract.resolveEntryABI(); err != nil {
			return nil, err
		}
	}
	includeBTF = includeBTF || contract.entryABI != nil
	absPath, err := filepath.Abs(path)
	if err != nil {
		return nil, WrapError("ruraq: resolve source path", err)
	}
	info, err := os.Stat(absPath)
	if err != nil {
		return nil, WrapError(fmt.Sprintf("ruraq: source file %q", path), err)
	}
	if info.IsDir() || filepath.Ext(absPath) != ".go" || strings.HasSuffix(absPath, "_test.go") {
		return nil, FormatError("ruraq: source path must name a non-test Go file")
	}

	loaded, err := compiler.loadPackage(absPath, buildTags)
	if err != nil {
		return nil, WrapError("ruraq: load package", err)
	}
	if len(loaded.loaded) != 1 || loaded.root == nil {
		return nil, FormatError("ruraq: source file does not identify one package")
	}
	pkg := loaded.root
	if !containsCompiledGoFile(pkg.CompiledGoFiles, absPath) {
		return nil, sourceFileContextError(absPath, "requested source file is excluded by the current build context")
	}
	if err := collectUnconditionalPackageErrors(loaded.loaded); err != nil {
		return nil, err
	}
	if pkg.Types == nil || pkg.TypesInfo == nil || pkg.Fset == nil {
		return nil, FormatError("ruraq: package loader returned incomplete type information")
	}
	if err := validateKernelProjectionDeclarations(pkg.Types, pkg.Fset, compiler.sourcePackagePath); err != nil {
		return nil, err
	}
	packageSources := make(sourcePackageMap, len(loaded.sources))
	for k, v := range loaded.sources {
		packageSources[k] = v
	}
	moduleDir := filepath.Dir(absPath)
	if pkg.Module != nil && pkg.Module.Dir != "" {
		moduleDir = pkg.Module.Dir
	}

	var selected *ast.FuncDecl
	var selectedFile *ast.File
	for _, syntax := range pkg.Syntax {
		filename := pkg.Fset.Position(syntax.Pos()).Filename
		resolved, resolveErr := filepath.Abs(filename)
		if resolveErr != nil || !samePath(resolved, absPath) {
			continue
		}
		for _, decl := range syntax.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if ok && fn.Recv == nil && fn.Name.Name == entry {
				selected = fn
				selectedFile = syntax
				break
			}
		}
	}
	if selected == nil {
		if err := collectPackageErrors(loaded.loaded); err != nil {
			return nil, err
		}
		return nil, FormatError("ruraq: entry %q is not declared in %q", entry, path)
	}
	if pkg.Name == "main" && entry == "main" {
		return nil, sourceError(pkg.Fset, selected.Pos(), "Go main function is a userspace process entry, not a BPF hook entry")
	}
	if _, ok := packageSources[pkg.Types].fileGoVersion(selectedFile); !ok {
		return nil, FormatError("ruraq: package loader returned no Go version for the selected source file")
	}
	directives, err := parsePackageDirectives(pkg, compiler.sourcePackagePath)
	if err != nil {
		return nil, err
	}
	object, ok := pkg.TypesInfo.Defs[selected.Name].(*types.Func)
	if !ok || object.Pkg() != pkg.Types {
		if err := collectPackageErrors(loaded.loaded); err != nil {
			return nil, err
		}
		return nil, FormatError("ruraq: entry %q is not a package-level function", entry)
	}
	toleratedFuncs, err := collectReachablePackageErrors(loaded.loaded, []*types.Func{object})
	if err != nil {
		return nil, err
	}
	loaded.recordToleratedFuncs(toleratedFuncs)
	if binding, hasDirective := directives.entries[object]; hasDirective {
		if contract.kind != ebpf.UnspecifiedProgram && binding.contract.kind != contract.kind {
			return nil, sourceError(pkg.Fset, binding.pos, fmt.Sprintf("//ruraq:%s on %s produces %s, not %s", binding.directive, entry, binding.contract.name, contract.name))
		}
		sectionConflict := contract.explicitUserSection && !binding.contract.acceptsSection(contract.section)
		if contract.explicitUserSection && binding.contract.explicitUserSection && contract.section != binding.contract.section {
			sectionConflict = true
		}
		if sectionConflict {
			return nil, wrapSourceError(pkg.Fset, binding.pos,
				FormatError("ELF section %q conflicts with //ruraq:section %s on %s", contract.section, binding.contract.section, entry))
		}
		resolved := binding.contract
		resolved.kernelBTF = contract.kernelBTF
		resolved.btfLoader = contract.btfLoader
		if resolved.target.kind == targetFreplace && resolved.target.reference != "" && resolved.kernelBTF == nil {
			refPath := filepath.Join(filepath.Dir(absPath), resolved.target.reference)
			refBTF, refErr := btf.LoadSpec(refPath)
			if refErr != nil {
				return nil, wrapSourceError(pkg.Fset, binding.pos, WrapError(fmt.Sprintf("ruraq: load freplace reference %q", resolved.target.reference), refErr))
			}
			resolved.kernelBTF = refBTF
		}
		contract = resolved
		if err := contract.resolveEntryABI(); err != nil {
			return nil, wrapSourceError(pkg.Fset, selected.Pos(), err)
		}
		includeBTF = includeBTF || contract.entryABI != nil || contract.abiPlan != nil
	}
	context := entryContext(object, compiler.sourcePackagePath)
	if contract.id != contractNone && context != "" && context != contract.context {
		var refined programContract
		refinedCount := 0
		for _, candidate := range programContracts() {
			if candidate.kind == contract.kind && candidate.context == context {
				if candidate.id == contract.id {
					refined = candidate
					refinedCount = 1
					break
				}
				refined = candidate
				refinedCount++
			}
		}
		if refinedCount == 1 {
			refined.kernelBTF = contract.kernelBTF
			refined.btfLoader = contract.btfLoader
			if contract.section != "" && refined.acceptsSection(contract.section) {
				refined.section = contract.section
				refined.attachTo = contract.attachTo
			}
			contract = refined
			if err := contract.resolveEntryABI(); err != nil {
				return nil, wrapSourceError(pkg.Fset, selected.Pos(), err)
			}
		}
	}
	if err := validateEntrySignature(object, &contract, context, compiler.sourcePackagePath); err != nil {
		return nil, wrapSourceError(pkg.Fset, selected.Pos(), err)
	}
	moduleIR, callPathsIR, packageModifiedGlobals, err := compiler.reachableModuleIR(loaded, object, compiler.sourcePackagePath, packageSources)
	if err != nil {
		return nil, err
	}
	if entryIR := moduleIR.Entry; entryIR != nil {
		if err := preflightSlogCalls(entryIR, packageSources); err != nil {
			return nil, err
		}
	}
	if err := inferXDPFragmentContract(&contract, moduleIR, pkg.Fset, selected.Pos()); err != nil {
		return nil, err
	}
	regionEffects, err := ComputeEffectSummaries(moduleIR)
	if err != nil {
		return nil, err
	}
	escapeSummaries, err := ComputeEscapeSummariesIR(moduleIR)
	if err != nil {
		return nil, err
	}
	if err := VerifyModuleIR(moduleIR); err != nil {
		return nil, WrapError("ruraq: verify semantic IR", err)
	}
	inlineEntrySet := map[*FunctionIR]bool{moduleIR.Entry: true}
	for _, fn := range moduleIR.Functions {
		if fn != nil && fn.Object != nil {
			if _, exported := directives.exports[fn.Object]; exported {
				inlineEntrySet[fn] = true
			}
		}
	}
	irMutated := foldReflectTypeForIR(moduleIR, pkg.TypesSizes) > 0
	if refineInlineSubprogramsIR(moduleIR, inlineEntrySet, pkg.TypesSizes) > 0 {
		irMutated = true
	}
	if foldReflectTypeForIR(moduleIR, pkg.TypesSizes) > 0 {
		irMutated = true
	}
	if foldClosedWorldInterfaceOpsIR(moduleIR) > 0 {
		irMutated = true
	}
	if pruneDeadBranchesIR(moduleIR, inlineEntrySet, nil) > 0 {
		irMutated = true
	}
	if irMutated {
		moduleIR.Proofs = nil
		for _, fn := range moduleIR.Functions {
			if fn == nil {
				continue
			}
			for _, blk := range fn.Blocks {
				if blk == nil {
					continue
				}
				for _, inst := range blk.Instructions {
					if inst != nil {
						inst.Reads = nil
						inst.Writes = nil
					}
				}
			}
			populateIRMemoryRefs(moduleIR, fn)
		}
		regionEffects, err = ComputeEffectSummaries(moduleIR)
		if err != nil {
			return nil, err
		}
		escapeSummaries, err = ComputeEscapeSummariesIR(moduleIR)
		if err != nil {
			return nil, err
		}
		if err := VerifyModuleIR(moduleIR); err != nil {
			return nil, WrapError("ruraq: verify inlined semantic IR", err)
		}
	}
	if err := checkPostInlineCallDepthIR(moduleIR, maxCallDepth); err != nil {
		return nil, err
	}
	persistentResources, err := planResourcesIR(moduleIR, packageSources, compiler.sourcePackagePath)
	if err != nil {
		return nil, err
	}
	goMaps, err := buildGoMapCompilationIR(moduleIR, persistentResources, compiler.sourcePackagePath)
	if err != nil {
		return nil, err
	}
	inputSourceFiles := compilationSourceFilesIR(moduleIR.Functions, moduleDir)
	if contract.target.kind == targetFreplace && contract.target.reference != "" {
		refPath := filepath.Join(filepath.Dir(absPath), contract.target.reference)
		inputSourceFiles = append(inputSourceFiles, refPath)
	}
	hasExportedSubprograms := false
	for index, reachable := range moduleIR.Functions {
		if index == 0 {
			continue
		}
		if fnObj := reachable.Object; fnObj != nil {
			if _, exported := directives.exports[fnObj]; exported {
				hasExportedSubprograms = true
				includeBTF = true
			}
		}
	}
	resources, mapSpecs, err := compiler.discoverMapsIR(moduleIR, packageSources, compiler.sourcePackagePath)
	if err != nil {
		return nil, err
	}
	scratchpads, err := planLargeLocalScratchpadsWithMapsIR(moduleIR, allowMaps)
	if err != nil {
		return nil, err
	}
	if err := scratchpads.addMaps(resources, mapSpecs, packageSources); err != nil {
		return nil, err
	}
	dynamicObjects, err := planDynamicObjectOwnership(moduleIR, resources, compiler.sourcePackagePath, implicitMapBTF)
	if err != nil {
		return nil, err
	}
	if dynamicObjects != nil && (dynamicObjects.hasKernelSocket || dynamicObjects.hasFileReader || dynamicObjects.hasRCU) {
		kfuncImports, err := collectPackageKfuncImports(pkg, compiler.sourcePackagePath)
		if err != nil {
			return nil, err
		}
		var refBTF *btf.Spec
		if contract.kernelBTF != nil {
			refBTF = contract.kernelBTF
		} else if contract.btfLoader != nil {
			refBTF, err = contract.btfLoader.Load()
			if err != nil {
				return nil, wrapSourceError(pkg.Fset, selected.Pos(), err)
			}
		}
		boundSymbols := make(map[string]bool, len(kfuncImports))
		for _, binding := range kfuncImports {
			boundSymbols[binding.symbol] = true
		}
		if dynamicObjects.hasKernelSocket {
			requiredKfuncs := []string{"bpf_ksock_create", "bpf_ksock_connect", "bpf_ksock_acquire", "bpf_ksock_send", "bpf_ksock_release"}
			for _, sym := range requiredKfuncs {
				if !boundSymbols[sym] {
					return nil, sourceError(pkg.Fset, selected.Pos(), fmt.Sprintf("ruraq:kfunc %s binding is missing from canonical ruraq package", sym))
				}
				if _, err := validateKfuncBTFPrototype(sym, refBTF); err != nil {
					return nil, wrapSourceError(pkg.Fset, selected.Pos(), err)
				}
			}
			layout, err := resolveKsockBTFLayout(refBTF)
			if err != nil {
				return nil, wrapSourceError(pkg.Fset, selected.Pos(), err)
			}
			dynamicObjects.ksockLayout = layout
			for _, fnPlan := range dynamicObjects.FunctionIRs {
				fnPlan.KsockLayout = layout
			}
		}
		if dynamicObjects.hasFileReader {
			requiredKfuncs := []string{"bpf_dynptr_from_file", "bpf_dynptr_file_discard"}
			for _, sym := range requiredKfuncs {
				if !boundSymbols[sym] {
					return nil, sourceError(pkg.Fset, selected.Pos(), fmt.Sprintf("ruraq:kfunc %s binding is missing from canonical ruraq package", sym))
				}
				if _, err := validateKfuncBTFPrototype(sym, refBTF); err != nil {
					return nil, wrapSourceError(pkg.Fset, selected.Pos(), err)
				}
				if op, ok := lookupKernelOperationContract(sym); ok {
					if err := validateKfuncExecutionContract(op, contract, entry); err != nil {
						return nil, wrapSourceError(pkg.Fset, selected.Pos(), err)
					}
				}
			}
			fileLayout, err := resolveFileReaderBTFLayout(refBTF)
			if err != nil {
				return nil, wrapSourceError(pkg.Fset, selected.Pos(), err)
			}
			dynamicObjects.fileLayout = fileLayout
			for _, fnPlan := range dynamicObjects.FunctionIRs {
				fnPlan.FileLayout = fileLayout
			}
		}
		if dynamicObjects.hasRCU {
			for _, sym := range []string{"bpf_rcu_read_lock", "bpf_rcu_read_unlock"} {
				if _, err := validateKfuncBTFPrototype(sym, refBTF); err != nil {
					return nil, wrapSourceError(pkg.Fset, selected.Pos(), err)
				}
			}
		}
	}
	moduleIR.Ownership = dynamicObjects
	if dynamicObjects != nil {
		// Local type-ID relocations and kfunc declarations are part of the object
		// contract, so emit BTF even when the caller did not request general BTF.
		includeBTF = true
	}
	arena, err := planArenaOwnership(moduleIR, resources, compiler.sourcePackagePath, implicitMapBTF)
	if err != nil {
		return nil, err
	}
	moduleIR.Arena = arena
	if arena != nil {
		includeBTF = true
	}
	globalData, err := planGlobalDataFromModuleIR(packageSources, moduleIR, packageModifiedGlobals, compiler.sourcePackagePath)
	if err != nil {
		return nil, err
	}
	if pruneDeadBranchesIR(moduleIR, inlineEntrySet, globalData) > 0 {
		moduleIR.Proofs = nil
		for _, fn := range moduleIR.Functions {
			if fn == nil {
				continue
			}
			for _, blk := range fn.Blocks {
				if blk == nil {
					continue
				}
				for _, inst := range blk.Instructions {
					if inst != nil {
						inst.Reads = nil
						inst.Writes = nil
					}
				}
			}
			populateIRMemoryRefs(moduleIR, fn)
		}
		regionEffects, err = ComputeEffectSummaries(moduleIR)
		if err != nil {
			return nil, err
		}
		escapeSummaries, err = ComputeEscapeSummariesIR(moduleIR)
		if err != nil {
			return nil, err
		}
	}
	globalSections := globalData.sectionsForUsedGlobals()
	async, err := compileAsyncSitesIR(moduleIR, packageSources, compiler.sourcePackagePath, kind, resources, mapSpecs)
	if err != nil {
		return nil, err
	}
	if len(async.sites) != 0 {
		if err := validateAsyncBTFABIIR(moduleIR, moduleIR.Entry, packageSources, compiler.sourcePackagePath); err != nil {
			return nil, err
		}
	}
	effectSummaries := regionEffects
	entrySlices, entryKernels := entryParameterProofsIR(moduleIR.Entry, contract.abiPlan)
	analysesIR := make(map[*FunctionIR]*functionAnalysis, len(moduleIR.Functions))
	for _, functionIR := range moduleIR.Functions {
		functionPackage := functionIR.Source
		if functionPackage == nil {
			return nil, FormatError("ruraq: source package for %s is unavailable", qualifiedFunctionWithSourcesIR(functionIR, packageSources, compiler.sourcePackagePath))
		}
		if err := validateNativeIntegerWidthsIR(functionIR, functionPackage.TypesSizes); err != nil {
			return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, wrapSourceError(functionPackage.Fset, functionIR.Pos, err))
		}
		if syntax, ok := functionIR.Syntax.(*ast.FuncDecl); ok {
			if _, ok := functionPackage.FileGoVersionForNode(syntax); !ok {
				return nil, FormatError("ruraq: Go file version for %s is unavailable", qualifiedFunctionWithSourcesIR(functionIR, packageSources, compiler.sourcePackagePath))
			}
			if err := validateSourceBodyIR(functionPackage.Fset, syntax, functionPackage.TypesInfo, functionIR); err != nil {
				return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
			}
		}
		var initSlices map[*ValueIR]dynamicSliceProofIR
		var initKernels map[*ValueIR]kernelPointerProof
		if functionIR == moduleIR.Entry {
			initSlices = entrySlices
			initKernels = entryKernels
		}
		analysis, err := newFunctionAnalysisIR(functionIR, compiler.sourcePackagePath, functionPackage.TypesSizes, functionPackage.TypesInfo, effectSummaries, initSlices, initKernels, moduleIR.InterfaceParamIR, globalData)
		if err != nil {
			return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, wrapSourceError(functionPackage.Fset, functionIR.Pos, err))
		}
		analysis.functionParameterIR = moduleIR.FunctionParameterIR
		analysesIR[functionIR] = analysis
	}
	parameterProofsConverged := false
	for pass := 0; pass < maxRangeAnalysisPasses; pass++ {
		parameterProofs := deriveSliceParameterProofsIR(moduleIR, analysesIR)
		kernelProofs := deriveKernelParameterProofsIR(moduleIR, analysesIR)
		if len(entrySlices) != 0 {
			if parameterProofs[moduleIR.Entry] == nil {
				parameterProofs[moduleIR.Entry] = make(map[*ValueIR]dynamicSliceProofIR, len(entrySlices))
			}
			maps.Copy(parameterProofs[moduleIR.Entry], entrySlices)
		}
		if len(entryKernels) != 0 {
			if kernelProofs[moduleIR.Entry] == nil {
				kernelProofs[moduleIR.Entry] = make(map[*ValueIR]kernelPointerProof, len(entryKernels))
			}
			maps.Copy(kernelProofs[moduleIR.Entry], entryKernels)
		}
		changed := false
		for _, functionIR := range moduleIR.Functions {
			analysisBefore := analysesIR[functionIR]
			if equalParameterSliceProofsIR(analysisBefore.parameterSliceProofsIR, parameterProofs[functionIR]) &&
				maps.Equal(analysisBefore.kernelParametersIR, kernelProofs[functionIR]) {
				continue
			}
			functionPackage := functionIR.Source
			analysis, err := newFunctionAnalysisIR(functionIR, compiler.sourcePackagePath, functionPackage.TypesSizes, functionPackage.TypesInfo, effectSummaries, parameterProofs[functionIR], kernelProofs[functionIR], moduleIR.InterfaceParamIR, globalData)
			if err != nil {
				return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, wrapSourceError(functionPackage.Fset, functionIR.Pos, err))
			}
			analysis.functionParameterIR = moduleIR.FunctionParameterIR
			analysesIR[functionIR] = analysis
			changed = true
		}
		if !changed {
			parameterProofsConverged = true
			break
		}
	}
	if !parameterProofsConverged {
		return nil, FormatError("ruraq: interprocedural memory proofs did not converge within %d passes", maxRangeAnalysisPasses)
	}
	deriveStringParameterBoundsIR(moduleIR, analysesIR)
	slog, err := planSlogSites(moduleIR.Functions, analysesIR, packageSources)
	if err != nil {
		return nil, err
	}
	if slog != nil {
		for function, consumed := range slog.consumed {
			analysis := analysesIR[function]
			if analysis == nil {
				return nil, FormatError("ruraq: slog analysis is missing for %s", function.RelName)
			}
			for instruction := range consumed {
				analysis.omittedRangeInstrsIR[instruction] = true
			}
		}
		if err := slog.addResources(resources, mapSpecs, packageSources); err != nil {
			return nil, err
		}
		globalSections, err = slog.mergeDataSections(globalSections)
		if err != nil {
			return nil, err
		}
		includeBTF = true
	}
	if err := globalData.addMaps(mapSpecs, resources, globalSections); err != nil {
		return nil, err
	}
	var omittedStringInstructions map[*InstructionIR]bool
	if slog != nil {
		omittedStringInstructions = make(map[*InstructionIR]bool)
		for _, instructions := range slog.stringLiteralOmissions() {
			for instruction := range instructions {
				omittedStringInstructions[instruction] = true
			}
		}
	}
	var existingRodata *objectDataSection
	var nonRodataGlobalSections []objectDataSection
	for i := range globalSections {
		if globalSections[i].Name == ".rodata" {
			sec := globalSections[i]
			existingRodata = &sec
		} else {
			nonRodataGlobalSections = append(nonRodataGlobalSections, globalSections[i])
		}
	}
	rodata := newRodataBuilder(existingRodata)
	stringLiteralSymbols, err := internStringLiteralsFromIR(moduleIR, omittedStringInstructions, rodata)
	if err != nil {
		return nil, err
	}
	localRodata, err := planLocalRodataArraysIR(moduleIR, binary.LittleEndian, rodata)
	if err != nil {
		return nil, err
	}
	if _, err := specializePacketParametersIR(moduleIR.Functions, analysesIR, compiler.sourcePackagePath); err != nil {
		return nil, err
	}
	channels, err := compileChannelsIR(moduleIR, packageSources, compiler.sourcePackagePath, kind, resources, mapSpecs, analysesIR, goMaps.persistent)
	if err != nil {
		return nil, err
	}
	if hasUserMapResources(resources) && !allowMaps {
		return nil, FormatError("ruraq: entry depends on eBPF maps; use CompileCollection")
	}
	implicitBTF := implicitMapBTF && !includeBTF && (hasUserMapResources(resources) || globalData.hasUsedGlobals())
	var dataSections []objectDataSection
	if rodataSec, hasRodata := rodataBuilderSection(rodata); hasRodata {
		if err := addObjectDataSectionMap(mapSpecs, resources, rodataSec); err != nil {
			return nil, err
		}
		dataSections = append(dataSections, rodataSec)
	}
	dataSections = append(dataSections, nonRodataGlobalSections...)
	// Kernel workqueue callbacks require BTF function records for every
	// subprogram, including the entry at instruction offset zero. Without this,
	// the callback's first function record is at a nonzero offset and the kernel
	// rejects the program before verifier analysis.
	includeFunctionBTF := len(async.sites) != 0 || hasExportedSubprograms || includeBTF || (implicitBTF && bpfFunctionMetadataCompatibleIR(moduleIR.Functions, compiler.sourcePackagePath))
	functionSetIR := functionSetIR(moduleIR)
	plannedResources, err := PlanModuleResources(moduleIR, kind, channels, async, mapSpecs, goMaps)
	if err != nil {
		return nil, err
	}
	if err := populateCallSiteIRPlans(moduleIR, plannedResources.functionPlans); err != nil {
		return nil, err
	}
	for _, functionIR := range moduleIR.Functions {
		if functionIR == nil {
			return nil, FormatError("ruraq: resource plan contains a nil function")
		}
		if err := plannedResources.RecordFunctionAnalysis(functionIR, analysesIR[functionIR]); err != nil {
			return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
		}
	}
	isDeferredOnlyEndianWrite := func(fn *FunctionIR) bool {
		if fn == nil || fn == moduleIR.Entry {
			return false
		}
		if _, _, _, _, ok := matchEndianWriteCalleeIR(fn); !ok {
			return false
		}
		sawDefer := false
		for _, edge := range moduleIR.CallEdges {
			if edge == nil || edge.Callee != fn {
				continue
			}
			if edge.Kind != CallDeferred {
				return false
			}
			sawDefer = true
		}
		return sawDefer
	}
	for _, functionIR := range moduleIR.Functions {
		if functionIR == nil {
			return nil, FormatError("ruraq: semantic plan contains a nil function")
		}
		if isDeferredOnlyEndianWrite(functionIR) {
			continue
		}
		functionPackage := functionIR.Source
		analysis := analysesIR[functionIR]
		functionPlan := plannedResources.functionPlans[functionIR]
		analysisStarted := time.Now()
		if err := validateFunctionSemanticsIR(moduleIR, functionIR, resources, compiler.sourcePackagePath, functionSetIR, functionPackage.Fset, contract, enableCORE, functionPlan.Ownership != nil, analysis, async, channels, goMaps, &functionPlan, globalData); err != nil {
			return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
		}
		logger := compiler.log(PhaseAnalyze)
		if logger.Enabled(stdcontext.Background(), logslog.LevelDebug) {
			logger.Debug("pass done", "pass", "semantic", "entry", entry, "duration_ms", time.Since(analysisStarted).Milliseconds())
		}
	}
	if globalData.hasUsedGlobals() && !allowMaps {
		global := firstUsedAnyGlobalIR(globalData.usedIR, compiler.sourcePackagePath)
		if global != nil {
			object := global.Object
			if object != nil {
				if source := packageSources[object.Pkg()]; source != nil && source.Fset != nil {
					return nil, sourceError(source.Fset, global.Pos, fmt.Sprintf("ordinary package variable %s; use CompileCollection or CompileObject", object.Name()))
				}
			}
		}
		return nil, FormatError("ruraq: entry depends on ordinary Go package globals; use CompileCollection or CompileObject")
	}
	var instructions asm.Instructions
	var allCoreRelocations []coreRelocation
	var measuredBackendMetrics []backendMetrics
	var btfSources map[string]btfSourceLocation
	if includeBTF || implicitBTF {
		btfSources = make(map[string]btfSourceLocation, len(moduleIR.Functions))
	}
	functionIRSymbols := make(map[*FunctionIR]string, len(moduleIR.Functions))
	orderedFunctionSymbols := make([]string, 0, len(moduleIR.Functions)+len(async.sites))
	for index, functionIR := range moduleIR.Functions {
		if functionIR == nil {
			return nil, FormatError("ruraq: code generation function is nil")
		}
		if isDeferredOnlyEndianWrite(functionIR) {
			continue
		}
		symbol := fmt.Sprintf("ruraq_func_%d_%s", index, functionIR.Name)
		functionIRSymbols[functionIR] = symbol
		orderedFunctionSymbols = append(orderedFunctionSymbols, symbol)
	}
	for index, functionIR := range moduleIR.Functions {
		if isDeferredOnlyEndianWrite(functionIR) {
			if err := plannedResources.RecordFunctionUsage(functionIR, 0, 0); err != nil {
				return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
			}
			continue
		}
		symbol := functionIRSymbols[functionIR]
		functionPackage := functionIR.Source
		if functionPackage == nil {
			return nil, FormatError("ruraq: source package for %s is unavailable", qualifiedFunctionWithSourcesIR(functionIR, packageSources, compiler.sourcePackagePath))
		}
		regallocStarted := time.Now()
		backend, err := newBackend(BackendConfig{
			Function:       functionIR,
			Fset:           functionPackage.Fset,
			Sizes:          functionPackage.TypesSizes,
			PackagePath:    compiler.sourcePackagePath,
			FunctionSym:    symbol,
			Entry:          index == 0,
			Contract:       contract,
			CoreEnabled:    enableCORE,
			CallSymbols:    functionIRSymbols,
			FunctionPlans:  plannedResources.functionPlans,
			MapResources:   resources,
			StringLiterals: stringLiteralSymbols,
			LocalRodata:    localRodata,
			Analysis:       analysesIR[functionIR],
			CollectMetrics: collectMetrics,
			Async:          async,
			Channels:       channels,
			GoMaps:         goMaps,
			Scratchpads:    scratchpads,
			Slog:           slog,
		})
		if err != nil {
			return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
		}
		regallocLogger := compiler.log(PhaseRegalloc)
		if regallocLogger.Enabled(stdcontext.Background(), logslog.LevelDebug) {
			regallocLogger.Debug("registers allocated", "func", functionIR.Name, "stack_bytes", backend.frame.bytes(), "spills", len(backend.scalarSpillColorsIR), "duration_ms", time.Since(regallocStarted).Milliseconds())
		}
		backend.irFunction = functionIR
		backend.globals = globalData
		lowerStarted := time.Now()
		functionInstructions, err := backend.lower()
		if err != nil {
			return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
		}
		lowerLogger := compiler.log(PhaseLower)
		if lowerLogger.Enabled(stdcontext.Background(), logslog.LevelDebug) {
			lowerLogger.Debug("function lowered", "func", functionIR.Name, "insns", len(functionInstructions), "maps", len(resources), "duration_ms", time.Since(lowerStarted).Milliseconds())
		}
		functionPlan := plannedResources.functionPlans[functionIR]
		functionPlan.RequiredCapabilities = RequirementsForProgram(&ebpf.ProgramSpec{Instructions: functionInstructions}, nil)
		plannedResources.functionPlans[functionIR] = functionPlan
		if collectMetrics {
			backend.metrics.function = symbol
			backend.metrics.instructionCount = len(functionInstructions)
			backend.metrics.instructionSlots = int(functionInstructions.Size() / 8)
			backend.metrics.stackBytes = backend.frame.bytes()
			backend.metrics.maxStackBytes = backend.frame.bytes()
			backend.metrics.ssaStackValues = len(backend.slotsIR) + len(backend.aggregatesIR)
			measuredBackendMetrics = append(measuredBackendMetrics, backend.metrics)
		}
		if err := plannedResources.RecordFunctionUsage(functionIR, backend.frame.bytes(), len(functionInstructions)); err != nil {
			return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
		}
		if includeBTF || implicitBTF {
			if functionIR == nil {
				return nil, FormatError("ruraq: BTF source function is missing from compiler IR")
			}
			source, err := sourceLocationForBTF(functionIR, functionPackage.Fset)
			if err != nil {
				return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
			}
			btfSources[symbol] = source
		}
		if includeFunctionBTF {
			if functionIR == nil {
				return nil, FormatError("ruraq: BTF function is missing from compiler IR")
			}
			var abi *CallLayout
			if index != 0 {
				functionPlan, ok := plannedResources.functionPlans[functionIR]
				if !ok || !functionPlan.HasABI {
					return nil, sourceError(functionPackage.Fset, functionIR.Pos, "subprogram ABI is missing from the pre-codegen resource plan")
				}
				plannedABI := functionPlan.ABI
				abi = &plannedABI
			}
			metadata, err := functionBTFMetadataWithLayout(functionIR, compiler.sourcePackagePath, functionPackage.TypesSizes, index == 0, abi)
			if err != nil {
				return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
			}
			// SSA names for closures and methods are not always valid BTF
			// identifiers (for example, "Entry$1"). BTF function names are
			// metadata only here, so use a stable compiler-owned identifier.
			metadata.Name = fmt.Sprintf("ruraq_func_%d", index)
			if index != 0 {
				var exp exportBinding
				var isExported bool
				if functionIR.Object != nil {
					exp, isExported = directives.exports[functionIR.Object]
				}
				if isExported {
					if abi != nil && abi.Kind != RegABI {
						return nil, sourceError(functionPackage.Fset, exp.pos, fmt.Sprintf("ruraq:export %q requires scalar register ABI (cannot export FrameABI subprogram)", exp.symbol))
					}
					if !bpfFunctionMetadataCompatibleIR([]*FunctionIR{functionIR}, compiler.sourcePackagePath) {
						return nil, sourceError(functionPackage.Fset, exp.pos, fmt.Sprintf("ruraq:export %q has an unsupported external BPF signature", exp.symbol))
					}
					metadata.Name = exp.symbol
					metadata.Linkage = btf.GlobalFunc
				} else {
					// Reachable Go helpers are local to this BPF entry. Mark them
					// static so async callbacks can call void-returning helpers on
					// kernels that restrict global BPF function calls to scalar
					// results.
					metadata.Linkage = btf.StaticFunc
				}
			}
			if len(async.sites) != 0 && (abi == nil || abi.Kind == RegABI) {
				proto, ok := metadata.Type.(*btf.FuncProto)
				if !ok {
					return nil, FormatError("ruraq: generated BTF for %s has no function prototype", qualifiedFunctionWithSourcesIR(functionIR, packageSources, compiler.sourcePackagePath))
				}
				for captureIndex, freeVarID := range functionIR.FreeVars {
					freevar := functionIR.Value(freeVarID)
					if freevar == nil {
						return nil, FormatError("ruraq: asynchronous closure capture is missing from compiler IR")
					}
					typ, err := btfTypeForGo(freevar.Type, compiler.sourcePackagePath, functionPackage.TypesSizes)
					if err != nil {
						return nil, wrapSourceError(functionPackage.Fset, freevar.Pos, WrapError("asynchronous closure BTF capture", err))
					}
					proto.Params = append(proto.Params, btf.FuncParam{Name: fmt.Sprintf("__ruraq_capture_%d", captureIndex), Type: typ})
				}
				if index != 0 && async.failureFunctionsIR[functionIR] {
					proto.Params = append(proto.Params, btf.FuncParam{
						Name: "__ruraq_async_failure",
						Type: &btf.Pointer{Target: &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}},
					})
				}
			}
			if len(functionInstructions) == 0 {
				return nil, sourceError(functionPackage.Fset, functionIR.Pos, "function has no instructions for BTF metadata")
			}
			functionInstructions[0] = btf.WithFuncMetadata(functionInstructions[0], metadata)
		}
		instructions = append(instructions, functionInstructions...)
		allCoreRelocations = append(allCoreRelocations, backend.coreRelocations...)
		if len(instructions) > maxProgramInstructions {
			return nil, sourceError(functionPackage.Fset, functionIR.Pos, fmt.Sprintf("generated program exceeds %d instructions", maxProgramInstructions))
		}
	}
	for _, site := range async.sites {
		callback, err := lowerAsyncCallback(site, functionIRSymbols[site.targetIR])
		if err != nil {
			pkg := site.parentIR.Source
			return nil, wrapSourceError(pkg.Fset, site.position(), err)
		}
		callback[0] = btf.WithFuncMetadata(callback[0], asyncCallbackMetadata(site))
		instructions = append(instructions, callback...)
		orderedFunctionSymbols = append(orderedFunctionSymbols, site.callbackSymbol)
		if includeBTF || implicitBTF {
			pkg := site.parentIR.Source
			functionIR := site.parentIR
			if functionIR == nil {
				return nil, FormatError("ruraq: async callback source is missing from compiler IR")
			}
			source, err := sourceLocationForBTF(functionIR, pkg.Fset)
			if err != nil {
				return nil, wrapSourceError(pkg.Fset, site.position(), err)
			}
			btfSources[site.callbackSymbol] = source
		}
	}
	if err := plannedResources.VerifyEmitted(len(instructions)); err != nil {
		return nil, err
	}
	if err := validateInstructionEncoding(instructions, kind); err != nil {
		return nil, WrapError("ruraq: generated instruction stream is invalid", err)
	}
	if err := validateKernelProjectionTypes(allCoreRelocations, contract.kernelBTF); err != nil {
		return nil, err
	}
	program := &ebpf.ProgramSpec{
		Name:         entry,
		Type:         kind,
		Flags:        contract.flags,
		Instructions: instructions,
	}
	if contract.kind == ebpf.RawTracepoint || contract.kind == ebpf.RawTracepointWritable {
		program.SectionName = contract.section
		program.AttachTo = contract.attachTo
	}
	return &compileResult{
		contract:        contract,
		program:         program,
		maps:            mapSpecs,
		mapResources:    resources,
		dataSections:    dataSections,
		functionSymbols: orderedFunctionSymbols,
		backendMetrics:  measuredBackendMetrics,
		includeBTF:      includeBTF || implicitBTF,
		coreRelocations: allCoreRelocations,
		btfTypes:        compileBTFTypes(dynamicObjects, arena, async, channels),
		btfSources:      btfSources,
		async:           async,
		moduleIR:        moduleIR,
		effectSummaries: regionEffects,
		escapeSummaries: escapeSummaries,
		resourcePlan:    plannedResources,
		globals:         globalData,
		sourceFiles:     inputSourceFiles,
		slogSites:       slog.sites(),
	}, nil
}

func inferXDPFragmentContract(contract *programContract, module *ModuleIR, fset *token.FileSet, pos token.Pos) error {
	if contract == nil || contract.context != "XDP" {
		return nil
	}
	usesFragments := false
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Call == nil {
					continue
				}
				if xdpFragmentReaderIR(instruction.Call.StaticCallee) || xdpFragmentReaderExternal(instruction.Call.StaticExt) {
					usesFragments = true
					break
				}
			}
			if usesFragments {
				break
			}
		}
		if usesFragments {
			break
		}
	}
	if !usesFragments {
		return nil
	}

	var target contractID
	switch contract.id {
	case contractXDP:
		target = contractXDPFrags
	case contractXDPDevMap:
		target = contractXDPFragsDevMap
	case contractXDPCPUMap:
		target = contractXDPFragsCPUMap
	case contractXDPFrags, contractXDPFragsDevMap, contractXDPFragsCPUMap:
		return nil
	default:
		return nil
	}
	if contract.explicitUserSection && (contract.section == "xdp" || contract.section == "xdp/devmap" || contract.section == "xdp/cpumap") {
		return wrapSourceError(fset, pos, FormatError("explicit //ruraq:section %s conflicts with nonlinear Packet() access; remove the directive or use the matching xdp.frags section", contract.section))
	}
	resolved, ok := contractByID(target)
	if !ok {
		return FormatError("ruraq: XDP fragment contract is not registered")
	}
	resolved.explicitUserSection = contract.explicitUserSection
	*contract = resolved
	return nil
}

func xdpFragmentReaderIR(function *FunctionIR) bool {
	if function == nil || function.Object == nil {
		return false
	}
	return xdpFragmentReaderSignature(function.Name, function.PkgPath, function.Signature, function.Object)
}

func xdpFragmentReaderExternal(function *ExternalFunc) bool {
	if function == nil {
		return false
	}
	return xdpFragmentReaderSignature(function.Name, function.PkgPath, function.Signature, function.Object)
}

func xdpFragmentReaderSignature(name, packagePath string, signature *types.Signature, object *types.Func) bool {
	if name != "Packet" || signature == nil || signature.Recv() == nil || signature.Results().Len() != 1 || !isIOReaderAtType(signature.Results().At(0).Type()) || !isContextType(signature.Recv().Type(), packagePath, "XDP") {
		return false
	}
	if object == nil || object.Pkg() == nil {
		return false
	}
	return object.Pkg().Scope().Lookup("fragmentReader") != nil
}

// PackageObject is an ELF object compiled from one or more supported package entries.
type PackageObject struct {
	PackagePath  string
	PackageName  string
	PackageDir   string
	IsMainModule bool
	SourceFiles  []string
	Entry        string
	ProgramType  ebpf.ProgramType
	Programs     []PackageObjectProgram
	Object       []byte
}

// PackageObjectProgram describes one independently loadable program in a package ELF.
type PackageObjectProgram struct {
	Entry       string
	ProgramType ebpf.ProgramType
}

func validTracepointSection(section string) bool {
	if section == "tracepoint" {
		return true
	}
	parts := strings.Split(section, "/")
	return len(parts) == 3 && parts[0] == "tracepoint" && parts[1] != "" && parts[2] != ""
}

var extraStandardELFSections = map[string]bool{
	"tc":          true,
	"cgroup/sock": true,
	"iter/task":   true,
	"iter.s/task": true,
	"raw_tp":      true,
}

var extraStandardELFPrefixes = []string{
	"raw_tp.w/",
	"struct_ops/",
	"struct_ops.s/",
}

func (c programContract) matchesSection(section string) bool {
	if c.section == "" {
		return false
	}
	if !c.sectionTarget {
		return section == c.section
	}
	return matchSectionPrefix(c.section, section)
}

func matchSectionPrefix(prefix, section string) bool {
	if !strings.HasSuffix(prefix, "/") {
		prefix += "/"
	}
	if !strings.HasPrefix(section, prefix) {
		return false
	}
	target := strings.TrimPrefix(section, prefix)
	if target == "" {
		return false
	}
	switch prefix {
	case "uprobe/", "uretprobe/", "usdt/", "uprobe.multi/", "uretprobe.multi/":
		return true
	default:
		return !strings.ContainsRune(target, '/')
	}
}

func isStandardELFSection(section string) bool {
	if section == "" || strings.TrimSpace(section) != section || strings.ContainsAny(section, "\x00\r\n") {
		return false
	}
	if validTracepointSection(section) || extraStandardELFSections[section] {
		return true
	}
	for _, prefix := range extraStandardELFPrefixes {
		if matchSectionPrefix(prefix, section) {
			return true
		}
	}
	for _, c := range programContracts() {
		if c.matchesSection(section) {
			return true
		}
	}
	return false
}

const rawSysEnterTarget = "sys_enter"

type contractID uint16

const (
	contractNone contractID = iota
	contractTracepoint
	contractPerfEvent
	contractKprobe
	contractKretprobe
	contractKsyscall
	contractKretsyscall
	contractUprobe
	contractUretprobe
	contractUSDT
	contractKprobeMulti
	contractKretprobeMulti
	contractUprobeMulti
	contractUretprobeMulti
	contractRawTracepoint
	contractRawSysEnter
	contractRawSysExit
	contractRawTracepointWritable
	contractRawTestFinish
	contractXDP
	contractXDPFrags
	contractXDPDevMap
	contractXDPCPUMap
	contractXDPFragsDevMap
	contractXDPFragsCPUMap
	contractTC
	contractTCAction
	contractTCXIngress
	contractTCXEgress
	contractNetkitPrimary
	contractNetkitPeer
	contractSocketFilter
	contractCgroupSKBIngress
	contractCgroupSKBEgress
	contractLWTIn
	contractLWTOut
	contractLWTXmit
	contractLWTSeg6Local
	contractCgroupDevice
	contractCgroupSysctl
	contractCgroupSockCreate
	contractCgroupSockRelease
	contractCgroupPostBind4
	contractCgroupPostBind6
	contractCgroupBind4
	contractCgroupBind6
	contractCgroupConnect4
	contractCgroupConnect6
	contractCgroupGetPeerName4
	contractCgroupGetPeerName6
	contractCgroupGetSockName4
	contractCgroupGetSockName6
	contractCgroupSendMsg4
	contractCgroupSendMsg6
	contractCgroupRecvMsg4
	contractCgroupRecvMsg6
	contractCgroupConnectUnix
	contractCgroupSendMsgUnix
	contractCgroupRecvMsgUnix
	contractCgroupGetPeerNameUnix
	contractCgroupGetSockNameUnix
	contractCgroupGetSockOpt
	contractCgroupSetSockOpt
	contractSockOps
	contractSkLookup
	contractSkReuseport
	contractSkReuseportMigrate
	contractSkSKBParser
	contractSkSKBVerdict
	contractSkSKB
	contractSkMsg
	contractFlowDissector
	contractLIRCMode2
	contractSyscall
	contractNetfilter
	contractFentry
	contractFexit
	contractSleepableFentry
	contractSleepableFexit
	contractFmodret
	contractSleepableFmodret
	contractLSM
	contractSleepableLSM
	contractCgroupLSM
	contractBTFTracepoint
	contractIter
	contractSleepableIter
	contractFreplace
	contractStructOps
	contractSleepableStructOps
)

type contextClass uint8

const (
	contextNone contextClass = iota
	contextXDP
	contextSKB
	contextCgroupDevice
	contextSysctl
	contextCgroupSock
	contextSockAddr
	contextSockopt
	contextSockOps
	contextSkLookup
	contextReusePort
	contextSkMsg
	contextFlowDissector
	contextLIRCMode2
	contextSyscall
	contextNetfilter
	contextTracepoint
	contextPerfEvent
	contextRawTracepoint
	contextRawTracepointWritable
	contextKprobe
	contextKretprobe
	contextUprobe
	contextUretprobe
	contextTracing
	contextTaskIter
)

type returnPolicy uint8

const (
	returnAny returnPolicy = iota
	returnZero
	returnTCX
	returnNetkit
	returnSocketFilter
	returnCgroupAllowDeny
	returnCgroupEgress
	returnCgroupBind
	returnStreamParser
	returnSocketVerdict
	returnFlowDissector
	returnLSMMac
	returnLSMCgroup
	returnFmodret
	returnIter
)

type externalABIKind uint8

const (
	externalABIContext externalABIKind = iota
	externalABITrampoline
	externalABIDirectRegister
	externalABIStructOps
)

type targetKind uint8

const (
	targetNone targetKind = iota
	targetBTFFunc
	targetLSMHook
	targetBTFTracepoint
	targetTracepoint
	targetRawTracepoint
	targetKprobe
	targetSyscall
	targetUprobe
	targetUSDT
	targetMultiProbe
	targetIter
	targetFreplace
	targetStructOps
)

type targetIdentity struct {
	kind         targetKind
	name         string
	category     string
	reference    string
	table        string
	member       string
	runtimeBound bool
}

type parameterRole uint8

const (
	paramRoleContext parameterRole = iota
	paramRoleArgument
	paramRoleTargetResult
	paramRolePriorVerdict
	paramRoleVariadic
)

type externalLocation uint8

const (
	locationContextR1 externalLocation = iota
	locationDirectRegister
	locationTrampolineSlot
)

type entryParameter struct {
	sourceIndex   int
	slotIndex     int
	role          parameterRole
	location      externalLocation
	typ           types.Type
	basicKind     types.BasicKind
	reference     btf.Type
	variadicCount int
	kernelPointer string // e.g. "Task" for *ruraq.Task
	projection    *kernelProjection
	nullable      bool
}

type returnPlan struct {
	voidObserver bool
	kind         types.BasicKind
}

type entryABIPlan struct {
	external      externalABIKind
	params        []entryParameter
	result        returnPlan
	hasContext    bool
	priorVerdict  int // sourceIndex of priorVerdict param, or -1
	variadicIndex int // sourceIndex of variadic param, or -1
	slotCount     int
	slotKinds     []types.BasicKind
}

type programContract struct {
	id                  contractID
	kind                ebpf.ProgramType
	name                string
	context             string
	contextClass        contextClass
	result              types.BasicKind
	returns             returnPolicy
	abi                 externalABIKind
	target              targetIdentity
	bindingMode         string // "closed", "static", "runtime"
	section             string
	attachTo            string
	attachType          ebpf.AttachType
	hasAttachType       bool
	flags               uint32
	entryLabel          string
	opaqueContext       bool
	preserveContext     bool
	explicitSection     bool
	explicitUserSection bool
	sectionTarget       bool
	trampoline          bool
	allowVoidReturn     bool
	structOps           *btf.Struct
	kernelBTF           *btf.Spec
	btfLoader           *kernelBTFLoader
	btfProto            *btf.FuncProto
	entryABI            []types.BasicKind
	abiPlan             *entryABIPlan
	rawScalar           string
	rawSlot             uint8
	contextBTF          string
	contextFields       []contextFieldRead
}

func (contract programContract) isSleepable() bool {
	return contract.flags&bpfFlagSleepable != 0
}

func (contract programContract) contractName() string {
	if contract.section != "" {
		if base, _, ok := strings.Cut(contract.section, "/"); ok && contract.sectionTarget {
			return base
		}
		return contract.section
	}
	return contract.name
}

// ProgramContracts returns the active entry contract table as JSON-ready
// values for documentation generation. Each value is projected from the same
// contract used by semantic validation and code generation.
func ProgramContracts() []map[string]any {
	contracts := programContracts()
	result := make([]map[string]any, 0, len(contracts))
	for _, contract := range contracts {
		returnKind := "any"
		switch contract.returns {
		case returnZero:
			returnKind = "zero"
		case returnTCX:
			returnKind = "tcx"
		case returnNetkit:
			returnKind = "netkit"
		case returnSocketFilter:
			returnKind = "socket-filter-length"
		case returnCgroupAllowDeny:
			returnKind = "cgroup-allow-deny"
		case returnCgroupEgress:
			returnKind = "cgroup-egress"
		case returnCgroupBind:
			returnKind = "cgroup-bind"
		case returnStreamParser:
			returnKind = "stream-parser"
		case returnSocketVerdict:
			returnKind = "socket-verdict"
		case returnFlowDissector:
			returnKind = "flow-dissector"
		case returnLSMMac:
			returnKind = "lsm-mac"
		case returnLSMCgroup:
			returnKind = "lsm-cgroup"
		case returnFmodret:
			returnKind = "fmod-ret"
		case returnIter:
			returnKind = "iterator"
		}
		entry := map[string]any{
			"name":        contract.contractName(),
			"programType": contract.kind.String(),
			"context":     contract.context,
			"section":     contract.section,
			"attachTo":    contract.attachTo,
			"attachType":  contract.attachType.String(),
			"return":      returnKind,
			"binding":     contract.bindingMode,
			"sleepable":   contract.isSleepable(),
		}
		result = append(result, entry)
	}
	return result
}

func programContracts() []programContract {
	ptRegsIP := []contextFieldRead{{method: "InstructionPointer", member: "ip", size: asm.DWord}}
	ptRegsRet := []contextFieldRead{
		{method: "InstructionPointer", member: "ip", size: asm.DWord},
		{method: "ReturnValue", member: "ax", size: asm.DWord},
	}
	return []programContract{
		{
			id:              contractTracepoint,
			kind:            ebpf.TracePoint,
			name:            "tracepoint",
			context:         "Tracepoint",
			contextClass:    contextTracepoint,
			result:          types.Int32,
			returns:         returnAny,
			bindingMode:     "runtime",
			section:         "tracepoint",
			opaqueContext:   true,
			preserveContext: true,
		},
		{
			id:              contractPerfEvent,
			kind:            ebpf.PerfEvent,
			name:            "perf_event",
			context:         "PerfEvent",
			contextClass:    contextPerfEvent,
			result:          types.Int32,
			returns:         returnAny,
			bindingMode:     "closed",
			section:         "perf_event",
			opaqueContext:   true,
			preserveContext: true,
			contextBTF:      "bpf_perf_event_data",
			contextFields:   []contextFieldRead{{method: "SamplePeriod", member: "sample_period", size: asm.DWord}},
		},
		{
			id:              contractKprobe,
			kind:            ebpf.Kprobe,
			name:            "kprobe",
			context:         "Probe",
			contextClass:    contextKprobe,
			result:          types.Int32,
			returns:         returnAny,
			bindingMode:     "static",
			section:         "kprobe",
			sectionTarget:   true,
			opaqueContext:   true,
			preserveContext: true,
			target:          targetIdentity{kind: targetKprobe, runtimeBound: true},
			contextBTF:      "bpf_user_pt_regs_t",
			contextFields:   ptRegsIP,
		},
		{
			id:              contractKretprobe,
			kind:            ebpf.Kprobe,
			name:            "kretprobe",
			context:         "RetProbe",
			contextClass:    contextKretprobe,
			result:          types.Int32,
			returns:         returnAny,
			bindingMode:     "static",
			section:         "kretprobe",
			sectionTarget:   true,
			opaqueContext:   true,
			preserveContext: true,
			contextBTF:      "bpf_user_pt_regs_t",
			contextFields:   ptRegsRet,
			target:          targetIdentity{kind: targetKprobe, runtimeBound: true},
		},
		{
			id:              contractUprobe,
			kind:            ebpf.Kprobe,
			name:            "uprobe",
			context:         "Probe",
			contextClass:    contextUprobe,
			result:          types.Int32,
			returns:         returnAny,
			bindingMode:     "static",
			section:         "uprobe",
			sectionTarget:   true,
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
			contextBTF:      "bpf_user_pt_regs_t",
			contextFields:   ptRegsIP,
		},
		{
			id:              contractUretprobe,
			kind:            ebpf.Kprobe,
			name:            "uretprobe",
			context:         "RetProbe",
			contextClass:    contextUretprobe,
			result:          types.Int32,
			returns:         returnAny,
			bindingMode:     "static",
			section:         "uretprobe",
			sectionTarget:   true,
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
			contextBTF:      "bpf_user_pt_regs_t",
			contextFields:   ptRegsRet,
		},
		{
			id:              contractRawSysEnter,
			kind:            ebpf.RawTracepoint,
			name:            "raw_tracepoint",
			context:         "RawTracepoint",
			contextClass:    contextRawTracepoint,
			result:          types.Int32,
			returns:         returnAny,
			bindingMode:     "closed",
			section:         "raw_tp/" + rawSysEnterTarget,
			attachTo:        rawSysEnterTarget,
			rawScalar:       "SyscallNumber",
			rawSlot:         1,
			entryLabel:      "raw tracepoint",
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id: contractRawSysExit, kind: ebpf.RawTracepoint, name: "raw_tracepoint", context: "RawTracepoint",
			contextClass: contextRawTracepoint, result: types.Int32, returns: returnAny, bindingMode: "closed",
			section: "raw_tp/sys_exit", attachTo: "sys_exit",
			rawScalar: "SyscallResult", rawSlot: 1, entryLabel: "raw tracepoint",
			opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractRawTracepoint, kind: ebpf.RawTracepoint, name: "raw_tracepoint", context: "RawTracepoint",
			contextClass: contextRawTracepoint, result: types.Int32, returns: returnAny, bindingMode: "runtime",
			section: "raw_tp", entryLabel: "raw tracepoint", opaqueContext: true, preserveContext: true,
			target: targetIdentity{kind: targetRawTracepoint, runtimeBound: true},
		},
		{
			id: contractRawTestFinish, kind: ebpf.RawTracepointWritable, name: "raw_tracepoint_writable", context: "RawTracepoint",
			contextClass: contextRawTracepointWritable, result: types.Int32, returns: returnAny, bindingMode: "closed",
			section: "raw_tp.w/bpf_test_finish", attachTo: "bpf_test_finish",
			rawScalar: "SetStatus", rawSlot: 0, entryLabel: "writable raw tracepoint",
			opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id:              contractXDP,
			kind:            ebpf.XDP,
			name:            "xdp",
			context:         "XDP",
			contextClass:    contextXDP,
			result:          types.Uint32,
			returns:         returnAny,
			bindingMode:     "closed",
			section:         "xdp",
			attachType:      ebpf.AttachXDP,
			hasAttachType:   true,
			entryLabel:      "XDP",
			opaqueContext:   true,
			preserveContext: true,
		},
		{
			id:              contractXDPFrags,
			kind:            ebpf.XDP,
			name:            "xdp",
			context:         "XDP",
			contextClass:    contextXDP,
			result:          types.Uint32,
			returns:         returnAny,
			bindingMode:     "closed",
			section:         "xdp.frags",
			attachType:      ebpf.AttachXDP,
			hasAttachType:   true,
			flags:           bpfFlagXDPHasFrags,
			entryLabel:      "XDP frags",
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id:              contractXDPDevMap,
			kind:            ebpf.XDP,
			name:            "xdp",
			context:         "XDP",
			contextClass:    contextXDP,
			result:          types.Uint32,
			returns:         returnAny,
			bindingMode:     "closed",
			section:         "xdp/devmap",
			attachType:      ebpf.AttachXDPDevMap,
			hasAttachType:   true,
			entryLabel:      "XDP devmap",
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id:              contractXDPCPUMap,
			kind:            ebpf.XDP,
			name:            "xdp",
			context:         "XDP",
			contextClass:    contextXDP,
			result:          types.Uint32,
			returns:         returnAny,
			bindingMode:     "closed",
			section:         "xdp/cpumap",
			attachType:      ebpf.AttachXDPCPUMap,
			hasAttachType:   true,
			entryLabel:      "XDP cpumap",
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id:              contractXDPFragsDevMap,
			kind:            ebpf.XDP,
			name:            "xdp",
			context:         "XDP",
			contextClass:    contextXDP,
			result:          types.Uint32,
			returns:         returnAny,
			bindingMode:     "closed",
			section:         "xdp.frags/devmap",
			attachType:      ebpf.AttachXDPDevMap,
			hasAttachType:   true,
			flags:           bpfFlagXDPHasFrags,
			entryLabel:      "XDP frags devmap",
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id:              contractXDPFragsCPUMap,
			kind:            ebpf.XDP,
			name:            "xdp",
			context:         "XDP",
			contextClass:    contextXDP,
			result:          types.Uint32,
			returns:         returnAny,
			bindingMode:     "closed",
			section:         "xdp.frags/cpumap",
			attachType:      ebpf.AttachXDPCPUMap,
			hasAttachType:   true,
			flags:           bpfFlagXDPHasFrags,
			entryLabel:      "XDP frags cpumap",
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id:              contractTCAction,
			kind:            ebpf.SchedACT,
			name:            "action",
			context:         "TC",
			contextClass:    contextSKB,
			result:          types.Int32,
			returns:         returnAny,
			bindingMode:     "closed",
			section:         "action",
			entryLabel:      "TC action",
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id:              contractTCXIngress,
			kind:            ebpf.SchedCLS,
			name:            "tc",
			context:         "TC",
			contextClass:    contextSKB,
			result:          types.Int32,
			returns:         returnTCX,
			bindingMode:     "closed",
			section:         "tcx/ingress",
			attachType:      ebpf.AttachTCXIngress,
			hasAttachType:   true,
			entryLabel:      "TCX ingress",
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id:              contractTCXEgress,
			kind:            ebpf.SchedCLS,
			name:            "tc",
			context:         "TC",
			contextClass:    contextSKB,
			result:          types.Int32,
			returns:         returnTCX,
			bindingMode:     "closed",
			section:         "tcx/egress",
			attachType:      ebpf.AttachTCXEgress,
			hasAttachType:   true,
			entryLabel:      "TCX egress",
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id:              contractNetkitPrimary,
			kind:            ebpf.SchedCLS,
			name:            "tc",
			context:         "TC",
			contextClass:    contextSKB,
			result:          types.Int32,
			returns:         returnNetkit,
			bindingMode:     "closed",
			section:         "netkit/primary",
			attachType:      ebpf.AttachNetkitPrimary,
			hasAttachType:   true,
			entryLabel:      "netkit primary",
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id:              contractNetkitPeer,
			kind:            ebpf.SchedCLS,
			name:            "tc",
			context:         "TC",
			contextClass:    contextSKB,
			result:          types.Int32,
			returns:         returnNetkit,
			bindingMode:     "closed",
			section:         "netkit/peer",
			attachType:      ebpf.AttachNetkitPeer,
			hasAttachType:   true,
			entryLabel:      "netkit peer",
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id:              contractSocketFilter,
			kind:            ebpf.SocketFilter,
			name:            "socket",
			context:         "SocketFilter",
			contextClass:    contextSKB,
			result:          types.Int32,
			returns:         returnSocketFilter,
			bindingMode:     "closed",
			section:         "socket",
			opaqueContext:   true,
			preserveContext: true,
		},
		{
			id:              contractCgroupSKBIngress,
			kind:            ebpf.CGroupSKB,
			name:            "cgroup_skb",
			context:         "CgroupSKB",
			contextClass:    contextSKB,
			result:          types.Int32,
			returns:         returnCgroupAllowDeny,
			bindingMode:     "closed",
			section:         "cgroup_skb/ingress",
			attachType:      ebpf.AttachCGroupInetIngress,
			hasAttachType:   true,
			opaqueContext:   true,
			preserveContext: true,
		},
		{
			id:              contractCgroupSKBEgress,
			kind:            ebpf.CGroupSKB,
			name:            "cgroup_skb",
			context:         "CgroupSKB",
			contextClass:    contextSKB,
			result:          types.Int32,
			returns:         returnCgroupEgress,
			bindingMode:     "closed",
			section:         "cgroup_skb/egress",
			attachType:      ebpf.AttachCGroupInetEgress,
			hasAttachType:   true,
			opaqueContext:   true,
			preserveContext: true,
			explicitSection: true,
		},
		{
			id:              contractTC,
			kind:            ebpf.SchedCLS,
			name:            "tc",
			context:         "TC",
			contextClass:    contextSKB,
			result:          types.Int32,
			returns:         returnAny,
			bindingMode:     "closed",
			section:         "classifier",
			entryLabel:      "TC",
			opaqueContext:   true,
			preserveContext: true,
		},
		{
			id: contractLWTIn, kind: ebpf.LWTIn, name: "lwt_in", context: "LWT",
			contextClass: contextSKB, result: types.Int32, returns: returnAny, bindingMode: "closed",
			section:       "lwt_in",
			opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractLWTOut, kind: ebpf.LWTOut, name: "lwt_out", context: "LWT",
			contextClass: contextSKB, result: types.Int32, returns: returnAny, bindingMode: "closed",
			section:       "lwt_out",
			opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractLWTXmit, kind: ebpf.LWTXmit, name: "lwt_xmit", context: "LWT",
			contextClass: contextSKB, result: types.Int32, returns: returnAny, bindingMode: "closed",
			section:       "lwt_xmit",
			opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractLWTSeg6Local, kind: ebpf.LWTSeg6Local, name: "lwt_seg6local", context: "LWT",
			contextClass: contextSKB, result: types.Int32, returns: returnAny, bindingMode: "closed",
			section:       "lwt_seg6local",
			opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupDevice, kind: ebpf.CGroupDevice, name: "cgroup_device", context: "CgroupDevice",
			contextClass: contextCgroupDevice, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/dev", attachType: ebpf.AttachCGroupDevice,
			hasAttachType: true, opaqueContext: true, preserveContext: true,
		},
		{
			id: contractCgroupSysctl, kind: ebpf.CGroupSysctl, name: "cgroup_sysctl", context: "Sysctl",
			contextClass: contextSysctl, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/sysctl", attachType: ebpf.AttachCGroupSysctl,
			hasAttachType: true, opaqueContext: true, preserveContext: true,
		},
		{
			id: contractCgroupSockCreate, kind: ebpf.CGroupSock, name: "cgroup_sock", context: "Sock",
			contextClass: contextCgroupSock, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/sock_create", attachType: ebpf.AttachCGroupInetSockCreate,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupSockRelease, kind: ebpf.CGroupSock, name: "cgroup_sock", context: "Sock",
			contextClass: contextCgroupSock, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/sock_release", attachType: ebpf.AttachCgroupInetSockRelease,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupPostBind4, kind: ebpf.CGroupSock, name: "cgroup_sock", context: "Sock",
			contextClass: contextCgroupSock, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/post_bind4", attachType: ebpf.AttachCGroupInet4PostBind,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupPostBind6, kind: ebpf.CGroupSock, name: "cgroup_sock", context: "Sock",
			contextClass: contextCgroupSock, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/post_bind6", attachType: ebpf.AttachCGroupInet6PostBind,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupBind4, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupBind, bindingMode: "closed",
			section: "cgroup/bind4", attachType: ebpf.AttachCGroupInet4Bind,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupBind6, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupBind, bindingMode: "closed",
			section: "cgroup/bind6", attachType: ebpf.AttachCGroupInet6Bind,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupConnect4, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/connect4", attachType: ebpf.AttachCGroupInet4Connect,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupConnect6, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/connect6", attachType: ebpf.AttachCGroupInet6Connect,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupGetPeerName4, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/getpeername4", attachType: ebpf.AttachCgroupInet4GetPeername,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupGetPeerName6, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/getpeername6", attachType: ebpf.AttachCgroupInet6GetPeername,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupGetSockName4, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/getsockname4", attachType: ebpf.AttachCgroupInet4GetSockname,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupGetSockName6, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/getsockname6", attachType: ebpf.AttachCgroupInet6GetSockname,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupSendMsg4, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/sendmsg4", attachType: ebpf.AttachCGroupUDP4Sendmsg,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupSendMsg6, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/sendmsg6", attachType: ebpf.AttachCGroupUDP6Sendmsg,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupRecvMsg4, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/recvmsg4", attachType: ebpf.AttachCGroupUDP4Recvmsg,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupRecvMsg6, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/recvmsg6", attachType: ebpf.AttachCGroupUDP6Recvmsg,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupConnectUnix, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/connect_unix", attachType: ebpf.AttachCgroupUnixConnect,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupSendMsgUnix, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/sendmsg_unix", attachType: ebpf.AttachCgroupUnixSendmsg,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupRecvMsgUnix, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/recvmsg_unix", attachType: ebpf.AttachCgroupUnixRecvmsg,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupGetPeerNameUnix, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/getpeername_unix", attachType: ebpf.AttachCgroupUnixGetpeername,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupGetSockNameUnix, kind: ebpf.CGroupSockAddr, name: "cgroup_sock_addr", context: "SockAddr",
			contextClass: contextSockAddr, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/getsockname_unix", attachType: ebpf.AttachCgroupUnixGetsockname,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupGetSockOpt, kind: ebpf.CGroupSockopt, name: "cgroup_sockopt", context: "SockOpt",
			contextClass: contextSockopt, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/getsockopt", attachType: ebpf.AttachCGroupGetsockopt,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractCgroupSetSockOpt, kind: ebpf.CGroupSockopt, name: "cgroup_sockopt", context: "SockOpt",
			contextClass: contextSockopt, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "cgroup/setsockopt", attachType: ebpf.AttachCGroupSetsockopt,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractSockOps, kind: ebpf.SockOps, name: "sockops", context: "SockOps",
			contextClass: contextSockOps, result: types.Int32, returns: returnCgroupAllowDeny, bindingMode: "closed",
			section: "sockops", attachType: ebpf.AttachCGroupSockOps,
			hasAttachType: true, opaqueContext: true, preserveContext: true,
		},
		{
			id: contractSkLookup, kind: ebpf.SkLookup, name: "sk_lookup", context: "SocketLookup",
			contextClass: contextSkLookup, result: types.Int32, returns: returnSocketVerdict, bindingMode: "closed",
			section: "sk_lookup", attachType: ebpf.AttachSkLookup,
			hasAttachType: true, opaqueContext: true, preserveContext: true,
		},
		{
			id: contractSkReuseport, kind: ebpf.SkReuseport, name: "sk_reuseport", context: "ReusePort",
			contextClass: contextReusePort, result: types.Int32, returns: returnSocketVerdict, bindingMode: "closed",
			section: "sk_reuseport", attachType: ebpf.AttachSkReuseportSelect,
			hasAttachType: true, opaqueContext: true, preserveContext: true,
		},
		{
			id: contractSkReuseportMigrate, kind: ebpf.SkReuseport, name: "sk_reuseport", context: "ReusePort",
			contextClass: contextReusePort, result: types.Int32, returns: returnSocketVerdict, bindingMode: "closed",
			section: "sk_reuseport/migrate", attachType: ebpf.AttachSkReuseportSelectOrMigrate,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractSkSKBParser, kind: ebpf.SkSKB, name: "sk_skb", context: "SKSKB",
			contextClass: contextSKB, result: types.Int32, returns: returnStreamParser, bindingMode: "closed",
			section: "sk_skb/stream_parser", attachType: ebpf.AttachSkSKBStreamParser,
			hasAttachType: true, opaqueContext: true, preserveContext: true,
		},
		{
			id: contractSkSKBVerdict, kind: ebpf.SkSKB, name: "sk_skb", context: "SKSKB",
			contextClass: contextSKB, result: types.Int32, returns: returnSocketVerdict, bindingMode: "closed",
			section: "sk_skb/stream_verdict", attachType: ebpf.AttachSkSKBStreamVerdict,
			hasAttachType: true, opaqueContext: true, preserveContext: true,
		},
		{
			id: contractSkSKB, kind: ebpf.SkSKB, name: "sk_skb", context: "SKSKB",
			contextClass: contextSKB, result: types.Int32, returns: returnSocketVerdict, bindingMode: "closed",
			section: "sk_skb/verdict", attachType: ebpf.AttachSkSKBVerdict,
			hasAttachType: true, opaqueContext: true, preserveContext: true, explicitSection: true,
		},
		{
			id: contractSkMsg, kind: ebpf.SkMsg, name: "sk_msg", context: "SocketMessage",
			contextClass: contextSkMsg, result: types.Int32, returns: returnSocketVerdict, bindingMode: "closed",
			section: "sk_msg", attachType: ebpf.AttachSkMsgVerdict,
			hasAttachType: true, opaqueContext: true, preserveContext: true,
		},
		{
			id: contractFlowDissector, kind: ebpf.FlowDissector, name: "flow_dissector", context: "FlowDissector",
			contextClass: contextFlowDissector, result: types.Int32, returns: returnFlowDissector, bindingMode: "closed",
			section: "flow_dissector", attachType: ebpf.AttachFlowDissector,
			hasAttachType: true, opaqueContext: true, preserveContext: true,
		},
		{
			id: contractLIRCMode2, kind: ebpf.LircMode2, name: "lirc_mode2", context: "LIRCMode2",
			contextClass: contextLIRCMode2, result: types.Int32, returns: returnAny, bindingMode: "closed",
			section: "lirc_mode2", attachType: ebpf.AttachLircMode2,
			hasAttachType: true, opaqueContext: true, preserveContext: true,
			contextFields: []contextFieldRead{{method: "Sample", size: asm.Word}},
		},
		{
			id:           contractSyscall,
			kind:         ebpf.Syscall,
			name:         "syscall",
			context:      "Syscall",
			contextClass: contextSyscall,
			result:       types.Uint32,
			returns:      returnAny,
			bindingMode:  "closed",
			section:      "syscall",
			flags:        bpfFlagSleepable,
		},
		{
			id: contractNetfilter, kind: ebpf.Netfilter, name: "netfilter", context: "Netfilter",
			contextClass: contextNetfilter, result: types.Int32, returns: returnAny, bindingMode: "closed",
			section: "netfilter", attachType: ebpf.AttachNetfilter,
			hasAttachType: true, opaqueContext: true, preserveContext: true,
		},
		{
			id: contractFentry, kind: ebpf.Tracing, name: "tracing", result: types.Int32,
			returns: returnZero, abi: externalABITrampoline, bindingMode: "static",
			section: "fentry", attachType: ebpf.AttachTraceFEntry, hasAttachType: true,
			explicitSection: true, sectionTarget: true, trampoline: true, allowVoidReturn: true,
		},
		{
			id: contractFexit, kind: ebpf.Tracing, name: "tracing", result: types.Int32,
			returns: returnZero, abi: externalABITrampoline, bindingMode: "static",
			section: "fexit", attachType: ebpf.AttachTraceFExit, hasAttachType: true,
			explicitSection: true, sectionTarget: true, trampoline: true, allowVoidReturn: true,
		},
		{
			id: contractSleepableFentry, kind: ebpf.Tracing, name: "tracing", result: types.Int32,
			returns: returnZero, abi: externalABITrampoline, bindingMode: "static",
			section: "fentry.s", attachType: ebpf.AttachTraceFEntry, hasAttachType: true,
			explicitSection: true, sectionTarget: true, trampoline: true, allowVoidReturn: true,
			flags: bpfFlagSleepable,
		},
		{
			id: contractSleepableFexit, kind: ebpf.Tracing, name: "tracing", result: types.Int32,
			returns: returnZero, abi: externalABITrampoline, bindingMode: "static",
			section: "fexit.s", attachType: ebpf.AttachTraceFExit, hasAttachType: true,
			explicitSection: true, sectionTarget: true, trampoline: true, allowVoidReturn: true,
			flags: bpfFlagSleepable,
		},
		{
			id: contractFmodret, kind: ebpf.Tracing, name: "tracing", result: types.Int32,
			returns: returnFmodret, abi: externalABITrampoline, bindingMode: "static",
			section: "fmod_ret", attachType: ebpf.AttachModifyReturn, hasAttachType: true,
			explicitSection: true, sectionTarget: true, trampoline: true,
		},
		{
			id: contractSleepableFmodret, kind: ebpf.Tracing, name: "tracing", result: types.Int32,
			returns: returnFmodret, abi: externalABITrampoline, bindingMode: "static",
			section: "fmod_ret.s", attachType: ebpf.AttachModifyReturn, hasAttachType: true,
			explicitSection: true, sectionTarget: true, trampoline: true,
			flags: bpfFlagSleepable,
		},
		{
			id: contractBTFTracepoint, kind: ebpf.Tracing, name: "tracing", result: types.Int32,
			returns: returnZero, abi: externalABITrampoline, bindingMode: "static",
			section: "tp_btf", attachType: ebpf.AttachTraceRawTp, hasAttachType: true,
			explicitSection: true, sectionTarget: true, trampoline: true, allowVoidReturn: true,
		},
		{
			id: contractIter, kind: ebpf.Tracing, name: "tracing", context: "TaskIter",
			contextClass: contextTaskIter, result: types.Int32, returns: returnIter,
			abi: externalABIContext, bindingMode: "static",
			section: "iter/task", attachTo: "task", attachType: ebpf.AttachTraceIter, hasAttachType: true,
			opaqueContext: true, preserveContext: true,
		},
		{
			id: contractSleepableIter, kind: ebpf.Tracing, name: "tracing", context: "TaskIter",
			contextClass: contextTaskIter, result: types.Int32, returns: returnIter,
			abi: externalABIContext, bindingMode: "static",
			section: "iter.s/task", attachTo: "task", attachType: ebpf.AttachTraceIter, hasAttachType: true,
			explicitSection: true, opaqueContext: true, preserveContext: true,
			flags: bpfFlagSleepable,
		},
		{
			id: contractLSM, kind: ebpf.LSM, name: "lsm", result: types.Int32,
			returns: returnLSMMac, abi: externalABITrampoline, bindingMode: "static",
			section: "lsm", attachType: ebpf.AttachLSMMac, hasAttachType: true,
			explicitSection: true, sectionTarget: true, trampoline: true,
		},
		{
			id: contractSleepableLSM, kind: ebpf.LSM, name: "lsm", result: types.Int32,
			returns: returnLSMMac, abi: externalABITrampoline, bindingMode: "static",
			section: "lsm.s", attachType: ebpf.AttachLSMMac, hasAttachType: true,
			explicitSection: true, sectionTarget: true, trampoline: true,
			flags: bpfFlagSleepable,
		},
		{
			id: contractCgroupLSM, kind: ebpf.LSM, name: "lsm", result: types.Int32,
			returns: returnLSMCgroup, abi: externalABITrampoline, bindingMode: "static",
			section: "lsm_cgroup", attachType: ebpf.AttachLSMCgroup, hasAttachType: true,
			explicitSection: true, sectionTarget: true, trampoline: true,
		},
		{
			id: contractFreplace, kind: ebpf.Extension, name: "extension", result: types.Int32,
			returns: returnAny, abi: externalABIDirectRegister, bindingMode: "static",
			section: "freplace", explicitSection: true, sectionTarget: true,
		},
		{
			id: contractStructOps, kind: ebpf.StructOps, name: "struct_ops", result: types.Int32,
			returns: returnAny, abi: externalABIStructOps, bindingMode: "static",
			section: "struct_ops", attachTo: "bpf_testmod_ops:test_1", trampoline: true,
		},
		{
			id: contractSleepableStructOps, kind: ebpf.StructOps, name: "struct_ops", result: types.Int32,
			returns: returnAny, abi: externalABIStructOps, bindingMode: "static",
			section: "struct_ops.s", explicitSection: true, trampoline: true,
			flags: bpfFlagSleepable,
		},
	}
}

func programContractsForKind(kind ebpf.ProgramType) []programContract {
	var contracts []programContract
	for _, contract := range programContracts() {
		if contract.kind == kind {
			contracts = append(contracts, contract)
		}
	}
	return contracts
}

func resolveProgram(kind ebpf.ProgramType, section string) (programContract, error) {
	contracts := programContractsForKind(kind)
	if len(contracts) == 0 {
		return programContract{}, FormatError("ruraq: object program type %s is not supported", kind)
	}
	if strings.ContainsRune(section, '\x00') {
		return programContract{}, FormatError("ruraq: section contains a NUL byte")
	}
	contract, ok := selectProgramContract(contracts, section)
	if !ok {
		if section != "" && !slices.ContainsFunc(contracts, func(candidate programContract) bool {
			return candidate.acceptsSection(section)
		}) {
			return contracts[0].resolveSection(section, "")
		}
		return programContract{}, FormatError("ruraq: ELF section %q does not identify a unique %s program contract", section, contracts[0].name)
	}
	return contract.resolveSection(section, "")
}

// selectProgramContract uses the section to disambiguate candidates that share
// a program type or entry context. The caller validates the resolved section.
func selectProgramContract(contracts []programContract, section string) (programContract, bool) {
	if len(contracts) == 1 {
		return contracts[0], true
	}
	var matches []programContract
	for _, contract := range contracts {
		if section == "" && !contract.explicitSection || section != "" && contract.acceptsSection(section) {
			matches = append(matches, contract)
		}
	}
	if len(matches) == 1 {
		return matches[0], true
	}
	if len(matches) > 1 {
		if section != "" {
			var exact []programContract
			for _, m := range matches {
				if m.section == section {
					exact = append(exact, m)
				}
			}
			if len(exact) == 1 {
				return exact[0], true
			}
		}
		sameContractDistinctContext := true
		for _, m := range matches[1:] {
			if m.id != matches[0].id || m.context == matches[0].context {
				sameContractDistinctContext = false
				break
			}
		}
		if sameContractDistinctContext {
			return matches[len(matches)-1], true
		}
	}
	return programContract{}, false
}

func (contract programContract) resolveSection(section, entry string) (programContract, error) {
	if section == "" {
		if contract.sectionTarget && contract.attachTo == "" && !contract.target.runtimeBound {
			return contract, FormatError("ruraq: %s requires an ELF section with an attachment target", contract.name)
		}
		return contract, nil
	}
	if strings.ContainsRune(section, '\x00') {
		return contract, FormatError("ruraq: section contains a NUL byte")
	}
	if !contract.acceptsSection(section) {
		if entry != "" {
			return contract, FormatError("ruraq: section %q is incompatible with %s program %q", section, contract.name, entry)
		}
		return contract, FormatError("ruraq: section %q is incompatible with %s programs", section, contract.name)
	}
	if contract.sectionTarget {
		if section == contract.section && contract.target.runtimeBound {
			contract.attachTo = ""
		} else {
			_, contract.attachTo, _ = strings.Cut(section, "/")
			contract.target.name = contract.attachTo
			contract.target.runtimeBound = false
		}
	}
	contract.section = section
	if contract.kind == ebpf.TracePoint && section != "tracepoint" {
		contract.attachTo = strings.TrimPrefix(section, "tracepoint/")
		category, event, _ := strings.Cut(contract.attachTo, "/")
		contract.target = targetIdentity{kind: targetTracepoint, category: category, name: event}
		contract.bindingMode = "static"
	}
	if contract.kind == ebpf.RawTracepoint && strings.HasPrefix(section, "raw_tp/") {
		contract.attachTo = strings.TrimPrefix(section, "raw_tp/")
		contract.target = targetIdentity{kind: targetRawTracepoint, name: contract.attachTo}
		contract.bindingMode = "static"
	}
	if contract.kind == ebpf.RawTracepointWritable && strings.HasPrefix(section, "raw_tp.w/") {
		contract.attachTo = strings.TrimPrefix(section, "raw_tp.w/")
		contract.target = targetIdentity{kind: targetRawTracepoint, name: contract.attachTo}
		contract.bindingMode = "static"
	}
	if contract.kind == ebpf.SchedCLS {
		switch section {
		case "tcx/ingress":
			contract.attachType, contract.hasAttachType = ebpf.AttachTCXIngress, true
		case "tcx/egress":
			contract.attachType, contract.hasAttachType = ebpf.AttachTCXEgress, true
		}
	}
	return contract, nil
}

func (contract programContract) setELFMetadata(program *ebpf.ProgramSpec) {
	program.SectionName = contract.section
	program.AttachTo = contract.attachTo
	if contract.hasAttachType {
		program.AttachType = contract.attachType
	}
}

func (contract programContract) acceptsSection(section string) bool {
	if !isStandardELFSection(section) {
		return false
	}
	if section == contract.section {
		return true
	}
	if contract.sectionTarget {
		prefix, target, ok := strings.Cut(section, "/")
		allowTargetPath := contract.id == contractUprobe || contract.id == contractUretprobe || contract.id == contractUSDT
		return ok && prefix == contract.section && target != "" && (allowTargetPath || !strings.ContainsRune(target, '/')) &&
			(contract.attachTo == "" || contract.attachTo == target)
	}
	if section == contract.section {
		return true
	}
	switch contract.kind {
	case ebpf.TracePoint:
		return validTracepointSection(section)
	case ebpf.RawTracepoint:
		return strings.HasPrefix(section, "raw_tp/") && strings.TrimPrefix(section, "raw_tp/") != ""
	case ebpf.RawTracepointWritable:
		return strings.HasPrefix(section, "raw_tp.w/") && strings.TrimPrefix(section, "raw_tp.w/") != ""
	case ebpf.SchedCLS:
		if contract.context != "TC" || contract.id != contractTC {
			return false
		}
		return section == "classifier" || section == "tc"
	case ebpf.CGroupSock:
		return contract.id == contractCgroupSockCreate && section == "cgroup/sock"
	default:
		return false
	}
}

// ProgramTypeName returns the canonical name used in command output and diagnostics.
func ProgramTypeName(kind ebpf.ProgramType) string {
	for _, contract := range programContracts() {
		if contract.kind == kind {
			return contract.name
		}
	}
	return strings.ToLower(kind.String())
}

// ParseProgramType resolves a program type name accepted by the compiler.
func ParseProgramType(name string) (ebpf.ProgramType, error) {
	contracts := programContracts()
	for _, contract := range contracts {
		if contract.name == name {
			return contract.kind, nil
		}
	}
	var names []string
	for _, contract := range contracts {
		if !slices.Contains(names, contract.name) {
			names = append(names, contract.name)
		}
	}
	return 0, FormatError("ruraq: unsupported program type %q; want %s, or %s", name, strings.Join(names[:len(names)-1], ", "), names[len(names)-1])
}

func isRURAQType(typ types.Type, packagePath, name string) bool {
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == name
}

func (contract programContract) observes() bool {
	switch contract.contextClass {
	case contextTracepoint, contextRawTracepoint, contextRawTracepointWritable, contextPerfEvent, contextKprobe, contextKretprobe, contextUprobe, contextUretprobe, contextTaskIter:
		return true
	}
	return contract.returns == returnZero
}

const (
	verdictDrop     int64 = 0
	verdictPass     int64 = 1
	verdictNext     int64 = 2
	verdictTx       int64 = 3
	verdictRedirect int64 = 4
	verdictAborted  int64 = 5
)

// verdictABIMap maps each allowed Go ruraq.Verdict constant value to its Linux
// kernel ABI integer for this hook contract.
func (contract programContract) verdictABIMap() map[int64]int32 {
	switch contract.kind {
	case ebpf.XDP:
		return map[int64]int32{
			verdictAborted:  0,
			verdictDrop:     1,
			verdictPass:     2,
			verdictTx:       3,
			verdictRedirect: 4,
		}
	case ebpf.SchedCLS, ebpf.SchedACT:
		switch contract.returns {
		case returnTCX, returnNetkit:
			return map[int64]int32{
				verdictNext:     -1,
				verdictPass:     0,
				verdictDrop:     2,
				verdictRedirect: 7,
			}
		}
		return map[int64]int32{
			verdictPass:     0,
			verdictDrop:     2,
			verdictRedirect: 7,
		}
	case ebpf.Netfilter:
		return map[int64]int32{
			verdictDrop: 0,
			verdictPass: 1,
		}
	case ebpf.SkSKB, ebpf.SkMsg:
		if contract.returns == returnSocketVerdict {
			return map[int64]int32{
				verdictDrop: 0,
				verdictPass: 1,
			}
		}
	}
	switch contract.returns {
	case returnCgroupAllowDeny, returnCgroupEgress, returnCgroupBind:
		return map[int64]int32{
			verdictDrop: 0,
			verdictPass: 1,
		}
	}
	return nil
}

// verdictType names the public Go type independently of the kernel result width.
func (contract programContract) verdictType() string {
	switch contract.kind {
	case ebpf.XDP, ebpf.SchedCLS, ebpf.SchedACT, ebpf.Netfilter:
		return "Verdict"
	case ebpf.SkSKB, ebpf.SkMsg:
		if contract.returns == returnSocketVerdict {
			return "Verdict"
		}
	}
	return ""
}

func (contract programContract) returnsErrno() bool {
	return contract.kind == ebpf.Syscall || contract.returns == returnLSMMac || contract.returns == returnFmodret
}

func (contract programContract) entryResult() string {
	if contract.returnsErrno() {
		return "error"
	}
	if name := contract.verdictType(); name != "" {
		return "ruraq." + name
	}
	switch contract.returns {
	case returnFlowDissector:
		return "bool"
	case returnCgroupAllowDeny, returnCgroupEgress, returnCgroupBind:
		return "bool or ruraq.Verdict"
	case returnSocketVerdict:
		return "bool"
	case returnSocketFilter, returnStreamParser:
		return "int"
	}
	return types.Typ[contract.result].Name()
}

func (contract programContract) acceptsResult(result types.Type, path string) bool {
	if contract.returnsErrno() {
		return isErrorType(result)
	}
	if name := contract.verdictType(); name != "" {
		return isRURAQType(result, path, name)
	}
	switch contract.returns {
	case returnFlowDissector:
		return types.Identical(result, types.Typ[types.Bool])
	case returnCgroupAllowDeny, returnCgroupEgress, returnCgroupBind:
		return types.Identical(result, types.Typ[types.Bool]) || isRURAQType(result, path, "Verdict")
	case returnSocketVerdict:
		return types.Identical(result, types.Typ[types.Bool])
	case returnSocketFilter, returnStreamParser:
		return types.Identical(result, types.Typ[types.Int])
	}
	return types.Identical(result, types.Typ[contract.result])
}

func validateEntrySignature(function *types.Func, contract *programContract, context, sourcePackagePath string) error {
	signature, ok := function.Type().(*types.Signature)
	if !ok || signature.Recv() != nil || signature.TypeParams().Len() != 0 {
		return FormatError("entry must be a non-generic function without a receiver")
	}
	if contract.entryABI != nil {
		_, err := contract.bindEntrySignature(signature, sourcePackagePath)
		return err
	}
	if signature.Variadic() {
		return FormatError("entry must be a non-generic function without a receiver or variadic parameters")
	}
	if signature.Params().Len() != len(currentBPF.Entry.ArgumentRegisters) {
		return FormatError("entry must have one context parameter")
	}
	if context == "" {
		return FormatError("entry parameter has an unsupported context type")
	}
	label := contract.entryLabel
	if label == "" {
		label = contract.name
	}
	if contract.observes() {
		if context != contract.context || signature.Results().Len() != 0 {
			return FormatError("%s entry must be func(*ruraq.%s) with no return value", label, contract.context)
		}
		return nil
	}
	if context != contract.context || signature.Results().Len() != 1 || !contract.acceptsResult(signature.Results().At(0).Type(), sourcePackagePath) {
		return FormatError("%s entry must be func(*ruraq.%s) %s", label, contract.context, contract.entryResult())
	}
	return nil
}

type packageEntry struct {
	function *types.Func
	contract programContract
}

type directiveBinding struct {
	directive string
	contract  programContract
	pos       token.Pos
}

type exportBinding struct {
	symbol string
	pos    token.Pos
}

type kfuncImportBinding struct {
	symbol   string
	pos      token.Pos
	contract kernelOperationContract
}

type structOpsTableBinding struct {
	varObj  *types.Var
	btfType string
	decl    *ast.ValueSpec
	pos     token.Pos
}

type structOpsMemberBinding struct {
	function  *types.Func
	member    string
	sleepable bool
	pos       token.Pos
}

type packageDirectives struct {
	entries          map[*types.Func]directiveBinding
	exports          map[*types.Func]exportBinding
	kfuncImports     map[*types.Func]kfuncImportBinding
	structOpsTables  map[string]structOpsTableBinding
	structOpsMembers map[string][]structOpsMemberBinding
	mapDirectives    map[*types.Var]mapDirectiveBinding
}

func contractByID(id contractID) (programContract, bool) {
	for _, contract := range programContracts() {
		if contract.id == id {
			return contract, true
		}
	}
	return programContract{}, false
}

func isValidDirectiveName(name string) bool {
	if name == "" {
		return false
	}
	for index := 0; index < len(name); index++ {
		c := name[index]
		if index == 0 {
			if c < 'a' || c > 'z' {
				return false
			}
			continue
		}
		if (c < 'a' || c > 'z') && (c < '0' || c > '9') {
			return false
		}
	}
	return true
}

func validateDirectiveToken(arg string, allowWildcard, allowPath bool) error {
	if arg == "" {
		return FormatError("directive argument must not be empty")
	}
	if len(arg) > 256 {
		return FormatError("directive argument exceeds maximum length")
	}
	if strings.ContainsAny(arg, "\x00\r\n") {
		return FormatError("directive argument contains invalid control character")
	}
	if !allowPath && strings.ContainsRune(arg, '/') {
		return FormatError("directive argument %q must not contain '/'", arg)
	}
	if !allowWildcard && strings.ContainsAny(arg, "*?[]") {
		return FormatError("directive argument %q must not contain wildcards", arg)
	}
	return nil
}

func sectionDirectiveContract(section string, function *types.Func) (programContract, *structOpsMemberBinding, error) {
	if section == "" || strings.TrimSpace(section) != section || strings.ContainsAny(section, " \t\r\n\x00") {
		return programContract{}, nil, FormatError("//ruraq:section requires exactly one ELF section name")
	}
	for _, prefix := range []string{"kprobe/", "kretprobe/", "uprobe/", "uretprobe/", "ksyscall/", "kretsyscall/"} {
		if strings.HasPrefix(section, prefix) && strings.ContainsAny(strings.TrimPrefix(section, prefix), "*?[]") {
			return programContract{}, nil, FormatError("section target %q must not contain wildcards; use a .multi section for patterns", strings.TrimPrefix(section, prefix))
		}
	}
	if !isStandardELFSection(section) {
		prefix := section
		if index := strings.IndexByte(prefix, '/'); index >= 0 {
			prefix = prefix[:index]
		}
		return programContract{}, nil, FormatError("unknown //ruraq:section prefix %q; expected a standard ELF section name", prefix)
	}

	if section == "raw_tp" {
		contract, _ := contractByID(contractRawTracepoint)
		contract.section = section
		contract.bindingMode = "runtime"
		contract.target = targetIdentity{kind: targetRawTracepoint, runtimeBound: true}
		return contract, nil, nil
	}
	if strings.HasPrefix(section, "raw_tp/") {
		event := strings.TrimPrefix(section, "raw_tp/")
		if event == "" || strings.ContainsRune(event, '/') {
			return programContract{}, nil, FormatError("invalid raw tracepoint section %q", section)
		}
		contract, _ := contractByID(contractRawTracepoint)
		contract.section, contract.attachTo = section, event
		contract.bindingMode = "static"
		contract.target = targetIdentity{kind: targetRawTracepoint, name: event}
		switch event {
		case "sys_enter":
			contract.id, contract.rawScalar, contract.rawSlot = contractRawSysEnter, "SyscallNumber", 1
		case "sys_exit":
			contract.id, contract.rawScalar, contract.rawSlot = contractRawSysExit, "SyscallResult", 1
		}
		return contract, nil, nil
	}
	if strings.HasPrefix(section, "raw_tp.w/") {
		event := strings.TrimPrefix(section, "raw_tp.w/")
		if event == "" || strings.ContainsRune(event, '/') {
			return programContract{}, nil, FormatError("invalid writable raw tracepoint section %q", section)
		}
		contract, _ := contractByID(contractRawTestFinish)
		contract.section, contract.attachTo = section, event
		contract.bindingMode = "static"
		contract.target = targetIdentity{kind: targetRawTracepoint, name: event}
		return contract, nil, nil
	}
	if strings.HasPrefix(section, "ksyscall/") || strings.HasPrefix(section, "kretsyscall/") {
		name, target, _ := strings.Cut(section, "/")
		if target == "" || strings.ContainsRune(target, '/') {
			return programContract{}, nil, FormatError("invalid syscall probe section %q", section)
		}
		id := contractKsyscall
		baseID := contractKprobe
		if name == "kretsyscall" {
			id, baseID = contractKretsyscall, contractKretprobe
		}
		contract, _ := contractByID(baseID)
		contract.id, contract.section, contract.attachTo = id, section, target
		contract.target = targetIdentity{kind: targetSyscall, name: target}
		contract.bindingMode = "static"
		return contract, nil, nil
	}
	if strings.HasPrefix(section, "usdt/") {
		target := strings.TrimPrefix(section, "usdt/")
		parts := strings.Split(target, ":")
		if len(parts) < 2 || parts[len(parts)-1] == "" {
			return programContract{}, nil, FormatError("invalid USDT section %q; want usdt/<provider>:<event>", section)
		}
		contract, _ := contractByID(contractUprobe)
		contract.id, contract.section, contract.attachTo = contractUSDT, section, target
		contract.bindingMode = "static"
		contract.target = targetIdentity{kind: targetUSDT, category: strings.Join(parts[:len(parts)-1], ":"), name: parts[len(parts)-1]}
		return contract, nil, nil
	}
	if strings.HasPrefix(section, "struct_ops/") || strings.HasPrefix(section, "struct_ops.s/") {
		prefix, callback, _ := strings.Cut(section, "/")
		if callback == "" || strings.ContainsRune(callback, '/') {
			return programContract{}, nil, FormatError("invalid struct_ops section %q", section)
		}
		id := contractStructOps
		if prefix == "struct_ops.s" {
			id = contractSleepableStructOps
		}
		contract, _ := contractByID(id)
		contract.section = section
		contract.target = targetIdentity{kind: targetStructOps, member: callback}
		contract.bindingMode = "static"
		return contract, &structOpsMemberBinding{function: function, member: callback, sleepable: id == contractSleepableStructOps}, nil
	}
	if strings.HasPrefix(section, "freplace/") {
		contract, ok := contractByID(contractFreplace)
		if !ok {
			return programContract{}, nil, FormatError("freplace contract is not registered")
		}
		contract.section = section
		contract.attachTo = strings.TrimPrefix(section, "freplace/")
		contract.bindingMode = "static"
		contract.target = targetIdentity{kind: targetFreplace, reference: "base.bpf.o", name: contract.attachTo}
		if contract.attachTo == "" {
			return programContract{}, nil, FormatError("invalid freplace section %q", section)
		}
		return contract, nil, nil
	}

	var candidates []programContract
	for _, candidate := range programContracts() {
		if candidate.acceptsSection(section) {
			candidates = append(candidates, candidate)
		}
	}
	context := entryContext(function, function.Pkg().Path())
	if context != "" {
		allCandidates := candidates
		filtered := candidates[:0]
		for _, candidate := range candidates {
			if candidate.context == context {
				filtered = append(filtered, candidate)
			}
		}
		candidates = filtered
		if len(candidates) == 0 && len(allCandidates) != 0 {
			for _, candidate := range allCandidates {
				if candidate.context != "" {
					return programContract{}, nil, FormatError("//ruraq:section %s requires *ruraq.%s, got incompatible context *ruraq.%s", section, candidate.context, context)
				}
			}
			return programContract{}, nil, FormatError("//ruraq:section %s is incompatible with typed context *ruraq.%s", section, context)
		}
		if context == "TC" {
			filtered = candidates[:0]
			sig, _ := function.Type().(*types.Signature)
			if sig != nil && sig.Results().Len() == 1 {
				for _, candidate := range candidates {
					if candidate.acceptsResult(sig.Results().At(0).Type(), function.Pkg().Path()) {
						filtered = append(filtered, candidate)
					}
				}
			}
			if len(filtered) > 0 {
				candidates = filtered
			}
		}
	}
	if len(candidates) > 1 {
		var exact []programContract
		for _, candidate := range candidates {
			if candidate.section == section {
				exact = append(exact, candidate)
			}
		}
		if len(exact) > 0 {
			candidates = exact
		}
	}
	if len(candidates) == 1 {
		contract, err := candidates[0].resolveSection(section, function.Name())
		if err != nil {
			return programContract{}, nil, err
		}
		return contract, nil, nil
	}
	if len(candidates) > 1 {
		return programContract{}, nil, FormatError("//ruraq:section %s does not identify a unique program contract for %s", section, function.Name())
	}

	known := false
	for _, candidate := range programContracts() {
		if candidate.sectionTarget {
			prefix := candidate.section
			if strings.HasPrefix(section, prefix+"/") {
				known = true
				break
			}
		}
	}
	if known {
		return programContract{}, nil, FormatError("invalid target in ELF section %q", section)
	}
	prefix := section
	if index := strings.IndexByte(prefix, '/'); index >= 0 {
		prefix = prefix[:index]
	}
	return programContract{}, nil, FormatError("unknown //ruraq:section prefix %q; expected a standard ELF section name", prefix)
}

func parsePackageDirectives(pkg *packages.Package, sourcePackagePath string) (packageDirectives, error) {
	result := packageDirectives{
		entries:          make(map[*types.Func]directiveBinding),
		exports:          make(map[*types.Func]exportBinding),
		kfuncImports:     make(map[*types.Func]kfuncImportBinding),
		structOpsTables:  make(map[string]structOpsTableBinding),
		structOpsMembers: make(map[string][]structOpsMemberBinding),
		mapDirectives:    make(map[*types.Var]mapDirectiveBinding),
	}
	if pkg == nil || pkg.Fset == nil || pkg.TypesInfo == nil {
		return result, nil
	}

	seenExports := make(map[string]token.Pos)
	seenKfuncs := make(map[string]*types.Func)
	for _, file := range pkg.Syntax {
		filename := pkg.Fset.Position(file.Pos()).Filename
		if filepath.Base(filename) == "zbpf.go" {
			continue
		}
		docOwners := make(map[*ast.CommentGroup]ast.Decl)
		varSpecOwners := make(map[*ast.CommentGroup]*ast.ValueSpec)
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Doc != nil {
					docOwners[d.Doc] = d
				}
			case *ast.GenDecl:
				if d.Doc != nil {
					docOwners[d.Doc] = d
				}
				if d.Tok == token.VAR && d.Lparen.IsValid() {
					for _, spec := range d.Specs {
						if vs, ok := spec.(*ast.ValueSpec); ok && vs.Doc != nil {
							varSpecOwners[vs.Doc] = vs
						}
					}
				}
			}
		}

		for _, group := range file.Comments {
			for _, comment := range group.List {
				text := comment.Text
				dir, ok := ast.ParseDirective(comment.Slash, text)
				if !ok {
					if strings.HasPrefix(text, "//ruraq:") {
						return result, sourceError(pkg.Fset, comment.Slash, "malformed ruraq directive")
					}
					continue
				}
				if dir.Tool != "ruraq" {
					continue
				}
				if !isValidDirectiveName(dir.Name) {
					return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("unknown ruraq directive %q", dir.Name))
				}
				args, err := dir.ParseArgs()
				if err != nil {
					return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("malformed ruraq:%s directive: %v", dir.Name, err))
				}

				if dir.Name == "map" {
					binding, err := parseMapDirective(pkg.Fset, pkg.TypesInfo, pkg.Types, group, comment.Slash, args, docOwners, varSpecOwners, sourcePackagePath)
					if err != nil {
						return result, err
					}
					if _, exists := result.mapDirectives[binding.VarObj]; exists {
						return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("duplicate ruraq:map directive on %s", binding.VarObj.Name()))
					}
					result.mapDirectives[binding.VarObj] = binding
					continue
				}

				owner, attached := docOwners[group]
				if !attached {
					return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("ruraq:%s directive must immediately precede a package-level declaration", dir.Name))
				}

				if dir.Name == "structopstable" {
					genDecl, isGen := owner.(*ast.GenDecl)
					if !isGen || genDecl.Tok != token.VAR || len(genDecl.Specs) != 1 {
						return result, sourceError(pkg.Fset, comment.Slash, "ruraq:structopstable must precede a single package-level var declaration")
					}
					valueSpec, isVal := genDecl.Specs[0].(*ast.ValueSpec)
					if !isVal || len(valueSpec.Names) != 1 || valueSpec.Names[0].Name == "_" {
						return result, sourceError(pkg.Fset, comment.Slash, "ruraq:structopstable must precede a single named package-level var declaration")
					}
					if len(args) != 1 {
						return result, sourceError(pkg.Fset, comment.Slash, "ruraq:structopstable requires exactly one BTF struct type name")
					}
					if err := validateDirectiveToken(args[0].Arg, false, false); err != nil {
						return result, wrapSourceError(pkg.Fset, args[0].Pos, err)
					}
					varObj, ok := pkg.TypesInfo.Defs[valueSpec.Names[0]].(*types.Var)
					if !ok {
						return result, sourceError(pkg.Fset, valueSpec.Pos(), "ruraq:structopstable target is not a package variable")
					}
					if _, exists := result.structOpsTables[varObj.Name()]; exists {
						return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("duplicate ruraq:structopstable directive on %s", varObj.Name()))
					}
					result.structOpsTables[varObj.Name()] = structOpsTableBinding{
						varObj:  varObj,
						btfType: args[0].Arg,
						decl:    valueSpec,
						pos:     comment.Slash,
					}
					continue
				}

				if dir.Name == "section" {
					if len(args) != 1 {
						return result, wrapSourceError(pkg.Fset, comment.Slash,
							FormatError("//ruraq:section requires exactly one ELF section name"))
					}
					funcDecl, isFunc := owner.(*ast.FuncDecl)
					if !isFunc {
						return result, wrapSourceError(pkg.Fset, comment.Slash,
							FormatError("//ruraq:section may only be applied to function declarations"))
					}
					if funcDecl.Recv != nil || funcDecl.Body == nil || funcDecl.Type.TypeParams != nil && funcDecl.Type.TypeParams.NumFields() != 0 {
						return result, wrapSourceError(pkg.Fset, comment.Slash,
							FormatError("//ruraq:section must precede a non-generic package-level function with a body"))
					}
					funcObj, ok := pkg.TypesInfo.Defs[funcDecl.Name].(*types.Func)
					if !ok || funcObj.Pkg() != pkg.Types {
						return result, wrapSourceError(pkg.Fset, funcDecl.Pos(),
							FormatError("//ruraq:section target is not a package-level function"))
					}
					if _, exists := result.entries[funcObj]; exists {
						return result, wrapSourceError(pkg.Fset, comment.Slash,
							FormatError("multiple //ruraq:section directives on %s", funcObj.Name()))
					}
					if _, exists := result.exports[funcObj]; exists {
						return result, wrapSourceError(pkg.Fset, comment.Slash,
							FormatError("%s cannot have both ruraq:export and an execution contract", funcObj.Name()))
					}
					contract, memberBinding, err := sectionDirectiveContract(args[0].Arg, funcObj)
					if err != nil {
						return result, wrapSourceError(pkg.Fset, comment.Slash, err)
					}
					contract.explicitUserSection = true
					if memberBinding != nil {
						memberBinding.pos = comment.Slash
						result.structOpsMembers[""] = append(result.structOpsMembers[""], *memberBinding)
					}
					result.entries[funcObj] = directiveBinding{
						directive: "section",
						contract:  contract,
						pos:       comment.Slash,
					}
					continue
				}

				funcDecl, isFunc := owner.(*ast.FuncDecl)
				if !isFunc || funcDecl.Recv != nil || funcDecl.Body == nil || (funcDecl.Type.TypeParams != nil && funcDecl.Type.TypeParams.NumFields() != 0) {
					return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("ruraq:%s must precede a non-generic package-level function with a body", dir.Name))
				}
				funcObj, ok := pkg.TypesInfo.Defs[funcDecl.Name].(*types.Func)
				if !ok || funcObj.Pkg() != pkg.Types {
					return result, sourceError(pkg.Fset, funcDecl.Pos(), fmt.Sprintf("ruraq:%s target is not a package-level function", dir.Name))
				}

				if dir.Name == "kfunc" {
					if len(args) != 1 {
						return result, sourceError(pkg.Fset, comment.Slash, "ruraq:kfunc requires exactly one external kernel symbol")
					}
					symbol := args[0].Arg
					if err := validateDirectiveToken(symbol, false, false); err != nil {
						return result, wrapSourceError(pkg.Fset, args[0].Pos, err)
					}
					if !isValidKfuncSymbol(symbol) {
						return result, sourceError(pkg.Fset, args[0].Pos, fmt.Sprintf("ruraq:kfunc %q is not a valid kernel symbol identifier", symbol))
					}
					sig, _ := funcObj.Type().(*types.Signature)
					if sig == nil || sig.Variadic() {
						return result, sourceError(pkg.Fset, funcDecl.Pos(), fmt.Sprintf("ruraq:kfunc %s must have a non-variadic signature", funcObj.Name()))
					}
					if !isCanonicalIntrinsicStubBody(funcDecl.Body) {
						return result, sourceError(pkg.Fset, funcDecl.Body.Pos(), fmt.Sprintf("ruraq:kfunc %s must have a canonical intrinsic panic stub body", funcObj.Name()))
					}
					if _, hasEntry := result.entries[funcObj]; hasEntry {
						return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("%s cannot have both an execution contract and ruraq:kfunc", funcObj.Name()))
					}
					if _, hasExport := result.exports[funcObj]; hasExport {
						return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("%s cannot have both ruraq:export and ruraq:kfunc", funcObj.Name()))
					}
					if _, dup := result.kfuncImports[funcObj]; dup {
						return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("duplicate ruraq:kfunc directive on %s", funcObj.Name()))
					}
					if prev, dupSym := seenKfuncs[symbol]; dupSym && prev != funcObj {
						return result, sourceError(pkg.Fset, args[0].Pos, fmt.Sprintf("ruraq:kfunc %s is already bound to %s", symbol, prev.Name()))
					}
					contract, known := lookupKernelOperationContract(symbol)
					if !known {
						return result, sourceError(pkg.Fset, args[0].Pos, fmt.Sprintf("ruraq:kfunc %s: no complete trusted kernel operation contract", symbol))
					}
					if pkg.Types == nil || pkg.Types.Path() != sourcePackagePath {
						return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("ruraq:kfunc %s: kfunc imports are restricted to the canonical ruraq package", symbol))
					}
					if err := validateKfuncDeclarationSignature(sig, contract, sourcePackagePath); err != nil {
						return result, wrapSourceError(pkg.Fset, funcDecl.Pos(), err)
					}
					seenKfuncs[symbol] = funcObj
					result.kfuncImports[funcObj] = kfuncImportBinding{
						symbol:   symbol,
						pos:      comment.Slash,
						contract: contract,
					}
					continue
				}

				if dir.Name == "export" {
					if _, hasKfunc := result.kfuncImports[funcObj]; hasKfunc {
						return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("%s cannot have both ruraq:kfunc and ruraq:export", funcObj.Name()))
					}
					if len(args) != 1 {
						return result, sourceError(pkg.Fset, comment.Slash, "ruraq:export requires exactly one symbol name")
					}
					if err := validateDirectiveToken(args[0].Arg, false, false); err != nil {
						return result, wrapSourceError(pkg.Fset, args[0].Pos, err)
					}
					if _, hasEntry := result.entries[funcObj]; hasEntry {
						return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("%s cannot have both an execution contract and ruraq:export", funcObj.Name()))
					}
					if _, dup := result.exports[funcObj]; dup {
						return result, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("duplicate ruraq:export directive on %s", funcObj.Name()))
					}
					if _, dupSym := seenExports[args[0].Arg]; dupSym {
						return result, sourceError(pkg.Fset, args[0].Pos, fmt.Sprintf("duplicate exported BPF symbol %q", args[0].Arg))
					}
					seenExports[args[0].Arg] = args[0].Pos
					result.exports[funcObj] = exportBinding{symbol: args[0].Arg, pos: comment.Slash}
					continue
				}

				return result, wrapSourceError(pkg.Fset, comment.Slash,
					FormatError("unknown ruraq directive %q", dir.Name))
			}
		}
	}

	// Validate struct_ops table/member consistency.
	resolvedStructOpsMembers := make(map[string][]structOpsMemberBinding, len(result.structOpsMembers))
	for tableName, members := range result.structOpsMembers {
		if tableName == "" {
			if len(result.structOpsTables) != 1 {
				return result, wrapSourceError(pkg.Fset, members[0].pos,
					FormatError("struct_ops section requires exactly one //ruraq:structopstable declaration"))
			}
			for declaredName := range result.structOpsTables {
				tableName = declaredName
			}
		}
		table, exists := result.structOpsTables[tableName]
		if !exists {
			return result, sourceError(pkg.Fset, members[0].pos, fmt.Sprintf("struct_ops callback refers to unknown table %q (missing //ruraq:structopstable)", tableName))
		}
		seenMembers := make(map[string]token.Pos, len(members))
		for _, member := range members {
			if _, dup := seenMembers[member.member]; dup {
				return result, sourceError(pkg.Fset, member.pos, fmt.Sprintf("struct_ops table %s has duplicate callback member %q", tableName, member.member))
			}
			seenMembers[member.member] = member.pos
			// Attach resolved BTF table type into the entry's contract.
			binding := result.entries[member.function]
			binding.contract.attachTo = table.btfType + ":" + member.member
			binding.contract.target.name = table.btfType
			binding.contract.target.table = tableName
			result.entries[member.function] = binding
		}
		resolvedStructOpsMembers[tableName] = members
	}
	result.structOpsMembers = resolvedStructOpsMembers

	// Reject contradictory closed contexts on directive-annotated entries.
	for fn, binding := range result.entries {
		ctxName := entryContext(fn, sourcePackagePath)
		if ctxName == "" {
			continue
		}
		if binding.contract.context != "" {
			if ctxName != binding.contract.context {
				return result, sourceError(pkg.Fset, binding.pos, fmt.Sprintf("%s requires *ruraq.%s; got *ruraq.%s", fn.Name(), binding.contract.context, ctxName))
			}
		} else if ctxName != "Tracing" {
			return result, sourceError(pkg.Fset, binding.pos, fmt.Sprintf("%s has both %s directive and incompatible context *ruraq.%s", fn.Name(), binding.directive, ctxName))
		}
	}

	return result, nil
}

func parseMapDirective(
	fset *token.FileSet,
	typesInfo *types.Info,
	pkgTypes *types.Package,
	group *ast.CommentGroup,
	pos token.Pos,
	args []ast.DirectiveArg,
	docOwners map[*ast.CommentGroup]ast.Decl,
	varSpecOwners map[*ast.CommentGroup]*ast.ValueSpec,
	ruraqPackagePath string,
) (mapDirectiveBinding, error) {
	var valueSpec *ast.ValueSpec
	if vs, ok := varSpecOwners[group]; ok {
		valueSpec = vs
	} else if owner, attached := docOwners[group]; attached {
		genDecl, isGen := owner.(*ast.GenDecl)
		if !isGen || genDecl.Tok != token.VAR || genDecl.Lparen.IsValid() || len(genDecl.Specs) != 1 {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map must immediately precede a single package-level var declaration")
		}
		vs, isVal := genDecl.Specs[0].(*ast.ValueSpec)
		if !isVal {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map must immediately precede a single package-level var declaration")
		}
		valueSpec = vs
	} else {
		return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map must immediately precede a single package-level var declaration")
	}
	if len(valueSpec.Names) != 1 || valueSpec.Names[0].Name == "_" {
		return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map must immediately precede a single named package-level var declaration")
	}
	varObj, ok := typesInfo.Defs[valueSpec.Names[0]].(*types.Var)
	if !ok || varObj.Pkg() != pkgTypes {
		return mapDirectiveBinding{}, sourceError(fset, valueSpec.Pos(), "ruraq:map target is not a package-level variable")
	}
	if len(args) != 1 || args[0].Arg == "" {
		return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map requires a comma-separated option list (lru, percpu, queue, perf, bloom)")
	}
	binding := mapDirectiveBinding{VarObj: varObj, Pos: pos}
	for _, tokenStr := range strings.Split(args[0].Arg, ",") {
		switch {
		case tokenStr == "lru":
			if binding.LRU {
				return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map contains duplicate option \"lru\"")
			}
			binding.LRU = true
		case tokenStr == "percpu":
			if binding.PerCPU {
				return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map contains duplicate option \"percpu\"")
			}
			binding.PerCPU = true
		case tokenStr == "queue":
			if binding.Queue {
				return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map contains duplicate option \"queue\"")
			}
			binding.Queue = true
		case tokenStr == "perf":
			if binding.Perf {
				return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map contains duplicate option \"perf\"")
			}
			binding.Perf = true
		case tokenStr == "bloom":
			if binding.Bloom {
				return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map contains duplicate option \"bloom\"")
			}
			binding.Bloom = true
		case strings.HasPrefix(tokenStr, "max="):
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map max=<N> is not supported; declare capacity in Go syntax with make(..., N) or [N]T")
		default:
			return mapDirectiveBinding{}, sourceError(fset, pos, fmt.Sprintf("ruraq:map unknown or unsupported option %q", tokenStr))
		}
	}

	// Validate option compatibility against the variable's declared Go type.
	typ := types.Unalias(varObj.Type())
	switch u := typ.(type) {
	case *types.Map:
		if binding.Queue || binding.Perf {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map queue and perf are only valid on channel declarations")
		}
		if binding.Bloom {
			if binding.LRU || binding.PerCPU {
				return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map bloom cannot be combined with lru or percpu")
			}
			if !isEmptyStructType(u.Elem()) {
				return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map bloom requires a set map type map[V]struct{}")
			}
		}
		if isKernelTaskPointerType(u.Key(), ruraqPackagePath) {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map options are not supported on task storage maps")
		}
		if isNetipPrefixType(u.Key()) {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map options are not supported on LPM trie maps")
		}
		if isNetInterfaceType(u.Elem()) || isNetConnType(u.Elem()) {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map options are not supported on redirection maps")
		}
		if _, isInnerMap := types.Unalias(u.Elem()).(*types.Map); isInnerMap {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map options are not supported on hash-of-maps")
		}
	case *types.Array:
		if u.Len() <= 0 {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map requires a positive-length array")
		}
		if binding.LRU || binding.Queue || binding.Perf || binding.Bloom {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map only percpu is supported on array maps")
		}
		elem := types.Unalias(u.Elem())
		if _, isSig := elem.(*types.Signature); isSig {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map options are not supported on program arrays")
		}
		if _, isMap := elem.(*types.Map); isMap {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map options are not supported on array-of-maps")
		}
		if isNetInterfaceType(elem) || isNetConnType(elem) {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map options are not supported on redirection arrays")
		}
	case *types.Chan:
		if binding.LRU || binding.PerCPU || binding.Bloom {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map lru, percpu, and bloom are not supported on channels")
		}
		if binding.Queue && binding.Perf {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map queue and perf cannot be combined")
		}
		if u.Dir() == types.RecvOnly {
			return mapDirectiveBinding{}, sourceError(fset, pos, "ruraq:map cannot be used on receive-only channels")
		}
	default:
		return mapDirectiveBinding{}, sourceError(fset, pos, fmt.Sprintf("ruraq:map is only valid on native Go map, array, or channel declarations (got %s)", varObj.Type()))
	}
	return binding, nil
}

func collectPackageMapDirectives(pkg *sourcePackage, ruraqPackagePath string) (map[*types.Var]mapDirectiveBinding, error) {
	result := make(map[*types.Var]mapDirectiveBinding)
	if pkg == nil || pkg.Fset == nil || pkg.TypesInfo == nil {
		return result, nil
	}
	for _, file := range pkg.Syntax {
		filename := pkg.Fset.Position(file.Pos()).Filename
		if filepath.Base(filename) == "zbpf.go" {
			continue
		}
		docOwners := make(map[*ast.CommentGroup]ast.Decl)
		varSpecOwners := make(map[*ast.CommentGroup]*ast.ValueSpec)
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Doc != nil {
					docOwners[d.Doc] = d
				}
			case *ast.GenDecl:
				if d.Doc != nil {
					docOwners[d.Doc] = d
				}
				if d.Tok == token.VAR && d.Lparen.IsValid() {
					for _, spec := range d.Specs {
						if vs, ok := spec.(*ast.ValueSpec); ok && vs.Doc != nil {
							varSpecOwners[vs.Doc] = vs
						}
					}
				}
			}
		}
		for _, group := range file.Comments {
			for _, comment := range group.List {
				dir, ok := ast.ParseDirective(comment.Slash, comment.Text)
				if !ok || dir.Tool != "ruraq" || dir.Name != "map" {
					continue
				}
				args, err := dir.ParseArgs()
				if err != nil {
					return nil, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("malformed ruraq:map directive: %v", err))
				}
				binding, err := parseMapDirective(pkg.Fset, pkg.TypesInfo, pkg.Types, group, comment.Slash, args, docOwners, varSpecOwners, ruraqPackagePath)
				if err != nil {
					return nil, err
				}
				if _, exists := result[binding.VarObj]; exists {
					return nil, sourceError(pkg.Fset, comment.Slash, fmt.Sprintf("duplicate ruraq:map directive on %s", binding.VarObj.Name()))
				}
				result[binding.VarObj] = binding
			}
		}
	}
	return result, nil
}

func isValidKfuncSymbol(symbol string) bool {
	if symbol == "" {
		return false
	}
	for i := 0; i < len(symbol); i++ {
		c := symbol[i]
		isLetter := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
		isDigit := c >= '0' && c <= '9'
		if i == 0 && !isLetter {
			return false
		}
		if !isLetter && !isDigit {
			return false
		}
	}
	return true
}

func isCanonicalIntrinsicStubBody(body *ast.BlockStmt) bool {
	if body == nil || len(body.List) != 1 {
		return false
	}
	exprStmt, ok := body.List[0].(*ast.ExprStmt)
	if !ok {
		return false
	}
	call, ok := exprStmt.X.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return false
	}
	ident, ok := call.Fun.(*ast.Ident)
	if !ok || ident.Name != "panic" {
		return false
	}
	lit, ok := call.Args[0].(*ast.BasicLit)
	if !ok || lit.Kind != token.STRING {
		return false
	}
	return strings.HasPrefix(lit.Value, `"ruraq: `)
}

func validateKfuncDeclarationSignature(sig *types.Signature, contract kernelOperationContract, packagePath string) error {
	if sig.Recv() != nil {
		return FormatError("ruraq:kfunc %s must not have a receiver", contract.symbol)
	}
	if sig.Params().Len() != contract.paramCount {
		return FormatError("ruraq:kfunc %s has %d parameters; expected %d", contract.symbol, sig.Params().Len(), contract.paramCount)
	}
	if contract.returnsVoid {
		if sig.Results().Len() != 0 {
			return FormatError("ruraq:kfunc %s must not return a value", contract.symbol)
		}
	} else {
		if sig.Results().Len() != 1 {
			return FormatError("ruraq:kfunc %s must return exactly one value", contract.symbol)
		}
		resType := sig.Results().At(0).Type()
		if contract.returnsPointer {
			if _, ok := types.Unalias(resType).Underlying().(*types.Pointer); !ok {
				return FormatError("ruraq:kfunc %s must return a pointer", contract.symbol)
			}
			if contract.resource != "" {
				res, ok := resolveKernelResourceType(resType, packagePath)
				if !ok || res.goTypeName != contract.resource {
					return FormatError("ruraq:kfunc %s return type must be *%s", contract.symbol, contract.resource)
				}
			}
		} else if !types.Identical(types.Unalias(resType), types.Typ[types.Int32]) {
			return FormatError("ruraq:kfunc %s must return int32", contract.symbol)
		}
	}
	if contract.resource != "" && (contract.ownership == kfuncOwnershipBorrow || contract.ownership == kfuncOwnershipRelease || contract.ownership == kfuncOwnershipReleaseSlot || contract.flags&kfRCU != 0) && sig.Params().Len() >= 1 {
		res, ok := resolveKernelResourceType(sig.Params().At(0).Type(), packagePath)
		if !ok || res.goTypeName != contract.resource {
			return FormatError("ruraq:kfunc %s parameter 0 must be *%s", contract.symbol, contract.resource)
		}
	}
	if contract.ownership == kfuncOwnershipInitSlot && sig.Params().Len() == 3 {
		if !isKernelFilePointerType(sig.Params().At(0).Type(), packagePath) {
			return FormatError("ruraq:kfunc %s parameter 0 must be *kernelFile", contract.symbol)
		}
		if !types.Identical(types.Unalias(sig.Params().At(1).Type()), types.Typ[types.Uint32]) {
			return FormatError("ruraq:kfunc %s parameter 1 must be uint32", contract.symbol)
		}
		if !isFileDynptrPointerType(sig.Params().At(2).Type(), packagePath) {
			return FormatError("ruraq:kfunc %s parameter 2 must be *fileDynptr", contract.symbol)
		}
	}
	return nil
}

func collectPackageKfuncImports(pkg *packages.Package, sourcePackagePath string) (map[*types.Func]kfuncImportBinding, error) {
	imports := make(map[*types.Func]kfuncImportBinding)
	visited := make(map[*packages.Package]bool)
	var walk func(p *packages.Package) error
	walk = func(p *packages.Package) error {
		if p == nil || visited[p] {
			return nil
		}
		visited[p] = true
		if p.Types != nil && p.Types.Path() == sourcePackagePath {
			if len(p.Syntax) == 0 {
				if err := loadPackageDirectiveSource(p, nil); err != nil {
					return err
				}
			}
			dirs, err := parsePackageDirectives(p, sourcePackagePath)
			if err != nil {
				return err
			}
			for fn, binding := range dirs.kfuncImports {
				imports[fn] = binding
			}
		}
		for _, dep := range p.Imports {
			if err := walk(dep); err != nil {
				return err
			}
		}
		return nil
	}
	if err := walk(pkg); err != nil {
		return nil, err
	}
	return imports, nil
}

func packageEntryFunctions(pkg *packages.Package, selected, section, sourcePackagePath string) ([]packageEntry, error) {
	directives, err := parsePackageDirectives(pkg, sourcePackagePath)
	if err != nil {
		return nil, err
	}
	var typedEntry programContract
	if section != "" {
		for _, contract := range programContracts() {
			if (contract.trampoline || contract.kind == ebpf.Extension) && contract.acceptsSection(section) {
				typedEntry = contract
				break
			}
		}
	}
	if typedEntry.name != "" && selected == "" && len(directives.entries) == 0 {
		return nil, FormatError("ruraq: BTF function sections require an explicitly selected Go entry")
	}
	scope := pkg.Types.Scope()
	names := scope.Names()
	sort.Strings(names)
	var functions []packageEntry
	for _, name := range names {
		if selected != "" && name != selected {
			continue
		}
		object := scope.Lookup(name)
		function, ok := object.(*types.Func)
		if !ok {
			continue
		}
		if binding, hasDirective := directives.entries[function]; hasDirective {
			if section != "" && !binding.contract.acceptsSection(section) && section != binding.contract.section {
				return nil, sourceError(pkg.Fset, binding.pos, fmt.Sprintf("section %q conflicts with //ruraq:%s on %s", section, binding.directive, name))
			}
			functions = append(functions, packageEntry{function: function, contract: binding.contract})
			continue
		}
		if typedEntry.name != "" {
			return []packageEntry{{function: function, contract: typedEntry}}, nil
		}
		if selected == "" && !function.Exported() {
			continue
		}
		context := entryContext(function, sourcePackagePath)
		if context == "" {
			if name == selected {
				return nil, sourceError(pkg.Fset, function.Pos(), "entry parameter has an unsupported context type")
			}
			continue
		}
		if context == "Tracing" && selected == "" && section == "" {
			functions = append(functions, packageEntry{
				function: function,
				contract: programContract{kind: ebpf.Tracing, name: "tracing", context: "Tracing", contextBTF: "unresolved"},
			})
			continue
		}
		contract, err := inferProgramForFunction(context, section, function, sourcePackagePath)
		if err != nil {
			return nil, wrapSourceError(pkg.Fset, function.Pos(), err)
		}
		contract.explicitUserSection = section != ""
		if err := validateEntrySignature(function, &contract, context, sourcePackagePath); err != nil {
			return nil, wrapSourceError(pkg.Fset, function.Pos(), err)
		}
		functions = append(functions, packageEntry{function: function, contract: contract})
	}
	return functions, nil
}

func inferProgram(context, section string) (programContract, error) {
	if section == "" {
		switch context {
		case "SockAddr":
			return programContract{}, FormatError("SockAddr requires //ruraq:section cgroup/<operation> (for example, cgroup/connect4 or cgroup/bind6)")
		case "Sock":
			return programContract{}, FormatError("Sock requires //ruraq:section cgroup/<operation> (for example, cgroup/sock_create or cgroup/post_bind4)")
		case "SockOpt":
			return programContract{}, FormatError("SockOpt requires //ruraq:section cgroup/getsockopt or cgroup/setsockopt")
		case "LWT":
			return programContract{}, FormatError("LWT requires //ruraq:section lwt_in, lwt_out, lwt_xmit, or lwt_seg6local")
		}
	}
	var all, matching, defaults []programContract
	for _, contract := range programContracts() {
		if contract.context == context {
			all = append(all, contract)
			if section != "" && contract.acceptsSection(section) {
				matching = append(matching, contract)
			}
			if !contract.explicitSection {
				defaults = append(defaults, contract)
			}
		}
	}
	if len(matching) > 1 {
		var exact []programContract
		for _, contract := range matching {
			if contract.section == section {
				exact = append(exact, contract)
			}
		}
		if len(exact) > 0 {
			matching = exact
		}
	}
	if len(matching) == 1 {
		return matching[0], nil
	}
	if section == "" {
		if len(defaults) == 1 {
			return defaults[0], nil
		}
		if len(all) == 1 {
			return all[0], nil
		}
	} else if len(matching) == 0 && len(all) == 1 {
		return programContract{}, FormatError("section %q is incompatible with explicit context %s", section, context)
	}
	return programContract{}, FormatError("entry context %s and ELF section %q do not identify a unique program contract", context, section)
}

func inferProgramForFunction(context, section string, function *types.Func, packagePath string) (programContract, error) {
	if section == "" && context == "TC" {
		signature, ok := function.Type().(*types.Signature)
		if ok && signature.Results().Len() == 1 {
			result := signature.Results().At(0).Type()
			for _, id := range []contractID{contractTC, contractTCXIngress, contractNetkitPrimary} {
				contract, exists := contractByID(id)
				if exists && contract.acceptsResult(result, packagePath) {
					return contract, nil
				}
			}
		}
	}
	if section == "" && context == "CgroupSKB" {
		signature, ok := function.Type().(*types.Signature)
		if ok && signature.Results().Len() == 1 && isRURAQType(signature.Results().At(0).Type(), packagePath, "Verdict") {
			if contract, exists := contractByID(contractCgroupSKBIngress); exists {
				return contract, nil
			}
		}
	}
	if section == "" && context == "SKSKB" {
		signature, ok := function.Type().(*types.Signature)
		if ok && signature.Results().Len() == 1 {
			result := signature.Results().At(0).Type()
			for _, id := range []contractID{contractSkSKBParser, contractSkSKBVerdict} {
				contract, exists := contractByID(id)
				if exists && contract.acceptsResult(result, packagePath) {
					return contract, nil
				}
			}
		}
	}
	return inferProgram(context, section)
}

func entryContext(function *types.Func, sourcePackagePath string) string {
	signature, ok := function.Type().(*types.Signature)
	if !ok || signature.Params().Len() == 0 {
		return ""
	}
	parameter, ok := types.Unalias(signature.Params().At(0).Type()).(*types.Pointer)
	if !ok {
		return ""
	}
	contextType, ok := types.Unalias(parameter.Elem()).(*types.Named)
	if !ok || contextType.Obj() == nil || contextType.Obj().Pkg() == nil || contextType.Obj().Pkg().Path() != sourcePackagePath {
		return ""
	}
	context := contextType.Obj().Name()
	for _, contract := range programContracts() {
		if contract.context == context {
			return context
		}
	}
	if context == "Tracing" {
		return "Tracing"
	}
	return ""
}

func (contract *programContract) ensureKernelBTF() (*btf.Spec, error) {
	if contract.kernelBTF != nil {
		return contract.kernelBTF, nil
	}
	spec, err := contract.btfLoader.Load()
	if err != nil {
		return nil, err
	}
	contract.kernelBTF = spec
	return spec, nil
}

func (contract *programContract) resolveEntryABI() error {
	if contract.contextBTF != "" {
		return contract.resolveBTFContextABI()
	}
	if !contract.trampoline && contract.kind != ebpf.Extension {
		return nil
	}
	if _, err := contract.ensureKernelBTF(); err != nil {
		return err
	}
	if contract.kind == ebpf.StructOps {
		return contract.resolveStructOpsABI()
	}
	target := contract.attachTo
	var proto *btf.FuncProto
	if contract.id == contractBTFTracepoint {
		btfName := "btf_trace_" + target
		typ, err := contract.kernelBTF.AnyTypeByName(btfName)
		if err != nil {
			return WrapError("ruraq: resolve BTF "+contract.name+" target "+btfName, err)
		}
		ptr, ok := btf.UnderlyingType(typ).(*btf.Pointer)
		if !ok {
			return FormatError("ruraq: BTF tracepoint %q (%s) is not a function pointer", target, btfName)
		}
		fp, ok := btf.UnderlyingType(ptr.Target).(*btf.FuncProto)
		if !ok {
			return FormatError("ruraq: BTF tracepoint %q (%s) has no function prototype", target, btfName)
		}
		// Strip the leading synthetic `void *__data` parameter.
		trimmed := *fp
		if len(trimmed.Params) > 0 {
			trimmed.Params = trimmed.Params[1:]
		}
		proto = &trimmed
	} else {
		if contract.kind == ebpf.LSM {
			target = "bpf_lsm_" + target
		}
		var function *btf.Func
		if err := contract.kernelBTF.TypeByName(target, &function); err != nil {
			return WrapError("ruraq: resolve BTF "+contract.name+" target "+target, err)
		}
		var ok bool
		proto, ok = btf.UnderlyingType(function.Type).(*btf.FuncProto)
		if !ok {
			return FormatError("ruraq: %s target %q has no BTF function prototype", contract.name, target)
		}
		if contract.kind == ebpf.Extension {
			if function.Linkage != btf.GlobalFunc {
				return FormatError("ruraq: replacement target %q must be a global BPF function", contract.attachTo)
			}
			if trampolineBasicKind(proto.Return) != contract.result {
				return FormatError("ruraq: replacement target %q must return %s", contract.attachTo, types.Typ[contract.result])
			}
			if len(proto.Params) > len(currentBPF.Subprogram.ArgumentRegisters) {
				return FormatError("ruraq: replacement target %q exceeds the BPF register argument limit", contract.attachTo)
			}
		}
	}
	contract.btfProto = proto
	arguments := make([]btf.Type, 0, len(proto.Params)+1)
	for _, parameter := range proto.Params {
		arguments = append(arguments, parameter.Type)
	}
	if contract.attachType == ebpf.AttachLSMMac {
		if trampolineBasicKind(proto.Return) != types.Int32 {
			return FormatError("ruraq: LSM hook %q must return int32", contract.attachTo)
		}
		// The MAC trampoline adds the previous decision after the hook
		// arguments. A hook's reference BTF excludes this synthetic slot.
		arguments = append(arguments, proto.Return)
	} else if contract.attachType == ebpf.AttachTraceFExit {
		if _, void := btf.UnderlyingType(proto.Return).(*btf.Void); !void {
			arguments = append(arguments, proto.Return)
		}
	}
	if len(arguments) > math.MaxInt16/trampolineSlotSize+1 {
		return FormatError("ruraq: %s target %q exceeds the BPF argument offset range", contract.name, target)
	}
	contract.entryABI = make([]types.BasicKind, len(arguments))
	for index, argument := range arguments {
		contract.entryABI[index] = trampolineBasicKind(argument)
	}
	return nil
}

func (contract *programContract) resolveStructOpsABI() error {
	typeName, memberName, ok := strings.Cut(contract.attachTo, ":")
	if !ok || typeName == "" || memberName == "" {
		return FormatError("ruraq: struct_ops target must identify an operations type and callback member")
	}
	var operations *btf.Struct
	if err := contract.kernelBTF.TypeByName(typeName, &operations); err != nil {
		return WrapError("ruraq: resolve struct_ops type "+typeName, err)
	}
	index := slices.IndexFunc(operations.Members, func(member btf.Member) bool {
		return member.Name == memberName
	})
	if index < 0 {
		return FormatError("ruraq: struct_ops target %q has no callback %q", typeName, memberName)
	}
	member := operations.Members[index]
	const pointerSize = 8
	if member.BitfieldSize != 0 || member.Offset%(pointerSize*8) != 0 ||
		operations.Size < pointerSize || member.Offset.Bytes() > operations.Size-pointerSize {
		return FormatError("ruraq: struct_ops callback %q lies outside an aligned pointer slot", contract.attachTo)
	}
	pointer, ok := btf.As[*btf.Pointer](member.Type)
	if !ok {
		return FormatError("ruraq: struct_ops member %q must be a function pointer", contract.attachTo)
	}
	proto, ok := btf.As[*btf.FuncProto](pointer.Target)
	if !ok {
		return FormatError("ruraq: struct_ops callback %q has no function prototype", contract.attachTo)
	}
	if _, void := btf.UnderlyingType(proto.Return).(*btf.Void); void {
		contract.allowVoidReturn = true
	} else if trampolineBasicKind(proto.Return) != contract.result {
		return FormatError("ruraq: struct_ops callback %q must return %s", contract.attachTo, types.Typ[contract.result])
	}
	contract.btfProto = proto
	contract.entryABI = make([]types.BasicKind, len(proto.Params))
	for i, param := range proto.Params {
		contract.entryABI[i] = trampolineBasicKind(param.Type)
	}
	// The loader matches this member by name against the target operations
	// struct. Its offset in the compact ELF value is independent of that layout.
	contract.structOps = &btf.Struct{Name: typeName, Size: pointerSize, Members: []btf.Member{
		{Name: memberName, Type: pointer},
	}}
	return nil
}

func (contract *programContract) resolveBTFContextABI() error {
	if _, err := contract.ensureKernelBTF(); err != nil {
		return err
	}
	typ, err := contract.kernelBTF.AnyTypeByName(contract.contextBTF)
	if err != nil {
		return WrapError("ruraq: resolve BTF context "+contract.contextBTF, err)
	}
	context, ok := btf.UnderlyingType(typ).(*btf.Struct)
	if !ok {
		return FormatError("ruraq: BTF context %s must denote a struct", contract.contextBTF)
	}
	reads := slices.Clone(contract.contextFields)
	for index, read := range reads {
		if read.member == "" {
			continue
		}
		indexOfMember := slices.IndexFunc(context.Members, func(member btf.Member) bool {
			return member.Name == read.member
		})
		if indexOfMember < 0 {
			return FormatError("ruraq: BTF context %s has no %s member", contract.contextBTF, read.member)
		}
		member := context.Members[indexOfMember]
		integer, ok := btf.UnderlyingType(member.Type).(*btf.Int)
		width := uint32(read.size.Sizeof())
		if !ok || integer.Encoding != btf.Unsigned || integer.Size != width || member.BitfieldSize != 0 {
			return FormatError("ruraq: BTF context %s.%s requires an unsigned %d-byte scalar", contract.contextBTF, read.member, width)
		}
		offset := member.Offset.Bytes()
		if member.Offset%btf.Bits(width*8) != 0 || offset > math.MaxInt16 ||
			offset > context.Size || width > context.Size-offset {
			return FormatError("ruraq: BTF context %s.%s offset %d bits is outside the aligned BPF load range", contract.contextBTF, read.member, member.Offset)
		}
		reads[index].offset = int16(offset)
	}
	contract.contextFields = reads
	return nil
}

func (contract *programContract) bindEntrySignature(signature *types.Signature, sourcePackagePath string) (*entryABIPlan, error) {
	if contract.entryABI == nil {
		return nil, nil
	}
	plan := &entryABIPlan{
		external:      contract.abi,
		priorVerdict:  -1,
		variadicIndex: -1,
		slotCount:     len(contract.entryABI),
		slotKinds:     slices.Clone(contract.entryABI),
	}

	if contract.observes() && signature.Results().Len() != 0 {
		return nil, FormatError("%s entry must have no return value", contract.section)
	}
	switch signature.Results().Len() {
	case 0:
		if !contract.allowVoidReturn {
			return nil, FormatError("%s entry must return %s", contract.name, contract.entryResult())
		}
		plan.result = returnPlan{voidObserver: true, kind: types.Int32}
	case 1:
		if !contract.acceptsResult(signature.Results().At(0).Type(), sourcePackagePath) {
			return nil, FormatError("%s entry must return %s", contract.name, contract.entryResult())
		}
		plan.result = returnPlan{kind: contract.result}
	default:
		return nil, FormatError("%s entry must return %s", contract.name, types.Typ[contract.result])
	}

	paramOffset := 0
	if signature.Params().Len() > 0 && isContextType(signature.Params().At(0).Type(), sourcePackagePath, "Tracing") {
		if contract.kind == ebpf.Extension || contract.kind == ebpf.StructOps {
			return nil, FormatError("%s entry does not accept *ruraq.Tracing", contract.name)
		}
		plan.hasContext = true
		contract.preserveContext = true
		plan.params = append(plan.params, entryParameter{
			sourceIndex: 0,
			slotIndex:   -1,
			role:        paramRoleContext,
			location:    locationContextR1,
			typ:         signature.Params().At(0).Type(),
		})
		paramOffset = 1
	}

	sourceArgCount := signature.Params().Len() - paramOffset
	btfArgCount := len(contract.entryABI)
	rawBTFParams := make([]btf.Type, 0, btfArgCount)
	if contract.btfProto != nil {
		for _, p := range contract.btfProto.Params {
			rawBTFParams = append(rawBTFParams, p.Type)
		}
		if contract.attachType == ebpf.AttachLSMMac {
			rawBTFParams = append(rawBTFParams, contract.btfProto.Return)
		} else if contract.attachType == ebpf.AttachTraceFExit {
			if _, void := btf.UnderlyingType(contract.btfProto.Return).(*btf.Void); !void {
				rawBTFParams = append(rawBTFParams, contract.btfProto.Return)
			}
		}
	}

	allowsPrefix := contract.id == contractFentry || contract.id == contractSleepableFentry ||
		contract.id == contractBTFTracepoint || contract.id == contractFexit || contract.id == contractSleepableFexit
	allowsVariadic := contract.id == contractFentry || contract.id == contractSleepableFentry ||
		contract.id == contractBTFTracepoint

	if signature.Variadic() {
		if !allowsVariadic {
			return nil, FormatError("%s entry does not support variadic parameters", contract.name)
		}
		fixedCount := sourceArgCount - 1
		if fixedCount > btfArgCount {
			return nil, FormatError("%s entry for %q has %d fixed arguments, reference has %d", contract.name, contract.attachTo, fixedCount, btfArgCount)
		}
		for i := 0; i < fixedCount; i++ {
			param, err := bindTrampolineParam(contract, paramOffset+i, i, signature.Params().At(paramOffset+i).Type(), rawBTFParams, sourcePackagePath)
			if err != nil {
				return nil, err
			}
			plan.params = append(plan.params, param)
		}
		variadicIdx := paramOffset + fixedCount
		sliceType, ok := signature.Params().At(variadicIdx).Type().(*types.Slice)
		if !ok {
			return nil, FormatError("variadic parameter must be a slice")
		}
		elemKind := fixedWidthBasicKind(sliceType.Elem())
		if elemKind == types.Invalid {
			return nil, FormatError("%s variadic element type %s is not a supported fixed-width scalar", contract.name, sliceType.Elem())
		}
		remaining := btfArgCount - fixedCount
		for slot := fixedCount; slot < btfArgCount; slot++ {
			want := contract.entryABI[slot]
			if want == types.Invalid || want != elemKind {
				return nil, FormatError("%s variadic parameter expects homogeneous %s tail; slot %d does not match", contract.name, sliceType.Elem(), slot)
			}
		}
		plan.variadicIndex = variadicIdx
		plan.params = append(plan.params, entryParameter{
			sourceIndex:   variadicIdx,
			slotIndex:     fixedCount,
			role:          paramRoleVariadic,
			location:      locationTrampolineSlot,
			typ:           sliceType,
			basicKind:     elemKind,
			variadicCount: remaining,
		})
		contract.abiPlan = plan
		return plan, nil
	}

	if allowsPrefix {
		if sourceArgCount > btfArgCount {
			return nil, FormatError("%s entry for %q accepts at most %d BTF arguments; got %d", contract.name, contract.attachTo, btfArgCount, sourceArgCount)
		}
	} else if sourceArgCount != btfArgCount {
		return nil, FormatError("%s entry for %q requires %d BTF arguments", contract.name, contract.attachTo, btfArgCount)
	}

	for i := 0; i < sourceArgCount; i++ {
		param, err := bindTrampolineParam(contract, paramOffset+i, i, signature.Params().At(paramOffset+i).Type(), rawBTFParams, sourcePackagePath)
		if err != nil {
			return nil, err
		}
		if contract.attachType == ebpf.AttachLSMMac && i == btfArgCount-1 {
			param.role = paramRolePriorVerdict
			plan.priorVerdict = paramOffset + i
		} else if contract.attachType == ebpf.AttachTraceFExit && contract.btfProto != nil && i == len(contract.btfProto.Params) {
			param.role = paramRoleTargetResult
		}
		plan.params = append(plan.params, param)
	}

	contract.abiPlan = plan
	return plan, nil
}

func bindTrampolineParam(contract *programContract, sourceIndex, slotIndex int, got types.Type, rawBTFParams []btf.Type, sourcePackagePath string) (entryParameter, error) {
	loc := locationTrampolineSlot
	if contract.kind == ebpf.Extension {
		loc = locationDirectRegister
	}
	var refType btf.Type
	if slotIndex < len(rawBTFParams) {
		refType = rawBTFParams[slotIndex]
	}
	for _, proj := range [...]struct {
		pkgPath    string
		goName     string
		structName string
	}{
		{sourcePackagePath, "Task", "task_struct"},
		{sourcePackagePath, "Socket", "socket"},
		{"golang.org/x/sys/unix", "RawSockaddr", "sockaddr"},
		{sourcePackagePath, "BinaryParameters", "linux_binprm"},
	} {
		if isNamedPointerType(got, proj.pkgPath, proj.goName) {
			if refType == nil || !isBTFStructPointerNamed(refType, proj.structName) {
				return entryParameter{}, FormatError("%s entry for %q argument %d is *%s, but reference BTF is not struct %s *", contract.name, contract.attachTo, slotIndex+1, proj.goName, proj.structName)
			}
			return entryParameter{
				sourceIndex:   sourceIndex,
				slotIndex:     slotIndex,
				role:          paramRoleArgument,
				location:      loc,
				typ:           got,
				reference:     refType,
				kernelPointer: proj.goName,
				nullable:      true,
			}, nil
		}
	}
	if rootName, projectionType := kernelTypeRootName(got, sourcePackagePath); projectionType {
		if refType == nil || !isBTFStructPointerNamed(refType, rootName) {
			return entryParameter{}, FormatError("%s entry for %q argument %d is a KernelType projection of %s, but reference BTF does not supply struct %s *", contract.name, contract.attachTo, slotIndex+1, rootName, rootName)
		}
		sizes := types.SizesFor("gc", "amd64")
		projection, err := kernelProjectionFromGoType(got, sourcePackagePath, sizes)
		if err != nil {
			return entryParameter{}, err
		}
		if err := resolveKernelProjectionFromReference(projection, refType); err != nil {
			return entryParameter{}, err
		}
		return entryParameter{
			sourceIndex:   sourceIndex,
			slotIndex:     slotIndex,
			role:          paramRoleArgument,
			location:      loc,
			typ:           got,
			reference:     refType,
			kernelPointer: projection.GoName,
			projection:    projection,
			nullable:      true,
		}, nil
	}
	want := contract.entryABI[slotIndex]
	if want == types.Invalid {
		return entryParameter{}, FormatError("ruraq: %s target %q slot %d requires an unsupported BTF argument type", contract.name, contract.attachTo, slotIndex)
	}
	gotKind := fixedWidthBasicKind(got)
	if gotKind != want {
		return entryParameter{}, FormatError("%s entry for %q argument %d has type %s, want %s", contract.name, contract.attachTo, slotIndex+1, got, types.Typ[want])
	}
	return entryParameter{
		sourceIndex: sourceIndex,
		slotIndex:   slotIndex,
		role:        paramRoleArgument,
		location:    loc,
		typ:         got,
		basicKind:   want,
		reference:   refType,
	}, nil
}

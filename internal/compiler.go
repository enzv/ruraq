// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	stdcontext "context"
	"encoding/binary"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"io"
	logslog "log/slog"
	"maps"
	"math"
	"math/big"
	"os"
	pathpkg "path"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/tools/go/analysis"

	"ruraq.dev/internal/bpf"
	"ruraq.dev/internal/check"
	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/loader"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
)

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
type BackendMetrics = bpf.BackendMetrics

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
	return compiler.compileObjectWithMetrics(path, entry, kind, opts)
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
	if loaded.Root == nil || loaded.Root.Types == nil {
		return programContract{}, false, FormatError("ruraq: source package has incomplete type information")
	}
	function, ok := loaded.Root.Types.Scope().Lookup(entry).(*types.Func)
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
	contract               programContract
	program                *ebpf.ProgramSpec
	maps                   map[string]*ebpf.MapSpec
	mapResources           map[string]mapResource
	dataSections           []objectDataSection
	functionSymbols        []string
	backendMetrics         []backendMetrics
	includeBTF             bool
	coreRelocations        []coreRelocation
	btfTypes               []btf.Type
	btfSources             map[string]btfSourceLocation
	async                  *asyncCompilation
	channels               *channelCompilation
	dynamicObjects         *dynamicObjectCompilation
	arena                  *arenaCompilation
	hasExportedSubprograms bool
	hasEmbeddedData        bool
	reachedStdlib          []string
	moduleIR               *ModuleIR
	effectSummaries        map[*FunctionIR]EffectSummary
	escapeSummaries        map[*FunctionIR]EscapeSummary
	resourcePlan           *resourcePlan
	globals                *globalLayout
	sourceFiles            []string
	slogSites              []SlogSite
}

func skbDynptrBTF() *btf.Func {
	return &btf.Func{Name: "bpf_dynptr_from_skb", Linkage: btf.ExternFunc, Type: &btf.FuncProto{
		Return: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
		Params: []btf.FuncParam{
			{Name: "s", Type: &btf.Pointer{Target: &btf.Struct{Name: "__sk_buff"}}},
			{Name: "flags", Type: &btf.Int{Name: "u64", Size: 8}},
			{Name: "ptr__uninit", Type: &btf.Pointer{Target: &btf.Struct{Name: "bpf_dynptr"}}},
		}}}
}

func compileBTFTypes(dynamicObjects *dynamicObjectCompilation, arena *arenaCompilation, async *asyncCompilation, channels *channelCompilation, instructions asm.Instructions, usesIterNum bool) []btf.Type {
	types := asyncKfuncBTFTypes(async)
	types = append(types, channelKfuncBTFTypes(channels)...)
	if usesIterNum {
		types = append(types, bpf.IterNumKfuncBTFTypes()...)
	}
	for _, kfunc := range obj.ReferencedKfuncNames(instructions) {
		if kfunc == "bpf_dynptr_from_skb" {
			types = append(types, skbDynptrBTF())
			break
		}
	}
	if dynamicObjects != nil {
		types = append(types, dynamicObjectKfuncBTFTypes()...)
		if dynamicObjects.HasTaskOwnership {
			types = append(types, taskOwnershipBTFTypes()...)
		}
		if dynamicObjects.HasKernelSocket {
			types = append(types, ksockKfuncBTFTypes()...)
		}
		if dynamicObjects.HasFragmentReader {
			types = append(types, fragmentDynptrBTF())
		}
		if dynamicObjects.HasFileReader {
			types = append(types, fileDynptrKfuncBTFTypes()...)
		}
		if dynamicObjects.HasRCU {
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
		if !resource.DataSection {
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
		Name:        section.Name,
		DataSection: true,
		Kind:        ebpf.Array,
		KeySize:     4,
		ValueSize:   int(sectionSize(section)),
		MaxEntries:  1,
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
	if len(loaded.Loaded) != 1 || loaded.Root == nil {
		return nil, FormatError("ruraq: source file does not identify one package")
	}
	pkg := loaded.RootSource()
	if !containsCompiledGoFile(pkg.CompiledGoFiles, absPath) {
		return nil, sourceFileContextError(absPath, "requested source file is excluded by the current build context")
	}
	if err := loaded.CollectUnconditionalPackageErrors(); err != nil {
		return nil, err
	}
	if pkg.Types == nil || pkg.TypesInfo == nil || pkg.Fset == nil {
		return nil, FormatError("ruraq: package loader returned incomplete type information")
	}
	if err := validateKernelProjectionDeclarations(pkg.Types, pkg.Fset, compiler.sourcePackagePath); err != nil {
		return nil, err
	}
	packageSources := make(sourcePackageMap, len(loaded.Sources))
	for k, v := range loaded.Sources {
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
		if err := loaded.CollectPackageErrors(); err != nil {
			return nil, err
		}
		return nil, FormatError("ruraq: entry %q is not declared in %q", entry, path)
	}
	if pkg.Name == "main" && entry == "main" {
		return nil, sourceError(pkg.Fset, selected.Pos(), "Go main function is a userspace process entry, not a BPF hook entry")
	}
	if _, ok := packageSources[pkg.Types].FileGoVersion(selectedFile); !ok {
		return nil, FormatError("ruraq: package loader returned no Go version for the selected source file")
	}
	directives, err := parsePackageDirectives(pkg, compiler.sourcePackagePath)
	if err != nil {
		return nil, err
	}
	object, ok := pkg.TypesInfo.Defs[selected.Name].(*types.Func)
	if !ok || object.Pkg() != pkg.Types {
		if err := loaded.CollectPackageErrors(); err != nil {
			return nil, err
		}
		return nil, FormatError("ruraq: entry %q is not a package-level function", entry)
	}
	if err := loaded.CheckReachableErrors([]*types.Func{object}); err != nil {
		return nil, err
	}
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
	if contract.id == contractExportLibrary {
		if err := validateExportLibrarySignature(object, &contract, pkg.TypesSizes, compiler.sourcePackagePath); err != nil {
			return nil, wrapSourceError(pkg.Fset, selected.Pos(), err)
		}
		includeBTF = true
	} else if err := validateEntrySignature(object, &contract, context, compiler.sourcePackagePath); err != nil {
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
	preInlineStdlib := collectPreInlineStdlib(moduleIR)
	irMutated := false
	if foldReflectTypeForIR(moduleIR, pkg.TypesSizes) > 0 {
		preInlineStdlib["reflect"] = struct{}{}
		irMutated = true
	}
	if refineInlineSubprogramsIR(moduleIR, inlineEntrySet, pkg.TypesSizes) > 0 {
		irMutated = true
	}
	if foldReflectTypeForIR(moduleIR, pkg.TypesSizes) > 0 {
		preInlineStdlib["reflect"] = struct{}{}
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
	if err := addScratchpadMaps(scratchpads, resources, mapSpecs); err != nil {
		return nil, err
	}
	dynamicObjects, err := planDynamicObjectOwnership(moduleIR, resources, compiler.sourcePackagePath, implicitMapBTF)
	if err != nil {
		return nil, err
	}
	if dynamicObjects != nil && (dynamicObjects.HasKernelSocket || dynamicObjects.HasFileReader || dynamicObjects.HasRCU) {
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
		if dynamicObjects.HasKernelSocket {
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
			dynamicObjects.KsockLayout = layout
			for _, fnPlan := range dynamicObjects.FunctionIRs {
				fnPlan.KsockLayout = layout
			}
		}
		if dynamicObjects.HasFileReader {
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
			dynamicObjects.FileLayout = fileLayout
			for _, fnPlan := range dynamicObjects.FunctionIRs {
				fnPlan.FileLayout = fileLayout
			}
		}
		if dynamicObjects.HasRCU {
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
	globalSections := globalData.SectionsForUsedGlobals()
	async, err := compileAsyncSitesIR(moduleIR, packageSources, compiler.sourcePackagePath, kind, resources, mapSpecs)
	if err != nil {
		return nil, err
	}
	if len(async.Sites) != 0 {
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
		analysis.FunctionParameterIR = moduleIR.FunctionParameterIR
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
			if equalParameterSliceProofsIR(analysisBefore.ParameterSliceProofsIR, parameterProofs[functionIR]) &&
				maps.Equal(analysisBefore.KernelParametersIR, kernelProofs[functionIR]) {
				continue
			}
			functionPackage := functionIR.Source
			analysis, err := newFunctionAnalysisIR(functionIR, compiler.sourcePackagePath, functionPackage.TypesSizes, functionPackage.TypesInfo, effectSummaries, parameterProofs[functionIR], kernelProofs[functionIR], moduleIR.InterfaceParamIR, globalData)
			if err != nil {
				return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, wrapSourceError(functionPackage.Fset, functionIR.Pos, err))
			}
			analysis.FunctionParameterIR = moduleIR.FunctionParameterIR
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
		for function, consumed := range slog.Consumed() {
			analysis := analysesIR[function]
			if analysis == nil {
				return nil, FormatError("ruraq: slog analysis is missing for %s", function.RelName)
			}
			for instruction := range consumed {
				analysis.OmittedRangeInstrsIR[instruction] = true
			}
		}
		if err := slog.AddResources(resources, mapSpecs, toMIRSources(packageSources)); err != nil {
			return nil, err
		}
		globalSections, err = slog.MergeDataSections(globalSections)
		if err != nil {
			return nil, err
		}
		includeBTF = true
	}
	if err := addGlobalLayoutMaps(mapSpecs, resources, globalSections); err != nil {
		return nil, err
	}
	var omittedStringInstructions map[*InstructionIR]bool
	if slog != nil {
		omittedStringInstructions = make(map[*InstructionIR]bool)
		for _, instructions := range slog.StringLiteralOmissions() {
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
	channels, err := compileChannelsIR(moduleIR, packageSources, compiler.sourcePackagePath, kind, resources, mapSpecs, analysesIR, goMaps.Persistent())
	if err != nil {
		return nil, err
	}
	if err := planModuleIterNumLoops(moduleIR, analysesIR, contract, callPathsIR, packageSources, compiler.sourcePackagePath); err != nil {
		return nil, err
	}
	if moduleIR.UsesIterNum {
		// Open-coded bpf_iter_num kfuncs require .BTF extern declarations.
		includeBTF = true
	}
	if hasUserMapResources(resources) && !allowMaps {
		return nil, FormatError("ruraq: entry depends on eBPF maps; use CompileCollection")
	}
	implicitBTF := implicitMapBTF && !includeBTF && (hasUserMapResources(resources) || globalData.HasUsedGlobals())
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
	includeFunctionBTF := len(async.Sites) != 0 || hasExportedSubprograms || includeBTF || (implicitBTF && bpfFunctionMetadataCompatibleIR(moduleIR.Functions, compiler.sourcePackagePath))
	functionSetIR := functionSetIR(moduleIR)
	plannedResources, err := PlanModuleResources(moduleIR, kind, channels, async, mapSpecs, goMaps)
	if err != nil {
		return nil, err
	}
	if err := populateCallSiteIRPlans(moduleIR, plannedResources.FunctionPlans); err != nil {
		return nil, err
	}
	for _, functionIR := range moduleIR.Functions {
		if functionIR == nil {
			return nil, FormatError("ruraq: resource plan contains a nil function")
		}
		if err := recordFunctionAnalysis(plannedResources, functionIR, analysesIR[functionIR], channels); err != nil {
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
		functionPlan := plannedResources.FunctionPlans[functionIR]
		analysisStarted := time.Now()
		if err := validateFunctionSemanticsIR(moduleIR, functionIR, resources, compiler.sourcePackagePath, functionSetIR, functionPackage.Fset, contract, enableCORE, functionPlan.Ownership != nil, analysis, async, channels, goMaps, &functionPlan, globalData); err != nil {
			return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
		}
		logger := compiler.log(PhaseAnalyze)
		if logger.Enabled(stdcontext.Background(), logslog.LevelDebug) {
			logger.Debug("pass done", "pass", "semantic", "entry", entry, "duration_ms", time.Since(analysisStarted).Milliseconds())
		}
	}
	if globalData.HasUsedGlobals() && !allowMaps {
		global := firstUsedAnyGlobalIR(globalData.UsedIR, compiler.sourcePackagePath)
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
	orderedFunctionSymbols := make([]string, 0, len(moduleIR.Functions)+len(async.Sites))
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
	usesIterNum := moduleIR.UsesIterNum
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
			Contract:       toContractView(contract),
			CoreEnabled:    enableCORE,
			CallSymbols:    functionIRSymbols,
			FunctionPlans:  plannedResources.FunctionPlans,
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
			IterNumLoops:   moduleIR.FunctionIterNumLoops(functionIR),
		})
		if err != nil {
			return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
		}
		regallocLogger := compiler.log(PhaseRegalloc)
		if regallocLogger.Enabled(stdcontext.Background(), logslog.LevelDebug) {
			regallocLogger.Debug("registers allocated", "func", functionIR.Name, "stack_bytes", backend.FrameBytes(), "spills", backend.SpillCount(), "duration_ms", time.Since(regallocStarted).Milliseconds())
		}
		backend.SetIRFunction(functionIR)
		backend.SetGlobals(globalData)
		lowerStarted := time.Now()
		functionInstructions, err := backend.Lower()
		if err != nil {
			return nil, withCallPathIR(callPathsIR[functionIR], packageSources, compiler.sourcePackagePath, err)
		}
		if backend.UsesIterNum() {
			usesIterNum = true
		}
		lowerLogger := compiler.log(PhaseLower)
		if lowerLogger.Enabled(stdcontext.Background(), logslog.LevelDebug) {
			lowerLogger.Debug("function lowered", "func", functionIR.Name, "insns", len(functionInstructions), "maps", len(resources), "duration_ms", time.Since(lowerStarted).Milliseconds())
		}
		functionPlan := plannedResources.FunctionPlans[functionIR]
		functionPlan.RequiredCapabilities = RequirementsForProgram(&ebpf.ProgramSpec{Instructions: functionInstructions}, nil)
		plannedResources.FunctionPlans[functionIR] = functionPlan
		if collectMetrics {
			measuredBackendMetrics = append(measuredBackendMetrics, backend.FinishMetrics(symbol, functionInstructions))
		}
		if err := plannedResources.RecordFunctionUsage(functionIR, backend.FrameBytes(), len(functionInstructions)); err != nil {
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
				functionPlan, ok := plannedResources.FunctionPlans[functionIR]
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
			if contract.id == contractExportLibrary {
				if index == 0 {
					metadata.Name = contract.entryLabel
					metadata.Linkage = btf.GlobalFunc
				} else {
					metadata.Linkage = btf.StaticFunc
				}
			} else if index != 0 {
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
			if len(async.Sites) != 0 && (abi == nil || abi.Kind == RegABI) {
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
				if index != 0 && async.FailureFunctionsIR[functionIR] {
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
		allCoreRelocations = append(allCoreRelocations, backend.CORERelocations()...)
		if len(instructions) > maxProgramInstructions {
			return nil, sourceError(functionPackage.Fset, functionIR.Pos, fmt.Sprintf("generated program exceeds %d instructions", maxProgramInstructions))
		}
	}
	for _, site := range async.Sites {
		callback, err := lowerAsyncCallback(site, functionIRSymbols[site.TargetIR])
		if err != nil {
			pkg := site.ParentIR.Source
			return nil, wrapSourceError(pkg.Fset, site.Position(), err)
		}
		callback[0] = btf.WithFuncMetadata(callback[0], asyncCallbackMetadata(site))
		instructions = append(instructions, callback...)
		orderedFunctionSymbols = append(orderedFunctionSymbols, site.CallbackSymbol)
		if includeBTF || implicitBTF {
			pkg := site.ParentIR.Source
			functionIR := site.ParentIR
			if functionIR == nil {
				return nil, FormatError("ruraq: async callback source is missing from compiler IR")
			}
			source, err := sourceLocationForBTF(functionIR, pkg.Fset)
			if err != nil {
				return nil, wrapSourceError(pkg.Fset, site.Position(), err)
			}
			btfSources[site.CallbackSymbol] = source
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
	if contract.id == contractExportLibrary {
		program.Name = contract.entryLabel
		program.Type = ebpf.UnspecifiedProgram
		program.SectionName = ".text"
	} else if contract.kind == ebpf.RawTracepoint || contract.kind == ebpf.RawTracepointWritable {
		program.SectionName = contract.section
		program.AttachTo = contract.attachTo
	}
	slogSites := slog.Sites()
	return &compileResult{
		contract:               contract,
		program:                program,
		maps:                   mapSpecs,
		mapResources:           resources,
		dataSections:           dataSections,
		functionSymbols:        orderedFunctionSymbols,
		backendMetrics:         measuredBackendMetrics,
		includeBTF:             includeBTF || implicitBTF || usesIterNum,
		coreRelocations:        allCoreRelocations,
		btfTypes:               compileBTFTypes(dynamicObjects, arena, async, channels, instructions, usesIterNum),
		btfSources:             btfSources,
		async:                  async,
		channels:               channels,
		dynamicObjects:         dynamicObjects,
		arena:                  arena,
		hasExportedSubprograms: hasExportedSubprograms,
		hasEmbeddedData:        hasUsedEmbeddedGlobals(globalData, packageSources),
		reachedStdlib:          collectCompileResultStdlib(preInlineStdlib, moduleIR, resources, globalData, async, dynamicObjects, slogSites, instructions),
		moduleIR:               moduleIR,
		effectSummaries:        regionEffects,
		escapeSummaries:        escapeSummaries,
		resourcePlan:           plannedResources,
		globals:                globalData,
		sourceFiles:            inputSourceFiles,
		slogSites:              slogSites,
	}, nil
}

const classicMaxLoopIterations = 4096

func planModuleIterNumLoops(
	module *ModuleIR,
	analyses map[*FunctionIR]*functionAnalysis,
	contract programContract,
	callPaths map[*FunctionIR][]*FunctionIR,
	sources sourcePackageMap,
	sourcePackagePath string,
) error {
	if module == nil {
		return nil
	}
	var explicitBTF *btf.Spec
	if contract.btfLoader != nil {
		explicitBTF = contract.btfLoader.Explicit
	}
	if explicitBTF != nil {
		if check.HasIterNumBTF(explicitBTF, contract.kind) {
			if err := check.PlanIterNumLoopsIR(module, analyses, explicitBTF, contract.kind); err != nil {
				return err
			}
		}
		return rejectUnfeasibleClassicLoops(module, analyses, callPaths, sources, sourcePackagePath)
	}

	// Without an explicit -kernel-btf target, preserve classic portable lowering
	// for loops within classic verifier bounds (preserving Linux 5.15/6.1
	// portability and byte parity). Lazily probe host BTF only when a loop
	// exceeds classic bounds.
	if err := rejectUnfeasibleClassicLoops(module, analyses, callPaths, sources, sourcePackagePath); err == nil {
		return nil
	}
	if contract.btfLoader != nil {
		if hostBTF, loadErr := contract.btfLoader.Load(); loadErr == nil && check.HasIterNumBTF(hostBTF, contract.kind) {
			if err := check.PlanIterNumLoopsIR(module, analyses, hostBTF, contract.kind); err != nil {
				return err
			}
		}
	}
	return rejectUnfeasibleClassicLoops(module, analyses, callPaths, sources, sourcePackagePath)
}

func rejectUnfeasibleClassicLoops(
	module *ModuleIR,
	analyses map[*FunctionIR]*functionAnalysis,
	callPaths map[*FunctionIR][]*FunctionIR,
	sources sourcePackageMap,
	sourcePackagePath string,
) error {
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		var analysis *functionAnalysis
		if analyses != nil {
			analysis = analyses[fn]
		}
		candidates, err := check.PlanFunctionIterNumLoopsIR(fn, analysis, true)
		if err != nil {
			return err
		}
		for header, loop := range candidates {
			if module.IterNumLoops != nil && module.IterNumLoops[header] != nil {
				continue
			}
			maxIters, ok := iterNumLoopMaxIterations(fn, loop, analysis)
			if !ok || maxIters <= classicMaxLoopIterations {
				continue
			}
			pos := fn.Pos
			if loop.CondInst != nil && loop.CondInst.Position != token.NoPos {
				pos = loop.CondInst.Position
			} else if header != nil && len(header.Instructions) > 0 && header.Instructions[0].Position != token.NoPos {
				pos = header.Instructions[0].Position
			}
			var fset *token.FileSet
			if fn.Source != nil {
				fset = fn.Source.Fset
			}
			msg := fmt.Sprintf("loop exceeds classic BPF verifier bound (up to %d iterations); use a constant bound <= %d or provide Linux >= 6.4 -kernel-btf for bpf_iter_num", maxIters, classicMaxLoopIterations)
			return withCallPathIR(callPaths[fn], sources, sourcePackagePath, sourceError(fset, pos, msg))
		}
	}
	return nil
}

func iterNumLoopMaxIterations(fn *FunctionIR, loop *mir.IterNumLoop, analysis *functionAnalysis) (int64, bool) {
	if fn == nil || loop == nil || loop.Header == nil || len(loop.Header.Instructions) == 0 {
		return 0, false
	}
	headerTerm := loop.Header.Instructions[len(loop.Header.Instructions)-1]
	startMin, _, startOK := iterNumValueBound(fn, loop.Start, headerTerm, loop.Preheader, analysis)
	_, endMax, endOK := iterNumValueBound(fn, loop.End, headerTerm, loop.Preheader, analysis)
	if !startOK || !endOK {
		return 0, false
	}
	effEnd := endMax
	if loop.EndInclusive {
		effEnd++
	}
	iters := effEnd - startMin
	if iters < 0 {
		return 0, true
	}
	return iters, true
}

func iterNumValueBound(fn *FunctionIR, id ValueID, headerTerm *InstructionIR, preheader *BlockIR, analysis *functionAnalysis) (int64, int64, bool) {
	if c, ok := mir.ConstantInt64(fn, id); ok {
		return c, c, true
	}
	var lo, hi int64
	haveRange := false
	tighten := func(rMin, rMax int64) {
		if !haveRange {
			lo, hi, haveRange = rMin, rMax, true
			return
		}
		if rMin > lo {
			lo = rMin
		}
		if rMax < hi {
			hi = rMax
		}
	}
	if analysis != nil {
		var checkInsts []*InstructionIR
		if headerTerm != nil {
			checkInsts = append(checkInsts, headerTerm)
		}
		if preheader != nil && len(preheader.Instructions) > 0 {
			checkInsts = append(checkInsts, preheader.Instructions[len(preheader.Instructions)-1])
		}
		for _, inst := range checkInsts {
			state, exists := analysis.StateBeforeIR[inst]
			if !exists {
				continue
			}
			r := mir.RangeOfValueIR(fn, id, state)
			if r.Min != nil && r.Max != nil && r.Min.IsInt64() && r.Max.IsInt64() {
				tighten(r.Min.Int64(), r.Max.Int64())
			}
		}
	}
	if val := fn.Value(id); val != nil {
		if r := mir.FullRange(val.Type); r.Min != nil && r.Max != nil && r.Min.IsInt64() && r.Max.IsInt64() {
			tighten(r.Min.Int64(), r.Max.Int64())
		}
		if val.Def != nil {
			switch val.Def.Operation {
			case mir.OpBinOp:
				if val.Def.Token == token.AND && len(val.Def.Args) == 2 {
					if m, ok := mir.ConstantInt64(fn, val.Def.Args[1]); ok && m >= 0 {
						tighten(0, m)
					} else if m, ok := mir.ConstantInt64(fn, val.Def.Args[0]); ok && m >= 0 {
						tighten(0, m)
					}
				}
			case mir.OpConvert, mir.OpChangeType:
				if len(val.Def.Args) == 1 {
					if src := fn.Value(val.Def.Args[0]); src != nil {
						if r := mir.FullRange(src.Type); r.Min != nil && r.Max != nil && r.Min.IsInt64() && r.Max.IsInt64() && r.Min.Int64() >= 0 {
							tighten(r.Min.Int64(), r.Max.Int64())
						}
					}
				}
			}
		}
	}
	if !haveRange || lo > hi {
		return 0, 0, false
	}
	return lo, hi, true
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
				for _, target := range instruction.Call.ExternalTargets {
					if xdpFragmentReaderExternal(target) {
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
		return wrapSourceError(fset, pos, FormatError("explicit //ruraq:section %s conflicts with nonlinear ReadAt access; remove the directive or use the matching xdp.frags section", contract.section))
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

func xdpFragmentReaderSignature(name, packagePath string, signature *types.Signature, _ *types.Func) bool {
	if name != "ReadAt" || signature == nil || signature.Recv() == nil ||
		signature.Params().Len() != 2 || signature.Results().Len() != 2 ||
		!isContextType(signature.Recv().Type(), packagePath, "XDP") {
		return false
	}
	buffer, ok := types.Unalias(signature.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buffer.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(signature.Params().At(1).Type()), types.Typ[types.Int64]) &&
		types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Typ[types.Int]) &&
		isErrorType(signature.Results().At(1).Type())
}

// PackageObject is an ELF object compiled from one or more supported package entries.
type PackageObject struct {
	PackagePath  string
	PackageName  string
	PackageDir   string
	IsMainModule bool
	Library      bool
	SourceFiles  []string
	Entry        string
	ProgramType  ebpf.ProgramType
	Programs     []PackageObjectProgram
	Maps         []string
	Features     []string
	Stdlib       []string
	Object       []byte
}

// PackageObjectProgram describes one independently loadable program in a package ELF.
type PackageObjectProgram struct {
	Entry        string
	ProgramType  ebpf.ProgramType
	Section      string
	Instructions int
}

// Directives returns a sorted list of supported //ruraq:* directive names.
func Directives() []string {
	return []string{"export", "kfunc", "map", "section", "structopstable"}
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
	"raw_tp/",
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
	contractExportLibrary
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

var (
	programContractsOnce   sync.Once
	cachedProgramContracts []programContract
	cachedContractViews    []mir.ContractView
)

func initProgramContracts() {
	programContractsOnce.Do(func() {
		cachedProgramContracts = buildProgramContracts()
		cachedContractViews = make([]mir.ContractView, len(cachedProgramContracts))
		for i, c := range cachedProgramContracts {
			cachedContractViews[i] = toContractView(c)
		}
	})
}

func programContracts() []programContract {
	initProgramContracts()
	return cachedProgramContracts
}

func programContractViews() []mir.ContractView {
	initProgramContracts()
	return cachedContractViews
}

func buildProgramContracts() []programContract {
	ptRegsRet := []contextFieldRead{
		{Method: "ReturnValue", Member: "ax", Size: asm.DWord},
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
			contextFields:   []contextFieldRead{{Method: "SamplePeriod", Member: "sample_period", Size: asm.DWord}},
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
			id: contractRawTracepoint, kind: ebpf.RawTracepoint, name: "raw_tracepoint", context: "RawTracepoint",
			contextClass: contextRawTracepoint, result: types.Int32, returns: returnAny, bindingMode: "runtime",
			section: "raw_tp", entryLabel: "raw tracepoint", opaqueContext: true, preserveContext: true,
			target: targetIdentity{kind: targetRawTracepoint, runtimeBound: true},
		},
		{
			id: contractRawTestFinish, kind: ebpf.RawTracepointWritable, name: "raw_tracepoint_writable", context: "RawTracepoint",
			contextClass: contextRawTracepointWritable, result: types.Int32, returns: returnAny, bindingMode: "closed",
			section: "raw_tp.w/bpf_test_finish", attachTo: "bpf_test_finish",
			entryLabel:    "writable raw tracepoint",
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
			contextFields: []contextFieldRead{{Method: "Sample", Size: asm.Word}},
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
	case ebpf.LWTIn, ebpf.LWTOut, ebpf.LWTSeg6Local:
		return map[int64]int32{
			verdictPass: 0,
			verdictDrop: 2,
		}
	case ebpf.LWTXmit:
		return map[int64]int32{
			verdictPass:     0,
			verdictDrop:     2,
			verdictRedirect: 7,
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
	case ebpf.XDP, ebpf.SchedCLS, ebpf.SchedACT, ebpf.Netfilter,
		ebpf.LWTIn, ebpf.LWTOut, ebpf.LWTXmit, ebpf.LWTSeg6Local:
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

func exportLibraryContract(symbol string) programContract {
	return programContract{
		id:              contractExportLibrary,
		kind:            ebpf.Extension,
		name:            "export",
		section:         ".text",
		bindingMode:     "static",
		allowVoidReturn: true,
		entryLabel:      symbol,
	}
}

func isExportFixedMemoryType(typ types.Type, sourcePackagePath string, seen map[types.Type]bool) bool {
	if typ == nil {
		return false
	}
	typ = types.Unalias(typ)
	if seen[typ] {
		return false
	}
	if named, ok := typ.(*types.Named); ok && namedContextType(named, sourcePackagePath) {
		return false
	}
	if bpfScalarType(typ) {
		return true
	}
	seen[typ] = true
	defer delete(seen, typ)
	switch underlying := typ.Underlying().(type) {
	case *types.Array:
		if underlying.Len() == 0 {
			return true
		}
		return isExportFixedMemoryType(underlying.Elem(), sourcePackagePath, seen)
	case *types.Struct:
		if check.IsSyncMutexType(typ) {
			return false
		}
		for index := range underlying.NumFields() {
			field := underlying.Field(index)
			ft := types.Unalias(field.Type())
			if named, ok := ft.(*types.Named); ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
				named.Obj().Pkg().Path() == "structs" && named.Obj().Name() == "HostLayout" {
				continue
			}
			if field.Name() == "_" {
				if st, ok := ft.Underlying().(*types.Struct); ok && st.NumFields() == 0 {
					continue
				}
				if arr, ok := ft.Underlying().(*types.Array); ok && arr.Len() == 0 {
					continue
				}
			}
			if !isExportFixedMemoryType(field.Type(), sourcePackagePath, seen) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func validateExportLibrarySignature(function *types.Func, contract *programContract, sizes types.Sizes, sourcePackagePath string) error {
	signature, ok := function.Type().(*types.Signature)
	if !ok || signature.Recv() != nil || signature.TypeParams().Len() != 0 {
		return FormatError("ruraq:export %q must be a non-generic function without a receiver", contract.entryLabel)
	}
	if signature.Variadic() {
		return FormatError("ruraq:export %q does not support variadic parameters", contract.entryLabel)
	}
	params := signature.Params()
	maxArgs := len(currentBPF.Subprogram.ArgumentRegisters)
	if params.Len() > maxArgs {
		return FormatError("ruraq:export %q has %d parameters; BPF global functions accept at most %d arguments", contract.entryLabel, params.Len(), maxArgs)
	}
	plan := &entryABIPlan{
		external:      externalABIDirectRegister,
		priorVerdict:  -1,
		variadicIndex: -1,
		slotCount:     params.Len(),
		params:        make([]entryParameter, 0, params.Len()),
	}
	for index := range params.Len() {
		paramType := params.At(index).Type()
		if bpfScalarType(paramType) {
			basic, _ := types.Unalias(paramType).Underlying().(*types.Basic)
			plan.params = append(plan.params, entryParameter{
				sourceIndex: index,
				slotIndex:   index,
				role:        paramRoleArgument,
				location:    locationDirectRegister,
				typ:         paramType,
				basicKind:   basic.Kind(),
			})
			continue
		}
		if ptr, ok := types.Unalias(paramType).(*types.Pointer); ok {
			elem := types.Unalias(ptr.Elem())
			if isExportFixedMemoryType(elem, sourcePackagePath, make(map[types.Type]bool)) &&
				sizes != nil && sizes.Sizeof(elem) > 0 && sizes.Sizeof(elem) <= maxScratchpadValueSize {
				plan.params = append(plan.params, entryParameter{
					sourceIndex: index,
					slotIndex:   index,
					role:        paramRoleArgument,
					location:    locationDirectRegister,
					typ:         paramType,
				})
				continue
			}
		}
		return FormatError("ruraq:export %q parameter %d (%s) is not a supported BPF global function argument (want scalar or pointer to fixed-layout memory)", contract.entryLabel, index+1, paramType)
	}
	results := signature.Results()
	switch results.Len() {
	case 0:
		plan.result = returnPlan{voidObserver: true, kind: types.Int32}
		contract.returns = returnZero
		contract.result = types.Int32
	case 1:
		resType := results.At(0).Type()
		if !bpfScalarType(resType) {
			return FormatError("ruraq:export %q return type %s is not a supported BPF scalar", contract.entryLabel, resType)
		}
		basic, _ := types.Unalias(resType).Underlying().(*types.Basic)
		plan.result = returnPlan{kind: basic.Kind()}
		contract.returns = returnAny
		contract.result = basic.Kind()
	default:
		return FormatError("ruraq:export %q must return at most one scalar value", contract.entryLabel)
	}
	contract.abiPlan = plan
	return nil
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

type structOpsTableBinding = loader.StructOpsTableBinding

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

func parsePackageDirectives(pkg *sourcePackage, sourcePackagePath string) (packageDirectives, error) {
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

	raw, err := loader.ParseRawDirectives(pkg.Syntax, pkg.Fset, pkg.TypesInfo, pkg.Types, sourcePackagePath)
	if err != nil {
		return result, err
	}
	result.mapDirectives = raw.MapDirectives
	result.structOpsTables = raw.StructOpsTables
	for fn, exp := range raw.Exports {
		result.exports[fn] = exportBinding{symbol: exp.Symbol, pos: exp.Pos}
	}
	for _, sec := range raw.Sections {
		contract, memberBinding, err := sectionDirectiveContract(sec.Section, sec.Func)
		if err != nil {
			return result, wrapSourceError(pkg.Fset, sec.Pos, err)
		}
		contract.explicitUserSection = true
		if memberBinding != nil {
			memberBinding.pos = sec.Pos
			result.structOpsMembers[""] = append(result.structOpsMembers[""], *memberBinding)
		}
		result.entries[sec.Func] = directiveBinding{
			directive: "section",
			contract:  contract,
			pos:       sec.Pos,
		}
	}
	for _, kf := range raw.Kfuncs {
		sig, _ := kf.Func.Type().(*types.Signature)
		contract, known := lookupKernelOperationContract(kf.Symbol)
		if !known {
			return result, sourceError(pkg.Fset, kf.ArgPos, fmt.Sprintf("ruraq:kfunc %s: no complete trusted kernel operation contract", kf.Symbol))
		}
		if pkg.Types == nil || pkg.Types.Path() != sourcePackagePath {
			return result, sourceError(pkg.Fset, kf.Pos, fmt.Sprintf("ruraq:kfunc %s: kfunc imports are restricted to the canonical ruraq package", kf.Symbol))
		}
		if err := validateKfuncDeclarationSignature(sig, contract, sourcePackagePath); err != nil {
			return result, wrapSourceError(pkg.Fset, kf.Decl.Pos(), err)
		}
		result.kfuncImports[kf.Func] = kfuncImportBinding{
			symbol:   kf.Symbol,
			pos:      kf.Pos,
			contract: contract,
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
			binding.contract.attachTo = table.BTFType + ":" + member.member
			binding.contract.target.name = table.BTFType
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

func collectPackageMapDirectives(pkg *sourcePackage, ruraqPackagePath string) (map[*types.Var]mapDirectiveBinding, error) {
	if pkg == nil {
		return make(map[*types.Var]mapDirectiveBinding), nil
	}
	return loader.CollectPackageMapDirectives(pkg.Syntax, pkg.Fset, pkg.TypesInfo, pkg.Types, ruraqPackagePath)
}

func validateKfuncDeclarationSignature(sig *types.Signature, contract kernelOperationContract, packagePath string) error {
	return bpf.ValidateKfuncDeclarationSignature(sig, contract, packagePath)
}

func collectPackageKfuncImports(pkg *sourcePackage, sourcePackagePath string) (map[*types.Func]kfuncImportBinding, error) {
	imports := make(map[*types.Func]kfuncImportBinding)
	if pkg == nil {
		return imports, nil
	}
	err := pkg.WalkImports(sourcePackagePath, func(p *sourcePackage) error {
		dirs, err := parsePackageDirectives(p, sourcePackagePath)
		if err != nil {
			return err
		}
		for fn, binding := range dirs.kfuncImports {
			imports[fn] = binding
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	return imports, nil
}

func packageEntryFunctions(pkg *sourcePackage, selected, section, sourcePackagePath string) ([]packageEntry, error) {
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
		if _, isExport := directives.exports[function]; isExport {
			continue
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

type exportLibraryCandidate struct {
	function *types.Func
	symbol   string
	pos      token.Pos
}

func packageExportLibraryFunctions(pkg *sourcePackage, selected, sourcePackagePath string) ([]exportLibraryCandidate, bool, error) {
	directives, err := parsePackageDirectives(pkg, sourcePackagePath)
	if err != nil {
		return nil, false, err
	}
	if len(directives.entries) != 0 || len(directives.structOpsTables) != 0 || len(directives.exports) == 0 {
		return nil, false, nil
	}
	scope := pkg.Types.Scope()
	for _, name := range scope.Names() {
		fn, ok := scope.Lookup(name).(*types.Func)
		if !ok || !fn.Exported() {
			continue
		}
		if _, isExport := directives.exports[fn]; isExport {
			continue
		}
		if entryContext(fn, sourcePackagePath) != "" {
			return nil, false, nil
		}
	}
	candidates := make([]exportLibraryCandidate, 0, len(directives.exports))
	for fn, exp := range directives.exports {
		if selected != "" && fn.Name() != selected && exp.symbol != selected {
			continue
		}
		candidates = append(candidates, exportLibraryCandidate{
			function: fn,
			symbol:   exp.symbol,
			pos:      exp.pos,
		})
	}
	sort.Slice(candidates, func(i, j int) bool {
		if candidates[i].symbol != candidates[j].symbol {
			return candidates[i].symbol < candidates[j].symbol
		}
		return candidates[i].function.Name() < candidates[j].function.Name()
	})
	return candidates, true, nil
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
	if contract.id == contractExportLibrary {
		return nil
	}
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
		if read.Member == "" {
			continue
		}
		indexOfMember := slices.IndexFunc(context.Members, func(member btf.Member) bool {
			return member.Name == read.Member
		})
		if indexOfMember < 0 {
			return FormatError("ruraq: BTF context %s has no %s member", contract.contextBTF, read.Member)
		}
		member := context.Members[indexOfMember]
		integer, ok := btf.UnderlyingType(member.Type).(*btf.Int)
		width := uint32(read.Size.Sizeof())
		if !ok || integer.Encoding != btf.Unsigned || integer.Size != width || member.BitfieldSize != 0 {
			return FormatError("ruraq: BTF context %s.%s requires an unsigned %d-byte scalar", contract.contextBTF, read.Member, width)
		}
		offset := member.Offset.Bytes()
		if member.Offset%btf.Bits(width*8) != 0 || offset > math.MaxInt16 ||
			offset > context.Size || width > context.Size-offset {
			return FormatError("ruraq: BTF context %s.%s offset %d bits is outside the aligned BPF load range", contract.contextBTF, read.Member, member.Offset)
		}
		reads[index].Offset = int16(offset)
	}
	if contract.contextBTF == "bpf_user_pt_regs_t" {
		for _, member := range context.Members {
			integer, ok := btf.UnderlyingType(member.Type).(*btf.Int)
			if !ok || integer.Encoding != btf.Unsigned || integer.Size != 8 || member.BitfieldSize != 0 {
				continue
			}
			offset := member.Offset.Bytes()
			if member.Offset%btf.Bits(64) != 0 || offset > math.MaxInt16 || offset > context.Size || 8 > context.Size-offset {
				continue
			}
			if slices.ContainsFunc(reads, func(r contextFieldRead) bool { return r.Member == member.Name }) {
				continue
			}
			reads = append(reads, contextFieldRead{Member: member.Name, Offset: int16(offset), Size: asm.DWord})
		}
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

func withCallPathIR(callPath []*FunctionIR, packageSources sourcePackageMap, sourcePackagePath string, err error) error {
	if err == nil || len(callPath) < 2 {
		return err
	}
	names := make([]string, 0, len(callPath))
	for _, function := range callPath {
		names = append(names, qualifiedFunctionWithSourcesIR(function, packageSources, sourcePackagePath))
	}
	return WrapError(fmt.Sprintf("ruraq: call chain %s", strings.Join(names, " -> ")), err)
}

func qualifiedFunctionWithSourcesIR(function *FunctionIR, packageSources sourcePackageMap, sourcePackagePath string) string {
	if function == nil {
		return "<unknown function>"
	}
	var source *sourcePackage
	if function.Source != nil && function.Source.Types != nil {
		source = packageSources[function.Source.Types]
	}
	if source == nil {
		return qualifiedFunctionIR(function)
	}
	if source.Root && source.Name != "" && (function.PkgPath == "command-line-arguments" || source.Module == nil || source.Module.Path != sourcePackagePath) {
		return source.Name + "." + function.Name
	}
	if source.Module == nil || source.Module.Path == "" {
		return qualifiedFunctionIR(function)
	}
	relative, err := filepath.Rel(source.Module.Dir, source.Dir)
	if err != nil || relative == ".." || strings.HasPrefix(relative, ".."+string(filepath.Separator)) {
		return qualifiedFunctionIR(function)
	}
	packagePath := source.Module.Path
	if relative != "." {
		packagePath = pathpkg.Join(packagePath, filepath.ToSlash(relative))
	}
	return packagePath + "." + function.Name
}

// Compiler owns the source-package cache for a batch of compilations. Package
// loads and SSA function builds are synchronized independently so concurrent
// callers can share immutable frontend state without serializing compilation.
type Compiler struct {
	mu                sync.Mutex
	sourcePackagePath string
	logger            *logslog.Logger
	cache             *loader.PackageCache
}

// Analyzer checks exported BPF entries and their reachable Go helpers.
var Analyzer = &analysis.Analyzer{
	Name: "ruraq",
	Doc:  "check ruraq hook signatures, packet access, resources and kernel ownership",
	Run:  runAnalyzer,
}

func newCompiler() *Compiler {
	return NewCompiler("ruraq.dev")
}

// NewCompiler creates a compiler bound to the import path of ruraq source declarations.
func NewCompiler(sourcePackagePath string) *Compiler {
	if sourcePackagePath == "" {
		sourcePackagePath = "ruraq.dev"
	}
	return &Compiler{
		sourcePackagePath: sourcePackagePath,
		cache:             loader.NewPackageCache(sourcePackagePath),
	}
}

// SetLogger attaches a structured logger to compiler. Pass nil to disable logging.
func (compiler *Compiler) SetLogger(logger *logslog.Logger) {
	if compiler == nil {
		return
	}
	compiler.mu.Lock()
	compiler.logger = logger
	compiler.mu.Unlock()
}

func (compiler *Compiler) log(phase Phase) *logslog.Logger {
	if compiler == nil {
		return logslog.New(logslog.DiscardHandler)
	}
	compiler.mu.Lock()
	logger := compiler.logger
	compiler.mu.Unlock()
	if logger == nil {
		return logslog.New(logslog.DiscardHandler)
	}
	return logger.With("phase", string(phase))
}

func (compiler *Compiler) currentLogger() *logslog.Logger {
	if compiler == nil {
		return nil
	}
	compiler.mu.Lock()
	logger := compiler.logger
	compiler.mu.Unlock()
	return logger
}

// PackageLoadCount returns the number of go/packages loads performed by compiler.
func (compiler *Compiler) PackageLoadCount() int {
	if compiler == nil || compiler.cache == nil {
		return 0
	}
	return compiler.cache.PackageLoadCount()
}

// CachedPackageCount returns the number of source packages currently cached by compiler.
func (compiler *Compiler) CachedPackageCount() int {
	if compiler == nil || compiler.cache == nil {
		return 0
	}
	return compiler.cache.CachedPackageCount()
}

// ReleaseSSA drops cached frontend graphs owned by compiler.
func (compiler *Compiler) ReleaseSSA() {
	if compiler == nil || compiler.cache == nil {
		return
	}
	compiler.cache.ReleaseSSA()
}

func (compiler *Compiler) loadPackage(absPath string, buildTags []string) (*compilePackage, error) {
	return compiler.cache.LoadPackage(absPath, buildTags, compiler.log(PhaseLoad))
}

func (compiler *Compiler) loadPackagePatterns(dir string, patterns, buildTags []string, overlay map[string][]byte) ([]*compilePackage, error) {
	return compiler.cache.LoadPackagePatterns(dir, patterns, buildTags, overlay, compiler.log(PhaseLoad))
}

func (compiler *Compiler) reachableModuleIR(loaded *compilePackage, entry *types.Func, ruraqPackagePath string, sources sourcePackageMap) (*ModuleIR, map[*FunctionIR][]*FunctionIR, map[*types.Var]bool, error) {
	return loader.ReachableModuleIR(loaded, entry, ruraqPackagePath, sources, compiler.reachableHooks())
}

// PackageInfo describes a Go package and the eBPF entry signatures found in it.
// It does not establish that a program body can be compiled or accepted by a kernel.
type PackageInfo struct {
	Dir        string           `json:"Dir"`
	ImportPath string           `json:"ImportPath"`
	Name       string           `json:"Name"`
	Module     *PackageModule   `json:"Module,omitempty"`
	GoFiles    []string         `json:"GoFiles"`
	Imports    []string         `json:"Imports"`
	Programs   []PackageProgram `json:"Programs"`
}

// PackageModule contains the module fields shown by go list for a package.
type PackageModule struct {
	Path      string `json:"Path"`
	Main      bool   `json:"Main"`
	Dir       string `json:"Dir"`
	GoMod     string `json:"GoMod"`
	GoVersion string `json:"GoVersion"`
}

// PackageProgram describes a package function with a supported eBPF entry signature.
type PackageProgram struct {
	Name       string `json:"Name"`
	Type       string `json:"Type"`
	Contract   string `json:"Contract,omitempty"`
	AttachType string `json:"AttachType,omitempty"`
	Target     string `json:"Target,omitempty"`
	Binding    string `json:"Binding,omitempty"`
	Sleepable  bool   `json:"Sleepable,omitempty"`
	ABIStatus  string `json:"ABIStatus,omitempty"`
	File       string `json:"File"`
	Line       int    `json:"Line"`
	Signature  string `json:"Signature"`
}

// ListPackages loads package metadata using this compiler's source package identity.
func (compiler *Compiler) ListPackages(dir string, patterns, buildTags []string) ([]PackageInfo, error) {
	return compiler.ListPackagesWithOverlay(dir, patterns, buildTags, nil)
}

// ListPackagesWithOverlay loads package metadata with an optional go/packages
// source overlay.
func (compiler *Compiler) ListPackagesWithOverlay(dir string, patterns, buildTags []string, overlay map[string][]byte) ([]PackageInfo, error) {
	started := time.Now()
	logger := compiler.log(PhaseLoad)
	if dir == "" {
		dir = "."
	}
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return nil, WrapError("ruraq: resolve package directory", err)
	}
	roots, err := loader.ListLoadedPackages(absDir, patterns, buildTags, overlay, compiler.sourcePackagePath)
	if err != nil {
		return nil, err
	}
	if len(roots) == 0 {
		return nil, FormatError("ruraq: no Go packages matched %s", strings.Join(patterns, ", "))
	}
	if logger.Enabled(stdcontext.Background(), logslog.LevelInfo) {
		for _, pkg := range roots {
			logger.Info("package loaded", "pkg", pkg.PkgPath, "cache_hit", false, "duration_ms", time.Since(started).Milliseconds())
		}
	}

	sort.Slice(roots, func(i, j int) bool {
		if roots[i].PkgPath != roots[j].PkgPath {
			return roots[i].PkgPath < roots[j].PkgPath
		}
		return roots[i].Dir < roots[j].Dir
	})

	listed := make([]PackageInfo, 0, len(roots))
	for _, pkg := range roots {
		if pkg.Types == nil || pkg.TypesInfo == nil || pkg.Fset == nil {
			return nil, FormatError("ruraq: package loader returned incomplete type information for %s", pkg.PkgPath)
		}
		functions, err := packageEntryFunctions(pkg, "", "", compiler.sourcePackagePath)
		if err != nil {
			if errPkg := pkg.CollectPackageErrors(); errPkg != nil {
				return nil, errPkg
			}
			return nil, err
		}
		entries := make([]*types.Func, 0, len(functions))
		for _, fn := range functions {
			entries = append(entries, fn.function)
		}
		if err := pkg.CheckReachableErrors(entries); err != nil {
			return nil, err
		}
		info, err := packageInfo(pkg, compiler.sourcePackagePath)
		if err != nil {
			return nil, err
		}
		listed = append(listed, info)
	}
	return listed, nil
}

func packageInfo(pkg *sourcePackage, sourcePackagePath string) (PackageInfo, error) {
	functions, err := packageEntryFunctions(pkg, "", "", sourcePackagePath)
	if err != nil {
		return PackageInfo{}, err
	}
	positions := pkg.FunctionPositions()
	info := PackageInfo{
		Dir:        pkg.Dir,
		ImportPath: pkg.PkgPath,
		Name:       pkg.Name,
		GoFiles:    pkg.GoFileNames(),
		Imports:    pkg.ImportPaths(),
		Programs:   make([]PackageProgram, 0, len(functions)),
	}
	if pkg.Module != nil {
		info.Module = &PackageModule{
			Path:      pkg.Module.Path,
			Main:      pkg.Module.Main,
			Dir:       pkg.Module.Dir,
			GoMod:     pkg.Module.GoMod,
			GoVersion: pkg.Module.GoVersion,
		}
	}
	for _, function := range functions {
		position, ok := positions[function.function]
		if !ok {
			return PackageInfo{}, FormatError("ruraq: source declaration for %s.%s is missing from package syntax", pkg.PkgPath, function.function.Name())
		}
		file, err := filepath.Rel(pkg.Dir, position.Filename)
		if err != nil {
			return PackageInfo{}, WrapError(fmt.Sprintf("ruraq: locate entry %s.%s", pkg.PkgPath, function.function.Name()), err)
		}
		attachType := ""
		if function.contract.hasAttachType {
			attachType = function.contract.attachType.String()
		}
		abiStatus := "resolved"
		if function.contract.trampoline || function.contract.kind == ebpf.Extension || function.contract.contextBTF != "" {
			abiStatus = "unresolved"
		}
		info.Programs = append(info.Programs, PackageProgram{
			Name:       function.function.Name(),
			Type:       function.contract.name,
			Contract:   function.contract.contractName(),
			AttachType: attachType,
			Target:     function.contract.attachTo,
			Binding:    function.contract.bindingMode,
			Sleepable:  function.contract.isSleepable(),
			ABIStatus:  abiStatus,
			File:       filepath.ToSlash(file),
			Line:       position.Line,
			Signature:  packageFunctionSignature(function.function),
		})
	}
	return info, nil
}

// CompiledPackage holds all compiled ELF objects for one matched Go package.
// Packages with no matching eBPF entries have an empty Objects slice.
type CompiledPackage struct {
	PackagePath  string
	PackageName  string
	PackageDir   string
	IsMainModule bool
	Library      bool
	Objects      []PackageObject
}

// CompilePackageELFs compiles supported entries in each selected package into
// one ELF per package. Each entry remains a separate BPF program, while maps
// with the same package-level identity are emitted once and shared.
func CompilePackageELFs(dir string, patterns []string, entry string, opts *Options) ([]PackageObject, error) {
	compiler := newCompiler()
	defer compiler.ReleaseSSA()
	return compiler.CompilePackageELFs(dir, patterns, entry, opts)
}

// CompilePackageELFs compiles supported entries in each selected package into
// one ELF per package.
func (compiler *Compiler) CompilePackageELFs(dir string, patterns []string, entry string, opts *Options) ([]PackageObject, error) {
	pkgs, err := compiler.CompilePackages(dir, patterns, entry, false, opts)
	if err != nil {
		return nil, err
	}
	var objects []PackageObject
	for _, pkg := range pkgs {
		objects = append(objects, pkg.Objects...)
	}
	return objects, nil
}

// DiscoverPackages performs a lightweight Phase 1 go/packages discovery load
// through compiler's package cache without computing transitive dependencies or
// compiler export files.
func (compiler *Compiler) DiscoverPackages(dir string, patterns, buildTags []string, overlay map[string][]byte) ([]*loader.DiscoveredPackage, error) {
	return compiler.cache.DiscoverPackages(dir, patterns, buildTags, overlay)
}

// LoadClosurePackages performs a Phase 2 go/packages closure load through
// compiler's package cache without parsing or typechecking source files.
func (compiler *Compiler) LoadClosurePackages(dir string, patterns, buildTags []string, overlay map[string][]byte) (*loader.LoadedClosure, error) {
	return compiler.cache.LoadClosurePackages(dir, patterns, buildTags, overlay)
}

// CompilePackageELFsFromClosure compiles supported entries for the selected
// subset of roots from closure into one ELF per package without issuing
// another go/packages load.
func (compiler *Compiler) CompilePackageELFsFromClosure(closure *loader.LoadedClosure, dirs []string, entry string, opts *Options) ([]PackageObject, error) {
	pkgs, err := compiler.CompileClosureSubset(closure, dirs, entry, false, opts)
	if err != nil {
		return nil, err
	}
	var objects []PackageObject
	for _, pkg := range pkgs {
		objects = append(objects, pkg.Objects...)
	}
	return objects, nil
}

// CompileClosureSubset materializes and compiles the selected subset of roots
// from closure without issuing another go/packages load. Passing dirs == nil
// compiles every root in closure; entries in dirs may be package directories or
// import paths.
func (compiler *Compiler) CompileClosureSubset(closure *loader.LoadedClosure, dirs []string, entry string, split bool, opts *Options) ([]CompiledPackage, error) {
	if opts != nil && opts.Logger != nil {
		compiler.SetLogger(opts.Logger)
	}
	if opts == nil || strings.TrimSpace(opts.License) == "" {
		return nil, FormatError("ruraq: object compilation requires an explicit license")
	}
	if closure == nil {
		return nil, FormatError("ruraq: package closure is nil")
	}
	var rootDirs map[string]bool
	if dirs != nil {
		if len(dirs) == 0 {
			return nil, nil
		}
		rootDirs = make(map[string]bool, len(dirs))
		for _, dir := range dirs {
			rootDirs[dir] = true
		}
	}
	loaded, err := compiler.cache.MaterializeClosureSubset(closure, rootDirs, compiler.log(PhaseLoad))
	if err != nil {
		return nil, err
	}
	if len(loaded) == 0 {
		return nil, FormatError("ruraq: no Go packages matched closure subset")
	}
	if err := loader.CollectLoadedUnconditionalErrors(loaded); err != nil {
		return nil, err
	}
	for _, file := range closure.ExplicitFiles() {
		if !containsCompiledGoFile(loaded[0].Root.CompiledGoFiles, file) {
			return nil, wrapPackageDiagnostic(loaded[0].Root.PkgPath, "", sourceFileContextError(file, "requested source file is excluded by the current build context"))
		}
	}
	return compiler.compileLoadedPackages(loaded, entry, split, opts, true)
}

// CompilePackages compiles supported entries in each matched Go package into
// either one grouped ELF per package (split == false) or one ELF per entry
// (split == true). Every matched package is returned, including packages with
// zero entries, so callers can detect previously managed packages that became
// empty.
func (compiler *Compiler) CompilePackages(dir string, patterns []string, entry string, split bool, opts *Options) ([]CompiledPackage, error) {
	if opts != nil && opts.Logger != nil {
		compiler.SetLogger(opts.Logger)
	}
	if opts == nil || strings.TrimSpace(opts.License) == "" {
		return nil, FormatError("ruraq: object compilation requires an explicit license")
	}
	if dir == "" {
		dir = "."
	}
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return nil, WrapError("ruraq: resolve package directory", err)
	}
	patterns, overlay, selectedFiles, loadDir, err := packageInputs(absDir, patterns)
	if err != nil {
		return nil, err
	}
	if len(opts.Overlay) != 0 {
		if overlay == nil {
			overlay = make(map[string][]byte, len(opts.Overlay))
		}
		for filePath, contents := range opts.Overlay {
			if _, exists := overlay[filePath]; !exists {
				overlay[filePath] = contents
			}
		}
	}
	loaded, err := compiler.loadPackagePatterns(loadDir, patterns, opts.BuildTags, overlay)
	if err != nil {
		return nil, err
	}
	if len(loaded) == 0 {
		return nil, FormatError("ruraq: no Go packages matched %s", strings.Join(patterns, ", "))
	}
	if err := loader.CollectLoadedUnconditionalErrors(loaded); err != nil {
		return nil, err
	}
	if len(selectedFiles) != 0 {
		for _, file := range selectedFiles {
			if !containsCompiledGoFile(loaded[0].Root.CompiledGoFiles, file) {
				return nil, wrapPackageDiagnostic(loaded[0].Root.PkgPath, "", sourceFileContextError(file, "requested source file is excluded by the current build context"))
			}
		}
	}
	return compiler.compileLoadedPackages(loaded, entry, split, opts, len(overlay) != 0)
}

func (compiler *Compiler) newScopedPackageCompiler(pkg *compilePackage, buildTags []string) *Compiler {
	workerCache := compiler.cache.NewChildView()
	if pkg != nil && pkg.Root != nil {
		if rootFile := pkg.RootSource().FirstFile(); rootFile != "" {
			workerCache.SeedPackage(loader.PackageKeyFor(filepath.Dir(rootFile), buildTags), pkg)
		}
		if pkg.Root.Dir != "" {
			workerCache.SeedPackage(loader.PackageKeyFor(pkg.Root.Dir, buildTags), pkg)
		}
	}
	return &Compiler{
		sourcePackagePath: compiler.sourcePackagePath,
		logger:            compiler.currentLogger(),
		cache:             workerCache,
	}
}

func (compiler *Compiler) compileLoadedPackages(loaded []*compilePackage, entry string, split bool, opts *Options, seedChildCache bool) ([]CompiledPackage, error) {
	byteOrder, err := objectByteOrder(opts.ByteOrder)
	if err != nil {
		return nil, err
	}
	includeBTF := opts.EnableBTF || opts.EnableCORE
	hostBTFLoader := &kernelBTFLoader{Explicit: opts.KernelBTF}
	moduleBTFCache := make(map[string]*kernelBTFLoader)
	pkgBTFLoaders := make([]*kernelBTFLoader, len(loaded))
	for i, pkg := range loaded {
		pkgBTFLoader := hostBTFLoader
		if opts.KernelBTF == nil && pkg != nil && pkg.Root != nil && pkg.Root.Module != nil && pkg.Root.Module.Dir != "" {
			if cached, ok := moduleBTFCache[pkg.Root.Module.Dir]; ok {
				pkgBTFLoader = cached
			} else {
				defaultBTFPath := filepath.Join(pkg.Root.Module.Dir, "vmlinux.btf")
				if info, statErr := os.Stat(defaultBTFPath); statErr == nil && !info.IsDir() {
					pkgBTFLoader = &kernelBTFLoader{Path: defaultBTFPath}
				}
				moduleBTFCache[pkg.Root.Module.Dir] = pkgBTFLoader
			}
		}
		pkgBTFLoaders[i] = pkgBTFLoader
	}
	compiled := make([]CompiledPackage, len(loaded))
	counts := make([]int, len(loaded))
	workers := min(len(loaded), min(runtime.GOMAXPROCS(0), 4))
	if len(loaded) <= 1 || workers <= 1 {
		for i, pkg := range loaded {
			pkgCompiler := compiler
			if seedChildCache {
				pkgCompiler = compiler.newScopedPackageCompiler(pkg, opts.BuildTags)
			}
			pkgResult, pkgObjects, err := pkgCompiler.compileSingleLoadedPackage(pkg, pkgBTFLoaders[i], entry, split, opts, byteOrder, includeBTF)
			pkg.ReleaseSSA()
			if pkgCompiler != compiler {
				pkgCompiler.ReleaseSSA()
			}
			if err != nil {
				return nil, err
			}
			compiled[i] = pkgResult
			counts[i] = pkgObjects
		}
	} else {
		errs := make([]error, len(loaded))
		var nextIdx atomic.Int64
		var wg sync.WaitGroup
		for range workers {
			wg.Add(1)
			go func() {
				defer wg.Done()
				for {
					idx := int(nextIdx.Add(1) - 1)
					if idx >= len(loaded) {
						return
					}
					pkg := loaded[idx]
					workerCompiler := compiler.newScopedPackageCompiler(pkg, opts.BuildTags)
					pkgResult, pkgObjects, err := workerCompiler.compileSingleLoadedPackage(pkg, pkgBTFLoaders[idx], entry, split, opts, byteOrder, includeBTF)
					pkg.ReleaseSSA()
					workerCompiler.ReleaseSSA()
					compiled[idx] = pkgResult
					counts[idx] = pkgObjects
					errs[idx] = err
				}
			}()
		}
		wg.Wait()
		for i := range errs {
			if errs[i] != nil {
				return nil, errs[i]
			}
		}
	}
	totalObjects := 0
	for _, n := range counts {
		totalObjects += n
	}
	if entry != "" && totalObjects == 0 {
		if len(loaded) == 1 {
			return nil, FormatError("ruraq: entry %q not found in package %s", entry, loaded[0].Root.PkgPath)
		}
		return nil, FormatError("ruraq: entry %q not found in the selected Go packages", entry)
	}
	return compiled, nil
}

func (compiler *Compiler) compileSingleLoadedPackage(pkg *compilePackage, pkgBTFLoader *kernelBTFLoader, entry string, split bool, opts *Options, byteOrder binary.ByteOrder, includeBTF bool) (CompiledPackage, int, error) {
	if pkg.Root.Types == nil || pkg.Root.TypesInfo == nil || pkg.Root.Fset == nil {
		return CompiledPackage{}, 0, FormatError("ruraq: package loader returned incomplete type information for %s", pkg.Root.PkgPath)
	}
	pkgDir := pkg.Root.Dir
	if pkgDir == "" {
		pkgDir = filepath.Dir(pkg.RootSource().FirstFile())
	}
	isMainModule := pkg.Root.Module != nil && pkg.Root.Module.Main
	pkgResult := CompiledPackage{
		PackagePath:  pkg.Root.PkgPath,
		PackageName:  pkg.Root.Name,
		PackageDir:   pkgDir,
		IsMainModule: isMainModule,
	}
	candidates, err := packageEntryFunctions(pkg.RootSource(), entry, opts.Section, compiler.sourcePackagePath)
	if err != nil {
		if errPkg := pkg.CollectPackageErrors(); errPkg != nil {
			return CompiledPackage{}, 0, errPkg
		}
		return CompiledPackage{}, 0, wrapPackageDiagnostic(pkg.Root.PkgPath, "", err)
	}
	if len(candidates) == 0 {
		exportCandidates, isExportLib, err := packageExportLibraryFunctions(pkg.RootSource(), entry, compiler.sourcePackagePath)
		if err != nil {
			if errPkg := pkg.CollectPackageErrors(); errPkg != nil {
				return CompiledPackage{}, 0, errPkg
			}
			return CompiledPackage{}, 0, wrapPackageDiagnostic(pkg.Root.PkgPath, "", err)
		}
		if !isExportLib || len(exportCandidates) == 0 {
			if errPkg := pkg.CollectPackageErrors(); errPkg != nil {
				return CompiledPackage{}, 0, errPkg
			}
			return pkgResult, 0, nil
		}
		if opts.Section != "" && opts.Section != ".text" {
			return CompiledPackage{}, 0, wrapPackageDiagnostic(pkg.Root.PkgPath, "", FormatError("ruraq: section %q is incompatible with //ruraq:export library package %s", opts.Section, pkg.Root.PkgPath))
		}
		exportFuncs := make([]*types.Func, 0, len(exportCandidates))
		for _, candidate := range exportCandidates {
			exportFuncs = append(exportFuncs, candidate.function)
		}
		if err := pkg.CheckReachableErrors(exportFuncs); err != nil {
			return CompiledPackage{}, 0, err
		}
		results := make([]*compileResult, len(exportCandidates))
		for index, candidate := range exportCandidates {
			name := candidate.function.Name()
			position := pkg.Root.Fset.Position(candidate.function.Pos())
			contract := exportLibraryContract(candidate.symbol)
			contract.kernelBTF = opts.KernelBTF
			contract.btfLoader = pkgBTFLoader
			result, err := compiler.compile(CompileRequest{
				Path:           position.Filename,
				Entry:          name,
				Contract:       contract,
				AllowMaps:      true,
				BuildTags:      opts.BuildTags,
				IncludeBTF:     true,
				EnableCORE:     opts.EnableCORE,
				ImplicitMapBTF: true,
			})
			if err != nil {
				return CompiledPackage{}, 0, wrapPackageDiagnostic(pkg.Root.PkgPath, fmt.Sprintf("ruraq: compile %s.%s", pkg.Root.PkgPath, name), err)
			}
			if err := resolveAsyncKfuncObjectReferences(result.program, opts.KernelBTF); err != nil {
				return CompiledPackage{}, 0, WrapError(fmt.Sprintf("ruraq: compile %s.%s", pkg.Root.PkgPath, name), err)
			}
			results[index] = result
		}
		pkgResult.Library = true
		if split {
			pkgObjects := 0
			for index, candidate := range exportCandidates {
				result := results[index]
				result.program.License = opts.License
				result.program.ByteOrder = byteOrder
				result.program.SectionName = ".text"
				result.program.Name = candidate.symbol
				result.program.Type = ebpf.UnspecifiedProgram
				prog := objectProgram{
					program:         result.program,
					contract:        nil,
					functionSymbols: result.functionSymbols,
					dataSections:    result.dataSections,
					includeBTF:      true,
					coreRelocations: result.coreRelocations,
					btfTypes:        result.btfTypes,
					btfSources:      result.btfSources,
					slogSites:       result.slogSites,
				}
				object, err := writeELFPrograms([]objectProgram{prog}, result.maps, result.mapResources, byteOrder, true, compiler.sourcePackagePath)
				if err != nil {
					return CompiledPackage{}, 0, WrapError(fmt.Sprintf("ruraq: write %s.%s ELF", pkg.Root.PkgPath, candidate.symbol), err)
				}
				singleResults := []*compileResult{result}
				singlePrograms := []PackageObjectProgram{packageObjectProgram(candidate.symbol, result)}
				pkgResult.Objects = append(pkgResult.Objects, PackageObject{
					PackagePath:  pkg.Root.PkgPath,
					PackageName:  pkg.Root.Name,
					PackageDir:   pkgDir,
					IsMainModule: isMainModule,
					Library:      true,
					SourceFiles:  uniqueSortedPaths(append([]string(nil), result.sourceFiles...)),
					Entry:        candidate.symbol,
					ProgramType:  ebpf.UnspecifiedProgram,
					Programs:     singlePrograms,
					Maps:         packageObjectMaps(result.maps, singleResults),
					Features:     packageObjectFeatures(singleResults, result.maps, len(singlePrograms)),
					Stdlib:       packageObjectStdlib(singleResults),
					Object:       object,
				})
				pkgObjects++
			}
			return pkgResult, pkgObjects, nil
		}

		programs := make([]objectProgram, 0, len(exportCandidates))
		mapSpecs := make(map[string]*ebpf.MapSpec)
		mapResources := make(map[string]mapResource)
		packagePrograms := make([]PackageObjectProgram, 0, len(exportCandidates))
		for index, candidate := range exportCandidates {
			result := results[index]
			result.program.License = opts.License
			result.program.ByteOrder = byteOrder
			result.program.SectionName = ".text"
			result.program.Name = candidate.symbol
			result.program.Type = ebpf.UnspecifiedProgram
			if err := namespaceCompileResult(result, fmt.Sprintf("ruraq_program_%03d_", index)); err != nil {
				return CompiledPackage{}, 0, WrapError(fmt.Sprintf("ruraq: namespace %s.%s", pkg.Root.PkgPath, candidate.symbol), err)
			}
			if err := mergeCompileMaps(mapSpecs, mapResources, result.maps, result.mapResources); err != nil {
				return CompiledPackage{}, 0, WrapError(fmt.Sprintf("ruraq: merge maps for %s.%s", pkg.Root.PkgPath, candidate.symbol), err)
			}
			programs = append(programs, objectProgram{
				program:         result.program,
				contract:        nil,
				functionSymbols: result.functionSymbols,
				dataSections:    result.dataSections,
				includeBTF:      true,
				coreRelocations: result.coreRelocations,
				btfTypes:        result.btfTypes,
				btfSources:      result.btfSources,
				slogSites:       result.slogSites,
			})
			packagePrograms = append(packagePrograms, packageObjectProgram(candidate.symbol, result))
		}
		sort.Slice(packagePrograms, func(i, j int) bool {
			return packagePrograms[i].Entry < packagePrograms[j].Entry
		})
		object, err := writeELFPrograms(programs, mapSpecs, mapResources, byteOrder, true, compiler.sourcePackagePath)
		if err != nil {
			return CompiledPackage{}, 0, WrapError(fmt.Sprintf("ruraq: write package %s ELF", pkg.Root.PkgPath), err)
		}
		var sourceFiles []string
		for _, result := range results {
			sourceFiles = append(sourceFiles, result.sourceFiles...)
		}
		item := PackageObject{
			PackagePath:  pkg.Root.PkgPath,
			PackageName:  pkg.Root.Name,
			PackageDir:   pkgDir,
			IsMainModule: isMainModule,
			Library:      true,
			SourceFiles:  uniqueSortedPaths(sourceFiles),
			Programs:     packagePrograms,
			Maps:         packageObjectMaps(mapSpecs, results),
			Features:     packageObjectFeatures(results, mapSpecs, len(packagePrograms)),
			Stdlib:       packageObjectStdlib(results),
			Object:       object,
		}
		if len(packagePrograms) == 1 {
			item.Entry = packagePrograms[0].Entry
			item.ProgramType = ebpf.UnspecifiedProgram
		}
		pkgResult.Objects = []PackageObject{item}
		return pkgResult, 1, nil
	}
	entryFuncs := make([]*types.Func, 0, len(candidates))
	for _, candidate := range candidates {
		entryFuncs = append(entryFuncs, candidate.function)
	}
	if err := pkg.CheckReachableErrors(entryFuncs); err != nil {
		return CompiledPackage{}, 0, err
	}
	if err := validateStructOpsTableSelection(pkg.RootSource(), candidates, entry, split, compiler.sourcePackagePath); err != nil {
		return CompiledPackage{}, 0, wrapPackageDiagnostic(pkg.Root.PkgPath, "", err)
	}

	results := make([]*compileResult, len(candidates))
	sectionErrors := make([]error, len(candidates))
	packageNeedsBTF := includeBTF
	for index, candidate := range candidates {
		name := candidate.function.Name()
		position := pkg.Root.Fset.Position(candidate.function.Pos())
		// Resolve before lowering. Package compilation has historically reported
		// semantic and target errors before section errors.
		contract, sectionErr := candidate.contract.resolveSection(opts.Section, name)
		contract.kernelBTF = opts.KernelBTF
		contract.btfLoader = pkgBTFLoader
		candidates[index].contract = contract
		sectionErrors[index] = sectionErr
		result, err := compiler.compile(CompileRequest{
			Path:           position.Filename,
			Entry:          name,
			Contract:       contract,
			AllowMaps:      true,
			BuildTags:      opts.BuildTags,
			IncludeBTF:     includeBTF,
			EnableCORE:     opts.EnableCORE,
			ImplicitMapBTF: true,
		})
		if err != nil {
			return CompiledPackage{}, 0, wrapPackageDiagnostic(pkg.Root.PkgPath, fmt.Sprintf("ruraq: compile %s.%s", pkg.Root.PkgPath, name), err)
		}
		if err := resolveAsyncKfuncObjectReferences(result.program, opts.KernelBTF); err != nil {
			return CompiledPackage{}, 0, WrapError(fmt.Sprintf("ruraq: compile %s.%s", pkg.Root.PkgPath, name), err)
		}
		results[index] = result
		packageNeedsBTF = packageNeedsBTF || result.includeBTF
	}

	if split {
		pkgObjects := 0
		for index, candidate := range candidates {
			name := candidate.function.Name()
			result := results[index]
			if err := sectionErrors[index]; err != nil {
				return CompiledPackage{}, 0, err
			}
			result.program.License = opts.License
			candidate.contract = result.contract
			candidate.contract.setELFMetadata(result.program)
			result.program.ByteOrder = byteOrder
			prog := objectProgram{
				program:         result.program,
				contract:        &result.contract,
				functionSymbols: result.functionSymbols,
				dataSections:    result.dataSections,
				includeBTF:      result.includeBTF,
				coreRelocations: result.coreRelocations,
				btfTypes:        result.btfTypes,
				btfSources:      result.btfSources,
				structOps:       result.contract.structOps,
				slogSites:       result.slogSites,
			}
			object, err := writeELFPrograms([]objectProgram{prog}, result.maps, result.mapResources, byteOrder, result.includeBTF, compiler.sourcePackagePath)
			if err != nil {
				return CompiledPackage{}, 0, WrapError(fmt.Sprintf("ruraq: write %s.%s ELF", pkg.Root.PkgPath, name), err)
			}
			singleResults := []*compileResult{result}
			singlePrograms := []PackageObjectProgram{packageObjectProgram(name, result)}
			pkgResult.Objects = append(pkgResult.Objects, PackageObject{
				PackagePath:  pkg.Root.PkgPath,
				PackageName:  pkg.Root.Name,
				PackageDir:   pkgDir,
				IsMainModule: isMainModule,
				SourceFiles:  uniqueSortedPaths(append([]string(nil), result.sourceFiles...)),
				Entry:        name,
				ProgramType:  result.program.Type,
				Programs:     singlePrograms,
				Maps:         packageObjectMaps(result.maps, singleResults),
				Features:     packageObjectFeatures(singleResults, result.maps, len(singlePrograms)),
				Stdlib:       packageObjectStdlib(singleResults),
				Object:       object,
			})
			pkgObjects++
		}
		return pkgResult, pkgObjects, nil
	}

	if packageNeedsBTF {
		for index, candidate := range candidates {
			if results[index].includeBTF {
				continue
			}
			position := pkg.Root.Fset.Position(candidate.function.Pos())
			result, err := compiler.compile(CompileRequest{
				Path:           position.Filename,
				Entry:          candidate.function.Name(),
				Contract:       candidate.contract,
				AllowMaps:      true,
				BuildTags:      opts.BuildTags,
				IncludeBTF:     true,
				EnableCORE:     opts.EnableCORE,
				ImplicitMapBTF: true,
			})
			if err != nil {
				return CompiledPackage{}, 0, wrapPackageDiagnostic(pkg.Root.PkgPath, fmt.Sprintf("ruraq: compile BTF for %s.%s", pkg.Root.PkgPath, candidate.function.Name()), err)
			}
			if err := resolveAsyncKfuncObjectReferences(result.program, opts.KernelBTF); err != nil {
				return CompiledPackage{}, 0, WrapError(fmt.Sprintf("ruraq: compile BTF for %s.%s", pkg.Root.PkgPath, candidate.function.Name()), err)
			}
			results[index] = result
		}
	}

	programs := make([]objectProgram, 0, len(candidates))
	mapSpecs := make(map[string]*ebpf.MapSpec)
	mapResources := make(map[string]mapResource)
	packagePrograms := make([]PackageObjectProgram, 0, len(candidates))
	for index, candidate := range candidates {
		name := candidate.function.Name()
		result := results[index]
		if err := sectionErrors[index]; err != nil {
			return CompiledPackage{}, 0, err
		}
		result.program.License = opts.License
		candidate.contract = result.contract
		candidate.contract.setELFMetadata(result.program)
		result.program.ByteOrder = byteOrder
		if err := namespaceCompileResult(result, fmt.Sprintf("ruraq_program_%03d_", index)); err != nil {
			return CompiledPackage{}, 0, WrapError(fmt.Sprintf("ruraq: namespace %s.%s", pkg.Root.PkgPath, name), err)
		}
		if err := mergeCompileMaps(mapSpecs, mapResources, result.maps, result.mapResources); err != nil {
			return CompiledPackage{}, 0, WrapError(fmt.Sprintf("ruraq: merge maps for %s.%s", pkg.Root.PkgPath, name), err)
		}
		programs = append(programs, objectProgram{
			program: result.program, contract: &result.contract, functionSymbols: result.functionSymbols,
			dataSections: result.dataSections,
			includeBTF:   result.includeBTF, coreRelocations: result.coreRelocations,
			btfTypes: result.btfTypes, btfSources: result.btfSources,
			structOps: result.contract.structOps, slogSites: result.slogSites,
		})
		packagePrograms = append(packagePrograms, packageObjectProgram(name, result))
	}
	sort.Slice(packagePrograms, func(i, j int) bool {
		return packagePrograms[i].Entry < packagePrograms[j].Entry
	})
	object, err := writeELFPrograms(programs, mapSpecs, mapResources, byteOrder, packageNeedsBTF, compiler.sourcePackagePath)
	if err != nil {
		return CompiledPackage{}, 0, WrapError(fmt.Sprintf("ruraq: write package %s ELF", pkg.Root.PkgPath), err)
	}
	var sourceFiles []string
	for _, result := range results {
		sourceFiles = append(sourceFiles, result.sourceFiles...)
	}
	item := PackageObject{
		PackagePath:  pkg.Root.PkgPath,
		PackageName:  pkg.Root.Name,
		PackageDir:   pkgDir,
		IsMainModule: isMainModule,
		SourceFiles:  uniqueSortedPaths(sourceFiles),
		Programs:     packagePrograms,
		Maps:         packageObjectMaps(mapSpecs, results),
		Features:     packageObjectFeatures(results, mapSpecs, len(packagePrograms)),
		Stdlib:       packageObjectStdlib(results),
		Object:       object,
	}
	if len(packagePrograms) == 1 {
		item.Entry = packagePrograms[0].Entry
		item.ProgramType = packagePrograms[0].ProgramType
	}
	pkgResult.Objects = []PackageObject{item}
	return pkgResult, 1, nil
}

func packageObjectProgram(entry string, result *compileResult) PackageObjectProgram {
	if result == nil || result.program == nil {
		return PackageObjectProgram{Entry: entry}
	}
	return PackageObjectProgram{
		Entry:        entry,
		ProgramType:  result.program.Type,
		Section:      result.program.SectionName,
		Instructions: len(result.program.Instructions),
	}
}

func packageObjectMaps(mapSpecs map[string]*ebpf.MapSpec, results []*compileResult) []string {
	seen := make(map[string]struct{}, len(mapSpecs))
	for name, spec := range mapSpecs {
		if spec == nil || strings.HasPrefix(name, ".") {
			continue
		}
		seen[spec.Type.String()] = struct{}{}
	}
	for _, result := range results {
		if result != nil && result.contract.structOps != nil {
			seen[ebpf.StructOpsMap.String()] = struct{}{}
			break
		}
	}
	return sortedMapKeys(seen)
}

func packageObjectStdlib(results []*compileResult) []string {
	seen := make(map[string]struct{})
	for _, result := range results {
		if result == nil {
			continue
		}
		for _, pkg := range result.reachedStdlib {
			seen[pkg] = struct{}{}
		}
	}
	return sortedMapKeys(seen)
}

func packageObjectFeatures(results []*compileResult, mapSpecs map[string]*ebpf.MapSpec, programCount int) []string {
	feats := make(map[string]struct{})
	add := func(name string) {
		feats[name] = struct{}{}
	}
	if programCount >= 2 {
		add("multi-prog")
	}
	for name, spec := range mapSpecs {
		if spec == nil {
			continue
		}
		switch spec.Type {
		case ebpf.RingBuf:
			if !strings.HasPrefix(name, ".") {
				add("ringbuf")
			}
		case ebpf.Arena:
			add("arena")
		case ebpf.ArrayOfMaps, ebpf.HashOfMaps:
			add("map-in-map")
		case ebpf.ProgramArray:
			add("tail-call")
		case ebpf.Queue, ebpf.Stack:
			add("queue-stack")
		case ebpf.StructOpsMap:
			add("struct_ops")
		}
	}

	hasFentry := false
	hasFexit := false
	for _, result := range results {
		if result == nil {
			continue
		}
		if len(result.coreRelocations) > 0 {
			add("CO-RE")
			for _, relo := range result.coreRelocations {
				if relo.Kind == obj.COREFieldExists {
					add("field-exists")
					break
				}
			}
		}
		if len(result.slogSites) > 0 {
			add("slog")
		}
		if result.hasEmbeddedData {
			add("rodata-embed")
		}
		if result.hasExportedSubprograms {
			add("freplace")
		}
		if result.contract.structOps != nil {
			add("struct_ops")
		}
		if result.async != nil {
			for _, site := range result.async.Sites {
				if site == nil {
					continue
				}
				switch site.Kind {
				case mir.AsyncWorkqueueSite:
					add("bpf_wq")
				case mir.AsyncTimerSite:
					add("timers")
				}
			}
		}
		if resultHasChannels(result) {
			add("channels")
		}
		if resultHasKptr(result) {
			add("kptr")
		}
		if result.arena != nil && len(result.arena.Functions) > 0 {
			add("arena")
		}
		if result.dynamicObjects != nil {
			if result.dynamicObjects.HasKernelSocket {
				add("ksock")
			}
			if result.dynamicObjects.HasFileReader {
				add("binary-reader")
			}
		}
		if result.moduleIR != nil && result.moduleIR.UsesIterNum {
			add("iter-num")
		}
		if resultHasAtomicCAS(result) {
			add("atomic-cas")
		}
		if result.program != nil {
			switch result.program.Type {
			case ebpf.StructOps:
				add("struct_ops")
			case ebpf.Extension:
				add("freplace")
			case ebpf.LWTSeg6Local:
				add("srv6")
			case ebpf.SkReuseport:
				add("reuseport")
			}
			sec := result.program.SectionName
			if sec == "lwt_seg6local" {
				add("srv6")
			}
			if strings.HasPrefix(sec, "fmod_ret/") || strings.HasPrefix(sec, "fmod_ret.s/") {
				add("fmod_ret")
			}
			if strings.HasPrefix(sec, "fentry/") || strings.HasPrefix(sec, "fentry.s/") {
				hasFentry = true
			}
			if strings.HasPrefix(sec, "fexit/") || strings.HasPrefix(sec, "fexit.s/") {
				hasFexit = true
			}
			if sec == "raw_tp/sys_enter" || sec == "raw_tp/sys_exit" ||
				sec == "raw_tracepoint/sys_enter" || sec == "raw_tracepoint/sys_exit" {
				add("raw_tp_syscalls")
			}
			for _, inst := range result.program.Instructions {
				if inst.IsBuiltinCall() {
					switch asm.BuiltinFunc(inst.Constant) {
					case asm.FnSpinLock:
						add("spin-lock")
					case asm.FnTimerInit, asm.FnTimerStart:
						add("timers")
					case asm.FnTailCall:
						add("tail-call")
					case asm.FnForEachMapElem:
						add("for-each-map")
					case asm.FnProbeReadUser, asm.FnProbeReadKernel:
						add("probe-read")
					}
				}
			}
			for _, kfunc := range obj.ReferencedKfuncNames(result.program.Instructions) {
				if strings.HasPrefix(kfunc, "bpf_ksock_") {
					add("ksock")
				}
				if kfunc == "bpf_dynptr_from_file" {
					add("binary-reader")
				}
			}
		}
	}
	if hasFentry && hasFexit {
		add("fentry-fexit")
	}
	return sortedMapKeys(feats)
}

func resultHasChannels(result *compileResult) bool {
	if result == nil {
		return false
	}
	if result.channels != nil && (len(result.channels.ByGlobal) > 0 || len(result.channels.ByLocalIR) > 0) {
		return true
	}
	if result.moduleIR != nil {
		for _, global := range result.moduleIR.Globals {
			if global == nil {
				continue
			}
			typ := global.Type
			if typ == nil && global.Object != nil {
				typ = global.Object.Type()
			}
			if typ == nil {
				continue
			}
			typ = types.Unalias(typ)
			if ptr, ok := typ.(*types.Pointer); ok {
				typ = types.Unalias(ptr.Elem())
			}
			if _, isChan := typ.Underlying().(*types.Chan); isChan {
				return true
			}
		}
	}
	return false
}

func resultHasKptr(result *compileResult) bool {
	if result == nil {
		return false
	}
	for _, res := range result.mapResources {
		if res.HasKptr || res.IsGlobalKptr {
			return true
		}
	}
	if result.dynamicObjects != nil {
		if result.dynamicObjects.HasTaskOwnership {
			return true
		}
		for _, fnPlan := range result.dynamicObjects.FunctionIRs {
			if fnPlan == nil {
				continue
			}
			for _, op := range fnPlan.CallsIR {
				switch op.Kind {
				case mir.DynamicObjectAllocate,
					mir.DynamicObjectRelease,
					mir.DynamicObjectKptrAcquire,
					mir.DynamicObjectKptrSwap,
					mir.DynamicObjectKptrStore,
					mir.DynamicObjectKptrSet,
					mir.DynamicObjectKptrClear:
					return true
				}
			}
		}
	}
	return false
}

func resultHasAtomicCAS(result *compileResult) bool {
	if result == nil || result.moduleIR == nil {
		return false
	}
	for _, fn := range result.moduleIR.Functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Call == nil {
					continue
				}
				var objFunc *types.Func
				if inst.Call.StaticExt != nil {
					objFunc = inst.Call.StaticExt.Object
				} else if inst.Call.StaticCallee != nil {
					objFunc = inst.Call.StaticCallee.Object
				}
				if op, ok := syncAtomicOperationObject(objFunc); ok && (op == "CompareAndSwap" || op == "And") {
					return true
				}
			}
		}
	}
	return false
}

func hasUsedEmbeddedGlobals(globals *globalLayout, packageSources sourcePackageMap) bool {
	if globals == nil {
		return false
	}
	if len(globals.RodataEmbedFSIR) > 0 {
		return true
	}
	if len(globals.UsedIR) == 0 {
		return false
	}
	embedCache := make(map[*types.Package]map[*types.Var]loader.EmbedVarPlan)
	for global, used := range globals.UsedIR {
		if !used || global == nil || global.Object == nil || global.Object.Pkg() == nil {
			continue
		}
		pkg := global.Object.Pkg()
		plans, cached := embedCache[pkg]
		if !cached {
			if src := packageSources[pkg]; src != nil && len(src.Syntax) > 0 && src.Fset != nil && src.TypesInfo != nil {
				plans, _ = loader.ParsePackageEmbeds(src.Syntax, src.Fset, src.TypesInfo)
			}
			embedCache[pkg] = plans
		}
		if _, ok := plans[global.Object]; ok {
			return true
		}
	}
	return false
}

func collectPreInlineStdlib(module *ModuleIR) map[string]struct{} {
	pkgs := make(map[string]struct{})
	if module == nil {
		return pkgs
	}
	entryPkg, entryMod := moduleEntryIdentity(module)
	add := func(pkgPath string) {
		if isPublicStdlibPackage(pkgPath, entryPkg, entryMod) {
			pkgs[pkgPath] = struct{}{}
		}
	}
	for _, fn := range module.Functions {
		if fn == nil || fn == module.Entry {
			continue
		}
		if fn.Source != nil && fn.Source.ModulePath != "" {
			continue
		}
		addFunctionIRStdlib(fn, add)
	}
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		for _, val := range fn.Values {
			if val == nil {
				continue
			}
			if val.Kind == mir.ValGlobal && val.Global != nil {
				add(val.Global.PkgPath)
			}
		}
	}
	return pkgs
}

func collectCompileResultStdlib(
	preInline map[string]struct{},
	module *ModuleIR,
	resources map[string]mapResource,
	globals *globalLayout,
	async *asyncCompilation,
	dynamicObjects *dynamicObjectCompilation,
	slogSites []SlogSite,
	instructions asm.Instructions,
) []string {
	pkgs := make(map[string]struct{}, len(preInline))
	for pkg := range preInline {
		pkgs[pkg] = struct{}{}
	}
	entryPkg, entryMod := moduleEntryIdentity(module)
	add := func(pkgPath string) {
		if isPublicStdlibPackage(pkgPath, entryPkg, entryMod) {
			pkgs[pkgPath] = struct{}{}
		}
	}
	seenTypes := make(map[types.Type]bool)
	if module != nil {
		for _, fn := range module.Functions {
			if fn == nil {
				continue
			}
			if fn != module.Entry && (fn.Source == nil || fn.Source.ModulePath == "") {
				addFunctionIRStdlib(fn, add)
			}
			for _, blk := range fn.Blocks {
				if blk == nil {
					continue
				}
				for _, inst := range blk.Instructions {
					if inst == nil || inst.Call == nil {
						continue
					}
					addCallCommonStdlib(inst.Call, add)
				}
			}
			isUserFunc := fn.PkgPath == entryPkg || (entryMod != "" && (fn.PkgPath == entryMod || strings.HasPrefix(fn.PkgPath, entryMod+"/")))
			for _, val := range fn.Values {
				if val == nil {
					continue
				}
				switch val.Kind {
				case mir.ValGlobal:
					if val.Global != nil {
						add(val.Global.PkgPath)
					}
				case mir.ValFunc:
					if val.Callee != nil {
						addFunctionIRStdlib(val.Callee, add)
					}
					if val.ExtFunc != nil {
						addExternalFuncStdlib(val.ExtFunc, add)
					}
				}
				if isUserFunc && val.Type != nil {
					collectStdlibNamedType(val.Type, entryPkg, entryMod, add, seenTypes)
				}
			}
		}
		for _, global := range module.Globals {
			if global == nil {
				continue
			}
			add(global.PkgPath)
			collectStdlibNamedType(global.Type, entryPkg, entryMod, add, seenTypes)
		}
	}
	for _, res := range resources {
		collectStdlibNamedType(res.KeyType, entryPkg, entryMod, add, seenTypes)
		collectStdlibNamedType(res.ValueType, entryPkg, entryMod, add, seenTypes)
		collectStdlibNamedType(res.EventType, entryPkg, entryMod, add, seenTypes)
	}
	if globals != nil {
		for global, used := range globals.UsedIR {
			if !used || global == nil {
				continue
			}
			add(global.PkgPath)
			collectStdlibNamedType(global.Type, entryPkg, entryMod, add, seenTypes)
		}
	}
	if len(slogSites) > 0 {
		add("log/slog")
	}
	if async != nil {
		for _, site := range async.Sites {
			if site != nil && site.Kind == mir.AsyncTimerSite {
				add("time")
				break
			}
		}
	}
	if dynamicObjects != nil && dynamicObjects.HasKernelSocket {
		add("net")
	}
	for _, inst := range instructions {
		if !inst.IsBuiltinCall() {
			continue
		}
		switch asm.BuiltinFunc(inst.Constant) {
		case asm.FnSpinLock:
			add("sync")
		case asm.FnTimerInit, asm.FnTimerStart:
			add("time")
		}
	}
	return sortedMapKeys(pkgs)
}

func moduleEntryIdentity(module *ModuleIR) (entryPkg, entryMod string) {
	if module == nil || module.Entry == nil {
		return "", ""
	}
	entryPkg = module.Entry.PkgPath
	if module.Entry.Source != nil {
		entryMod = module.Entry.Source.ModulePath
	}
	return entryPkg, entryMod
}

func addFunctionIRStdlib(fn *FunctionIR, add func(string)) {
	if fn == nil {
		return
	}
	add(fn.PkgPath)
	if fn.Object != nil && fn.Object.Pkg() != nil {
		add(fn.Object.Pkg().Path())
	}
	if fn.Origin != nil {
		add(fn.Origin.PkgPath)
	}
	if fn.OriginExt != nil {
		addExternalFuncStdlib(fn.OriginExt, add)
	}
}

func addExternalFuncStdlib(ext *ExternalFunc, add func(string)) {
	if ext == nil {
		return
	}
	add(ext.PkgPath)
	if ext.Object != nil && ext.Object.Pkg() != nil {
		add(ext.Object.Pkg().Path())
	}
	if ext.Origin != nil {
		add(ext.Origin.PkgPath)
		if ext.Origin.Object != nil && ext.Origin.Object.Pkg() != nil {
			add(ext.Origin.Object.Pkg().Path())
		}
	}
}

func addCallCommonStdlib(call *CallCommonIR, add func(string)) {
	if call == nil {
		return
	}
	if call.StaticCallee != nil {
		addFunctionIRStdlib(call.StaticCallee, add)
	}
	if call.StaticExt != nil {
		addExternalFuncStdlib(call.StaticExt, add)
	}
	for _, target := range call.StaticTargets {
		addFunctionIRStdlib(target, add)
	}
	for _, ext := range call.ExternalTargets {
		addExternalFuncStdlib(ext, add)
	}
	if call.Method != nil {
		if call.Method.Pkg() != nil {
			add(call.Method.Pkg().Path())
		}
		if sig, ok := call.Method.Type().(*types.Signature); ok && sig.Recv() != nil {
			recv := types.Unalias(sig.Recv().Type())
			if ptr, ok := recv.(*types.Pointer); ok {
				recv = types.Unalias(ptr.Elem())
			}
			if named, ok := recv.(*types.Named); ok && named.Obj() != nil && named.Obj().Pkg() != nil {
				add(named.Obj().Pkg().Path())
			}
		}
	}
}

func collectStdlibNamedType(typ types.Type, entryPkg, entryMod string, add func(string), seen map[types.Type]bool) {
	if typ == nil || seen[typ] {
		return
	}
	seen[typ] = true
	typ = types.Unalias(typ)
	switch t := typ.(type) {
	case *types.Named:
		if typeObj := t.Obj(); typeObj != nil && typeObj.Pkg() != nil {
			pkgPath := typeObj.Pkg().Path()
			if isPublicStdlibPackage(pkgPath, entryPkg, entryMod) {
				add(pkgPath)
				return
			}
			if pkgPath == entryPkg || (entryMod != "" && (pkgPath == entryMod || strings.HasPrefix(pkgPath, entryMod+"/"))) {
				collectStdlibNamedType(t.Underlying(), entryPkg, entryMod, add, seen)
			}
		}
	case *types.Pointer:
		collectStdlibNamedType(t.Elem(), entryPkg, entryMod, add, seen)
	case *types.Slice:
		collectStdlibNamedType(t.Elem(), entryPkg, entryMod, add, seen)
	case *types.Array:
		collectStdlibNamedType(t.Elem(), entryPkg, entryMod, add, seen)
	case *types.Map:
		collectStdlibNamedType(t.Key(), entryPkg, entryMod, add, seen)
		collectStdlibNamedType(t.Elem(), entryPkg, entryMod, add, seen)
	case *types.Chan:
		collectStdlibNamedType(t.Elem(), entryPkg, entryMod, add, seen)
	case *types.Struct:
		for i := range t.NumFields() {
			collectStdlibNamedType(t.Field(i).Type(), entryPkg, entryMod, add, seen)
		}
	}
}

func isPublicStdlibPackage(pkgPath, entryPkg, entryMod string) bool {
	if pkgPath == "" || pkgPath == entryPkg || pkgPath == "main" || pkgPath == "command-line-arguments" || pkgPath == "unsafe" || pkgPath == "C" {
		return false
	}
	if pkgPath[0] < 'a' || pkgPath[0] > 'z' {
		return false
	}
	if entryMod != "" && (pkgPath == entryMod || strings.HasPrefix(pkgPath, entryMod+"/")) {
		return false
	}
	first := pkgPath
	if slash := strings.IndexByte(first, '/'); slash >= 0 {
		first = first[:slash]
	}
	if strings.ContainsRune(first, '.') {
		return false
	}
	for i := range len(pkgPath) {
		c := pkgPath[i]
		if !((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '/' || c == '_' || c == '-') {
			return false
		}
	}
	if pkgPath == "internal" || strings.HasPrefix(pkgPath, "internal/") ||
		strings.Contains(pkgPath, "/internal/") || strings.HasSuffix(pkgPath, "/internal") ||
		strings.HasPrefix(pkgPath, "vendor/") {
		return false
	}
	return true
}

func sortedMapKeys(set map[string]struct{}) []string {
	if len(set) == 0 {
		return nil
	}
	out := make([]string, 0, len(set))
	for key := range set {
		out = append(out, key)
	}
	sort.Strings(out)
	return out
}

func validateStructOpsTableSelection(pkg *sourcePackage, candidates []packageEntry, entry string, split bool, sourcePackagePath string) error {
	directives, err := parsePackageDirectives(pkg, sourcePackagePath)
	if err != nil {
		return err
	}
	if len(directives.structOpsMembers) == 0 {
		return nil
	}
	selectedByTable := make(map[string]int)
	for _, candidate := range candidates {
		if candidate.contract.target.kind == targetStructOps && candidate.contract.target.table != "" {
			selectedByTable[candidate.contract.target.table]++
		}
	}
	for tableName, selectedCount := range selectedByTable {
		totalCount := len(directives.structOpsMembers[tableName])
		if totalCount > 1 && split {
			return FormatError("ruraq: struct_ops table %q has %d callbacks and cannot be split across separate ELFs with -split", tableName, totalCount)
		}
		if entry != "" && selectedCount < totalCount {
			return FormatError("ruraq: struct_ops table %q has %d callbacks and cannot be partially selected with -entry %q", tableName, totalCount, entry)
		}
	}
	return nil
}

func uniqueSortedPaths(paths []string) []string {
	sort.Strings(paths)
	if len(paths) < 2 {
		return paths
	}
	unique := paths[:1]
	for _, path := range paths[1:] {
		if path != unique[len(unique)-1] {
			unique = append(unique, path)
		}
	}
	return unique
}

func namespaceCompileResult(result *compileResult, prefix string) error {
	replacements := make(map[string]string, len(result.functionSymbols))
	for index, symbol := range result.functionSymbols {
		if symbol == "" {
			return FormatError("empty function symbol at index %d", index)
		}
		replacements[symbol] = prefix + symbol
	}
	for index := range result.program.Instructions {
		instruction := result.program.Instructions[index]
		if replacement := replacements[instruction.Symbol()]; replacement != "" {
			instruction = instruction.WithSymbol(replacement)
		}
		if replacement := replacements[instruction.Reference()]; replacement != "" {
			instruction = instruction.WithReference(replacement)
		}
		if metadata := btf.FuncMetadata(&instruction); metadata != nil {
			copy := *metadata
			if copy.Linkage != btf.GlobalFunc || (index == 0 && result.program.SectionName != ".text") {
				copy.Name = prefix + metadata.Name
			}
			instruction = btf.WithFuncMetadata(instruction, &copy)
		}
		result.program.Instructions[index] = instruction
	}
	for index := range result.dataSections {
		oldName := result.dataSections[index].Name
		if isGlobalDataSection(oldName) {
			continue
		}
		newName := oldName + "." + strings.TrimSuffix(strings.Trim(prefix, "_"), "_")
		if spec := result.maps[oldName]; spec != nil {
			delete(result.maps, oldName)
			spec.Name = newName
			result.maps[newName] = spec
		}
		if resource, ok := result.mapResources[oldName]; ok {
			delete(result.mapResources, oldName)
			resource.Name = newName
			result.mapResources[newName] = resource
		}
		result.dataSections[index].Name = newName
		for instructionIndex := range result.program.Instructions {
			instruction := result.program.Instructions[instructionIndex]
			if instruction.Reference() == oldName {
				result.program.Instructions[instructionIndex] = instruction.WithReference(newName)
			}
		}
	}
	for index, symbol := range result.functionSymbols {
		result.functionSymbols[index] = replacements[symbol]
	}
	for index := range result.coreRelocations {
		if replacement := replacements[result.coreRelocations[index].Symbol]; replacement != "" {
			result.coreRelocations[index].Symbol = replacement
		}
	}
	if result.btfSources != nil {
		sources := make(map[string]btfSourceLocation, len(result.btfSources))
		for symbol, source := range result.btfSources {
			if replacement := replacements[symbol]; replacement != "" {
				symbol = replacement
			}
			sources[symbol] = source
		}
		result.btfSources = sources
	}
	return nil
}

func mergeCompileMaps(specs map[string]*ebpf.MapSpec, resources map[string]mapResource, addSpecs map[string]*ebpf.MapSpec, addResources map[string]mapResource) error {
	for name, spec := range addSpecs {
		if previous := specs[name]; previous != nil {
			previousResource, previousOK := resources[name]
			resource, resourceOK := addResources[name]
			if previousOK && resourceOK && previousResource.DataSection && resource.DataSection {
				if previous.Type != spec.Type || previous.KeySize != spec.KeySize || previous.MaxEntries != spec.MaxEntries || previous.Flags != spec.Flags {
					return FormatError("data section %q has conflicting map definitions", name)
				}
				continue
			}
			if previousOK != resourceOK || (previousOK && previousResource.DataSection != resource.DataSection) {
				return FormatError("map %q conflicts with a data section", name)
			}
			if previous.Type != spec.Type || previous.KeySize != spec.KeySize || previous.ValueSize != spec.ValueSize || previous.MaxEntries != spec.MaxEntries || previous.Flags != spec.Flags || previous.Pinning != spec.Pinning {
				return FormatError("map %q has conflicting definitions", name)
			}
			if previousOK != resourceOK || (previousOK && (previousResource.Kind != resource.Kind || previousResource.KeySize != resource.KeySize || previousResource.ValueSize != resource.ValueSize || previousResource.MaxEntries != resource.MaxEntries || previousResource.ChannelIdentity != resource.ChannelIdentity)) {
				return FormatError("map %q has conflicting BTF layouts", name)
			}
			if previousOK {
				mergedSites, err := mergeChannelDiagnosticSites(name, previousResource.ChannelDiagnosticSites, resource.ChannelDiagnosticSites, spec.MaxEntries)
				if err != nil {
					return err
				}
				previousResource.ChannelDiagnosticSites = mergedSites
				resources[name] = previousResource
			}
			continue
		}
		specs[name] = spec
		if resource, ok := addResources[name]; ok {
			resources[name] = resource
		}
	}
	return nil
}

func mergeChannelDiagnosticSites(name string, left, right map[uint32]string, limit uint32) (map[uint32]string, error) {
	if len(left) == 0 && len(right) == 0 {
		return nil, nil
	}
	merged := make(map[uint32]string, len(left)+len(right))
	for id, site := range left {
		merged[id] = site
	}
	for id, site := range right {
		if previous, exists := merged[id]; exists && previous != site {
			return nil, FormatError("map %q has a channel diagnostic ID collision between %s and %s", name, previous, site)
		}
		merged[id] = site
	}
	if uint64(len(merged)) > uint64(limit) {
		return nil, FormatError("map %q requires %d channel diagnostic entries; the package ELF limit is %d", name, len(merged), limit)
	}
	return merged, nil
}

type DiagnosticSpec = diag.Spec

type Phase = diag.Phase

type diagnosticError = diag.Error

const PhaseLoad = diag.Load

const PhaseMIR = diag.MIR

const PhaseAnalyze = diag.Analyze

const PhaseLower = diag.Lower

const PhaseRegalloc = diag.Regalloc

const PhaseEmit = diag.Emit

const PhaseVerify = diag.Verify

func Diagnostics() []DiagnosticSpec { return diag.Specs() }

func DiagnosticCode(err error) string { return diag.CodeString(err) }

func FormatError(format string, args ...any) error { return diag.Errorf(format, args...) }

func WrapError(operation string, cause error) error { return diag.Wrap(operation, cause) }

func wrapPackageDiagnostic(packagePath, operation string, cause error) error {
	return diag.WrapPackage(packagePath, operation, cause)
}

func FormatBuildError(dir string, err error) error { return diag.FormatBuild(dir, err) }

func NewLogger(w io.Writer, level logslog.Level, jsonFormat bool, phases ...Phase) *logslog.Logger {
	return diag.NewLogger(w, level, jsonFormat, phases...)
}

type CapabilityRequirement = isa.Requirement

type CapabilityError = isa.CapabilityError

type VerifyResult = isa.VerifyResult

type VerifierPointerClass = isa.VerifierPointerClass

const VerifierScalar = isa.VerifierScalar

const VerifierStackPointer = isa.VerifierStackPointer

const VerifierMapValuePointer = isa.VerifierMapValuePointer

const VerifierContextPointer = isa.VerifierContextPointer

const VerifierUnknownPointer = isa.VerifierUnknownPointer

const VerifierPacketPointer = isa.VerifierPacketPointer

const VerifierPacketEndPointer = isa.VerifierPacketEndPointer

const VerifierBTFPointer = isa.VerifierBTFPointer

const VerifierArenaPointer = isa.VerifierArenaPointer

var currentBPF = isa.Current

func VerifyObject(object []byte, entry string, kernelBTF *btf.Spec) (*VerifyResult, error) {
	return isa.VerifyObject(object, entry, kernelBTF)
}

func RequirementsForProgram(program *ebpf.ProgramSpec, maps map[string]*ebpf.MapSpec) []CapabilityRequirement {
	return isa.RequirementsForProgram(program, maps)
}

type ELFInspection = obj.Inspection

type SlogNote = obj.SlogNote

type SlogField = obj.SlogField

type SlogSite = obj.SlogSite

type rodataBuilder = obj.RodataBuilder

type coreRelocation = obj.CORERelocation

type kernelProjection = obj.KernelProjection

type btfSourceLocation = obj.SourceLocation

type objectDataSection = obj.DataSection

const bpfFlagSleepable uint32 = 0x10

const bpfFlagXDPHasFrags uint32 = 0x20

type objectProgram struct {
	program         *ebpf.ProgramSpec
	contract        *programContract
	functionSymbols []string
	dataSections    []objectDataSection
	includeBTF      bool
	coreRelocations []coreRelocation
	btfTypes        []btf.Type
	btfSources      map[string]btfSourceLocation
	structOps       *btf.Struct
	slogSites       []SlogSite
}

func toObjProgram(item objectProgram) obj.Program {
	table := ""
	if item.contract != nil {
		table = item.contract.target.table
	}
	return obj.Program{
		Program:         item.program,
		HasContract:     item.contract != nil,
		StructOpsTable:  table,
		FunctionSymbols: item.functionSymbols,
		DataSections:    item.dataSections,
		IncludeBTF:      item.includeBTF,
		CORERelocations: item.coreRelocations,
		BTFTypes:        item.btfTypes,
		BTFSources:      item.btfSources,
		StructOps:       item.structOps,
		SlogSites:       item.slogSites,
	}
}

func toObjMapDescriptor(r mapResource, spec *ebpf.MapSpec) obj.MapDescriptor {
	var inner *obj.MapDescriptor
	if r.InnerMap != nil {
		var innerSpec *ebpf.MapSpec
		if spec != nil {
			innerSpec = spec.InnerMap
		}
		d := toObjMapDescriptor(*r.InnerMap, innerSpec)
		inner = &d
	}
	var pinning ebpf.PinType
	if spec != nil {
		pinning = spec.Pinning
	}
	return obj.MapDescriptor{
		Name:           r.Name,
		Kind:           r.Kind,
		KeyType:        r.KeyType,
		ValueType:      r.ValueType,
		Sizes:          r.Sizes,
		KeyBTF:         r.KeyBTF,
		ValueBTF:       r.ValueBTF,
		MaxEntries:     r.MaxEntries,
		MapFlags:       r.MapFlags,
		MapExtra:       r.MapExtra,
		Pinning:        pinning,
		DataSection:    r.DataSection,
		OmitBTFKey:     r.OmitBTFKey,
		OmitBTFValue:   r.OmitBTFValue,
		OmitMaxEntries: r.OmitMaxEntries,
		InnerMap:       inner,
	}
}

func toObjMapDescriptors(resources map[string]mapResource, specs map[string]*ebpf.MapSpec) map[string]obj.MapDescriptor {
	if resources == nil {
		return nil
	}
	out := make(map[string]obj.MapDescriptor, len(resources))
	for name, r := range resources {
		out[name] = toObjMapDescriptor(r, specs[name])
	}
	return out
}

func writeELFObject(program *ebpf.ProgramSpec, contract *programContract, functionSymbols []string, maps map[string]*ebpf.MapSpec, mapResources map[string]mapResource, dataSections []objectDataSection, byteOrder binary.ByteOrder, includeBTF bool, coreRelocations []coreRelocation, btfTypes []btf.Type, btfSources map[string]btfSourceLocation, sourcePackagePath string, structOps *btf.Struct, slogSiteLists ...[]SlogSite) ([]byte, error) {
	table := ""
	if contract != nil {
		table = contract.target.table
	}
	return obj.WriteELFObject(program, contract != nil, table, functionSymbols, maps, toObjMapDescriptors(mapResources, maps), dataSections, byteOrder, includeBTF, coreRelocations, btfTypes, btfSources, sourcePackagePath, structOps, slogSiteLists...)
}

func writeELFPrograms(programs []objectProgram, maps map[string]*ebpf.MapSpec, mapResources map[string]mapResource, byteOrder binary.ByteOrder, includeBTF bool, sourcePackagePath string) ([]byte, error) {
	converted := make([]obj.Program, len(programs))
	for i, p := range programs {
		converted[i] = toObjProgram(p)
	}
	return obj.WriteELFPrograms(converted, maps, toObjMapDescriptors(mapResources, maps), byteOrder, includeBTF, sourcePackagePath)
}

func sourceLocationForBTF(function *FunctionIR, fileSet *token.FileSet) (btfSourceLocation, error) {
	if function == nil {
		return btfSourceLocation{}, FormatError("function has no source position for BTF line info")
	}
	return obj.SourceLocationForPos(function.Pos, function.PkgPath, fileSet)
}

func functionBTFMetadataWithLayout(function *FunctionIR, sourcePackagePath string, sizes types.Sizes, entry bool, plannedLayout *CallLayout) (*btf.Func, error) {
	if function == nil || function.Signature == nil || function.Name == "" {
		return nil, FormatError("cannot describe an unnamed or untyped BPF function in BTF")
	}
	sig := obj.FuncSignature{Name: function.Name}
	if !entry {
		if plannedLayout == nil {
			return nil, FormatError("BPF function ABI is missing from the pre-codegen resource plan")
		}
		if plannedLayout.Kind == FrameABI {
			sig.FrameABI = true
			sig.ArgsFrameType = plannedLayout.Arguments.Type
			sig.HasResultFrame = plannedLayout.HasResults
			sig.ResultFrameType = plannedLayout.Results.Type
			return obj.FunctionBTFMetadata(sig, sourcePackagePath, sizes)
		}
	}
	if resultType, indirect := subprogramIndirectResultType(function.Signature); indirect {
		sig.IndirectResult = resultType
	}
	if receiver := function.Signature.Recv(); receiver != nil {
		sig.Params = append(sig.Params, obj.FuncParam{Name: receiver.Name(), Type: receiver.Type()})
	}
	for index := range function.Signature.Params().Len() {
		p := function.Signature.Params().At(index)
		sig.Params = append(sig.Params, obj.FuncParam{Name: p.Name(), Type: p.Type()})
	}
	if !subprogramUsesIndirectResult(function.Signature) && function.Signature.Results().Len() == 1 {
		sig.Result = function.Signature.Results().At(0).Type()
	}
	return obj.FunctionBTFMetadata(sig, sourcePackagePath, sizes)
}

func btfTypeForGo(typ types.Type, sourcePackagePath string, sizes types.Sizes) (btf.Type, error) {
	return obj.BTFTypeForGo(typ, sourcePackagePath, sizes)
}

func namedContextType(typ *types.Named, sourcePackagePath string) bool {
	return obj.NamedContextType(typ, sourcePackagePath)
}

func kernelTypeRootName(typ types.Type, packagePath string) (string, bool) {
	return obj.KernelTypeRootName(typ, packagePath)
}

func kernelProjectionFromGoType(typ types.Type, packagePath string, sizes types.Sizes) (*kernelProjection, error) {
	return obj.KernelProjectionFromGoType(typ, packagePath, sizes)
}

func resolveKernelProjectionFromReference(projection *kernelProjection, reference btf.Type) error {
	return obj.ResolveKernelProjectionFromReference(projection, reference)
}

func validateKernelProjectionTypes(relocations []coreRelocation, reference *btf.Spec) error {
	return obj.ValidateKernelProjectionTypes(relocations, reference)
}

func InspectELF(object []byte) (ELFInspection, error) { return obj.Inspect(object) }

func ParseSlogSites(object []byte) ([]SlogSite, error) { return obj.ParseSlogSites(object) }

func newRodataBuilder(existing *objectDataSection) *rodataBuilder {
	return obj.NewRodataBuilder(existing)
}

func rodataBuilderSection(b *rodataBuilder) (objectDataSection, bool) {
	return b.Section()
}

func normalizeObjectDataSection(section objectDataSection) objectDataSection {
	return obj.NormalizeDataSection(section)
}

func validObjectDataSectionName(name string) bool { return obj.ValidDataSectionName(name) }

func sectionSize(section objectDataSection) uint64 { return obj.SectionSize(section) }

type SourcePackage = mir.SourcePackage

type ModuleIR = mir.Module

type FunctionIR = mir.Func

type BlockIR = mir.Block

type InstructionIR = mir.Inst

type ValueIR = mir.Value

type ValueID = mir.ValueID

type ValueKind = mir.ValueKind

type GlobalIR = mir.Global

type ExternalFunc = mir.ExternalFunc

type CallCommonIR = mir.CallCommon

type PhiEdgeIR = mir.PhiEdge

type SelectDataIR = mir.SelectData

type SelectStateIR = mir.SelectState

type CallEdgeIR = mir.CallEdge

type FunctionParameterPlanIR = mir.FunctionParameterPlan

type IROperation = mir.Op

type CallKind = mir.CallKind

type callResolution = mir.CallResolution

type ProofRule = mir.ProofKind

type ProofWitness = mir.ProofWitness

type MemoryAccessMode = mir.MemoryAccessMode

type mapDirectiveBinding = mir.MapDirectiveBinding

type boundedRecursiveCall = mir.BoundedRecursiveCall

type EffectSummary = mir.EffectSummary

type EscapeSink = mir.EscapeSink

type EscapeFact = mir.EscapeFact

type EscapeSummary = mir.EscapeSummary

type RegionKind = mir.RegionKind

type MemoryLifetimeKind = mir.MemoryLifetimeKind

type MemoryLifetime = mir.MemoryLifetime

type MemoryRegion = mir.MemoryRegion

type MemoryRef = mir.MemoryRef

type MemoryAccessRange = mir.MemoryAccessRange

type MemoryAccess = mir.MemoryAccess

// kernelBTFLoader wraps mir.KernelBTFLoader with sync.Once so parallel package
// workers sharing a module or host BTF loader remain race-free.
type kernelBTFLoader struct {
	Explicit *btf.Spec
	Path     string

	once sync.Once
	spec *btf.Spec
	err  error
}

func (l *kernelBTFLoader) Load() (*btf.Spec, error) {
	if l != nil && l.Explicit != nil {
		return l.Explicit, nil
	}
	if l == nil {
		var tmp mir.KernelBTFLoader
		return tmp.Load()
	}
	l.once.Do(func() {
		inner := mir.KernelBTFLoader{Path: l.Path}
		l.spec, l.err = inner.Load()
	})
	return l.spec, l.err
}

type ABIKind = mir.ABIKind

type ABIField = mir.ABIField

type ABIFrame = mir.ABIFrame

type CallLayout = mir.CallLayout

const NoValue = mir.NoValue

const ValInvalid = mir.ValInvalid

const ValParam = mir.ValParam

const ValFreeVar = mir.ValFreeVar

const ValConst = mir.ValConst

const ValGlobal = mir.ValGlobal

const ValFunc = mir.ValFunc

const ValBuiltin = mir.ValBuiltin

const ValInstr = mir.ValInstr

const IROpUnknown = mir.OpUnknown

const IROpAlloc = mir.OpAlloc

const IROpPhi = mir.OpPhi

const IROpCall = mir.OpCall

const IROpGo = mir.OpGo

const IROpDefer = mir.OpDefer

const IROpRunDefers = mir.OpRunDefers

const IROpStore = mir.OpStore

const IROpUnOp = mir.OpUnOp

const IROpBinOp = mir.OpBinOp

const IROpConvert = mir.OpConvert

const IROpChangeType = mir.OpChangeType

const IROpField = mir.OpField

const IROpFieldAddr = mir.OpFieldAddr

const IROpIndex = mir.OpIndex

const IROpIndexAddr = mir.OpIndexAddr

const IROpSlice = mir.OpSlice

const IROpMakeSlice = mir.OpMakeSlice

const IROpMakeMap = mir.OpMakeMap

const IROpMakeChan = mir.OpMakeChan

const IROpMakeClosure = mir.OpMakeClosure

const IROpSend = mir.OpSend

const IROpSelect = mir.OpSelect

const IROpLookup = mir.OpLookup

const IROpMapUpdate = mir.OpMapUpdate

const IROpRange = mir.OpRange

const IROpNext = mir.OpNext

const IROpIf = mir.OpIf

const IROpJump = mir.OpJump

const IROpReturn = mir.OpReturn

const IROpPanic = mir.OpPanic

const IROpExtract = mir.OpExtract

const IROpChangeInterface = mir.OpChangeInterface

const IROpMakeInterface = mir.OpMakeInterface

const IROpTypeAssert = mir.OpTypeAssert

const IROpTypeSwitch = mir.OpTypeSwitch

const IROpMultiConvert = mir.OpMultiConvert

const IROpSliceToArrayPointer = mir.OpSliceToArrayPointer

const CallDirect = mir.CallDirect

const CallDeferred = mir.CallDeferred

const CallAsynchronous = mir.CallAsynchronous

const CallInterface = mir.CallInterface

const callResolveMandatoryBoundary = mir.CallResolveMandatoryBoundary

const callResolveNecessarySpecialization = mir.CallResolveNecessarySpecialization

const exactContractCompilerIntrinsic = mir.ExactContractCompilerIntrinsic

const exactContractSemanticOp = mir.ExactContractSemanticOp

const exactContractMathRandV2 = mir.ExactContractMathRandV2

const exactContractTimeStdlib = mir.ExactContractTimeStdlib

const exactContractTaskIdentity = mir.ExactContractTaskIdentity

const exactContractSlog = mir.ExactContractSlog

const exactContractUnsafe = mir.ExactContractUnsafe

const exactContractMathFloatBits = mir.ExactContractMathFloatBits

const exactContractBoolToUint8 = mir.ExactContractBoolToUint8

const exactContractWriteString = mir.ExactContractWriteString

const exactContractByteAlgLeaf = mir.ExactContractByteAlgLeaf

const exactContractErrorsIs = mir.ExactContractErrorsIs

const exactContractFNV = mir.ExactContractFNV

const exactContractNetip = mir.ExactContractNetip

const exactContractRuntimeCallers = mir.ExactContractRuntimeCallers

const exactContractNetUDPAddr = mir.ExactContractNetUDPAddr

const exactContractPtraceRegsPC = mir.ExactContractPtraceRegsPC

const ProofStaticCallTarget = mir.ProofStaticCallTarget

const ProofStableRegionIdentity = mir.ProofStableRegionIdentity

const ProofPointerClassPreserved = mir.ProofPointerClassPreserved

const ProofBoundedResource = mir.ProofBoundedResource

const ProofSubprogramABI = mir.ProofSubprogramABI

const ProofMemoryRegion = mir.ProofMemoryRegion

const ProofMemoryRange = mir.ProofMemoryRange

const ProofMemoryUnknown = mir.ProofMemoryUnknown

const ProofPointerClass = mir.ProofPointerClass

const ProofEscapeAnalysis = mir.ProofEscapeAnalysis

const ProofRepeatedDeferBound = mir.ProofRepeatedDeferBound

const ProofPanicRecovery = mir.ProofPanicRecovery

const ProofOwnership = mir.ProofOwnership

const MemoryRead = mir.MemoryRead

const MemoryWrite = mir.MemoryWrite

const EscapeReturn = mir.EscapeReturn

const EscapePersistentStore = mir.EscapePersistentStore

const EscapeAsyncLaunch = mir.EscapeAsyncLaunch

const EscapeChannelSend = mir.EscapeChannelSend

const EscapeUnknownCall = mir.EscapeUnknownCall

const EscapeCallee = mir.EscapeCallee

const RegionUnknown = mir.RegionUnknown

const RegionStack = mir.RegionStack

const RegionBorrowed = mir.RegionBorrowed

const RegionCaptured = mir.RegionCaptured

const RegionGlobal = mir.RegionGlobal

const RegionMapValue = mir.RegionMapValue

const RegionLocalMap = mir.RegionLocalMap

const RegionChannel = mir.RegionChannel

const RegionSliceBacking = mir.RegionSliceBacking

const RegionRegister = mir.RegionRegister

const RegionRodata = mir.RegionRodata

const RegionGlobalData = mir.RegionGlobalData

const RegionGlobalBSS = mir.RegionGlobalBSS

const RegionPacket = mir.RegionPacket

const RegionScratchpad = mir.RegionScratchpad

const RegionContext = mir.RegionContext

const RegionOwnedObject = mir.RegionOwnedObject

const RegionArena = mir.RegionArena

const RegionKernel = mir.RegionKernel

const LifetimeUnknown = mir.LifetimeUnknown

const LifetimeInstruction = mir.LifetimeInstruction

const LifetimeFunction = mir.LifetimeFunction

const LifetimeBorrowed = mir.LifetimeBorrowed

const LifetimeCapture = mir.LifetimeCapture

const LifetimeProgram = mir.LifetimeProgram

const LifetimeMapValue = mir.LifetimeMapValue

const LifetimeCallback = mir.LifetimeCallback

const LifetimeOwnedObject = mir.LifetimeOwnedObject

const trampolineSlotSize = mir.TrampolineSlotSize

const RegABI = mir.RegABI

const FrameABI = mir.FrameABI

func moduleOwnership(m *ModuleIR) *dynamicObjectCompilation {
	if m == nil || m.Ownership == nil {
		return nil
	}
	v, _ := m.Ownership.(*dynamicObjectCompilation)
	return v
}

func moduleArena(m *ModuleIR) *arenaCompilation {
	if m == nil || m.Arena == nil {
		return nil
	}
	v, _ := m.Arena.(*arenaCompilation)
	return v
}

func VerifyModuleIR(module *ModuleIR) error { return mir.VerifyModule(module) }

func qualifiedFunctionIR(fn *FunctionIR) string { return fn.QualifiedName() }

func populateIRMemoryRefs(module *ModuleIR, function *FunctionIR) {
	mir.PopulateMemoryRefs(module, function)
}

func trampolineBasicKind(typ btf.Type) types.BasicKind { return mir.TrampolineBasicKind(typ) }

func isBTFStructPointerNamed(typ btf.Type, name string) bool {
	return mir.IsBTFStructPointerNamed(typ, name)
}

func fixedWidthBasicKind(typ types.Type) types.BasicKind { return mir.FixedWidthBasicKind(typ) }

func subprogramUsesIndirectResult(sig *types.Signature) bool {
	return mir.SubprogramUsesIndirectResult(sig)
}

func subprogramIndirectResultType(sig *types.Signature) (types.Type, bool) {
	return mir.SubprogramIndirectResultType(sig)
}

type EmbedEntry = mir.EmbedEntry

type sourcePackage = loader.SourcePackage

type sourcePackageMap = loader.SourcePackageMap

type compilePackage = loader.CompiledPkg

type globalLayout = mir.GlobalLayout

type rodataSliceInfo = mir.RodataSliceInfo

type rodataStringEntry = mir.RodataStringEntry

type rodataMemFieldInfo = mir.RodataMemFieldInfo

type RodataEmbedFSInfo = mir.RodataEmbedFSInfo

type RodataErrorSentinelInfo = mir.RodataErrorSentinelInfo

type FunctionBudget = check.FunctionBudget

type CallSiteIRPlan = check.CallSiteIRPlan

type CallSitePlan = check.CallSitePlan

type FunctionPlan = check.FunctionPlan

type resourcePlan = check.ResourcePlan

type scratchpadCompilation = check.ScratchpadCompilation

const MaxCallDepth = check.MaxCallDepth

const MaxFunctions = check.MaxFunctions

const MaxRecursionDepth = check.MaxRecursionDepth

const maxCallDepth = check.MaxCallDepth

const maxFunctions = check.MaxFunctions

const maxScratchpadValueSize = check.MaxScratchpadValueSize

func isGlobalDataSection(name string) bool { return mir.IsGlobalDataSection(name) }

func RodataStringGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataStringEntry, bool) {
	return mir.RodataStringGlobalForValue(fn, val, globals)
}

func RodataEmbedFSGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, RodataEmbedFSInfo, bool) {
	return mir.RodataEmbedFSGlobalForValue(fn, val, globals)
}

func DataSliceGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataSliceInfo, bool) {
	return mir.DataSliceGlobalForValue(fn, val, globals)
}

func RodataErrorSentinelForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, RodataErrorSentinelInfo, bool) {
	return mir.RodataErrorSentinelForValue(fn, val, globals)
}

func RodataMemPtrForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataMemFieldInfo, bool) {
	return mir.RodataMemPtrForValue(fn, val, globals)
}

func HydratedFuncGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, ast.Expr, bool) {
	return mir.HydratedFuncGlobalForValue(fn, val, globals)
}

func addGlobalLayoutMaps(specs map[string]*ebpf.MapSpec, resources map[string]mapResource, sources []objectDataSection) error {
	for _, section := range sources {
		if err := addObjectDataSectionMap(specs, resources, section); err != nil {
			return err
		}
	}
	return nil
}

func globalPlanHooks() loader.GlobalPlanHooks {
	return loader.GlobalPlanHooks{
		IsMapDescriptor:       isMapDescriptorIR,
		IsMapDescriptorObject: isMapDescriptorObject,
		ResolveNetipInit: func(layout *mir.GlobalLayout, global *mir.Global) (any, error) {
			if layout == nil || global == nil {
				return nil, FormatError("netip global requires a constant MustParse initializer")
			}
			return netipInitializer(global, layout.Module)
		},
		IsBPFArrayGlobal: func(global *mir.Global, ruraqPackagePath string) bool {
			kind, ok := mapResourceTypeForGlobal(global, ruraqPackagePath)
			return ok && kind.Kind == ebpf.Array
		},
	}
}

func loaderBuildHooks() loader.BuildHooks {
	return loader.BuildHooks{
		ResolveCall: resolveCallTarget,
		PostPreCallback: func(module *mir.Module, skipMemoryRefs bool) {
			monomorphizeFuncParamsIR(module, skipMemoryRefs)
			fuseFuncReturningProducersIR(module, skipMemoryRefs)
		},
		PostBuild: func(module *mir.Module, sources loader.SourcePackageMap, sourcePackagePath string) error {
			if err := annotateGlobalMapDescriptorsIR(module, sources, sourcePackagePath); err != nil {
				return err
			}
			fuseCanonicalLPMLoopsIR(module, sourcePackagePath)
			return nil
		},
	}
}

func (compiler *Compiler) reachableHooks() loader.ReachableHooks {
	return loader.ReachableHooks{
		Build:                           loaderBuildHooks(),
		Global:                          globalPlanHooks(),
		Logger:                          compiler.log(PhaseMIR),
		MaxFunctions:                    maxFunctions,
		PlanBoundedRecursion:            planBoundedRecursiveCallsIR,
		SupportedProgramArraySig:        supportedProgramArraySignature,
		IsProgramArrayType:              isProgramArrayType,
		BindDynamicObjectInterfaceCalls: bindDynamicObjectInterfaceExternalCalls,
		BindXDPFragmentReadAtCalls:      bindXDPFragmentReadAtExternalCalls,
		IsPackageEntry: func(root *loader.SourcePackage, fn *types.Func, packagePath string) bool {
			directives, _ := parsePackageDirectives(root, packagePath)
			_, directed := directives.entries[fn]
			return directed || entryContext(fn, packagePath) != ""
		},
		ObjectConcreteType: func(module *mir.Module, fn *mir.Func, id mir.ValueID) types.Type {
			return objectConcreteType(module, fn, id, make(map[mir.ValueID]bool))
		},
		IsObjectReaderAt: func(fn *mir.ExternalFunc, packagePath string) bool {
			return isObjectReaderAt(objectCalleeFromExternal(fn), packagePath)
		},
	}
}

func planGlobalDataFromModuleIR(sources sourcePackageMap, module *ModuleIR, packageModified map[*types.Var]bool, ruraqPackagePath string) (*globalLayout, error) {
	return loader.PlanGlobalDataFromModuleIR(sources, module, packageModified, ruraqPackagePath, globalPlanHooks())
}

func firstUsedAnyGlobalIR(used map[*GlobalIR]bool, ruraqPackagePath string) *GlobalIR {
	return loader.FirstUsedAnyGlobalIR(used, ruraqPackagePath, globalPlanHooks())
}

func referencedPackageGlobalsIR(module *ModuleIR) map[*GlobalIR]bool {
	return loader.ReferencedPackageGlobalsIR(module)
}

func isReadOnlyStringMapGlobalType(typ types.Type) bool {
	return loader.IsReadOnlyStringMapGlobalType(typ)
}

func rodataStringMapModifiedIR(functions []*FunctionIR, target *GlobalIR) bool {
	return loader.RodataStringMapModifiedIR(functions, target)
}

func isReadOnlyStructPointerGlobalType(typ types.Type) bool {
	return loader.IsReadOnlyStructPointerGlobalType(typ)
}

func findSyncOnceDoTargetsIR(functions []*FunctionIR, used map[*GlobalIR]bool) map[*GlobalIR]*FunctionIR {
	return loader.FindSyncOnceDoTargetsIR(functions, used)
}

func packageInputs(dir string, patterns []string) ([]string, map[string][]byte, []string, string, error) {
	return loader.PackageInputs(dir, patterns)
}

func globalOrParameterRootIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool) (*GlobalIR, ValueID, bool) {
	return loader.GlobalOrParameterRootIR(function, id, visiting)
}

func foldReflectTypeForIR(module *ModuleIR, sizes types.Sizes) int {
	return loader.FoldReflectTypeForIR(module, sizes)
}

func compilationSourceFilesIR(functions []*FunctionIR, sourceRoot string) []string {
	return loader.CompilationSourceFilesIR(functions, sourceRoot)
}

func packageFunctionSignature(function *types.Func) string {
	return loader.PackageFunctionSignature(function)
}

func containsCompiledGoFile(files []string, requested string) bool {
	return loader.ContainsCompiledGoFile(files, requested)
}

func samePath(a, b string) bool { return loader.SamePath(a, b) }

func analyzerSourcePackages(pass *analysis.Pass) sourcePackageMap {
	return loader.AnalyzerSourcePackages(pass)
}

func effectKernelCallIR(function *ExternalFunc, packagePath string) (KernelCallSpec, bool) {
	if function == nil || function.PkgPath != packagePath || function.Signature == nil {
		return KernelCallSpec{}, false
	}
	receiverName := ""
	if receiver := function.Signature.Recv(); receiver != nil {
		typ := types.Unalias(receiver.Type())
		if pointer, ok := typ.Underlying().(*types.Pointer); ok {
			typ = types.Unalias(pointer.Elem())
		}
		named, ok := typ.(*types.Named)
		if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != packagePath {
			return KernelCallSpec{}, false
		}
		receiverName = named.Obj().Name()
	}
	name := function.Name
	if bracket := strings.IndexByte(name, '['); bracket >= 0 {
		name = name[:bracket]
	}
	return lookupKernelCallByGoName(receiverName, name)
}

func effectMapOperationIR(function *ExternalFunc, packagePath string) (reads, writes, ok bool) {
	if function == nil || function.PkgPath != packagePath || function.Signature == nil || function.Signature.Recv() == nil {
		return false, false, false
	}
	receiver := types.Unalias(function.Signature.Recv().Type())
	if pointer, ok := receiver.Underlying().(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	named, ok := receiver.(*types.Named)
	if !ok {
		return false, false, false
	}
	kind, ok := resolveMapKind(named, packagePath)
	if !ok {
		return false, false, false
	}
	name := function.Name
	if bracket := strings.IndexByte(name, '['); bracket >= 0 {
		name = name[:bracket]
	}
	switch kind.Name {
	case "HashMap", "PerCPUHashMap", "LRUHashMap", "LRUPerCPUHashMap", "LPMTrie":
		switch name {
		case "Lookup", "Match":
			return true, false, true
		case "Update", "Delete":
			return false, true, true
		}
	case "Array", "PerCPUArray":
		switch name {
		case "Lookup":
			return true, false, true
		case "Update":
			return false, true, true
		}
	case "DevMap", "DevMapHash", "CPUMap", "XSKMap":
		if name == "Redirect" {
			return true, false, true
		}
	case "Queue", "Stack":
		switch name {
		case "Push":
			return false, true, true
		case "Pop":
			return true, true, true
		case "Peek":
			return true, false, true
		}
	case "BloomFilter":
		switch name {
		case "Insert":
			return false, true, true
		case "Contains":
			return true, false, true
		}
	case "PerfEventArray", "StackTrace":
		if name == "Output" || name == "Capture" {
			return false, true, true
		}
	case "SockMap", "SockHash":
		if name == "RedirectSKB" || name == "RedirectMsg" {
			return true, false, true
		}
	case "TaskStorage":
		switch name {
		case "Lookup":
			return true, false, true
		case "LoadOrStore":
			return true, true, true
		case "Delete":
			return false, true, true
		}
	case "Arena":
		if name == "Alloc" || name == "AllocPages" || name == "Free" {
			return false, true, true
		}
	}
	return false, false, false
}

func checkEffectHooks() check.EffectHooks {
	return check.EffectHooks{
		AtomicEffect: func(obj *types.Func) (reads, writes, ok bool) {
			op, ok := bpf.SyncAtomicOperationObject(obj)
			if !ok {
				return false, false, false
			}
			return op != "Store", op != "Load", true
		},
		MapEffect: effectMapOperationIR,
		KernelCallEffect: func(callee *mir.ExternalFunc, packagePath string) (writesPacket, ok bool) {
			desc, registered := effectKernelCallIR(callee, packagePath)
			return desc.Effects.WritePacket, registered
		},
		IsKnownExternalPure: func(function *mir.ExternalFunc) bool {
			if _, _, supported := bpf.ResolveMathRandV2OperationIR(function); supported {
				return true
			}
			if bpf.ResolveFloatBitsOperation(function.Object) {
				return true
			}
			if bpf.ResolveByteAlgLeafIR(function) {
				return true
			}
			if mir.IsEnvTelemetrySignature(function.PkgPath, function.Signature) {
				return true
			}
			return false
		},
	}
}

func ComputeEffectSummaries(module *ModuleIR) (map[*FunctionIR]EffectSummary, error) {
	return check.ComputeEffectSummaries(module, checkEffectHooks())
}

func isKernelSocketWriteExternalIR(callee *ExternalFunc, packagePath string) bool {
	if callee == nil || callee.PkgPath != packagePath || callee.Name != "Write" || callee.Signature == nil || callee.Signature.Recv() == nil {
		return false
	}
	signature := callee.Signature
	if !isKernelSocketPointerType(signature.Recv().Type(), packagePath) || signature.Params().Len() != 1 || signature.Results().Len() != 2 {
		return false
	}
	buffer, ok := types.Unalias(signature.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buffer.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Typ[types.Int]) &&
		isErrorType(signature.Results().At(1).Type())
}

func isNonRetainingKernelSocketWriteCallIR(module *ModuleIR, function *FunctionIR, instruction *InstructionIR, packagePath string) bool {
	if module == nil || function == nil || instruction == nil || instruction.Call == nil {
		return false
	}
	call := instruction.Call
	if isKernelSocketWriteExternalIR(call.StaticExt, packagePath) {
		return true
	}
	if op, ok := resolveKernelSocketOpIR(objectCalleeForCall(module, function, instruction), packagePath); ok && op == ksockOpWrite {
		return true
	}
	if isObjectWriteString(objectCalleeForCall(module, function, instruction)) && len(call.Args) == 2 {
		writer := objectConcreteValueType(module, function, call.Args[0])
		return isKernelSocketPointerType(writer, packagePath)
	}
	if call.IsInvoke && call.Method != nil && call.Method.Name() == "Write" &&
		isKernelSocketPointerType(objectConcreteValueType(module, function, call.Value), packagePath) {
		return true
	}
	if !call.IsInvoke || call.Method == nil || call.Method.Name() != "Write" || len(call.StaticTargets) != 0 || len(call.ExternalTargets) == 0 {
		return false
	}
	for _, target := range call.ExternalTargets {
		if !isKernelSocketWriteExternalIR(target, packagePath) {
			return false
		}
	}
	return true
}

func isNonRetainingFNVReceiverCallIR(call *InstructionIR) bool {
	constructor := fnvReceiver(call)
	if constructor == nil || constructor.Call == nil || call.Call == nil || call.Call.Method == nil {
		return false
	}
	switch call.Call.Method.Name() {
	case "Write":
		return true
	case "Sum32":
		return fnvWidthIR(constructor.Call.ExternalFunction()) == 32
	case "Sum64":
		return fnvWidthIR(constructor.Call.ExternalFunction()) == 64
	default:
		return false
	}
}

func isKnownNonRetainingIntrinsic(packagePath string, call *CallCommonIR, callee objectCallee) bool {
	if call == nil || callee.PkgPath != packagePath {
		return false
	}
	if _, ok := resolveMapOperationIR(call.StaticExt, packagePath); ok ||
		isArenaResourceMethod(call, packagePath) || isDynamicObjectIntrinsicIR(callee, packagePath) ||
		isObjectFileReaderIntrinsic(callee, packagePath) {
		return true
	}
	if _, ok := kernelOperationForExternal(call.StaticExt, packagePath); ok {
		return true
	}
	switch callee.Name {
	case "Bytes", "String", "ReadAt", "AdjustHead", "AdjustTail", "Redirect", "SetAddrPort", "SetBytes", "SetRetVal",
		"ReportCongestion", "BypassCap",
		"CurrentCPU", "CurrentTask", "Comm", "Task", "Registers", "Family", "Protocol", "Type",
		"LocalPort", "RemotePort", "Operation", "Arg", "FieldExists", "SetFlow",
		"Acquire", "Close", "Alloc", "AllocPages", "Free", "Lock", "Unlock", "Peek", "Load", "Store", "Add", "Swap", "CompareAndSwap":
		return true
	}
	return false
}

func checkEscapeHooks() check.EscapeHooks {
	return check.EscapeHooks{
		StaticSequenceLength:         staticSequenceLengthIR,
		IsMemoryType:                 isMemoryType,
		IsScratchpadSliceElementType: isScratchpadSliceElementType,
		IsScalar:                     isScalar,
		IsChannelType:                isChannelType,
		IsNonRetainingCall: func(module *mir.Module, fn *mir.Func, inst *mir.Inst) bool {
			if isNonRetainingKernelSocketWriteCallIR(module, fn, inst, module.SourcePackagePath) {
				return true
			}
			calleeInfo := objectCalleeForCall(module, fn, inst)
			if isObjectFileReaderIntrinsic(calleeInfo, module.SourcePackagePath) {
				return true
			}
			if _, _, isKptr := resolveKptrMethodIR(calleeInfo, module.SourcePackagePath); isKptr {
				return true
			}
			if _, ok := resolveKernelSocketOpIR(calleeInfo, module.SourcePackagePath); ok {
				return true
			}
			if isNonRetainingFNVReceiverCallIR(inst) {
				return true
			}
			if inst.Call != nil && inst.Call.StaticExt != nil && isKnownNonRetainingIntrinsic(module.SourcePackagePath, inst.Call, calleeInfo) {
				return true
			}
			return false
		},
		IsNonRetainingExternal: func(ext *mir.ExternalFunc, packagePath string) bool {
			if ext == nil {
				return false
			}
			if _, ok := syncAtomicOperationObject(ext.Object); ok {
				return true
			}
			if ext.PkgPath == packagePath && ext.Name == "ReadAt" {
				return true
			}
			if ext.PkgPath == "sync" && (ext.Name == "Lock" || ext.Name == "Unlock") {
				return true
			}
			return isKernelSocketWriteExternalIR(ext, packagePath)
		},
	}
}

func ComputeEscapeSummaries(module *ModuleIR) (map[*FunctionIR]EscapeSummary, error) {
	return check.ComputeEscapeSummaries(module, checkEscapeHooks())
}

func ComputeEscapeSummariesIR(module *ModuleIR) (map[*FunctionIR]EscapeSummary, error) {
	return check.ComputeEscapeSummaries(module, checkEscapeHooks())
}

func planLargeLocalScratchpadsWithMapsIR(module *ModuleIR, allowMaps bool) (*scratchpadCompilation, error) {
	return check.PlanLargeLocalScratchpads(module, allowMaps, checkEscapeHooks())
}

func addScratchpadMaps(compilation *scratchpadCompilation, resources map[string]mapResource, specs map[string]*ebpf.MapSpec) error {
	if compilation == nil {
		return nil
	}
	for function, plan := range compilation.Functions {
		if plan == nil || plan.ValueSize <= 0 || plan.ValueSize > maxScratchpadValueSize {
			return FormatError("ruraq: invalid scratchpad layout for %s", qualifiedFunctionIR(function))
		}
		if _, exists := resources[plan.MapName]; exists {
			return FormatError("ruraq: scratchpad map %q conflicts with a package map", plan.MapName)
		}
		source := function.Source
		if source == nil || source.TypesSizes == nil {
			return FormatError("ruraq: scratchpad type sizes are unavailable for %s", qualifiedFunctionIR(function))
		}
		valueType := types.NewArray(types.Typ[types.Byte], int64(plan.ValueSize))
		resources[plan.MapName] = mapResource{
			Name: plan.MapName, Kind: ebpf.PerCPUArray,
			Sizes: source.TypesSizes, KeyType: types.Typ[types.Uint32], ValueType: valueType,
			KeySize: 4, ValueSize: plan.ValueSize, MaxEntries: 1, CompilerManaged: true,
		}
		specs[plan.MapName] = &ebpf.MapSpec{
			Name: plan.MapName, Type: ebpf.PerCPUArray,
			KeySize: 4, ValueSize: uint32(plan.ValueSize), MaxEntries: 1,
		}
	}
	return nil
}

func PlanModuleResources(module *ModuleIR, programType ebpf.ProgramType, channels *channelCompilation, async *asyncCompilation, maps map[string]*ebpf.MapSpec, goMaps ...*goMapCompilation) (*resourcePlan, error) {
	var input check.ResourcePlanInput
	if len(goMaps) != 0 && goMaps[0] != nil {
		stackBytes := goMaps[0].StackBytesIR()
		input.GoMapStackBytes = make(map[*mir.Func]uint64, len(stackBytes))
		for fn, size := range stackBytes {
			if fn == nil {
				input.HasNilGoMapOwner = true
				continue
			}
			input.GoMapStackBytes[fn] = size
		}
	}
	if ownership := moduleOwnership(module); ownership != nil {
		input.HasOwnership = true
		input.OwnershipByFunc = make(map[*mir.Func]check.OwnershipFunctionInput, len(ownership.FunctionIRs))
		for fn, plan := range ownership.FunctionIRs {
			if plan == nil {
				continue
			}
			input.OwnershipByFunc[fn] = check.OwnershipFunctionInput{
				Plan:            plan,
				Proofs:          plan.Proofs,
				AllocationCount: len(plan.Allocations),
			}
		}
	}
	if arena := moduleArena(module); arena != nil {
		input.HasArena = true
		input.ArenaByFunc = make(map[*mir.Func]check.OwnershipFunctionInput, len(arena.Functions))
		for fn, plan := range arena.Functions {
			if plan == nil {
				continue
			}
			input.ArenaByFunc[fn] = check.OwnershipFunctionInput{
				Plan:            plan,
				Proofs:          plan.Proofs,
				AllocationCount: len(plan.Allocations),
			}
		}
	}
	if async != nil {
		input.AsyncWorkItemSlots = len(async.Sites) * asyncWorkItemCount
		input.AsyncHasSites = len(async.Sites) != 0
		for _, site := range async.Sites {
			input.AsyncMaxCapture = max(input.AsyncMaxCapture, site.ValueSize)
		}
		input.AsyncFailureFuncs = async.FailureFunctionsIR
	}
	if channels != nil {
		localBytes := make(map[*FunctionIR]uint64)
		for _, local := range channels.ByLocalIR {
			if local == nil || local.IrFunction == nil {
				input.LocalChannels = append(input.LocalChannels, check.LocalChannelInput{MissingFunc: true})
				continue
			}
			bytes := uint64(localChannelSlotsOffset) + uint64(local.Capacity)*uint64(local.ElementSize)
			localBytes[local.IrFunction] += bytes
			var makePos token.Pos
			if local.IrMake != nil {
				makePos = local.IrMake.Position
			}
			input.LocalChannels = append(input.LocalChannels, check.LocalChannelInput{
				Function: local.IrFunction,
				Bytes:    bytes,
				Dynamic:  local.Dynamic,
				Minimum:  int(local.Minimum),
				Capacity: int(local.Capacity),
				MakePos:  makePos,
			})
		}
		for receive, resolution := range channels.RangeReceivesIR {
			if receive == nil || resolution.Local == nil || receive.Block == nil || receive.Block.Function == nil {
				input.ChannelRanges = append(input.ChannelRanges, check.ChannelRangeInput{MissingFunc: true})
				continue
			}
			input.ChannelRanges = append(input.ChannelRanges, check.ChannelRangeInput{
				Function: receive.Block.Function,
				Position: receive.Position,
				Capacity: int(resolution.Local.Capacity),
			})
		}
		input.HasGlobalChannels = len(channels.ByGlobal) != 0
		type plannedSelect struct {
			instruction *InstructionIR
			selection   channelSelect
		}
		selects := make([]plannedSelect, 0, len(channels.SelectsIR))
		for instruction, selection := range channels.SelectsIR {
			if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
				input.ChannelSelectError = FormatError("ruraq: resource plan cannot locate channel select in module IR")
				break
			}
			selects = append(selects, plannedSelect{instruction: instruction, selection: selection})
		}
		if input.ChannelSelectError == nil {
			sort.Slice(selects, func(i, j int) bool { return selects[i].instruction.Position < selects[j].instruction.Position })
			for _, planned := range selects {
				if !selectionHasBufferedChannel(planned.selection) {
					continue
				}
				fn := planned.instruction.Block.Function
				minimum, distinctChannels, err := channelSelectStackRequirement(int(localBytes[fn]), planned.selection)
				if err != nil {
					input.ChannelSelectError = err
					break
				}
				input.ChannelSelects = append(input.ChannelSelects, check.ChannelSelectInput{
					Instruction:        planned.instruction,
					Function:           fn,
					CommunicationCases: len(planned.selection.Cases),
					DistinctChannels:   distinctChannels,
					MinimumStackBytes:  minimum,
				})
			}
		}
	}
	return check.PlanModuleResources(module, programType, input, maps)
}

func recordFunctionAnalysis(plan *resourcePlan, function *FunctionIR, analysis *functionAnalysis, channels *channelCompilation) error {
	if plan == nil || function == nil || analysis == nil {
		return FormatError("ruraq: missing function plan or analysis while recording proofs")
	}
	deferBytes, err := bpf.RepeatedDeferStorageBytesFromPlansIR(analysis.DeferLoopPlansIR)
	if err != nil {
		return WrapError(fmt.Sprintf("ruraq: %s", qualifiedFunctionIR(function)), err)
	}
	proofs := functionAnalysisProofsIR(function, analysis, channels)
	return plan.RecordFunctionAnalysis(function, deferBytes, proofs)
}

func checkResolveCallHooks() check.ResolveCallHooks {
	return check.ResolveCallHooks{
		ClassifyExternal: func(external *mir.ExternalFunc, ruraqPackagePath string) (mir.CallResolution, bool) {
			if bpf.IsCompilerIntrinsic(external, ruraqPackagePath) {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractCompilerIntrinsic}, true
			}
			if _, ok := resolveSemanticOperationIR(external); ok {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractSemanticOp}, true
			}
			if _, _, ok := bpf.ResolveMathRandV2OperationIR(external); ok {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractMathRandV2}, true
			}
			if _, ok := bpf.ResolveTimeStdlibOperationCodeIR(external); ok {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractTimeStdlib}, true
			}
			if _, ok := bpf.ResolveTaskIdentityCallIR(external); ok {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractTaskIdentity}, true
			}
			if bpf.IsSlogAttrConstructorIR(external) {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractSlog}, true
			}
			if _, ok := bpf.ResolveSlogOperationIR(external); ok {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractSlog}, true
			}
			if bpf.IsUnsafeFunctionIR(external) {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractUnsafe}, true
			}
			if bpf.IsMathFloatBitsFunction(external.Object) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractMathFloatBits}, true
			}
			if bpf.IsBoolToUint8Intrinsic(external.Object) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractBoolToUint8}, true
			}
			if bpf.IsWriteString(external) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractWriteString}, true
			}
			if bpf.ResolveByteAlgLeafIR(external) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractByteAlgLeaf}, true
			}
			if bpf.IsErrorsIsFunctionIR(external) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractErrorsIs}, true
			}
			if bpf.FNVWidthIR(external) != 0 {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractFNV}, true
			}
			if _, ok := bpf.ResolveNetipOperationCodeIR(external); ok {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractNetip}, true
			}
			if bpf.IsRuntimeCallersIR(external) {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractRuntimeCallers}, true
			}
			if bpf.IsNetUDPAddrFromAddrPortIR(external) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractNetUDPAddr}, true
			}
			if bpf.ResolveRuntimeLeafOpIR(external) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractCompilerIntrinsic}, true
			}
			if bpf.IsUnixPtraceRegsPCIR(external) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractPtraceRegsPC}, true
			}
			return callResolution{}, false
		},
	}
}

func resolveCallTarget(external *ExternalFunc, ruraqPackagePath string, hasBody bool) callResolution {
	return check.ResolveCallTarget(external, ruraqPackagePath, hasBody, checkResolveCallHooks())
}

func planBoundedRecursiveCallsIR(module *ModuleIR, cycle []*CallEdgeIR) map[*InstructionIR]boundedRecursiveCall {
	return check.PlanBoundedRecursiveCallsIR(module, cycle, check.RecursionHooks{
		RangeBefore: func(module *mir.Module, caller *mir.Func, call *mir.Inst, arg mir.ValueID) (*big.Int, *big.Int, bool) {
			sizes := caller.Source.TypesSizes
			if sizes == nil {
				sizes = types.SizesFor("gc", runtime.GOARCH)
			}
			analysis, err := newFunctionAnalysisIR(caller, module.SourcePackagePath, sizes, caller.Source.TypesInfo,
				nil, nil, nil, module.InterfaceParamIR, nil)
			if err != nil {
				return nil, nil, false
			}
			r := analysis.RangeBeforeIR(call, arg)
			return r.Min, r.Max, r.Min != nil && r.Max != nil
		},
	})
}

func checkInlineHooks() check.InlineHooks {
	return check.InlineHooks{
		IsMemoryType:                      isMemoryType,
		IsReadOnlyStructPointerGlobalType: isReadOnlyStructPointerGlobalType,
	}
}

func refineFunctionIR(fn *FunctionIR, analysis *functionAnalysis) int {
	var ra *check.RefineAnalysis
	if analysis != nil {
		ra = &check.RefineAnalysis{
			OmittedRangeInstrs: analysis.OmittedRangeInstrsIR,
			IsDynamicPhiSlice: func(inst *mir.Inst) bool {
				_, ok := analysis.DynamicPhiSlicesIR[inst]
				return ok
			},
		}
	}
	return check.RefineFunctionIR(fn, ra)
}

func refineInlineSubprogramsIR(module *ModuleIR, entrySet map[*FunctionIR]bool, sizes types.Sizes) int {
	return check.RefineInlineSubprogramsIR(module, entrySet, sizes, checkInlineHooks())
}

func checkPostInlineCallDepthIR(module *ModuleIR, maxDepth int) error {
	return check.CheckPostInlineCallDepthIR(module, maxDepth)
}

func foldClosedWorldInterfaceOpsIR(module *ModuleIR) int {
	return check.FoldClosedWorldInterfaceOpsIR(module)
}

func pruneDeadBranchesIR(module *ModuleIR, entrySet map[*FunctionIR]bool, globalData *globalLayout) int {
	return check.PruneDeadBranchesIR(module, entrySet, globalData)
}

func monomorphizeFuncParamsIR(m *ModuleIR, skipMemoryRefs bool) {
	check.MonomorphizeFuncParamsIR(m, skipMemoryRefs)
}

func fuseFuncReturningProducersIR(m *ModuleIR, skipMemoryRefs bool) int {
	return check.FuseFuncReturningProducersIR(m, skipMemoryRefs)
}

func matchEndianWriteCalleeIR(fn *FunctionIR) (width int, big bool, sliceArgIdx int, valArgIdx int, ok bool) {
	return check.MatchEndianWriteCalleeIR(fn)
}

func isLocalAllocStructTypeIR(typ types.Type) bool {
	return check.IsLocalAllocStructTypeIR(typ, isMemoryType)
}

type functionAnalysis = check.FunctionAnalysis

type dynamicSliceProofIR = check.DynamicSliceProofIR

type kernelPointerProof = check.KernelPointerProof

type mapResource = check.MapResource

type mapKindContract = check.MapKindContract

type mapOperationContract = check.MapOperationContract

type persistentResourcePlan = check.PersistentResourcePlan

type dynamicObjectCompilation = check.DynamicObjectCompilation

type objectCallee = check.ObjectCallee

type arenaCompilation = check.ArenaCompilation

type channelCompilation = check.ChannelCompilation

type channelSelect = check.ChannelSelect

type asyncCompilation = check.AsyncCompilation

type asyncSite = check.AsyncSite

const maxRangeAnalysisPasses = check.MaxRangeAnalysisPasses

const ksockOpWrite = check.KsockOpWrite

const MaxWorkqueueItems = check.MaxWorkqueueItems

const asyncWorkItemCount = check.AsyncWorkItemCount

const localChannelSlotsOffset = check.LocalChannelSlotsOffset

func toMIRSources(sources sourcePackageMap) map[*types.Package]*mir.SourcePackage {
	if sources == nil {
		return nil
	}
	out := make(map[*types.Package]*mir.SourcePackage, len(sources))
	for pkg, src := range sources {
		if src != nil {
			out[pkg] = src.MIRSource()
		}
	}
	return out
}

func toEntryABIPlan(plan *entryABIPlan) *mir.EntryABIPlan {
	if plan == nil {
		return nil
	}
	params := make([]mir.EntryParameter, len(plan.params))
	for i, p := range plan.params {
		params[i] = mir.EntryParameter{
			SourceIndex:   p.sourceIndex,
			SlotIndex:     p.slotIndex,
			Role:          mir.ParameterRole(p.role),
			Location:      mir.ExternalLocation(p.location),
			Typ:           p.typ,
			BasicKind:     p.basicKind,
			Reference:     p.reference,
			VariadicCount: p.variadicCount,
			KernelPointer: p.kernelPointer,
			Projection:    p.projection,
			Nullable:      p.nullable,
		}
	}
	return &mir.EntryABIPlan{
		External:      int(plan.external),
		Params:        params,
		Result:        mir.ReturnPlan{VoidObserver: plan.result.voidObserver, Kind: plan.result.kind},
		HasContext:    plan.hasContext,
		PriorVerdict:  plan.priorVerdict,
		VariadicIndex: plan.variadicIndex,
		SlotCount:     plan.slotCount,
		SlotKinds:     plan.slotKinds,
	}
}

func toContractView(c programContract) check.ContractView {
	view := check.ContractView{
		Kind:            c.kind,
		AttachType:      c.attachType,
		Name:            c.name,
		Context:         c.context,
		Section:         c.section,
		AttachTo:        c.attachTo,
		TargetName:      c.target.name,
		Flags:           c.flags,
		PreserveContext: c.preserveContext,
		Observes:        c.observes(),
		ReturnsErrno:    c.returnsErrno(),
		HasEntryABI:     c.entryABI != nil,
		EntryABI:        c.entryABI,
		ABIPlan:         toEntryABIPlan(c.abiPlan),
		ContextFields:   c.contextFields,
		VerdictType:     c.verdictType(),
		PriorVerdict:    -1,
		VerdictABIMap:   c.verdictABIMap(),
		Raw:             c,
	}
	if c.abiPlan != nil {
		view.PriorVerdict = c.abiPlan.priorVerdict
	}
	switch c.id {
	case contractCgroupBind4:
		view.ID = mir.ContractCgroupBind4
	case contractCgroupBind6:
		view.ID = mir.ContractCgroupBind6
	case contractCgroupConnect4:
		view.ID = mir.ContractCgroupConnect4
	case contractCgroupConnect6:
		view.ID = mir.ContractCgroupConnect6
	case contractCgroupSendMsg4:
		view.ID = mir.ContractCgroupSendMsg4
	case contractCgroupSendMsg6:
		view.ID = mir.ContractCgroupSendMsg6
	case contractCgroupRecvMsg4:
		view.ID = mir.ContractCgroupRecvMsg4
	case contractCgroupRecvMsg6:
		view.ID = mir.ContractCgroupRecvMsg6
	case contractCgroupGetSockOpt:
		view.ID = mir.ContractCgroupGetSockOpt
	case contractCgroupGetSockName6:
		view.ID = mir.ContractCgroupGetSockName6
	case contractCgroupGetPeerName6:
		view.ID = mir.ContractCgroupGetPeerName6
	}
	switch c.contextClass {
	case contextXDP:
		view.ContextClass = mir.ContextXDP
	case contextSKB:
		view.ContextClass = mir.ContextSKB
	case contextNetfilter:
		view.ContextClass = mir.ContextNetfilter
	case contextReusePort:
		view.ContextClass = mir.ContextReusePort
	case contextSkMsg:
		view.ContextClass = mir.ContextSkMsg
	case contextFlowDissector:
		view.ContextClass = mir.ContextFlowDissector
	}
	switch c.returns {
	case returnSocketFilter:
		view.Returns = mir.ReturnSocketFilter
	case returnCgroupAllowDeny:
		view.Returns = mir.ReturnCgroupAllowDeny
	case returnCgroupEgress:
		view.Returns = mir.ReturnCgroupEgress
	case returnCgroupBind:
		view.Returns = mir.ReturnCgroupBind
	case returnStreamParser:
		view.Returns = mir.ReturnStreamParser
	case returnSocketVerdict:
		view.Returns = mir.ReturnSocketVerdict
	case returnFlowDissector:
		view.Returns = mir.ReturnFlowDissector
	case returnLSMMac:
		view.Returns = mir.ReturnLSMMac
	case returnLSMCgroup:
		view.Returns = mir.ReturnLSMCgroup
	case returnFmodret:
		view.Returns = mir.ReturnFmodret
	}
	if c.abi == externalABITrampoline {
		view.ABI = mir.ExternalABITrampoline
	}
	if c.target.kind == targetFreplace {
		view.TargetKind = mir.TargetFreplace
	}
	return view
}

func toEntryParamProofInputs(plan *entryABIPlan) []check.EntryParamProofInput {
	if plan == nil || len(plan.params) == 0 {
		return nil
	}
	out := make([]check.EntryParamProofInput, len(plan.params))
	for i, p := range plan.params {
		out[i] = check.EntryParamProofInput{
			SourceIndex:   p.sourceIndex,
			Typ:           p.typ,
			Projection:    p.projection,
			IsVariadic:    p.role == paramRoleVariadic,
			VariadicCount: p.variadicCount,
			KernelPointer: p.kernelPointer,
			Reference:     p.reference,
			Nullable:      p.nullable,
		}
	}
	return out
}

func init() {
	bpf.RegisterHost(bpf.Host{
		ProvesNonZeroIR:               check.ProvesNonZeroIR,
		ExactRange:                    check.ExactRange,
		CopyRange:                     check.CopyRange,
		AddExactRanges:                check.AddExactRanges,
		AddExactOffset:                check.AddExactOffset,
		MultiplyRange:                 check.MultiplyRange,
		IntersectRange:                check.IntersectRange,
		MinBig:                        check.MinBig,
		MaxBig:                        check.MaxBig,
		GCD:                           check.GCD,
		ReverseComparison:             check.ReverseComparison,
		InverseComparison:             check.InverseComparison,
		IsAddressablePointerKind:      check.IsAddressablePointerKind,
		JoinPointerFactsIR:            check.JoinPointerFactsIR,
		SliceProofForValueIR:          check.SliceProofForValueIR,
		RangeIndexInductionRangeIR:    check.RangeIndexInductionRangeIR,
		FeasibleEdgeIR:                check.FeasibleEdgeIR,
		ConstantBoolIR:                check.ConstantBoolIR,
		TypeAssertExtractsIR:          check.TypeAssertExtractsIR,
		StaticInterfaceAlternativesIR: check.StaticInterfaceAlternativesIR,
		StaticInterfacePhiNeedsTagIR:  check.StaticInterfacePhiNeedsTagIR,
		PlanStaticTypeAssertIR:        check.PlanStaticTypeAssertIR,
		CallbackClosureAllocationCanStayOnStackIR: check.CallbackClosureAllocationCanStayOnStackIR,
		AppendUniqueFunctionIR:                    check.AppendUniqueFunctionIR,
		SourceError:                               check.SourceError,
		WrapSourceError:                           check.WrapSourceError,
		SemanticError:                             check.SemanticError,
		SyncMutexOperationIR:                      check.SyncMutexOperationIR,
		IsSyncMutexType:                           check.IsSyncMutexType,
		HasSemanticReferrersIR:                    check.HasSemanticReferrersIR,
		IsContextAllocationIR:                     check.IsContextAllocationIR,
		IsSupportedClosureFreeVarIR:               check.IsSupportedClosureFreeVarIR,
		IsEmptyRangeLoopIR:                        check.IsEmptyRangeLoopIR,
		IsSentinelErrorPanicIR:                    check.IsSentinelErrorPanicIR,
		IsSentinelErrorPanicArgValueIR:            check.IsSentinelErrorPanicArgValueIR,
		IsUnreachablePanicArgumentIR:              check.IsUnreachablePanicArgumentIR,
		PanicIsStaticallyUnreachableIR:            check.PanicIsStaticallyUnreachableIR,
		SemanticUnsafePointerConversionIR:         check.SemanticUnsafePointerConversionIR,
		SupportedStaticInterfaceValueIR:           check.SupportedStaticInterfaceValueIR,
		PlanSourceLoop:                            check.PlanSourceLoop,
		ConstantInteger:                           check.ConstantInteger,
		RangeFuncProtocolPanicProvenIR:            check.RangeFuncProtocolPanicProvenIR,
		IsRangeFuncProtocolPanicArgumentIR:        check.IsRangeFuncProtocolPanicArgumentIR,
		RefineFunctionIR:                          refineFunctionIR,
		MatchEndianWriteCalleeIR:                  check.MatchEndianWriteCalleeIR,
		PersistentHandlesIR:                       check.PersistentHandlesIR,
		PersistentGlobalForInstructionIR:          check.PersistentGlobalForInstructionIR,
		PersistentGlobalForValueIR:                check.PersistentGlobalForValueIR,
		ResolveMapOperationIR:                     check.ResolveMapOperationIR,
		MapOperationFunctionIR:                    check.MapOperationFunctionIR,
		MapResourceType:                           check.MapResourceType,
		MapResourceTypeForGlobal:                  check.MapResourceTypeForGlobal,
		NativeResourceType:                        check.NativeResourceType,
		IsMapDescriptorIR:                         check.IsMapDescriptorIR,
		IsProgramArrayType:                        check.IsProgramArrayType,
		IsNetInterfaceType:                        check.IsNetInterfaceType,
		IsNetConnType:                             check.IsNetConnType,
		MapParameterType:                          check.MapParameterType,
		IsNilableValueIR:                          check.IsNilableValueIR,
		ResourceGlobalFromValueIR:                 check.ResourceGlobalFromValueIR,
		ProgramArrayElementIR:                     check.ProgramArrayElementIR,
		ProgramArrayInvocationIR:                  check.ProgramArrayInvocationIR,
		ProgramArrayNonNilGuardIR:                 check.ProgramArrayNonNilGuardIR,
		ValidMapRedirectFallbackIR:                check.ValidMapRedirectFallbackIR,
		UniqueCanonicalMapName:                    check.UniqueCanonicalMapName,
		RegisterSlogRingBufMap:                    check.RegisterSlogRingBufMap,
		IsDynamicObjectIntrinsicIR:                check.IsDynamicObjectIntrinsicIR,
		IsObjectReaderAt:                          check.IsObjectReaderAt,
		ValidKernelBTFPath:                        check.ValidKernelBTFPath,
		ChannelResolveIR:                          check.ChannelResolveIR,
		IsChannelType:                             check.IsChannelType,
		ChannelResolutionCapacity:                 check.ChannelResolutionCapacity,
		ChannelResolutionElement:                  check.ChannelResolutionElement,
		SelectionHasBufferedChannel:               check.SelectionHasBufferedChannel,
		SelectionHasPersistentChannel:             check.SelectionHasPersistentChannel,
		ResolveAsyncKfuncIDs:                      check.ResolveAsyncKfuncIDs,
		WorkqueueKfuncMetadata:                    check.WorkqueueKfuncMetadata,
		IsReadOnlyStringMapGlobalType:             loader.IsReadOnlyStringMapGlobalType,
		RodataStringMapModifiedIR:                 loader.RodataStringMapModifiedIR,
		SentinelErrorCodeObject:                   loader.SentinelErrorCodeObject,
		ProgramContracts:                          programContractViews,
		AcceptsResult: func(contract mir.ContractView, result types.Type, path string) bool {
			raw, _ := contract.Raw.(programContract)
			return raw.acceptsResult(result, path)
		},
		IsRURAQType:               isRURAQType,
		XDPFragmentReaderIR:       xdpFragmentReaderIR,
		XDPFragmentReaderExternal: xdpFragmentReaderExternal,
	})
	check.RegisterHost(check.Host{
		WithCallPathIR: func(callPath []*FunctionIR, packageSources map[*types.Package]*mir.SourcePackage, sourcePackagePath string, err error) error {
			if err == nil || len(callPath) < 2 {
				return err
			}
			names := make([]string, 0, len(callPath))
			for _, function := range callPath {
				var source *mir.SourcePackage
				if function != nil && function.Source != nil && function.Source.Types != nil {
					source = packageSources[function.Source.Types]
				}
				switch {
				case function == nil:
					names = append(names, "<unknown function>")
				case source == nil:
					names = append(names, qualifiedFunctionIR(function))
				case source.Root && source.Name != "" && (function.PkgPath == "command-line-arguments" || source.ModulePath == "" || source.ModulePath != sourcePackagePath):
					names = append(names, source.Name+"."+function.Name)
				case source.ModulePath == "":
					names = append(names, qualifiedFunctionIR(function))
				default:
					names = append(names, qualifiedFunctionIR(function))
				}
			}
			return WrapError(fmt.Sprintf("ruraq: call chain %s", strings.Join(names, " -> ")), err)
		},
		GlobalOrParameterRootIR:       globalOrParameterRootIR,
		ReferencedPackageGlobalsIR:    referencedPackageGlobalsIR,
		IsReadOnlyStringMapGlobalType: isReadOnlyStringMapGlobalType,
		RodataStringMapModifiedIR:     rodataStringMapModifiedIR,
		FindSyncOnceDoTargetsIR:       findSyncOnceDoTargetsIR,
		IsLocalAllocStructTypeIR:      isLocalAllocStructTypeIR,

		StaticSliceLayoutOfIR:        bpf.StaticSliceLayoutOfIR,
		StaticAppendLayoutForLowerIR: bpf.StaticAppendLayoutForLowerIR,
		StaticSequenceLengthIR:       bpf.StaticSequenceLengthIR,
		LocalSliceMemoryLayoutOfIR:   bpf.LocalSliceMemoryLayoutOfIR,
		CopySliceLayoutOfIR:          bpf.CopySliceLayoutOfIR,
		CopySliceLayoutsOfIR:         bpf.CopySliceLayoutsOfIR,
		DynamicSliceProofForValueIR:  bpf.DynamicSliceProofForValueIR,
		DynamicMakeSliceProofIR:      bpf.DynamicMakeSliceProofIR,
		EnsureDynamicSliceBoundsIR:   bpf.EnsureDynamicSliceBoundsIR,
		MergeDynamicSlicePhiProofIR:  bpf.MergeDynamicSlicePhiProofIR,
		MakeSliceCapacityBoundIR:     bpf.MakeSliceCapacityBoundIR,
		RefreshSliceIndexProofsIR:    bpf.RefreshSliceIndexProofsIR,
		ObservedSliceLengthAtIR:      bpf.ObservedSliceLengthAtIR,
		LocalStackPointerFactIR:      bpf.LocalStackPointerFactIR,
		ProvenanceForValueIR:         bpf.ProvenanceForValueIR,
		SliceFeedsStringConversionIR: bpf.SliceFeedsStringConversionIR,
		SpecializePacketParametersIR: bpf.SpecializePacketParametersIR,
		PlanPacketsIR:                bpf.AnalysisPlanPacketsIR,
		PacketViewForIR:              bpf.AnalysisPacketViewForIR,
		PacketInstructionIR:          bpf.AnalysisPacketInstructionIR,
		PlanKernelFieldAccessIR:      bpf.PlanKernelFieldAccessIR,
		XDPFragmentReadAtCallIR:      bpf.XDPFragmentReadAtCallIR,
		IsCommMethodCallIR:           bpf.IsCommMethodCallIR,

		IsUnsafeFunctionIR:             bpf.IsUnsafeFunctionIR,
		IsUnsafeNoEscapeFunctionIR:     bpf.IsUnsafeNoEscapeFunctionIR,
		IsUnsafeSliceFunctionIR:        bpf.IsUnsafeSliceFunctionIR,
		IsUnsafeSliceDataFunctionIR:    bpf.IsUnsafeSliceDataFunctionIR,
		IsUnsafeStringFunctionIR:       bpf.IsUnsafeStringFunctionIR,
		IsUnsafeStringDataFunctionIR:   bpf.IsUnsafeStringDataFunctionIR,
		IsUnsafeSizeAlignOffsetCallIR:  bpf.IsUnsafeSizeAlignOffsetCallIR,
		EvalUnsafeSizeAlignOffsetIR:    bpf.EvalUnsafeSizeAlignOffsetIR,
		ValidateUnsafeAddCallIR:        bpf.ValidateUnsafeAddCallIR,
		ValidateUnsafeSliceCallIR:      bpf.ValidateUnsafeSliceCallIR,
		ValidateUnsafeSliceDataCallIR:  bpf.ValidateUnsafeSliceDataCallIR,
		ValidateUnsafeStringCallIR:     bpf.ValidateUnsafeStringCallIR,
		ValidateUnsafeStringDataCallIR: bpf.ValidateUnsafeStringDataCallIR,

		BoundedStringLengthIR:         bpf.BoundedStringLengthIR,
		BoundedStringValueIR:          bpf.BoundedStringValueIR,
		BoundedSliceLengthIR:          bpf.BoundedSliceLengthIR,
		BoundedByteSliceLengthIR:      bpf.BoundedByteSliceLengthIR,
		ByteSliceBackingIsProven:      bpf.ByteSliceBackingIsProven,
		ExactStringLength:             bpf.ExactStringLength,
		StringSliceBoundsWithAnalysis: bpf.StringSliceBoundsWithAnalysis,
		IsSelfShrinkingSubsequenceIR:  bpf.IsSelfShrinkingSubsequenceIR,
		IsCommCallIR:                  bpf.IsCommCallIR,

		PlanExplicitPanicRecoveryIR:            bpf.PlanExplicitPanicRecoveryIR,
		PlanClosedChannelSendRecoveryIR:        bpf.PlanClosedChannelSendRecoveryIR,
		PlanRepeatedDefersIR:                   bpf.PlanRepeatedDefersIR,
		DeferredCallsForAnalysisIR:             bpf.DeferredCallsForAnalysisIR,
		DeferredCallsForBlocksIR:               bpf.DeferredCallsForBlocksIR,
		IsRecoverBuiltinCallIR:                 bpf.IsRecoverBuiltinCallIR,
		RecoverAlwaysReturnsNilIR:              bpf.RecoverAlwaysReturnsNilIR,
		RecoverTypeAssertAlwaysFailsIR:         bpf.RecoverTypeAssertAlwaysFailsIR,
		RecoverNilComparisonIR:                 bpf.RecoverNilComparisonIR,
		RecoverResultUsesSupportedOperationsIR: bpf.RecoverResultUsesSupportedOperationsIR,
		RecoverCallHasExplicitPanicPlanIR:      bpf.RecoverCallHasExplicitPanicPlanIR,

		AtomicCallObject:          bpf.AtomicCallObject,
		SyncAtomicOperationObject: bpf.SyncAtomicOperationObject,
		PlanAtomicCallIR:          bpf.PlanAtomicCallIR,

		ResolveSlogOperationIR:           bpf.ResolveSlogOperationIR,
		IsSlogAttrConstructorIR:          bpf.IsSlogAttrConstructorIR,
		PlanSlogCallIR:                   bpf.PlanSlogCallIR,
		SlogConstantStringIR:             bpf.SlogConstantStringIR,
		ResolveNetipOperationIR:          bpf.ResolveNetipOperationCodeIR,
		ValidateNetipCall:                bpf.ValidateNetipCall,
		ParseNetipConstantIR:             bpf.ParseNetipConstantIR,
		ResolveTimeStdlibOperationIR:     bpf.ResolveTimeStdlibOperationCodeIR,
		ResolveMathRandV2OperationIR:     bpf.ResolveMathRandV2OperationIR,
		ResolveRuntimeLeafOpIR:           bpf.ResolveRuntimeLeafOpIR,
		ResolveStringSequenceOperationIR: bpf.ResolveStringSequenceOperationIR,
		ValidateStringSequenceCallIR:     bpf.ValidateStringSequenceCallIR,
		ValidateByteAlgLeafCallIR:        bpf.ValidateByteAlgLeafCallIR,
		ValidateFloatBitsCall:            bpf.ValidateFloatBitsCall,
		ValidateHasher:                   bpf.ValidateHasher,
		FNVWidthIR:                       bpf.FNVWidthIR,
		FNVReceiver:                      bpf.FNVReceiver,
		SentinelErrorCodeIR:              bpf.SentinelErrorCodeIR,
		IsWriteStringIR:                  bpf.IsWriteStringIR,
		IsSequenceIndexCallIR:            bpf.IsSequenceIndexCallIR,
		IsByteIndexSearchCallIR:          bpf.IsByteIndexSearchCallIR,

		IsCompilerIntrinsic:        bpf.IsCompilerIntrinsic,
		IsXDPContextRedirect:       bpf.IsXDPContextRedirect,
		IsSKContextRedirect:        bpf.IsSKContextRedirect,
		KernelOperationForExternal: bpf.KernelOperationForExternal,
		ResolveKernelResourceType: func(typ types.Type, packagePath string) (check.KernelResourceContract, bool) {
			c, ok := bpf.ResolveKernelResourceType(typ, packagePath)
			return bpf.ToMIRKernelResourceContract(c), ok
		},
		LookupKernelResourceContract: func(goTypeName string) (check.KernelResourceContract, bool) {
			c, ok := bpf.LookupKernelResourceContract(goTypeName)
			return bpf.ToMIRKernelResourceContract(c), ok
		},
		LookupKernelOperationContract: func(symbol string) (check.KernelOperationContract, bool) {
			c, ok := bpf.LookupKernelOperationContract(symbol)
			return bpf.ToMIRKernelOperationContract(c), ok
		},
		ValidateKfuncExecutionContract: func(op check.KernelOperationContract, prog check.ContractView, entryName string) error {
			return bpf.ValidateKfuncExecutionContract(bpf.FromMIRKernelOperationContract(op), prog, entryName)
		},
		EffectKernelCallKnownIR: func(function *ExternalFunc, packagePath string) bool {
			_, ok := effectKernelCallIR(function, packagePath)
			return ok
		},
		ResolveTaskIdentityCallIR:      bpf.ResolveTaskIdentityCallIR,
		TaskIdentityAdmittedInContract: bpf.TaskIdentityAdmittedInContract,
		ProgramContracts:               programContractViews,
		ContractContextRead: func(contract check.ContractView, ext *ExternalFunc, packagePath string) bool {
			_, ok := bpf.ContractContextRead(contract, ext, packagePath)
			return ok
		},
		CollectPackageMapDirectives: func(pkg *mir.SourcePackage, ruraqPackagePath string) (map[*types.Var]mapDirectiveBinding, error) {
			if pkg == nil {
				return nil, nil
			}
			return collectPackageMapDirectives(loader.NewSyntheticSourcePackage(pkg), ruraqPackagePath)
		},
	})
}

func runAnalyzer(pass *analysis.Pass) (any, error) {
	compiler := NewCompiler("")
	path := compiler.sourcePackagePath
	var (
		sources    sourcePackageMap
		mirSources map[*types.Package]*mir.SourcePackage
	)
	getSources := func() sourcePackageMap {
		if sources == nil {
			sources = analyzerSourcePackages(pass)
		}
		return sources
	}
	buildModule := loader.NewAnalyzerModuleBuilder(pass, loaderBuildHooks())
	return check.RunAnalyzer(pass, check.AnalyzerHooks{
		SourcePackagePath: path,
		SourcePackages: func(*analysis.Pass) map[*types.Package]*mir.SourcePackage {
			if mirSources == nil {
				mirSources = toMIRSources(getSources())
			}
			return mirSources
		},
		BuildModuleIR: func(_ *analysis.Pass, entry *types.Func, _ map[*types.Package]*mir.SourcePackage, packagePath string) (*ModuleIR, error) {
			return buildModule(entry, getSources(), packagePath)
		},
		ParsePackageDirectives: func(_ *mir.SourcePackage, packagePath string) (map[*types.Func]check.ContractView, error) {
			src := getSources()[pass.Pkg]
			directives, err := parsePackageDirectives(src, packagePath)
			out := make(map[*types.Func]check.ContractView, len(directives.entries))
			for fn, binding := range directives.entries {
				out[fn] = toContractView(binding.contract)
			}
			return out, err
		},
		EntryContext: entryContext,
		InferProgramForFunction: func(context, section string, fn *types.Func, packagePath string) (check.ContractView, error) {
			c, err := inferProgramForFunction(context, section, fn, packagePath)
			return toContractView(c), err
		},
		ValidateEntrySignature: func(fn *types.Func, contract *check.ContractView, context, packagePath string) error {
			raw, _ := contract.Raw.(programContract)
			err := validateEntrySignature(fn, &raw, context, packagePath)
			*contract = toContractView(raw)
			return err
		},
	})
}

func newFunctionAnalysisIR(function *FunctionIR, packagePath string, sizes types.Sizes, info *types.Info, summaries map[*FunctionIR]EffectSummary, parameterSlices map[*ValueIR]dynamicSliceProofIR, parameterKernels map[*ValueIR]kernelPointerProof, interfaceParams map[*ValueIR]types.Type, globals *globalLayout) (*functionAnalysis, error) {
	return check.NewFunctionAnalysisIR(function, packagePath, sizes, info, summaries, parameterSlices, parameterKernels, interfaceParams, globals)
}

func entryParameterProofsIR(function *FunctionIR, plan *entryABIPlan) (map[*ValueIR]dynamicSliceProofIR, map[*ValueIR]kernelPointerProof) {
	return check.EntryParameterProofsIR(function, toEntryParamProofInputs(plan))
}

func deriveKernelParameterProofsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) map[*FunctionIR]map[*ValueIR]kernelPointerProof {
	return check.DeriveKernelParameterProofsIR(module, analyses)
}

func deriveSliceParameterProofsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) map[*FunctionIR]map[*ValueIR]dynamicSliceProofIR {
	return check.DeriveSliceParameterProofsIR(module, analyses)
}

func deriveStringParameterBoundsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) {
	check.DeriveStringParameterBoundsIR(module, analyses)
}

func equalParameterSliceProofsIR(left, right map[*ValueIR]dynamicSliceProofIR) bool {
	return check.EqualParameterSliceProofsIR(left, right)
}

func bindDynamicObjectInterfaceExternalCalls(module *ModuleIR) {
	check.BindDynamicObjectInterfaceExternalCalls(module)
}

func bindXDPFragmentReadAtExternalCalls(module *ModuleIR) {
	check.BindXDPFragmentReadAtExternalCalls(module)
}

func functionSetIR(module *ModuleIR) map[*FunctionIR]struct{} { return check.FunctionSetIR(module) }

func validateNativeIntegerWidthsIR(function *FunctionIR, sizes types.Sizes) error {
	return check.ValidateNativeIntegerWidthsIR(function, sizes)
}

func sourceError(fset *token.FileSet, pos token.Pos, message string) *diagnosticError {
	return check.SourceError(fset, pos, message)
}

func wrapSourceError(fset *token.FileSet, pos token.Pos, err error) error {
	return check.WrapSourceError(fset, pos, err)
}

func sourceFileContextError(path, message string) error {
	return check.SourceFileContextError(path, message)
}

func validateFunctionSemanticsIR(module *ModuleIR, function *FunctionIR, resources map[string]mapResource, packagePath string, functions map[*FunctionIR]struct{}, fset *token.FileSet, contract programContract, coreEnabled, localTypeIDEnabled bool, analysis *functionAnalysis, async *asyncCompilation, channels *channelCompilation, goMaps *goMapCompilation, functionPlan *FunctionPlan, globalLayouts ...*globalLayout) error {
	var gm check.GoMapView
	if goMaps != nil {
		gm = goMaps
	}
	return check.ValidateFunctionSemanticsIR(module, function, resources, packagePath, functions, fset, toContractView(contract), coreEnabled, localTypeIDEnabled, analysis, async, channels, gm, functionPlan, globalLayouts...)
}

func validateSourceBodyIR(fset *token.FileSet, function *ast.FuncDecl, info *types.Info, irFunction *FunctionIR) error {
	return check.ValidateSourceBodyIR(fset, function, info, irFunction)
}

func functionAnalysisProofsIR(function *FunctionIR, analysis *functionAnalysis, channels *channelCompilation) []ProofWitness {
	return check.FunctionAnalysisProofsIR(function, analysis, channels)
}

func resolveSemanticOperationIR(function *ExternalFunc) (any, bool) {
	return check.ResolveSemanticOperationIR(function)
}

func validateKernelProjectionDeclarations(pkg *types.Package, fset *token.FileSet, packagePath string) error {
	return check.ValidateKernelProjectionDeclarations(pkg, fset, packagePath)
}

func (compiler *Compiler) discoverMapsIR(module *ModuleIR, packageSources sourcePackageMap, ruraqPackagePath string) (map[string]mapResource, map[string]*ebpf.MapSpec, error) {
	return check.DiscoverMapsIR(module, toMIRSources(packageSources), ruraqPackagePath)
}

func planResourcesIR(module *ModuleIR, sources sourcePackageMap, path string) (*persistentResourcePlan, error) {
	return check.PlanResourcesIR(module, toMIRSources(sources), path)
}

func resolveMapOperationIR(function *ExternalFunc, packagePath string) (mapOperationContract, bool) {
	return check.ResolveMapOperationIR(function, packagePath)
}

func resolveMapKind(named *types.Named, packagePath string) (mapKindContract, bool) {
	return check.ResolveMapKind(named, packagePath)
}

func mapResourceTypeForGlobal(global *GlobalIR, path string) (mapKindContract, bool) {
	return check.MapResourceTypeForGlobal(global, path)
}

func isMapDescriptorIR(global *GlobalIR, packagePath string) bool {
	return check.IsMapDescriptorIR(global, packagePath)
}

func isMapDescriptorObject(object *types.Var, pkg *sourcePackage, packagePath string) bool {
	return check.IsMapDescriptorObject(object, pkg.MIRSource(), packagePath)
}

func isProgramArrayType(t types.Type, packagePath string) bool {
	return check.IsProgramArrayType(t, packagePath)
}

func supportedProgramArraySignature(sig *types.Signature, packagePath string) bool {
	return check.SupportedProgramArraySignature(sig, packagePath)
}

func annotateGlobalMapDescriptorsIR(module *ModuleIR, sources sourcePackageMap, packagePath string) error {
	return check.AnnotateGlobalMapDescriptorsIR(module, toMIRSources(sources), packagePath)
}

func fuseCanonicalLPMLoopsIR(module *ModuleIR, path string) {
	check.FuseCanonicalLPMLoopsIR(module, path)
}

func UniqueCanonicalMapName(typeID string) string { return check.UniqueCanonicalMapName(typeID) }

func NewUniqueCanonicalMapDescriptor(typeID string, elemType types.Type, keySize, valueSize int, sizes types.Sizes) (mapResource, *ebpf.MapSpec, error) {
	return check.NewUniqueCanonicalMapDescriptor(typeID, elemType, keySize, valueSize, sizes)
}

func RegisterUniqueCanonicalMap(resources map[string]mapResource, specs map[string]*ebpf.MapSpec, typeID string, elemType types.Type, keySize, valueSize int, sizes types.Sizes) (string, error) {
	return check.RegisterUniqueCanonicalMap(resources, specs, typeID, elemType, keySize, valueSize, sizes)
}

func NewSlogRingBufMapDescriptor(sizeBytes uint32) (mapResource, *ebpf.MapSpec) {
	return check.NewSlogRingBufMapDescriptor(sizeBytes)
}

func RegisterSlogRingBufMap(resources map[string]mapResource, specs map[string]*ebpf.MapSpec, sizeBytes uint32) error {
	return check.RegisterSlogRingBufMap(resources, specs, sizeBytes)
}

func planDynamicObjectOwnership(module *ModuleIR, resources map[string]mapResource, packagePath string, allowLocal bool) (*dynamicObjectCompilation, error) {
	return check.PlanDynamicObjectOwnership(module, resources, packagePath, allowLocal)
}

func planArenaOwnership(module *ModuleIR, resources map[string]mapResource, packagePath string, allowLocal bool) (*arenaCompilation, error) {
	return check.PlanArenaOwnership(module, resources, packagePath, allowLocal)
}

func objectCalleeForCall(module *ModuleIR, function *FunctionIR, instruction *InstructionIR) objectCallee {
	return check.ObjectCalleeForCall(module, function, instruction)
}

func objectConcreteType(module *ModuleIR, function *FunctionIR, id ValueID, seen map[ValueID]bool) types.Type {
	return check.ObjectConcreteType(module, function, id, seen)
}

func objectConcreteValueType(module *ModuleIR, function *FunctionIR, id ValueID) types.Type {
	return check.ObjectConcreteValueType(module, function, id)
}

func isDynamicObjectIntrinsicIR(callee objectCallee, packagePath string) bool {
	return check.IsDynamicObjectIntrinsicIR(callee, packagePath)
}

func isObjectFileReaderIntrinsic(callee objectCallee, packagePath string) bool {
	return check.IsObjectFileReaderIntrinsic(callee, packagePath)
}

func isObjectReaderAt(callee objectCallee, packagePath string) bool {
	return check.IsObjectReaderAt(callee, packagePath)
}

func isObjectWriteString(callee objectCallee) bool { return check.IsObjectWriteString(callee) }

func isArenaResourceMethod(call *CallCommonIR, packagePath string) bool {
	return check.IsArenaResourceMethod(call, packagePath)
}

func resolveKptrMethodIR(callee objectCallee, packagePath string) (any, types.Type, bool) {
	return check.ResolveKptrMethodIR(callee, packagePath)
}

func resolveKernelSocketOpIR(callee objectCallee, packagePath string) (any, bool) {
	return check.ResolveKernelSocketOpIR(callee, packagePath)
}

func dynamicObjectKfuncBTFTypes() []btf.Type { return check.DynamicObjectKfuncBTFTypes() }

func ksockKfuncBTFTypes() []btf.Type { return check.KsockKfuncBTFTypes() }

func fileDynptrKfuncBTFTypes() []btf.Type { return check.FileDynptrKfuncBTFTypes() }

func fragmentDynptrBTF() *btf.Func { return check.FragmentDynptrBTF() }

func taskOwnershipBTFTypes() []btf.Type { return check.TaskOwnershipBTFTypes() }

func rcuKfuncBTFTypes() []btf.Type { return check.RCUKfuncBTFTypes() }

func arenaKfuncBTFTypes() []btf.Type { return check.ArenaKfuncBTFTypes() }

func compileChannelsIR(module *ModuleIR, packageSources sourcePackageMap, ruraqPackagePath string, programType ebpf.ProgramType, resources map[string]mapResource, mapSpecs map[string]*ebpf.MapSpec, analyses map[*FunctionIR]*functionAnalysis, persistent *persistentResourcePlan) (*channelCompilation, error) {
	return check.CompileChannelsIR(module, toMIRSources(packageSources), ruraqPackagePath, programType, resources, mapSpecs, analyses, persistent)
}

func compileAsyncSitesIR(module *ModuleIR, packageSources sourcePackageMap, ruraqPackagePath string, programType ebpf.ProgramType, resources map[string]mapResource, mapSpecs map[string]*ebpf.MapSpec) (*asyncCompilation, error) {
	return check.CompileAsyncSitesIR(module, toMIRSources(packageSources), ruraqPackagePath, programType, resources, mapSpecs)
}

func isChannelType(typ types.Type) bool { return check.IsChannelType(typ) }

func selectionHasBufferedChannel(selection channelSelect) bool {
	return check.SelectionHasBufferedChannel(selection)
}

func channelKfuncBTFTypes(channels *channelCompilation) []btf.Type {
	return check.ChannelKfuncBTFTypes(channels)
}

func validateAsyncBTFABIIR(module *ModuleIR, entry *FunctionIR, packageSources sourcePackageMap, sourcePackagePath string) error {
	return check.ValidateAsyncBTFABIIR(module, entry, toMIRSources(packageSources), sourcePackagePath)
}

func asyncKfuncBTFTypes(async *asyncCompilation) []btf.Type { return check.AsyncKfuncBTFTypes(async) }

func asyncCallbackMetadata(site *asyncSite) *btf.Func { return check.AsyncCallbackMetadata(site) }

const MaxStackBytes = bpf.MaxStackBytes

const MaxProgramInstructions = bpf.MaxProgramInstructions

const maxProgramInstructions = bpf.MaxProgramInstructions

type BackendConfig = bpf.BackendConfig

type backend = bpf.Backend

type backendMetrics = bpf.BackendMetrics

type goMapCompilation = bpf.GoMapCompilation

type contextFieldRead = mir.ContextFieldRead

type KernelCallSpec = bpf.KernelCallSpec

type kernelOperationContract = bpf.KernelOperationContract

func KernelCalls() []KernelCallSpec { return bpf.KernelCalls() }

func newBackend(cfg BackendConfig) (*backend, error) { return bpf.NewBackend(cfg) }

func validateInstructionEncoding(instructions asm.Instructions, kind ebpf.ProgramType) error {
	return bpf.ValidateInstructionEncoding(instructions, kind)
}

func buildGoMapCompilationIR(module *ModuleIR, persistent *persistentResourcePlan, packagePath string) (*goMapCompilation, error) {
	return bpf.BuildGoMapCompilationIR(module, persistent, packagePath)
}

func preflightSlogCalls(entry *FunctionIR, sources sourcePackageMap) error {
	return bpf.PreflightSlogCalls(entry, toMIRSources(sources))
}

func planSlogSites(functions []*FunctionIR, analyses map[*FunctionIR]*functionAnalysis, sources sourcePackageMap) (*bpf.SlogCompilation, error) {
	return bpf.PlanSlogSites(functions, analyses, toMIRSources(sources))
}

func internStringLiteralsFromIR(module *ModuleIR, omitted map[*InstructionIR]bool, rodata *rodataBuilder) (map[string]uint32, error) {
	return bpf.InternStringLiteralsFromIR(module, omitted, rodata)
}

func planLocalRodataArraysIR(module *ModuleIR, byteOrder binary.ByteOrder, rodata *rodataBuilder) (*bpf.LocalRodataPlan, error) {
	return bpf.PlanLocalRodataArraysIR(module, byteOrder, rodata)
}

func specializePacketParametersIR(functions []*FunctionIR, analyses map[*FunctionIR]*functionAnalysis, path string) (bool, error) {
	return bpf.SpecializePacketParametersIR(functions, analyses, path)
}

func lowerAsyncCallback(site *asyncSite, targetSymbol string) (asm.Instructions, error) {
	return bpf.LowerAsyncCallback(site, targetSymbol)
}

func resolveAsyncKfuncCalls(program *ebpf.ProgramSpec) error {
	return bpf.ResolveAsyncKfuncCalls(program)
}

func resolveAsyncKfuncObjectReferences(program *ebpf.ProgramSpec, kernelBTF *btf.Spec) error {
	return bpf.ResolveAsyncKfuncObjectReferences(program, kernelBTF)
}

func channelSelectStackRequirement(localChannelBytes int, selection channelSelect) (int, int, error) {
	return bpf.ChannelSelectStackRequirement(localChannelBytes, selection)
}

func lookupKernelCallByGoName(receiver, name string) (KernelCallSpec, bool) {
	return bpf.LookupKernelCallByGoName(receiver, name)
}

func lookupKernelOperationContract(symbol string) (kernelOperationContract, bool) {
	return bpf.LookupKernelOperationContract(symbol)
}

func kernelOperationForExternal(function *ExternalFunc, packagePath string) (mir.KernelOperation, bool) {
	return bpf.KernelOperationForExternal(function, packagePath)
}

func validateKfuncBTFPrototype(symbol string, kernelBTF *btf.Spec) (*btf.Func, error) {
	return bpf.ValidateKfuncBTFPrototype(symbol, kernelBTF)
}

func validateKfuncExecutionContract(op kernelOperationContract, prog programContract, entryName string) error {
	return bpf.ValidateKfuncExecutionContract(op, toContractView(prog), entryName)
}

func resolveKsockBTFLayout(kernelBTF *btf.Spec) (any, error) {
	return bpf.ResolveKsockBTFLayout(kernelBTF)
}

func resolveFileReaderBTFLayout(kernelBTF *btf.Spec) (any, error) {
	return bpf.ResolveFileReaderBTFLayout(kernelBTF)
}

func objectCalleeFromExternal(fn *ExternalFunc) objectCallee {
	return bpf.ObjectCalleeFromExternal(fn)
}

func netipInitializer(global *GlobalIR, module *ModuleIR) (any, error) {
	return bpf.NetipInitializer(global, module)
}

func isContextType(typ types.Type, packagePath, name string) bool {
	return bpf.IsContextType(typ, packagePath, name)
}

func isErrorType(typ types.Type) bool { return bpf.IsErrorType(typ) }

func isNamedPointerType(typ types.Type, packagePath, name string) bool {
	return bpf.IsNamedPointerType(typ, packagePath, name)
}

func isKernelSocketPointerType(typ types.Type, packagePath string) bool {
	return bpf.IsKernelSocketPointerType(typ, packagePath)
}

func isMemoryType(typ types.Type) bool { return bpf.IsMemoryType(typ) }

func isScratchpadSliceElementType(typ types.Type) bool { return bpf.IsScratchpadSliceElementType(typ) }

func isScalar(typ types.Type) bool { return bpf.IsScalar(typ) }

func staticSequenceLengthIR(function *FunctionIR, value *ValueIR, builtin string) (int64, bool) {
	return bpf.StaticSequenceLengthIR(function, value, builtin)
}

func fnvReceiver(call *InstructionIR) *InstructionIR { return bpf.FNVReceiver(call) }

func fnvWidthIR(fn *ExternalFunc) int { return bpf.FNVWidthIR(fn) }

func syncAtomicOperationObject(object *types.Func) (string, bool) {
	return bpf.SyncAtomicOperationObject(object)
}

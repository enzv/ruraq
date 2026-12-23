// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"encoding/binary"
	"go/types"
	"io"
	"log/slog"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/check"
	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/loader"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
)

// Thin package-internal aliases bridging the extracted diag and isa packages
// while remaining internal files migrate to mir, loader, check, and bpf.

type (
	DiagnosticSpec  = diag.Spec
	Phase           = diag.Phase
	diagnosticError = diag.Error
	diagnosticCall  = diag.Call
)

const (
	PhaseLoad     = diag.Load
	PhaseMIR      = diag.MIR
	PhaseAnalyze  = diag.Analyze
	PhaseLower    = diag.Lower
	PhaseRegalloc = diag.Regalloc
	PhaseEmit     = diag.Emit
	PhaseVerify   = diag.Verify
)

func Diagnostics() []DiagnosticSpec { return diag.Specs() }

func DiagnosticCode(err error) string { return diag.Code(err) }

func FormatError(format string, args ...any) error { return diag.Errorf(format, args...) }

func WrapError(operation string, cause error) error { return diag.Wrap(operation, cause) }

func wrapPackageDiagnostic(packagePath, operation string, cause error) error {
	return diag.WrapPackage(packagePath, operation, cause)
}

func FormatBuildError(dir string, err error) error { return diag.FormatBuild(dir, err) }

func shortDiagnosticPath(dir, filename string) string { return diag.ShortPath(dir, filename) }

func NewLogger(w io.Writer, level slog.Level, jsonFormat bool, phases ...Phase) *slog.Logger {
	return diag.NewLogger(w, level, jsonFormat, phases...)
}

type (
	isaProfile            = isa.Profile
	callConvention        = isa.CallConvention
	ExecutionCapability   = isa.Capability
	CapabilityRequirement = isa.Requirement
	CapabilityError       = isa.CapabilityError
	VerifyResult          = isa.VerifyResult
	bpfVMState            = isa.VMState
	VerifierPointerClass  = isa.VerifierPointerClass
	knownBits             = isa.KnownBits
	stackLiveMask         = isa.StackLiveMask
	finiteValueSet        = isa.FiniteValueSet
	bpfRegAttr            = isa.RegAttr
	insnAttr              = isa.InsnAttr
)

const (
	CapabilityBTF        = isa.CapBTF
	CapabilityHelperCall = isa.CapHelperCall
	CapabilityKfunc      = isa.CapKfunc
	CapabilityCallback   = isa.CapCallback
	CapabilityLock       = isa.CapLock
	CapabilityMap        = isa.CapMap

	VerifierScalar           = isa.VerifierScalar
	VerifierStackPointer     = isa.VerifierStackPointer
	VerifierMapValuePointer  = isa.VerifierMapValuePointer
	VerifierContextPointer   = isa.VerifierContextPointer
	VerifierUnknownPointer   = isa.VerifierUnknownPointer
	VerifierPacketPointer    = isa.VerifierPacketPointer
	VerifierPacketEndPointer = isa.VerifierPacketEndPointer
	VerifierBTFPointer       = isa.VerifierBTFPointer
	VerifierArenaPointer     = isa.VerifierArenaPointer

	helperOpaque    = isa.HelperOpaque
	helperPure      = isa.HelperPure
	helperReadOnly  = isa.HelperReadOnly
	helperMapLookup = isa.HelperMapLookup
	helperMapUpdate = isa.HelperMapUpdate
	helperMapDelete = isa.HelperMapDelete

	bpfVMMemBase = isa.VMMemBase
)

func knownBitsConst(v uint64) knownBits { return isa.KnownBitsConst(v) }
func finiteValueSetConst(v uint64) finiteValueSet { return isa.FiniteValueSetConst(v) }
func evalConstBranch(inst asm.Instruction, state insnAttr) (bool, bool) {
	return isa.EvalConstBranch(inst, state)
}
func helperInvalidatesPacketPointers(fn asm.BuiltinFunc) bool {
	return isa.HelperInvalidatesPacketPointers(fn)
}

func classifyHelperEffect(fn asm.BuiltinFunc) isa.HelperEffectKind {
	return isa.ClassifyHelperEffect(fn)
}

func evalPacketBoundsBranch(inst asm.Instruction, state insnAttr) (known bool, taken bool) {
	return isa.EvalPacketBoundsBranch(inst, state)
}

func alignAfterAdd(align uint8, delta int64) uint8 {
	return isa.AlignAfterAdd(align, delta)
}

var currentBPF = isa.Current

func isaProfileForKernel(major, minor int) isaProfile { return isa.ForKernel(major, minor) }

func VerifyObject(object []byte, entry string, kernelBTF *btf.Spec) (*VerifyResult, error) {
	return isa.VerifyObject(object, entry, kernelBTF)
}

func RequirementsForProgram(program *ebpf.ProgramSpec, maps map[string]*ebpf.MapSpec) []CapabilityRequirement {
	return isa.RequirementsForProgram(program, maps)
}

func regMaskBit(r asm.Register) uint16          { return isa.RegMaskBit(r) }
func insnReadMask(inst asm.Instruction) uint16  { return isa.InsnReadMask(inst) }
func insnWriteMask(inst asm.Instruction) uint16 { return isa.InsnWriteMask(inst) }

func interpretBPF(insns asm.Instructions, state *bpfVMState, maxSteps int) error {
	return isa.Interpret(insns, state, maxSteps)
}

func verifyEmittedInstructions(insns asm.Instructions, frameUsed int16) error {
	return isa.VerifyEmitted(insns, frameUsed)
}

func initialVerifyRegsForContract(entry bool, kind ebpf.ProgramType) [11]bpfRegAttr {
	return isa.InitialVerifyRegsForContract(entry, kind)
}

func analyzeAndVerifyInstructions(insns asm.Instructions, frameUsed int16, entry bool) ([]insnAttr, error) {
	return isa.AnalyzeAndVerify(insns, frameUsed, entry)
}

func analyzeAndVerifyInstructionsWithInit(insns asm.Instructions, frameUsed int16, initRegs [11]bpfRegAttr) ([]insnAttr, error) {
	return isa.AnalyzeAndVerifyWithInit(insns, frameUsed, initRegs)
}

func scalarRegAttr() bpfRegAttr { return isa.ScalarRegAttr() }

func pointerRegAttr(class VerifierPointerClass, off int32, offsetKnown bool, align uint8) bpfRegAttr {
	return isa.PointerRegAttr(class, off, offsetKnown, align)
}

type (
	ELFSectionInfo = obj.SectionInfo
	ELFProgramInfo = obj.ProgramInfo
	ELFMapInfo     = obj.MapInfo
	ELFInspection  = obj.Inspection
	SlogNote       = obj.SlogNote
	SlogField      = obj.SlogField
	SlogSite       = obj.SlogSite
	rodataBuilder  = obj.RodataBuilder
)

func InspectELF(object []byte) (ELFInspection, error) { return obj.Inspect(object) }

func ParseSlogSites(object []byte) ([]SlogSite, error) { return obj.ParseSlogSites(object) }

func equalSlogSite(left, right SlogSite) bool { return obj.EqualSlogSite(left, right) }

func encodeSlogNote(sites []SlogSite, byteOrder binary.ByteOrder) ([]byte, error) {
	return obj.EncodeSlogNote(sites, byteOrder)
}

func newRodataBuilder(existing *objectDataSection) *rodataBuilder {
	if existing == nil {
		return obj.NewRodataBuilder(nil)
	}
	ds := toObjDataSection(*existing)
	return obj.NewRodataBuilder(&ds)
}

func toObjDataSection(s objectDataSection) obj.DataSection {
	vars := make([]obj.DataVariable, len(s.variables))
	for i, v := range s.variables {
		vars[i] = obj.DataVariable{Name: v.name, Offset: v.offset, Size: v.size, TypeName: v.typeName, Type: v.typ}
	}
	return obj.DataSection{
		Name:      s.name,
		Data:      s.data,
		Size:      s.size,
		Writable:  s.writable,
		NoBits:    s.noBits,
		Align:     s.align,
		Variables: vars,
	}
}

func fromObjDataSection(s obj.DataSection) objectDataSection {
	vars := make([]objectDataVariable, len(s.Variables))
	for i, v := range s.Variables {
		vars[i] = objectDataVariable{name: v.Name, offset: v.Offset, size: v.Size, typeName: v.TypeName, typ: v.Type}
	}
	return objectDataSection{
		name:      s.Name,
		data:      s.Data,
		size:      s.Size,
		writable:  s.Writable,
		noBits:    s.NoBits,
		align:     s.Align,
		variables: vars,
	}
}

func rodataBuilderSection(b *rodataBuilder) (objectDataSection, bool) {
	sec, ok := b.Section()
	if !ok {
		return objectDataSection{}, false
	}
	return fromObjDataSection(sec), true
}

func rodataScalarElementSize(typ types.Type) (uint8, bool) {
	return obj.RodataScalarElementSize(typ)
}

func serializeRodataScalarArray(elemType types.Type, values []int64, byteOrder binary.ByteOrder) ([]byte, uint8, bool) {
	return obj.SerializeRodataScalarArray(elemType, values, byteOrder)
}

type memProvenance = mir.MemProvenance

const (
	regionUnknown = mir.MemUnknown
	regionNull    = mir.MemNull
	regionPacket  = mir.MemPacket
	regionRodata  = mir.MemRodata
	regionData    = mir.MemData
	regionMapVal  = mir.MemMapVal
	regionStack   = mir.MemStack
	regionScratch = mir.MemScratch
)

func isHostLayoutMarkerType(typ types.Type) bool           { return mir.IsHostLayoutMarkerType(typ) }
func isZeroSizedMarkerField(t types.Type, s types.Sizes) bool {
	return mir.IsZeroSizedMarkerField(t, s)
}
func typeSizeof(typ types.Type, sizes types.Sizes) int64    { return mir.TypeSizeof(typ, sizes) }
func structOffsets(st *types.Struct, sizes types.Sizes) []int64 {
	return mir.StructOffsets(st, sizes)
}
func validateHostLayoutBoundary(typ types.Type) error       { return mir.ValidateHostLayoutBoundary(typ) }
func canWriteProvenance(p memProvenance, width int64) bool  { return mir.CanWriteProvenance(p, width) }
func canReadProvenance(p memProvenance, width int64) bool   { return mir.CanReadProvenance(p, width) }

type (
	EmbedEntry   = loader.EmbedEntry
	embedVarPlan = loader.EmbedVarPlan

	reentrancyClass = check.ReentrancyClass
	FunctionBudget  = check.FunctionBudget
)

const (
	embedNone   = loader.EmbedNone
	embedString = loader.EmbedString
	embedBytes  = loader.EmbedBytes
	embedFS     = loader.EmbedFS

	MaxCallDepth            = check.MaxCallDepth
	MaxFunctions            = check.MaxFunctions
	maxCallDepth            = check.MaxCallDepth
	maxFunctions            = check.MaxFunctions
	reentrancyPerInvocation = check.ReentrancyPerInvocation
	reentrancySharedState   = check.ReentrancySharedState
)

func embedFileLess(x, y string) bool { return loader.EmbedFileLess(x, y) }

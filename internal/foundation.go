// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"encoding/binary"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"io"
	"log/slog"
	"math/big"
	"runtime"
	"sort"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/tools/go/analysis"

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

func NewLogger(w io.Writer, level slog.Level, jsonFormat bool, phases ...Phase) *slog.Logger {
	return diag.NewLogger(w, level, jsonFormat, phases...)
}

type (
	callConvention        = isa.CallConvention
	ExecutionCapability   = isa.Capability
	CapabilityRequirement = isa.Requirement
	CapabilityError       = isa.CapabilityError
	VerifyResult          = isa.VerifyResult
	bpfVMState            = isa.VMState
	VerifierPointerClass  = isa.VerifierPointerClass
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
)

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
	ELFSectionInfo     = obj.SectionInfo
	ELFProgramInfo     = obj.ProgramInfo
	ELFMapInfo         = obj.MapInfo
	ELFInspection      = obj.Inspection
	SlogNote           = obj.SlogNote
	SlogField          = obj.SlogField
	SlogSite           = obj.SlogSite
	rodataBuilder      = obj.RodataBuilder
	coreRelocation     = obj.CORERelocation
	kernelProjection   = obj.KernelProjection
	btfSourceLocation  = obj.SourceLocation
	objectDataSection  = obj.DataSection
	objectDataVariable = obj.DataVariable
	objectFunction     = obj.Function
	objectRelocation   = obj.Relocation
)

const (
	coreFieldByteOffset = obj.COREFieldByteOffset
	coreFieldByteSize   = obj.COREFieldByteSize
	coreFieldExists     = obj.COREFieldExists
	coreFieldSigned     = obj.COREFieldSigned
	coreFieldLShiftU64  = obj.COREFieldLShiftU64
	coreFieldRShiftU64  = obj.COREFieldRShiftU64
	coreTypeIDLocal     = obj.CORETypeIDLocal
	coreTypeIDTarget    = obj.CORETypeIDTarget
	coreTypeExists      = obj.CORETypeExists
	coreTypeSize        = obj.CORETypeSize
	coreEnumValueExists = obj.COREEnumValueExists
	coreEnumValueValue  = obj.COREEnumValueValue
	coreTypeMatches     = obj.CORETypeMatches

	structOpsLinkSection = obj.StructOpsLinkSection
	structOpsMapName     = obj.StructOpsMapName
	slogNoteSection      = obj.SlogNoteSection

	bpfFlagSleepable         uint32 = 0x10
	bpfFlagXDPHasFrags       uint32 = 0x20
	bpfFlagLink              uint32 = obj.BPFFlagLink
	bpfMapUpdateAny          int32  = 0
	bpfMapUpdateNoExist      int32  = 1
	bpfLocalStorageGetCreate int32  = 1

	linuxAFInet4       = 2
	linuxAFInet6       = 10
	linuxSockDgram     = 2
	linuxIPProtoUDP    = 17
	linuxEtherTypeIP   = 0x0800
	linuxErrnoEIO      = 5
	linuxErrnoEBADF    = 9
	linuxErrnoEFAULT   = 14
	linuxErrnoEEXIST   = 17
	linuxErrnoEINVAL   = 22
	linuxErrnoEMSGSIZE = 90
)

var (
	taskProjection             = obj.TaskProjection
	registersProjection        = obj.RegistersProjection
	netfilterPacketProjection  = obj.NetfilterPacketProjection
	netfilterContextBTF        = obj.NetfilterContextBTF
	kernelInodeProjection      = obj.KernelInodeProjection
	kernelFileProjection       = obj.KernelFileProjection
	binaryParametersProjection = obj.BinaryParametersProjection
)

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

func toObjMapDescriptor(r mapResource) obj.MapDescriptor {
	var inner *obj.MapDescriptor
	if r.innerMap != nil {
		d := toObjMapDescriptor(*r.innerMap)
		inner = &d
	}
	return obj.MapDescriptor{
		Name:           r.name,
		Kind:           r.kind,
		KeyType:        r.keyType,
		ValueType:      r.valueType,
		Sizes:          r.sizes,
		KeyBTF:         r.keyBTF,
		ValueBTF:       r.valueBTF,
		MaxEntries:     r.maxEntries,
		MapFlags:       r.mapFlags,
		MapExtra:       r.mapExtra,
		DataSection:    r.dataSection,
		OmitBTFKey:     r.omitBTFKey,
		OmitBTFValue:   r.omitBTFValue,
		OmitMaxEntries: r.omitMaxEntries,
		InnerMap:       inner,
	}
}

func toObjMapDescriptors(resources map[string]mapResource) map[string]obj.MapDescriptor {
	if resources == nil {
		return nil
	}
	out := make(map[string]obj.MapDescriptor, len(resources))
	for name, r := range resources {
		out[name] = toObjMapDescriptor(r)
	}
	return out
}

func writeELFObject(program *ebpf.ProgramSpec, contract *programContract, functionSymbols []string, maps map[string]*ebpf.MapSpec, mapResources map[string]mapResource, dataSections []objectDataSection, byteOrder binary.ByteOrder, includeBTF bool, coreRelocations []coreRelocation, btfTypes []btf.Type, btfSources map[string]btfSourceLocation, sourcePackagePath string, structOps *btf.Struct, slogSiteLists ...[]SlogSite) ([]byte, error) {
	table := ""
	if contract != nil {
		table = contract.target.table
	}
	return obj.WriteELFObject(program, contract != nil, table, functionSymbols, maps, toObjMapDescriptors(mapResources), dataSections, byteOrder, includeBTF, coreRelocations, btfTypes, btfSources, sourcePackagePath, structOps, slogSiteLists...)
}

func writeELFPrograms(programs []objectProgram, maps map[string]*ebpf.MapSpec, mapResources map[string]mapResource, byteOrder binary.ByteOrder, includeBTF bool, sourcePackagePath string) ([]byte, error) {
	converted := make([]obj.Program, len(programs))
	for i, p := range programs {
		converted[i] = toObjProgram(p)
	}
	return obj.WriteELFPrograms(converted, maps, toObjMapDescriptors(mapResources), byteOrder, includeBTF, sourcePackagePath)
}

func marshalObjectFunction(function objectFunction, functionIndexes map[string]uint32, functionValues map[string]uint64, mapSymbols, dataSymbols, kfuncSymbols map[string]uint32, entrySymbol string, sectionOffset uint64, byteOrder binary.ByteOrder) ([]byte, []objectRelocation, error) {
	return obj.MarshalObjectFunction(function, functionIndexes, functionValues, mapSymbols, dataSymbols, kfuncSymbols, entrySymbol, sectionOffset, byteOrder)
}

func restoreArenaAddressSpaceCasts(code asm.Instructions, encoded []byte, byteOrder binary.ByteOrder) error {
	return obj.RestoreArenaAddressSpaceCasts(code, encoded, byteOrder)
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

func uapiContextFieldLayout(fieldPath string) (contextFieldRead, bool) {
	member, offset, size, ok := obj.UAPIContextFieldLayout(fieldPath)
	if !ok {
		return contextFieldRead{}, false
	}
	return contextFieldRead{member: member, offset: offset, size: asmSize(size), path: fieldPath}, true
}

func btfTypeForGo(typ types.Type, sourcePackagePath string, sizes types.Sizes) (btf.Type, error) {
	return obj.BTFTypeForGo(typ, sourcePackagePath, sizes)
}

func namedContextType(typ *types.Named, sourcePackagePath string) bool {
	return obj.NamedContextType(typ, sourcePackagePath)
}

func insertKernelBTFPath(root *btf.Struct, fieldPath string, leaf btf.Type, rootOffset uint32) error {
	return obj.InsertKernelBTFPath(root, fieldPath, leaf, rootOffset)
}

func kernelTypeRootName(typ types.Type, packagePath string) (string, bool) {
	return obj.KernelTypeRootName(typ, packagePath)
}

func isKernelTypeMarker(typ types.Type, packagePath string) bool {
	return obj.IsKernelTypeMarker(typ, packagePath)
}

func kernelProjectionFromGoType(typ types.Type, packagePath string, sizes types.Sizes) (*kernelProjection, error) {
	return obj.KernelProjectionFromGoType(typ, packagePath, sizes)
}

func resolveKernelProjectionFromReference(projection *kernelProjection, reference btf.Type) error {
	return obj.ResolveKernelProjectionFromReference(projection, reference)
}

func kernelProjectionFieldAccessor(projection *kernelProjection, fieldPath string) (string, error) {
	return obj.KernelProjectionFieldAccessor(projection, fieldPath)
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

func rodataScalarElementSize(typ types.Type) (uint8, bool) {
	return obj.RodataScalarElementSize(typ)
}

func serializeRodataScalarArray(elemType types.Type, values []int64, byteOrder binary.ByteOrder) ([]byte, uint8, bool) {
	return obj.SerializeRodataScalarArray(elemType, values, byteOrder)
}

type (
	memProvenance = mir.MemProvenance
	SourcePackage = mir.SourcePackage

	ModuleIR                = mir.Module
	FunctionIR              = mir.Func
	BlockIR                 = mir.Block
	InstructionIR           = mir.Inst
	ValueIR                 = mir.Value
	ValueID                 = mir.ValueID
	ValueKind               = mir.ValueKind
	GlobalIR                = mir.Global
	ExternalFunc            = mir.ExternalFunc
	CallCommonIR            = mir.CallCommon
	PhiEdgeIR               = mir.PhiEdge
	SelectDataIR            = mir.SelectData
	SelectStateIR           = mir.SelectState
	CallEdgeIR              = mir.CallEdge
	FunctionParameterPlanIR = mir.FunctionParameterPlan
	IROperation             = mir.Op
	CallKind                = mir.CallKind
	callResolution          = mir.CallResolution
	ProofRule               = mir.ProofKind
	ProofWitness            = mir.ProofWitness
	MemoryAccessMode        = mir.MemoryAccessMode
	mapDirectiveBinding     = mir.MapDirectiveBinding
	boundedRecursiveCall    = mir.BoundedRecursiveCall
	EffectSummary           = mir.EffectSummary
	EscapeSink              = mir.EscapeSink
	EscapeFact              = mir.EscapeFact
	EscapeSummary           = mir.EscapeSummary

	RegionKind         = mir.RegionKind
	MemoryLifetimeKind = mir.MemoryLifetimeKind
	MemoryLifetime     = mir.MemoryLifetime
	MemoryRegion       = mir.MemoryRegion
	MemoryRef          = mir.MemoryRef
	MemoryAccessRange  = mir.MemoryAccessRange
	MemoryAccess       = mir.MemoryAccess
	memoryRegionResolver = mir.RegionResolver

	kernelBTFLoader          = mir.KernelBTFLoader
	ABIKind                  = mir.ABIKind
	ABIField                 = mir.ABIField
	ABIFrame                 = mir.ABIFrame
	CallLayout               = mir.CallLayout
	subprogramResultLayout   = mir.SubprogramResultLayout
)

const (
	regionUnknown = mir.MemUnknown
	regionNull    = mir.MemNull
	regionPacket  = mir.MemPacket
	regionRodata  = mir.MemRodata
	regionData    = mir.MemData
	regionMapVal  = mir.MemMapVal
	regionStack   = mir.MemStack
	regionScratch = mir.MemScratch

	NoValue = mir.NoValue

	ValInvalid = mir.ValInvalid
	ValParam   = mir.ValParam
	ValFreeVar = mir.ValFreeVar
	ValConst   = mir.ValConst
	ValGlobal  = mir.ValGlobal
	ValFunc    = mir.ValFunc
	ValBuiltin = mir.ValBuiltin
	ValInstr   = mir.ValInstr

	IROpUnknown             = mir.OpUnknown
	IROpAlloc               = mir.OpAlloc
	IROpPhi                 = mir.OpPhi
	IROpCall                = mir.OpCall
	IROpGo                  = mir.OpGo
	IROpDefer               = mir.OpDefer
	IROpRunDefers           = mir.OpRunDefers
	IROpStore               = mir.OpStore
	IROpUnOp                = mir.OpUnOp
	IROpBinOp               = mir.OpBinOp
	IROpConvert             = mir.OpConvert
	IROpChangeType          = mir.OpChangeType
	IROpField               = mir.OpField
	IROpFieldAddr           = mir.OpFieldAddr
	IROpIndex               = mir.OpIndex
	IROpIndexAddr           = mir.OpIndexAddr
	IROpSlice               = mir.OpSlice
	IROpMakeSlice           = mir.OpMakeSlice
	IROpMakeMap             = mir.OpMakeMap
	IROpMakeChan            = mir.OpMakeChan
	IROpMakeClosure         = mir.OpMakeClosure
	IROpSend                = mir.OpSend
	IROpSelect              = mir.OpSelect
	IROpLookup              = mir.OpLookup
	IROpMapUpdate           = mir.OpMapUpdate
	IROpRange               = mir.OpRange
	IROpNext                = mir.OpNext
	IROpIf                  = mir.OpIf
	IROpJump                = mir.OpJump
	IROpReturn              = mir.OpReturn
	IROpPanic               = mir.OpPanic
	IROpExtract             = mir.OpExtract
	IROpChangeInterface     = mir.OpChangeInterface
	IROpMakeInterface       = mir.OpMakeInterface
	IROpTypeAssert          = mir.OpTypeAssert
	IROpTypeSwitch          = mir.OpTypeSwitch
	IROpMultiConvert        = mir.OpMultiConvert
	IROpSliceToArrayPointer = mir.OpSliceToArrayPointer

	CallDirect       = mir.CallDirect
	CallDeferred     = mir.CallDeferred
	CallAsynchronous = mir.CallAsynchronous
	CallInterface    = mir.CallInterface

	callResolveOrdinaryBody            = mir.CallResolveOrdinaryBody
	callResolveMandatoryBoundary       = mir.CallResolveMandatoryBoundary
	callResolveNecessarySpecialization = mir.CallResolveNecessarySpecialization
	callResolveUnavailableExternal     = mir.CallResolveUnavailableExternal

	exactContractNone              = mir.ExactContractNone
	exactContractCompilerIntrinsic = mir.ExactContractCompilerIntrinsic
	exactContractSemanticOp        = mir.ExactContractSemanticOp
	exactContractMathRandV2        = mir.ExactContractMathRandV2
	exactContractTimeStdlib        = mir.ExactContractTimeStdlib
	exactContractTaskIdentity      = mir.ExactContractTaskIdentity
	exactContractSlog              = mir.ExactContractSlog
	exactContractContextBackground = mir.ExactContractContextBackground
	exactContractUnsafe            = mir.ExactContractUnsafe
	exactContractMathFloatBits     = mir.ExactContractMathFloatBits
	exactContractBoolToUint8       = mir.ExactContractBoolToUint8
	exactContractFIPSIndicator     = mir.ExactContractFIPSIndicator
	exactContractWriteString       = mir.ExactContractWriteString
	exactContractByteAlgLeaf       = mir.ExactContractByteAlgLeaf
	exactContractErrorsIs          = mir.ExactContractErrorsIs
	exactContractFNV               = mir.ExactContractFNV
	exactContractNetip             = mir.ExactContractNetip
	exactContractRuntimeCallers    = mir.ExactContractRuntimeCallers
	exactContractNetUDPAddr        = mir.ExactContractNetUDPAddr
	exactContractPtraceRegsPC      = mir.ExactContractPtraceRegsPC

	ProofStaticCallTarget      = mir.ProofStaticCallTarget
	ProofStableRegionIdentity  = mir.ProofStableRegionIdentity
	ProofPointerClassPreserved = mir.ProofPointerClassPreserved
	ProofBoundedResource       = mir.ProofBoundedResource
	ProofSubprogramABI         = mir.ProofSubprogramABI
	ProofMemoryRegion          = mir.ProofMemoryRegion
	ProofMemoryRange           = mir.ProofMemoryRange
	ProofMemoryUnknown         = mir.ProofMemoryUnknown
	ProofPointerClass          = mir.ProofPointerClass
	ProofEscapeAnalysis        = mir.ProofEscapeAnalysis
	ProofRepeatedDeferBound    = mir.ProofRepeatedDeferBound
	ProofPanicRecovery         = mir.ProofPanicRecovery
	ProofOwnership             = mir.ProofOwnership

	MemoryRead  = mir.MemoryRead
	MemoryWrite = mir.MemoryWrite

	EscapeReturn          = mir.EscapeReturn
	EscapePersistentStore = mir.EscapePersistentStore
	EscapeAsyncLaunch     = mir.EscapeAsyncLaunch
	EscapeChannelSend     = mir.EscapeChannelSend
	EscapeUnknownCall     = mir.EscapeUnknownCall
	EscapeCallee          = mir.EscapeCallee

	RegionUnknown      = mir.RegionUnknown
	RegionStack        = mir.RegionStack
	RegionBorrowed     = mir.RegionBorrowed
	RegionCaptured     = mir.RegionCaptured
	RegionGlobal       = mir.RegionGlobal
	RegionMapValue     = mir.RegionMapValue
	RegionLocalMap     = mir.RegionLocalMap
	RegionChannel      = mir.RegionChannel
	RegionSliceBacking = mir.RegionSliceBacking
	RegionRegister     = mir.RegionRegister
	RegionRodata       = mir.RegionRodata
	RegionGlobalData   = mir.RegionGlobalData
	RegionGlobalBSS    = mir.RegionGlobalBSS
	RegionPacket       = mir.RegionPacket
	RegionScratchpad   = mir.RegionScratchpad
	regionPacketRO     = mir.RegionPacketRO
	regionPacketRW     = mir.RegionPacketRW
	RegionContext      = mir.RegionContext
	RegionOwnedObject  = mir.RegionOwnedObject
	RegionArena        = mir.RegionArena
	RegionKernel       = mir.RegionKernel

	LifetimeUnknown     = mir.LifetimeUnknown
	LifetimeInstruction = mir.LifetimeInstruction
	LifetimeFunction    = mir.LifetimeFunction
	LifetimeBorrowed    = mir.LifetimeBorrowed
	LifetimeCapture     = mir.LifetimeCapture
	LifetimeProgram     = mir.LifetimeProgram
	LifetimeMapValue    = mir.LifetimeMapValue
	LifetimeCallback    = mir.LifetimeCallback
	LifetimeOwnedObject = mir.LifetimeOwnedObject

	trampolineSlotSize       = mir.TrampolineSlotSize
	defaultHostKernelBTFPath = mir.DefaultHostKernelBTFPath
	RegABI                   = mir.RegABI
	FrameABI                 = mir.FrameABI
)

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

func VerifyModuleIR(module *ModuleIR) error                      { return mir.VerifyModule(module) }
func qualifiedFunctionIR(fn *FunctionIR) string                  { return fn.QualifiedName() }
func sameHydratedType(a, b types.Type, seen map[[2]types.Type]bool) bool {
	return mir.SameHydratedType(a, b, seen)
}
func sameType(l, r types.Type) bool { return mir.SameType(l, r) }

func populateIRMemoryRefs(module *ModuleIR, function *FunctionIR) {
	mir.PopulateMemoryRefs(module, function)
}
func firstIRArg(inst *InstructionIR) ValueID {
	if inst == nil || len(inst.Args) == 0 {
		return NoValue
	}
	return inst.Args[0]
}
func globalIRFromValue(fn *FunctionIR, id ValueID, seen map[ValueID]bool) *GlobalIR {
	return mir.GlobalFromValue(fn, id, seen)
}
func memoryRefsMayAlias(l, r MemoryRef) bool                { return mir.MemoryRefsMayAlias(l, r) }
func constantInt64IR(fn *FunctionIR, id ValueID) (int64, bool) {
	return mir.ConstantInt64(fn, id)
}
func packetRegion(t types.Type, path string) RegionKind     { return mir.PacketRegion(t, path) }
func preservesMemoryRepresentation(s, d types.Type) bool    { return mir.PreservesMemoryRepresentation(s, d) }
func isUnsafeBuiltinCallIR(c *CallCommonIR, n string) bool  { return mir.IsUnsafeBuiltinCall(c, n) }
func isUnsafeSliceDataCallIR(c *CallCommonIR) bool          { return mir.IsUnsafeSliceDataCall(c) }
func isUnsafeSliceCallIR(c *CallCommonIR) bool              { return mir.IsUnsafeSliceCall(c) }
func isUnsafePointerConversionIR(s, d types.Type) bool      { return mir.IsUnsafePointerConversion(s, d) }

func trampolineBasicKind(typ btf.Type) types.BasicKind          { return mir.TrampolineBasicKind(typ) }
func isBTFStructPointerNamed(typ btf.Type, name string) bool    { return mir.IsBTFStructPointerNamed(typ, name) }
func fixedWidthBasicKind(typ types.Type) types.BasicKind        { return mir.FixedWidthBasicKind(typ) }
func planSubprogramABISignatureIR(sig *types.Signature, freeVars []types.Type, sizes types.Sizes, asyncFailure bool, cb map[int]FunctionParameterPlanIR, fp map[int]bool, forceFrame ...bool) (CallLayout, error) {
	return mir.PlanSubprogramABISignature(sig, freeVars, sizes, asyncFailure, cb, fp, forceFrame...)
}
func isInterfaceType(typ types.Type) bool                       { return mir.IsInterfaceType(typ) }
func resolveStaticFunctionArgumentIR(fn *FunctionIR, id ValueID) (*FunctionIR, []ValueID, bool) {
	return mir.ResolveStaticFunctionArgument(fn, id)
}
func closureCaptureNeedsNullGuardIR(fn *FunctionIR, fv *ValueIR) bool {
	return mir.ClosureCaptureNeedsNullGuard(fn, fv)
}
func isBoundMethodThunkIR(fn *FunctionIR) bool                  { return mir.IsBoundMethodThunk(fn) }
func validateSubprogramSignatureWithFunctionParameters(c callConvention, sig *types.Signature, fp map[int]bool) error {
	return mir.ValidateSubprogramSignature(c, sig, fp)
}
func supportedStackPointerParameter(typ types.Type) bool        { return mir.SupportedStackPointerParameter(typ) }
func subprogramUsesIndirectResult(sig *types.Signature) bool    { return mir.SubprogramUsesIndirectResult(sig) }
func subprogramIndirectResultType(sig *types.Signature) (types.Type, bool) {
	return mir.SubprogramIndirectResultType(sig)
}
func layoutSubprogramResults(sig *types.Signature, sizes types.Sizes) (subprogramResultLayout, error) {
	return mir.LayoutSubprogramResults(sig, sizes)
}
func supportedSliceParameterType(typ types.Type) bool           { return mir.SupportedSliceParameterType(typ) }
func signatureArgumentRegisterCount(sig *types.Signature) int   { return mir.SignatureArgumentRegisterCount(sig) }
func signatureArgumentRegisterOffset(sig *types.Signature, index int) (int, error) {
	return mir.SignatureArgumentRegisterOffset(sig, index)
}
func validateCall(c callConvention, sig *types.Signature, argCount int) error {
	return mir.ValidateCall(c, sig, argCount)
}
func validateCallWithFunctionParameters(c callConvention, sig *types.Signature, argCount int, fp map[int]bool) error {
	return mir.ValidateCallWithFunctionParameters(c, sig, argCount, fp)
}
func signatureArgumentType(sig *types.Signature, idx int) types.Type {
	return mir.SignatureArgumentType(sig, idx)
}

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
	EmbedEntry = mir.EmbedEntry

	sourcePackage    = loader.SourcePackage
	sourcePackageMap = loader.SourcePackageMap
	compilePackage   = loader.CompiledPkg

	globalLayout             = mir.GlobalLayout
	globalAddress            = mir.GlobalAddress
	rodataSliceInfo          = mir.RodataSliceInfo
	rodataStructPtrInfo      = mir.RodataStructPtrInfo
	rodataStringEntry        = mir.RodataStringEntry
	rodataStringSliceInfo    = mir.RodataStringSliceInfo
	rodataStructPtrFieldInfo = mir.RodataStructPtrFieldInfo
	rodataMemFieldInfo       = mir.RodataMemFieldInfo
	rodataStructValInfo      = mir.RodataStructValInfo
	rodataUniqueHandleInfo   = mir.RodataUniqueHandleInfo
	rodataStringMapEntry     = mir.RodataStringMapEntry
	rodataStringMapInfo      = mir.RodataStringMapInfo
	RodataEmbedFSInfo        = mir.RodataEmbedFSInfo
	RodataErrorSentinelInfo  = mir.RodataErrorSentinelInfo

	FunctionBudget  = check.FunctionBudget
	CallSiteIRPlan  = check.CallSiteIRPlan
	CallSitePlan    = check.CallSitePlan
	FunctionPlan    = check.FunctionPlan
	resourcePlan    = check.ResourcePlan
	sourceLoopPlan  = check.LoopPlan

	scratchpadLocal       = check.ScratchpadLocal
	scratchpadFunction    = check.ScratchpadFunction
	scratchpadCompilation = check.ScratchpadCompilation
)

const (
	maxRodataBlobBytes = mir.MaxRodataBlobBytes

	MaxCallDepth            = check.MaxCallDepth
	MaxFunctions            = check.MaxFunctions
	MaxRecursionDepth       = check.MaxRecursionDepth
	maxCallDepth            = check.MaxCallDepth
	maxFunctions            = check.MaxFunctions
	maxScratchpadValueSize   = check.MaxScratchpadValueSize
	largeLocalStackThreshold = check.LargeLocalStackThreshold
	scratchFrameBudget       = check.ScratchFrameBudget
	reentrancyPerInvocation = check.ReentrancyPerInvocation
	reentrancySharedState   = check.ReentrancySharedState
)

func embedFileLess(x, y string) bool { return loader.EmbedFileLess(x, y) }

func newGlobalLayout() *globalLayout { return mir.NewGlobalLayout() }

func isGlobalDataSection(name string) bool { return mir.IsGlobalDataSection(name) }

func isIOReaderAtType(typ types.Type) bool { return mir.IsIOReaderAtType(typ) }

func supportedInterfaceConcreteValue(typ types.Type) bool {
	return mir.SupportedInterfaceConcreteValue(typ)
}

func containsIdenticalType(typesSeen []types.Type, typ types.Type) bool {
	return mir.ContainsIdenticalType(typesSeen, typ)
}

func identicalFunctionTypes(left, right types.Type) bool {
	return mir.IdenticalFunctionTypes(left, right)
}

func rodataStructPtrGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataStructPtrInfo, bool) {
	return mir.RodataStructPtrGlobalForValue(fn, val, globals)
}

func rodataStringSliceGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataStringSliceInfo, bool) {
	return mir.RodataStringSliceGlobalForValue(fn, val, globals)
}

func rodataStructValGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataStructValInfo, bool) {
	return mir.RodataStructValGlobalForValue(fn, val, globals)
}

func rodataStructValFieldPtrForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (rodataStructPtrFieldInfo, bool) {
	return mir.RodataStructValFieldPtrForValue(fn, val, globals)
}

func rodataUniqueHandleGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataUniqueHandleInfo, bool) {
	return mir.RodataUniqueHandleGlobalForValue(fn, val, globals)
}

func rodataStructPtrScalarFieldForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (constant.Value, bool) {
	return mir.RodataStructPtrScalarFieldForValue(fn, val, globals)
}

func rodataSliceGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataSliceInfo, bool) {
	return mir.RodataSliceGlobalForValue(fn, val, globals)
}

func rodataStringMapForLookupIR(fn *FunctionIR, lookup *InstructionIR, globals *globalLayout) (*GlobalIR, rodataStringMapInfo, bool) {
	return mir.RodataStringMapForLookup(fn, lookup, globals)
}

func rodataSliceElementFieldNonZeroIR(fn *FunctionIR, val *ValueIR, globals *globalLayout, sizes types.Sizes) bool {
	return mir.RodataSliceElementFieldNonZero(fn, val, globals, sizes)
}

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
			return ok && kind.kind == ebpf.Array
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
		Build:                    loaderBuildHooks(),
		Global:                   globalPlanHooks(),
		Logger:                   compiler.log(PhaseMIR),
		MaxFunctions:             maxFunctions,
		PlanBoundedRecursion:     planBoundedRecursiveCallsIR,
		SupportedProgramArraySig: supportedProgramArraySignature,
		IsProgramArrayType:       isProgramArrayType,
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

func sentinelErrorCodeObject(object *types.Var, ruraqPackagePath string) (uint64, bool) {
	return loader.SentinelErrorCodeObject(object, ruraqPackagePath)
}

func referencedPackageGlobalsIR(module *ModuleIR) map[*GlobalIR]bool {
	return loader.ReferencedPackageGlobalsIR(module)
}

func modifiedPackageGlobalsIR(functions []*FunctionIR) map[*GlobalIR]bool {
	return loader.ModifiedPackageGlobalsIR(functions)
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
func isPointerType(typ types.Type) bool { return mir.IsPointerType(typ) }
func packageInputs(dir string, patterns []string) ([]string, map[string][]byte, []string, string, error) {
	return loader.PackageInputs(dir, patterns)
}
func globalOrParameterRootIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool) (*GlobalIR, ValueID, bool) {
	return loader.GlobalOrParameterRootIR(function, id, visiting)
}
func supportedStaticInterfaceConcreteValue(typ types.Type) bool {
	return mir.SupportedInterfaceConcreteValue(typ)
}

func planFunctionValueParametersIR(module *ModuleIR) (map[*ValueIR]FunctionParameterPlanIR, error) {
	return loader.PlanFunctionValueParametersIR(module)
}

func callbackPlanningReachableFunctions(module *ModuleIR) map[*FunctionIR]bool {
	return loader.CallbackPlanningReachableFunctions(module)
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

func AnalyzerSSARequirements() []*analysis.Analyzer { return loader.AnalyzerSSARequirements() }

func buildAnalyzerModuleIR(pass *analysis.Pass, entry *types.Func, sources sourcePackageMap, packagePath string) (*ModuleIR, error) {
	return loader.BuildAnalyzerModuleIR(pass, entry, sources, packagePath, loaderBuildHooks())
}

func analyzerSourcePackages(pass *analysis.Pass) sourcePackageMap {
	return loader.AnalyzerSourcePackages(pass)
}

func rangeFuncIteratorStopsOnFalseIR(plan FunctionParameterPlanIR) bool {
	return mir.RangeFuncIteratorStopsOnFalse(plan)
}

func planSourceLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	return check.PlanSourceLoop(loop, info, functionBody)
}

func constantInteger(expression ast.Expr, info *types.Info) (*big.Int, bool) {
	return check.ConstantInteger(expression, info)
}

func rangeFuncProtocolPanicProvenIR(panicInstruction *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	return check.RangeFuncProtocolPanicProvenIR(panicInstruction, plans)
}

func isRangeFuncProtocolPanicArgumentIR(value *ValueIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	return check.IsRangeFuncProtocolPanicArgumentIR(value, plans)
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
	switch kind.name {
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
			op, ok := syncAtomicOperationObject(obj)
			if !ok {
				return false, false, false
			}
			return op != atomicStore, op != atomicLoad, true
		},
		MapEffect: effectMapOperationIR,
		KernelCallEffect: func(callee *mir.ExternalFunc, packagePath string) (writesPacket, ok bool) {
			desc, registered := effectKernelCallIR(callee, packagePath)
			return desc.Effects.writePacket, registered
		},
		IsKnownExternalPure: func(function *mir.ExternalFunc) bool {
			if _, supported := resolveMathRandV2OperationIR(function); supported {
				return true
			}
			if _, supported := resolveFloatBitsOperation(function.Object); supported {
				return true
			}
			if _, supported := resolveByteAlgLeafIR(function); supported {
				return true
			}
			return false
		},
	}
}

func ComputeEffectSummaries(module *ModuleIR) (map[*FunctionIR]EffectSummary, error) {
	return check.ComputeEffectSummaries(module, checkEffectHooks())
}

func equalEffectSummary(left, right EffectSummary) bool {
	return check.EqualEffectSummary(left, right)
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
	case "Bytes", "String", "Packet", "PacketLen", "AdjustHead", "AdjustTail", "Redirect", "SetAddrPort", "SetOptVal", "SetRetVal",
		"ReportCongestion", "BypassCap",
		"CurrentCPU", "CurrentComm", "Task", "Registers", "Family", "Protocol", "SocketType",
		"LocalPort", "RemotePort", "Operation", "SyscallNumber", "SyscallResult", "FieldExists", "SetIPv4Flow",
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

func pointerDoesNotEscapeIR(module *ModuleIR, function *FunctionIR, allocation *InstructionIR) bool {
	return check.PointerDoesNotEscapeIR(module, function, allocation)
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
			name: plan.MapName, kind: ebpf.PerCPUArray,
			sizes: source.TypesSizes, keyType: types.Typ[types.Uint32], valueType: valueType,
			keySize: 4, valueSize: plan.ValueSize, maxEntries: 1, compilerManaged: true,
		}
		specs[plan.MapName] = &ebpf.MapSpec{
			Name: plan.MapName, Type: ebpf.PerCPUArray,
			KeySize: 4, ValueSize: uint32(plan.ValueSize), MaxEntries: 1,
		}
	}
	return nil
}

func functionPlanOwnership(plan FunctionPlan) *objectOwnershipFunctionPlan {
	if plan.Ownership == nil {
		return nil
	}
	v, _ := plan.Ownership.(*objectOwnershipFunctionPlan)
	return v
}

func functionPlanArena(plan FunctionPlan) *arenaFunctionPlan {
	if plan.Arena == nil {
		return nil
	}
	v, _ := plan.Arena.(*arenaFunctionPlan)
	return v
}

func PlanModuleResources(module *ModuleIR, programType ebpf.ProgramType, channels *channelCompilation, async *asyncCompilation, maps map[string]*ebpf.MapSpec, goMaps ...*goMapCompilation) (*resourcePlan, error) {
	var input check.ResourcePlanInput
	if len(goMaps) != 0 && goMaps[0] != nil {
		input.GoMapStackBytes = make(map[*mir.Func]uint64, len(goMaps[0].stackBytesIR))
		for fn, size := range goMaps[0].stackBytesIR {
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
		input.AsyncWorkItemSlots = len(async.sites) * asyncWorkItemCount
		input.AsyncHasSites = len(async.sites) != 0
		for _, site := range async.sites {
			input.AsyncMaxCapture = max(input.AsyncMaxCapture, site.valueSize)
		}
		input.AsyncFailureFuncs = async.failureFunctionsIR
	}
	if channels != nil {
		localBytes := make(map[*FunctionIR]uint64)
		for _, local := range channels.byLocalIR {
			if local == nil || local.irFunction == nil {
				input.LocalChannels = append(input.LocalChannels, check.LocalChannelInput{MissingFunc: true})
				continue
			}
			bytes := uint64(localChannelSlotsOffset) + uint64(local.capacity)*uint64(local.elementSize)
			localBytes[local.irFunction] += bytes
			var makePos token.Pos
			if local.irMake != nil {
				makePos = local.irMake.Position
			}
			input.LocalChannels = append(input.LocalChannels, check.LocalChannelInput{
				Function: local.irFunction,
				Bytes:    bytes,
				Dynamic:  local.dynamic,
				Minimum:  int(local.minimum),
				Capacity: int(local.capacity),
				MakePos:  makePos,
			})
		}
		for receive, resolution := range channels.rangeReceivesIR {
			if receive == nil || resolution.local == nil || receive.Block == nil || receive.Block.Function == nil {
				input.ChannelRanges = append(input.ChannelRanges, check.ChannelRangeInput{MissingFunc: true})
				continue
			}
			input.ChannelRanges = append(input.ChannelRanges, check.ChannelRangeInput{
				Function: receive.Block.Function,
				Position: receive.Position,
				Capacity: int(resolution.local.capacity),
			})
		}
		input.HasGlobalChannels = len(channels.byGlobal) != 0
		type plannedSelect struct {
			instruction *InstructionIR
			selection   channelSelect
		}
		selects := make([]plannedSelect, 0, len(channels.selectsIR))
		for instruction, selection := range channels.selectsIR {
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
					CommunicationCases: len(planned.selection.cases),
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
	deferBytes, err := repeatedDeferStorageBytesIR(analysis.deferLoopPlansIR)
	if err != nil {
		return WrapError(fmt.Sprintf("ruraq: %s", qualifiedFunctionIR(function)), err)
	}
	proofs := functionAnalysisProofsIR(function, analysis, channels)
	return plan.RecordFunctionAnalysis(function, deferBytes, proofs)
}

func checkResolveCallHooks() check.ResolveCallHooks {
	return check.ResolveCallHooks{
		ClassifyExternal: func(external *mir.ExternalFunc, ruraqPackagePath string) (mir.CallResolution, bool) {
			if isCompilerIntrinsic(external, ruraqPackagePath) {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractCompilerIntrinsic}, true
			}
			if _, ok := resolveSemanticOperationIR(external); ok {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractSemanticOp}, true
			}
			if _, ok := resolveMathRandV2OperationIR(external); ok {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractMathRandV2}, true
			}
			if _, ok := resolveTimeStdlibOperationIR(external); ok {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractTimeStdlib}, true
			}
			if _, ok := resolveTaskIdentityCallIR(external); ok {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractTaskIdentity}, true
			}
			if isSlogAttrConstructorIR(external) {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractSlog}, true
			}
			if _, ok := resolveSlogOperationIR(external); ok {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractSlog}, true
			}
			if isUnsafeFunctionIR(external) {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractUnsafe}, true
			}
			if isMathFloatBitsFunction(external.Object) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractMathFloatBits}, true
			}
			if isBoolToUint8Intrinsic(external.Object) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractBoolToUint8}, true
			}
			if isFIPSIndicatorIntrinsic(external) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractFIPSIndicator}, true
			}
			if isWriteString(external) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractWriteString}, true
			}
			if _, ok := resolveByteAlgLeafIR(external); ok {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractByteAlgLeaf}, true
			}
			if isErrorsIsFunctionIR(external) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractErrorsIs}, true
			}
			if fnvWidthIR(external) != 0 {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractFNV}, true
			}
			if _, ok := resolveNetipOperationIR(external); ok {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractNetip}, true
			}
			if isRuntimeCallersIR(external) {
				return callResolution{Kind: callResolveMandatoryBoundary, Contract: exactContractRuntimeCallers}, true
			}
			if isNetUDPAddrFromAddrPortIR(external) {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractNetUDPAddr}, true
			}
			if _, supported := resolveRuntimeLeafOpIR(external); supported {
				return callResolution{Kind: callResolveNecessarySpecialization, Contract: exactContractCompilerIntrinsic}, true
			}
			if isUnixPtraceRegsPCIR(external) {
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
			r := analysis.rangeBeforeIR(call, arg)
			return r.min, r.max, r.min != nil && r.max != nil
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
			OmittedRangeInstrs: analysis.omittedRangeInstrsIR,
			IsDynamicPhiSlice: func(inst *mir.Inst) bool {
				_, ok := analysis.dynamicPhiSlicesIR[inst]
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

func closedWorldTypeIDIR(module *ModuleIR, typ types.Type) (uint64, bool) {
	return check.ClosedWorldTypeIDIR(module, typ)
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

func rebuildCFGAndDomIR(fn *FunctionIR) { check.RebuildCFGAndDomIR(fn) }

func rebuildValueUsersIR(fn *FunctionIR) { check.RebuildValueUsersIR(fn) }

func isLocalAllocStructTypeIR(typ types.Type) bool {
	return check.IsLocalAllocStructTypeIR(typ, isMemoryType)
}

func affineUpperBoundIR(fn *FunctionIR, id ValueID, seen map[ValueID]bool) (int64, bool) {
	return check.AffineUpperBoundIR(fn, id, seen, checkEscapeHooks())
}

func containsProof(proofs []ProofWitness, candidate ProofWitness) bool {
	return check.ContainsProof(proofs, candidate)
}

func newEffectSummary() EffectSummary { return check.NewEffectSummary() }

func newEscapeSummary() EscapeSummary { return check.NewEscapeSummary() }

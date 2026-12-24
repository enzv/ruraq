// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"encoding/binary"
	"go/token"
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
	irMemoryOwner      = mir.IRMemoryOwner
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
func appendUniqueMemoryProof(module *ModuleIR, candidate ProofWitness) {
	mir.AppendUniqueMemoryProof(module, candidate)
}
func memoryRegionOwnerValue(region MemoryRegion) *ValueIR   { return mir.MemoryRegionOwnerValue(region) }
func memoryRegionOwnerName(region MemoryRegion) string      { return mir.MemoryRegionOwnerName(region) }
func memoryRangeWitnessReason(r MemoryAccessRange) string   { return mir.MemoryRangeWitnessReason(r) }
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
func planSubprogramABIWithFunctionParameterIR(fn *FunctionIR, sizes types.Sizes, asyncFailure bool, fp map[*ValueIR]FunctionParameterPlanIR, ri map[*ValueIR]types.Type) (CallLayout, error) {
	return mir.PlanSubprogramABI(fn, sizes, asyncFailure, fp, ri)
}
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

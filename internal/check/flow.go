// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math"
	"math/big"
	"math/bits"
	"path/filepath"
	"sort"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
)

// Package-internal aliases to diag, isa, obj, and mir so analysis files
// migrated from package internal can reference IR and proof types directly.
type (
	diagnosticError = diag.Error
	Phase           = diag.Phase

	callConvention       = isa.CallConvention
	VerifierPointerClass = isa.VerifierPointerClass

	kernelProjection = obj.KernelProjection

	SourcePackage    = mir.SourcePackage
	sourcePackage    = mir.SourcePackage
	sourcePackageMap = map[*types.Package]*mir.SourcePackage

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
	ProofRule               = mir.ProofKind
	ProofWitness            = mir.ProofWitness
	MemoryAccessMode        = mir.MemoryAccessMode
	mapDirectiveBinding     = mir.MapDirectiveBinding
	EffectSummary           = mir.EffectSummary
	EscapeSink              = mir.EscapeSink
	EscapeFact              = mir.EscapeFact
	EscapeSummary           = mir.EscapeSummary
	RegionKind              = mir.RegionKind
	MemoryLifetimeKind      = mir.MemoryLifetimeKind
	MemoryLifetime          = mir.MemoryLifetime
	MemoryRegion            = mir.MemoryRegion
	MemoryRef               = mir.MemoryRef
	MemoryAccessRange       = mir.MemoryAccessRange
	MemoryAccess            = mir.MemoryAccess
	ABIKind                 = mir.ABIKind
	CallLayout              = mir.CallLayout

	globalLayout             = mir.GlobalLayout
	rodataSliceInfo          = mir.RodataSliceInfo
	rodataStructPtrInfo      = mir.RodataStructPtrInfo
	rodataStringEntry        = mir.RodataStringEntry
	rodataStringSliceInfo    = mir.RodataStringSliceInfo
	rodataStructPtrFieldInfo = mir.RodataStructPtrFieldInfo
	rodataMemFieldInfo       = mir.RodataMemFieldInfo
	rodataStructValInfo      = mir.RodataStructValInfo
	rodataUniqueHandleInfo   = mir.RodataUniqueHandleInfo
	rodataStringMapInfo      = mir.RodataStringMapInfo
	RodataEmbedFSInfo        = mir.RodataEmbedFSInfo
	RodataErrorSentinelInfo  = mir.RodataErrorSentinelInfo

	FunctionAnalysis       = functionAnalysis
	FlowStateIR            = flowStateIR
	DynamicSliceProofIR    = dynamicSliceProofIR
	PointerFactIR          = pointerFactIR
	PersistentResourcePlan = persistentResourcePlan
	kernelFieldAccess      = any
)

const (
	PhaseLoad    = diag.Load
	PhaseAnalyze = diag.Analyze

	regionNull    = mir.MemNull
	regionPacket  = mir.MemPacket
	regionRodata  = mir.MemRodata
	regionScratch = mir.MemScratch

	callResolveUnavailableExternal = mir.CallResolveUnavailableExternal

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
	exactContractEnvTelemetry      = mir.ExactContractEnvTelemetry
	exactContractWriteString       = mir.ExactContractWriteString
	exactContractByteAlgLeaf       = mir.ExactContractByteAlgLeaf
	exactContractErrorsIs          = mir.ExactContractErrorsIs
	exactContractFNV               = mir.ExactContractFNV
	exactContractNetip             = mir.ExactContractNetip
	exactContractRuntimeCallers    = mir.ExactContractRuntimeCallers
	exactContractNetUDPAddr        = mir.ExactContractNetUDPAddr
	exactContractPtraceRegsPC      = mir.ExactContractPtraceRegsPC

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

	VerifierScalar           = isa.VerifierScalar
	VerifierStackPointer     = isa.VerifierStackPointer
	VerifierMapValuePointer  = isa.VerifierMapValuePointer
	VerifierContextPointer   = isa.VerifierContextPointer
	VerifierUnknownPointer   = isa.VerifierUnknownPointer
	VerifierPacketPointer    = isa.VerifierPacketPointer
	VerifierPacketEndPointer = isa.VerifierPacketEndPointer
	VerifierBTFPointer       = isa.VerifierBTFPointer
	VerifierArenaPointer     = isa.VerifierArenaPointer

	maxStackBytes           = 512
	maxFunctions            = MaxFunctions
	maxCallDepth            = MaxCallDepth
	reentrancyPerInvocation = ReentrancyPerInvocation
	reentrancySharedState   = ReentrancySharedState
)

var (
	currentBPF                 = isa.Current
	taskProjection             = obj.TaskProjection
	registersProjection        = obj.RegistersProjection
	kernelFileProjection       = obj.KernelFileProjection
	binaryParametersProjection = obj.BinaryParametersProjection
)

func FormatError(format string, args ...any) error  { return diag.Errorf(format, args...) }
func WrapError(operation string, cause error) error { return diag.Wrap(operation, cause) }
func DiagnosticCode(err error) string               { return diag.CodeString(err) }

func qualifiedFunctionIR(fn *FunctionIR) string { return fn.QualifiedName() }
func isPointerType(typ types.Type) bool         { return mir.IsPointerType(typ) }
func isInterfaceType(typ types.Type) bool       { return mir.IsInterfaceType(typ) }
func isIOReaderAtType(typ types.Type) bool      { return mir.IsIOReaderAtType(typ) }
func firstIRArg(inst *InstructionIR) ValueID {
	if inst == nil || len(inst.Args) == 0 {
		return NoValue
	}
	return inst.Args[0]
}
func globalIRFromValue(fn *FunctionIR, id ValueID, seen map[ValueID]bool) *GlobalIR {
	return mir.GlobalFromValue(fn, id, seen)
}
func constantInt64IR(fn *FunctionIR, id ValueID) (int64, bool) { return mir.ConstantInt64(fn, id) }
func isUnsafeSliceDataCallIR(c *CallCommonIR) bool             { return mir.IsUnsafeSliceDataCall(c) }
func isUnsafePointerConversionIR(s, d types.Type) bool         { return mir.IsUnsafePointerConversion(s, d) }
func isBTFStructPointerNamed(typ btf.Type, name string) bool {
	return mir.IsBTFStructPointerNamed(typ, name)
}
func isBoundMethodThunkIR(fn *FunctionIR) bool { return mir.IsBoundMethodThunk(fn) }
func validateSubprogramSignatureWithFunctionParameters(c callConvention, sig *types.Signature, fp map[int]bool) error {
	return mir.ValidateSubprogramSignature(c, sig, fp)
}
func supportedStackPointerParameter(typ types.Type) bool {
	return mir.SupportedStackPointerParameter(typ)
}
func supportedSliceParameterType(typ types.Type) bool { return mir.SupportedSliceParameterType(typ) }
func signatureArgumentRegisterCount(sig *types.Signature) int {
	return mir.SignatureArgumentRegisterCount(sig)
}
func signatureArgumentType(sig *types.Signature, idx int) types.Type {
	return mir.SignatureArgumentType(sig, idx)
}
func isHostLayoutMarkerType(typ types.Type) bool { return mir.IsHostLayoutMarkerType(typ) }
func isZeroSizedMarkerField(t types.Type, s types.Sizes) bool {
	return mir.IsZeroSizedMarkerField(t, s)
}
func typeSizeof(typ types.Type, sizes types.Sizes) int64 { return mir.TypeSizeof(typ, sizes) }
func validateHostLayoutBoundary(typ types.Type) error    { return mir.ValidateHostLayoutBoundary(typ) }
func supportedStaticInterfaceConcreteValue(typ types.Type) bool {
	return mir.SupportedInterfaceConcreteValue(typ)
}
func containsIdenticalType(typesSeen []types.Type, typ types.Type) bool {
	return mir.ContainsIdenticalType(typesSeen, typ)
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
func isKernelTypeMarker(typ types.Type, packagePath string) bool {
	return obj.IsKernelTypeMarker(typ, packagePath)
}
func kernelProjectionFromGoType(typ types.Type, packagePath string, sizes types.Sizes) (*kernelProjection, error) {
	return obj.KernelProjectionFromGoType(typ, packagePath, sizes)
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
func moduleOwnership(m *ModuleIR) *dynamicObjectCompilation {
	if m == nil || m.Ownership == nil {
		return nil
	}
	v, _ := m.Ownership.(*dynamicObjectCompilation)
	return v
}
func rangeFuncProtocolPanicProvenIR(panicInstruction *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	return RangeFuncProtocolPanicProvenIR(panicInstruction, plans)
}
func isRangeFuncProtocolPanicArgumentIR(value *ValueIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	return IsRangeFuncProtocolPanicArgumentIR(value, plans)
}
func pointerDoesNotEscapeIR(module *ModuleIR, function *FunctionIR, allocation *InstructionIR) bool {
	return PointerDoesNotEscapeIR(module, function, allocation)
}
func sameHydratedType(a, b types.Type, seen map[[2]types.Type]bool) bool {
	return mir.SameHydratedType(a, b, seen)
}
func canWriteProvenance(p mir.MemProvenance, width int64) bool {
	return mir.CanWriteProvenance(p, width)
}
func canReadProvenance(p mir.MemProvenance, width int64) bool {
	return mir.CanReadProvenance(p, width)
}
func preservesMemoryRepresentation(s, d types.Type) bool {
	return mir.PreservesMemoryRepresentation(s, d)
}
func supportedInterfaceConcreteValue(typ types.Type) bool {
	return mir.SupportedInterfaceConcreteValue(typ)
}
func Diagnostics() []diag.Spec { return diag.Specs() }
func equalEffectSummary(left, right EffectSummary) bool {
	return EqualEffectSummary(left, right)
}

func alignTo(value, alignment int) int { return (value + alignment - 1) / alignment * alignment }

func isBool(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && (basic.Kind() == types.Bool || basic.Kind() == types.UntypedBool)
}

func isInteger(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	switch basic.Kind() {
	case types.Int, types.Uint, types.Uintptr, types.Int8, types.Uint8,
		types.Int16, types.Uint16, types.Int32, types.Uint32, types.Int64, types.Uint64:
		return true
	default:
		return false
	}
}

func isFloat(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && (basic.Kind() == types.Float32 || basic.Kind() == types.Float64 || basic.Kind() == types.UntypedFloat)
}

func isScalar(typ types.Type) bool { return isBool(typ) || isInteger(typ) || isFloat(typ) }

func isComplex(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && basic.Info()&types.IsComplex != 0
}

func complexComponentWidth(typ types.Type) int {
	if !isComplex(typ) {
		return 0
	}
	if basic, ok := types.Unalias(typ).Underlying().(*types.Basic); ok && basic.Kind() == types.Complex64 {
		return 32
	}
	return 64
}

func scalarWidth(typ types.Type) int {
	if typ == nil {
		return 64
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return 64
	}
	switch basic.Kind() {
	case types.Int8, types.Uint8:
		return 8
	case types.Int16, types.Uint16:
		return 16
	case types.Int32, types.Uint32, types.Bool, types.Float32:
		return 32
	default:
		return 64
	}
}

func isSigned(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && (basic.Kind() == types.Int || basic.Kind() == types.Int8 || basic.Kind() == types.Int16 || basic.Kind() == types.Int32 || basic.Kind() == types.Int64)
}

func isComparison(operator token.Token) bool {
	switch operator {
	case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
		return true
	default:
		return false
	}
}

func isStringType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && (basic.Kind() == types.String || basic.Kind() == types.UntypedString)
}

func isSliceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, ok := types.Unalias(typ).Underlying().(*types.Slice)
	return ok
}

func isByteSliceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	slice, ok := types.Unalias(typ).Underlying().(*types.Slice)
	return ok && isByteType(slice.Elem())
}

func isUnsafePointerType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && basic.Kind() == types.UnsafePointer
}

func structFields(structure *types.Struct) []*types.Var {
	if structure == nil {
		return nil
	}
	fields := make([]*types.Var, structure.NumFields())
	for index := 0; index < structure.NumFields(); index++ {
		fields[index] = structure.Field(index)
	}
	return fields
}

func isMemoryType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	if isScalar(typ) || isComplex(typ) || isErrorType(typ) || isNetipType(typ) {
		return true
	}
	switch typ := types.Unalias(typ).Underlying().(type) {
	case *types.Array:
		if typ.Len() == 0 {
			return true
		}
		return isMemoryType(typ.Elem())
	case *types.Struct:
		for index := 0; index < typ.NumFields(); index++ {
			if !isMemoryType(typ.Field(index).Type()) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func isScratchpadSliceElementType(typ types.Type) bool {
	return isMemoryType(typ) || isStringType(typ) || isByteSliceType(typ)
}

func isAggregateType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	if isNetipType(typ) {
		return true
	}
	switch underlying := types.Unalias(typ).Underlying().(type) {
	case *types.Array, *types.Struct:
		return isMemoryType(typ)
	case *types.Basic:
		return underlying.Info()&types.IsComplex != 0
	default:
		return false
	}
}

func isTimeTimeType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "time" && named.Obj().Name() == "Time"
}

func isTimeDurationType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "time" && named.Obj().Name() == "Duration"
}

func isSyscallErrnoType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "syscall" && named.Obj().Name() == "Errno"
}

func isNetipAddrType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net/netip" && named.Obj().Name() == "Addr"
}

func isNetipAddrPortType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net/netip" && named.Obj().Name() == "AddrPort"
}

func isNetipPrefixType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net/netip" && named.Obj().Name() == "Prefix"
}

func isNetipType(typ types.Type) bool {
	return isNetipAddrType(typ) || isNetipAddrPortType(typ) || isNetipPrefixType(typ)
}

func isAggregateWithUniqueHandle(typ types.Type) bool {
	if typ == nil {
		return false
	}
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Array:
		elem := u.Elem()
		return isMemoryType(elem) || isUniqueHandleWordType(elem) || isAggregateWithUniqueHandle(elem)
	case *types.Struct:
		hasHandle := false
		for i := 0; i < u.NumFields(); i++ {
			ft := u.Field(i).Type()
			if isUniqueHandleWordType(ft) || isAggregateWithUniqueHandle(ft) {
				hasHandle = true
				continue
			}
			if !isMemoryType(ft) {
				return false
			}
		}
		return hasHandle
	default:
		return false
	}
}

func isRURAQType(typ types.Type, packagePath, name string) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == name
}

func isContextType(typ types.Type, packagePath, name string) bool {
	if typ == nil {
		return false
	}
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	marker, ok := types.Unalias(pointer.Elem()).(*types.Named)
	return ok && marker.Obj() != nil && marker.Obj().Name() == name &&
		marker.Obj().Pkg() != nil && marker.Obj().Pkg().Path() == packagePath
}

func isContextPointerType(typ types.Type, packagePath string) bool {
	if typ == nil {
		return false
	}
	pointer, ok := typ.Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	marker, ok := types.Unalias(pointer.Elem()).(*types.Named)
	return ok && namedContextType(marker, packagePath) && marker.Obj().Pkg().Path() == packagePath
}

func isNamedPointerType(typ types.Type, packagePath, name string) bool {
	if typ == nil {
		return false
	}
	ptr, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == name
}

func isOpaqueNonAllocatableType(typ types.Type, packagePath string) (string, bool) {
	if typ == nil {
		return "", false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return "", false
	}
	if named.Obj().Pkg().Path() == "net" && named.Obj().Name() == "UDPConn" {
		return "net.UDPConn", true
	}
	if named.Obj().Pkg().Path() == "golang.org/x/sys/unix" && named.Obj().Name() == "RawSockaddr" {
		return "unix.RawSockaddr", true
	}
	if named.Obj().Pkg().Path() != packagePath {
		return "", false
	}
	switch named.Obj().Name() {
	case "Socket", "BinaryParameters":
		return named.Obj().Name(), true
	default:
		return "", false
	}
}

func isKernelFilePointerType(typ types.Type, packagePath string) bool {
	return isNamedPointerType(typ, packagePath, "BinaryParameters") || isNamedPointerType(typ, packagePath, "kernelFile")
}

func isKernelSocketPointerType(typ types.Type, packagePath string) bool {
	if typ == nil {
		return false
	}
	if packagePath != "" && isNamedPointerType(typ, packagePath, "kernelSocket") {
		return true
	}
	ptr, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net" && (named.Obj().Name() == "UDPConn" || named.Obj().Name() == "conn")
}

func objectCalleeFromExternal(function *ExternalFunc) objectCallee {
	if function == nil {
		return objectCallee{}
	}
	originName := function.Name
	if function.Origin != nil {
		originName = function.Origin.Name
	}
	return objectCallee{
		PkgPath:    function.PkgPath,
		Name:       function.Name,
		OriginName: originName,
		Signature:  function.Signature,
		Object:     function.Object,
		TypeArgs:   function.TypeArgs,
	}
}

func mapIndexAddressIR(function *FunctionIR, id ValueID) *InstructionIR {
	seen := make(map[ValueID]bool)
	for id != NoValue && !seen[id] {
		seen[id] = true
		value := function.Value(id)
		if value == nil || value.Def == nil {
			return nil
		}
		instruction := value.Def
		switch instruction.Operation {
		case IROpIndexAddr:
			return instruction
		case IROpChangeType, IROpConvert, IROpMultiConvert, IROpUnOp:
			if len(instruction.Args) == 0 {
				return nil
			}
			id = instruction.Args[0]
		default:
			return nil
		}
	}
	return nil
}

func instructionDominatedByIR(definition, instruction *InstructionIR) bool {
	if definition == nil || instruction == nil || definition.Block == nil || instruction.Block == nil ||
		definition.Block.Function != instruction.Block.Function {
		return false
	}
	if definition.Block == instruction.Block {
		for _, candidate := range definition.Block.Instructions {
			if candidate == definition {
				return true
			}
			if candidate == instruction {
				return false
			}
		}
		return false
	}
	return definition.Block.Dominates(instruction.Block)
}

func blockHasCycleIR(block *BlockIR, blocks []*BlockIR) bool {
	if block == nil {
		return false
	}
	for _, successor := range block.Successors {
		if basicBlockReachableIR(successor, block, blocks) {
			return true
		}
	}
	return false
}

func basicBlockReachableIR(start, target *BlockIR, blocks []*BlockIR) bool {
	if start == nil || target == nil {
		return false
	}
	allowed := make(map[*BlockIR]bool, len(blocks))
	for _, block := range blocks {
		allowed[block] = true
	}
	if !allowed[start] || !allowed[target] {
		return false
	}
	visited := make(map[*BlockIR]bool)
	queue := []*BlockIR{start}
	for len(queue) != 0 {
		current := queue[0]
		queue = queue[1:]
		if current == target {
			return true
		}
		if visited[current] {
			continue
		}
		visited[current] = true
		for _, successor := range current.Successors {
			if allowed[successor] && !visited[successor] {
				queue = append(queue, successor)
			}
		}
	}
	return false
}

func isUniqueHandleWordType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "unique" && named.Obj().Name() == "Handle"
}

const (
	minRodataTableBytes = 16

	verdictDrop     int64 = 0
	verdictPass     int64 = 1
	verdictNext     int64 = 2
	verdictTx       int64 = 3
	verdictRedirect int64 = 4
	verdictAborted  int64 = 5

	atomicAdd = "Add"
)

// StaticSliceLayout describes a statically bounded slice backing layout.
type StaticSliceLayout = mir.StaticSliceLayout

type StaticAppendLayout = mir.StaticAppendLayout

type LocalSliceMemoryLayout = mir.LocalSliceMemoryLayout

type PacketView = mir.PacketView

type PacketGuard = mir.PacketGuard

type ExplicitPanicRecoveryPlan = mir.ExplicitPanicRecoveryPlan

type RepeatedDeferPlan = mir.RepeatedDeferPlan

type KernelOperation = mir.KernelOperation

type KernelResourceContract = mir.KernelResourceContract

type KernelOperationContract = mir.KernelOperationContract

type ContractView = mir.ContractView

type programContract = ContractView

// EntryParamProofInput carries the entry-parameter metadata needed by
// EntryParameterProofsIR.
type EntryParamProofInput struct {
	SourceIndex   int
	Typ           types.Type
	Projection    *kernelProjection
	IsVariadic    bool
	VariadicCount int
	KernelPointer string
	Reference     btf.Type
	Nullable      bool
}

// GoMapView abstracts invocation-local Go map compilation state for semantic checks.
type GoMapView interface {
	HasInstance(inst *InstructionIR) bool
	IsNilLookup(inst *InstructionIR) bool
	Persistent() *PersistentResourcePlan
	SupportsCall(inst *InstructionIR) bool
}

type goMapCompilation = GoMapView

// Contract and stdlib enum constants matching mir.
const (
	ContractCgroupBind4      = mir.ContractCgroupBind4
	ContractCgroupBind6      = mir.ContractCgroupBind6
	ContractCgroupConnect4   = mir.ContractCgroupConnect4
	ContractCgroupConnect6   = mir.ContractCgroupConnect6
	ContractCgroupSendMsg4   = mir.ContractCgroupSendMsg4
	ContractCgroupSendMsg6   = mir.ContractCgroupSendMsg6
	ContractCgroupRecvMsg4   = mir.ContractCgroupRecvMsg4
	ContractCgroupRecvMsg6   = mir.ContractCgroupRecvMsg6
	ContractCgroupGetSockOpt = mir.ContractCgroupGetSockOpt
)

const (
	contractCgroupBind4      = ContractCgroupBind4
	contractCgroupBind6      = ContractCgroupBind6
	contractCgroupConnect4   = ContractCgroupConnect4
	contractCgroupConnect6   = ContractCgroupConnect6
	contractCgroupSendMsg4   = ContractCgroupSendMsg4
	contractCgroupSendMsg6   = ContractCgroupSendMsg6
	contractCgroupRecvMsg4   = ContractCgroupRecvMsg4
	contractCgroupRecvMsg6   = ContractCgroupRecvMsg6
	contractCgroupGetSockOpt = ContractCgroupGetSockOpt
)

const (
	ContextSKB       = mir.ContextSKB
	ContextNetfilter = mir.ContextNetfilter
)

const (
	contextSKB       = ContextSKB
	contextNetfilter = ContextNetfilter
)

const (
	ReturnAny             = mir.ReturnAny
	ReturnSocketFilter    = mir.ReturnSocketFilter
	ReturnCgroupAllowDeny = mir.ReturnCgroupAllowDeny
	ReturnCgroupEgress    = mir.ReturnCgroupEgress
	ReturnCgroupBind      = mir.ReturnCgroupBind
	ReturnStreamParser    = mir.ReturnStreamParser
	ReturnSocketVerdict   = mir.ReturnSocketVerdict
	ReturnFlowDissector   = mir.ReturnFlowDissector
	ReturnLSMMac          = mir.ReturnLSMMac
	ReturnLSMCgroup       = mir.ReturnLSMCgroup
	ReturnFmodret         = mir.ReturnFmodret
)

const (
	returnAny             = ReturnAny
	returnSocketFilter    = ReturnSocketFilter
	returnCgroupAllowDeny = ReturnCgroupAllowDeny
	returnCgroupEgress    = ReturnCgroupEgress
	returnCgroupBind      = ReturnCgroupBind
	returnStreamParser    = ReturnStreamParser
	returnSocketVerdict   = ReturnSocketVerdict
	returnFlowDissector   = ReturnFlowDissector
	returnLSMMac          = ReturnLSMMac
	returnLSMCgroup       = ReturnLSMCgroup
	returnFmodret         = ReturnFmodret
)

const (
	ExternalABITrampoline = mir.ExternalABITrampoline
	TargetFreplace        = mir.TargetFreplace
)

const (
	externalABITrampoline = ExternalABITrampoline
	targetFreplace        = TargetFreplace
)

const (
	NetipOpAddrFrom4 = iota + 1
	NetipOpAddrPortFrom
	NetipOpAddrUnmap
	NetipOpAddrBitLen
	NetipOpAddrPrefix
	NetipOpAddrPortAddr
	NetipOpParse
	NetipOpPrefixFrom
)

const (
	netipOpAddrFrom4    = NetipOpAddrFrom4
	netipOpAddrPortFrom = NetipOpAddrPortFrom
	netipOpAddrUnmap    = NetipOpAddrUnmap
	netipOpAddrBitLen   = NetipOpAddrBitLen
	netipOpAddrPrefix   = NetipOpAddrPrefix
	netipOpAddrPortAddr = NetipOpAddrPortAddr
	netipOpParse        = NetipOpParse
	netipOpPrefixFrom   = NetipOpPrefixFrom
)

const (
	TimeStdlibNow = iota + 1
	TimeStdlibSince
	TimeStdlibSub
	TimeStdlibAdd
	TimeStdlibBefore
	TimeStdlibAfter
	TimeStdlibEqual
	TimeStdlibNanoseconds
	TimeStdlibMicroseconds
	TimeStdlibMilliseconds
)

const (
	timeStdlibNow          = TimeStdlibNow
	timeStdlibSince        = TimeStdlibSince
	timeStdlibSub          = TimeStdlibSub
	timeStdlibAdd          = TimeStdlibAdd
	timeStdlibBefore       = TimeStdlibBefore
	timeStdlibAfter        = TimeStdlibAfter
	timeStdlibEqual        = TimeStdlibEqual
	timeStdlibNanoseconds  = TimeStdlibNanoseconds
	timeStdlibMicroseconds = TimeStdlibMicroseconds
	timeStdlibMilliseconds = TimeStdlibMilliseconds
)

// Host provides callbacks into root package internal for passes that have not
// yet been migrated out of package internal (memory, strings, unwind, stdlib,
// intrinsics, atomic, compile).
type Host struct {
	// Loader / global helpers
	WithCallPathIR                func(callPath []*FunctionIR, packageSources sourcePackageMap, sourcePackagePath string, err error) error
	GlobalOrParameterRootIR       func(function *FunctionIR, id ValueID, visiting map[ValueID]bool) (*GlobalIR, ValueID, bool)
	ReferencedPackageGlobalsIR    func(module *ModuleIR) map[*GlobalIR]bool
	IsReadOnlyStringMapGlobalType func(typ types.Type) bool
	RodataStringMapModifiedIR     func(functions []*FunctionIR, target *GlobalIR) bool
	FindSyncOnceDoTargetsIR       func(functions []*FunctionIR, used map[*GlobalIR]bool) map[*GlobalIR]*FunctionIR
	IsLocalAllocStructTypeIR      func(typ types.Type) bool

	// Memory & slice analysis
	StaticSliceLayoutOfIR        func(function *FunctionIR, value *ValueIR, visiting map[ValueID]bool) (StaticSliceLayout, bool)
	StaticAppendLayoutForLowerIR func(function *FunctionIR, call *InstructionIR) (StaticAppendLayout, bool)
	StaticSequenceLengthIR       func(function *FunctionIR, value *ValueIR, builtin string) (int64, bool)
	LocalSliceMemoryLayoutOfIR   func(value *ValueIR, analysis *FunctionAnalysis, sizes types.Sizes) (LocalSliceMemoryLayout, bool)
	CopySliceLayoutOfIR          func(value *ValueIR, analysis *FunctionAnalysis, sizes types.Sizes) (LocalSliceMemoryLayout, bool)
	CopySliceLayoutsOfIR         func(call *InstructionIR, analysis *FunctionAnalysis) (LocalSliceMemoryLayout, LocalSliceMemoryLayout, bool)
	DynamicSliceProofForValueIR  func(value *ValueIR, analysis *FunctionAnalysis) (DynamicSliceProofIR, bool)
	DynamicMakeSliceProofIR      func(value *ValueIR, analysis *FunctionAnalysis) (DynamicSliceProofIR, bool)
	EnsureDynamicSliceBoundsIR   func(instruction *InstructionIR, analysis *FunctionAnalysis) (DynamicSliceProofIR, bool)
	MergeDynamicSlicePhiProofIR  func(value *ValueIR, analysis *FunctionAnalysis, visiting map[ValueID]bool) (DynamicSliceProofIR, bool)
	MakeSliceCapacityBoundIR     func(fn *FunctionIR, id ValueID, analysis *FunctionAnalysis, state FlowStateIR, seen map[ValueID]bool) (int64, bool)
	RefreshSliceIndexProofsIR    func(value *ValueIR, proof DynamicSliceProofIR, analysis *FunctionAnalysis)
	ObservedSliceLengthAtIR      func(function *FunctionIR, slice ValueID, at *InstructionIR) *ValueIR
	LocalStackPointerFactIR      func(value *ValueIR, at *InstructionIR, analysis *FunctionAnalysis, visiting map[ValueID]bool) (PointerFactIR, bool)
	ProvenanceForValueIR         func(value *ValueIR, at *InstructionIR, analysis *FunctionAnalysis) mir.MemProvenance
	SliceFeedsStringConversionIR func(value *ValueIR) bool
	SpecializePacketParametersIR func(functions []*FunctionIR, analyses map[*FunctionIR]*FunctionAnalysis, path string) (bool, error)
	PlanPacketsIR                func(analysis *FunctionAnalysis, function *FunctionIR, contract ContractView, isEntry bool, fset *token.FileSet) error
	PacketViewForIR              func(analysis *FunctionAnalysis, id ValueID) (PacketView, bool)
	PacketInstructionIR          func(analysis *FunctionAnalysis, instruction *InstructionIR) bool
	PlanKernelFieldAccessIR      func(address *InstructionIR, projection *kernelProjection, packagePath string) (any, error)
	XDPFragmentReadAtCallIR      func(function *FunctionIR, call *InstructionIR) bool
	IsCommMethodCallIR           func(call *CallCommonIR, packagePath string) bool

	// Unsafe validation
	IsUnsafeFunctionIR             func(function *ExternalFunc) bool
	IsUnsafeNoEscapeFunctionIR     func(function *ExternalFunc) bool
	IsUnsafeSliceFunctionIR        func(function *ExternalFunc) bool
	IsUnsafeSliceDataFunctionIR    func(function *ExternalFunc) bool
	IsUnsafeStringFunctionIR       func(function *ExternalFunc) bool
	IsUnsafeStringDataFunctionIR   func(function *ExternalFunc) bool
	IsUnsafeSizeAlignOffsetCallIR  func(call *CallCommonIR) (string, bool)
	EvalUnsafeSizeAlignOffsetIR    func(call *InstructionIR, sizes types.Sizes) (int64, bool)
	ValidateUnsafeAddCallIR        func(call *InstructionIR, analysis *FunctionAnalysis) (int64, error)
	ValidateUnsafeSliceCallIR      func(call *InstructionIR, analysis *FunctionAnalysis) error
	ValidateUnsafeSliceDataCallIR  func(call *InstructionIR, analysis *FunctionAnalysis) error
	ValidateUnsafeStringCallIR     func(call *InstructionIR, analysis *FunctionAnalysis) error
	ValidateUnsafeStringDataCallIR func(call *InstructionIR, analysis *FunctionAnalysis) error

	// Strings & byte slice analysis
	BoundedStringLengthIR         func(value *ValueIR, analysis *FunctionAnalysis, seen map[*ValueIR]bool) (int64, bool)
	BoundedStringValueIR          func(value *ValueIR, analysis *FunctionAnalysis) bool
	BoundedSliceLengthIR          func(value *ValueIR, analysis *FunctionAnalysis, seen map[*ValueIR]bool) (int64, bool)
	BoundedByteSliceLengthIR      func(value *ValueIR, analysis *FunctionAnalysis, seen map[*ValueIR]bool) (int64, bool)
	ByteSliceBackingIsProven      func(value *ValueIR, analysis *FunctionAnalysis) bool
	ExactStringLength             func(value *ValueIR) (int64, bool)
	StringSliceBoundsWithAnalysis func(slice *InstructionIR, analysis *FunctionAnalysis) bool
	IsSelfShrinkingSubsequenceIR  func(val, targetPhi *ValueIR, seen map[*ValueIR]bool) bool
	IsCommCallIR                  func(callee *FunctionIR, external *ExternalFunc, analysis *FunctionAnalysis) bool

	// Unwind / defer / recover
	PlanExplicitPanicRecoveryIR            func(function *FunctionIR, blocks []*BlockIR) (ExplicitPanicRecoveryPlan, bool)
	PlanClosedChannelSendRecoveryIR        func(function *FunctionIR, blocks []*BlockIR, send *InstructionIR) (ExplicitPanicRecoveryPlan, bool)
	PlanRepeatedDefersIR                   func(function *FunctionIR, info *types.Info, blocks []*BlockIR, sizes types.Sizes, packagePath string) map[*InstructionIR]RepeatedDeferPlan
	DeferredCallsForAnalysisIR             func(function *FunctionIR, analysis *FunctionAnalysis) ([]*InstructionIR, bool)
	DeferredCallsForBlocksIR               func(function *FunctionIR, blocks []*BlockIR) ([]*InstructionIR, bool)
	IsRecoverBuiltinCallIR                 func(call *InstructionIR) bool
	RecoverAlwaysReturnsNilIR              func(call *InstructionIR, functions map[*FunctionIR]struct{}) bool
	RecoverTypeAssertAlwaysFailsIR         func(assertion *InstructionIR, functions map[*FunctionIR]struct{}) bool
	RecoverNilComparisonIR                 func(operation *InstructionIR, functions map[*FunctionIR]struct{}) (bool, bool)
	RecoverResultUsesSupportedOperationsIR func(call *InstructionIR, functions map[*FunctionIR]struct{}) bool
	RecoverCallHasExplicitPanicPlanIR      func(call *InstructionIR, functions map[*FunctionIR]struct{}) bool

	// Atomic
	AtomicCallObject          func(call *CallCommonIR) *types.Func
	SyncAtomicOperationObject func(object *types.Func) (string, bool)
	PlanAtomicCallIR          func(call *InstructionIR, analysis *FunctionAnalysis) error

	// Stdlib & float
	ResolveSlogOperationIR           func(function *ExternalFunc) (any, bool)
	IsSlogAttrConstructorIR          func(function *ExternalFunc) bool
	PlanSlogCallIR                   func(instruction *InstructionIR, operation any, analysis *FunctionAnalysis) error
	SlogConstantStringIR             func(value *ValueIR) (string, bool)
	ResolveNetipOperationIR          func(function *ExternalFunc) (int, bool)
	ValidateNetipCall                func(call *InstructionIR) error
	ParseNetipConstantIR             func(instruction *InstructionIR) (any, error)
	ResolveTimeStdlibOperationIR     func(function *ExternalFunc) (int, bool)
	ResolveMathRandV2OperationIR     func(function *ExternalFunc) (name string, bounded bool, ok bool)
	ResolveRuntimeLeafOpIR           func(ext *ExternalFunc) bool
	ResolveStringSequenceOperationIR func(function *ExternalFunc) bool
	ValidateStringSequenceCallIR     func(call *InstructionIR, analysis *FunctionAnalysis) error
	ValidateByteAlgLeafCallIR        func(instruction *InstructionIR, analysis *FunctionAnalysis) error
	ValidateFloatBitsCall            func(callee types.Object, arguments []types.Type, result types.Type) error
	ValidateHasher                   func(ctor *InstructionIR, a *FunctionAnalysis) error
	FNVWidthIR                       func(fn *ExternalFunc) int
	FNVReceiver                      func(call *InstructionIR) *InstructionIR
	SentinelErrorCodeIR              func(global *GlobalIR, ruraqPackagePath string) (uint64, bool)
	IsWriteStringIR                  func(fn *ExternalFunc) bool
	IsSequenceIndexCallIR            func(call *CallCommonIR) bool
	IsByteIndexSearchCallIR          func(call *CallCommonIR) bool

	// Intrinsics & contracts
	IsCompilerIntrinsic            func(function *ExternalFunc, packagePath string) bool
	IsXDPContextRedirect           func(function *ExternalFunc, packagePath string) bool
	IsSKContextRedirect            func(function *ExternalFunc, packagePath string) bool
	KernelOperationForExternal     func(function *ExternalFunc, packagePath string) (KernelOperation, bool)
	ResolveKernelResourceType      func(typ types.Type, packagePath string) (KernelResourceContract, bool)
	LookupKernelResourceContract   func(goTypeName string) (KernelResourceContract, bool)
	LookupKernelOperationContract  func(symbol string) (KernelOperationContract, bool)
	ValidateKfuncExecutionContract func(op KernelOperationContract, prog ContractView, entryName string) error
	EffectKernelCallKnownIR        func(function *ExternalFunc, packagePath string) bool
	ResolveTaskIdentityCallIR      func(function *ExternalFunc) (string, bool)
	TaskIdentityAdmittedInContract func(contract ContractView) bool
	ProgramContracts               func() []ContractView
	ContractContextRead            func(contract ContractView, ext *ExternalFunc, packagePath string) bool
	CollectPackageMapDirectives    func(pkg *SourcePackage, ruraqPackagePath string) (map[*types.Var]mapDirectiveBinding, error)
}

var host Host

// RegisterHost registers the root package internal callbacks used by check passes.
func RegisterHost(h Host) { host = h }

func withCallPathIR(callPath []*FunctionIR, packageSources sourcePackageMap, sourcePackagePath string, err error) error {
	return host.WithCallPathIR(callPath, packageSources, sourcePackagePath, err)
}
func globalOrParameterRootIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool) (*GlobalIR, ValueID, bool) {
	return host.GlobalOrParameterRootIR(function, id, visiting)
}
func referencedPackageGlobalsIR(module *ModuleIR) map[*GlobalIR]bool {
	return host.ReferencedPackageGlobalsIR(module)
}
func isReadOnlyStringMapGlobalType(typ types.Type) bool {
	return host.IsReadOnlyStringMapGlobalType(typ)
}
func rodataStringMapModifiedIR(functions []*FunctionIR, target *GlobalIR) bool {
	return host.RodataStringMapModifiedIR(functions, target)
}
func findSyncOnceDoTargetsIR(functions []*FunctionIR, used map[*GlobalIR]bool) map[*GlobalIR]*FunctionIR {
	return host.FindSyncOnceDoTargetsIR(functions, used)
}
func isLocalAllocStructTypeIR(typ types.Type) bool { return host.IsLocalAllocStructTypeIR(typ) }

func staticSliceLayoutOfIR(function *FunctionIR, value *ValueIR, visiting map[ValueID]bool) (StaticSliceLayout, bool) {
	return host.StaticSliceLayoutOfIR(function, value, visiting)
}
func staticAppendLayoutForLowerIR(function *FunctionIR, call *InstructionIR) (StaticAppendLayout, bool) {
	return host.StaticAppendLayoutForLowerIR(function, call)
}
func staticSequenceLengthIR(function *FunctionIR, value *ValueIR, builtin string) (int64, bool) {
	return host.StaticSequenceLengthIR(function, value, builtin)
}
func localSliceMemoryLayoutOfIR(value *ValueIR, analysis *functionAnalysis, sizes types.Sizes) (LocalSliceMemoryLayout, bool) {
	return host.LocalSliceMemoryLayoutOfIR(value, analysis, sizes)
}
func copySliceLayoutOfIR(value *ValueIR, analysis *functionAnalysis, sizes types.Sizes) (LocalSliceMemoryLayout, bool) {
	return host.CopySliceLayoutOfIR(value, analysis, sizes)
}
func copySliceLayoutsOfIR(call *InstructionIR, analysis *functionAnalysis) (LocalSliceMemoryLayout, LocalSliceMemoryLayout, bool) {
	return host.CopySliceLayoutsOfIR(call, analysis)
}
func dynamicSliceProofForValueIR(value *ValueIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	return host.DynamicSliceProofForValueIR(value, analysis)
}
func dynamicMakeSliceProofIR(value *ValueIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	return host.DynamicMakeSliceProofIR(value, analysis)
}
func ensureDynamicSliceBoundsIR(instruction *InstructionIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	return host.EnsureDynamicSliceBoundsIR(instruction, analysis)
}
func mergeDynamicSlicePhiProofIR(value *ValueIR, analysis *functionAnalysis, visiting map[ValueID]bool) (dynamicSliceProofIR, bool) {
	return host.MergeDynamicSlicePhiProofIR(value, analysis, visiting)
}
func makeSliceCapacityBoundIR(fn *FunctionIR, id ValueID, analysis *functionAnalysis, state flowStateIR, seen map[ValueID]bool) (int64, bool) {
	return host.MakeSliceCapacityBoundIR(fn, id, analysis, state, seen)
}
func refreshSliceIndexProofsIR(value *ValueIR, proof dynamicSliceProofIR, analysis *functionAnalysis) {
	host.RefreshSliceIndexProofsIR(value, proof, analysis)
}
func observedSliceLengthAtIR(function *FunctionIR, slice ValueID, at *InstructionIR) *ValueIR {
	return host.ObservedSliceLengthAtIR(function, slice, at)
}
func localStackPointerFactIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool) (pointerFactIR, bool) {
	return host.LocalStackPointerFactIR(value, at, analysis, visiting)
}
func provenanceForValueIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis) mir.MemProvenance {
	return host.ProvenanceForValueIR(value, at, analysis)
}
func sliceFeedsStringConversionIR(value *ValueIR) bool {
	return host.SliceFeedsStringConversionIR(value)
}
func specializePacketParametersIR(functions []*FunctionIR, analyses map[*FunctionIR]*functionAnalysis, path string) (bool, error) {
	return host.SpecializePacketParametersIR(functions, analyses, path)
}
func planPacketsIR(analysis *functionAnalysis, function *FunctionIR, contract ContractView, isEntry bool, fset *token.FileSet) error {
	return host.PlanPacketsIR(analysis, function, contract, isEntry, fset)
}
func packetViewForIR(analysis *functionAnalysis, id ValueID) (PacketView, bool) {
	return host.PacketViewForIR(analysis, id)
}
func packetInstructionIR(analysis *functionAnalysis, instruction *InstructionIR) bool {
	return host.PacketInstructionIR(analysis, instruction)
}
func planKernelFieldAccessIR(address *InstructionIR, projection *kernelProjection, packagePath string) (any, error) {
	return host.PlanKernelFieldAccessIR(address, projection, packagePath)
}
func xdpFragmentReadAtCallIR(function *FunctionIR, call *InstructionIR) bool {
	return host.XDPFragmentReadAtCallIR(function, call)
}
func isCommMethodCallIR(call *CallCommonIR, packagePath string) bool {
	return host.IsCommMethodCallIR(call, packagePath)
}

func isUnsafeFunctionIR(function *ExternalFunc) bool { return host.IsUnsafeFunctionIR(function) }
func isUnsafeNoEscapeFunctionIR(function *ExternalFunc) bool {
	return host.IsUnsafeNoEscapeFunctionIR(function)
}
func isUnsafeSliceFunctionIR(function *ExternalFunc) bool {
	return host.IsUnsafeSliceFunctionIR(function)
}
func isUnsafeSliceDataFunctionIR(function *ExternalFunc) bool {
	return host.IsUnsafeSliceDataFunctionIR(function)
}
func isUnsafeStringFunctionIR(function *ExternalFunc) bool {
	return host.IsUnsafeStringFunctionIR(function)
}
func isUnsafeStringDataFunctionIR(function *ExternalFunc) bool {
	return host.IsUnsafeStringDataFunctionIR(function)
}
func isUnsafeSizeAlignOffsetCallIR(call *CallCommonIR) (string, bool) {
	return host.IsUnsafeSizeAlignOffsetCallIR(call)
}
func evalUnsafeSizeAlignOffsetIR(call *InstructionIR, sizes types.Sizes) (int64, bool) {
	return host.EvalUnsafeSizeAlignOffsetIR(call, sizes)
}
func validateUnsafeAddCallIR(call *InstructionIR, analysis *functionAnalysis) (int64, error) {
	return host.ValidateUnsafeAddCallIR(call, analysis)
}
func validateUnsafeSliceCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return host.ValidateUnsafeSliceCallIR(call, analysis)
}
func validateUnsafeSliceDataCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return host.ValidateUnsafeSliceDataCallIR(call, analysis)
}
func validateUnsafeStringCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return host.ValidateUnsafeStringCallIR(call, analysis)
}
func validateUnsafeStringDataCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return host.ValidateUnsafeStringDataCallIR(call, analysis)
}

func boundedStringLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return host.BoundedStringLengthIR(value, analysis, seen)
}
func boundedStringValueIR(value *ValueIR, analysis *functionAnalysis) bool {
	return host.BoundedStringValueIR(value, analysis)
}
func boundedSliceLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return host.BoundedSliceLengthIR(value, analysis, seen)
}
func boundedByteSliceLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return host.BoundedByteSliceLengthIR(value, analysis, seen)
}
func byteSliceBackingIsProven(value *ValueIR, analysis *functionAnalysis) bool {
	return host.ByteSliceBackingIsProven(value, analysis)
}
func exactStringLength(value *ValueIR) (int64, bool) { return host.ExactStringLength(value) }
func stringSliceBoundsWithAnalysis(slice *InstructionIR, analysis *functionAnalysis) bool {
	return host.StringSliceBoundsWithAnalysis(slice, analysis)
}
func isSelfShrinkingSubsequenceIR(val, targetPhi *ValueIR, seen map[*ValueIR]bool) bool {
	return host.IsSelfShrinkingSubsequenceIR(val, targetPhi, seen)
}
func isCommCallIR(callee *FunctionIR, external *ExternalFunc, analysis *functionAnalysis) bool {
	return host.IsCommCallIR(callee, external, analysis)
}

func planExplicitPanicRecoveryIR(function *FunctionIR, blocks []*BlockIR) (ExplicitPanicRecoveryPlan, bool) {
	return host.PlanExplicitPanicRecoveryIR(function, blocks)
}
func planClosedChannelSendRecoveryIR(function *FunctionIR, blocks []*BlockIR, send *InstructionIR) (ExplicitPanicRecoveryPlan, bool) {
	return host.PlanClosedChannelSendRecoveryIR(function, blocks, send)
}
func planRepeatedDefersIR(function *FunctionIR, info *types.Info, blocks []*BlockIR, sizes types.Sizes, packagePath string) map[*InstructionIR]RepeatedDeferPlan {
	return host.PlanRepeatedDefersIR(function, info, blocks, sizes, packagePath)
}
func deferredCallsForAnalysisIR(function *FunctionIR, analysis *functionAnalysis) ([]*InstructionIR, bool) {
	return host.DeferredCallsForAnalysisIR(function, analysis)
}
func deferredCallsForBlocksIR(function *FunctionIR, blocks []*BlockIR) ([]*InstructionIR, bool) {
	return host.DeferredCallsForBlocksIR(function, blocks)
}
func isRecoverBuiltinCallIR(call *InstructionIR) bool { return host.IsRecoverBuiltinCallIR(call) }
func recoverAlwaysReturnsNilIR(call *InstructionIR, functions map[*FunctionIR]struct{}) bool {
	return host.RecoverAlwaysReturnsNilIR(call, functions)
}
func recoverTypeAssertAlwaysFailsIR(assertion *InstructionIR, functions map[*FunctionIR]struct{}) bool {
	return host.RecoverTypeAssertAlwaysFailsIR(assertion, functions)
}
func recoverNilComparisonIR(operation *InstructionIR, functions map[*FunctionIR]struct{}) (bool, bool) {
	return host.RecoverNilComparisonIR(operation, functions)
}
func recoverResultUsesSupportedOperationsIR(call *InstructionIR, functions map[*FunctionIR]struct{}) bool {
	return host.RecoverResultUsesSupportedOperationsIR(call, functions)
}
func recoverCallHasExplicitPanicPlanIR(call *InstructionIR, functions map[*FunctionIR]struct{}) bool {
	return host.RecoverCallHasExplicitPanicPlanIR(call, functions)
}

func atomicCallObject(call *CallCommonIR) *types.Func { return host.AtomicCallObject(call) }
func syncAtomicOperationObject(object *types.Func) (string, bool) {
	return host.SyncAtomicOperationObject(object)
}
func planAtomicCallIR(call *InstructionIR, analysis *functionAnalysis) (struct{}, error) {
	return struct{}{}, host.PlanAtomicCallIR(call, analysis)
}

func resolveSlogOperationIR(function *ExternalFunc) (any, bool) {
	return host.ResolveSlogOperationIR(function)
}
func isSlogAttrConstructorIR(function *ExternalFunc) bool {
	return host.IsSlogAttrConstructorIR(function)
}
func planSlogCallIR(instruction *InstructionIR, operation any, analysis *functionAnalysis) (struct{}, error) {
	return struct{}{}, host.PlanSlogCallIR(instruction, operation, analysis)
}
func resolveNetipOperationIR(function *ExternalFunc) (int, bool) {
	return host.ResolveNetipOperationIR(function)
}
func resolveNetipOperation(function *ExternalFunc) (int, bool) {
	return host.ResolveNetipOperationIR(function)
}
func validateNetipCall(call *InstructionIR) error { return host.ValidateNetipCall(call) }
func parseNetipConstantIR(instruction *InstructionIR) (any, error) {
	return host.ParseNetipConstantIR(instruction)
}
func resolveTimeStdlibOperationIR(function *ExternalFunc) (int, bool) {
	return host.ResolveTimeStdlibOperationIR(function)
}
func resolveMathRandV2OperationIR(function *ExternalFunc) (struct {
	name    string
	bounded bool
}, bool) {
	name, bounded, ok := host.ResolveMathRandV2OperationIR(function)
	return struct {
		name    string
		bounded bool
	}{name: name, bounded: bounded}, ok
}
func resolveRuntimeLeafOpIR(ext *ExternalFunc) (bool, bool) {
	ok := host.ResolveRuntimeLeafOpIR(ext)
	return ok, ok
}
func resolveStringSequenceOperationIR(function *ExternalFunc) (bool, bool) {
	ok := host.ResolveStringSequenceOperationIR(function)
	return ok, ok
}
func validateStringSequenceCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return host.ValidateStringSequenceCallIR(call, analysis)
}
func validateByteAlgLeafCallIR(instruction *InstructionIR, analysis *functionAnalysis) error {
	return host.ValidateByteAlgLeafCallIR(instruction, analysis)
}
func validateFloatBitsCall(callee types.Object, arguments []types.Type, result types.Type) error {
	return host.ValidateFloatBitsCall(callee, arguments, result)
}
func validateHasher(ctor *InstructionIR, a *functionAnalysis) error {
	return host.ValidateHasher(ctor, a)
}
func fnvWidthIR(fn *ExternalFunc) int                { return host.FNVWidthIR(fn) }
func fnvReceiver(call *InstructionIR) *InstructionIR { return host.FNVReceiver(call) }
func sentinelErrorCodeIR(global *GlobalIR, ruraqPackagePath string) (uint64, bool) {
	return host.SentinelErrorCodeIR(global, ruraqPackagePath)
}
func isWriteStringIR(fn *ExternalFunc) bool           { return host.IsWriteStringIR(fn) }
func isSequenceIndexCallIR(call *CallCommonIR) bool   { return host.IsSequenceIndexCallIR(call) }
func isByteIndexSearchCallIR(call *CallCommonIR) bool { return host.IsByteIndexSearchCallIR(call) }

func isCompilerIntrinsic(function *ExternalFunc, packagePath string) bool {
	return host.IsCompilerIntrinsic(function, packagePath)
}
func isXDPContextRedirect(function *ExternalFunc, packagePath string) bool {
	return host.IsXDPContextRedirect(function, packagePath)
}
func isSKContextRedirect(function *ExternalFunc, packagePath string) bool {
	return host.IsSKContextRedirect(function, packagePath)
}
func kernelOperationForExternal(function *ExternalFunc, packagePath string) (KernelOperation, bool) {
	return host.KernelOperationForExternal(function, packagePath)
}
func resolveKernelResourceType(typ types.Type, packagePath string) (KernelResourceContract, bool) {
	return host.ResolveKernelResourceType(typ, packagePath)
}
func lookupKernelResourceContract(goTypeName string) (KernelResourceContract, bool) {
	return host.LookupKernelResourceContract(goTypeName)
}
func lookupKernelOperationContract(symbol string) (KernelOperationContract, bool) {
	return host.LookupKernelOperationContract(symbol)
}
func validateKfuncExecutionContract(op KernelOperationContract, prog ContractView, entryName string) error {
	return host.ValidateKfuncExecutionContract(op, prog, entryName)
}
func effectKernelCallIR(function *ExternalFunc, packagePath string) (struct{}, bool) {
	return struct{}{}, host.EffectKernelCallKnownIR(function, packagePath)
}
func resolveTaskIdentityCallIR(function *ExternalFunc) (struct{ name string }, bool) {
	name, ok := host.ResolveTaskIdentityCallIR(function)
	return struct{ name string }{name: name}, ok
}
func taskIdentityAdmittedInContract(contract ContractView) bool {
	return host.TaskIdentityAdmittedInContract(contract)
}
func programContracts() []ContractView { return host.ProgramContracts() }
func collectPackageMapDirectives(pkg *SourcePackage, ruraqPackagePath string) (map[*types.Var]mapDirectiveBinding, error) {
	return host.CollectPackageMapDirectives(pkg, ruraqPackagePath)
}

func functionSetIR(module *ModuleIR) map[*FunctionIR]struct{} {
	result := make(map[*FunctionIR]struct{})
	if module == nil {
		return result
	}
	for _, function := range module.Functions {
		if function != nil {
			result[function] = struct{}{}
		}
	}
	return result
}

func validateNativeIntegerWidthsIR(function *FunctionIR, sizes types.Sizes) error {
	if sizes == nil {
		return FormatError("source type sizes are unavailable")
	}
	if sizes.Sizeof(types.Typ[types.Int]) == 8 && sizes.Sizeof(types.Typ[types.Uint]) == 8 && sizes.Sizeof(types.Typ[types.Uintptr]) == 8 {
		return nil
	}
	if function == nil {
		return FormatError("ruraq: native integer validation requires a function")
	}
	if typeContainsNativeInt(function.Signature, make(map[types.Type]bool)) {
		return FormatError("int, uint, and uintptr require a 64-bit source ABI")
	}
	for _, value := range function.Values {
		if value != nil && typeContainsNativeInt(value.Type, make(map[types.Type]bool)) {
			return FormatError("int, uint, and uintptr require a 64-bit source ABI")
		}
	}
	return nil
}

func typeAssertExtractsIR(assertion *InstructionIR) (valueResult, okResult ValueID) {
	if assertion == nil || assertion.Block == nil || assertion.Block.Function == nil || assertion.ID == NoValue {
		return NoValue, NoValue
	}
	value := assertion.Block.Function.Value(assertion.ID)
	if value == nil {
		return NoValue, NoValue
	}
	for _, user := range value.Users {
		if user == nil || user.Operation != IROpExtract {
			continue
		}
		switch user.FieldIdx {
		case 0:
			valueResult = user.ID
		case 1:
			okResult = user.ID
		}
	}
	return valueResult, okResult
}

type staticTypeAssertPlanIR = mir.StaticTypeAssertPlanIR

type staticInterfaceAltsResult struct {
	alts []*InstructionIR
	ok   bool
}

func staticInterfaceAlternativesIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool) ([]*InstructionIR, bool) {
	if function == nil || id == NoValue {
		return nil, false
	}
	if visiting == nil {
		visiting = make(map[ValueID]bool)
	}
	return staticInterfaceAlternativesMemoIR(function, id, visiting, make(map[ValueID]staticInterfaceAltsResult))
}

func staticInterfaceAlternativesMemoIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool, memo map[ValueID]staticInterfaceAltsResult) ([]*InstructionIR, bool) {
	if function == nil || id == NoValue {
		return nil, false
	}
	if cached, ok := memo[id]; ok {
		return cached.alts, cached.ok
	}
	if visiting[id] {
		return nil, false
	}
	value := function.Value(id)
	if value == nil || value.Kind != ValInstr || value.Def == nil {
		memo[id] = staticInterfaceAltsResult{}
		return nil, false
	}
	switch instruction := value.Def; instruction.Operation {
	case IROpMakeInterface:
		if len(instruction.Args) != 1 {
			memo[id] = staticInterfaceAltsResult{}
			return nil, false
		}
		concrete := function.Value(instruction.Args[0])
		if concrete == nil || !supportedStaticInterfaceConcreteValue(concrete.Type) {
			memo[id] = staticInterfaceAltsResult{}
			return nil, false
		}
		alts := []*InstructionIR{instruction}
		memo[id] = staticInterfaceAltsResult{alts: alts, ok: true}
		return alts, true
	case IROpPhi:
		if _, ok := types.Unalias(value.Type).Underlying().(*types.Interface); !ok || len(instruction.PhiEdges) == 0 {
			memo[id] = staticInterfaceAltsResult{}
			return nil, false
		}
		visiting[id] = true
		var alternatives []*InstructionIR
		ok := true
		for _, edge := range instruction.PhiEdges {
			edgeAlternatives, edgeOK := staticInterfaceAlternativesMemoIR(function, edge.Value, visiting, memo)
			if !edgeOK {
				ok = false
				break
			}
			alternatives = append(alternatives, edgeAlternatives...)
		}
		delete(visiting, id)
		if !ok || len(alternatives) == 0 {
			memo[id] = staticInterfaceAltsResult{}
			return nil, false
		}
		memo[id] = staticInterfaceAltsResult{alts: alternatives, ok: true}
		return alternatives, true
	default:
		memo[id] = staticInterfaceAltsResult{}
		return nil, false
	}
}

func staticInterfacePhiNeedsTagIR(function *FunctionIR, phi *InstructionIR) bool {
	if function == nil || phi == nil || phi.Operation != IROpPhi || len(phi.PhiEdges) < 2 {
		return false
	}
	for _, edge := range phi.PhiEdges {
		value := function.Value(edge.Value)
		if value == nil || value.Kind != ValInstr || value.Def == nil || value.Def.Operation != IROpMakeInterface {
			return false
		}
	}
	alternatives, ok := staticInterfaceAlternativesIR(function, phi.ID, make(map[ValueID]bool))
	if !ok {
		return false
	}
	typesSeen := make([]types.Type, 0, len(alternatives))
	for _, alternative := range alternatives {
		concrete := function.Value(alternative.Args[0])
		if concrete == nil || !isScalar(concrete.Type) {
			return false
		}
		if !containsIdenticalType(typesSeen, concrete.Type) {
			typesSeen = append(typesSeen, concrete.Type)
		}
	}
	return len(typesSeen) > 1
}

func planStaticTypeAssertIR(assertion *InstructionIR) (*staticTypeAssertPlanIR, bool) {
	if assertion == nil || assertion.Operation != IROpTypeAssert || assertion.Block == nil ||
		assertion.Block.Function == nil || len(assertion.Args) != 1 || assertion.Asserted == nil || !isScalar(assertion.Asserted) {
		return nil, false
	}
	function := assertion.Block.Function
	source := function.Value(assertion.Args[0])
	if source == nil {
		return nil, false
	}
	alternatives, ok := staticInterfaceAlternativesIR(function, source.ID, make(map[ValueID]bool))
	if !ok || len(alternatives) == 0 {
		return nil, false
	}
	plan := &staticTypeAssertPlanIR{AssertedType: assertion.Asserted}
	if source.Kind == ValInstr && source.Def != nil && staticInterfacePhiNeedsTagIR(function, source.Def) {
		plan.TagPhi = source.Def
	}
	for _, alternative := range alternatives {
		if len(alternative.Args) != 1 {
			return nil, false
		}
		concrete := function.Value(alternative.Args[0])
		if concrete == nil || !isScalar(concrete.Type) {
			return nil, false
		}
		if containsIdenticalType(plan.Concrete, concrete.Type) {
			continue
		}
		plan.Concrete = append(plan.Concrete, concrete.Type)
		plan.Matches = append(plan.Matches, types.Identical(types.Unalias(concrete.Type), types.Unalias(assertion.Asserted)))
	}
	return plan, len(plan.Concrete) != 0
}

// result: it overrides a heap classification only when every closure binding
// that retains the allocation is proven to be a direct synchronous callback.
func callbackClosureAllocationCanStayOnStackIR(allocation *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	if allocation == nil || allocation.Operation != IROpAlloc || allocation.ID == NoValue || allocation.Block == nil ||
		allocation.Block.Function == nil || len(plans) == 0 {
		return false
	}
	value := allocation.Block.Function.Value(allocation.ID)
	if value == nil || len(value.Users) == 0 {
		return false
	}
	found := false
	return callbackClosureValueCanStayOnStackIR(value, plans, make(map[ValueID]bool), make(map[ValueID]bool), &found) && found
}

func callbackClosureValueCanStayOnStackIR(value *ValueIR, plans map[*ValueIR]FunctionParameterPlanIR, visiting, memo map[ValueID]bool, found *bool) bool {
	if value == nil || value.Function == nil || value.ID == NoValue {
		return false
	}
	if cached, ok := memo[value.ID]; ok {
		return cached
	}
	if visiting[value.ID] {
		return true
	}
	if len(value.Users) == 0 {
		memo[value.ID] = false
		return false
	}
	visiting[value.ID] = true
	res := computeCallbackClosureValueCanStayOnStackIR(value, plans, visiting, memo, found)
	delete(visiting, value.ID)
	memo[value.ID] = res
	return res
}

func computeCallbackClosureValueCanStayOnStackIR(value *ValueIR, plans map[*ValueIR]FunctionParameterPlanIR, visiting, memo map[ValueID]bool, found *bool) bool {
	for _, user := range value.Users {
		if user == nil || user.Block == nil || user.Block.Function != value.Function {
			return false
		}
		function := user.Block.Function
		switch user.Operation {
		case IROpUnOp:
			if user.Token != token.MUL || len(user.Args) != 1 || user.Args[0] != value.ID {
				return false
			}
		case IROpStore:
			if len(user.Args) != 2 || user.Args[0] != value.ID {
				return false
			}
			stored := function.Value(user.Args[1])
			if stored == nil || !isScalar(stored.Type) {
				return false
			}
		case IROpMakeClosure:
			captured := false
			for _, binding := range user.Args[1:] {
				if binding == value.ID {
					captured = true
					break
				}
			}
			if !captured || !callbackClosureDoesNotEscapeIR(user, plans) {
				return false
			}
			*found = true
		case IROpPhi:
			if _, ok := types.Unalias(user.Type).Underlying().(*types.Pointer); !ok || len(user.PhiEdges) == 0 {
				return false
			}
			for _, edge := range user.PhiEdges {
				edgeValue := function.Value(edge.Value)
				if edgeValue == nil || !types.Identical(types.Unalias(edgeValue.Type), types.Unalias(user.Type)) ||
					!callbackClosureValueCanStayOnStackIR(edgeValue, plans, visiting, memo, found) {
					return false
				}
			}
			if !callbackClosureValueCanStayOnStackIR(function.Value(user.ID), plans, visiting, memo, found) {
				return false
			}
		case IROpChangeType:
			if len(user.Args) != 1 || user.Args[0] != value.ID ||
				!types.Identical(types.Unalias(user.Type), types.Unalias(value.Type)) ||
				!callbackClosureValueCanStayOnStackIR(function.Value(user.ID), plans, visiting, memo, found) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func callbackClosureDoesNotEscapeIR(closure *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	if closure == nil || closure.Operation != IROpMakeClosure || closure.ID == NoValue || closure.Block == nil ||
		closure.Block.Function == nil || len(closure.Args) == 0 {
		return false
	}
	function := closure.Block.Function
	functionValue := function.Value(closure.Args[0])
	if functionValue == nil || functionValue.Kind != ValFunc || functionValue.Callee == nil {
		return false
	}
	found := false
	for _, user := range function.Value(closure.ID).Users {
		if user == nil || user.Operation != IROpCall || user.Call == nil {
			return false
		}
		matched := false
		for _, plan := range plans {
			if plan.Target != functionValue.Callee || plan.Index >= len(user.Call.Args) || user.Call.Args[plan.Index] != closure.ID {
				continue
			}
			for _, site := range plan.Calls {
				if site == user {
					matched = true
					break
				}
			}
			if matched {
				break
			}
		}
		if !matched {
			return false
		}
		found = true
	}
	return found
}

// object intrinsic. The call remains an invoke so ownership and lowering use
// its original receiver and arguments.
func bindDynamicObjectInterfaceExternalCalls(module *ModuleIR) {
	if module == nil {
		return
	}
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
					!instruction.Call.IsInvoke || instruction.Call.StaticCallee != nil ||
					len(instruction.Call.StaticTargets) != 0 || len(instruction.Call.ExternalTargets) != 1 {
					continue
				}
				external := instruction.Call.ExternalTargets[0]
				if isDynamicObjectIntrinsicIR(objectCalleeFromExternal(external), module.SourcePackagePath) {
					instruction.Call.StaticExt = external
				}
			}
		}
	}
}

// bindXDPFragmentReadAtExternalCalls records a frontend-validated fragment
// ReadAt as a statically known external intrinsic. This prevents the escape
// pass from treating its destination slice as an unknown interface escape;
// lowerCall emits the verified packet-read operation directly at the call.
func bindXDPFragmentReadAtExternalCalls(module *ModuleIR) {
	if module == nil {
		return
	}
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if !xdpFragmentReadAtCallIR(function, instruction) || instruction.Call.StaticCallee != nil || len(instruction.Call.ExternalTargets) != 1 {
					continue
				}
				external := instruction.Call.ExternalTargets[0]
				if !isXDPFragmentReadAtExternal(external, module.SourcePackagePath) {
					continue
				}
				instruction.Call.StaticCallee = &FunctionIR{
					Name: external.Name, RelName: external.RelName, PkgPath: external.PkgPath,
					Signature: external.Signature, Object: external.Object,
					TypeArgs: append([]types.Type(nil), external.TypeArgs...), TypeParams: external.TypeParams,
				}
			}
		}
	}
}

func isXDPFragmentReadAtExternal(external *ExternalFunc, packagePath string) bool {
	if external == nil || external.Name != "ReadAt" || external.Signature == nil || external.Signature.Recv() == nil ||
		external.Signature.Params().Len() != 2 || external.Signature.Results().Len() != 2 {
		return false
	}
	callee := objectCallee{
		PkgPath: external.PkgPath, Name: external.Name, Signature: external.Signature, Object: external.Object,
	}
	if !isObjectReaderAt(callee, packagePath) || !isContextType(external.Signature.Recv().Type(), packagePath, "XDP") {
		return false
	}
	buffer, ok := types.Unalias(external.Signature.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buffer.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(external.Signature.Params().At(1).Type()), types.Typ[types.Int64]) &&
		types.Identical(types.Unalias(external.Signature.Results().At(0).Type()), types.Typ[types.Int]) &&
		isErrorType(external.Signature.Results().At(1).Type())
}

const maxRangeAnalysisPasses = 256

// flowStateIR is the compiler's canonical flow state. Values are identified by
type flowStateIR = mir.FlowStateIR

type valueOrderIR = mir.ValueOrderIR

type memoryLocationIR = mir.MemoryLocationIR

type dynamicSliceProofIR = mir.DynamicSliceProofIR

type dynamicAppendProofIR = mir.DynamicAppendProofIR

type pointerFactIR = mir.PointerFactIR

type functionAnalysis = mir.FunctionAnalysis

func newFunctionAnalysisIR(function *FunctionIR, packagePath string, sizes types.Sizes, info *types.Info, summaries map[*FunctionIR]EffectSummary, parameterSliceProofs map[*ValueIR]dynamicSliceProofIR, kernelParameters map[*ValueIR]kernelPointerProof, interfaceParamTypes map[*ValueIR]types.Type, globals *globalLayout) (*functionAnalysis, error) {
	if function == nil {
		return nil, FormatError("ruraq: function flow analysis requires a FunctionIR")
	}
	analysis := &functionAnalysis{
		PackagePath: packagePath, Sizes: sizes, Globals: globals, IrFunction: function,
		ParameterSliceProofsIR: parameterSliceProofs, KernelParametersIR: kernelParameters,
		InterfaceParamTypesIR: interfaceParamTypes,
		KernelFieldsIR:        make(map[*InstructionIR]kernelFieldAccess),
		KernelPhisIR:          make(map[*InstructionIR]bool),
		FunctionParameterIR:   make(map[*ValueIR]FunctionParameterPlanIR),
		DeferLoopPlansIR:      planRepeatedDefersIR(function, info, function.Blocks, sizes, packagePath),
		IndexProofsIR:         make(map[*InstructionIR]bool),
		IndexRangesIR:         make(map[*InstructionIR]integerRange),
		IndexValueProofsIR:    make(map[*InstructionIR]bool),
		MakeSliceBoundsIR:     make(map[*InstructionIR]int64),
		DynamicSliceBoundsIR:  make(map[*InstructionIR]dynamicSliceProofIR),
		DynamicPhiSlicesIR:    make(map[*InstructionIR]dynamicSliceProofIR),
		DynamicAppendBoundsIR: make(map[*InstructionIR]dynamicAppendProofIR),
		SafeDereferencesIR:    make(map[*InstructionIR]bool),
		StateBeforeIR:         make(map[*InstructionIR]flowStateIR),
		OmittedRangeInstrsIR:  constantArrayRangeOmissionsIR(function, info),
	}
	if len(function.Blocks) == 0 {
		return analysis, nil
	}
	initial := initialFlowStateIR(function, packagePath, sizes, parameterSliceProofs, kernelParameters, interfaceParamTypes, globals)
	initial.Shared = mir.FlowShareAll
	blocks := function.Blocks
	blockIdx := make(map[*BlockIR]int, len(blocks))
	for i, b := range blocks {
		blockIdx[b] = i
	}
	succs := func(i int) []int {
		bs := blocks[i].Successors
		out := make([]int, 0, len(bs))
		for _, s := range bs {
			if idx, ok := blockIdx[s]; ok {
				out = append(out, idx)
			}
		}
		return out
	}
	outStates := make(map[*BlockIR]flowStateIR, len(blocks))
	edgeStates := make([]map[*BlockIR]flowStateIR, len(blocks))
	visits := make([]uint8, len(blocks))
	phiRanges := make(map[*InstructionIR]integerRange)
	_, err := mir.SolveCFG(len(blocks), succs, 0, snapshotFlowStateIR(&initial),
		func(dst *flowStateIR, src flowStateIR, vis uint8) bool {
			merged := joinFlowStatesIR(*dst, src, vis >= 4)
			if equalFlowStateIR(*dst, merged) {
				return false
			}
			*dst = snapshotFlowStateIR(&merged)
			return true
		},
		func(i int, in flowStateIR, emitEdge func(to int, out flowStateIR)) error {
			if int(visits[i]) >= maxRangeAnalysisPasses {
				return FormatError("range and provenance analysis did not converge within %d passes; safety could not be proven", maxRangeAnalysisPasses)
			}
			visits[i]++
			block := blocks[i]
			cur := snapshotFlowStateIR(&in)
			if es := edgeStates[i]; len(es) > 0 {
				populatePhiFactsIR(block, &cur, es, visits[i] >= 4, phiRanges)
			}
			outgoing := transferBlockIR(block, cur, sizes, packagePath, summaries, parameterSliceProofs, interfaceParamTypes, analysis)
			outSnap := snapshotFlowStateIR(&outgoing)
			outStates[block] = outSnap
			for _, succ := range block.Successors {
				if !flowEdgeFeasibleIR(block, succ, outSnap) {
					continue
				}
				to, ok := blockIdx[succ]
				if !ok {
					continue
				}
				edge := flowStateForEdgeIR(block, succ, outSnap)
				edgeSnap := snapshotFlowStateIR(&edge)
				if edgeStates[to] == nil {
					edgeStates[to] = make(map[*BlockIR]flowStateIR, len(succ.Predecessors))
				}
				edgeStates[to][block] = edgeSnap
				emitEdge(to, edgeSnap)
			}
			return nil
		},
	)
	if err != nil {
		return nil, err
	}
	for _, block := range blocks {
		incoming, ok := incomingFlowStateIR(block, blocks[0], initial, outStates, false, phiRanges)
		if !ok {
			continue
		}
		state := incoming
		for _, instruction := range block.Instructions {
			if analysis.OmittedRangeInstrsIR[instruction] {
				continue
			}
			analysis.StateBeforeIR[instruction] = snapshotFlowStateIR(&state)
			collectInstructionProofsIR(analysis, instruction, state, sizes)
			if err := validateMapPointerProofsIR(instruction, state, packagePath); err != nil {
				if function.Source != nil && function.Source.Fset != nil {
					return nil, sourceError(function.Source.Fset, instruction.Position, err.Error())
				}
				return nil, err
			}
			state = transferInstructionIR(state, instruction, sizes, packagePath, summaries, parameterSliceProofs, interfaceParamTypes, analysis)
		}
	}
	return analysis, nil
}

func initialFlowStateIR(function *FunctionIR, packagePath string, sizes types.Sizes, sliceProofs map[*ValueIR]dynamicSliceProofIR, kernelProofs map[*ValueIR]kernelPointerProof, interfaceParamTypes map[*ValueIR]types.Type, globals *globalLayout) flowStateIR {
	state := flowStateIR{Function: function}
	if function == nil {
		return state
	}
	if globals != nil {
		for _, value := range function.Values {
			if value == nil || value.Kind != ValGlobal || value.Global == nil {
				continue
			}
			location, ok := globals.Locations[value.Global]
			if ok && location.Size >= 0 {
				extent := max(location.Size, int64(1))
				setFlowPointerIR(&state, value.ID, pointerFactIR{Kind: pointerGlobalData, Global: value.Global, AllocationExtent: extent,
					Offset: exactRange(new(big.Int)), Extent: location.Size, Alignment: location.Alignment})
				setFlowNonNilIR(&state, value.ID)
				continue
			}
			// Persistent maps and channels are globals too, although their
			// descriptors are intentionally absent from ordinary data sections.
			// SSA reads them through the address of the package variable, so
			// record the bounded storage fact for that descriptor load here.
			globalType := types.Unalias(value.Global.Type)
			globalPointer, pointerType := globalType.Underlying().(*types.Pointer)
			if !pointerType || !isMapDescriptorIR(value.Global, packagePath) && !isChannelType(globalPointer.Elem()) {
				continue
			}
			size := sizes.Sizeof(globalPointer.Elem())
			if size <= 0 {
				continue
			}
			setFlowPointerIR(&state, value.ID, pointerFactIR{Kind: pointerGlobalData, Global: value.Global, AllocationExtent: size,
				Offset: exactRange(new(big.Int)), Extent: size, Alignment: max(1, int(sizes.Alignof(globalPointer.Elem())))})
			setFlowNonNilIR(&state, value.ID)
		}
	}
	for _, id := range function.Params {
		parameter := function.Value(id)
		if parameter == nil {
			continue
		}
		if proof, ok := kernelProofs[parameter]; ok {
			setFlowPointerIR(&state, id, pointerFactIR{Kind: pointerKernel, Origin: id, Kernel: proof.Projection, Trusted: proof.Trusted})
			if proof.NonNil {
				setFlowNonNilIR(&state, id)
			}
			continue
		}
		paramType := parameter.Type
		if specialized := interfaceParamTypes[parameter]; specialized != nil {
			paramType = specialized
			if isKernelSocketPointerType(specialized, packagePath) {
				setFlowNonNilIR(&state, id)
			}
		}
		if pointer, ok := types.Unalias(paramType).Underlying().(*types.Pointer); ok && isMemoryType(pointer.Elem()) {
			size := sizes.Sizeof(pointer.Elem())
			if size > 0 && size <= maxScratchpadValueSize {
				setFlowPointerIR(&state, id, pointerFactIR{Kind: pointerStack, Allocation: id, ExternalStack: true,
					AllocationExtent: size, Offset: exactRange(new(big.Int)), Extent: size, Alignment: int(sizes.Alignof(pointer.Elem()))})
				setFlowNonNilIR(&state, id)
			}
		}
		if proof, ok := sliceProofs[parameter]; ok {
			stride := sizes.Sizeof(proof.Element)
			if stride > 0 && proof.CapacityUpper > 0 && proof.CapacityUpper <= maxScratchpadValueSize/stride {
				size := proof.CapacityUpper * stride
				setFlowPointerIR(&state, id, pointerFactIR{Kind: pointerStack, Allocation: id, ExternalStack: true,
					AllocationExtent: size, Offset: exactRange(new(big.Int)), Extent: size, Alignment: int(sizes.Alignof(proof.Element))})
				setFlowNonNilIR(&state, id)
			}
		}
	}
	for _, id := range function.FreeVars {
		freevar := function.Value(id)
		if freevar == nil {
			continue
		}
		pointer, ok := types.Unalias(freevar.Type).Underlying().(*types.Pointer)
		if !ok || !isMemoryType(pointer.Elem()) {
			continue
		}
		size := sizes.Sizeof(pointer.Elem())
		if size > 0 && size <= maxScratchpadValueSize {
			setFlowPointerIR(&state, id, pointerFactIR{Kind: pointerStack, Allocation: id, ExternalStack: true,
				AllocationExtent: size, Offset: exactRange(new(big.Int)), Extent: size, Alignment: int(sizes.Alignof(pointer.Elem()))})
			setFlowNonNilIR(&state, id)
		}
	}
	_ = packagePath
	return state
}

func incomingFlowStateIR(block, entry *BlockIR, initial flowStateIR, outputs map[*BlockIR]flowStateIR, widen bool, phiRanges map[*InstructionIR]integerRange) (flowStateIR, bool) {
	if block == nil {
		return flowStateIR{}, false
	}
	states := make([]flowStateIR, 0, len(block.Predecessors)+1)
	edgeStates := make(map[*BlockIR]flowStateIR, len(block.Predecessors))
	if block == entry {
		states = append(states, initial)
	}
	for _, predecessor := range block.Predecessors {
		output, ok := outputs[predecessor]
		if !ok || !flowEdgeFeasibleIR(predecessor, block, output) {
			continue
		}
		edge := flowStateForEdgeIR(predecessor, block, output)
		edgeStates[predecessor] = snapshotFlowStateIR(&edge)
		states = append(states, edge)
	}
	if len(states) == 0 {
		return flowStateIR{}, false
	}
	joined := snapshotFlowStateIR(&states[0])
	for _, state := range states[1:] {
		joined = joinFlowStatesIR(joined, state, widen)
	}
	populatePhiFactsIR(block, &joined, edgeStates, widen, phiRanges)
	return joined, true
}

func flowEdgeFeasibleIR(from, to *BlockIR, state flowStateIR) bool {
	if from == nil || to == nil || len(from.Instructions) == 0 {
		return true
	}
	branch := from.Instructions[len(from.Instructions)-1]
	if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 || len(branch.Targets) != 2 {
		return true
	}
	if known, ok := constantFlowBoolIR(from.Function, branch.Args[0]); ok {
		return to == branch.Targets[0] == known
	}
	conditionValue := from.Function.Value(branch.Args[0])
	if conditionValue == nil {
		return true
	}
	condition := rangeOfValueIR(from.Function, branch.Args[0], state)
	if isBool(conditionValue.Type) && condition.Min != nil && condition.Max != nil && condition.Min.Cmp(condition.Max) == 0 {
		return (condition.Min.Sign() != 0) == (to == branch.Targets[0])
	}
	return true
}

type constFlowBoolResult struct {
	val bool
	ok  bool
}

func constantFlowBoolIR(function *FunctionIR, id ValueID) (bool, bool) {
	if function == nil {
		return false, false
	}
	return constantFlowBoolValueMemoIR(function.Value(id), make(map[ValueID]bool), make(map[ValueID]constFlowBoolResult))
}

func constantFlowBoolValueMemoIR(value *ValueIR, visiting map[ValueID]bool, memo map[ValueID]constFlowBoolResult) (bool, bool) {
	if value == nil {
		return false, false
	}
	if cached, ok := memo[value.ID]; ok {
		return cached.val, cached.ok
	}
	if visiting[value.ID] {
		return false, false
	}
	if value.IsConst() {
		if value.Const == nil || value.Const.Kind() != constant.Bool {
			memo[value.ID] = constFlowBoolResult{}
			return false, false
		}
		res := constant.BoolVal(value.Const)
		memo[value.ID] = constFlowBoolResult{val: res, ok: true}
		return res, true
	}
	if value.Def == nil || value.Function == nil {
		memo[value.ID] = constFlowBoolResult{}
		return false, false
	}
	visiting[value.ID] = true
	val, ok := computeConstantFlowBoolValueIR(value, visiting, memo)
	delete(visiting, value.ID)
	memo[value.ID] = constFlowBoolResult{val: val, ok: ok}
	return val, ok
}

func computeConstantFlowBoolValueIR(value *ValueIR, visiting map[ValueID]bool, memo map[ValueID]constFlowBoolResult) (bool, bool) {
	switch value.Def.Operation {
	case IROpUnOp:
		if value.Def.Token != token.NOT || len(value.Def.Args) != 1 {
			return false, false
		}
		result, known := constantFlowBoolValueMemoIR(value.Function.Value(value.Def.Args[0]), visiting, memo)
		return !result, known
	case IROpBinOp:
		if len(value.Def.Args) != 2 {
			return false, false
		}
		left := value.Function.Value(value.Def.Args[0])
		right := value.Function.Value(value.Def.Args[1])
		if value.Def.Token == token.LAND || value.Def.Token == token.LOR {
			lv, lok := constantFlowBoolValueMemoIR(left, visiting, memo)
			if !lok {
				return false, false
			}
			if value.Def.Token == token.LAND && !lv {
				return false, true
			}
			if value.Def.Token == token.LOR && lv {
				return true, true
			}
			rv, rok := constantFlowBoolValueMemoIR(right, visiting, memo)
			return rv, rok
		}
		l, lok := irConstantRange(left)
		r, rok := irConstantRange(right)
		if !lok || !rok {
			return false, false
		}
		comparison := l.Min.Cmp(r.Min)
		switch value.Def.Token {
		case token.EQL:
			return comparison == 0, true
		case token.NEQ:
			return comparison != 0, true
		case token.LSS:
			return comparison < 0, true
		case token.LEQ:
			return comparison <= 0, true
		case token.GTR:
			return comparison > 0, true
		case token.GEQ:
			return comparison >= 0, true
		}
	}
	return false, false
}

func flowStateForEdgeIR(predecessor, successor *BlockIR, state flowStateIR) flowStateIR {
	if state.Shared != mir.FlowShareAll {
		state = cloneFlowStateIR(state)
	}
	if predecessor == nil || successor == nil || len(predecessor.Instructions) == 0 {
		return state
	}
	branch := predecessor.Instructions[len(predecessor.Instructions)-1]
	if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 || len(branch.Targets) != 2 {
		return state
	}
	refineConditionIR(&state, branch.Args[0], successor == branch.Targets[0])
	recordComparisonOrderIR(&state, predecessor.Function, branch.Args[0], successor == branch.Targets[0])
	return state
}

func populatePhiFactsIR(block *BlockIR, state *flowStateIR, edgeStates map[*BlockIR]flowStateIR, widen bool, previous map[*InstructionIR]integerRange) {
	for _, instruction := range block.Instructions {
		if instruction == nil || instruction.Operation != IROpPhi {
			break
		}
		value := block.Function.Value(instruction.ID)
		if value == nil {
			continue
		}
		var joined integerRange
		have := false
		for _, edge := range instruction.PhiEdges {
			edgeState, ok := edgeStates[edge.Pred]
			if !ok {
				continue
			}
			rangeOnEdge := rangeOfValueIR(block.Function, edge.Value, edgeState)
			if !have {
				joined, have = rangeOnEdge, true
			} else {
				joined = joinRange(joined, rangeOnEdge, value.Type, false)
			}
		}
		if have && (isInteger(value.Type) || isBool(value.Type)) {
			if old, ok := previous[instruction]; ok {
				joined = joinRange(old, joined, value.Type, widen)
			}
			setRangeIR(state, value, joined)
			previous[instruction] = copyRange(joined)
		}
		var pointer pointerFactIR
		pointerSet, pointerCompatible, allNonNil := false, true, true
		nonNilEdges := 0
		for _, edge := range instruction.PhiEdges {
			edgeState, ok := edgeStates[edge.Pred]
			if !ok {
				continue
			}
			edgeValue := block.Function.Value(edge.Value)
			if edgeValue == nil {
				pointerCompatible, allNonNil = false, false
				continue
			}
			if edgeValue.IsNil() {
				// Preserve the non-nil alternative's provenance through a
				// pointer-or-nil Phi. A later != nil branch can then prove the
				// pointer usable; the Phi itself remains nullable.
				allNonNil = false
				continue
			}
			fact, ok := edgeState.Pointers[edge.Value]
			if !ok {
				pointerCompatible = false
				continue
			}
			nonNilEdges++
			if !pointerSet {
				pointer, pointerSet = fact, true
			} else if merged, ok := joinPointerFactsIR(pointer, fact, widen); ok {
				pointer = merged
			} else {
				pointerCompatible = false
			}
			if !edgeState.NonNil[edge.Value] {
				allNonNil = false
			}
		}
		if pointerSet && pointerCompatible && (!widen || nonNilEdges == 1) {
			pointer.Origin = value.ID
			setFlowPointerIR(state, value.ID, pointer)
			if allNonNil {
				setFlowNonNilIR(state, value.ID)
			} else {
				deleteFlowNonNilIR(state, value.ID)
			}
		} else {
			deleteFlowPointerIR(state, value.ID)
			deleteFlowNonNilIR(state, value.ID)
		}
	}
}

func transferBlockIR(block *BlockIR, state flowStateIR, sizes types.Sizes, packagePath string, summaries map[*FunctionIR]EffectSummary, sliceProofs map[*ValueIR]dynamicSliceProofIR, interfaceTypes map[*ValueIR]types.Type, analysis *functionAnalysis) flowStateIR {
	// Callers pass either a copy-on-write shared state or a uniquely owned
	// incoming state; all transferInstructionIR mutations copy-on-write safely.
	for _, instruction := range block.Instructions {
		if analysis != nil && analysis.OmittedRangeInstrsIR[instruction] {
			continue
		}
		state = transferInstructionIR(state, instruction, sizes, packagePath, summaries, sliceProofs, interfaceTypes, analysis)
	}
	return state
}

func transferInstructionIR(state flowStateIR, instruction *InstructionIR, sizes types.Sizes, packagePath string, summaries map[*FunctionIR]EffectSummary, sliceProofs map[*ValueIR]dynamicSliceProofIR, interfaceTypes map[*ValueIR]types.Type, analysis *functionAnalysis) flowStateIR {
	if instruction == nil || state.Function == nil {
		return state
	}
	function := state.Function
	value := function.Value(instruction.ID)
	switch instruction.Operation {
	case IROpAlloc:
		if pointer, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
			element := types.Unalias(pointer.Elem())
			size, alignment := sizes.Sizeof(element), int(sizes.Alignof(element))
			if size >= 0 && size <= maxScratchpadValueSize && alignment > 0 {
				setFlowPointerIR(&state, instruction.ID, pointerFactIR{Kind: pointerStack, Allocation: instruction.ID,
					AllocationExtent: size, Offset: exactRange(new(big.Int)), Extent: size, Alignment: alignment})
			}
		}
		deleteFlowInvalidMemoryIR(&state, instruction.ID)
		for location := range state.Memory {
			if location.Allocation == instruction.ID {
				deleteFlowMemoryIR(&state, location)
				deleteFlowNonZeroMemoryIR(&state, location)
			}
		}
	case IROpBinOp:
		if value != nil && len(instruction.Args) == 2 {
			setRangeIR(&state, value, binaryRangeIR(instruction, state))
		}
	case IROpUnOp:
		if value != nil && len(instruction.Args) == 1 {
			switch instruction.Token {
			case token.NOT:
				operand := rangeOfValueIR(function, instruction.Args[0], state)
				if isZeroRange(operand) {
					setRangeIR(&state, value, exactRange(big.NewInt(1)))
				} else if operand.Min != nil && operand.Max != nil && operand.Min.Cmp(big.NewInt(1)) == 0 && operand.Max.Cmp(operand.Min) == 0 {
					setRangeIR(&state, value, exactRange(new(big.Int)))
				}
			case token.MUL:
				if analysis != nil {
					if cv, ok := rodataStructPtrScalarFieldForValueIR(function, value, analysis.Globals); ok && cv != nil {
						if cv.Kind() == constant.Int {
							if iv, ok := constant.Int64Val(cv); ok {
								setRangeIR(&state, value, exactRange(big.NewInt(iv)))
								break
							}
						} else if cv.Kind() == constant.Bool {
							if constant.BoolVal(cv) {
								setRangeIR(&state, value, exactRange(big.NewInt(1)))
							} else {
								setRangeIR(&state, value, exactRange(new(big.Int)))
							}
							break
						}
					}
					if rodataSliceElementFieldNonZeroIR(function, value, analysis.Globals, sizes) {
						setFlowNonZeroIR(&state, value.ID)
					}
				}
				if pointer, ok := state.Pointers[instruction.Args[0]]; ok && pointer.Kind == pointerStack && pointer.Offset.Min != nil && pointer.Offset.Max != nil && pointer.Offset.Min.Cmp(pointer.Offset.Max) == 0 {
					location := memoryLocationIR{Allocation: pointer.Allocation, Origin: pointer.Origin, Offset: pointer.Offset.Min.Int64(), Size: sizes.Sizeof(instruction.Type), Typ: instruction.Type}
					if stored, ok := state.Memory[location]; ok {
						setRangeIR(&state, value, stored)
					} else if pointer.Allocation != NoValue && !state.InvalidMemory[pointer.Allocation] {
						overlaps := false
						for old := range state.Memory {
							if sameMemoryRegionIR(old, location) && rangesOverlap(old.Offset, old.Size, location.Offset, location.Size) {
								overlaps = true
								break
							}
						}
						if !overlaps {
							setRangeIR(&state, value, exactRange(new(big.Int)))
						}
					}
					if state.NonZeroMemory[location] {
						setFlowNonZeroIR(&state, value.ID)
					}
				}
			}
		}
	case IROpField:
		if value != nil && analysis != nil && rodataSliceElementFieldNonZeroIR(function, value, analysis.Globals, sizes) {
			setFlowNonZeroIR(&state, value.ID)
		}
	case IROpConvert, IROpChangeType, IROpMultiConvert:
		if value != nil && len(instruction.Args) == 1 {
			setRangeIR(&state, value, convertRange(rangeOfValueIR(function, instruction.Args[0], state), instruction.Type))
			if source := function.Value(instruction.Args[0]); source != nil && (preservesMemoryRepresentation(source.Type, instruction.Type) || isUnsafePointerConversionIR(source.Type, instruction.Type)) {
				if pointer, ok := state.Pointers[source.ID]; ok {
					if pointer.Kind == pointerKernel && pointer.Kernel != nil && pointer.Kernel.Root != nil && isUnsafePointerType(source.Type) {
						if rootName, ok := kernelTypeRootName(instruction.Type, packagePath); ok && rootName == pointer.Kernel.Root.Name {
							var proj *obj.KernelProjection
							if analysis != nil {
								if analysis.KernelProjections == nil {
									analysis.KernelProjections = make(map[types.Type]*obj.KernelProjection)
								}
								proj = analysis.KernelProjections[instruction.Type]
							}
							if proj == nil {
								if built, err := obj.KernelProjectionFromGoType(instruction.Type, packagePath, sizes); err == nil {
									proj = built
									if analysis != nil {
										analysis.KernelProjections[instruction.Type] = proj
									}
								}
							}
							if proj != nil {
								pointer.Kernel = proj
							}
						}
					}
					setFlowPointerIR(&state, value.ID, pointer)
					if state.NonNil[source.ID] {
						setFlowNonNilIR(&state, value.ID)
					}
				}
			}
		}
	case IROpFieldAddr:
		if value != nil && len(instruction.Args) == 1 {
			baseID := instruction.Args[0]
			if pointer, ok := state.Pointers[baseID]; ok && pointer.Kind == pointerKernel && pointer.Kernel != nil {
				setFlowPointerIR(&state, value.ID, pointer)
				if state.NonNil[baseID] || pointer.Origin != NoValue && state.NonNil[pointer.Origin] {
					setFlowNonNilIR(&state, value.ID)
				}
			}
			if pointer, ok := state.Pointers[baseID]; ok && isAddressablePointerKind(pointer.Kind) {
				if base := function.Value(baseID); base != nil {
					if p, ok := types.Unalias(base.Type).Underlying().(*types.Pointer); ok {
						if structure, ok := types.Unalias(p.Elem()).Underlying().(*types.Struct); ok && instruction.FieldIdx >= 0 && instruction.FieldIdx < structure.NumFields() {
							offsets := sizes.Offsetsof(structFields(structure))
							field := structure.Field(instruction.FieldIdx)
							pointer.Offset = addExactOffset(pointer.Offset, offsets[instruction.FieldIdx])
							pointer.Extent, pointer.Alignment = sizes.Sizeof(field.Type()), gcd(pointer.Alignment, int(sizes.Alignof(field.Type())))
							setFlowPointerIR(&state, value.ID, pointer)
							if state.NonNil[baseID] || (pointer.Origin != NoValue && state.NonNil[pointer.Origin]) {
								setFlowNonNilIR(&state, value.ID)
							}
						}
					}
				}
			}
		}
	case IROpIndexAddr:
		if value != nil && len(instruction.Args) == 2 {
			base, index := function.Value(instruction.Args[0]), function.Value(instruction.Args[1])
			if base != nil {
				if global := resourceGlobalFromValueIR(function, base.ID, make(map[ValueID]bool)); global != nil &&
					(global.NativeMapKind == ebpf.Array || global.NativeMapKind == ebpf.PerCPUArray) {
					if pointerType, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
						size := sizes.Sizeof(pointerType.Elem())
						if size > 0 {
							setFlowPointerIR(&state, value.ID, pointerFactIR{Kind: pointerMapValue, MapGlobal: global, Origin: value.ID,
								AllocationExtent: size, Offset: exactRange(new(big.Int)), Extent: size, Alignment: max(1, int(sizes.Alignof(pointerType.Elem())))})
							setFlowNonNilIR(&state, value.ID)
						}
					}
				}
			}
			if base != nil && index != nil {
				pointer, known := state.Pointers[base.ID]
				if !known && analysis != nil {
					if global, info, isROSlice := rodataSliceGlobalForValueIR(function, base, analysis.Globals); isROSlice {
						pointer = pointerFactIR{
							Kind:             pointerMapValue,
							MapGlobal:        global,
							Origin:           value.ID,
							AllocationExtent: info.Length * info.Stride,
							Offset:           exactRange(new(big.Int)),
							Extent:           info.Length * info.Stride,
							Alignment:        max(1, info.Align),
						}
						setFlowNonNilIR(&state, value.ID)
						known = true
					}
				}
				if !known && analysis != nil {
					pointer, known = localStackPointerFactIR(base, instruction, analysis, make(map[ValueID]bool))
					if known {
						setFlowPointerIR(&state, base.ID, pointer)
					}
				}
				if known && isAddressablePointerKind(pointer.Kind) {
					var element types.Type
					switch typ := types.Unalias(base.Type).Underlying().(type) {
					case *types.Pointer:
						if array, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array); ok {
							element = array.Elem()
						}
					case *types.Slice:
						element = typ.Elem()
					}
					if element != nil {
						stride := sizes.Sizeof(element)
						indexRange := rangeOfValueIR(function, index.ID, state)
						outOfAlloc := indexRange.Min == nil || indexRange.Max == nil || indexRange.Min.Sign() < 0 ||
							(pointer.AllocationExtent > 0 && stride > 0 && indexRange.Max.Cmp(big.NewInt(pointer.AllocationExtent/stride)) >= 0)
						if outOfAlloc {
							if indRange, ok := rangeIndexInductionRangeIR(function, instruction, base.ID, index.ID, analysis, state); ok {
								indexRange = indRange
							} else if rtRange, ok := runtimeCheckedSliceIndexRangeIR(function, base.ID, index.ID, analysis); ok {
								indexRange = rtRange
							}
						}
						pointer.Offset = addExactRanges(pointer.Offset, multiplyRange(indexRange, stride))
						pointer.Extent, pointer.Alignment = stride, gcd(pointer.Alignment, gcd(int(stride), int(sizes.Alignof(element))))
						setFlowPointerIR(&state, value.ID, pointer)
						if state.NonNil[base.ID] || (pointer.Origin != NoValue && state.NonNil[pointer.Origin]) {
							setFlowNonNilIR(&state, value.ID)
						}
					}
				}
			}
		}
	case IROpLookup:
		if value != nil && len(instruction.Args) >= 1 {
			base := function.Value(instruction.Args[0])
			if base != nil {
				if global := resourceGlobalFromValueIR(function, base.ID, make(map[ValueID]bool)); isMapPointerValueGlobal(global, packagePath) {
					if pointerType, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
						size := sizes.Sizeof(pointerType.Elem())
						if size > 0 && !instruction.CommaOk {
							setFlowPointerIR(&state, value.ID, pointerFactIR{Kind: pointerMapValue, MapGlobal: global, Origin: value.ID,
								AllocationExtent: size, Offset: exactRange(new(big.Int)), Extent: size, Alignment: max(1, int(sizes.Alignof(pointerType.Elem())))})
						}
					}
				}
			}
		}
	case IROpExtract:
		if value != nil && instruction.FieldIdx == 0 && len(instruction.Args) == 1 {
			lookup := function.Value(instruction.Args[0])
			if lookup != nil && lookup.Def != nil && lookup.Def.Operation == IROpLookup && len(lookup.Def.Args) >= 1 {
				base := function.Value(lookup.Def.Args[0])
				if base != nil {
					if global := resourceGlobalFromValueIR(function, base.ID, make(map[ValueID]bool)); isMapPointerValueGlobal(global, packagePath) {
						if pointerType, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
							size := sizes.Sizeof(pointerType.Elem())
							if size > 0 {
								setFlowPointerIR(&state, value.ID, pointerFactIR{Kind: pointerMapValue, MapGlobal: global, Origin: value.ID,
									AllocationExtent: size, Offset: exactRange(new(big.Int)), Extent: size, Alignment: max(1, int(sizes.Alignof(pointerType.Elem())))})
							}
						}
					}
				}
			} else {
				tuple := function.Value(instruction.Args[0])
				if tuple != nil && tuple.Def != nil && tuple.Def.Operation == IROpNext && len(tuple.Def.Args) == 1 {
					iterator := function.Value(tuple.Def.Args[0])
					if iterator != nil && iterator.Def != nil && iterator.Def.Operation == IROpRange && len(iterator.Def.Args) == 1 {
						sequence := function.Value(iterator.Def.Args[0])
						if length, ok := staticSequenceLengthIR(function, sequence, "len"); ok {
							if length > 0 {
								setRangeIR(&state, value, integerRange{Min: new(big.Int), Max: big.NewInt(length - 1)})
							}
						} else if analysis != nil {
							if proof, ok := sliceProofForValueIR(sequence, analysis.ParameterSliceProofsIR, analysis); ok &&
								proof.Length.Min != nil && proof.Length.Max != nil && proof.Length.Min.Sign() >= 0 && proof.Length.Max.Sign() > 0 {
								maxIndex := new(big.Int).Sub(new(big.Int).Set(proof.Length.Max), big.NewInt(1))
								setRangeIR(&state, value, integerRange{Min: new(big.Int), Max: maxIndex})
							}
						}
					}
				}
			}
		}
	case IROpSlice:
		if value != nil {
			if layout, ok := staticSliceLayoutOfIR(function, value, make(map[ValueID]bool)); ok {
				if pointer, ok := state.Pointers[layout.Backing]; ok && pointer.Kind == pointerStack {
					stride := sizes.Sizeof(layout.Element)
					pointer.Offset = addExactOffset(pointer.Offset, layout.Offset*stride)
					pointer.Extent = max(int64(0), pointer.AllocationExtent-pointer.Offset.Max.Int64())
					pointer.Alignment = gcd(pointer.Alignment, int(sizes.Alignof(layout.Element)))
					setFlowPointerIR(&state, value.ID, pointer)
				}
			} else if analysis != nil {
				proof, ok := analysis.DynamicSliceBoundsIR[instruction]
				if ok && proof.Backing != NoValue && proof.Element != nil && proof.StartOffset.Min != nil &&
					proof.StartOffset.Max != nil && proof.Capacity.Max != nil && proof.Capacity.Max.Sign() >= 0 {
					backing := function.Value(proof.Backing)
					pointer, known := state.Pointers[proof.Backing]
					if !known {
						pointer, known = localStackPointerFactIR(backing, instruction, analysis, make(map[ValueID]bool))
					}
					stride := sizes.Sizeof(proof.Element)
					if known && pointer.Kind == pointerStack && !pointer.Invalidated && stride > 0 &&
						proof.Capacity.Max.IsInt64() && proof.Capacity.Max.Int64() <= math.MaxInt64/stride {
						offset := addExactRanges(pointer.Offset, multiplyRange(proof.StartOffset, stride))
						extent := proof.Capacity.Max.Int64() * stride
						if offset.Min != nil && offset.Max != nil && offset.Min.Sign() >= 0 &&
							new(big.Int).Add(offset.Max, big.NewInt(extent)).Cmp(big.NewInt(pointer.AllocationExtent)) <= 0 {
							pointer.Offset, pointer.Extent = offset, extent
							pointer.Alignment = gcd(pointer.Alignment, int(sizes.Alignof(proof.Element)))
							setFlowPointerIR(&state, value.ID, pointer)
						}
					}
				}
			}
		}
	case IROpSliceToArrayPointer:
		if value != nil && len(instruction.Args) == 1 {
			if src := function.Value(instruction.Args[0]); src != nil {
				pointer, known := state.Pointers[src.ID]
				if !known && analysis != nil {
					pointer, known = localStackPointerFactIR(src, instruction, analysis, make(map[ValueID]bool))
				}
				if known && isAddressablePointerKind(pointer.Kind) {
					if ptrType, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
						if arrType, ok := types.Unalias(ptrType.Elem()).Underlying().(*types.Array); ok {
							need := arrType.Len() * sizes.Sizeof(arrType.Elem())
							if need >= 0 && pointer.AllocationExtent >= need {
								pointer.Extent = need
							}
							setFlowPointerIR(&state, value.ID, pointer)
							if arrType.Len() > 0 {
								setFlowNonNilIR(&state, value.ID)
							}
						}
					}
				}
			}
		}
	case IROpMakeSlice:
		if value != nil && len(instruction.Args) == 2 {
			slice, ok := types.Unalias(instruction.Type).Underlying().(*types.Slice)
			capacityID := instruction.Args[1]
			if capacityID == NoValue {
				capacityID = instruction.Args[0]
			}
			capacity, known := constantInt64IR(function, capacityID)
			if !known && analysis != nil {
				capacity, known = analysis.MakeSliceBoundsIR[instruction]
			}
			if !known {
				capacityRange := rangeOfValueIR(function, capacityID, state)
				if capacityRange.Max != nil && capacityRange.Max.Sign() >= 0 && capacityRange.Max.IsInt64() {
					capacity, known = capacityRange.Max.Int64(), true
				}
			}
			if ok && known && capacity >= 0 {
				stride := sizes.Sizeof(slice.Elem())
				if stride >= 0 && capacity <= maxScratchpadValueSize/max(int64(1), stride) {
					size := capacity * stride
					setFlowPointerIR(&state, value.ID, pointerFactIR{Kind: pointerStack, Allocation: value.ID, ExternalStack: true,
						AllocationExtent: size, Offset: exactRange(new(big.Int)), Extent: size, Alignment: int(sizes.Alignof(slice.Elem()))})
				}
			}
		}
	case IROpStore:
		if len(instruction.Args) == 2 {
			pointer, stored := state.Pointers[instruction.Args[0]], function.Value(instruction.Args[1])
			if stored != nil && pointer.Kind == pointerStack && pointer.Offset.Min != nil && pointer.Offset.Max != nil && pointer.Offset.Min.Cmp(pointer.Offset.Max) == 0 {
				location := memoryLocationIR{Allocation: pointer.Allocation, Origin: pointer.Origin, Offset: pointer.Offset.Min.Int64(), Size: sizes.Sizeof(stored.Type), Typ: stored.Type}
				for old := range state.Memory {
					if sameMemoryRegionIR(old, location) && rangesOverlap(old.Offset, old.Size, location.Offset, location.Size) {
						deleteFlowMemoryIR(&state, old)
						deleteFlowNonZeroMemoryIR(&state, old)
					}
				}
				storedRange := rangeOfValueIR(function, stored.ID, state)
				setFlowMemoryIR(&state, location, storedRange)
				if storedRange.Min != nil && (storedRange.Min.Sign() > 0 || storedRange.Max.Sign() < 0) {
					setFlowNonZeroMemoryIR(&state, location)
				}
			}
		}
	case IROpMapUpdate:
		if len(instruction.Args) != 0 {
			if global := resourceGlobalFromValueIR(function, instruction.Args[0], make(map[ValueID]bool)); global != nil {
				for id, pointer := range state.Pointers {
					if pointer.Kind != pointerMapValue || pointer.MapGlobal != global {
						continue
					}
					pointer.Invalidated = true
					setFlowPointerIR(&state, id, pointer)
					deleteFlowNonNilIR(&state, id)
					if pointer.Origin != NoValue {
						deleteFlowNonNilIR(&state, pointer.Origin)
					}
				}
			}
		}
	case IROpCall:
		invalidateMapPointersForCallIR(&state, instruction.Call, packagePath, summaries)
		if value != nil && instruction.Call != nil {
			call := instruction.Call
			if call.Builtin == "append" && len(call.Args) != 0 {
				baseID := call.Args[0]
				if appended, fixed := staticAppendLayoutForLowerIR(function, instruction); fixed {
					if pointer, known := state.Pointers[appended.Base.Backing]; known && pointer.Kind == pointerStack {
						stride := sizes.Sizeof(appended.Base.Element)
						if stride > 0 && appended.Result.Offset <= math.MaxInt64/stride && appended.Result.Capacity <= math.MaxInt64/stride {
							pointer.Offset = addExactOffset(pointer.Offset, appended.Result.Offset*stride)
							pointer.Extent = appended.Result.Capacity * stride
							pointer.Alignment = gcd(pointer.Alignment, int(sizes.Alignof(appended.Base.Element)))
							setFlowPointerIR(&state, value.ID, pointer)
							invalidatePointerMemoryIR(&state, pointer)
						}
					}
				} else if _, proven := analysis.DynamicAppendBoundsIR[instruction]; proven {
					pointer, known := state.Pointers[baseID]
					if !known && analysis != nil {
						if base := function.Value(baseID); base != nil {
							pointer, known = analysis.PointerAtIR(base, instruction)
						}
					}
					if known && pointer.Kind == pointerStack && !pointer.Invalidated {
						setFlowPointerIR(&state, value.ID, pointer)
						invalidatePointerMemoryIR(&state, pointer)
					}
				}
			}
			if isUnsafeNoEscapeFunctionIR(call.StaticExt) && len(call.Args) == 1 {
				argID := call.Args[0]
				if ptr, ok := state.Pointers[argID]; ok {
					setFlowPointerIR(&state, value.ID, ptr)
				}
				if state.NonNil[argID] {
					setFlowNonNilIR(&state, value.ID)
				}
			} else if isUnsafeSliceDataCallIR(call) && len(call.Args) == 1 {
				argID := call.Args[0]
				if ptr, ok := state.Pointers[argID]; ok {
					setFlowPointerIR(&state, value.ID, ptr)
				}
				if state.NonNil[argID] {
					setFlowNonNilIR(&state, value.ID)
				}
			}
			if taskOwnershipKfuncIR(objectCalleeForCall(nil, function, instruction), packagePath) == taskAcquireKfunc {
				// Acquire returns an owned kernel task reference, but allocation can
				// fail. Preserve its trusted projection while keeping it nullable
				// until the source program's nil check refines this flow state.
				setFlowPointerIR(&state, value.ID, pointerFactIR{
					Kind: pointerKernel, Origin: value.ID, Kernel: &taskProjection, Trusted: true,
				})
				deleteFlowNonNilIR(&state, value.ID)
			}
			if pointer, ok := arenaAllocationPointerFactIR(function, instruction, packagePath, sizes); ok {
				setFlowPointerIR(&state, value.ID, pointer)
				deleteFlowNonNilIR(&state, value.ID)
			}
			invalidateArenaPointerForCallIR(&state, call, packagePath)
			if builtin := call.Builtin; builtin == "len" || builtin == "cap" {
				if len(call.Args) == 1 {
					argument := function.Value(call.Args[0])
					packetLength := false
					if builtin == "len" && analysis != nil && argument != nil {
						if view, packet := packetViewForIR(analysis, argument.ID); packet {
							if view.End >= 0 {
								setRangeIR(&state, value, exactRange(big.NewInt(view.End-view.Start)))
							} else {
								setRangeIR(&state, value, integerRange{Min: new(big.Int), Max: new(big.Int).SetUint64(math.MaxUint32)})
							}
							packetLength = true
						}
					}
					if !packetLength {
						if _, info, isROSlice := rodataSliceGlobalForValueIR(function, argument, analysis.Globals); isROSlice {
							setRangeIR(&state, value, exactRange(big.NewInt(info.Length)))
						} else if length, ok := staticSequenceLengthIR(function, argument, builtin); ok {
							setRangeIR(&state, value, exactRange(big.NewInt(length)))
						} else if proof, ok := sliceProofForValueIR(argument, sliceProofs, analysis); ok {
							if builtin == "len" {
								setRangeIR(&state, value, copyRange(proof.Length))
							} else {
								setRangeIR(&state, value, copyRange(proof.Capacity))
							}
						} else if isStringType(argument.Type) && builtin == "len" {
							if bound, ok := boundedStringLengthIR(argument, analysis, make(map[*ValueIR]bool)); ok && bound >= 0 {
								setRangeIR(&state, value, integerRange{Min: new(big.Int), Max: big.NewInt(bound)})
							} else {
								setRangeIR(&state, value, integerRange{Min: new(big.Int), Max: fullRange(value.Type).Max})
							}
						} else {
							// Go's len and cap results are non-negative even when the
							// source length is not statically bounded.
							setRangeIR(&state, value, integerRange{Min: new(big.Int), Max: fullRange(value.Type).Max})
						}
					}
				}
			} else if isByteIndexSearchCallIR(call) && len(call.Args) >= 1 {
				argument := function.Value(call.Args[0])
				if length, ok := staticSequenceLengthIR(function, argument, "len"); ok {
					setRangeIR(&state, value, integerRange{Min: big.NewInt(-1), Max: big.NewInt(length - 1)})
				} else if proof, ok := sliceProofForValueIR(argument, sliceProofs, analysis); ok && proof.Length.Max != nil {
					setRangeIR(&state, value, integerRange{Min: big.NewInt(-1), Max: new(big.Int).Sub(proof.Length.Max, big.NewInt(1))})
				}
			} else if isSequenceIndexCallIR(call) && len(call.Args) >= 2 {
				haystack := function.Value(call.Args[0])
				needle := function.Value(call.Args[1])
				var maxHay *big.Int
				if length, ok := staticSequenceLengthIR(function, haystack, "len"); ok {
					maxHay = big.NewInt(length)
				} else if proof, ok := sliceProofForValueIR(haystack, sliceProofs, analysis); ok && proof.Length.Max != nil {
					maxHay = new(big.Int).Set(proof.Length.Max)
				}
				if maxHay != nil {
					minNeedle := new(big.Int)
					if nlen, ok := staticSequenceLengthIR(function, needle, "len"); ok {
						minNeedle = big.NewInt(nlen)
					} else if nproof, ok := sliceProofForValueIR(needle, sliceProofs, analysis); ok && nproof.Length.Min != nil && nproof.Length.Min.Sign() >= 0 {
						minNeedle = new(big.Int).Set(nproof.Length.Min)
					}
					maxIdx := new(big.Int).Sub(maxHay, minNeedle)
					if maxIdx.Cmp(big.NewInt(-1)) < 0 {
						maxIdx = big.NewInt(-1)
					}
					setRangeIR(&state, value, integerRange{Min: big.NewInt(-1), Max: maxIdx})
				}
			} else if operation, ok := kernelOperationForExternal(call.StaticExt, packagePath); ok {
				setFlowPointerIR(&state, value.ID, pointerFactIR{Kind: pointerKernel, Origin: value.ID, Kernel: operation.Result, Trusted: operation.Trusted})
				setFlowNonNilIR(&state, value.ID)
			} else if call.StaticExt != nil {
				operation, mapOperation := resolveMapCallOperationIR(function, call, packagePath)
				if mapOperation && (operation.Op == mapOpSockRedirectSKB || operation.Op == mapOpSockRedirectMsg) {
					setRangeIR(&state, value, integerRange{Min: new(big.Int), Max: big.NewInt(1)})
				} else if mapOperation &&
					(operation.Op == mapOpLookup || operation.Op == mapOpTaskStorageLookup || operation.Op == mapOpTaskStorageLoadOrStore) && len(call.Args) != 0 {
					if pointerType, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
						size := sizes.Sizeof(pointerType.Elem())
						if size > 0 {
							setFlowPointerIR(&state, value.ID, pointerFactIR{
								Kind:      pointerMapValue,
								MapGlobal: resourceGlobalFromValueIR(function, call.Args[0], make(map[ValueID]bool)),
								Origin:    value.ID, AllocationExtent: size, Offset: exactRange(new(big.Int)),
								Extent: size, Alignment: max(1, int(sizes.Alignof(pointerType.Elem()))),
							})
						}
					}
				}
			}
		}
	case IROpIf:
		// Branch facts are applied to successor states.
	}
	if value != nil && (isInteger(value.Type) || isBool(value.Type)) {
		if _, known := state.Ranges[value.ID]; !known && !value.IsConst() {
			setRangeIR(&state, value, fullRange(value.Type))
		}
	}
	return state
}

func invalidatePointerMemoryIR(state *flowStateIR, pointer pointerFactIR) {
	if state == nil || pointer.Kind != pointerStack {
		return
	}
	if pointer.Allocation != NoValue {
		setFlowInvalidMemoryIR(state, pointer.Allocation)
	}
	for location := range state.Memory {
		if pointer.Allocation != NoValue && location.Allocation == pointer.Allocation ||
			pointer.Allocation == NoValue && pointer.Origin != NoValue && location.Origin == pointer.Origin {
			deleteFlowMemoryIR(state, location)
			deleteFlowNonZeroMemoryIR(state, location)
		}
	}
}

func validateMapPointerProofsIR(instruction *InstructionIR, state flowStateIR, packagePath string) error {
	if instruction == nil || state.Function == nil {
		return nil
	}
	function := state.Function
	if instruction.Operation == IROpUnOp && instruction.Token == token.MUL && len(instruction.Args) == 1 {
		id := instruction.Args[0]
		if pointer, ok := state.Pointers[id]; ok && pointer.Kind == pointerMapValue &&
			(pointer.Invalidated || !state.NonNil[id] && (pointer.Origin == NoValue || !state.NonNil[pointer.Origin])) {
			return FormatError("map lookup result is not checked against nil")
		}
	}
	base := NoValue
	switch instruction.Operation {
	case IROpLookup, IROpMapUpdate, IROpIndexAddr:
		base = firstIRArg(instruction)
	case IROpCall:
		if instruction.Call != nil && len(instruction.Call.Args) != 0 {
			if _, ok := resolveMapCallOperationIR(function, instruction.Call, packagePath); ok {
				base = instruction.Call.Args[0]
			}
		}
	}
	if base == NoValue {
		return nil
	}
	baseValue := function.Value(base)
	if baseValue == nil {
		return nil
	}
	outer := resourceGlobalFromValueIR(function, base, make(map[ValueID]bool))
	if outer == nil {
		return nil
	}
	outerType, ok := mapResourceTypeForGlobal(outer, packagePath)
	if !ok || outerType.Kind != ebpf.ArrayOfMaps && outerType.Kind != ebpf.HashOfMaps {
		return nil
	}
	baseType, ok := mapResourceType(baseValue.Type, packagePath)
	if ok && (baseType.Kind == ebpf.ArrayOfMaps || baseType.Kind == ebpf.HashOfMaps) {
		return nil
	}
	if pointer, ok := state.Pointers[base]; ok && pointer.Origin != NoValue && state.NonNil[pointer.Origin] {
		return nil
	}
	if state.NonNil[base] {
		return nil
	}
	return FormatError("map-of-maps inner operation requires a non-nil handle")
}

func resolveMapCallOperationIR(function *FunctionIR, call *CallCommonIR, packagePath string) (mapOperationContract, bool) {
	if call == nil {
		return mapOperationContract{}, false
	}
	external := call.ExternalFunction()
	if external == nil || external.Signature == nil {
		return mapOperationContract{}, false
	}
	if external.Signature.Recv() != nil {
		return resolveMapOperationIR(external, packagePath)
	}
	if function == nil || len(call.Args) == 0 {
		return mapOperationContract{}, false
	}
	receiver := function.Value(call.Args[0])
	if receiver == nil {
		return mapOperationContract{}, false
	}
	signature := types.NewSignatureType(
		types.NewVar(token.NoPos, nil, "receiver", receiver.Type), nil, nil,
		external.Signature.Params(), external.Signature.Results(), external.Signature.Variadic(),
	)
	resolved := *external
	resolved.Signature = signature
	return resolveMapOperationIR(&resolved, packagePath)
}

func mapWritesReachableIR(function *FunctionIR, packagePath string, seen map[*FunctionIR]bool) map[*GlobalIR]bool {
	writes := make(map[*GlobalIR]bool)
	if function == nil || seen[function] {
		return writes
	}
	seen[function] = true
	for _, block := range function.Blocks {
		if block == nil {
			continue
		}
		for _, instruction := range block.Instructions {
			if instruction == nil {
				continue
			}
			if instruction.Operation == IROpMapUpdate && len(instruction.Args) != 0 {
				if global := resourceGlobalFromValueIR(function, instruction.Args[0], make(map[ValueID]bool)); global != nil {
					writes[global] = true
				}
				continue
			}
			if instruction.Operation != IROpCall || instruction.Call == nil {
				continue
			}
			call := instruction.Call
			if call.Builtin == "delete" && len(call.Args) != 0 {
				if global := resourceGlobalFromValueIR(function, call.Args[0], make(map[ValueID]bool)); global != nil {
					writes[global] = true
				}
			}
			if operation, ok := resolveMapCallOperationIR(function, call, packagePath); ok && operation.WritesMap && len(call.Args) != 0 {
				if global := resourceGlobalFromValueIR(function, call.Args[0], make(map[ValueID]bool)); global != nil {
					writes[global] = true
				}
			}
			for global := range mapWritesReachableIR(call.StaticCallee, packagePath, seen) {
				writes[global] = true
			}
		}
	}
	return writes
}

func invalidateMapPointersForCallIR(state *flowStateIR, call *CallCommonIR, packagePath string, summaries map[*FunctionIR]EffectSummary) {
	if state == nil || state.Function == nil || call == nil {
		return
	}
	invalidate := func(global *GlobalIR) {
		if global == nil {
			return
		}
		for id, pointer := range state.Pointers {
			if pointer.Kind != pointerMapValue || pointer.MapGlobal != global {
				continue
			}
			pointer.Invalidated = true
			setFlowPointerIR(state, id, pointer)
			deleteFlowNonNilIR(state, id)
			if pointer.Origin != NoValue {
				deleteFlowNonNilIR(state, pointer.Origin)
			}
		}
	}
	if call.Builtin == "delete" && len(call.Args) != 0 {
		invalidate(resourceGlobalFromValueIR(state.Function, call.Args[0], make(map[ValueID]bool)))
	}
	if operation, ok := resolveMapCallOperationIR(state.Function, call, packagePath); ok && operation.WritesMap && len(call.Args) != 0 {
		invalidate(resourceGlobalFromValueIR(state.Function, call.Args[0], make(map[ValueID]bool)))
	}
	var effects EffectSummary
	if call.StaticCallee != nil {
		if summaries != nil {
			effects = summaries[call.StaticCallee]
		}
		if effects.WriteRegions == nil && call.StaticCallee.Effects.WriteRegions != nil {
			effects = call.StaticCallee.Effects
		}
		for global := range mapWritesReachableIR(call.StaticCallee, packagePath, make(map[*FunctionIR]bool)) {
			invalidate(global)
		}
	}
	for region := range effects.WriteRegions {
		if region.Kind != RegionGlobal && region.Kind != RegionMapValue {
			continue
		}
		global := region.GlobalIR
		if global == nil {
			global = region.Global
		}
		invalidate(global)
	}
	for access := range effects.WriteAccesses {
		if access.Region.Kind != RegionGlobal && access.Region.Kind != RegionMapValue {
			continue
		}
		global := access.Region.GlobalIR
		if global == nil {
			global = access.Region.Global
		}
		invalidate(global)
	}
}

func collectInstructionProofsIR(analysis *functionAnalysis, instruction *InstructionIR, state flowStateIR, sizes types.Sizes) {
	if instruction == nil || analysis == nil || analysis.IrFunction == nil {
		return
	}
	function := analysis.IrFunction
	if instruction.Operation == IROpCall && instruction.Call != nil && instruction.ID != NoValue {
		value := function.Value(instruction.ID)
		if value != nil && isByteSliceType(value.Type) && isCommMethodCallIR(instruction.Call, analysis.PackagePath) && len(instruction.Call.Args) != 0 {
			zero := exactRange(new(big.Int))
			capacity := exactRange(big.NewInt(16))
			analysis.DynamicSliceBoundsIR[instruction] = dynamicSliceProofIR{
				Backing: instruction.Call.Args[0], Element: types.Typ[types.Byte],
				Low: zero, Length: integerRange{Min: new(big.Int), Max: big.NewInt(16)},
				Capacity: capacity, CapacityUpper: 16, StartOffset: zero, BackingEnd: capacity,
			}
		}
	}
	if instruction.Operation == IROpIndexAddr || instruction.Operation == IROpIndex {
		if len(instruction.Args) == 2 {
			if base := function.Value(instruction.Args[0]); base != nil {
				// The first flow pass can visit an index before its dynamic slice
				// descriptor has been installed. Reconstruct it here from the
				// saved state so the dominating len guard can refine the proof.
				if proof, proven := dynamicSliceProofForValueIR(base, analysis); proven {
					if observed := observedSliceLengthAtIR(function, base.ID, instruction); observed != nil {
						if before, exists := analysis.StateBeforeIR[instruction]; exists && dominatingSliceLengthIsNonZeroIR(function, base.ID, instruction, before) {
							observedRange := intersectRange(rangeOfValueIR(function, observed.ID, before), proof.Length)
							if observedRange.Min != nil && observedRange.Max != nil && observedRange.Max.Cmp(big.NewInt(1)) >= 0 && observedRange.Min.Cmp(big.NewInt(1)) < 0 {
								observedRange.Min = big.NewInt(1)
							}
							if observedRange.Min != nil && observedRange.Max != nil && observedRange.Min.Cmp(observedRange.Max) <= 0 {
								setRangeIR(&before, observed, observedRange)
								analysis.StateBeforeIR[instruction] = snapshotFlowStateIR(&before)
								state = before
							}
						}
					}
					refreshSliceIndexProofsIR(base, proof, analysis)
				}
			}
			index := function.Value(instruction.Args[1])
			if index != nil {
				valueRange := rangeOfValueIR(function, index.ID, state)
				proven := analysis.IndexProofsIR[instruction] || analysis.IndexValueProofsIR[instruction] ||
					proveIndexIR(function, instruction.Args[0], index.ID, valueRange, sizes, analysis)
				if !proven && instruction.Block != nil && indexLessThanLenAtIR(function, index.ID, instruction.Args[0], instruction.Block) {
					if c, isConst := constantInt64IR(function, index.ID); isConst && c >= 0 {
						valueRange = exactRange(big.NewInt(c))
						proven = true
					} else if valueRange.Min != nil && valueRange.Min.Sign() >= 0 {
						proven = true
					}
				}
				if !proven {
					if rangeIndex, ok := rangeIndexInductionRangeIR(function, instruction, instruction.Args[0], index.ID, analysis, state); ok {
						valueRange = rangeIndex
						setRangeIR(&state, index, rangeIndex)
						analysis.StateBeforeIR[instruction] = snapshotFlowStateIR(&state)
						proven = true
					} else if rtlRange, ok := rightToLeftArrayCursorRangeIR(function, instruction, instruction.Args[0], index.ID, state); ok {
						valueRange = rtlRange
						proven = true
					} else if constArrRange, ok := constantArrayElementIndexRangeIR(function, instruction, instruction.Args[0], index.ID, analysis, state); ok {
						valueRange = constArrRange
						proven = true
					} else if rtRange, ok := runtimeCheckedSliceIndexRangeIR(function, instruction.Args[0], index.ID, analysis); ok {
						valueRange = rtRange
						proven = true
					}
				}
				if instruction.Operation == IROpIndexAddr {
					analysis.IndexRangesIR[instruction] = copyRange(valueRange)
				}
				if proven {
					if instruction.Operation == IROpIndexAddr {
						analysis.IndexProofsIR[instruction] = true
					} else {
						analysis.IndexValueProofsIR[instruction] = true
					}
				}
			}
		}
	}
	if instruction.Operation == IROpCall && instruction.Call != nil && instruction.Call.Builtin == "append" {
		if proof, ok := dynamicAppendProofForCallIR(function, instruction, analysis); ok {
			analysis.DynamicAppendBoundsIR[instruction] = proof
		}
	}
	if instruction.Operation == IROpSlice {
		if value := function.Value(instruction.ID); value != nil {
			if proof, ok := dynamicSliceProofIRAt(value, state, analysis, sizes); ok {
				analysis.DynamicSliceBoundsIR[instruction] = proof
			} else if proof, ok := ensureDynamicSliceBoundsIR(instruction, analysis); ok {
				analysis.DynamicSliceBoundsIR[instruction] = proof
			}
		}
	}
	if instruction.Operation == IROpUnOp && instruction.Token == token.MUL && len(instruction.Args) == 1 {
		proven := proveDereferenceIR(function, instruction.Args[0], state, sizes, instruction.Type)
		analysis.SafeDereferencesIR[instruction] = proven
		if proven {
			operand := function.Value(instruction.Args[0])
			if operand != nil && operand.Def != nil && operand.Def.Operation == IROpFieldAddr {
				if access, planned := analysis.KernelFieldsIR[operand.Def]; planned {
					// Semantic validation visits the scalar load, while the
					// projection plan belongs to its FieldAddr. Mirror the plan
					// only after the dereference proof succeeds so nullable and
					// fabricated kernel pointers still fail closed.
					analysis.KernelFieldsIR[instruction] = access
				}
			}
		}
	}
	if instruction.Operation == IROpMakeSlice && len(instruction.Args) == 2 {
		if value := function.Value(instruction.ID); value != nil {
			if sliceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice); ok && isScratchpadSliceElementType(sliceType.Elem()) {
				capID := instruction.Args[1]
				if capID == NoValue {
					capID = instruction.Args[0]
				}
				capacityRange := rangeOfValueIR(function, capID, state)
				stride := sizes.Sizeof(sliceType.Elem())
				if stride <= 0 {
					if isStringType(sliceType.Elem()) {
						stride = 16
					} else if isByteSliceType(sliceType.Elem()) {
						stride = 24
					}
				}
				if stride >= 0 {
					elemStride := max(int64(1), stride)
					if bound, ok := makeSliceCapacityBoundIR(function, capID, analysis, state, make(map[ValueID]bool)); ok && bound >= 0 {
						if bound <= maxScratchpadValueSize/elemStride && (capacityRange.Min == nil || capacityRange.Min.Sign() >= 0) {
							analysis.MakeSliceBoundsIR[instruction] = bound
						}
					} else if capacityRange.Min != nil && capacityRange.Max != nil && capacityRange.Min.Sign() >= 0 && capacityRange.Max.IsInt64() {
						maxCap := maxStackBytes / elemStride
						if _, isConstCap := constantInt64IR(function, capID); isConstCap {
							maxCap = maxScratchpadValueSize / elemStride
						} else if _, isAffineCap := affineUpperBoundIR(function, capID, make(map[ValueID]bool)); isAffineCap {
							maxCap = maxScratchpadValueSize / elemStride
						}
						if capacityRange.Max.Int64() <= maxCap {
							analysis.MakeSliceBoundsIR[instruction] = capacityRange.Max.Int64()
						}
					} else if function.PkgPath != "" && function.PkgPath != analysis.PackagePath &&
						(capacityRange.Min == nil || capacityRange.Min.Sign() >= 0) {
						// Capped dynamic scratchpad allocation (1024 B) for hydrated stdlib
						// helpers (bytes.Repeat, slices.Grow, sha3.SumSHAKE*, etc.) while
						// keeping root CompileFile DynamicSliceMakeRejected intact.
						capped := int64(1024) / elemStride
						if capped > 0 {
							analysis.MakeSliceBoundsIR[instruction] = capped
						}
					}
				}
			}
		}
	}
	if instruction.Operation == IROpFieldAddr && len(instruction.Args) == 1 {
		base := function.Value(instruction.Args[0])
		pointer, known := state.Pointers[instruction.Args[0]]
		if known && base != nil && pointer.Kind == pointerKernel {
			access, err := planKernelFieldAccessIR(instruction, pointer.Kernel, analysis.PackagePath)
			if err == nil {
				analysis.KernelFieldsIR[instruction] = access
			}
		}
	}
}

func dominatingSliceLengthIsNonZeroIR(function *FunctionIR, slice ValueID, at *InstructionIR, state flowStateIR) bool {
	if function == nil || slice == NoValue || at == nil {
		return false
	}
	for _, candidate := range function.Values {
		if candidate == nil || candidate.Def == nil || candidate.Def.Operation != IROpCall || candidate.Def.Call == nil ||
			candidate.Def.Call.Builtin != "len" || len(candidate.Def.Call.Args) != 1 || candidate.Def.Call.Args[0] != slice ||
			!instructionDominatedByIR(candidate.Def, at) {
			continue
		}
		if state.NonZero[candidate.ID] {
			return true
		}
		valueRange := rangeOfValueIR(function, candidate.ID, state)
		if valueRange.Min != nil && (valueRange.Min.Sign() > 0 || valueRange.Max != nil && valueRange.Max.Sign() < 0) {
			return true
		}
	}
	return false
}

func dynamicAppendProofForCallIR(function *FunctionIR, call *InstructionIR, analysis *functionAnalysis) (dynamicAppendProofIR, bool) {
	if function == nil || call == nil || call.Operation != IROpCall || call.Call == nil ||
		call.Call.Builtin != "append" || len(call.Call.Args) < 2 || analysis == nil {
		return dynamicAppendProofIR{}, false
	}
	if _, fixed := staticAppendLayoutForLowerIR(function, call); fixed {
		return dynamicAppendProofIR{}, false
	}
	baseValue := function.Value(call.Call.Args[0])
	base, ok := dynamicSliceProofForValueIR(baseValue, analysis)
	if !ok && baseValue != nil && baseValue.IsNil() {
		// Zero-cap idiomatic cloning: append([]T(nil), s...) / bytes.Clone / slices.Clone.
		if sliceType, isSlice := types.Unalias(baseValue.Type).Underlying().(*types.Slice); isSlice && isScratchpadSliceElementType(sliceType.Elem()) {
			zero := exactRange(new(big.Int))
			base = dynamicSliceProofIR{
				Backing: call.ID, Element: sliceType.Elem(),
				Low: copyRange(zero), Length: copyRange(zero), Capacity: copyRange(zero),
				CapacityUpper: 0, StartOffset: copyRange(zero), BackingEnd: copyRange(zero),
			}
			ok = true
		}
	}
	if !ok || !isScratchpadSliceElementType(base.Element) || base.Length.Min == nil || base.Length.Max == nil ||
		base.Capacity.Min == nil || base.Capacity.Max == nil || base.CapacityUpper < 0 {
		return dynamicAppendProofIR{}, false
	}
	appendSize := int64(len(call.Call.Args) - 1)
	proof := dynamicAppendProofIR{Base: base}
	if len(call.Call.Args) == 2 {
		value := function.Value(call.Call.Args[1])
		if value == nil {
			return dynamicAppendProofIR{}, false
		}
		if isByteType(base.Element) && isStringType(value.Type) {
			if value.IsConst() && value.Const != nil && value.Const.Kind() == constant.String {
				s := constant.StringVal(value.Const)
				if len(s) == 0 {
					return dynamicAppendProofIR{}, false
				}
				proof.FromString = true
				proof.StringVal = s
				appendSize = int64(len(s))
			} else if bound, bounded := boundedStringLengthIR(value, analysis, make(map[*ValueIR]bool)); bounded && bound > 0 {
				proof.FromString = true
				appendSize = bound
			}
		} else if sourceType, isSlice := types.Unalias(value.Type).Underlying().(*types.Slice); isSlice {
			if !types.Identical(types.Unalias(sourceType.Elem()), types.Unalias(base.Element)) {
				return dynamicAppendProofIR{}, false
			}
			if source, static := staticSliceLayoutOfIR(function, value, make(map[ValueID]bool)); static && isScratchpadSliceElementType(source.Element) && source.Backing != base.Backing {
				proof.Source = source
				proof.FromSlice = true
				appendSize = source.Length
			} else if srcProof, srcOK := dynamicSliceProofForValueIR(value, analysis); srcOK && srcProof.CapacityUpper > 0 {
				// Support in-place shrinking slices.Delete: append(s[:i], s[j:]...)
				// where both share the same backing and i + (len(s)-j) <= cap(s), as well
				// as zero-cap cloning append([]T(nil), s...) / append(s[:0:0], s...).
				if srcProof.Backing == base.Backing && base.CapacityUpper > 0 {
					proof.FromSlice = true
					appendSize = srcProof.CapacityUpper
				} else if base.CapacityUpper == 0 {
					proof.FromSlice = true
					appendSize = srcProof.CapacityUpper
				} else {
					return dynamicAppendProofIR{}, false
				}
			} else {
				return dynamicAppendProofIR{}, false
			}
		}
	}
	if !proof.FromSlice && !proof.FromString {
		for _, id := range call.Call.Args[1:] {
			value := function.Value(id)
			if value == nil {
				return dynamicAppendProofIR{}, false
			}
			if _, isSlice := types.Unalias(value.Type).Underlying().(*types.Slice); isSlice ||
				!isScratchpadSliceElementType(value.Type) || !types.AssignableTo(value.Type, base.Element) {
				return dynamicAppendProofIR{}, false
			}
		}
	}
	if appendSize <= 0 {
		return dynamicAppendProofIR{}, false
	}
	resultLength := addExactRanges(base.Length, exactRange(big.NewInt(appendSize)))
	if resultLength.Min == nil || resultLength.Max == nil || base.Length.Min.Sign() < 0 || base.Capacity.Min.Sign() < 0 {
		return dynamicAppendProofIR{}, false
	}
	// Zero-cap idiomatic cloning (append([]T(nil), s...) / append(s[:0:0], s...)):
	// allocate a fresh scratchpad backing sized to appendSize (up to 1024 B).
	if base.CapacityUpper == 0 {
		stride := int64(1)
		if analysis.Sizes != nil {
			if s := analysis.Sizes.Sizeof(base.Element); s > 0 {
				stride = s
			}
		}
		if appendSize > maxScratchpadValueSize/stride {
			return dynamicAppendProofIR{}, false
		}
		result := base
		result.Backing = call.ID
		result.Length = integerRange{Min: new(big.Int), Max: big.NewInt(appendSize)}
		result.Capacity = exactRange(big.NewInt(appendSize))
		result.CapacityUpper = appendSize
		result.BackingEnd = exactRange(big.NewInt(appendSize))
		proof.AppendSize = appendSize
		proof.Result = result
		return proof, true
	}
	if resultLength.Max.Cmp(base.Capacity.Min) > 0 || !resultLength.Max.IsInt64() || resultLength.Max.Int64() > base.CapacityUpper {
		// Allow runtime-checked bounded append when the base slice has fixed
		// backing capacity > 0, does not statically always overflow, and is not
		// a make([]T, n) with len == cap.
		if base.Backing == NoValue || base.CapacityUpper <= 0 || base.CapacityUpper > 256 ||
			base.Capacity.Max == nil || resultLength.Min.Cmp(base.Capacity.Max) > 0 {
			return dynamicAppendProofIR{}, false
		}
		if baseValue != nil && baseValue.Def != nil && baseValue.Def.Operation == IROpMakeSlice &&
			len(baseValue.Def.Args) >= 2 && baseValue.Def.Args[0] == baseValue.Def.Args[1] {
			return dynamicAppendProofIR{}, false
		}
		proof.NeedsCapCheck = true
		clampedMax := big.NewInt(base.CapacityUpper)
		if resultLength.Max.Cmp(clampedMax) < 0 {
			clampedMax = new(big.Int).Set(resultLength.Max)
		}
		if base.Capacity.Max.Cmp(clampedMax) < 0 {
			clampedMax = new(big.Int).Set(base.Capacity.Max)
		}
		resultLength = integerRange{Min: new(big.Int).Set(resultLength.Min), Max: clampedMax}
	}
	result := base
	result.Length = resultLength
	proof.AppendSize = appendSize
	proof.Result = result
	return proof, true
}

func sliceProofForValueIR(value *ValueIR, proofs map[*ValueIR]dynamicSliceProofIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	if value == nil {
		return dynamicSliceProofIR{}, false
	}
	if proof, ok := proofs[value]; ok {
		return proof, true
	}
	if analysis != nil {
		return dynamicSliceProofForValueIR(value, analysis)
	}
	return dynamicSliceProofIR{}, false
}

func dynamicSliceProofIRAt(value *ValueIR, state flowStateIR, analysis *functionAnalysis, sizes types.Sizes) (dynamicSliceProofIR, bool) {
	if value == nil || value.Function == nil || value.Def == nil || value.Def.Operation != IROpSlice || len(value.Def.Args) < 4 {
		return dynamicSliceProofIR{}, false
	}
	baseValue := value.Function.Value(value.Def.Args[0])
	base, ok := sliceProofForValueIR(baseValue, analysis.ParameterSliceProofsIR, analysis)
	if !ok && baseValue != nil && sliceFeedsStringConversionIR(value) {
		if ptr, isPtr := types.Unalias(baseValue.Type).Underlying().(*types.Pointer); isPtr {
			if arr, isArr := types.Unalias(ptr.Elem()).Underlying().(*types.Array); isArr && arr.Len() > 0 {
				n := big.NewInt(arr.Len())
				base = dynamicSliceProofIR{
					Backing:       baseValue.ID,
					Element:       arr.Elem(),
					Low:           exactRange(new(big.Int)),
					Length:        exactRange(n),
					Capacity:      exactRange(n),
					CapacityUpper: arr.Len(),
					StartOffset:   exactRange(new(big.Int)),
					BackingEnd:    exactRange(n),
				}
				ok = true
			}
		}
	}
	if !ok || base.Length.Min == nil || base.Capacity.Min == nil {
		return dynamicSliceProofIR{}, false
	}
	low, high, maximum := exactRange(new(big.Int)), copyRange(base.Length), copyRange(base.Capacity)
	if value.Def.Args[1] != NoValue {
		low = rangeOfValueIR(value.Function, value.Def.Args[1], state)
	}
	if value.Def.Args[2] != NoValue {
		high = rangeOfValueIR(value.Function, value.Def.Args[2], state)
	}
	if value.Def.Args[3] != NoValue {
		maximum = rangeOfValueIR(value.Function, value.Def.Args[3], state)
	}
	if low.Min == nil || low.Max == nil || high.Min == nil || high.Max == nil || maximum.Min == nil || maximum.Max == nil || low.Min.Sign() < 0 || high.Max.Cmp(base.Length.Min) > 0 || maximum.Max.Cmp(base.Capacity.Min) > 0 || high.Min.Cmp(low.Max) < 0 || maximum.Min.Cmp(high.Max) < 0 {
		// Runtime-checked subslicing on proven fixed-backing slices: keep
		// statically out-of-bounds constants and local-stack dynamic low offsets
		// rejected while allowing packet/parameter slices and string-conversion
		// slices to lower with runtime bounds checks.
		if base.Backing == NoValue || base.CapacityUpper <= 0 {
			return dynamicSliceProofIR{}, false
		}
		if baseValue != nil && baseValue.Def != nil && baseValue.Def.Operation == IROpMakeSlice {
			return dynamicSliceProofIR{}, false
		}
		lowConst, hasLowConst := int64(0), value.Def.Args[1] == NoValue
		if !hasLowConst {
			lowConst, hasLowConst = constantInt64IR(value.Function, value.Def.Args[1])
		}
		if hasLowConst && (lowConst < 0 || lowConst > base.CapacityUpper) {
			return dynamicSliceProofIR{}, false
		}
		highConst, hasHighConst := int64(0), false
		if value.Def.Args[2] != NoValue {
			highConst, hasHighConst = constantInt64IR(value.Function, value.Def.Args[2])
			if hasHighConst && (highConst < 0 || highConst > base.CapacityUpper) {
				return dynamicSliceProofIR{}, false
			}
			if hasLowConst && hasHighConst && lowConst > highConst {
				return dynamicSliceProofIR{}, false
			}
		}
		if !hasLowConst && !sliceFeedsStringConversionIR(value) {
			// Preserve DynamicResliceLowOffsetRejected on direct local fixed-array slicing
			// (e.g. arr[low:8]) while allowing reslicing of slice values (s[i:]).
			if baseValue != nil {
				if _, isPtr := types.Unalias(baseValue.Type).Underlying().(*types.Pointer); isPtr {
					return dynamicSliceProofIR{}, false
				}
			}
		}
		capMax := big.NewInt(base.CapacityUpper)
		remMax := base.CapacityUpper
		if hasLowConst {
			low = exactRange(big.NewInt(lowConst))
			remMax = base.CapacityUpper - lowConst
		} else {
			low = integerRange{Min: new(big.Int), Max: new(big.Int).Set(capMax)}
		}
		if hasHighConst {
			high = exactRange(big.NewInt(highConst))
			if highConst < remMax {
				remMax = highConst
			}
		} else {
			high = integerRange{Min: new(big.Int), Max: new(big.Int).Set(capMax)}
		}
		remBig := big.NewInt(remMax)
		element := base.Element
		if element == nil {
			slice, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
			if !ok {
				return dynamicSliceProofIR{}, false
			}
			element = slice.Elem()
		}
		if sizes.Sizeof(element) <= 0 {
			return dynamicSliceProofIR{}, false
		}
		start := addExactRanges(base.StartOffset, low)
		return dynamicSliceProofIR{
			Backing:       base.Backing,
			Element:       element,
			Low:           low,
			Length:        integerRange{Min: new(big.Int), Max: new(big.Int).Set(remBig)},
			Capacity:      integerRange{Min: new(big.Int), Max: new(big.Int).Set(remBig)},
			CapacityUpper: remMax,
			StartOffset:   start,
			BackingEnd:    copyRange(base.BackingEnd),
		}, true
	}
	element := base.Element
	if element == nil {
		slice, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
		if !ok {
			return dynamicSliceProofIR{}, false
		}
		element = slice.Elem()
	}
	stride := sizes.Sizeof(element)
	if stride <= 0 {
		return dynamicSliceProofIR{}, false
	}
	length := integerRange{Min: new(big.Int).Sub(high.Min, low.Max), Max: new(big.Int).Sub(high.Max, low.Min)}
	capacity := integerRange{Min: new(big.Int).Sub(maximum.Min, low.Max), Max: new(big.Int).Sub(maximum.Max, low.Min)}
	if length.Min.Sign() < 0 || capacity.Min.Sign() < 0 || !capacity.Max.IsInt64() || capacity.Max.Int64() > base.CapacityUpper {
		return dynamicSliceProofIR{}, false
	}
	start := addExactRanges(base.StartOffset, low)
	return dynamicSliceProofIR{Backing: base.Backing, Element: element, Low: low, Length: length, Capacity: capacity, CapacityUpper: base.CapacityUpper, StartOffset: start, BackingEnd: copyRange(base.BackingEnd)}, true
}

func proveDereferenceIR(function *FunctionIR, id ValueID, state flowStateIR, sizes types.Sizes, typ types.Type) bool {
	pointer, ok := state.Pointers[id]
	if !ok {
		return false
	}
	switch pointer.Kind {
	case pointerStack:
		if pointer.Allocation == NoValue && !pointer.ExternalStack || pointer.Offset.Min == nil || pointer.Offset.Max == nil || pointer.Offset.Min.Sign() < 0 || pointer.Extent <= 0 || pointer.AllocationExtent <= 0 {
			return false
		}
		return new(big.Int).Add(pointer.Offset.Max, big.NewInt(pointer.Extent)).Cmp(big.NewInt(pointer.AllocationExtent)) <= 0
	case pointerMapValue:
		return !pointer.Invalidated && (state.NonNil[id] || pointer.Origin != NoValue && state.NonNil[pointer.Origin])
	case pointerKernel:
		return pointer.Kernel != nil && (state.NonNil[id] || pointer.Origin != NoValue && state.NonNil[pointer.Origin])
	case pointerOwnedObject:
		return (state.NonNil[id] || pointer.Origin != NoValue && state.NonNil[pointer.Origin]) && pointer.Offset.Min != nil && pointer.Offset.Max != nil && pointer.Offset.Min.Sign() >= 0 && pointer.Extent > 0 && new(big.Int).Add(pointer.Offset.Max, big.NewInt(pointer.Extent)).Cmp(big.NewInt(pointer.AllocationExtent)) <= 0
	case pointerArena:
		return !pointer.Invalidated && (state.NonNil[id] || pointer.Origin != NoValue && state.NonNil[pointer.Origin]) && pointer.Offset.Min != nil && pointer.Offset.Max != nil && pointer.Offset.Min.Sign() >= 0 && pointer.Extent > 0 && new(big.Int).Add(pointer.Offset.Max, big.NewInt(pointer.Extent)).Cmp(big.NewInt(pointer.AllocationExtent)) <= 0
	case pointerGlobalData:
		if pointer.Global != nil && sizes != nil && typ != nil && sizes.Sizeof(typ) == 0 {
			return true
		}
		return pointer.Global != nil && pointer.Offset.Min != nil && pointer.Offset.Max != nil && pointer.Offset.Min.Sign() >= 0 && pointer.Extent > 0 && new(big.Int).Add(pointer.Offset.Max, big.NewInt(pointer.Extent)).Cmp(big.NewInt(pointer.AllocationExtent)) <= 0
	}
	_ = function
	return false
}

func arenaAllocationPointerFactIR(function *FunctionIR, instruction *InstructionIR, packagePath string, sizes types.Sizes) (pointerFactIR, bool) {
	if function == nil || instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
		!isArenaResourceMethod(instruction.Call, packagePath) || len(instruction.Call.Args) == 0 {
		return pointerFactIR{}, false
	}
	method := arenaCallMethodName(instruction.Call)
	if method != "Alloc" && method != "AllocPages" {
		return pointerFactIR{}, false
	}
	receiver := function.Value(instruction.Call.Args[0])
	global := arenaGlobalFromValue(function, instruction.Call.Args[0])
	if receiver == nil || global == nil {
		return pointerFactIR{}, false
	}
	kind, ok := mapResourceType(global.Type, packagePath)
	if !ok || kind.Kind != ebpf.Arena {
		return pointerFactIR{}, false
	}
	pointer, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer)
	if !ok || sizes == nil {
		return pointerFactIR{}, false
	}
	element := pointer.Elem()
	size := sizes.Sizeof(element)
	if size <= 0 {
		return pointerFactIR{}, false
	}
	pages := int64(1)
	if method == "AllocPages" {
		if len(instruction.Call.Args) != 2 {
			return pointerFactIR{}, false
		}
		pagesValue, constant := constantInt64IR(function, instruction.Call.Args[1])
		if !constant || pagesValue <= 0 || pagesValue > int64(^uint64(0)>>1)/4096 {
			return pointerFactIR{}, false
		}
		pages = pagesValue
	}
	pageExtent := pages * 4096
	if size > pageExtent {
		return pointerFactIR{}, false
	}
	return pointerFactIR{
		Kind: pointerArena, Origin: instruction.ID, AllocationExtent: pageExtent,
		Offset: exactRange(new(big.Int)), Extent: size, Alignment: max(1, int(sizes.Alignof(element))),
	}, true
}

func invalidateArenaPointerForCallIR(state *flowStateIR, call *CallCommonIR, packagePath string) {
	if state == nil || state.Function == nil || call == nil || len(call.Args) < 2 ||
		!isArenaResourceMethod(call, packagePath) || arenaCallMethodName(call) != "Free" {
		return
	}
	value := state.Function.Value(call.Args[1])
	if value == nil {
		return
	}
	pointer, ok := state.Pointers[value.ID]
	if !ok || pointer.Kind != pointerArena {
		return
	}
	origin := pointer.Origin
	for id, candidate := range state.Pointers {
		if candidate.Kind == pointerArena && (id == value.ID || origin != NoValue && candidate.Origin == origin) {
			candidate.Invalidated = true
			setFlowPointerIR(state, id, candidate)
			deleteFlowNonNilIR(state, id)
			if candidate.Origin != NoValue {
				deleteFlowNonNilIR(state, candidate.Origin)
			}
		}
	}
}

func rangeOfValueIR(function *FunctionIR, id ValueID, state flowStateIR) integerRange {
	if id == NoValue || function == nil {
		return integerRange{Min: new(big.Int), Max: new(big.Int)}
	}
	value := function.Value(id)
	if value == nil {
		return integerRange{}
	}
	if value.IsConst() && value.Const != nil && value.Const.Kind() == constant.Int {
		if integer, ok := new(big.Int).SetString(value.Const.ExactString(), 0); ok {
			return exactRange(integer)
		}
	}
	if known, ok := state.Ranges[id]; ok {
		if known.Min == nil || known.Max == nil {
			return integerRange{}
		}
		return known
	}
	return fullRange(value.Type)
}

func cowUnique[K comparable, V any](shared *uint8, bit uint8, m *map[K]V) {
	if *shared&bit != 0 {
		*m = maps.Clone(*m)
		*shared &^= bit
	}
}

func cowDelete[K comparable, V any](shared *uint8, bit uint8, m *map[K]V, k K) {
	if _, exists := (*m)[k]; !exists {
		return
	}
	cowUnique(shared, bit, m)
	delete(*m, k)
}

func cowSetBool[K comparable](shared *uint8, bit uint8, m *map[K]bool, k K) {
	if (*m)[k] {
		return
	}
	cowUnique(shared, bit, m)
	if *m == nil {
		*m = make(map[K]bool)
	}
	(*m)[k] = true
}

func deleteFlowRangeIR(s *flowStateIR, id ValueID)         { cowDelete(&s.Shared, mir.FlowShareRanges, &s.Ranges, id) }
func deleteFlowOrderIR(s *flowStateIR, o valueOrderIR)     { cowDelete(&s.Shared, mir.FlowShareOrders, &s.Orders, o) }
func deleteFlowNonZeroIR(s *flowStateIR, id ValueID)       { cowDelete(&s.Shared, mir.FlowShareNonZero, &s.NonZero, id) }
func deleteFlowPointerIR(s *flowStateIR, id ValueID)       { cowDelete(&s.Shared, mir.FlowSharePointers, &s.Pointers, id) }
func deleteFlowNonNilIR(s *flowStateIR, id ValueID)        { cowDelete(&s.Shared, mir.FlowShareNonNil, &s.NonNil, id) }
func deleteFlowMemoryIR(s *flowStateIR, l memoryLocationIR) { cowDelete(&s.Shared, mir.FlowShareMemory, &s.Memory, l) }
func deleteFlowNonZeroMemoryIR(s *flowStateIR, l memoryLocationIR) {
	cowDelete(&s.Shared, mir.FlowShareNonZeroMemory, &s.NonZeroMemory, l)
}
func deleteFlowInvalidMemoryIR(s *flowStateIR, id ValueID) {
	cowDelete(&s.Shared, mir.FlowShareInvalidMemory, &s.InvalidMemory, id)
}

func setRangeIR(state *flowStateIR, value *ValueIR, valueRange integerRange) {
	if state == nil || value == nil || valueRange.Min == nil || valueRange.Max == nil {
		return
	}
	valueRange = clampRange(valueRange, value.Type)
	if equalRange(valueRange, fullRange(value.Type)) {
		deleteFlowRangeIR(state, value.ID)
		return
	}
	if existing, ok := state.Ranges[value.ID]; ok && equalRange(existing, valueRange) {
		return
	}
	cowUnique(&state.Shared, mir.FlowShareRanges, &state.Ranges)
	if state.Ranges == nil {
		state.Ranges = make(map[ValueID]integerRange)
	}
	state.Ranges[value.ID] = valueRange
}

func setFlowOrderIR(s *flowStateIR, o valueOrderIR)   { cowSetBool(&s.Shared, mir.FlowShareOrders, &s.Orders, o) }
func setFlowNonZeroIR(s *flowStateIR, id ValueID)     { cowSetBool(&s.Shared, mir.FlowShareNonZero, &s.NonZero, id) }
func setFlowNonNilIR(s *flowStateIR, id ValueID)      { cowSetBool(&s.Shared, mir.FlowShareNonNil, &s.NonNil, id) }
func setFlowNonZeroMemoryIR(s *flowStateIR, l memoryLocationIR) {
	cowSetBool(&s.Shared, mir.FlowShareNonZeroMemory, &s.NonZeroMemory, l)
}
func setFlowInvalidMemoryIR(s *flowStateIR, id ValueID) {
	cowSetBool(&s.Shared, mir.FlowShareInvalidMemory, &s.InvalidMemory, id)
}

func setFlowPointerIR(state *flowStateIR, id ValueID, fact pointerFactIR) {
	if existing, ok := state.Pointers[id]; ok && equalPointerFactIR(existing, fact) {
		return
	}
	cowUnique(&state.Shared, mir.FlowSharePointers, &state.Pointers)
	if state.Pointers == nil {
		state.Pointers = make(map[ValueID]pointerFactIR)
	}
	state.Pointers[id] = fact
}

func setFlowMemoryIR(state *flowStateIR, loc memoryLocationIR, r integerRange) {
	if existing, ok := state.Memory[loc]; ok && equalRange(existing, r) {
		return
	}
	cowUnique(&state.Shared, mir.FlowShareMemory, &state.Memory)
	if state.Memory == nil {
		state.Memory = make(map[memoryLocationIR]integerRange)
	}
	state.Memory[loc] = r
}

func binaryRangeIR(instruction *InstructionIR, state flowStateIR) integerRange {
	if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil || len(instruction.Args) != 2 {
		return integerRange{}
	}
	function := instruction.Block.Function
	if isComparison(instruction.Token) {
		return fullRange(instruction.Type)
	}
	left, right := rangeOfValueIR(function, instruction.Args[0], state), rangeOfValueIR(function, instruction.Args[1], state)
	switch instruction.Token {
	case token.ADD:
		return addRanges(left, right, instruction.Type)
	case token.SUB:
		return subtractRanges(left, right, instruction.Type)
	case token.MUL:
		return multiplyRanges(left, right, instruction.Type)
	case token.QUO:
		if lv, _, lok := valFromRange(left); lok && left.Min.Sign() >= 0 {
			if rv, _, rok := valFromRange(right); rok && right.Min.Sign() > 0 {
				return rangeFromUint(lv.UMin/rv.UMax, lv.UMax/rv.UMin)
			}
		}
	case token.AND:
		lv, _, lok := valFromRange(left)
		rv, _, rok := valFromRange(right)
		if lok && rok && left.Min.Sign() >= 0 && right.Min.Sign() >= 0 {
			if res, err := lv.ALU(asm.And, rv, false); err == nil {
				return clampRange(rangeFromUint(res.UMin, res.UMax), instruction.Type)
			}
		}
		for _, operand := range instruction.Args {
			if c, ok := constantInt64IR(function, operand); ok && c >= 0 {
				return clampRange(rangeFromUint(0, uint64(c)), instruction.Type)
			}
		}
	case token.SHR:
		if !isSigned(instruction.Type) {
			if rv, _, rok := valFromRange(right); rok && right.Min.Sign() >= 0 && rv.UMin < 64 {
				shift := uint(rv.UMin)
				if shift == 1 && rv.UMax == 1 {
					if midRange, ok := unsignedMidpointRangeIR(function, instruction, state); ok {
						return midRange
					}
				}
				_, fullMax, _, _, _, ok := scalarBounds(instruction.Type)
				if ok {
					upper := fullMax
					if lv, _, lok := valFromRange(left); lok && left.Min.Sign() >= 0 && lv.UMax < upper {
						upper = lv.UMax
					}
					return rangeFromUint(0, upper>>shift)
				}
			}
		}
	}
	return fullRange(instruction.Type)
}

func unsignedMidpointRangeIR(fn *FunctionIR, shr *InstructionIR, state flowStateIR) (integerRange, bool) {
	if fn == nil || shr == nil || shr.Block == nil || len(shr.Args) != 2 {
		return integerRange{}, false
	}
	lhs := fn.Value(shr.Args[0])
	for lhs != nil && lhs.Def != nil && lhs.Def.Operation == IROpConvert && len(lhs.Def.Args) == 1 && isInteger(lhs.Type) {
		lhs = fn.Value(lhs.Def.Args[0])
	}
	if lhs == nil || lhs.Def == nil || lhs.Def.Operation != IROpBinOp || lhs.Def.Token != token.ADD || len(lhs.Def.Args) != 2 {
		return integerRange{}, false
	}
	aID, bID := lhs.Def.Args[0], lhs.Def.Args[1]
	aRange, bRange := rangeOfValueIR(fn, aID, state), rangeOfValueIR(fn, bID, state)
	av, _, aok := valFromRange(aRange)
	bv, _, bok := valFromRange(bRange)
	if !aok || !bok || aRange.Min.Sign() < 0 || bRange.Min.Sign() < 0 {
		return integerRange{}, false
	}
	if (av.UMax < bv.UMax || strictLessDominatingIR(fn, aID, bID, shr.Block)) && bv.UMax > 0 && av.UMin <= bv.UMax-1 {
		return rangeFromUint(av.UMin, bv.UMax-1), true
	}
	if (bv.UMax < av.UMax || strictLessDominatingIR(fn, bID, aID, shr.Block)) && av.UMax > 0 && bv.UMin <= av.UMax-1 {
		return rangeFromUint(bv.UMin, av.UMax-1), true
	}
	return integerRange{}, false
}

func strictLessDominatingIR(fn *FunctionIR, loID, hiID ValueID, atBlock *BlockIR) bool {
	if fn == nil || atBlock == nil || loID == NoValue || hiID == NoValue {
		return false
	}
	for cur := atBlock; cur != nil && cur.Idom != nil; cur = cur.Idom {
		dom := cur.Idom
		if len(dom.Instructions) == 0 || len(cur.Predecessors) != 1 || cur.Predecessors[0] != dom {
			continue
		}
		term := dom.Instructions[len(dom.Instructions)-1]
		if term == nil || term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
			continue
		}
		cond := fn.Value(term.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			continue
		}
		op := cond.Def.Token
		if cur == term.Targets[1] {
			op = inverseComparison(op)
		}
		x, y := cond.Def.Args[0], cond.Def.Args[1]
		if (op == token.LSS && x == loID && y == hiID) || (op == token.GTR && x == hiID && y == loID) {
			return true
		}
	}
	return false
}

func recordComparisonOrderIR(state *flowStateIR, function *FunctionIR, id ValueID, truth bool) {
	if state == nil || function == nil {
		return
	}
	value := function.Value(id)
	if value == nil || value.Def == nil || value.Def.Operation != IROpBinOp || len(value.Def.Args) != 2 || !isComparison(value.Def.Token) {
		return
	}
	x, y, op := value.Def.Args[0], value.Def.Args[1], value.Def.Token
	add := func(left, right ValueID) { setFlowOrderIR(state, valueOrderIR{Left: left, Right: right}) }
	recordPlusOneLE := func(smaller, larger ValueID) {
		// Rule B4: strict inequality `smaller < larger` implies `smaller + 1 <= larger`.
		for _, cand := range function.Values {
			if cand == nil || cand.Def == nil || cand.Def.Operation != IROpBinOp || cand.Def.Token != token.ADD || len(cand.Def.Args) != 2 {
				continue
			}
			a, b := cand.Def.Args[0], cand.Def.Args[1]
			if a == smaller {
				if c, ok := constantInt64IR(function, b); ok && c == 1 {
					add(cand.ID, larger)
				}
			} else if b == smaller {
				if c, ok := constantInt64IR(function, a); ok && c == 1 {
					add(cand.ID, larger)
				}
			}
		}
		// If smaller is itself `base + 1`, then `base < larger` -> `base <= larger`.
		if sv := function.Value(smaller); sv != nil && sv.Def != nil && sv.Def.Operation == IROpBinOp && sv.Def.Token == token.ADD && len(sv.Def.Args) == 2 {
			if c, ok := constantInt64IR(function, sv.Def.Args[1]); ok && c == 1 {
				add(sv.Def.Args[0], larger)
			} else if c, ok := constantInt64IR(function, sv.Def.Args[0]); ok && c == 1 {
				add(sv.Def.Args[1], larger)
			}
		}
	}
	if op == token.EQL && truth {
		add(x, y)
		add(y, x)
		return
	}
	if !truth {
		op = inverseComparison(op)
	}
	switch op {
	case token.LSS:
		add(x, y)
		recordPlusOneLE(x, y)
	case token.LEQ:
		add(x, y)
	case token.GTR:
		add(y, x)
		recordPlusOneLE(y, x)
	case token.GEQ:
		add(y, x)
	case token.NEQ:
		// Rule B4: after loop exit `i <= len(s)` and `if i == len(s) { return }`,
		// on the fallthrough edge `i != len(s)`, refine `i + 1 <= len(s)`.
		if state.Orders[valueOrderIR{Left: x, Right: y}] {
			recordPlusOneLE(x, y)
		}
		if state.Orders[valueOrderIR{Left: y, Right: x}] {
			recordPlusOneLE(y, x)
		}
	}
}

func refineConditionIR(state *flowStateIR, id ValueID, truth bool) {
	if state == nil || state.Function == nil || id == NoValue {
		return
	}
	function := state.Function
	if known, ok := constantFlowBoolIR(function, id); ok {
		if known != truth {
			state.Ranges = nil
			state.NonZero = nil
			state.Shared &^= mir.FlowShareRanges | mir.FlowShareNonZero
		}
		return
	}
	value := function.Value(id)
	if value == nil {
		return
	}
	if truth && value.Def != nil && value.Def.Operation == IROpExtract && value.Def.FieldIdx == 1 && len(value.Def.Args) == 1 {
		tuple := function.Value(value.Def.Args[0])
		if tuple != nil && tuple.Def != nil && tuple.Def.Operation == IROpLookup && tuple.Def.CommaOk {
			for _, candidate := range function.Values {
				if candidate == nil || candidate.Def == nil || candidate.Def.Operation != IROpExtract ||
					candidate.Def.FieldIdx != 0 || len(candidate.Def.Args) != 1 || candidate.Def.Args[0] != tuple.ID {
					continue
				}
				setFlowNonNilIR(state, candidate.ID)
				if pointer, ok := state.Pointers[candidate.ID]; ok && pointer.Origin != NoValue {
					setFlowNonNilIR(state, pointer.Origin)
				}
			}
		}
	}
	if value.Def == nil {
		if isBool(value.Type) {
			if truth {
				setRangeIR(state, value, exactRange(big.NewInt(1)))
			} else {
				setRangeIR(state, value, exactRange(new(big.Int)))
			}
		}
		return
	}
	inst := value.Def
	if inst.Operation == IROpUnOp && inst.Token == token.NOT && len(inst.Args) == 1 {
		refineConditionIR(state, inst.Args[0], !truth)
		return
	}
	if inst.Operation != IROpBinOp || len(inst.Args) != 2 {
		return
	}
	if inst.Token == token.LAND || inst.Token == token.LOR {
		if inst.Token == token.LAND && truth {
			refineConditionIR(state, inst.Args[0], true)
			refineConditionIR(state, inst.Args[1], true)
			return
		}
		if inst.Token == token.LOR && !truth {
			refineConditionIR(state, inst.Args[0], false)
			refineConditionIR(state, inst.Args[1], false)
			return
		}
		left, right := snapshotFlowStateIR(state), snapshotFlowStateIR(state)
		if inst.Token == token.LAND {
			refineConditionIR(&left, inst.Args[0], false)
			refineConditionIR(&right, inst.Args[0], true)
			refineConditionIR(&right, inst.Args[1], false)
		} else {
			refineConditionIR(&left, inst.Args[0], true)
			refineConditionIR(&right, inst.Args[0], false)
			refineConditionIR(&right, inst.Args[1], true)
		}
		*state = joinFlowStatesIR(left, right, false)
		return
	}
	op := inst.Token
	if !truth {
		op = inverseComparison(op)
	}
	if !isComparison(op) {
		return
	}
	leftID, rightID := inst.Args[0], inst.Args[1]
	left, right := rangeOfValueIR(function, leftID, *state), rangeOfValueIR(function, rightID, *state)
	leftValue, rightValue := function.Value(leftID), function.Value(rightID)
	if leftValue == nil || rightValue == nil {
		return
	}
	if op == token.NEQ {
		if leftValue.IsNil() && isNilableIRType(rightValue.Type) {
			setFlowNonNilIR(state, rightID)
		}
		if rightValue.IsNil() && isNilableIRType(leftValue.Type) {
			setFlowNonNilIR(state, leftID)
		}
		markNonZero := func(val *ValueIR) {
			if val == nil {
				return
			}
			setFlowNonZeroIR(state, val.ID)
			for cur := val; cur != nil && cur.Def != nil && cur.Def.Operation == IROpConvert && len(cur.Def.Args) == 1; {
				src := function.Value(cur.Def.Args[0])
				if src == nil || !isInteger(src.Type) || !isInteger(cur.Type) {
					break
				}
				srcSigned, dstSigned := isSigned(src.Type), isSigned(cur.Type)
				srcWidth, dstWidth := scalarWidth(src.Type), scalarWidth(cur.Type)
				if !((srcSigned == dstSigned && dstWidth >= srcWidth) || (!srcSigned && dstSigned && dstWidth > srcWidth)) {
					break
				}
				setFlowNonZeroIR(state, src.ID)
				cur = src
			}
		}
		if isZeroRange(left) {
			markNonZero(rightValue)
		}
		if isZeroRange(right) {
			markNonZero(leftValue)
		}
	}
	_, leftConst := irConstantRange(leftValue)
	_, rightConst := irConstantRange(rightValue)
	if leftConst && !rightConst {
		op = reverseComparison(op)
		leftID, rightID, left, right = rightID, leftID, right, left
		leftConst, rightConst = rightConst, leftConst
	}
	propagateConvertRange := func(val *ValueIR, narrowed integerRange) {
		if val == nil || val.Def == nil || val.Def.Operation != IROpConvert || len(val.Def.Args) != 1 {
			return
		}
		src := function.Value(val.Def.Args[0])
		if src == nil || !isInteger(src.Type) || !isInteger(val.Type) {
			return
		}
		srcSigned, dstSigned := isSigned(src.Type), isSigned(val.Type)
		srcWidth, dstWidth := scalarWidth(src.Type), scalarWidth(val.Type)
		lossless := (srcSigned == dstSigned && dstWidth >= srcWidth) || (!srcSigned && dstSigned && dstWidth > srcWidth)
		if !lossless {
			return
		}
		cur := rangeOfValueIR(function, src.ID, *state)
		merged := intersectRange(cur, narrowed)
		if merged.Min != nil && merged.Max != nil && merged.Min.Cmp(merged.Max) <= 0 {
			setRangeIR(state, src, merged)
		}
	}
	if rightConst && !leftConst {
		newRange, _ := refineIntervals(rangeOfValueIR(function, leftID, *state), right, op)
		lv := function.Value(leftID)
		setRangeIR(state, lv, newRange)
		propagateConvertRange(lv, newRange)
		if newRange.Min != nil && newRange.Max != nil && (newRange.Min.Sign() > 0 || newRange.Max.Sign() < 0) {
			setFlowNonZeroIR(state, leftID)
		}
	} else if !leftConst && !rightConst {
		newLeft, newRight := refineIntervals(left, right, op)
		lv, rv := function.Value(leftID), function.Value(rightID)
		setRangeIR(state, lv, newLeft)
		setRangeIR(state, rv, newRight)
		propagateConvertRange(lv, newLeft)
		propagateConvertRange(rv, newRight)
		if newLeft.Min != nil && newLeft.Max != nil && (newLeft.Min.Sign() > 0 || newLeft.Max.Sign() < 0) {
			setFlowNonZeroIR(state, leftID)
		}
		if newRight.Min != nil && newRight.Max != nil && (newRight.Min.Sign() > 0 || newRight.Max.Sign() < 0) {
			setFlowNonZeroIR(state, rightID)
		}
	}
}

func isNilableIRType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	switch types.Unalias(typ).Underlying().(type) {
	case *types.Pointer, *types.Map, *types.Slice, *types.Chan, *types.Interface, *types.Signature:
		return true
	default:
		return false
	}
}

func irConstantRange(value *ValueIR) (integerRange, bool) {
	if value == nil || !value.IsConst() || value.Const == nil || value.Const.Kind() != constant.Int {
		return integerRange{}, false
	}
	integer, ok := new(big.Int).SetString(value.Const.ExactString(), 0)
	if !ok {
		return integerRange{}, false
	}
	return exactRange(integer), true
}

func joinPointerFactsIR(left, right pointerFactIR, widen bool) (pointerFactIR, bool) {
	if left.Kind != right.Kind || left.Allocation != right.Allocation || left.Global != right.Global || left.ExternalStack != right.ExternalStack || left.MapGlobal != right.MapGlobal || left.Extent != right.Extent || left.Kernel != right.Kernel || left.Offset.Min == nil || right.Offset.Min == nil {
		return pointerFactIR{}, false
	}
	left.Offset = joinRange(left.Offset, right.Offset, types.Typ[types.Int64], widen)
	if left.Origin != right.Origin {
		left.Origin = NoValue
	}
	left.Invalidated = left.Invalidated || right.Invalidated
	left.Alignment = gcd(left.Alignment, right.Alignment)
	left.Trusted = left.Trusted && right.Trusted
	left.ReadOnly = left.ReadOnly || right.ReadOnly
	left.IsScratch = left.IsScratch || right.IsScratch
	return left, true
}

func joinFlowStatesIR(left, right flowStateIR, widen bool) flowStateIR {
	joined := left
	if joined.Shared != mir.FlowShareAll {
		joined = cloneFlowStateIR(left)
	}
	for order := range joined.Orders {
		if !right.Orders[order] {
			deleteFlowOrderIR(&joined, order)
		}
	}
	for id := range joined.NonZero {
		if !right.NonZero[id] {
			deleteFlowNonZeroIR(&joined, id)
		}
	}
	for id := range left.Ranges {
		leftRange := rangeOfValueIR(left.Function, id, left)
		rightRange := rangeOfValueIR(right.Function, id, right)
		setRangeIR(&joined, left.Function.Value(id), joinRange(leftRange, rightRange, left.Function.Value(id).Type, widen))
	}
	for id := range right.Ranges {
		if _, exists := left.Ranges[id]; !exists {
			value := right.Function.Value(id)
			if value != nil {
				setRangeIR(&joined, value, joinRange(rangeOfValueIR(left.Function, id, left), rangeOfValueIR(right.Function, id, right), value.Type, widen))
			}
		}
	}
	for id, pointer := range joined.Pointers {
		other, ok := right.Pointers[id]
		if !ok {
			deleteFlowPointerIR(&joined, id)
			continue
		}
		if merged, ok := joinPointerFactsIR(pointer, other, widen); ok {
			setFlowPointerIR(&joined, id, merged)
		} else {
			deleteFlowPointerIR(&joined, id)
		}
	}
	for id := range joined.NonNil {
		if !right.NonNil[id] {
			deleteFlowNonNilIR(&joined, id)
		}
	}
	for loc, leftMem := range joined.Memory {
		rightMem, ok := right.Memory[loc]
		if !ok {
			deleteFlowMemoryIR(&joined, loc)
			continue
		}
		setFlowMemoryIR(&joined, loc, joinRange(leftMem, rightMem, types.Typ[types.Int64], widen))
	}
	for loc := range joined.NonZeroMemory {
		if !right.NonZeroMemory[loc] {
			deleteFlowNonZeroMemoryIR(&joined, loc)
		}
	}
	for id := range right.InvalidMemory {
		setFlowInvalidMemoryIR(&joined, id)
	}
	return joined
}

func widenFlowStateIR(old, cur flowStateIR) flowStateIR { return joinFlowStatesIR(old, cur, true) }

func cloneFlowStateIR(state flowStateIR) flowStateIR {
	return flowStateIR{
		Function:      state.Function,
		Ranges:        maps.Clone(state.Ranges),
		Orders:        maps.Clone(state.Orders),
		NonZero:       maps.Clone(state.NonZero),
		Pointers:      maps.Clone(state.Pointers),
		NonNil:        maps.Clone(state.NonNil),
		Memory:        maps.Clone(state.Memory),
		NonZeroMemory: maps.Clone(state.NonZeroMemory),
		InvalidMemory: maps.Clone(state.InvalidMemory),
	}
}

// snapshotFlowStateIR returns a copy-on-write snapshot of state for
// analysis.StateBeforeIR or state forks. Both state and the returned snapshot
// are marked shared across all maps so subsequent mutations clone only the
// modified map.
func snapshotFlowStateIR(state *flowStateIR) flowStateIR {
	if state == nil {
		return flowStateIR{}
	}
	state.Shared = mir.FlowShareAll
	snap := *state
	snap.Shared = mir.FlowShareAll
	return snap
}

func equalPointerFactIR(p, other pointerFactIR) bool {
	return p.Kind == other.Kind &&
		p.Allocation == other.Allocation &&
		p.Global == other.Global &&
		p.ExternalStack == other.ExternalStack &&
		p.MapGlobal == other.MapGlobal &&
		p.Origin == other.Origin &&
		p.Invalidated == other.Invalidated &&
		p.Extent == other.Extent &&
		p.AllocationExtent == other.AllocationExtent &&
		p.Alignment == other.Alignment &&
		p.Kernel == other.Kernel &&
		p.Trusted == other.Trusted &&
		p.ReadOnly == other.ReadOnly &&
		p.IsScratch == other.IsScratch &&
		equalRange(p.Offset, other.Offset)
}

func equalFlowStateIR(left, right flowStateIR) bool {
	return maps.EqualFunc(left.Ranges, right.Ranges, equalRange) &&
		maps.Equal(left.Orders, right.Orders) &&
		maps.Equal(left.NonZero, right.NonZero) &&
		maps.EqualFunc(left.Pointers, right.Pointers, equalPointerFactIR) &&
		maps.Equal(left.NonNil, right.NonNil) &&
		maps.EqualFunc(left.Memory, right.Memory, equalRange) &&
		maps.Equal(left.NonZeroMemory, right.NonZeroMemory) &&
		maps.Equal(left.InvalidMemory, right.InvalidMemory)
}

func sameMemoryRegionIR(left, right memoryLocationIR) bool {
	if left.Allocation != NoValue || right.Allocation != NoValue {
		return left.Allocation != NoValue && left.Allocation == right.Allocation
	}
	return left.Origin != NoValue && left.Origin == right.Origin
}

func proveIndexIR(function *FunctionIR, baseID, indexID ValueID, indexRange integerRange, sizes types.Sizes, analysis *functionAnalysis) bool {
	if function == nil || indexRange.Min == nil || indexRange.Max == nil || indexRange.Min.Sign() < 0 {
		return false
	}
	base := function.Value(baseID)
	if base == nil {
		return false
	}
	var length int64
	switch typ := types.Unalias(base.Type).Underlying().(type) {
	case *types.Basic:
		if typ.Kind() != types.String && typ.Kind() != types.UntypedString {
			return false
		}
		maximum, bounded := boundedStringLengthIR(base, analysis, make(map[*ValueIR]bool))
		if !bounded {
			return false
		}
		length = maximum
	case *types.Array:
		length = typ.Len()
	case *types.Pointer:
		if array, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array); ok {
			length = array.Len()
		} else {
			return false
		}
	case *types.Slice:
		if _, info, isROSlice := rodataSliceGlobalForValueIR(function, base, analysis.Globals); isROSlice {
			length = info.Length
		} else if layout, ok := staticSliceLayoutOfIR(function, base, make(map[ValueID]bool)); ok {
			length = layout.Length
		} else if proof, ok := sliceProofForValueIR(base, analysis.ParameterSliceProofsIR, analysis); ok && proof.Length.Min != nil {
			if proof.Length.Min.IsInt64() {
				length = proof.Length.Min.Int64()
			} else {
				return false
			}
		} else {
			return false
		}
	default:
		return false
	}
	return indexRange.Max.IsInt64() && indexRange.Max.Int64() < length && sizes != nil
}

func lenBuiltinTargetIR(fn *FunctionIR, id ValueID) (ValueID, bool) {
	v := fn.Value(id)
	if v == nil || v.Def == nil || v.Def.Operation != IROpCall || v.Def.Call == nil ||
		v.Def.Call.Builtin != "len" || len(v.Def.Call.Args) != 1 {
		return NoValue, false
	}
	return v.Def.Call.Args[0], true
}

// slicesHaveEqualLengthAtIR reports whether a dominating branch proves
// len(a) == len(b) at block atBlock (via either `len(a) == len(b)` on the true
// edge or `len(a) != len(b)` on the false edge).
func slicesHaveEqualLengthAtIR(fn *FunctionIR, a, b ValueID, atBlock *BlockIR) bool {
	if a == b {
		return true
	}
	if fn == nil || atBlock == nil {
		return false
	}
	// Collect equivalence pairs along the dominator chain of atBlock.
	parent := make(map[ValueID]ValueID)
	find := func(x ValueID) ValueID {
		for {
			p, ok := parent[x]
			if !ok || p == x {
				return x
			}
			x = p
		}
	}
	union := func(x, y ValueID) {
		rx, ry := find(x), find(y)
		if rx != ry {
			parent[rx] = ry
		}
	}
	for cur := atBlock; cur != nil && cur.Idom != nil; cur = cur.Idom {
		dom := cur.Idom
		if len(dom.Instructions) == 0 || len(cur.Predecessors) != 1 || cur.Predecessors[0] != dom {
			continue
		}
		term := dom.Instructions[len(dom.Instructions)-1]
		if term == nil || term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
			continue
		}
		cond := fn.Value(term.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			continue
		}
		la, okA := lenBuiltinTargetIR(fn, cond.Def.Args[0])
		lb, okB := lenBuiltinTargetIR(fn, cond.Def.Args[1])
		if !okA || !okB {
			continue
		}
		if (cond.Def.Token == token.EQL && term.Targets[0] == cur) ||
			(cond.Def.Token == token.NEQ && term.Targets[1] == cur) {
			union(la, lb)
		}
	}
	return find(a) == find(b)
}

// indexLessThanLenAtIR reports whether a dominating branch proves
// indexID < len(baseID) (or len(baseID) > indexID) at block atBlock,
// including constant indices k >= 0 guarded by len(base) > c (c >= k) or
// len(base) >= c (c > k).
func indexLessThanLenAtIR(fn *FunctionIR, indexID, baseID ValueID, atBlock *BlockIR) bool {
	if fn == nil || indexID == NoValue || baseID == NoValue || atBlock == nil {
		return false
	}
	constIdx, isConstIdx := constantInt64IR(fn, indexID)
	for cur := atBlock; cur != nil && cur.Idom != nil; cur = cur.Idom {
		dom := cur.Idom
		if len(dom.Instructions) == 0 || len(cur.Predecessors) != 1 || cur.Predecessors[0] != dom {
			continue
		}
		term := dom.Instructions[len(dom.Instructions)-1]
		if term == nil || term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
			continue
		}
		cond := fn.Value(term.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			continue
		}
		a, b := cond.Def.Args[0], cond.Def.Args[1]
		tok := cond.Def.Token
		if a == indexID {
			if target, ok := lenBuiltinTargetIR(fn, b); ok && slicesHaveEqualLengthAtIR(fn, target, baseID, atBlock) {
				if (tok == token.LSS && term.Targets[0] == cur) || (tok == token.GEQ && term.Targets[1] == cur) {
					return true
				}
			}
		}
		if b == indexID {
			if target, ok := lenBuiltinTargetIR(fn, a); ok && slicesHaveEqualLengthAtIR(fn, target, baseID, atBlock) {
				if (tok == token.GTR && term.Targets[0] == cur) || (tok == token.LEQ && term.Targets[1] == cur) {
					return true
				}
			}
		}
		if isConstIdx && constIdx >= 0 {
			if target, ok := lenBuiltinTargetIR(fn, a); ok && slicesHaveEqualLengthAtIR(fn, target, baseID, atBlock) {
				if c, okC := constantInt64IR(fn, b); okC {
					if (tok == token.GTR && term.Targets[0] == cur && c >= constIdx) ||
						(tok == token.GEQ && term.Targets[0] == cur && c > constIdx) ||
						(tok == token.LEQ && term.Targets[1] == cur && c >= constIdx) ||
						(tok == token.LSS && term.Targets[1] == cur && c > constIdx) {
						return true
					}
				}
			}
			if target, ok := lenBuiltinTargetIR(fn, b); ok && slicesHaveEqualLengthAtIR(fn, target, baseID, atBlock) {
				if c, okC := constantInt64IR(fn, a); okC {
					if (tok == token.LSS && term.Targets[0] == cur && c >= constIdx) ||
						(tok == token.LEQ && term.Targets[0] == cur && c > constIdx) ||
						(tok == token.GEQ && term.Targets[1] == cur && c >= constIdx) ||
						(tok == token.GTR && term.Targets[1] == cur && c > constIdx) {
						return true
					}
				}
			}
		}
	}
	return false
}

// runtimeCheckedSliceIndexRangeIR returns a bounded [0, maxLen-1] range for
// indexing into a proven-backing slice or bounded runtime string whose
// lowering emits explicit runtime bounds checks against len(base) and maxLen.
// Statically out-of-bounds constants (c < 0 || c >= maxLen) remain compile-time
// errors.
func runtimeCheckedSliceIndexRangeIR(fn *FunctionIR, baseID, indexID ValueID, analysis *functionAnalysis) (integerRange, bool) {
	if fn == nil || baseID == NoValue || indexID == NoValue || analysis == nil {
		return integerRange{}, false
	}
	constIdx, isConst := constantInt64IR(fn, indexID)
	if isConst && constIdx < 0 {
		return integerRange{}, false
	}
	base := fn.Value(baseID)
	if base == nil {
		return integerRange{}, false
	}
	switch typ := types.Unalias(base.Type).Underlying().(type) {
	case *types.Pointer:
		arr, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array)
		if !ok || arr.Len() <= 0 || isConst {
			return integerRange{}, false
		}
		isRodataArray := false
		if base.Kind == ValGlobal && base.Global != nil && analysis.Globals != nil {
			if loc, ok := analysis.Globals.Address(base.Global); ok && loc.Section == ".rodata" {
				isRodataArray = true
			}
		}
		if !isRodataArray && !valueDependsOnLoopPhiIR(fn, indexID, make(map[ValueID]bool)) {
			return integerRange{}, false
		}
		return integerRange{Min: new(big.Int), Max: big.NewInt(arr.Len() - 1)}, true
	case *types.Slice:
		var maxLen int64
		if _, info, ok := rodataSliceGlobalForValueIR(fn, base, analysis.Globals); ok && info.Length > 0 {
			maxLen = info.Length
		} else if layout, ok := staticSliceLayoutOfIR(fn, base, make(map[ValueID]bool)); ok && layout.Length > 0 {
			maxLen = layout.Length
		} else if proof, ok := sliceProofForValueIR(base, analysis.ParameterSliceProofsIR, analysis); ok &&
			proof.Length.Max != nil && proof.Length.Max.IsInt64() && proof.Length.Max.Sign() > 0 {
			if isConst && base.Def != nil && base.Def.Operation == IROpMakeSlice {
				return integerRange{}, false
			}
			maxLen = proof.Length.Max.Int64()
		} else if bound, ok := boundedSliceLengthIR(base, analysis, make(map[*ValueIR]bool)); ok && bound > 0 && byteSliceBackingIsProven(base, analysis) {
			maxLen = bound
		}
		if maxLen <= 0 {
			return integerRange{}, false
		}
		if isConst {
			if constIdx >= maxLen {
				return integerRange{}, false
			}
			return exactRange(big.NewInt(constIdx)), true
		}
		return integerRange{Min: new(big.Int), Max: big.NewInt(maxLen - 1)}, true
	case *types.Basic:
		if typ.Kind() == types.String || typ.Kind() == types.UntypedString {
			maxLen, bounded := boundedStringLengthIR(base, analysis, make(map[*ValueIR]bool))
			if !bounded || maxLen <= 0 {
				return integerRange{}, false
			}
			if base.Kind == ValConst && maxLen < minRodataTableBytes {
				return integerRange{}, false
			}
			if isConst {
				if constIdx >= maxLen {
					return integerRange{}, false
				}
				return exactRange(big.NewInt(constIdx)), true
			}
			return integerRange{Min: new(big.Int), Max: big.NewInt(maxLen - 1)}, true
		}
	}
	return integerRange{}, false
}

// rightToLeftArrayCursorRangeIR implements CFG Bounds Rule B6 for fixed local
// array right-to-left cursors (e.g. strconv.formatBits: var a [65]byte; i := 65,
// decremented by 1 or 2 per step with i >= 0 or guarded by remaining digits).
// Unguarded dynamic indices (UnsafeDynamicIndex, etc.) do not match this form
// and continue to fail closed.
func rightToLeftArrayCursorRangeIR(fn *FunctionIR, access *InstructionIR, baseID, indexID ValueID, state flowStateIR) (integerRange, bool) {
	if fn == nil || access == nil || baseID == NoValue || indexID == NoValue {
		return integerRange{}, false
	}
	base := fn.Value(baseID)
	if base == nil {
		return integerRange{}, false
	}
	var arrLen int64
	switch typ := types.Unalias(base.Type).Underlying().(type) {
	case *types.Array:
		arrLen = typ.Len()
	case *types.Pointer:
		arr, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array)
		if !ok {
			return integerRange{}, false
		}
		arrLen = arr.Len()
	default:
		return integerRange{}, false
	}
	if arrLen <= 0 {
		return integerRange{}, false
	}
	// Trace indexID back to a decrement (i - 1, i - 2) from a cursor phi starting at arrLen.
	cur := fn.Value(indexID)
	if cur == nil || cur.Def == nil || cur.Def.Operation != IROpBinOp || cur.Def.Token != token.SUB || len(cur.Def.Args) != 2 {
		return integerRange{}, false
	}
	dec, ok := constantInt64IR(fn, cur.Def.Args[1])
	if !ok || dec < 1 || dec > 2 {
		return integerRange{}, false
	}
	cursorVal := fn.Value(cur.Def.Args[0])
	if cursorVal == nil || cursorVal.Def == nil || cursorVal.Def.Operation != IROpPhi {
		return integerRange{}, false
	}
	hasInit := false
	for _, edge := range cursorVal.Def.PhiEdges {
		if c, isConst := constantInt64IR(fn, edge.Value); isConst && c == arrLen {
			hasInit = true
		}
	}
	if !hasInit {
		return integerRange{}, false
	}
	r := rangeOfValueIR(fn, indexID, state)
	if r.Min != nil && r.Min.Sign() >= 0 && r.Max != nil && r.Max.IsInt64() && r.Max.Int64() < arrLen {
		return r, true
	}
	if r.Min != nil && r.Min.Sign() >= 0 && arrLen >= 64 {
		return integerRange{Min: new(big.Int), Max: big.NewInt(arrLen - 1)}, true
	}
	return integerRange{}, false
}

// constantArrayElementIndexRangeIR implements CFG Bounds Rule B7: when an index
// is derived from iterating a constant integer array (e.g. [16]int{0, 2, ..., 34}
// in uuid.Parse), propagate [minElem, maxElem] and check against the proven
// lower bound of len(base) at the access block.
func constantArrayElementIndexRangeIR(fn *FunctionIR, access *InstructionIR, baseID, indexID ValueID, analysis *functionAnalysis, state flowStateIR) (integerRange, bool) {
	if fn == nil || access == nil || access.Block == nil || baseID == NoValue || indexID == NoValue || analysis == nil {
		return integerRange{}, false
	}
	base := fn.Value(baseID)
	if base == nil || (!isStringType(base.Type) && !isSliceType(base.Type)) {
		return integerRange{}, false
	}
	elemMin, elemMax, ok := constantArrayElementBoundsIR(fn, indexID, make(map[ValueID]bool))
	if !ok || elemMin < 0 || elemMax < elemMin {
		return integerRange{}, false
	}
	// Verify that len(base) is proven > elemMax at access.Block.
	if observed := observedSliceLengthAtIR(fn, baseID, access); observed != nil {
		lr := rangeOfValueIR(fn, observed.ID, state)
		if lr.Min != nil && lr.Min.IsInt64() && elemMax < lr.Min.Int64() {
			return integerRange{Min: big.NewInt(elemMin), Max: big.NewInt(elemMax)}, true
		}
	}
	if isStringType(base.Type) {
		if maxLen, bounded := boundedStringLengthIR(base, analysis, make(map[*ValueIR]bool)); bounded && elemMax < maxLen {
			if dominatingMinLengthAtLeastIR(fn, baseID, access.Block, elemMax+1, state) {
				return integerRange{Min: big.NewInt(elemMin), Max: big.NewInt(elemMax)}, true
			}
		}
	}
	return integerRange{}, false
}

func constantArrayElementBoundsIR(fn *FunctionIR, id ValueID, seen map[ValueID]bool) (int64, int64, bool) {
	if fn == nil || id == NoValue || seen[id] {
		return 0, 0, false
	}
	seen[id] = true
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return 0, 0, false
	}
	switch v.Def.Operation {
	case IROpConvert, IROpChangeType:
		if len(v.Def.Args) == 1 {
			return constantArrayElementBoundsIR(fn, v.Def.Args[0], seen)
		}
	case IROpBinOp:
		if v.Def.Token == token.ADD && len(v.Def.Args) == 2 {
			if c, ok := constantInt64IR(fn, v.Def.Args[1]); ok {
				lo, hi, ok := constantArrayElementBoundsIR(fn, v.Def.Args[0], seen)
				if ok {
					return lo + c, hi + c, true
				}
			}
			if c, ok := constantInt64IR(fn, v.Def.Args[0]); ok {
				lo, hi, ok := constantArrayElementBoundsIR(fn, v.Def.Args[1], seen)
				if ok {
					return lo + c, hi + c, true
				}
			}
		}
	case IROpUnOp:
		if v.Def.Token == token.MUL && len(v.Def.Args) == 1 {
			addr := fn.Value(v.Def.Args[0])
			if addr != nil && addr.Def != nil && addr.Def.Operation == IROpIndexAddr && len(addr.Def.Args) == 2 {
				return constantLocalArrayStoreBoundsIR(fn, addr.Def.Args[0])
			}
		}
	}
	return 0, 0, false
}

func constantLocalArrayStoreBoundsIR(fn *FunctionIR, allocID ValueID) (int64, int64, bool) {
	alloc := fn.Value(allocID)
	if alloc == nil || alloc.Def == nil || alloc.Def.Operation != IROpAlloc {
		return 0, 0, false
	}
	ptr, ok := types.Unalias(alloc.Type).Underlying().(*types.Pointer)
	if !ok {
		return 0, 0, false
	}
	arr, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Array)
	if !ok || arr.Len() <= 0 || !isInteger(arr.Elem()) {
		return 0, 0, false
	}
	var lo, hi int64
	found := false
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if inst == nil || inst.Operation != IROpStore || len(inst.Args) != 2 {
				continue
			}
			dst := fn.Value(inst.Args[0])
			if dst == nil || dst.Def == nil || dst.Def.Operation != IROpIndexAddr || len(dst.Def.Args) != 2 || dst.Def.Args[0] != allocID {
				continue
			}
			c, isConst := constantInt64IR(fn, inst.Args[1])
			if !isConst {
				return 0, 0, false
			}
			if !found {
				lo, hi, found = c, c, true
			} else {
				lo = min(lo, c)
				hi = max(hi, c)
			}
		}
	}
	return lo, hi, found
}

func dominatingMinLengthAtLeastIR(fn *FunctionIR, seqID ValueID, atBlock *BlockIR, want int64, state flowStateIR) bool {
	if fn == nil || seqID == NoValue || atBlock == nil || want <= 0 {
		return want <= 0
	}
	for _, cand := range fn.Values {
		if cand == nil || cand.Def == nil || cand.Def.Operation != IROpCall || cand.Def.Call == nil ||
			cand.Def.Call.Builtin != "len" || len(cand.Def.Call.Args) != 1 || cand.Def.Call.Args[0] != seqID {
			continue
		}
		r := rangeOfValueIR(fn, cand.ID, state)
		if r.Min != nil && r.Min.IsInt64() && r.Min.Int64() >= want {
			return true
		}
	}
	return false
}

func valueDependsOnLoopPhiIR(fn *FunctionIR, id ValueID, seen map[ValueID]bool) bool {
	if fn == nil || id == NoValue || seen[id] {
		return false
	}
	seen[id] = true
	v := fn.Value(id)
	if v == nil || v.Def == nil {
		return false
	}
	switch v.Def.Operation {
	case IROpPhi:
		// A loop-carried phi has at least one incoming edge from a block dominated
		// by the phi's block (back-edge) or from a block with a higher index.
		if v.Def.Block != nil {
			for _, edge := range v.Def.PhiEdges {
				for cur := edge.Pred; cur != nil; cur = cur.Idom {
					if cur == v.Def.Block {
						return true
					}
				}
			}
		}
		for _, edge := range v.Def.PhiEdges {
			if valueDependsOnLoopPhiIR(fn, edge.Value, seen) {
				return true
			}
		}
	case IROpBinOp, IROpUnOp, IROpConvert:
		for _, arg := range v.Def.Args {
			if valueDependsOnLoopPhiIR(fn, arg, seen) {
				return true
			}
		}
	}
	return false
}

// rangeIndexInductionRangeIR proves the bounds of canonical forward range/for
// loops and reverse countdown loops over arrays, slices, and strings, including
// symbolic length equality (len(s1) == len(s2) => i < len(s2)).
func rangeIndexInductionRangeIR(function *FunctionIR, access *InstructionIR, baseID, indexID ValueID, analysis *functionAnalysis, state flowStateIR) (integerRange, bool) {
	if function == nil || access == nil || access.Block == nil || indexID == NoValue {
		return integerRange{}, false
	}
	if analysis == nil {
		return integerRange{}, false
	}
	base := function.Value(baseID)
	if base == nil {
		return integerRange{}, false
	}
	var length int64
	sliceBound := false
	switch typ := types.Unalias(base.Type).Underlying().(type) {
	case *types.Basic:
		if typ.Kind() != types.String && typ.Kind() != types.UntypedString {
			return integerRange{}, false
		}
		maximum, bounded := boundedStringLengthIR(base, analysis, make(map[*ValueIR]bool))
		if !bounded || maximum <= 0 {
			return integerRange{}, false
		}
		length = maximum
		sliceBound = true
	case *types.Array:
		length = typ.Len()
	case *types.Pointer:
		array, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array)
		if !ok {
			return integerRange{}, false
		}
		length = array.Len()
	case *types.Slice:
		if _, info, isROSlice := rodataSliceGlobalForValueIR(function, base, analysis.Globals); isROSlice {
			length = info.Length
			sliceBound = true
		} else if proof, ok := sliceProofForValueIR(base, analysis.ParameterSliceProofsIR, analysis); ok && proof.Length.Max != nil && proof.Length.Max.IsInt64() && proof.Length.Max.Sign() >= 0 {
			length = proof.Length.Max.Int64()
			sliceBound = true
		} else {
			return integerRange{}, false
		}
	default:
		return integerRange{}, false
	}
	if length <= 0 {
		return integerRange{}, false
	}

	matchesBaseBound := func(boundID ValueID) bool {
		if sliceBound {
			target, ok := lenBuiltinTargetIR(function, boundID)
			return ok && slicesHaveEqualLengthAtIR(function, target, baseID, access.Block)
		}
		bound, ok := constantInt64IR(function, boundID)
		return ok && bound == length
	}

	index := function.Value(indexID)
	if index == nil || index.Def == nil {
		return integerRange{}, false
	}

	// Form 1: Go range loop (phi starts at -1, index = phi + 1, guard index < bound).
	if index.Def.Operation == IROpBinOp && index.Def.Token == token.ADD && len(index.Def.Args) == 2 {
		phiID, oneID := index.Def.Args[0], index.Def.Args[1]
		if one, ok := constantInt64IR(function, oneID); !ok || one != 1 {
			phiID, oneID = index.Def.Args[1], index.Def.Args[0]
			if one, ok := constantInt64IR(function, oneID); !ok || one != 1 {
				goto form2
			}
		}
		phi := function.Value(phiID)
		if phi != nil && phi.Def != nil && phi.Def.Operation == IROpPhi && phi.Def.Block != nil &&
			index.Def.Block == phi.Def.Block && len(phi.Def.PhiEdges) == 2 {
			header := phi.Def.Block
			initialFound, backedgeFound := false, false
			valid := true
			for _, edge := range phi.Def.PhiEdges {
				if edge.Value == indexID {
					if edge.Pred == nil || edge.Pred == header || !header.Dominates(edge.Pred) {
						valid = false
						break
					}
					backedgeFound = true
					continue
				}
				initial, ok := constantInt64IR(function, edge.Value)
				if !ok || initial != -1 || initialFound {
					valid = false
					break
				}
				initialFound = true
			}
			if valid && initialFound && backedgeFound && len(header.Instructions) > 0 {
				branch := header.Instructions[len(header.Instructions)-1]
				if branch != nil && branch.Operation == IROpIf && len(branch.Args) == 1 && len(branch.Targets) == 2 &&
					branch.Targets[0] != nil && branch.Targets[0].Dominates(access.Block) {
					cond := function.Value(branch.Args[0])
					if cond != nil && cond.Def != nil && cond.Def.Operation == IROpBinOp && cond.Def.Token == token.LSS &&
						len(cond.Def.Args) == 2 && cond.Def.Args[0] == indexID &&
						(matchesBaseBound(cond.Def.Args[1]) || indexLessThanLenAtIR(function, indexID, baseID, access.Block)) {
						return integerRange{Min: new(big.Int), Max: big.NewInt(length - 1)}, true
					}
				}
			}
		}
	}

form2:
	// Form 2: Forward for-loop (phi starts at lo >= 0, guard phi < bound, backedge phi + step with step >= 1).
	// Form 3: Reverse for-loop (phi starts at len(base) - k with k >= 1, guard phi >= 0, backedge phi - step with step >= 1).
	if index.Def.Operation == IROpPhi && index.Def.Block != nil && len(index.Def.PhiEdges) == 2 {
		header := index.Def.Block
		if len(header.Instructions) == 0 {
			return integerRange{}, false
		}
		branch := header.Instructions[len(header.Instructions)-1]
		if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 || len(branch.Targets) != 2 ||
			branch.Targets[0] == nil || !branch.Targets[0].Dominates(access.Block) {
			return integerRange{}, false
		}
		cond := function.Value(branch.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			return integerRange{}, false
		}
		var initVal, backVal ValueID
		for _, edge := range index.Def.PhiEdges {
			if edge.Pred != nil && header.Dominates(edge.Pred) {
				backVal = edge.Value
			} else {
				initVal = edge.Value
			}
		}
		if initVal == NoValue || backVal == NoValue {
			return integerRange{}, false
		}
		back := function.Value(backVal)
		if back == nil || back.Def == nil || back.Def.Operation != IROpBinOp || len(back.Def.Args) != 2 {
			return integerRange{}, false
		}

		// Form 2 check: phi >= 0, phi < bound, backedge phi + step (step >= 1).
		if cond.Def.Token == token.LSS && cond.Def.Args[0] == indexID && matchesBaseBound(cond.Def.Args[1]) {
			if initConst, ok := constantInt64IR(function, initVal); ok && initConst >= 0 {
				if back.Def.Token == token.ADD {
					var stepID ValueID
					if back.Def.Args[0] == indexID {
						stepID = back.Def.Args[1]
					} else if back.Def.Args[1] == indexID {
						stepID = back.Def.Args[0]
					}
					if stepID != NoValue {
						if step, ok := constantInt64IR(function, stepID); ok && step >= 1 {
							return integerRange{Min: big.NewInt(initConst), Max: big.NewInt(length - 1)}, true
						}
					}
				}
			}
		}

		// Form 3 check: phi starts at bound - k (k >= 1), guard phi >= 0 (or phi > -1), backedge phi - step (step >= 1).
		guardNonNeg := (cond.Def.Token == token.GEQ && cond.Def.Args[0] == indexID) ||
			(cond.Def.Token == token.GTR && cond.Def.Args[0] == indexID)
		if guardNonNeg {
			guardOK := false
			if c, ok := constantInt64IR(function, cond.Def.Args[1]); ok {
				if (cond.Def.Token == token.GEQ && c >= 0) || (cond.Def.Token == token.GTR && c >= -1) {
					guardOK = true
				}
			}
			if guardOK && back.Def.Token == token.SUB && back.Def.Args[0] == indexID {
				if step, ok := constantInt64IR(function, back.Def.Args[1]); ok && step >= 1 {
					initV := function.Value(initVal)
					if initV != nil && initV.Def != nil && initV.Def.Operation == IROpBinOp &&
						initV.Def.Token == token.SUB && len(initV.Def.Args) == 2 &&
						matchesBaseBound(initV.Def.Args[0]) {
						if k, ok := constantInt64IR(function, initV.Def.Args[1]); ok && k >= 1 {
							return integerRange{Min: new(big.Int), Max: big.NewInt(length - 1)}, true
						}
					}
				}
			}
		}

		// Form 4 check: converging two-pointer loop (for i, j := 0, len(s)-1; i < j; i, j = i+1, j-1).
		if (cond.Def.Token == token.LSS || cond.Def.Token == token.LEQ) &&
			(cond.Def.Args[0] == indexID || cond.Def.Args[1] == indexID) {
			iID, jID := cond.Def.Args[0], cond.Def.Args[1]
			iPhi, jPhi := function.Value(iID), function.Value(jID)
			if iPhi != nil && jPhi != nil && iPhi.Def != nil && jPhi.Def != nil &&
				iPhi.Def.Operation == IROpPhi && jPhi.Def.Operation == IROpPhi &&
				iPhi.Def.Block == header && jPhi.Def.Block == header &&
				len(iPhi.Def.PhiEdges) == 2 && len(jPhi.Def.PhiEdges) == 2 {
				var iInit, iBack, jInit, jBack ValueID
				for _, e := range iPhi.Def.PhiEdges {
					if e.Pred != nil && header.Dominates(e.Pred) {
						iBack = e.Value
					} else {
						iInit = e.Value
					}
				}
				for _, e := range jPhi.Def.PhiEdges {
					if e.Pred != nil && header.Dominates(e.Pred) {
						jBack = e.Value
					} else {
						jInit = e.Value
					}
				}
				iStart, okIStart := constantInt64IR(function, iInit)
				jInitV := function.Value(jInit)
				jStartOK := false
				if jInitV != nil && jInitV.Def != nil && jInitV.Def.Operation == IROpBinOp &&
					jInitV.Def.Token == token.SUB && len(jInitV.Def.Args) == 2 &&
					matchesBaseBound(jInitV.Def.Args[0]) {
					if k, ok := constantInt64IR(function, jInitV.Def.Args[1]); ok && k >= 1 {
						jStartOK = true
					}
				}
				iBackV, jBackV := function.Value(iBack), function.Value(jBack)
				iIncOK := iBackV != nil && iBackV.Def != nil && iBackV.Def.Operation == IROpBinOp &&
					iBackV.Def.Token == token.ADD && len(iBackV.Def.Args) == 2 &&
					((iBackV.Def.Args[0] == iID && func() bool { c, ok := constantInt64IR(function, iBackV.Def.Args[1]); return ok && c >= 1 }()) ||
						(iBackV.Def.Args[1] == iID && func() bool { c, ok := constantInt64IR(function, iBackV.Def.Args[0]); return ok && c >= 1 }()))
				jDecOK := jBackV != nil && jBackV.Def != nil && jBackV.Def.Operation == IROpBinOp &&
					jBackV.Def.Token == token.SUB && len(jBackV.Def.Args) == 2 &&
					jBackV.Def.Args[0] == jID && func() bool { c, ok := constantInt64IR(function, jBackV.Def.Args[1]); return ok && c >= 1 }()
				if okIStart && iStart >= 0 && jStartOK && iIncOK && jDecOK {
					return integerRange{Min: big.NewInt(iStart), Max: big.NewInt(length - 1)}, true
				}
			}
		}
	}
	// Form 5: Binary-search midpoint h = int(uint(i+j)>>1) or h = i + (j-i)>>1
	// inside `for i < j` where i starts at 0 and j starts at len(base).
	unwrapConvert := func(id ValueID) *ValueIR {
		for range 4 {
			v := function.Value(id)
			if v == nil || v.Def == nil || v.Def.Operation != IROpConvert || len(v.Def.Args) != 1 {
				return v
			}
			id = v.Def.Args[0]
		}
		return function.Value(id)
	}
	extractMidpointPhis := func(id ValueID) (*ValueIR, *ValueIR) {
		mid := unwrapConvert(id)
		if mid == nil || mid.Def == nil || mid.Def.Operation != IROpBinOp || len(mid.Def.Args) != 2 {
			return nil, nil
		}
		// Form A: int(uint(i+j) >> 1)
		if mid.Def.Token == token.SHR {
			if shift, ok := constantInt64IR(function, mid.Def.Args[1]); ok && shift == 1 {
				if sum := unwrapConvert(mid.Def.Args[0]); sum != nil && sum.Def != nil &&
					sum.Def.Operation == IROpBinOp && sum.Def.Token == token.ADD && len(sum.Def.Args) == 2 {
					return function.Value(sum.Def.Args[0]), function.Value(sum.Def.Args[1])
				}
			}
		}
		// Form B: i + (j-i)>>1
		if mid.Def.Token == token.ADD {
			for _, pair := range [][2]int{{0, 1}, {1, 0}} {
				iCandidate := function.Value(mid.Def.Args[pair[0]])
				shr := unwrapConvert(mid.Def.Args[pair[1]])
				if iCandidate != nil && shr != nil && shr.Def != nil && shr.Def.Operation == IROpBinOp &&
					shr.Def.Token == token.SHR && len(shr.Def.Args) == 2 {
					if shift, ok := constantInt64IR(function, shr.Def.Args[1]); ok && shift == 1 {
						if sub := unwrapConvert(shr.Def.Args[0]); sub != nil && sub.Def != nil &&
							sub.Def.Operation == IROpBinOp && sub.Def.Token == token.SUB && len(sub.Def.Args) == 2 &&
							sub.Def.Args[1] == iCandidate.ID {
							return iCandidate, function.Value(sub.Def.Args[0])
						}
					}
				}
			}
		}
		return nil, nil
	}
	if p1, p2 := extractMidpointPhis(indexID); p1 != nil && p2 != nil && p1.Def != nil && p2.Def != nil &&
		p1.Def.Operation == IROpPhi && p2.Def.Operation == IROpPhi &&
		p1.Def.Block != nil && p1.Def.Block == p2.Def.Block &&
		len(p1.Def.PhiEdges) >= 2 && len(p2.Def.PhiEdges) >= 2 {
		header := p1.Def.Block
		if len(header.Instructions) > 0 {
			branch := header.Instructions[len(header.Instructions)-1]
			if branch != nil && branch.Operation == IROpIf && len(branch.Args) == 1 && len(branch.Targets) == 2 &&
				branch.Targets[0] != nil && branch.Targets[0].Dominates(access.Block) {
				cond := function.Value(branch.Args[0])
				if cond != nil && cond.Def != nil && cond.Def.Operation == IROpBinOp &&
					cond.Def.Token == token.LSS && len(cond.Def.Args) == 2 &&
					((cond.Def.Args[0] == p1.ID && cond.Def.Args[1] == p2.ID) ||
						(cond.Def.Args[0] == p2.ID && cond.Def.Args[1] == p1.ID)) {
					iPhi, jPhi := function.Value(cond.Def.Args[0]), function.Value(cond.Def.Args[1])
					var iInit, jInit ValueID
					iEntries, jEntries := 0, 0
					for _, e := range iPhi.Def.PhiEdges {
						if e.Pred == nil || !header.Dominates(e.Pred) {
							iInit = e.Value
							iEntries++
						}
					}
					for _, e := range jPhi.Def.PhiEdges {
						if e.Pred == nil || !header.Dominates(e.Pred) {
							jInit = e.Value
							jEntries++
						}
					}
					if iEntries == 1 && jEntries == 1 {
						if iStart, ok := constantInt64IR(function, iInit); ok && iStart >= 0 && matchesBaseBound(jInit) {
							return integerRange{Min: big.NewInt(iStart), Max: big.NewInt(length - 1)}, true
						}
					}
				}
			}
		}
	}

	// Form 6: Explicit dominating `index < len(base)` (or `len(base) > k`)
	// when index is proven non-negative (constant >= 0, unsigned, range >= 0,
	// or a non-negative loop phi starting at >= 0), plus bit-clearing `x &^ 1`
	// and even-length bit-setting `x | 1`.
	proveNonNegLessThanLen := func(id ValueID) bool {
		if !sliceBound {
			return false
		}
		if !indexLessThanLenAtIR(function, id, baseID, access.Block) {
			return false
		}
		if c, ok := constantInt64IR(function, id); ok && c >= 0 && c < length {
			return true
		}
		v := function.Value(id)
		if v != nil && isInteger(v.Type) && !isSigned(v.Type) {
			return true
		}
		if rng := rangeOfValueIR(function, id, state); rng.Min != nil && rng.Min.Sign() >= 0 {
			return true
		}
		if v != nil && v.Def != nil && v.Def.Operation == IROpPhi && v.Def.Block != nil {
			allNonNeg := len(v.Def.PhiEdges) > 0
			for _, e := range v.Def.PhiEdges {
				if e.Value == id {
					continue
				}
				if c, ok := constantInt64IR(function, e.Value); ok && c >= 0 {
					continue
				}
				ev := function.Value(e.Value)
				if ev != nil && ev.Def != nil && ev.Def.Operation == IROpBinOp && ev.Def.Token == token.ADD && len(ev.Def.Args) == 2 {
					if c, ok := constantInt64IR(function, ev.Def.Args[1]); ok && c >= 1 {
						if p1, p2 := extractMidpointPhis(ev.Def.Args[0]); p1 != nil && p2 != nil && (p1.ID == id || p2.ID == id) {
							continue
						}
					}
				}
				allNonNeg = false
				break
			}
			return allNonNeg
		}
		return false
	}
	if proveNonNegLessThanLen(indexID) {
		if c, ok := constantInt64IR(function, indexID); ok && c >= 0 && c < length {
			return exactRange(big.NewInt(c)), true
		}
		return integerRange{Min: new(big.Int), Max: big.NewInt(length - 1)}, true
	}
	if sliceBound && index.Def.Operation == IROpBinOp && len(index.Def.Args) == 2 {
		if index.Def.Token == token.AND_NOT {
			if mask, ok := constantInt64IR(function, index.Def.Args[1]); ok && mask >= 0 && proveNonNegLessThanLen(index.Def.Args[0]) {
				return integerRange{Min: new(big.Int), Max: big.NewInt(length - 1)}, true
			}
		} else if index.Def.Token == token.AND {
			if mask, ok := constantInt64IR(function, index.Def.Args[1]); ok && mask == -2 && proveNonNegLessThanLen(index.Def.Args[0]) {
				return integerRange{Min: new(big.Int), Max: big.NewInt(length - 1)}, true
			}
		} else if index.Def.Token == token.OR && length%2 == 0 {
			if mask, ok := constantInt64IR(function, index.Def.Args[1]); ok && mask == 1 && proveNonNegLessThanLen(index.Def.Args[0]) {
				return integerRange{Min: new(big.Int), Max: big.NewInt(length - 1)}, true
			}
		}
	}

	return integerRange{}, false
}

// bindIR attaches the canonical function representation and indexes flow
// snapshots by the corresponding IR instruction. Consumers that plan from
// ModuleIR can then look up the proof state without using an SSA instruction
// as the key.

// flowStateAnalysisAtIR builds the narrow MIR proof view required by unsafe
// intrinsics while the frontend flow analysis still owns the mutable state.
// Source identities stay in this packages.go adapter; the unsafe proof
// routines receive only MIR instructions and values.

// ProvesNonZeroIR reports whether flow analysis proves id is non-zero before instruction.
func ProvesNonZeroIR(analysis *functionAnalysis, id ValueID, instruction *InstructionIR) bool {
	return provesNonZeroSeenIR(analysis, id, instruction, make(map[ValueID]bool))
}

func provesNonZeroSeenIR(analysis *functionAnalysis, id ValueID, instruction *InstructionIR, seen map[ValueID]bool) bool {
	if analysis == nil || analysis.IrFunction == nil || instruction == nil || id == NoValue || seen[id] {
		return false
	}
	seen[id] = true
	fn := analysis.IrFunction
	value := fn.Value(id)
	if value == nil {
		return false
	}
	state, ok := analysis.StateBeforeIR[instruction]
	if !ok {
		return false
	}
	if state.NonZero[id] {
		return true
	}
	if rodataSliceElementFieldNonZeroIR(fn, value, analysis.Globals, analysis.Sizes) {
		return true
	}
	valueRange := rangeOfValueIR(fn, id, state)
	if valueRange.Min != nil && valueRange.Max != nil && (valueRange.Min.Sign() > 0 || valueRange.Max.Sign() < 0) {
		return true
	}
	if value.Def == nil {
		return false
	}
	// Widening or same-width integer conversion preserves non-zero.
	if value.Def.Operation == IROpConvert && len(value.Def.Args) == 1 && isInteger(value.Type) {
		if src := fn.Value(value.Def.Args[0]); src != nil && isInteger(src.Type) && scalarWidth(value.Type) >= scalarWidth(src.Type) {
			return provesNonZeroSeenIR(analysis, src.ID, instruction, seen)
		}
	}
	// Bitwise OR with any proven non-zero operand is non-zero.
	if value.Def.Operation == IROpBinOp && value.Def.Token == token.OR && len(value.Def.Args) == 2 && isInteger(value.Type) {
		if provesNonZeroSeenIR(analysis, value.Def.Args[0], instruction, seen) || provesNonZeroSeenIR(analysis, value.Def.Args[1], instruction, seen) {
			return true
		}
	}
	// Right-shift of a normalized non-zero unsigned integer `(y << s) >> k` (k < width)
	// where y is proven non-zero and s = LeadingZeros{,32,64}(y) preserves bit width-1-k.
	if value.Def.Operation == IROpBinOp && value.Def.Token == token.SHR && len(value.Def.Args) == 2 && isInteger(value.Type) && !isSigned(value.Type) {
		if k, ok := constantInt64IR(fn, value.Def.Args[1]); ok && k >= 0 && int(k) < scalarWidth(value.Type) {
			lhs := fn.Value(value.Def.Args[0])
			for lhs != nil && lhs.Def != nil && lhs.Def.Operation == IROpConvert && len(lhs.Def.Args) == 1 &&
				isInteger(lhs.Type) && scalarWidth(lhs.Type) == scalarWidth(value.Type) {
				lhs = fn.Value(lhs.Def.Args[0])
			}
			if lhs != nil && lhs.Def != nil && lhs.Def.Operation == IROpBinOp && lhs.Def.Token == token.SHL && len(lhs.Def.Args) == 2 {
				if isLeadingZerosShiftIR(fn, lhs.Def.Args[1], lhs.Def.Args[0]) && provesNonZeroSeenIR(analysis, lhs.Def.Args[0], instruction, seen) {
					return true
				}
			}
		}
	}
	return false
}

func isLeadingZerosShiftIR(fn *FunctionIR, shiftID, baseID ValueID) bool {
	if fn == nil || shiftID == NoValue || baseID == NoValue {
		return false
	}
	unwrapIntConvert := func(id ValueID) ValueID {
		for range 4 {
			v := fn.Value(id)
			if v == nil || v.Def == nil || v.Def.Operation != IROpConvert || len(v.Def.Args) != 1 || !isInteger(v.Type) {
				break
			}
			src := fn.Value(v.Def.Args[0])
			if src == nil || !isInteger(src.Type) {
				break
			}
			id = src.ID
		}
		return id
	}
	shiftVal := fn.Value(unwrapIntConvert(shiftID))
	if shiftVal == nil || shiftVal.Def == nil || shiftVal.Def.Operation != IROpCall || shiftVal.Def.Call == nil || len(shiftVal.Def.Call.Args) != 1 {
		return false
	}
	pkgPath, name := "", ""
	if callee := shiftVal.Def.Call.StaticCallee; callee != nil {
		pkgPath, name = callee.PkgPath, callee.Name
	} else if ext := shiftVal.Def.Call.StaticExt; ext != nil {
		pkgPath, name = ext.PkgPath, ext.Name
	}
	if pkgPath != "math/bits" {
		return false
	}
	switch name {
	case "LeadingZeros", "LeadingZeros32", "LeadingZeros64":
		return unwrapIntConvert(shiftVal.Def.Call.Args[0]) == unwrapIntConvert(baseID)
	default:
		return false
	}
}

// deriveStringParameterBoundsIR computes bounded string parameters from MIR
// call edges. The SSA-keyed bound map is filled as a temporary lowering view;
// new planning and call discovery use ValueIDs.
func deriveStringParameterBoundsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) {
	type callArgument struct {
		caller *functionAnalysis
		value  *ValueIR
	}
	if module == nil {
		return
	}
	parameters := make([]*ValueIR, 0)
	incoming := make(map[*ValueIR][]callArgument)
	for _, function := range module.Functions {
		analysis := analyses[function]
		if analysis == nil {
			continue
		}
		analysis.ParameterStringBoundsIR = make(map[ValueID]int64)
		for _, id := range function.Params {
			parameter := function.Value(id)
			if parameter != nil && isStringType(parameter.Type) {
				parameters = append(parameters, parameter)
			}
		}
	}
	for _, caller := range module.Functions {
		analysis := analyses[caller]
		if analysis == nil {
			continue
		}
		for _, block := range caller.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil || instruction.Call.StaticCallee == nil {
					continue
				}
				callee := instruction.Call.StaticCallee
				if len(instruction.Call.Args) != len(callee.Params) {
					continue
				}
				for index, parameterID := range callee.Params {
					parameter := callee.Value(parameterID)
					if parameter == nil || !isStringType(parameter.Type) {
						continue
					}
					argument := caller.Value(instruction.Call.Args[index])
					incoming[parameter] = append(incoming[parameter], callArgument{caller: analysis, value: argument})
				}
			}
		}
	}

	for pass := 0; pass < maxRangeAnalysisPasses; pass++ {
		changed := false
		for _, parameter := range parameters {
			var maximum int64
			known := false
			for _, argument := range incoming[parameter] {
				bound, ok := boundedStringLengthIR(argument.value, argument.caller, make(map[*ValueIR]bool))
				if !ok || bound > maxScratchpadValueSize {
					continue
				}
				maximum = max(maximum, bound)
				known = true
			}
			if !known || parameter.Function == nil {
				continue
			}
			analysis := analyses[parameter.Function]
			if analysis == nil {
				continue
			}
			previous, exists := analysis.ParameterStringBoundsIR[parameter.ID]
			if !exists || maximum > previous {
				analysis.ParameterStringBoundsIR[parameter.ID] = maximum
				changed = true
			}
		}
		if !changed {
			break
		}
	}

	valid := make(map[*ValueIR]bool, len(parameters))
	for _, parameter := range parameters {
		analysis := analyses[parameter.Function]
		bound, bounded := int64(0), false
		if analysis != nil {
			bound, bounded = analysis.ParameterStringBoundsIR[parameter.ID]
		}
		valid[parameter] = bounded && len(incoming[parameter]) != 0
		for _, argument := range incoming[parameter] {
			callBound, ok := boundedStringLengthIR(argument.value, argument.caller, make(map[*ValueIR]bool))
			if !ok || callBound > bound {
				valid[parameter] = false
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, parameter := range parameters {
			if !valid[parameter] {
				continue
			}
			for _, argument := range incoming[parameter] {
				if valueUsesUnboundedStringParameterIR(argument.value, valid, make(map[*ValueIR]bool)) {
					valid[parameter] = false
					changed = true
					break
				}
			}
		}
	}
	for _, parameter := range parameters {
		if valid[parameter] {
			continue
		}
		if analysis := analyses[parameter.Function]; analysis != nil {
			delete(analysis.ParameterStringBoundsIR, parameter.ID)
		}
	}
	refreshStringIndexProofsIR(module, analyses)
}

// refreshStringIndexProofsIR reruns string index checks after interprocedural
// parameter bounds have been finalized. Function analyses are built before
// those bounds exist, so an index in a helper can otherwise retain a false
// proof result even when its callers establish a finite byte bound.
func refreshStringIndexProofsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) {
	if module == nil {
		return
	}
	for _, function := range module.Functions {
		analysis := analyses[function]
		if analysis == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction == nil || instruction.Operation != IROpIndex || len(instruction.Args) != 2 {
					continue
				}
				base := function.Value(instruction.Args[0])
				if base == nil || !isStringType(base.Type) {
					continue
				}
				state, ok := analysis.StateBeforeIR[instruction]
				if !ok {
					continue
				}
				indexRange := rangeOfValueIR(function, instruction.Args[1], state)
				proven := analysis.IndexValueProofsIR[instruction] ||
					proveIndexIR(function, instruction.Args[0], instruction.Args[1], indexRange, analysis.Sizes, analysis)
				if !proven {
					if loopRange, canonical := canonicalStringLoopIndexRangeIR(function, instruction, instruction.Args[0], instruction.Args[1], analysis); canonical {
						proven = proveIndexIR(function, instruction.Args[0], instruction.Args[1], loopRange, analysis.Sizes, analysis)
					} else if _, ok := runtimeCheckedSliceIndexRangeIR(function, instruction.Args[0], instruction.Args[1], analysis); ok {
						proven = true
					}
				}
				analysis.IndexValueProofsIR[instruction] = proven
			}
		}
	}
}

// canonicalStringLoopIndexRangeIR recognizes a loop whose body is dominated
// by `index := 0; index < len(value); index++`. The branch itself proves every
// body access is below the runtime string length, independent of interval
// widening in the loop state.
func canonicalStringLoopIndexRangeIR(function *FunctionIR, access *InstructionIR, stringID, indexID ValueID, analysis *functionAnalysis) (integerRange, bool) {
	if function == nil || access == nil || access.Block == nil || analysis == nil {
		return integerRange{}, false
	}
	index := function.Value(indexID)
	if index == nil || index.Def == nil || index.Def.Operation != IROpPhi || index.Def.Block == nil || len(index.Def.PhiEdges) != 2 {
		return integerRange{}, false
	}
	header := index.Def.Block
	if len(header.Instructions) == 0 {
		return integerRange{}, false
	}
	branch := header.Instructions[len(header.Instructions)-1]
	if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 || len(branch.Targets) != 2 ||
		branch.Targets[0] == nil || !branch.Targets[0].Dominates(access.Block) {
		return integerRange{}, false
	}
	condition := function.Value(branch.Args[0])
	if condition == nil || condition.Def == nil || condition.Def.Operation != IROpBinOp || condition.Def.Token != token.LSS ||
		len(condition.Def.Args) != 2 || condition.Def.Args[0] != indexID {
		return integerRange{}, false
	}
	bound := function.Value(condition.Def.Args[1])
	if bound == nil || bound.Def == nil || bound.Def.Operation != IROpCall || bound.Def.Call == nil ||
		bound.Def.Call.Builtin != "len" || len(bound.Def.Call.Args) != 1 || bound.Def.Call.Args[0] != stringID {
		return integerRange{}, false
	}
	maximum, bounded := boundedStringLengthIR(function.Value(stringID), analysis, make(map[*ValueIR]bool))
	if !bounded || maximum < 0 {
		return integerRange{}, false
	}
	initialFound, backedgeFound := false, false
	for _, edge := range index.Def.PhiEdges {
		if edge.Value == NoValue || edge.Pred == nil {
			return integerRange{}, false
		}
		if initial, constant := constantInt64IR(function, edge.Value); constant && initial == 0 && edge.Pred != header {
			if initialFound {
				return integerRange{}, false
			}
			initialFound = true
			continue
		}
		increment := function.Value(edge.Value)
		if increment == nil || increment.Def == nil || increment.Def.Operation != IROpBinOp || increment.Def.Token != token.ADD ||
			increment.Def.Block != edge.Pred || len(increment.Def.Args) != 2 || !header.Dominates(edge.Pred) {
			return integerRange{}, false
		}
		left, right := increment.Def.Args[0], increment.Def.Args[1]
		if left != indexID {
			left, right = right, left
		}
		one, constant := constantInt64IR(function, right)
		if left != indexID || !constant || one != 1 || backedgeFound {
			return integerRange{}, false
		}
		backedgeFound = true
	}
	if !initialFound || !backedgeFound || maximum == 0 {
		return integerRange{}, false
	}
	return integerRange{Min: new(big.Int), Max: big.NewInt(maximum - 1)}, true
}

func valueUsesUnboundedStringParameterIR(value *ValueIR, valid map[*ValueIR]bool, seen map[*ValueIR]bool) bool {
	if value == nil || seen[value] {
		return false
	}
	seen[value] = true
	if value.Kind == ValParam && isStringType(value.Type) {
		return !valid[value]
	}
	if value.Def == nil || value.Function == nil {
		return false
	}
	for _, argument := range value.Def.Args {
		if valueUsesUnboundedStringParameterIR(value.Function.Value(argument), valid, seen) {
			return true
		}
	}
	return false
}

type integerRange = mir.IntegerRange

func scalarBounds(typ types.Type) (uMin, uMax uint64, sMin, sMax int64, signed, ok bool) {
	if typ == nil {
		return 0, 0, 0, 0, false, false
	}
	if isBool(typ) {
		return 0, 1, 0, 1, false, true
	}
	if !isInteger(typ) {
		return 0, 0, 0, 0, false, false
	}
	width := scalarWidth(typ)
	if isSigned(typ) {
		if width >= 64 {
			return 0, math.MaxUint64, math.MinInt64, math.MaxInt64, true, true
		}
		hi := int64(1)<<(width-1) - 1
		return 0, math.MaxUint64, -hi - 1, hi, true, true
	}
	if width >= 64 {
		return 0, math.MaxUint64, math.MinInt64, math.MaxInt64, false, true
	}
	hi := (uint64(1) << width) - 1
	return 0, hi, 0, int64(hi), false, true
}

func valFromRange(r integerRange) (isa.Val, bool, bool) {
	if r.Min == nil || r.Max == nil || r.Min.Cmp(r.Max) > 0 {
		return isa.Val{}, false, false
	}
	if r.Min.Sign() >= 0 && r.Max.IsUint64() {
		u0, u1 := r.Min.Uint64(), r.Max.Uint64()
		if u1 <= math.MaxInt64 {
			return isa.ValRange(u0, u1, int64(u0), int64(u1)), false, true
		}
		return isa.ValRange(u0, u1, math.MinInt64, math.MaxInt64), false, true
	}
	if r.Min.IsInt64() && r.Max.IsInt64() {
		s0, s1 := r.Min.Int64(), r.Max.Int64()
		if s1 < 0 {
			return isa.ValRange(uint64(s0), uint64(s1), s0, s1), true, true
		}
		return isa.ValRange(0, math.MaxUint64, s0, s1), true, true
	}
	return isa.Val{}, false, false
}

func rangeFromUint(lo, hi uint64) integerRange {
	return integerRange{Min: new(big.Int).SetUint64(lo), Max: new(big.Int).SetUint64(hi)}
}

func rangeFromInt(lo, hi int64) integerRange {
	return integerRange{Min: big.NewInt(lo), Max: big.NewInt(hi)}
}

func rangeFromVal(v isa.Val, signed bool) integerRange {
	if signed {
		return rangeFromInt(v.SMin, v.SMax)
	}
	return rangeFromUint(v.UMin, v.UMax)
}

func isZeroRange(value integerRange) bool {
	return value.Min != nil && value.Max != nil && value.Min.Sign() == 0 && value.Max.Sign() == 0
}

func refineIntervals(left, right integerRange, operator token.Token) (integerRange, integerRange) {
	lv, ls, lok := valFromRange(left)
	rv, rs, rok := valFromRange(right)
	if lok && rok {
		signed := ls || rs
		// If one side is negative and the other exceeds MaxInt64, fall back to big.Int below.
		if !(signed && (lv.UMax > math.MaxInt64 && !ls || rv.UMax > math.MaxInt64 && !rs)) {
			var jmp asm.JumpOp
			switch operator {
			case token.EQL:
				jmp = asm.JEq
			case token.NEQ:
				jmp = asm.JNE
			case token.LSS:
				if signed {
					jmp = asm.JSLT
				} else {
					jmp = asm.JLT
				}
			case token.LEQ:
				if signed {
					jmp = asm.JSLE
				} else {
					jmp = asm.JLE
				}
			case token.GTR:
				if signed {
					jmp = asm.JSGT
				} else {
					jmp = asm.JGT
				}
			case token.GEQ:
				if signed {
					jmp = asm.JSGE
				} else {
					jmp = asm.JGE
				}
			}
			if jmp != 0 {
				nl, nr, feasible := isa.RefineBranch(jmp, false, true, lv, rv)
				if feasible {
					return rangeFromVal(nl, signed), rangeFromVal(nr, signed)
				}
				return integerRange{Min: big.NewInt(1), Max: big.NewInt(0)}, integerRange{Min: big.NewInt(1), Max: big.NewInt(0)}
			}
		}
	}
	newLeft, newRight := copyRange(left), copyRange(right)
	switch operator {
	case token.EQL:
		return intersectRange(left, right), intersectRange(right, left)
	case token.LSS:
		newLeft.Max = minBig(newLeft.Max, new(big.Int).Sub(right.Max, big.NewInt(1)))
		newRight.Min = maxBig(newRight.Min, new(big.Int).Add(left.Min, big.NewInt(1)))
	case token.LEQ:
		newLeft.Max = minBig(newLeft.Max, right.Max)
		newRight.Min = maxBig(newRight.Min, left.Min)
	case token.GTR:
		newLeft.Min = maxBig(newLeft.Min, new(big.Int).Add(right.Min, big.NewInt(1)))
		newRight.Max = minBig(newRight.Max, new(big.Int).Sub(left.Max, big.NewInt(1)))
	case token.GEQ:
		newLeft.Min = maxBig(newLeft.Min, right.Min)
		newRight.Max = minBig(newRight.Max, left.Max)
	}
	return newLeft, newRight
}

func inverseComparison(operator token.Token) token.Token {
	switch operator {
	case token.EQL:
		return token.NEQ
	case token.NEQ:
		return token.EQL
	case token.LSS:
		return token.GEQ
	case token.LEQ:
		return token.GTR
	case token.GTR:
		return token.LEQ
	case token.GEQ:
		return token.LSS
	default:
		return operator
	}
}

func reverseComparison(operator token.Token) token.Token {
	switch operator {
	case token.LSS:
		return token.GTR
	case token.LEQ:
		return token.GEQ
	case token.GTR:
		return token.LSS
	case token.GEQ:
		return token.LEQ
	default:
		return operator
	}
}

func fullRange(typ types.Type) integerRange {
	u0, u1, s0, s1, signed, ok := scalarBounds(typ)
	if !ok {
		return rangeFromUint(0, math.MaxUint64)
	}
	if signed {
		return rangeFromInt(s0, s1)
	}
	return rangeFromUint(u0, u1)
}

func exactRange(value *big.Int) integerRange {
	return integerRange{Min: new(big.Int).Set(value), Max: new(big.Int).Set(value)}
}

func copyRange(value integerRange) integerRange {
	if value.Min == nil || value.Max == nil {
		return integerRange{}
	}
	return integerRange{Min: new(big.Int).Set(value.Min), Max: new(big.Int).Set(value.Max)}
}

func clampRange(valueRange integerRange, typ types.Type) integerRange {
	u0, u1, s0, s1, signed, ok := scalarBounds(typ)
	if ok {
		if v, vs, vok := valFromRange(valueRange); vok {
			if signed && vs {
				lo, hi := max(v.SMin, s0), min(v.SMax, s1)
				if lo > hi {
					return rangeFromInt(s0, s1)
				}
				return rangeFromInt(lo, hi)
			}
			if !signed && !vs {
				lo, hi := max(v.UMin, u0), min(v.UMax, u1)
				if lo > hi {
					return rangeFromUint(u0, u1)
				}
				return rangeFromUint(lo, hi)
			}
		}
	}
	bounds := fullRange(typ)
	clamped := integerRange{Min: maxBig(valueRange.Min, bounds.Min), Max: minBig(valueRange.Max, bounds.Max)}
	if clamped.Min.Cmp(clamped.Max) > 0 {
		return bounds
	}
	return clamped
}

func joinRange(left, right integerRange, typ types.Type, widen bool) integerRange {
	u0, u1, s0, s1, signed, ok := scalarBounds(typ)
	if ok {
		lv, ls, lok := valFromRange(left)
		rv, rs, rok := valFromRange(right)
		if lok && rok && !(signed && (!ls && lv.UMax > math.MaxInt64 || !rs && rv.UMax > math.MaxInt64)) && !(!signed && (ls || rs)) {
			if signed {
				lo, hi := min(lv.SMin, rv.SMin), max(lv.SMax, rv.SMax)
				if widen {
					if lo < lv.SMin {
						lo = s0
					}
					if hi > lv.SMax {
						hi = s1
					}
				}
				return clampRange(rangeFromInt(lo, hi), typ)
			}
			lo, hi := min(lv.UMin, rv.UMin), max(lv.UMax, rv.UMax)
			if widen {
				if lo < lv.UMin {
					lo = u0
				}
				if hi > lv.UMax {
					hi = u1
				}
			}
			return clampRange(rangeFromUint(lo, hi), typ)
		}
	}
	joined := integerRange{Min: minBig(left.Min, right.Min), Max: maxBig(left.Max, right.Max)}
	if widen {
		bounds := fullRange(typ)
		if left.Min.Cmp(joined.Min) > 0 {
			joined.Min = bounds.Min
		}
		if left.Max.Cmp(joined.Max) < 0 {
			joined.Max = bounds.Max
		}
	}
	return clampRange(joined, typ)
}

func intersectRange(left, right integerRange) integerRange {
	return integerRange{Min: maxBig(left.Min, right.Min), Max: minBig(left.Max, right.Max)}
}

func addInt64Checked(a, b int64) (int64, bool) {
	sum := a + b
	if (b > 0 && sum < a) || (b < 0 && sum > a) {
		return 0, false
	}
	return sum, true
}

func subInt64Checked(a, b int64) (int64, bool) {
	diff := a - b
	if (b > 0 && diff > a) || (b < 0 && diff < a) {
		return 0, false
	}
	return diff, true
}

func mulInt64Checked(a, b int64) (int64, bool) {
	if a == 0 || b == 0 {
		return 0, true
	}
	if a == math.MinInt64 && b == -1 || b == math.MinInt64 && a == -1 {
		return 0, false
	}
	prod := a * b
	if prod/b != a {
		return 0, false
	}
	return prod, true
}

func addRanges(left, right integerRange, typ types.Type) integerRange {
	u0, u1, s0, s1, signed, ok := scalarBounds(typ)
	if ok {
		lv, ls, lok := valFromRange(left)
		rv, rs, rok := valFromRange(right)
		if lok && rok {
			if signed && !(lv.UMax > math.MaxInt64 && !ls) && !(rv.UMax > math.MaxInt64 && !rs) {
				lo, ok1 := addInt64Checked(lv.SMin, rv.SMin)
				hi, ok2 := addInt64Checked(lv.SMax, rv.SMax)
				if ok1 && ok2 && lo >= s0 && hi <= s1 {
					return rangeFromInt(lo, hi)
				}
				return rangeFromInt(s0, s1)
			}
			if !signed && !ls && !rs {
				lo, c1 := bits.Add64(lv.UMin, rv.UMin, 0)
				hi, c2 := bits.Add64(lv.UMax, rv.UMax, 0)
				if c1 == 0 && c2 == 0 && lo >= u0 && hi <= u1 {
					return rangeFromUint(lo, hi)
				}
				return rangeFromUint(u0, u1)
			}
		}
	}
	return checkedRange(integerRange{Min: new(big.Int).Add(left.Min, right.Min), Max: new(big.Int).Add(left.Max, right.Max)}, typ)
}

func subtractRanges(left, right integerRange, typ types.Type) integerRange {
	u0, u1, s0, s1, signed, ok := scalarBounds(typ)
	if ok {
		lv, ls, lok := valFromRange(left)
		rv, rs, rok := valFromRange(right)
		if lok && rok {
			if signed && !(lv.UMax > math.MaxInt64 && !ls) && !(rv.UMax > math.MaxInt64 && !rs) {
				lo, ok1 := subInt64Checked(lv.SMin, rv.SMax)
				hi, ok2 := subInt64Checked(lv.SMax, rv.SMin)
				if ok1 && ok2 && lo >= s0 && hi <= s1 {
					return rangeFromInt(lo, hi)
				}
				return rangeFromInt(s0, s1)
			}
			if !signed && !ls && !rs {
				lo, b1 := bits.Sub64(lv.UMin, rv.UMax, 0)
				hi, b2 := bits.Sub64(lv.UMax, rv.UMin, 0)
				if b1 == 0 && b2 == 0 && lo >= u0 && hi <= u1 {
					return rangeFromUint(lo, hi)
				}
				return rangeFromUint(u0, u1)
			}
		}
	}
	return checkedRange(integerRange{Min: new(big.Int).Sub(left.Min, right.Max), Max: new(big.Int).Sub(left.Max, right.Min)}, typ)
}

func multiplyRanges(left, right integerRange, typ types.Type) integerRange {
	u0, u1, s0, s1, signed, ok := scalarBounds(typ)
	if ok {
		lv, ls, lok := valFromRange(left)
		rv, rs, rok := valFromRange(right)
		if lok && rok {
			if !signed && !ls && !rs {
				hi1, lo := bits.Mul64(lv.UMin, rv.UMin)
				hi2, hi := bits.Mul64(lv.UMax, rv.UMax)
				if hi1 == 0 && hi2 == 0 && lo >= u0 && hi <= u1 {
					return rangeFromUint(lo, hi)
				}
				return rangeFromUint(u0, u1)
			}
			if signed && !(lv.UMax > math.MaxInt64 && !ls) && !(rv.UMax > math.MaxInt64 && !rs) {
				p0, ok0 := mulInt64Checked(lv.SMin, rv.SMin)
				p1, ok1 := mulInt64Checked(lv.SMin, rv.SMax)
				p2, ok2 := mulInt64Checked(lv.SMax, rv.SMin)
				p3, ok3 := mulInt64Checked(lv.SMax, rv.SMax)
				if ok0 && ok1 && ok2 && ok3 {
					lo := min(min(p0, p1), min(p2, p3))
					hi := max(max(p0, p1), max(p2, p3))
					if lo >= s0 && hi <= s1 {
						return rangeFromInt(lo, hi)
					}
				}
				return rangeFromInt(s0, s1)
			}
		}
	}
	products := []*big.Int{
		new(big.Int).Mul(left.Min, right.Min),
		new(big.Int).Mul(left.Min, right.Max),
		new(big.Int).Mul(left.Max, right.Min),
		new(big.Int).Mul(left.Max, right.Max),
	}
	minimum, maximum := products[0], products[0]
	for _, product := range products[1:] {
		minimum, maximum = minBig(minimum, product), maxBig(maximum, product)
	}
	return checkedRange(integerRange{Min: minimum, Max: maximum}, typ)
}

func multiplyRange(value integerRange, factor int64) integerRange {
	if v, signed, ok := valFromRange(value); ok && (signed || v.UMax <= math.MaxInt64) {
		lo, ok1 := mulInt64Checked(v.SMin, factor)
		hi, ok2 := mulInt64Checked(v.SMax, factor)
		if ok1 && ok2 {
			return rangeFromInt(min(lo, hi), max(lo, hi))
		}
	}
	return integerRange{
		Min: new(big.Int).Mul(value.Min, big.NewInt(factor)),
		Max: new(big.Int).Mul(value.Max, big.NewInt(factor)),
	}
}

func addExactOffset(value integerRange, offset int64) integerRange {
	if v, signed, ok := valFromRange(value); ok && (signed || v.UMax <= math.MaxInt64) {
		lo, ok1 := addInt64Checked(v.SMin, offset)
		hi, ok2 := addInt64Checked(v.SMax, offset)
		if ok1 && ok2 {
			return rangeFromInt(lo, hi)
		}
	}
	return integerRange{Min: new(big.Int).Add(value.Min, big.NewInt(offset)), Max: new(big.Int).Add(value.Max, big.NewInt(offset))}
}

func addExactRanges(left, right integerRange) integerRange {
	lv, ls, lok := valFromRange(left)
	rv, rs, rok := valFromRange(right)
	if lok && rok && (ls || lv.UMax <= math.MaxInt64) && (rs || rv.UMax <= math.MaxInt64) {
		lo, ok1 := addInt64Checked(lv.SMin, rv.SMin)
		hi, ok2 := addInt64Checked(lv.SMax, rv.SMax)
		if ok1 && ok2 {
			return rangeFromInt(lo, hi)
		}
	}
	return integerRange{Min: new(big.Int).Add(left.Min, right.Min), Max: new(big.Int).Add(left.Max, right.Max)}
}

func checkedRange(value integerRange, typ types.Type) integerRange {
	bounds := fullRange(typ)
	if value.Min.Cmp(bounds.Min) < 0 || value.Max.Cmp(bounds.Max) > 0 {
		return bounds
	}
	return value
}

func convertRange(valueRange integerRange, destination types.Type) integerRange {
	u0, u1, s0, s1, signed, ok := scalarBounds(destination)
	if ok {
		if v, vs, vok := valFromRange(valueRange); vok {
			if signed && (vs || v.UMax <= math.MaxInt64) {
				if v.SMin >= s0 && v.SMax <= s1 {
					return copyRange(valueRange)
				}
				return rangeFromInt(s0, s1)
			}
			if !signed && !vs {
				if v.UMin >= u0 && v.UMax <= u1 {
					return copyRange(valueRange)
				}
				return rangeFromUint(u0, u1)
			}
		}
	}
	bounds := fullRange(destination)
	if valueRange.Min.Cmp(bounds.Min) >= 0 && valueRange.Max.Cmp(bounds.Max) <= 0 {
		return valueRange
	}
	return bounds
}

func minBig(left, right *big.Int) *big.Int {
	if left.Cmp(right) <= 0 {
		return new(big.Int).Set(left)
	}
	return new(big.Int).Set(right)
}

func maxBig(left, right *big.Int) *big.Int {
	if left.Cmp(right) >= 0 {
		return new(big.Int).Set(left)
	}
	return new(big.Int).Set(right)
}

func equalRange(left, right integerRange) bool {
	if left.Min == nil || left.Max == nil || right.Min == nil || right.Max == nil {
		return left.Min == nil && left.Max == nil && right.Min == nil && right.Max == nil
	}
	return left.Min.Cmp(right.Min) == 0 && left.Max.Cmp(right.Max) == 0
}

func rangeString(value integerRange) string {
	if value.Min == nil || value.Max == nil {
		return "unknown"
	}
	return fmt.Sprintf("[%s, %s]", value.Min.String(), value.Max.String())
}

func indexRangeDescription(value integerRange, typ types.Type) string {
	if equalRange(value, fullRange(typ)) {
		return "unknown"
	}
	return rangeString(value)
}

// constantArrayRangeOmissions identifies SSA work produced for the expression
// of an index-only array range. Go does not evaluate that expression when its
// length is constant. The frontend can still leave dead loads or address
// computations for the expression in SSA, so remove only instructions whose
// results have no uses outside that expression. Calls and receives make the
// length nonconstant and are deliberately excluded. Source positions form a
// coarse candidate set, not a one-to-one AST-to-SSA mapping; the use walk keeps
// any candidate that contributes to an operation outside the range expression.
func constantArrayRangeOmissionsIR(function *FunctionIR, info *types.Info) map[*InstructionIR]bool {
	omitted := make(map[*InstructionIR]bool)
	if function == nil || info == nil {
		return omitted
	}
	var body *ast.BlockStmt
	switch syntax := function.Syntax.(type) {
	case *ast.FuncDecl:
		body = syntax.Body
	case *ast.FuncLit:
		body = syntax.Body
	default:
		return omitted
	}
	if body == nil {
		return omitted
	}
	ast.Inspect(body, func(node ast.Node) bool {
		if node == nil {
			return false
		}
		if _, nested := node.(*ast.FuncLit); nested {
			return false
		}
		rangeStmt, ok := node.(*ast.RangeStmt)
		if !ok || rangeStmt.Value != nil || !isConstantLengthArrayType(info.TypeOf(rangeStmt.X)) || rangeExpressionHasCallOrReceive(rangeStmt.X) {
			return true
		}
		candidates := make(map[*InstructionIR]bool)
		producers := make(map[ValueID]*InstructionIR)
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction == nil || !instruction.Position.IsValid() || instruction.Position < rangeStmt.X.Pos() || instruction.Position >= rangeStmt.X.End() {
					continue
				}
				candidates[instruction] = true
				if instruction.ID != NoValue {
					producers[instruction.ID] = instruction
				}
			}
		}
		if len(candidates) == 0 {
			return true
		}
		live := make(map[*InstructionIR]bool)
		worklist := make([]*InstructionIR, 0, len(candidates))
		markLive := func(instruction *InstructionIR) {
			if instruction != nil && candidates[instruction] && !live[instruction] {
				live[instruction] = true
				worklist = append(worklist, instruction)
			}
		}
		for instruction := range candidates {
			if instruction.Operation == IROpStore && rangeLiteralStoreIR(function, instruction, producers, make(map[ValueID]bool)) {
				continue
			}
			if instruction.ID == NoValue {
				markLive(instruction)
				continue
			}
			value := function.Value(instruction.ID)
			if value == nil || len(value.Users) == 0 {
				continue
			}
			for _, user := range value.Users {
				if !candidates[user] && user.Operation != IROpRange {
					markLive(instruction)
					break
				}
			}
		}
		for len(worklist) != 0 {
			instruction := worklist[0]
			worklist = worklist[1:]
			// For an index-only range over a fixed array, the range iterator
			// obtains its length from the type and does not evaluate the source
			// expression. Keep the range operation but do not keep its operands.
			if instruction.Operation == IROpRange {
				continue
			}
			for _, operand := range instruction.Args {
				if producer := producers[operand]; producer != nil {
					markLive(producer)
				}
			}
		}
		for instruction := range candidates {
			if !live[instruction] {
				omitted[instruction] = true
			}
		}
		return true
	})
	return omitted
}

func rangeLiteralStoreIR(function *FunctionIR, store *InstructionIR, candidates map[ValueID]*InstructionIR, seen map[ValueID]bool) bool {
	if function == nil || store == nil || store.Operation != IROpStore || len(store.Args) != 2 {
		return false
	}
	if seen == nil {
		seen = make(map[ValueID]bool)
	}
	memo := make(map[ValueID]bool)
	var candidateAddress func(ValueID) bool
	candidateAddress = func(id ValueID) bool {
		if id == NoValue {
			return false
		}
		if cached, ok := memo[id]; ok {
			return cached
		}
		if seen[id] {
			return false
		}
		seen[id] = true
		var ok bool
		if producer := candidates[id]; producer != nil {
			switch producer.Operation {
			case IROpAlloc:
				ok = true
			case IROpFieldAddr, IROpIndexAddr, IROpChangeType, IROpConvert:
				if len(producer.Args) != 0 {
					ok = candidateAddress(producer.Args[0])
				}
			}
		}
		delete(seen, id)
		memo[id] = ok
		return ok
	}
	return candidateAddress(store.Args[0])
}

func isConstantLengthArrayType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	switch typ := types.Unalias(typ).Underlying().(type) {
	case *types.Array:
		return true
	case *types.Pointer:
		_, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array)
		return ok
	default:
		return false
	}
}

func rangeExpressionHasCallOrReceive(expression ast.Expr) bool {
	hasCallOrReceive := false
	ast.Inspect(expression, func(node ast.Node) bool {
		if node == nil || hasCallOrReceive {
			return false
		}
		switch node := node.(type) {
		case *ast.CallExpr:
			hasCallOrReceive = true
		case *ast.UnaryExpr:
			hasCallOrReceive = node.Op == token.ARROW
		case *ast.FuncLit:
			return false
		}
		return !hasCallOrReceive
	})
	return hasCallOrReceive
}

type sliceParameterProofAccumulatorIR struct {
	proof       dynamicSliceProofIR
	seen        int
	valid       bool
	initialized bool
}

// nilSliceDescriptorProofIR describes a typed nil slice without claiming that
// it has backing storage. Its zero descriptor is still useful when a nil slice
// crosses a variadic call boundary: the callee receives exact length and
// capacity facts, while backing remains NoValue.
func nilSliceDescriptorProofIR(value *ValueIR) (dynamicSliceProofIR, bool) {
	if value == nil || !value.IsNil() {
		return dynamicSliceProofIR{}, false
	}
	slice, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
	if !ok {
		return dynamicSliceProofIR{}, false
	}
	zero := exactRange(new(big.Int))
	return dynamicSliceProofIR{
		Backing: NoValue, Element: slice.Elem(), Low: copyRange(zero),
		Length: copyRange(zero), Capacity: copyRange(zero), CapacityUpper: 0,
		StartOffset: copyRange(zero), BackingEnd: copyRange(zero),
	}, true
}

func exactZeroRange(value integerRange) bool {
	return value.Min != nil && value.Max != nil && value.Min.Sign() == 0 && value.Max.Sign() == 0
}

func equalParameterSliceProofsIR(left, right map[*ValueIR]dynamicSliceProofIR) bool {
	if len(left) != len(right) {
		return false
	}
	for parameter, a := range left {
		b, ok := right[parameter]
		if !ok || a.Backing != b.Backing || !types.Identical(a.Element, b.Element) || a.CapacityUpper != b.CapacityUpper ||
			!equalRange(a.Length, b.Length) || !equalRange(a.Capacity, b.Capacity) || !equalRange(a.BackingEnd, b.BackingEnd) {
			return false
		}
	}
	return true
}

func deriveSliceParameterProofsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) map[*FunctionIR]map[*ValueIR]dynamicSliceProofIR {
	accumulators := make(map[*FunctionIR]map[*ValueIR]*sliceParameterProofAccumulatorIR)
	accumulatorFor := func(function *FunctionIR, parameter *ValueIR) *sliceParameterProofAccumulatorIR {
		byParameter := accumulators[function]
		if byParameter == nil {
			byParameter = make(map[*ValueIR]*sliceParameterProofAccumulatorIR)
			accumulators[function] = byParameter
		}
		accumulator := byParameter[parameter]
		if accumulator == nil {
			accumulator = &sliceParameterProofAccumulatorIR{valid: true}
			byParameter[parameter] = accumulator
		}
		return accumulator
	}
	if module == nil {
		return nil
	}
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Caller == nil || edge.Callee == nil || edge.CallSite == nil ||
			(edge.Kind != CallDirect && edge.Kind != CallInterface) || len(edge.Arguments) != len(edge.Callee.Params) {
			continue
		}
		callerAnalysis := analyses[edge.Caller]
		if callerAnalysis == nil {
			continue
		}
		_, hasState := callerAnalysis.StateBeforeIR[edge.CallSite]
		for index, parameterID := range edge.Callee.Params {
			parameter := edge.Callee.Value(parameterID)
			if parameter == nil || !supportedSliceParameterType(parameter.Type) {
				continue
			}
			accumulator := accumulatorFor(edge.Callee, parameter)
			accumulator.seen++
			if !hasState {
				accumulator.valid = false
				continue
			}
			argument := edge.Caller.Value(edge.Arguments[index])
			proof, ok := dynamicSliceProofForValueIR(argument, callerAnalysis)
			if !ok {
				proof, ok = nilSliceDescriptorProofIR(argument)
			}
			emptyWithoutBacking := ok && proof.Backing == NoValue && proof.CapacityUpper == 0 &&
				exactZeroRange(proof.Low) && exactZeroRange(proof.Length) && exactZeroRange(proof.Capacity) &&
				exactZeroRange(proof.StartOffset) && exactZeroRange(proof.BackingEnd)
			if !ok || (!emptyWithoutBacking && (proof.Backing == NoValue || proof.CapacityUpper <= 0)) || proof.Length.Min == nil || proof.Length.Max == nil ||
				proof.Capacity.Min == nil || proof.Capacity.Max == nil || proof.BackingEnd.Max == nil || proof.Length.Min.Sign() < 0 ||
				proof.Capacity.Min.Sign() < 0 || !proof.Capacity.Max.IsInt64() || !proof.BackingEnd.Max.IsInt64() {
				accumulator.valid = false
				continue
			}
			sliceType, ok := types.Unalias(parameter.Type).Underlying().(*types.Slice)
			if !ok {
				accumulator.valid = false
				continue
			}
			element := sliceType.Elem()
			stride := callerAnalysis.Sizes.Sizeof(element)
			if stride < 0 || (stride == 0 && !emptyWithoutBacking) ||
				(stride > 0 && proof.CapacityUpper > maxStackBytes/stride) ||
				proof.Capacity.Max.Int64() > proof.CapacityUpper || proof.Length.Max.Cmp(proof.Capacity.Min) > 0 {
				accumulator.valid = false
				continue
			}
			if !emptyWithoutBacking {
				proof.Backing = parameter.ID
			}
			proof.Element = element
			proof.Low = exactRange(big.NewInt(0))
			proof.StartOffset = exactRange(big.NewInt(0))
			proof.BackingEnd = copyRange(proof.Capacity)
			if !accumulator.initialized {
				accumulator.proof = proof
				accumulator.initialized = true
				continue
			}
			if !types.Identical(types.Unalias(accumulator.proof.Element), types.Unalias(proof.Element)) {
				accumulator.valid = false
				continue
			}
			accumulator.proof.Length = joinRange(accumulator.proof.Length, proof.Length, types.Typ[types.Int], false)
			accumulator.proof.Capacity = joinRange(accumulator.proof.Capacity, proof.Capacity, types.Typ[types.Int], false)
			accumulator.proof.CapacityUpper = max(accumulator.proof.CapacityUpper, proof.CapacityUpper)
			if accumulator.proof.Backing == NoValue && proof.Backing != NoValue {
				accumulator.proof.Backing = parameter.ID
			}
			accumulator.proof.BackingEnd = copyRange(accumulator.proof.Capacity)
		}
	}
	result := make(map[*FunctionIR]map[*ValueIR]dynamicSliceProofIR)
	for function, byParameter := range accumulators {
		for parameter, accumulator := range byParameter {
			if !accumulator.valid || !accumulator.initialized || accumulator.seen == 0 {
				continue
			}
			if result[function] == nil {
				result[function] = make(map[*ValueIR]dynamicSliceProofIR)
			}
			result[function][parameter] = accumulator.proof
		}
	}
	return result
}

// exactStringLengthSSA keeps constant string length analysis on the Go frontend
// side of the MIR boundary. Backend passes use exactStringLength on ValueIR.

type pointerKind = mir.PointerKind

const (
	pointerUnknown     = mir.PointerUnknown
	pointerStack       = mir.PointerStack
	pointerGlobalData  = mir.PointerGlobalData
	pointerMapValue    = mir.PointerMapValue
	pointerContext     = mir.PointerContext
	pointerOwnedObject = mir.PointerOwnedObject
	pointerArena       = mir.PointerArena
	pointerKernel      = mir.PointerKernel
)

type kernelPointerProof = mir.KernelPointerProof

func entryParameterProofsIR(function *FunctionIR, params []EntryParamProofInput) (map[*ValueIR]dynamicSliceProofIR, map[*ValueIR]kernelPointerProof) {
	if function == nil || len(params) == 0 {
		return nil, nil
	}
	var slices map[*ValueIR]dynamicSliceProofIR
	var kernels map[*ValueIR]kernelPointerProof
	for _, param := range params {
		if param.SourceIndex < 0 || param.SourceIndex >= len(function.Params) {
			continue
		}
		parameter := function.Value(function.Params[param.SourceIndex])
		if parameter == nil || parameter.Kind != ValParam {
			continue
		}
		if param.Projection != nil {
			if kernels == nil {
				kernels = make(map[*ValueIR]kernelPointerProof)
			}
			kernels[parameter] = kernelPointerProof{
				Projection: param.Projection,
				Trusted:    true,
				NonNil:     !param.Nullable,
			}
		}
		if param.IsVariadic {
			if sliceType, ok := types.Unalias(param.Typ).Underlying().(*types.Slice); ok {
				if slices == nil {
					slices = make(map[*ValueIR]dynamicSliceProofIR)
				}
				count := int64(param.VariadicCount)
				slices[parameter] = dynamicSliceProofIR{
					Backing:       parameter.ID,
					Element:       sliceType.Elem(),
					Low:           exactRange(big.NewInt(0)),
					Length:        exactRange(big.NewInt(count)),
					Capacity:      exactRange(big.NewInt(count)),
					CapacityUpper: count,
					StartOffset:   exactRange(big.NewInt(0)),
					BackingEnd:    exactRange(big.NewInt(count)),
				}
			}
		}
		if param.KernelPointer == "Task" {
			if kernels == nil {
				kernels = make(map[*ValueIR]kernelPointerProof)
			}
			kernels[parameter] = kernelPointerProof{
				Projection: &taskProjection,
				// bindTrampolineParam accepts this marker only after matching the
				// source parameter against a BTF task_struct pointer. Preserve that
				// entry provenance, while retaining the nullable check below.
				Trusted: isBTFStructPointerNamed(param.Reference, "task_struct"),
				NonNil:  !param.Nullable,
			}
		}
		if param.KernelPointer == "BinaryParameters" {
			if kernels == nil {
				kernels = make(map[*ValueIR]kernelPointerProof)
			}
			kernels[parameter] = kernelPointerProof{
				Projection: &binaryParametersProjection,
				Trusted:    true,
				NonNil:     !param.Nullable,
			}
		}
	}
	return slices, kernels
}

func deriveKernelParameterProofsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) map[*FunctionIR]map[*ValueIR]kernelPointerProof {
	results := make(map[*FunctionIR]map[*ValueIR]kernelPointerProof)
	rejected := make(map[*ValueIR]bool)
	if module == nil {
		return results
	}
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Callee == nil || edge.Caller == nil || edge.CallSite == nil || edge.Kind != CallDirect {
			continue
		}
		callee := edge.Callee
		caller := analyses[edge.Caller]
		for index, parameterID := range callee.Params {
			parameter := callee.Value(parameterID)
			if parameter == nil || rejected[parameter] {
				continue
			}
			interfaceType := module.InterfaceParamIR[parameter]
			isKernelInterfaceParam := interfaceType != nil && isKernelFilePointerType(interfaceType, module.SourcePackagePath)
			if !isPointerType(parameter.Type) && !isKernelInterfaceParam {
				continue
			}

			var proof kernelPointerProof
			if caller != nil && index < len(edge.Arguments) {
				argument := edge.Caller.Value(edge.Arguments[index])
				if pointer, ok := caller.PointerAtIR(argument, edge.CallSite); ok && pointer.Kind == pointerKernel && pointer.Kernel != nil {
					if pointer.Kernel.Identifies(parameter.Type, module.SourcePackagePath) ||
						(isKernelInterfaceParam && pointer.Kernel == &kernelFileProjection) {
						state := caller.StateBeforeIR[edge.CallSite]
						proof = kernelPointerProof{
							Projection: pointer.Kernel,
							Trusted:    pointer.Trusted,
							NonNil:     isNonNilValueIR(argument, pointer, state),
						}
					}
				}
			}

			prior, known := results[callee][parameter]
			if proof.Projection == nil || known && prior.Projection != proof.Projection {
				delete(results[callee], parameter)
				rejected[parameter] = true
				continue
			}
			if results[callee] == nil {
				results[callee] = make(map[*ValueIR]kernelPointerProof)
			}
			if known {
				proof.Trusted = proof.Trusted && prior.Trusted
				proof.NonNil = proof.NonNil && prior.NonNil
			}
			results[callee][parameter] = proof
		}
	}
	return results
}

func isNonNilValueIR(value *ValueIR, pointer pointerFactIR, state flowStateIR) bool {
	if value == nil {
		return false
	}
	if state.NonNil[value.ID] {
		return true
	}
	return pointer.Origin != NoValue && state.NonNil[pointer.Origin]
}

func isAddressablePointerKind(kind pointerKind) bool {
	return kind == pointerStack || kind == pointerGlobalData || kind == pointerMapValue || kind == pointerOwnedObject || kind == pointerArena
}

func rangesOverlap(leftOffset, leftSize, rightOffset, rightSize int64) bool {
	return leftOffset < rightOffset+rightSize && rightOffset < leftOffset+leftSize
}

func gcd(left, right int) int {
	if left <= 0 {
		return right
	}
	if right <= 0 {
		return left
	}
	for right != 0 {
		left, right = right, left%right
	}
	return left
}

type memoryEffects = mir.MemoryEffects

// buildAnalyzerModuleIR assembles the analyzer's package-local source graph at
// the SSA boundary and returns only its typed MIR representation to analysis.go.
// Unlike BuildModuleIR, it does not specialize function-valued parameters: the
// analyzer follows every statically visible callback target itself.

func validateAnalyzerResourcePlanIR(module *ModuleIR, sources sourcePackageMap, path string) error {
	_, err := planResourcesIR(module, sources, path)
	return err
}

func validateAnalyzerMutexFlowIR(function *FunctionIR, flow *functionAnalysis, resources map[string]mapResource, path string, fset *token.FileSet, contract programContract) error {
	if function == nil || !functionHasSyncMutexCallsIR(function) {
		return nil
	}
	if function.Source == nil {
		return FormatError("sync.Mutex analysis requires source type information")
	}
	if flow == nil {
		return FormatError("sync.Mutex analysis requires MIR flow state")
	}
	return validateSyncMutexFlowIR(function, function.Blocks, resources, path, fset, contract, flow)
}

func functionHasSyncMutexCallsIR(function *FunctionIR) bool {
	if function == nil {
		return false
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction == nil || instruction.Call == nil ||
				(instruction.Operation != IROpCall && instruction.Operation != IROpDefer) {
				continue
			}
			if _, ok := syncMutexOperationIR(instruction.Call); ok {
				return true
			}
		}
	}
	return false
}

// Exported flow analysis API for root package internal.
type (
	DynamicAppendProofIR   = dynamicAppendProofIR
	KernelPointerProof     = kernelPointerProof
	IntegerRange           = integerRange
	ValueOrderIR           = valueOrderIR
	MemoryEffects          = memoryEffects
	StaticTypeAssertPlanIR = staticTypeAssertPlanIR
	PointerKind            = pointerKind
)

const (
	MaxRangeAnalysisPasses = maxRangeAnalysisPasses
	PointerStack           = pointerStack
	PointerGlobalData      = pointerGlobalData
	PointerMapValue        = pointerMapValue
	PointerOwnedObject     = pointerOwnedObject
	PointerArena           = pointerArena
	PointerKernel          = pointerKernel
)

func NewFunctionAnalysisIR(function *FunctionIR, packagePath string, sizes types.Sizes, info *types.Info, summaries map[*FunctionIR]EffectSummary, parameterSlices map[*ValueIR]dynamicSliceProofIR, parameterKernels map[*ValueIR]kernelPointerProof, interfaceParams map[*ValueIR]types.Type, globals *globalLayout) (*functionAnalysis, error) {
	return newFunctionAnalysisIR(function, packagePath, sizes, info, summaries, parameterSlices, parameterKernels, interfaceParams, globals)
}
func EntryParameterProofsIR(function *FunctionIR, params []EntryParamProofInput) (map[*ValueIR]dynamicSliceProofIR, map[*ValueIR]kernelPointerProof) {
	return entryParameterProofsIR(function, params)
}
func DeriveKernelParameterProofsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) map[*FunctionIR]map[*ValueIR]kernelPointerProof {
	return deriveKernelParameterProofsIR(module, analyses)
}
func DeriveSliceParameterProofsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) map[*FunctionIR]map[*ValueIR]dynamicSliceProofIR {
	return deriveSliceParameterProofsIR(module, analyses)
}
func DeriveStringParameterBoundsIR(module *ModuleIR, analyses map[*FunctionIR]*functionAnalysis) {
	deriveStringParameterBoundsIR(module, analyses)
}
func EqualParameterSliceProofsIR(left, right map[*ValueIR]dynamicSliceProofIR) bool {
	return equalParameterSliceProofsIR(left, right)
}
func RangeOfValueIR(function *FunctionIR, id ValueID, state flowStateIR) integerRange {
	return rangeOfValueIR(function, id, state)
}
func ExactRange(value *big.Int) integerRange                     { return exactRange(value) }
func CopyRange(value integerRange) integerRange                  { return copyRange(value) }
func AddExactRanges(left, right integerRange) integerRange       { return addExactRanges(left, right) }
func AddExactOffset(base integerRange, delta int64) integerRange { return addExactOffset(base, delta) }
func MultiplyRange(value integerRange, factor int64) integerRange {
	return multiplyRange(value, factor)
}
func IntersectRange(left, right integerRange) integerRange { return intersectRange(left, right) }
func MinBig(left, right *big.Int) *big.Int                 { return minBig(left, right) }
func MaxBig(left, right *big.Int) *big.Int                 { return maxBig(left, right) }
func IsAddressablePointerKind(kind pointerKind) bool       { return isAddressablePointerKind(kind) }
func JoinPointerFactsIR(left, right pointerFactIR, widen bool) (pointerFactIR, bool) {
	return joinPointerFactsIR(left, right, widen)
}
func SliceProofForValueIR(value *ValueIR, proofs map[*ValueIR]dynamicSliceProofIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	return sliceProofForValueIR(value, proofs, analysis)
}
func RangeIndexInductionRangeIR(function *FunctionIR, access *InstructionIR, baseID, indexID ValueID, analysis *functionAnalysis, state flowStateIR) (integerRange, bool) {
	return rangeIndexInductionRangeIR(function, access, baseID, indexID, analysis, state)
}
func FeasibleEdgeIR(function *FunctionIR, from, to *BlockIR) bool {
	return feasibleEdgeIR(function, from, to)
}
func ConstantBoolIR(function *FunctionIR, id ValueID) (bool, bool) {
	return constantBoolIR(function, id)
}
func ReverseComparison(operator token.Token) token.Token { return reverseComparison(operator) }
func InverseComparison(operator token.Token) token.Token { return inverseComparison(operator) }
func GCD(left, right int) int                            { return gcd(left, right) }
func TypeAssertExtractsIR(assertion *InstructionIR) (valueResult, okResult ValueID) {
	return typeAssertExtractsIR(assertion)
}
func StaticInterfaceAlternativesIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool) ([]*InstructionIR, bool) {
	return staticInterfaceAlternativesIR(function, id, visiting)
}
func StaticInterfacePhiNeedsTagIR(function *FunctionIR, phi *InstructionIR) bool {
	return staticInterfacePhiNeedsTagIR(function, phi)
}
func PlanStaticTypeAssertIR(assertion *InstructionIR) (*staticTypeAssertPlanIR, bool) {
	return planStaticTypeAssertIR(assertion)
}
func CallbackClosureAllocationCanStayOnStackIR(allocation *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	return callbackClosureAllocationCanStayOnStackIR(allocation, plans)
}
func BindDynamicObjectInterfaceExternalCalls(module *ModuleIR) {
	bindDynamicObjectInterfaceExternalCalls(module)
}
func BindXDPFragmentReadAtExternalCalls(module *ModuleIR) {
	bindXDPFragmentReadAtExternalCalls(module)
}
func FunctionSetIR(module *ModuleIR) map[*FunctionIR]struct{} { return functionSetIR(module) }
func ValidateNativeIntegerWidthsIR(function *FunctionIR, sizes types.Sizes) error {
	return validateNativeIntegerWidthsIR(function, sizes)
}
func AppendUniqueFunctionIR(list []*FunctionIR, function *FunctionIR) []*FunctionIR {
	return appendUniqueFunctionIR(list, function)
}
func ValidateAnalyzerResourcePlanIR(module *ModuleIR, sources sourcePackageMap, path string) error {
	return validateAnalyzerResourcePlanIR(module, sources, path)
}
func ValidateAnalyzerMutexFlowIR(function *FunctionIR, flow *functionAnalysis, resources map[string]mapResource, path string, fset *token.FileSet, contract programContract) error {
	return validateAnalyzerMutexFlowIR(function, flow, resources, path, fset, contract)
}

type MemoryLocationIR = memoryLocationIR

func FullRange(typ types.Type) integerRange { return fullRange(typ) }
func ConvertRange(valueRange integerRange, destination types.Type) integerRange {
	return convertRange(valueRange, destination)
}
func EqualRange(left, right integerRange) bool { return equalRange(left, right) }
func RangeString(value integerRange) string    { return rangeString(value) }
func JoinRange(left, right integerRange, typ types.Type, widen bool) integerRange {
	return joinRange(left, right, typ, widen)
}
func AddRanges(left, right integerRange, typ types.Type) integerRange {
	return addRanges(left, right, typ)
}
func RefineIntervals(left, right integerRange, operator token.Token) (integerRange, integerRange) {
	return refineIntervals(left, right, operator)
}
func InvalidatePointerMemoryIR(state *flowStateIR, pointer pointerFactIR) {
	invalidatePointerMemoryIR(state, pointer)
}
func InvalidateMapPointersForCallIR(state *flowStateIR, call *CallCommonIR, packagePath string, summaries map[*FunctionIR]EffectSummary) {
	invalidateMapPointersForCallIR(state, call, packagePath, summaries)
}

// PopulateFlowFacts populates dense Values, NonEscaping, and BeforePkt tables
// on plan.Facts using mir.ValFlowState when plan.Facts != nil.
func PopulateFlowFacts(plan *mir.FunctionPlan, analysis *functionAnalysis, module *ModuleIR) {
	if plan == nil || plan.Facts == nil || plan.Function == nil {
		return
	}
	fn := plan.Function
	facts := plan.Facts
	var valState mir.ValFlowState
	if analysis != nil {
		for _, block := range fn.Blocks {
			for _, inst := range block.Instructions {
				if inst == nil {
					continue
				}
				state, ok := analysis.StateBeforeIR[inst]
				if !ok {
					continue
				}
				for id, r := range state.Ranges {
					if v, _, vok := valFromRange(r); vok {
						prev := valState.Get(id)
						if prev == (isa.Val{}) {
							valState.Set(id, v)
						} else if joined, ch := prev.Join(v, false); ch {
							valState.Set(id, joined)
						}
					}
				}
				if inst.Index >= 0 && int(inst.Index) < len(facts.BeforePkt) {
					if g, ok := analysis.PacketGuardsIR[inst]; ok && int32(g.Size) > facts.BeforePkt[inst.Index] {
						facts.BeforePkt[inst.Index] = int32(g.Size)
					}
				}
			}
		}
	}
	for id := range len(facts.Values) {
		vid := ValueID(id)
		if v := valState.Get(vid); v != (isa.Val{}) {
			facts.Values[id] = v
		} else if val := fn.Value(vid); val != nil && val.IsConst() {
			if c, ok := constantInt64IR(fn, vid); ok {
				facts.Values[id] = isa.ValConst(uint64(c))
			}
		}
	}
	if module != nil {
		for _, block := range fn.Blocks {
			for _, inst := range block.Instructions {
				if inst == nil || (inst.Operation != mir.OpAlloc && inst.Operation != mir.OpMakeSlice) {
					continue
				}
				if int(inst.ID) < len(facts.NonEscaping) && PointerDoesNotEscapeIR(module, fn, inst) {
					facts.NonEscaping[inst.ID] = true
				}
			}
		}
	}
}

const (
	// LargeLocalStackThreshold is the single-allocation size threshold above which locals are promoted.
	LargeLocalStackThreshold = 512
	largeLocalStackThreshold = LargeLocalStackThreshold
	// ScratchFrameBudget is the total local stack budget above which aggregates are promoted when maps are disabled.
	ScratchFrameBudget        = 480
	scratchFrameBudget        = ScratchFrameBudget
	scratchLocalStackBudget   = 256
	scratchPromoteThreshold   = 128
	scratchSmallAllocMinBytes = 64
	scratchTinyAllocMinBytes  = 16
	// MaxScratchpadValueSize is the maximum per-CPU scratchpad value size in bytes.
	MaxScratchpadValueSize = mir.MaxScratchpadValueSize
	maxScratchpadValueSize = MaxScratchpadValueSize
)

// EscapeHooks supplies package-specific type and intrinsic classifiers used by
// escape analysis and scratchpad planning until those classifiers migrate to check.
type EscapeHooks struct {
	StaticSequenceLength         func(fn *mir.Func, val *mir.Value, builtin string) (int64, bool)
	IsMemoryType                 func(typ types.Type) bool
	IsScratchpadSliceElementType func(typ types.Type) bool
	IsScalar                     func(typ types.Type) bool
	IsChannelType                func(typ types.Type) bool
	IsNonRetainingCall           func(module *mir.Module, fn *mir.Func, inst *mir.Inst) bool
	IsNonRetainingExternal       func(ext *mir.ExternalFunc, packagePath string) bool
}

// ScratchpadLocal describes one local allocation placed inside a per-CPU
// scratchpad map value.
type ScratchpadLocal = mir.ScratchpadLocal

// ScratchpadFunction describes the per-CPU scratchpad map backing promoted
// locals for one function.
type ScratchpadFunction = mir.ScratchpadFunction

// ScratchpadCompilation maps compiled functions to their planned per-CPU
// scratchpad layouts.
type ScratchpadCompilation = mir.ScratchpadCompilation

// AffineUpperBoundIR computes a conservative static upper bound for a
// non-negative integer capacity expression used in mir.OpMakeSlice.
func AffineUpperBoundIR(fn *mir.Func, id mir.ValueID, seen map[mir.ValueID]bool, _ EscapeHooks) (int64, bool) {
	return affineUpperBoundIR(fn, id, seen)
}

type affineBoundResult struct {
	bound int64
	ok    bool
}

func affineUpperBoundIR(fn *mir.Func, id mir.ValueID, _ map[mir.ValueID]bool) (int64, bool) {
	if fn == nil || id == mir.NoValue {
		return 0, false
	}
	res := mir.EvalValue(fn, id, affineBoundResult{}, func(v *mir.Value, rec func(mir.ValueID) affineBoundResult) affineBoundResult {
		if c, ok := mir.ConstantInt64(fn, v.ID); ok {
			return affineBoundResult{bound: c, ok: c >= 0}
		}
		if v.Def == nil {
			return affineBoundResult{}
		}
		inst := v.Def
		switch inst.Operation {
		case mir.OpConvert, mir.OpChangeType:
			if len(inst.Args) == 1 {
				return rec(inst.Args[0])
			}
		case mir.OpCall:
			if inst.Call != nil && (inst.Call.Builtin == "len" || inst.Call.Builtin == "cap") && len(inst.Call.Args) == 1 {
				if n, ok := staticSequenceLengthIR(fn, fn.Value(inst.Call.Args[0]), inst.Call.Builtin); ok && n >= 0 {
					return affineBoundResult{bound: n, ok: true}
				}
				if arg := fn.Value(inst.Call.Args[0]); arg != nil && arg.Def != nil && arg.Def.Operation == mir.OpConvert && len(arg.Def.Args) == 1 {
					if n, ok := staticSequenceLengthIR(fn, fn.Value(arg.Def.Args[0]), "len"); ok && n >= 0 {
						return affineBoundResult{bound: n, ok: true}
					}
				}
			}
		case mir.OpBinOp:
			if len(inst.Args) != 2 {
				return affineBoundResult{}
			}
			l, r := rec(inst.Args[0]), rec(inst.Args[1])
			if !l.ok || !r.ok {
				return affineBoundResult{}
			}
			switch inst.Token {
			case token.ADD:
				if l.bound <= maxScratchpadValueSize-r.bound {
					return affineBoundResult{bound: l.bound + r.bound, ok: true}
				}
			case token.SUB:
				if l.bound >= 0 {
					return affineBoundResult{bound: l.bound, ok: true}
				}
			case token.MUL:
				if l.bound == 0 || r.bound == 0 {
					return affineBoundResult{bound: 0, ok: true}
				}
				if l.bound <= maxScratchpadValueSize/r.bound {
					return affineBoundResult{bound: l.bound * r.bound, ok: true}
				}
			case token.QUO:
				if c, ok := mir.ConstantInt64(fn, inst.Args[1]); ok && c > 0 {
					return affineBoundResult{bound: l.bound / c, ok: true}
				}
			case token.SHL:
				if c, ok := mir.ConstantInt64(fn, inst.Args[1]); ok && c >= 0 && c < 20 && l.bound <= maxScratchpadValueSize>>uint(c) {
					return affineBoundResult{bound: l.bound << uint(c), ok: true}
				}
			case token.SHR:
				if c, ok := mir.ConstantInt64(fn, inst.Args[1]); ok && c >= 0 && c < 63 {
					return affineBoundResult{bound: l.bound >> uint(c), ok: true}
				}
			}
		}
		return affineBoundResult{}
	})
	return res.bound, res.ok
}

func allocHasDynamicLowSubsliceIR(module *mir.Module, fn *mir.Func, alloc *mir.Inst) bool {
	if fn == nil || alloc == nil || alloc.ID == mir.NoValue {
		return false
	}
	isRoot := module != nil && module.Entry != nil && fn.PkgPath == module.Entry.PkgPath
	fnDir := ""
	if isRoot && fn.Source != nil && fn.Source.Fset != nil && fn.Pos.IsValid() {
		if f := fn.Source.Fset.File(fn.Pos); f != nil {
			fnDir = filepath.Dir(filepath.Clean(f.Name()))
		}
	}
	seen := map[mir.ValueID]bool{alloc.ID: true}
	for queue := []mir.ValueID{alloc.ID}; len(queue) > 0; queue = queue[1:] {
		v := fn.Value(queue[0])
		if v == nil {
			continue
		}
		for _, u := range v.Users {
			if u == nil {
				continue
			}
			switch u.Operation {
			case mir.OpSlice:
				if len(u.Args) >= 2 && u.Args[0] == v.ID && u.Args[1] != mir.NoValue {
					if _, isConst := mir.ConstantInt64(fn, u.Args[1]); !isConst {
						if !isRoot {
							return true
						}
						if fnDir != "" && u.Position.IsValid() && fn.Source != nil && fn.Source.Fset != nil {
							if uf := fn.Source.Fset.File(u.Position); uf != nil && filepath.Dir(filepath.Clean(uf.Name())) != fnDir {
								return true
							}
						}
					}
				}
				if u.ID != mir.NoValue && !seen[u.ID] {
					seen[u.ID] = true
					queue = append(queue, u.ID)
				}
			case mir.OpFieldAddr, mir.OpIndexAddr, mir.OpConvert, mir.OpChangeType, mir.OpPhi:
				if u.ID != mir.NoValue && !seen[u.ID] {
					seen[u.ID] = true
					queue = append(queue, u.ID)
				}
			}
		}
	}
	return false
}

// PlanLargeLocalScratchpads plans compiler-managed backing for non-escaping
// large locals directly from the canonical module representation.
func PlanLargeLocalScratchpads(module *mir.Module, allowMaps bool, hooks EscapeHooks) (*ScratchpadCompilation, error) {
	compilation := &ScratchpadCompilation{Functions: make(map[*mir.Func]*ScratchpadFunction)}
	if module == nil {
		return nil, diag.Errorf("ruraq: scratchpad planning requires a verified module IR")
	}
	if len(module.Functions) == 0 {
		return compilation, nil
	}
	if module.Entry == nil {
		return nil, diag.Errorf("ruraq: scratchpad planning requires a verified module IR")
	}
	hasEscapeSummaries := len(module.EscapeSummaries) == len(module.Functions)
	if hasEscapeSummaries {
		for _, function := range module.Functions {
			if _, ok := module.EscapeSummaries[function]; !ok {
				hasEscapeSummaries = false
				break
			}
		}
	}
	if !hasEscapeSummaries {
		if _, err := ComputeEscapeSummaries(module, hooks); err != nil {
			return nil, diag.Wrap("ruraq: compute escape summaries for scratchpad planning", err)
		}
	}
	mapNames := make(map[string]*mir.Func)
	type localCandidate struct {
		allocation  *mir.Inst
		size        int
		alignment   int
		isAggregate bool
		hasDynLow   bool
	}
	for _, function := range module.Functions {
		if function == nil {
			return nil, diag.Errorf("ruraq: scratchpad analysis found a nil function")
		}
		source := function.Source
		if source == nil || source.TypesSizes == nil {
			return nil, diag.Errorf("ruraq: scratchpad type sizes are unavailable for %s", function.QualifiedName())
		}
		var candidates []localCandidate
		var localStackBytes int64
		for _, block := range function.Blocks {
			for _, allocation := range block.Instructions {
				if allocation.Operation != mir.OpAlloc && allocation.Operation != mir.OpMakeSlice {
					continue
				}
				value := function.Value(allocation.ID)
				if value == nil {
					continue
				}
				var size, alignment int64
				var isAggregate, hasDynLow bool
				if allocation.Operation == mir.OpAlloc {
					pointer, ok := types.Unalias(value.Type).Underlying().(*types.Pointer)
					if !ok || hooks.IsMemoryType == nil || !hooks.IsMemoryType(pointer.Elem()) || !PointerDoesNotEscapeIR(module, function, allocation) {
						continue
					}
					size = source.TypesSizes.Sizeof(pointer.Elem())
					alignment = source.TypesSizes.Alignof(pointer.Elem())
					switch types.Unalias(pointer.Elem()).Underlying().(type) {
					case *types.Array, *types.Struct:
						isAggregate = true
					}
					hasDynLow = allocHasDynamicLowSubsliceIR(module, function, allocation)
				} else {
					if len(allocation.Args) < 2 || !PointerDoesNotEscapeIR(module, function, allocation) {
						continue
					}
					slice, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
					if !ok || hooks.IsScratchpadSliceElementType == nil || !hooks.IsScratchpadSliceElementType(slice.Elem()) {
						continue
					}
					capID := allocation.Args[1]
					if capID == mir.NoValue {
						capID = allocation.Args[0]
					}
					capVal, isConst := mir.ConstantInt64(function, capID)
					if !isConst {
						capVal, isConst = affineUpperBoundIR(function, capID, nil)
					}
					if !isConst || capVal <= 0 {
						continue
					}
					elemSize := source.TypesSizes.Sizeof(slice.Elem())
					if elemSize <= 0 || capVal > maxScratchpadValueSize/elemSize {
						continue
					}
					size = capVal * elemSize
					alignment = source.TypesSizes.Alignof(slice.Elem())
					isAggregate = true
				}
				if size <= 0 || size > maxScratchpadValueSize || alignment <= 0 || alignment > 8 {
					if size <= largeLocalStackThreshold {
						continue
					}
					return nil, sourceError(source.Fset, allocation.Position, diag.Errorf("large local %v has unsupported scratchpad size %d or alignment %d", value.Type, size, alignment).Error())
				}
				localStackBytes = (localStackBytes+alignment-1)/alignment*alignment + size
				candidates = append(candidates, localCandidate{
					allocation: allocation, size: int(size), alignment: int(alignment), isAggregate: isAggregate, hasDynLow: hasDynLow,
				})
			}
		}
		if len(candidates) == 0 {
			continue
		}
		ordered := append([]localCandidate(nil), candidates...)
		sort.SliceStable(ordered, func(l, r int) bool { return ordered[l].size > ordered[r].size })
		promote := make(map[*mir.Inst]bool)
		remaining := localStackBytes
		promoteAggregates := func() {
			for _, minBytes := range []int{scratchSmallAllocMinBytes, scratchTinyAllocMinBytes} {
				for _, c := range ordered {
					if remaining <= scratchLocalStackBudget {
						break
					}
					if promote[c.allocation] || c.size < minBytes || !c.isAggregate {
						continue
					}
					promote[c.allocation] = true
					remaining -= int64(c.size)
				}
			}
		}
		if allowMaps {
			for _, c := range ordered {
				if c.hasDynLow || c.size >= scratchPromoteThreshold {
					promote[c.allocation] = true
					remaining -= int64(c.size)
				}
			}
			promoteAggregates()
		} else {
			for _, c := range ordered {
				if c.size > largeLocalStackThreshold {
					promote[c.allocation] = true
					remaining -= int64(c.size)
				}
			}
			if localStackBytes > scratchFrameBudget {
				promoteAggregates()
			}
		}
		if len(promote) == 0 {
			continue
		}
		if summary, ok := module.EscapeSummaries[function]; ok {
			for fact := range summary.Facts {
				if fact.Sink != mir.EscapeReturn || fact.Region.FunctionIR != function {
					continue
				}
				for alloc := range promote {
					if fact.Region.OwnerID == alloc.ID {
						return nil, sourceError(source.Fset, alloc.Position, diag.Errorf("scratchpad-backed pointer or slice cannot escape function return").Error())
					}
				}
			}
		}
		digest := sha256.Sum256([]byte(function.QualifiedName()))
		name := "ruraq_s_" + hex.EncodeToString(digest[:4])
		if previous := mapNames[name]; previous != nil && previous != function {
			return nil, diag.Errorf("ruraq: scratchpad map name collision between %s and %s", previous.QualifiedName(), function.QualifiedName())
		}
		mapNames[name] = function
		plan := &ScratchpadFunction{MapName: name, Allocations: make(map[*mir.Inst]ScratchpadLocal)}
		compilation.Functions[function] = plan
		for _, candidate := range candidates {
			if !promote[candidate.allocation] {
				continue
			}
			offset := alignTo(plan.ValueSize, candidate.alignment)
			if offset > maxScratchpadValueSize || candidate.size > maxScratchpadValueSize-offset {
				return nil, sourceError(source.Fset, candidate.allocation.Position, diag.Errorf("scratchpad values in %s exceed the %d-byte per-CPU map value limit", function.QualifiedName(), maxScratchpadValueSize).Error())
			}
			if function.Value(candidate.allocation.ID) == nil {
				return nil, diag.Errorf("ruraq: scratchpad allocation in %s has no IR identity", function.QualifiedName())
			}
			plan.Allocations[candidate.allocation] = ScratchpadLocal{Offset: offset, Size: candidate.size}
			plan.ValueSize = offset + candidate.size
		}
	}
	return compilation, nil
}

// PointerDoesNotEscapeIR reports whether allocation is proven not to escape
// function according to module's escape summaries.
func PointerDoesNotEscapeIR(module *mir.Module, function *mir.Func, allocation *mir.Inst) bool {
	if module == nil || function == nil || allocation == nil ||
		(allocation.Operation != mir.OpAlloc && allocation.Operation != mir.OpMakeSlice) {
		return false
	}
	summary, ok := module.EscapeSummaries[function]
	if !ok || escapeSummaryHasUnsafeUnknown(summary) {
		return false
	}
	for region := range summary.Regions {
		if region.FunctionIR == function && region.OwnerID == allocation.ID &&
			(region.Kind == mir.RegionStack || region.Kind == mir.RegionScratchpad) {
			return false
		}
	}
	return true
}

func escapeSummaryHasUnsafeUnknown(summary mir.EscapeSummary) bool {
	if !summary.Unknown {
		return false
	}
	if summary.UnknownUnattributed {
		return true
	}
	hasUnknownFact := false
	for fact := range summary.Facts {
		if fact.Region.Kind != mir.RegionUnknown {
			continue
		}
		hasUnknownFact = true
		if fact.Origin == nil || !isErrorType(fact.Origin.Type) {
			return true
		}
	}
	return !hasUnknownFact
}

func markSynchronousRangeYieldAllocationsIR(module *mir.Module, hooks EscapeHooks) {
	if module == nil || len(module.FunctionParameterIR) == 0 {
		return
	}
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, allocation := range block.Instructions {
				if allocation == nil || allocation.Operation != mir.OpAlloc || !allocation.Heap || allocation.Type == nil {
					continue
				}
				pointer, ok := types.Unalias(allocation.Type).Underlying().(*types.Pointer)
				if !ok || hooks.IsMemoryType == nil || !hooks.IsMemoryType(pointer.Elem()) {
					continue
				}
				value := function.Value(allocation.ID)
				foundRangeCapture := false
				if rangeYieldAllocationUsesAreLocalIR(value, module, make(map[*mir.Value]bool), make(map[*mir.Value]bool), &foundRangeCapture, hooks) && foundRangeCapture {
					allocation.Heap = false
					mir.AppendUniqueMemoryProof(module, mir.ProofWitness{
						Rule: mir.ProofEscapeAnalysis, Function: function.QualifiedName(), Position: allocation.Position,
						Subject: value.String(), Reason: "allocation is captured only by a range yield closure whose callback plan proves synchronous invocation",
						Origin: value,
					})
				}
			}
		}
	}
}

func rangeYieldAllocationUsesAreLocalIR(value *mir.Value, module *mir.Module, visiting, memo map[*mir.Value]bool, foundRangeCapture *bool, hooks EscapeHooks) bool {
	if value == nil || value.Function == nil || value.ID == mir.NoValue {
		return false
	}
	if cached, ok := memo[value]; ok {
		return cached
	}
	if visiting[value] {
		return true
	}
	if len(value.Users) == 0 {
		memo[value] = false
		return false
	}
	visiting[value] = true
	res := computeRangeYieldAllocationUsesAreLocalIR(value, module, visiting, memo, foundRangeCapture, hooks)
	delete(visiting, value)
	memo[value] = res
	return res
}

func computeRangeYieldAllocationUsesAreLocalIR(value *mir.Value, module *mir.Module, visiting, memo map[*mir.Value]bool, foundRangeCapture *bool, hooks EscapeHooks) bool {
	function := value.Function
	for _, user := range value.Users {
		if user == nil || user.Block == nil || user.Block.Function != function {
			return false
		}
		switch user.Operation {
		case mir.OpFieldAddr, mir.OpIndexAddr, mir.OpSlice:
			if len(user.Args) == 0 || user.Args[0] != value.ID ||
				!rangeYieldAllocationUsesAreLocalIR(function.Value(user.ID), module, visiting, memo, foundRangeCapture, hooks) {
				return false
			}
		case mir.OpUnOp:
			if user.Token != token.MUL || len(user.Args) != 1 || user.Args[0] != value.ID || hooks.IsScalar == nil || !hooks.IsScalar(user.Type) {
				return false
			}
		case mir.OpStore:
			if len(user.Args) != 2 || user.Args[0] != value.ID {
				return false
			}
			stored := function.Value(user.Args[1])
			if stored == nil || hooks.IsScalar == nil || !hooks.IsScalar(stored.Type) {
				return false
			}
		case mir.OpPhi:
			containsValue := false
			for _, edge := range user.PhiEdges {
				containsValue = containsValue || edge.Value == value.ID
			}
			if !containsValue || !rangeYieldAllocationUsesAreLocalIR(function.Value(user.ID), module, visiting, memo, foundRangeCapture, hooks) {
				return false
			}
		case mir.OpChangeType:
			if len(user.Args) != 1 || user.Args[0] != value.ID ||
				!types.Identical(types.Unalias(user.Type), types.Unalias(value.Type)) ||
				!rangeYieldAllocationUsesAreLocalIR(function.Value(user.ID), module, visiting, memo, foundRangeCapture, hooks) {
				return false
			}
		case mir.OpBinOp:
			if user.Token != token.EQL && user.Token != token.NEQ {
				return false
			}
		case mir.OpMakeClosure:
			captured := false
			for _, binding := range user.Args[1:] {
				if binding == value.ID {
					captured = true
					break
				}
			}
			if !captured || !rangeYieldClosureCallIsSynchronousIR(module, user) {
				return false
			}
			*foundRangeCapture = true
		default:
			return false
		}
	}
	return true
}

func rangeYieldClosureCallIsSynchronousIR(module *mir.Module, closure *mir.Inst) bool {
	if module == nil || closure == nil || closure.Operation != mir.OpMakeClosure || closure.Block == nil ||
		closure.Block.Function == nil || len(closure.Args) == 0 {
		return false
	}
	caller := closure.Block.Function
	closureValue := caller.Value(closure.ID)
	functionValue := caller.Value(closure.Args[0])
	if closureValue == nil || functionValue == nil || functionValue.Kind != mir.ValFunc || functionValue.Callee == nil ||
		functionValue.Callee.Synthetic != "range-over-func yield" || len(closureValue.Users) == 0 {
		return false
	}
	for _, user := range closureValue.Users {
		if user == nil || user.Operation != mir.OpCall || user.Call == nil || user.Call.IsInvoke || user.Block == nil || user.Block.Function != caller {
			return false
		}
		matched := false
		for parameter, plan := range module.FunctionParameterIR {
			if parameter == nil || plan.Parameter != parameter || plan.Target != functionValue.Callee || plan.Index < 0 ||
				plan.Index >= len(user.Call.Args) || user.Call.Args[plan.Index] != closure.ID ||
				!rangeYieldCallbackPlanValidIR(module, plan) {
				continue
			}
			for _, edge := range module.CallEdges {
				if edge != nil && edge.Kind == mir.CallDirect && edge.Caller == caller && edge.Callee == parameter.Function &&
					edge.CallSite == user && plan.Index < len(edge.Arguments) && edge.Arguments[plan.Index] == closure.ID {
					matched = true
					break
				}
			}
			if matched {
				break
			}
		}
		if !matched {
			return false
		}
	}
	return true
}

func rangeYieldCallbackPlanValidIR(module *mir.Module, plan mir.FunctionParameterPlan) bool {
	if module == nil || plan.Parameter == nil || plan.Parameter.Function == nil || plan.Target == nil ||
		plan.Target.Synthetic != "range-over-func yield" || len(plan.Calls) == 0 {
		return false
	}
	parameterSignature, ok := types.Unalias(plan.Parameter.Type).Underlying().(*types.Signature)
	if !ok || plan.Target.Signature == nil || !types.Identical(parameterSignature, plan.Target.Signature) ||
		len(plan.Parameter.Users) != len(plan.Calls) {
		return false
	}
	for _, call := range plan.Calls {
		if call == nil || call.Operation != mir.OpCall || call.Call == nil || call.Call.IsInvoke ||
			call.Call.Value != plan.Parameter.ID || call.Block == nil || call.Block.Function != plan.Parameter.Function {
			return false
		}
		found := false
		for _, edge := range module.CallEdges {
			if edge != nil && edge.Kind == mir.CallDirect && edge.Caller == plan.Parameter.Function && edge.Callee == plan.Target && edge.CallSite == call {
				found = true
				break
			}
		}
		if !found {
			return false
		}
	}
	for _, user := range plan.Parameter.Users {
		if user == nil || user.Operation != mir.OpCall || user.Call == nil || user.Call.IsInvoke || user.Call.Value != plan.Parameter.ID {
			return false
		}
		planned := false
		for _, call := range plan.Calls {
			planned = planned || call == user
		}
		if !planned {
			return false
		}
	}
	return true
}

// NewEscapeSummary returns an initialized mir.EscapeSummary.
func NewEscapeSummary() mir.EscapeSummary { return newEscapeSummary() }

func newEscapeSummary() mir.EscapeSummary {
	return mir.EscapeSummary{
		Parameters: make(map[int]struct{}),
		Captures:   make(map[int]struct{}),
		Regions:    make(map[mir.MemoryRegion]struct{}),
		Facts:      make(map[mir.EscapeFact]struct{}),
	}
}

// CloneEscapeSummary returns a deep copy of source.
func CloneEscapeSummary(source mir.EscapeSummary) mir.EscapeSummary {
	cloned := newEscapeSummary()
	maps.Copy(cloned.Parameters, source.Parameters)
	maps.Copy(cloned.Captures, source.Captures)
	maps.Copy(cloned.Regions, source.Regions)
	maps.Copy(cloned.Facts, source.Facts)
	cloned.Values = source.Values
	cloned.Unknown = source.Unknown
	cloned.UnknownUnattributed = source.UnknownUnattributed
	return cloned
}

// ComputeEscapeSummaries follows reference-bearing values to returns,
// persistent stores, asynchronous launches, channel sends, and calls outside
// the closed module, then propagates escapes through call edges to fixpoint.
func ComputeEscapeSummaries(module *mir.Module, hooks EscapeHooks) (map[*mir.Func]mir.EscapeSummary, error) {
	if module == nil || module.Entry == nil {
		return nil, diag.Errorf("ruraq: escape analysis requires a verified module IR")
	}
	direct := make(map[*mir.Func]mir.EscapeSummary, len(module.Functions))
	for _, function := range module.Functions {
		if function == nil {
			return nil, diag.Errorf("ruraq: escape analysis found a nil function")
		}
		resolver := mir.RegionResolver{Module: module}
		if function.Source != nil {
			resolver.Sizes = function.Source.TypesSizes
		}
		summary := newEscapeSummary()
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if err := collectDirectEscapes(module, function, resolver, &summary, instruction, hooks); err != nil {
					return nil, err
				}
			}
		}
		direct[function] = summary
	}
	summaries := make(map[*mir.Func]mir.EscapeSummary, len(module.Functions))
	for function, summary := range direct {
		summaries[function] = CloneEscapeSummary(summary)
	}
	for pass := 0; pass <= len(module.Functions); pass++ {
		changed := false
		for _, function := range module.Functions {
			next := CloneEscapeSummary(direct[function])
			resolver := mir.RegionResolver{Module: module}
			if function.Source != nil {
				resolver.Sizes = function.Source.TypesSizes
			}
			for _, edge := range function.Calls {
				if edge.Callee == nil {
					continue
				}
				if err := substituteEscapeSummary(&next, resolver, edge, summaries[edge.Callee]); err != nil {
					return nil, err
				}
			}
			if !equalEscapeSummary(summaries[function], next) {
				summaries[function] = next
				changed = true
			}
		}
		if !changed {
			result := make(map[*mir.Func]mir.EscapeSummary, len(summaries))
			if module.EscapeSummaries == nil {
				module.EscapeSummaries = make(map[*mir.Func]mir.EscapeSummary, len(summaries))
			}
			for _, function := range module.Functions {
				summary := CloneEscapeSummary(summaries[function])
				module.EscapeSummaries[function] = CloneEscapeSummary(summary)
				appendEscapeProofs(module, function, summary)
				result[function] = CloneEscapeSummary(summary)
			}
			markSynchronousRangeYieldAllocationsIR(module, hooks)
			markNonEscapingLocalAllocationsIR(module, hooks)
			return result, nil
		}
	}
	return nil, diag.Errorf("ruraq: interprocedural escape analysis did not converge")
}

func markNonEscapingLocalAllocationsIR(module *mir.Module, hooks EscapeHooks) {
	if module == nil {
		return
	}
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, allocation := range block.Instructions {
				if allocation == nil || allocation.Operation != mir.OpAlloc || !allocation.Heap || allocation.Type == nil {
					continue
				}
				pointer, ok := types.Unalias(allocation.Type).Underlying().(*types.Pointer)
				isMem := hooks.IsMemoryType != nil && hooks.IsMemoryType(pointer.Elem())
				isChan := hooks.IsChannelType != nil && hooks.IsChannelType(pointer.Elem())
				if !ok || (!isMem && !isChan) || !PointerDoesNotEscapeIR(module, function, allocation) {
					continue
				}
				value := function.Value(allocation.ID)
				if value == nil {
					continue
				}
				allocation.Heap = false
				mir.AppendUniqueMemoryProof(module, mir.ProofWitness{
					Rule: mir.ProofEscapeAnalysis, Function: function.QualifiedName(), Position: allocation.Position,
					Subject: value.String(), Reason: "local allocation is stack-safe because its address does not escape",
					Origin: value,
				})
			}
		}
	}
}

func collectDirectEscapes(module *mir.Module, function *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, instruction *mir.Inst, hooks EscapeHooks) error {
	if instruction == nil {
		return nil
	}
	switch instruction.Operation {
	case mir.OpReturn:
		for _, result := range instruction.Args {
			recordEscapingValue(module, function, resolver, summary, result, instruction.Position, mir.EscapeReturn, "returned from the source function")
		}
	case mir.OpStore:
		if len(instruction.Args) < 2 {
			return nil
		}
		stored := function.Value(instruction.Args[1])
		if stored == nil || !valueMayCarryReference(stored.Type) {
			return nil
		}
		if persistentStoreTarget(resolver.Reference(function, instruction.Args[0])) {
			recordEscapingValue(module, function, resolver, summary, instruction.Args[1], instruction.Position, mir.EscapePersistentStore, "stored through memory that may outlive the current invocation")
		}
	case mir.OpGo:
		recordCallEscapes(module, function, resolver, summary, instruction, mir.EscapeAsyncLaunch, "work is retained after the entry callback returns")
	case mir.OpSend:
		if len(instruction.Args) > 1 {
			recordEscapingValue(module, function, resolver, summary, instruction.Args[1], instruction.Position, mir.EscapeChannelSend, "value is transferred into channel state")
		}
	case mir.OpCall:
		if module.BoundedRecursionIR[instruction].Results != nil {
			return nil
		}
		if callMayRetainArguments(module, function, instruction, hooks) {
			recordCallEscapes(module, function, resolver, summary, instruction, mir.EscapeUnknownCall, "call target is outside the closed module and has no non-retention contract")
		}
	case mir.OpDefer:
		if callMayRetainArguments(module, function, instruction, hooks) {
			recordCallEscapes(module, function, resolver, summary, instruction, mir.EscapeUnknownCall, "deferred call target is outside the closed module and has no non-retention contract")
		}
	}
	return nil
}

func recordCallEscapes(module *mir.Module, function *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, instruction *mir.Inst, sink mir.EscapeSink, reason string) {
	if instruction == nil || instruction.Call == nil {
		return
	}
	for _, argument := range instruction.Call.Args {
		recordEscapingValue(module, function, resolver, summary, argument, instruction.Position, sink, reason)
	}
	for _, binding := range closureBindingsIR(function, instruction.Call.Value) {
		recordEscapingValue(module, function, resolver, summary, binding, instruction.Position, sink, reason+" (closure capture)")
	}
}

func callMayRetainArguments(module *mir.Module, function *mir.Func, instruction *mir.Inst, hooks EscapeHooks) bool {
	if instruction == nil || instruction.Call == nil {
		return false
	}
	call := instruction.Call
	if call.Builtin != "" || call.StaticCallee != nil {
		return false
	}
	if hooks.IsNonRetainingCall != nil && hooks.IsNonRetainingCall(module, function, instruction) {
		return false
	}
	if call.StaticExt != nil {
		return !call.StaticResolution.IsNonRetainingContract() &&
			!mir.IsUnsafeSliceDataCall(call) &&
			!mir.IsUnsafeSliceCall(call) &&
			(hooks.IsNonRetainingExternal == nil || !hooks.IsNonRetainingExternal(call.StaticExt, module.SourcePackagePath))
	}
	for i, ext := range call.ExternalTargets {
		var res mir.CallResolution
		if i < len(call.TargetResolutions) {
			res = call.TargetResolutions[i]
		}
		if !res.IsNonRetainingContract() && (hooks.IsNonRetainingExternal == nil || !hooks.IsNonRetainingExternal(ext, module.SourcePackagePath)) {
			return true
		}
	}
	var found bool
	for _, edge := range function.Calls {
		if edge == nil || edge.CallSite != instruction {
			continue
		}
		found = true
		if edge.External || edge.Callee == nil {
			return true
		}
	}
	return !found
}

func persistentStoreTarget(address mir.MemoryRef) bool {
	if address.Unknown || len(address.Regions) == 0 {
		return true
	}
	for _, region := range address.Regions {
		switch region.Kind {
		case mir.RegionBorrowed, mir.RegionCaptured, mir.RegionGlobal, mir.RegionGlobalData, mir.RegionGlobalBSS, mir.RegionMapValue,
			mir.RegionOwnedObject, mir.RegionArena, mir.RegionChannel, mir.RegionKernel:
			return true
		}
	}
	return false
}

type escapeVisitKey struct {
	id     mir.ValueID
	reason string
}

func recordEscapingValue(module *mir.Module, function *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, value mir.ValueID, position token.Pos, sink mir.EscapeSink, reason string) {
	recordEscapingValueMemo(module, function, resolver, summary, value, position, sink, reason, make(map[mir.ValueID]bool), make(map[escapeVisitKey]bool))
}

func recordEscapingValueMemo(module *mir.Module, function *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, id mir.ValueID, position token.Pos, sink mir.EscapeSink, reason string, visiting map[mir.ValueID]bool, done map[escapeVisitKey]bool) {
	value := function.Value(id)
	if value == nil || !valueMayCarryReference(value.Type) {
		return
	}
	key := escapeVisitKey{id: id, reason: reason}
	if done[key] || visiting[id] {
		return
	}
	visiting[id] = true
	recordEscapingValueBody(module, function, resolver, summary, value, position, sink, reason, visiting, done)
	delete(visiting, id)
	done[key] = true
}

func recordEscapingValueBody(module *mir.Module, function *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, value *mir.Value, position token.Pos, sink mir.EscapeSink, reason string, visiting map[mir.ValueID]bool, done map[escapeVisitKey]bool) {
	id := value.ID
	if value.Def != nil {
		instruction := value.Def
		switch instruction.Operation {
		case mir.OpMakeClosure:
			for _, binding := range instruction.Args[1:] {
				recordEscapingValueMemo(module, function, resolver, summary, binding, position, sink, reason+" (closure capture)", visiting, done)
			}
			return
		case mir.OpMakeInterface, mir.OpChangeInterface, mir.OpChangeType:
			if len(instruction.Args) != 0 {
				recordEscapingValueMemo(module, function, resolver, summary, instruction.Args[0], position, sink, reason, visiting, done)
				return
			}
		case mir.OpPhi:
			for _, edge := range instruction.PhiEdges {
				recordEscapingValueMemo(module, function, resolver, summary, edge.Value, position, sink, reason, visiting, done)
			}
			return
		case mir.OpConvert, mir.OpMultiConvert:
			if len(instruction.Args) != 0 {
				source := function.Value(instruction.Args[0])
				if source != nil && (mir.PreservesMemoryRepresentation(source.Type, value.Type) || mir.IsUnsafePointerConversion(source.Type, value.Type)) {
					recordEscapingValueMemo(module, function, resolver, summary, source.ID, position, sink, reason, visiting, done)
					return
				}
			}
		case mir.OpCall:
			if recordCallResultOrigins(module, function, resolver, summary, instruction, position, sink, reason, visiting, done) {
				return
			}
		}
	}
	ref := resolver.Reference(function, id)
	if ref.Unknown || len(ref.Regions) == 0 {
		summary.Unknown = true
		summary.Values = true
		region := mir.MemoryRegion{Kind: mir.RegionUnknown, Owner: mir.IRMemoryOwner{Function: function, ID: id}, Function: function, OwnerID: id, FunctionIR: function}
		summary.Facts[mir.EscapeFact{Origin: value, Function: function, Value: id, Region: region, Position: position, Sink: sink, Reason: reason + "; storage origin is unknown"}] = struct{}{}
		return
	}
	for _, region := range ref.Regions {
		summary.Values = true
		summary.Regions[region] = struct{}{}
		summary.Facts[mir.EscapeFact{Origin: value, Function: function, Value: id, Region: region, Position: position, Sink: sink, Reason: reason}] = struct{}{}
		switch region.Kind {
		case mir.RegionBorrowed:
			summary.Parameters[region.ParameterIndex] = struct{}{}
		case mir.RegionCaptured:
			summary.Captures[region.CaptureIndex] = struct{}{}
		case mir.RegionUnknown:
			summary.Unknown = true
		}
	}
}

func recordCallResultOrigins(module *mir.Module, caller *mir.Func, resolver mir.RegionResolver, summary *mir.EscapeSummary, instruction *mir.Inst, position token.Pos, sink mir.EscapeSink, reason string, visiting map[mir.ValueID]bool, done map[escapeVisitKey]bool) bool {
	if instruction == nil || instruction.Call == nil {
		return false
	}
	call := instruction.Call
	if mir.IsUnsafeSliceCall(call) && len(call.Args) == 2 {
		recordEscapingValueMemo(module, caller, resolver, summary, call.Args[0], position, sink, reason+" (backing returned by unsafe.Slice)", visiting, done)
		return true
	}
	if mir.IsUnsafeBuiltinCall(call, "Add") && len(call.Args) == 2 {
		recordEscapingValueMemo(module, caller, resolver, summary, call.Args[0], position, sink, reason+" (pointer returned by unsafe.Add)", visiting, done)
		return true
	}
	callee := call.StaticCallee
	if callee == nil {
		return false
	}
	if mir.IsUnsafeSliceDataCall(call) && len(call.Args) == 1 {
		recordEscapingValueMemo(module, caller, resolver, summary, call.Args[0], position, sink, reason+" (backing returned by unsafe.SliceData)", visiting, done)
		return true
	}
	foundReturn := false
	originMemo := make(map[escapeValueRef]returnedOriginsResult)
	for _, block := range callee.Blocks {
		for _, returned := range block.Instructions {
			if returned.Operation != mir.OpReturn || len(returned.Args) == 0 {
				continue
			}
			foundReturn = true
			origins, known := returnedReferenceOriginsMemo(callee, returned.Args[0], make(map[escapeValueRef]bool), originMemo)
			if !known {
				summary.Unknown = true
				summary.Values = true
				summary.UnknownUnattributed = true
				continue
			}
			for _, origin := range origins {
				bound, ok := bindReturnedOrigin(callee, caller, call, origin)
				if !ok {
					summary.Unknown = true
					summary.Values = true
					summary.UnknownUnattributed = true
					continue
				}
				if bound.function != caller {
					recordUnknownEscapeOrigin(summary, bound, position, sink, reason+" (returned by a statically known callee)")
					continue
				}
				recordEscapingValueMemo(module, caller, resolver, summary, bound.value, position, sink, reason+" (returned by a statically known callee)", visiting, done)
			}
		}
	}
	return foundReturn
}

type escapeValueRef struct {
	function *mir.Func
	value    mir.ValueID
}

type returnedOriginsResult struct {
	origins []escapeValueRef
	known   bool
}

func returnedReferenceOriginsMemo(function *mir.Func, id mir.ValueID, visiting map[escapeValueRef]bool, memo map[escapeValueRef]returnedOriginsResult) ([]escapeValueRef, bool) {
	ref := escapeValueRef{function: function, value: id}
	if cached, ok := memo[ref]; ok {
		return cached.origins, cached.known
	}
	value := function.Value(id)
	if value == nil {
		return nil, false
	}
	if visiting[ref] {
		return nil, true
	}
	visiting[ref] = true
	origins, known := computeReturnedReferenceOrigins(function, value, ref, visiting, memo)
	delete(visiting, ref)
	memo[ref] = returnedOriginsResult{origins: origins, known: known}
	return origins, known
}

func computeReturnedReferenceOrigins(function *mir.Func, value *mir.Value, ref escapeValueRef, visiting map[escapeValueRef]bool, memo map[escapeValueRef]returnedOriginsResult) ([]escapeValueRef, bool) {
	if value.Def != nil {
		instruction := value.Def
		switch instruction.Operation {
		case mir.OpPhi:
			var origins []escapeValueRef
			for _, edge := range instruction.PhiEdges {
				edgeOrigins, known := returnedReferenceOriginsMemo(function, edge.Value, visiting, memo)
				if !known {
					return nil, false
				}
				origins = append(origins, edgeOrigins...)
			}
			return uniqueEscapeValues(origins), true
		case mir.OpChangeType, mir.OpMakeInterface, mir.OpChangeInterface:
			if len(instruction.Args) != 0 {
				return returnedReferenceOriginsMemo(function, instruction.Args[0], visiting, memo)
			}
		case mir.OpConvert, mir.OpMultiConvert:
			if len(instruction.Args) != 0 {
				source := function.Value(instruction.Args[0])
				if source != nil && (mir.PreservesMemoryRepresentation(source.Type, value.Type) || mir.IsUnsafePointerConversion(source.Type, value.Type)) {
					return returnedReferenceOriginsMemo(function, source.ID, visiting, memo)
				}
			}
		case mir.OpCall:
			call := instruction.Call
			if call != nil {
				if mir.IsUnsafeSliceCall(call) && len(call.Args) == 2 || mir.IsUnsafeSliceDataCall(call) && len(call.Args) == 1 {
					return returnedReferenceOriginsMemo(function, call.Args[0], visiting, memo)
				}
				callee := call.StaticCallee
				if callee == nil {
					return nil, false
				}
				var origins []escapeValueRef
				found := false
				for _, block := range callee.Blocks {
					for _, returned := range block.Instructions {
						if returned.Operation != mir.OpReturn || len(returned.Args) == 0 {
							continue
						}
						found = true
						returnedOrigins, known := returnedReferenceOriginsMemo(callee, returned.Args[0], visiting, memo)
						if !known {
							return nil, false
						}
						for _, origin := range returnedOrigins {
							bound, ok := bindReturnedOrigin(callee, function, call, origin)
							if !ok {
								return nil, false
							}
							origins = append(origins, bound)
						}
					}
				}
				return uniqueEscapeValues(origins), found
			}
		}
	}
	if !valueMayCarryReference(value.Type) {
		return nil, true
	}
	return []escapeValueRef{ref}, true
}

func bindReturnedOrigin(callee, caller *mir.Func, call *mir.CallCommon, origin escapeValueRef) (escapeValueRef, bool) {
	if origin.function != callee || call == nil {
		return origin, true
	}
	value := callee.Value(origin.value)
	if value == nil {
		return escapeValueRef{}, false
	}
	switch value.Kind {
	case mir.ValParam:
		if value.Index < 0 || value.Index >= len(call.Args) {
			return escapeValueRef{}, false
		}
		return escapeValueRef{function: caller, value: call.Args[value.Index]}, true
	case mir.ValFreeVar:
		bindings := closureBindingsIR(caller, call.Value)
		if value.Index < 0 || value.Index >= len(bindings) {
			return escapeValueRef{}, false
		}
		return escapeValueRef{function: caller, value: bindings[value.Index]}, true
	}
	return origin, true
}

func uniqueEscapeValues(values []escapeValueRef) []escapeValueRef {
	seen := make(map[escapeValueRef]struct{}, len(values))
	result := make([]escapeValueRef, 0, len(values))
	for _, value := range values {
		if _, ok := seen[value]; !ok {
			seen[value] = struct{}{}
			result = append(result, value)
		}
	}
	return result
}

func closureBindingsIR(function *mir.Func, valueID mir.ValueID) []mir.ValueID {
	value := function.Value(valueID)
	if value == nil || value.Def == nil || value.Def.Operation != mir.OpMakeClosure || len(value.Def.Args) < 2 {
		return nil
	}
	return value.Def.Args[1:]
}

func recordUnknownEscapeOrigin(summary *mir.EscapeSummary, origin escapeValueRef, position token.Pos, sink mir.EscapeSink, reason string) {
	value := origin.function.Value(origin.value)
	summary.Unknown = true
	summary.Values = true
	region := mir.MemoryRegion{Kind: mir.RegionUnknown, Owner: mir.IRMemoryOwner{Function: origin.function, ID: origin.value}, Function: origin.function, OwnerID: origin.value, FunctionIR: origin.function}
	summary.Facts[mir.EscapeFact{
		Origin: value, Function: origin.function, Value: origin.value, Region: region,
		Position: position, Sink: sink, Reason: reason + "; storage origin is unknown",
	}] = struct{}{}
}

func substituteEscapeSummary(destination *mir.EscapeSummary, resolver mir.RegionResolver, edge *mir.CallEdge, source mir.EscapeSummary) error {
	if source.Unknown {
		destination.Unknown = true
		destination.UnknownUnattributed = destination.UnknownUnattributed || source.UnknownUnattributed
	}
	for index := range source.Parameters {
		if index < 0 || index >= len(edge.Arguments) {
			destination.Unknown = true
			destination.UnknownUnattributed = true
			continue
		}
		recordEscapingValue(resolver.Module, edge.Caller, resolver, destination, edge.Arguments[index], edge.Position,
			mir.EscapeCallee, fmt.Sprintf("callee %s retains parameter %d", edge.TargetName, index))
	}
	for index := range source.Captures {
		if index < 0 || index >= len(edge.Captures) {
			destination.Unknown = true
			destination.UnknownUnattributed = true
			continue
		}
		recordEscapingValue(resolver.Module, edge.Caller, resolver, destination, edge.Captures[index], edge.Position,
			mir.EscapeCallee, fmt.Sprintf("callee %s retains capture %d", edge.TargetName, index))
	}
	for region := range source.Regions {
		if region.Kind == mir.RegionBorrowed || region.Kind == mir.RegionCaptured {
			continue
		}
		destination.Values = true
		destination.Regions[region] = struct{}{}
	}
	for fact := range source.Facts {
		if fact.Region.Kind == mir.RegionBorrowed || fact.Region.Kind == mir.RegionCaptured {
			continue
		}
		forwarded := fact
		forwarded.Position = edge.Position
		forwarded.Sink = mir.EscapeCallee
		forwarded.Reason = fmt.Sprintf("callee %s propagates an escaping region of kind %d", edge.TargetName, fact.Region.Kind)
		destination.Facts[forwarded] = struct{}{}
	}
	return nil
}

func equalEscapeSummary(left, right mir.EscapeSummary) bool {
	return left.Values == right.Values &&
		left.Unknown == right.Unknown &&
		left.UnknownUnattributed == right.UnknownUnattributed &&
		maps.Equal(left.Parameters, right.Parameters) &&
		maps.Equal(left.Captures, right.Captures) &&
		maps.Equal(left.Regions, right.Regions) &&
		maps.Equal(left.Facts, right.Facts)
}

func appendEscapeProofs(module *mir.Module, function *mir.Func, summary mir.EscapeSummary) {
	for _, fact := range EscapeFactsSorted(summary) {
		origin := "<unknown>"
		if fact.Origin != nil {
			origin = fact.Origin.String()
		}
		mir.AppendUniqueMemoryProof(module, mir.ProofWitness{
			Rule: mir.ProofEscapeAnalysis, Function: function.QualifiedName(), Position: fact.Position,
			Subject: fmt.Sprintf("%s rooted at %s crosses a lifetime boundary", origin, mir.MemoryRegionOwnerName(fact.Region)),
			Reason:  fact.Reason, Origin: fact.Origin, Target: "Go object lifetime",
		})
	}
}

// EscapeFactsSorted returns the escape facts in summary in deterministic order.
func EscapeFactsSorted(summary mir.EscapeSummary) []mir.EscapeFact {
	facts := make([]mir.EscapeFact, 0, len(summary.Facts))
	for fact := range summary.Facts {
		facts = append(facts, fact)
	}
	sort.Slice(facts, func(i, j int) bool {
		if facts[i].Position != facts[j].Position {
			return facts[i].Position < facts[j].Position
		}
		if facts[i].Sink != facts[j].Sink {
			return facts[i].Sink < facts[j].Sink
		}
		if facts[i].Region.Kind != facts[j].Region.Kind {
			return facts[i].Region.Kind < facts[j].Region.Kind
		}
		return mir.MemoryRegionOwnerName(facts[i].Region) < mir.MemoryRegionOwnerName(facts[j].Region)
	})
	return facts
}

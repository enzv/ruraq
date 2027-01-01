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
	"math/bits"
	"path/filepath"
	"sort"
	"strconv"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/loader"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
)

// Package-internal aliases to diag, isa, obj, and mir so analysis files
// migrated from package internal can reference IR and proof types directly.
type (
	diagnosticError = diag.Error
	Phase           = diag.Phase

	VerifierPointerClass = isa.VerifierPointerClass

	kernelProjection = obj.KernelProjection
	SlogSite         = obj.SlogSite
	SlogField        = obj.SlogField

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

	globalLayout            = mir.GlobalLayout
	RodataEmbedFSInfo       = mir.RodataEmbedFSInfo
	RodataErrorSentinelInfo = mir.RodataErrorSentinelInfo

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

	regionUnknown = mir.MemUnknown
	regionNull    = mir.MemNull
	regionData    = mir.MemData
	regionMapVal  = mir.MemMapVal
	regionStack   = mir.MemStack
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

// FormatError formats a check diagnostic error.
func FormatError(format string, args ...any) error { return diag.Errorf(format, args...) }

func WrapError(operation string, cause error) error { return diag.Wrap(operation, cause) }

// DiagnosticCode returns the diagnostic code string for err.
func DiagnosticCode(err error) string { return diag.CodeString(err) }

func qualifiedFunctionIR(fn *FunctionIR) string { return fn.QualifiedName() }

func isIOReaderAtType(typ types.Type) bool { return mir.IsIOReaderAtType(typ) }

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

func signatureArgumentRegisterCount(sig *types.Signature) int {
	return mir.SignatureArgumentRegisterCount(sig)
}

func isHostLayoutMarkerType(typ types.Type) bool { return mir.IsHostLayoutMarkerType(typ) }

func isZeroSizedMarkerField(t types.Type, s types.Sizes) bool {
	return mir.IsZeroSizedMarkerField(t, s)
}

func typeSizeof(typ types.Type, sizes types.Sizes) int64 { return mir.TypeSizeof(typ, sizes) }

func btfTypeForGo(typ types.Type, sourcePackagePath string, sizes types.Sizes) (btf.Type, error) {
	return obj.BTFTypeForGo(typ, sourcePackagePath, sizes)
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
	return mir.IsRURAQType(typ, packagePath, name)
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
	return ok && obj.NamedContextType(marker, packagePath) && marker.Obj().Pkg().Path() == packagePath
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

type Contract = mir.Contract

type programContract = Contract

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
	contextXDP           = mir.ContextXDP
	contextSKB           = ContextSKB
	contextReusePort     = mir.ContextReusePort
	contextSkMsg         = mir.ContextSkMsg
	contextFlowDissector = mir.ContextFlowDissector
	contextNetfilter     = ContextNetfilter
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
	netipOpAddrFrom4    = NetipOpAddrFrom4
	netipOpAddrPortFrom = NetipOpAddrPortFrom
	netipOpAddrUnmap    = NetipOpAddrUnmap
	netipOpAddrBitLen   = NetipOpAddrBitLen
	netipOpAddrPrefix   = NetipOpAddrPrefix
	netipOpAddrPortAddr = NetipOpAddrPortAddr
	netipOpParse        = NetipOpParse
	netipOpPrefixFrom   = NetipOpPrefixFrom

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

func withCallPathIR(callPath []*FunctionIR, packageSources sourcePackageMap, sourcePackagePath string, err error) error {
	if err == nil || len(callPath) < 2 {
		return err
	}
	names := make([]string, 0, len(callPath))
	for _, function := range callPath {
		var source *SourcePackage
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
		default:
			names = append(names, qualifiedFunctionIR(function))
		}
	}
	return WrapError(fmt.Sprintf("ruraq: call chain %s", strings.Join(names, " -> ")), err)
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

func findSyncOnceDoTargetsIR(functions []*FunctionIR, used map[*GlobalIR]bool) map[*GlobalIR]*FunctionIR {
	return loader.FindSyncOnceDoTargetsIR(functions, used)
}

func isLocalAllocStructTypeIR(typ types.Type) bool {
	return IsLocalAllocStructTypeIR(typ, isMemoryType)
}

func collectPackageMapDirectives(pkg *SourcePackage, ruraqPackagePath string) (map[*types.Var]mapDirectiveBinding, error) {
	if pkg == nil {
		return nil, nil
	}
	return loader.CollectPackageMapDirectives(pkg.Syntax, pkg.Fset, pkg.TypesInfo, pkg.Types, ruraqPackagePath)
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

func staticInterfaceAlternativesIR(function *FunctionIR, id ValueID, _ map[ValueID]bool) ([]*InstructionIR, bool) {
	if function == nil || id == NoValue {
		return nil, false
	}
	type res struct {
		alts []*InstructionIR
		ok   bool
	}
	r := mir.EvalValue(function, id, res{}, func(v *ValueIR, rec func(ValueID) res) res {
		if v.Kind != ValInstr || v.Def == nil {
			return res{}
		}
		switch inst := v.Def; inst.Operation {
		case IROpMakeInterface:
			if len(inst.Args) != 1 {
				return res{}
			}
			if c := function.Value(inst.Args[0]); c != nil && mir.SupportedInterfaceConcreteValue(c.Type) {
				return res{alts: []*InstructionIR{inst}, ok: true}
			}
		case IROpPhi:
			if _, ok := types.Unalias(v.Type).Underlying().(*types.Interface); !ok || len(inst.PhiEdges) == 0 {
				return res{}
			}
			var alts []*InstructionIR
			for _, edge := range inst.PhiEdges {
				er := rec(edge.Value)
				if !er.ok {
					return res{}
				}
				alts = append(alts, er.alts...)
			}
			if len(alts) > 0 {
				return res{alts: alts, ok: true}
			}
		}
		return res{}
	})
	return r.alts, r.ok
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
		if !mir.ContainsIdenticalType(typesSeen, concrete.Type) {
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
		if mir.ContainsIdenticalType(plan.Concrete, concrete.Type) {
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
	proveBoundedLoopAppendPhisIR(function, analysis)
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
				setFlowPointerIR(&state, value.ID, pointerFactIR{
					Kind: pointerGlobalData, Global: value.Global, AllocationExtent: extent,
					Offset: exactRange(0), Extent: location.Size, Alignment: location.Alignment,
				})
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
			setFlowPointerIR(&state, value.ID, pointerFactIR{
				Kind: pointerGlobalData, Global: value.Global, AllocationExtent: size,
				Offset: exactRange(0), Extent: size, Alignment: max(1, int(sizes.Alignof(globalPointer.Elem()))),
			})
			setFlowNonNilIR(&state, value.ID)
		}
	}
	for _, id := range function.Params {
		parameter := function.Value(id)
		if parameter == nil {
			continue
		}
		if proof, ok := kernelProofs[parameter]; ok {
			setFlowPointerIR(&state, id, pointerFactIR{Kind: pointerKernel, Origin: id, Kernel: proof.Projection, Trusted: proof.Trusted, Offset: exactRange(0)})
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
				setFlowPointerIR(&state, id, pointerFactIR{
					Kind: pointerStack, Allocation: id, ExternalStack: true,
					AllocationExtent: size, Offset: exactRange(0), Extent: size, Alignment: int(sizes.Alignof(pointer.Elem())),
				})
				setFlowNonNilIR(&state, id)
			}
		}
		if proof, ok := sliceProofs[parameter]; ok {
			stride := sizes.Sizeof(proof.Element)
			if stride > 0 && proof.CapacityUpper > 0 && proof.CapacityUpper <= maxScratchpadValueSize/stride {
				size := proof.CapacityUpper * stride
				setFlowPointerIR(&state, id, pointerFactIR{
					Kind: pointerStack, Allocation: id, ExternalStack: true,
					AllocationExtent: size, Offset: exactRange(0), Extent: size, Alignment: int(sizes.Alignof(proof.Element)),
				})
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
			setFlowPointerIR(&state, id, pointerFactIR{
				Kind: pointerStack, Allocation: id, ExternalStack: true,
				AllocationExtent: size, Offset: exactRange(0), Extent: size, Alignment: int(sizes.Alignof(pointer.Elem())),
			})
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
	if isBool(conditionValue.Type) {
		if condVal, ok := condition.ExactInt64(); ok {
			return (condVal != 0) == (to == branch.Targets[0])
		}
	}
	return true
}

func constantFlowBoolIR(function *FunctionIR, id ValueID) (bool, bool) {
	if function == nil || id == NoValue {
		return false, false
	}
	type res struct {
		val, ok bool
	}
	r := mir.EvalValue(function, id, res{}, func(v *ValueIR, rec func(ValueID) res) res {
		if v.IsConst() {
			if v.Const != nil && v.Const.Kind() == constant.Bool {
				return res{constant.BoolVal(v.Const), true}
			}
			return res{}
		}
		if v.Def == nil {
			return res{}
		}
		switch v.Def.Operation {
		case IROpUnOp:
			if v.Def.Token == token.NOT && len(v.Def.Args) == 1 {
				c := rec(v.Def.Args[0])
				return res{!c.val, c.ok}
			}
		case IROpBinOp:
			if len(v.Def.Args) != 2 {
				return res{}
			}
			if v.Def.Token == token.LAND || v.Def.Token == token.LOR {
				l := rec(v.Def.Args[0])
				if !l.ok {
					return res{}
				}
				if v.Def.Token == token.LAND && !l.val {
					return res{false, true}
				}
				if v.Def.Token == token.LOR && l.val {
					return res{true, true}
				}
				return rec(v.Def.Args[1])
			}
			l, lok := irConstantRange(function.Value(v.Def.Args[0]))
			r, rok := irConstantRange(function.Value(v.Def.Args[1]))
			if !lok || !rok {
				return res{}
			}
			cmp := l.CmpMin(r)
			switch v.Def.Token {
			case token.EQL:
				return res{cmp == 0, true}
			case token.NEQ:
				return res{cmp != 0, true}
			case token.LSS:
				return res{cmp < 0, true}
			case token.LEQ:
				return res{cmp <= 0, true}
			case token.GTR:
				return res{cmp > 0, true}
			case token.GEQ:
				return res{cmp >= 0, true}
			}
		}
		return res{}
	})
	return r.val, r.ok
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
				setFlowPointerIR(&state, instruction.ID, pointerFactIR{
					Kind: pointerStack, Allocation: instruction.ID,
					AllocationExtent: size, Offset: exactRange(0), Extent: size, Alignment: alignment,
				})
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
					setRangeIR(&state, value, exactRange(1))
				} else if v, ok := operand.ExactInt64(); ok && v == 1 {
					setRangeIR(&state, value, exactRange(0))
				}
			case token.MUL:
				if analysis != nil {
					if cv, ok := mir.RodataStructPtrScalarFieldForValue(function, value, analysis.Globals); ok && cv != nil {
						if cv.Kind() == constant.Int {
							if iv, ok := constant.Int64Val(cv); ok {
								setRangeIR(&state, value, exactRange(iv))
								break
							}
						} else if cv.Kind() == constant.Bool {
							if constant.BoolVal(cv) {
								setRangeIR(&state, value, exactRange(1))
							} else {
								setRangeIR(&state, value, exactRange(0))
							}
							break
						}
					}
					if mir.RodataSliceElementFieldNonZero(function, value, analysis.Globals, sizes) {
						setFlowNonZeroIR(&state, value.ID)
					}
				}
				if pointer, ok := state.Pointers[instruction.Args[0]]; ok && pointer.Kind == pointerStack {
					if off, ok := pointer.Offset.ExactInt64(); ok {
						location := memoryLocationIR{Allocation: pointer.Allocation, Origin: pointer.Origin, Offset: off, Size: sizes.Sizeof(instruction.Type), Typ: instruction.Type}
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
								setRangeIR(&state, value, exactRange(0))
							}
						}
						if state.NonZeroMemory[location] {
							setFlowNonZeroIR(&state, value.ID)
						}
					}
				}
			}
		}
	case IROpField:
		if value != nil && analysis != nil && mir.RodataSliceElementFieldNonZero(function, value, analysis.Globals, sizes) {
			setFlowNonZeroIR(&state, value.ID)
		}
	case IROpConvert, IROpChangeType, IROpMultiConvert:
		if value != nil && len(instruction.Args) == 1 {
			setRangeIR(&state, value, convertRange(rangeOfValueIR(function, instruction.Args[0], state), instruction.Type))
			if source := function.Value(instruction.Args[0]); source != nil && (mir.PreservesMemoryRepresentation(source.Type, instruction.Type) || mir.IsUnsafePointerConversion(source.Type, instruction.Type)) {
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
							pointer.Offset = mir.AddExactOffset(pointer.Offset, offsets[instruction.FieldIdx])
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
							setFlowPointerIR(&state, value.ID, pointerFactIR{
								Kind: pointerMapValue, MapGlobal: global, Origin: value.ID,
								AllocationExtent: size, Offset: exactRange(0), Extent: size, Alignment: max(1, int(sizes.Alignof(pointerType.Elem()))),
							})
							setFlowNonNilIR(&state, value.ID)
						}
					}
				}
			}
			if base != nil && index != nil {
				pointer, known := state.Pointers[base.ID]
				if !known && analysis != nil {
					if global, info, isROSlice := mir.RodataSliceGlobalForValue(function, base, analysis.Globals); isROSlice {
						pointer = pointerFactIR{
							Kind:             pointerMapValue,
							MapGlobal:        global,
							Origin:           value.ID,
							AllocationExtent: info.Length * info.Stride,
							Offset:           exactRange(0),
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
						outOfAlloc := !indexRange.IsNonNeg() || !indexRange.IsInt64() ||
							(pointer.AllocationExtent > 0 && stride > 0 && indexRange.Max >= pointer.AllocationExtent/stride)
						if outOfAlloc {
							if indRange, ok := rangeIndexInductionRangeIR(function, instruction, base.ID, index.ID, analysis, state); ok {
								indexRange = indRange
							} else if rtRange, ok := runtimeCheckedSliceIndexRangeIR(function, base.ID, index.ID, analysis); ok {
								indexRange = rtRange
							}
						}
						pointer.Offset = mir.AddExactRanges(pointer.Offset, mir.MultiplyRange(indexRange, stride))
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
							setFlowPointerIR(&state, value.ID, pointerFactIR{
								Kind: pointerMapValue, MapGlobal: global, Origin: value.ID,
								AllocationExtent: size, Offset: exactRange(0), Extent: size, Alignment: max(1, int(sizes.Alignof(pointerType.Elem()))),
							})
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
								setFlowPointerIR(&state, value.ID, pointerFactIR{
									Kind: pointerMapValue, MapGlobal: global, Origin: value.ID,
									AllocationExtent: size, Offset: exactRange(0), Extent: size, Alignment: max(1, int(sizes.Alignof(pointerType.Elem()))),
								})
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
								setRangeIR(&state, value, mir.IntRange(0, length-1))
							}
						} else if analysis != nil {
							if proof, ok := sliceProofForValueIR(sequence, analysis.ParameterSliceProofsIR, analysis); ok &&
								proof.Length.IsNonNeg() && proof.Length.IsInt64() && proof.Length.Max > 0 {
								setRangeIR(&state, value, mir.IntRange(0, proof.Length.Max-1))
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
					pointer.Offset = mir.AddExactOffset(pointer.Offset, layout.Offset*stride)
					if pointer.Offset.IsInt64() {
						pointer.Extent = max(int64(0), pointer.AllocationExtent-pointer.Offset.Max)
					}
					pointer.Alignment = gcd(pointer.Alignment, int(sizes.Alignof(layout.Element)))
					setFlowPointerIR(&state, value.ID, pointer)
				}
			} else if analysis != nil {
				proof, ok := analysis.DynamicSliceBoundsIR[instruction]
				if ok && proof.Backing != NoValue && proof.Element != nil && proof.StartOffset.Valid &&
					proof.Capacity.IsInt64() && proof.Capacity.Max >= 0 {
					backing := function.Value(proof.Backing)
					pointer, known := state.Pointers[proof.Backing]
					if !known {
						pointer, known = localStackPointerFactIR(backing, instruction, analysis, make(map[ValueID]bool))
					}
					stride := sizes.Sizeof(proof.Element)
					if known && pointer.Kind == pointerStack && !pointer.Invalidated && stride > 0 &&
						proof.Capacity.Max <= math.MaxInt64/stride {
						offset := mir.AddExactRanges(pointer.Offset, mir.MultiplyRange(proof.StartOffset, stride))
						extent := proof.Capacity.Max * stride
						if offset.IsNonNeg() && offset.MaxPlusLessEqual(extent, pointer.AllocationExtent) {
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
				if capacityRange.IsInt64() && capacityRange.Max >= 0 {
					capacity, known = capacityRange.Max, true
				}
			}
			if ok && known && capacity >= 0 {
				stride := sizes.Sizeof(slice.Elem())
				if stride >= 0 && capacity <= maxScratchpadValueSize/max(int64(1), stride) {
					size := capacity * stride
					setFlowPointerIR(&state, value.ID, pointerFactIR{
						Kind: pointerStack, Allocation: value.ID, ExternalStack: true,
						AllocationExtent: size, Offset: exactRange(0), Extent: size, Alignment: int(sizes.Alignof(slice.Elem())),
					})
				}
			}
		}
	case IROpStore:
		if len(instruction.Args) == 2 {
			pointer, stored := state.Pointers[instruction.Args[0]], function.Value(instruction.Args[1])
			if stored != nil && pointer.Kind == pointerStack {
				if off, ok := pointer.Offset.ExactInt64(); ok {
					location := memoryLocationIR{Allocation: pointer.Allocation, Origin: pointer.Origin, Offset: off, Size: sizes.Sizeof(stored.Type), Typ: stored.Type}
					for old := range state.Memory {
						if sameMemoryRegionIR(old, location) && rangesOverlap(old.Offset, old.Size, location.Offset, location.Size) {
							deleteFlowMemoryIR(&state, old)
							deleteFlowNonZeroMemoryIR(&state, old)
						}
					}
					storedRange := rangeOfValueIR(function, stored.ID, state)
					setFlowMemoryIR(&state, location, storedRange)
					if isNonZeroRange(storedRange) {
						setFlowNonZeroMemoryIR(&state, location)
					}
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
							pointer.Offset = mir.AddExactOffset(pointer.Offset, appended.Result.Offset*stride)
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
			} else if mir.IsUnsafeSliceDataCall(call) && len(call.Args) == 1 {
				argID := call.Args[0]
				if ptr, ok := state.Pointers[argID]; ok {
					setFlowPointerIR(&state, value.ID, ptr)
				}
				if state.NonNil[argID] {
					setFlowNonNilIR(&state, value.ID)
				}
			}
			if isObjectFunctionIntrinsic(objectCalleeForCall(nil, function, instruction), packagePath, "TaskFromVPID") {
				// TaskFromVPID returns an owned kernel task reference that may be nil.
				// Preserve its trusted projection while keeping it nullable until the
				// source program's nil check refines this flow state.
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
								setRangeIR(&state, value, exactRange(view.End-view.Start))
							} else {
								setRangeIR(&state, value, mir.UintRange(0, math.MaxUint32))
							}
							packetLength = true
						}
					}
					if !packetLength {
						if _, info, isROSlice := mir.RodataSliceGlobalForValue(function, argument, analysis.Globals); isROSlice {
							setRangeIR(&state, value, exactRange(info.Length))
						} else if length, ok := staticSequenceLengthIR(function, argument, builtin); ok {
							setRangeIR(&state, value, exactRange(length))
						} else if proof, ok := sliceProofForValueIR(argument, sliceProofs, analysis); ok {
							if builtin == "len" {
								setRangeIR(&state, value, proof.Length)
							} else {
								setRangeIR(&state, value, proof.Capacity)
							}
						} else if isStringType(argument.Type) && builtin == "len" {
							if bound, ok := boundedStringLengthIR(argument, analysis, make(map[*ValueIR]bool)); ok && bound >= 0 {
								setRangeIR(&state, value, mir.IntRange(0, bound))
							} else {
								setRangeIR(&state, value, nonNegFullRange(value.Type))
							}
						} else {
							// Go's len and cap results are non-negative even when the
							// source length is not statically bounded.
							setRangeIR(&state, value, nonNegFullRange(value.Type))
						}
					}
				}
			} else if isByteIndexSearchCallIR(call) && len(call.Args) >= 1 {
				argument := function.Value(call.Args[0])
				if length, ok := staticSequenceLengthIR(function, argument, "len"); ok {
					setRangeIR(&state, value, mir.IntRange(-1, length-1))
				} else if proof, ok := sliceProofForValueIR(argument, sliceProofs, analysis); ok && proof.Length.IsInt64() {
					setRangeIR(&state, value, mir.IntRange(-1, proof.Length.Max-1))
				}
			} else if isSequenceIndexCallIR(call) && len(call.Args) >= 2 {
				haystack := function.Value(call.Args[0])
				needle := function.Value(call.Args[1])
				var maxHay int64
				haveMaxHay := false
				if length, ok := staticSequenceLengthIR(function, haystack, "len"); ok {
					maxHay, haveMaxHay = length, true
				} else if proof, ok := sliceProofForValueIR(haystack, sliceProofs, analysis); ok && proof.Length.IsInt64() {
					maxHay, haveMaxHay = proof.Length.Max, true
				}
				if haveMaxHay {
					minNeedle := int64(0)
					if nlen, ok := staticSequenceLengthIR(function, needle, "len"); ok {
						minNeedle = nlen
					} else if nproof, ok := sliceProofForValueIR(needle, sliceProofs, analysis); ok && nproof.Length.IsNonNeg() && nproof.Length.IsInt64() {
						minNeedle = nproof.Length.Min
					}
					maxIdx := max(int64(-1), maxHay-minNeedle)
					setRangeIR(&state, value, mir.IntRange(-1, maxIdx))
				}
			} else if operation, ok := kernelOperationForExternal(call.StaticExt, packagePath); ok {
				setFlowPointerIR(&state, value.ID, pointerFactIR{Kind: pointerKernel, Origin: value.ID, Kernel: operation.Result, Trusted: operation.Trusted})
				setFlowNonNilIR(&state, value.ID)
			} else if call.StaticExt != nil {
				operation, mapOperation := resolveMapCallOperationIR(function, call, packagePath)
				if mapOperation && (operation.Op == mapOpSockRedirectSKB || operation.Op == mapOpSockRedirectMsg) {
					setRangeIR(&state, value, mir.IntRange(0, 1))
				} else if mapOperation &&
					(operation.Op == mapOpLookup || operation.Op == mapOpTaskStorageLookup || operation.Op == mapOpTaskStorageLoadOrStore) && len(call.Args) != 0 {
					if pointerType, ok := types.Unalias(instruction.Type).Underlying().(*types.Pointer); ok {
						size := sizes.Sizeof(pointerType.Elem())
						if size > 0 {
							setFlowPointerIR(&state, value.ID, pointerFactIR{
								Kind:      pointerMapValue,
								MapGlobal: resourceGlobalFromValueIR(function, call.Args[0], make(map[ValueID]bool)),
								Origin:    value.ID, AllocationExtent: size, Offset: exactRange(0),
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

// constIndexBelowLenViaBoundIR proves constant index c < len(seq) when a
// dominating branch guarantees len(seq) >= bound and the flow state proves
// bound.Min > c (e.g. utf8.DecodeRuneInString: n >= sz && sz > 3 => 3 < n).
func constIndexBelowLenViaBoundIR(function *FunctionIR, c int64, seqID ValueID, atBlock *BlockIR, state flowStateIR) bool {
	if function == nil || seqID == NoValue || atBlock == nil || c < 0 {
		return false
	}
	isLenOfSeq := func(id ValueID) bool {
		v := function.Value(id)
		return v != nil && v.Def != nil && v.Def.Operation == IROpCall && v.Def.Call != nil &&
			v.Def.Call.Builtin == "len" && len(v.Def.Call.Args) == 1 && v.Def.Call.Args[0] == seqID
	}
	for _, blk := range function.Blocks {
		if blk == nil || len(blk.Instructions) == 0 {
			continue
		}
		term := blk.Instructions[len(blk.Instructions)-1]
		if term == nil || term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
			continue
		}
		cond := function.Value(term.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			continue
		}
		lhs, rhs := cond.Def.Args[0], cond.Def.Args[1]
		var boundID ValueID
		var strict bool
		if term.Targets[1] != nil && term.Targets[1].Dominates(atBlock) {
			// False branch of (len < bound) => len >= bound; (bound > len) => len >= bound.
			switch {
			case cond.Def.Token == token.LSS && isLenOfSeq(lhs):
				boundID, strict = rhs, false
			case cond.Def.Token == token.GTR && isLenOfSeq(rhs):
				boundID, strict = lhs, false
			case cond.Def.Token == token.LEQ && isLenOfSeq(lhs):
				boundID, strict = rhs, true
			case cond.Def.Token == token.GEQ && isLenOfSeq(rhs):
				boundID, strict = lhs, true
			}
		} else if term.Targets[0] != nil && term.Targets[0].Dominates(atBlock) {
			// True branch of (len >= bound) => len >= bound; (len > bound) => len > bound.
			switch {
			case cond.Def.Token == token.GEQ && isLenOfSeq(lhs):
				boundID, strict = rhs, false
			case cond.Def.Token == token.LEQ && isLenOfSeq(rhs):
				boundID, strict = lhs, false
			case cond.Def.Token == token.GTR && isLenOfSeq(lhs):
				boundID, strict = rhs, true
			case cond.Def.Token == token.LSS && isLenOfSeq(rhs):
				boundID, strict = lhs, true
			}
		}
		if boundID == NoValue {
			continue
		}
		br := rangeOfValueIR(function, boundID, state)
		if br.Valid && !br.IsEmpty() {
			if br.Unsigned {
				if (!strict && br.UMin > uint64(c)) || (strict && br.UMin >= uint64(c)) {
					return true
				}
			} else if (!strict && br.Min > c) || (strict && br.Min >= c) {
				return true
			}
		}
		// Fallback: check dominating comparison on boundID itself (e.g. !(sz <= 3) => sz >= 4).
		for _, gblk := range function.Blocks {
			if gblk == nil || len(gblk.Instructions) == 0 {
				continue
			}
			gterm := gblk.Instructions[len(gblk.Instructions)-1]
			if gterm == nil || gterm.Operation != IROpIf || len(gterm.Args) != 1 || len(gterm.Targets) != 2 {
				continue
			}
			gcond := function.Value(gterm.Args[0])
			if gcond == nil || gcond.Def == nil || gcond.Def.Operation != IROpBinOp || len(gcond.Def.Args) != 2 {
				continue
			}
			gl, gr := gcond.Def.Args[0], gcond.Def.Args[1]
			if gterm.Targets[1] != nil && gterm.Targets[1].Dominates(atBlock) {
				// False branch of (bound <= k) => bound > k; (bound < k) => bound >= k.
				if gl == boundID {
					if k, ok := constantInt64IR(function, gr); ok {
						if gcond.Def.Token == token.LEQ && ((!strict && k >= c) || (strict && k >= c-1)) {
							return true
						}
						if gcond.Def.Token == token.LSS && ((!strict && k > c) || (strict && k >= c)) {
							return true
						}
					}
				} else if gr == boundID {
					if k, ok := constantInt64IR(function, gl); ok {
						if gcond.Def.Token == token.GEQ && ((!strict && k >= c) || (strict && k >= c-1)) {
							return true
						}
						if gcond.Def.Token == token.GTR && ((!strict && k > c) || (strict && k >= c)) {
							return true
						}
					}
				}
			} else if gterm.Targets[0] != nil && gterm.Targets[0].Dominates(atBlock) {
				// True branch of (bound > k) => bound > k; (bound >= k) => bound >= k.
				if gl == boundID {
					if k, ok := constantInt64IR(function, gr); ok {
						if gcond.Def.Token == token.GTR && ((!strict && k >= c) || (strict && k >= c-1)) {
							return true
						}
						if gcond.Def.Token == token.GEQ && ((!strict && k > c) || (strict && k >= c)) {
							return true
						}
					}
				} else if gr == boundID {
					if k, ok := constantInt64IR(function, gl); ok {
						if gcond.Def.Token == token.LSS && ((!strict && k >= c) || (strict && k >= c-1)) {
							return true
						}
						if gcond.Def.Token == token.LEQ && ((!strict && k > c) || (strict && k >= c)) {
							return true
						}
					}
				}
			}
		}
	}
	return false
}

func collectInstructionProofsIR(analysis *functionAnalysis, instruction *InstructionIR, state flowStateIR, sizes types.Sizes) {
	if instruction == nil || analysis == nil || analysis.IrFunction == nil {
		return
	}
	function := analysis.IrFunction
	if instruction.Operation == IROpCall && instruction.Call != nil && instruction.ID != NoValue {
		value := function.Value(instruction.ID)
		if value != nil && isByteSliceType(value.Type) && isCommMethodCallIR(instruction.Call, analysis.PackagePath) && len(instruction.Call.Args) != 0 {
			zero := exactRange(0)
			capacity := exactRange(16)
			analysis.DynamicSliceBoundsIR[instruction] = dynamicSliceProofIR{
				Backing: instruction.Call.Args[0], Element: types.Typ[types.Byte],
				Low: zero, Length: mir.IntRange(0, 16),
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
							observedRange := mir.IntersectRange(rangeOfValueIR(function, observed.ID, before), proof.Length)
							if observedRange.IsInt64() && observedRange.Max >= 1 && observedRange.Min < 1 {
								observedRange.Min = 1
							}
							if observedRange.Valid && !observedRange.IsEmpty() {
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
						valueRange = exactRange(c)
						proven = true
					} else if valueRange.IsNonNeg() {
						proven = true
					}
				}
				if !proven && instruction.Block != nil {
					if c, isConst := constantInt64IR(function, index.ID); isConst && c >= 0 &&
						constIndexBelowLenViaBoundIR(function, c, instruction.Args[0], instruction.Block, state) {
						valueRange = exactRange(c)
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
						if bound <= maxScratchpadValueSize/elemStride && (!capacityRange.Valid || capacityRange.IsNonNeg()) {
							analysis.MakeSliceBoundsIR[instruction] = bound
						}
					} else if capacityRange.IsNonNeg() && capacityRange.IsInt64() {
						maxCap := maxStackBytes / elemStride
						if _, isConstCap := constantInt64IR(function, capID); isConstCap {
							maxCap = maxScratchpadValueSize / elemStride
						} else if _, isAffineCap := affineUpperBoundIR(function, capID, make(map[ValueID]bool)); isAffineCap {
							maxCap = maxScratchpadValueSize / elemStride
						}
						if capacityRange.Max <= maxCap {
							analysis.MakeSliceBoundsIR[instruction] = capacityRange.Max
						}
					} else if function.PkgPath != "" && function.PkgPath != analysis.PackagePath &&
						(!capacityRange.Valid || capacityRange.IsNonNeg()) {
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
		if isNonZeroRange(valueRange) {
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
			zero := exactRange(0)
			base = dynamicSliceProofIR{
				Backing: call.ID, Element: sliceType.Elem(),
				Low: zero, Length: zero, Capacity: zero,
				CapacityUpper: 0, StartOffset: zero, BackingEnd: zero,
			}
			ok = true
		}
	}
	if !ok || !isScratchpadSliceElementType(base.Element) || !base.Length.IsInt64() ||
		!base.Capacity.IsInt64() || base.CapacityUpper < 0 {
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
				if s == "" {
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
				// where both share the same backing and i + (len(s)-j) <= cap(s),
				// zero-cap cloning append([]T(nil), s...) / append(s[:0:0], s...),
				// and appending a bounded dynamic byte slice (e.g. a[:nd] in strconv.AppendUint)
				// into a distinct scratchpad backing.
				if srcProof.Backing == base.Backing && base.CapacityUpper > 0 {
					proof.FromSlice = true
					appendSize = srcProof.CapacityUpper
				} else if base.CapacityUpper == 0 {
					proof.FromSlice = true
					appendSize = srcProof.CapacityUpper
				} else if isByteType(base.Element) {
					proof.FromSlice = true
					if srcProof.Length.IsInt64() && srcProof.Length.Max > 0 && srcProof.Length.Max < srcProof.CapacityUpper {
						appendSize = srcProof.Length.Max
					} else {
						appendSize = srcProof.CapacityUpper
					}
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
	resultLength := mir.AddExactRanges(base.Length, exactRange(appendSize))
	if !resultLength.IsInt64() || base.Length.Min < 0 || base.Capacity.Min < 0 {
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
		result.Length = mir.IntRange(0, appendSize)
		result.Capacity = exactRange(appendSize)
		result.CapacityUpper = appendSize
		result.BackingEnd = exactRange(appendSize)
		proof.AppendSize = appendSize
		proof.Result = result
		return proof, true
	}
	if resultLength.Max > base.Capacity.Min || resultLength.Max > base.CapacityUpper {
		// Allow runtime-checked bounded append when the base slice has fixed
		// backing capacity > 0, does not statically always overflow, and is not
		// a make([]T, n) with len == cap.
		if base.Backing == NoValue || base.CapacityUpper <= 0 || base.CapacityUpper > 256 ||
			resultLength.Min > base.Capacity.Max {
			return dynamicAppendProofIR{}, false
		}
		if baseValue != nil && baseValue.Def != nil && baseValue.Def.Operation == IROpMakeSlice &&
			len(baseValue.Def.Args) >= 2 && baseValue.Def.Args[0] == baseValue.Def.Args[1] {
			return dynamicAppendProofIR{}, false
		}
		proof.NeedsCapCheck = true
		clampedMax := min(base.CapacityUpper, min(resultLength.Max, base.Capacity.Max))
		resultLength = mir.IntRange(resultLength.Min, clampedMax)
	}
	result := base
	result.Length = resultLength
	proof.AppendSize = appendSize
	proof.Result = result
	return proof, true
}

// proveBoundedLoopAppendPhisIR proves no-growth bounds for loop-carried slice
// append phis (such as JSON/text string escaping loops) whose enclosing loop
// has a statically bounded trip count M and worst-case total growth within the
// slice's fixed backing capacity.
func proveBoundedLoopAppendPhisIR(function *FunctionIR, analysis *functionAnalysis) {
	if function == nil || analysis == nil || len(function.Blocks) == 0 {
		return
	}
	loops := PlanFunctionLoopsIR(function, analysis)
	if len(loops) == 0 {
		return
	}
	proveNonLoopPhisAndAppends := func(blk *BlockIR) bool {
		changed := false
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			if inst.Operation == IROpPhi && inst.ID != NoValue && isSliceType(inst.Type) {
				if _, isLoopHeader := loops[blk]; !isLoopHeader && len(inst.PhiEdges) > 0 {
					var joined dynamicSliceProofIR
					hasBase, ok := false, true
					for _, edge := range inst.PhiEdges {
						p, pOK := dynamicSliceProofForValueIR(function.Value(edge.Value), analysis)
						if !pOK || p.Backing == NoValue || !p.Length.IsInt64() || !p.Capacity.IsInt64() || p.CapacityUpper < 0 {
							ok = false
							break
						}
						if !hasBase {
							joined, hasBase = p, true
						} else {
							if joined.Backing != p.Backing || !types.Identical(types.Unalias(joined.Element), types.Unalias(p.Element)) ||
								!joined.BackingEnd.Equal(p.BackingEnd) {
								ok = false
								break
							}
							joined.Length = mir.IntRange(min(joined.Length.Min, p.Length.Min), max(joined.Length.Max, p.Length.Max))
							joined.Capacity = mir.IntRange(min(joined.Capacity.Min, p.Capacity.Min), max(joined.Capacity.Max, p.Capacity.Max))
							joined.CapacityUpper = max(joined.CapacityUpper, p.CapacityUpper)
							joined.StartOffset = mir.IntRange(min(joined.StartOffset.Min, p.StartOffset.Min), max(joined.StartOffset.Max, p.StartOffset.Max))
						}
					}
					if ok && hasBase {
						prev, existed := analysis.DynamicPhiSlicesIR[inst]
						if !existed || joined.Length.Max < prev.Length.Max || joined.Capacity.Min > prev.Capacity.Min {
							analysis.DynamicPhiSlicesIR[inst] = joined
							delete(analysis.DynamicSliceBoundsIR, inst)
							changed = true
						}
					}
				}
			} else if inst.Operation == IROpCall && inst.Call != nil && inst.Call.Builtin == "append" {
				if _, exists := analysis.DynamicAppendBoundsIR[inst]; !exists {
					if p, pOK := dynamicAppendProofForCallIR(function, inst, analysis); pOK {
						analysis.DynamicAppendBoundsIR[inst] = p
						changed = true
					}
				}
			}
		}
		return changed
	}
	for round := 0; round < 32; round++ {
		changed := false
		for _, header := range function.Blocks {
			if proveNonLoopPhisAndAppends(header) {
				changed = true
			}
			nl, ok := loops[header]
			if !ok || !nl.Proven || (nl.HasInduction && !nl.Ascending && !nl.Plan.HasStaticMaximum) {
				continue
			}
			var maxTrips int64
			var boundSeqID ValueID
			haveTrips := false
			if nl.Plan.HasStaticMaximum && nl.Plan.MaximumIterations >= 0 {
				maxTrips, haveTrips = int64(nl.Plan.MaximumIterations), true
			}
			if nl.Bound != NoValue {
				if bv := function.Value(nl.Bound); bv != nil && bv.Def != nil &&
					bv.Def.Operation == IROpCall && bv.Def.Call != nil &&
					bv.Def.Call.Builtin == "len" && len(bv.Def.Call.Args) == 1 {
					boundSeqID = bv.Def.Call.Args[0]
					if !haveTrips {
						seqVal := function.Value(boundSeqID)
						if seqVal != nil && isStringType(seqVal.Type) {
							if b, bOK := boundedStringLengthIR(seqVal, analysis, make(map[*ValueIR]bool)); bOK && b >= 0 {
								maxTrips, haveTrips = b, true
							}
						} else if seqVal != nil && isSliceType(seqVal.Type) {
							if b, bOK := boundedSliceLengthIR(seqVal, analysis, make(map[*ValueIR]bool)); bOK && b >= 0 {
								maxTrips, haveTrips = b, true
							}
						}
					}
				}
			}
			if !haveTrips || maxTrips < 0 {
				continue
			}

			cursorPhis := make(map[ValueID]bool)
			for _, inst := range header.Instructions {
				if inst == nil || inst.Operation != IROpPhi || inst.ID == NoValue || !isInteger(inst.Type) {
					continue
				}
				initZero := true
				for _, edge := range inst.PhiEdges {
					if !nl.BodyBlocks[edge.Pred] {
						if c, ok := constantInt64IR(function, edge.Value); !ok || c != 0 {
							initZero = false
							break
						}
					}
				}
				if initZero {
					cursorPhis[inst.ID] = true
				}
			}

			for _, phi := range header.Instructions {
				if phi == nil || phi.Operation != IROpPhi || phi.ID == NoValue || !isSliceType(phi.Type) {
					continue
				}
				if prev, exists := analysis.DynamicPhiSlicesIR[phi]; exists && prev.Length.Max < prev.Capacity.Min {
					continue
				}
				var base dynamicSliceProofIR
				hasBase := false
				baseOK := true
				var latchVals []ValueID
				for _, edge := range phi.PhiEdges {
					if nl.BodyBlocks[edge.Pred] {
						latchVals = append(latchVals, edge.Value)
						continue
					}
					p, pOK := dynamicSliceProofForValueIR(function.Value(edge.Value), analysis)
					if !pOK || p.Backing == NoValue || !p.Length.IsInt64() || !p.Capacity.IsInt64() || p.CapacityUpper < 0 {
						baseOK = false
						break
					}
					if !hasBase {
						base, hasBase = p, true
					} else {
						if base.Backing != p.Backing || !types.Identical(types.Unalias(base.Element), types.Unalias(p.Element)) ||
							!base.BackingEnd.Equal(p.BackingEnd) {
							baseOK = false
							break
						}
						base.Length = mir.IntRange(min(base.Length.Min, p.Length.Min), max(base.Length.Max, p.Length.Max))
						base.Capacity = mir.IntRange(min(base.Capacity.Min, p.Capacity.Min), max(base.Capacity.Max, p.Capacity.Max))
						base.CapacityUpper = max(base.CapacityUpper, p.CapacityUpper)
					}
				}
				if !baseOK || !hasBase || len(latchVals) == 0 || !isScratchpadSliceElementType(base.Element) {
					continue
				}

				var loopAppends []*InstructionIR
				var loopPhis []*InstructionIR
				type deltaRes struct {
					perIter int64
					onceMax int64
					ok      bool
				}
				memo := make(map[ValueID]deltaRes)
				visiting := make(map[ValueID]bool)
				var traceDelta func(id ValueID) deltaRes
				traceDelta = func(id ValueID) deltaRes {
					if id == phi.ID {
						return deltaRes{ok: true}
					}
					if r, done := memo[id]; done {
						return r
					}
					if visiting[id] {
						return deltaRes{}
					}
					visiting[id] = true
					defer delete(visiting, id)
					v := function.Value(id)
					if v == nil || v.Def == nil || !nl.BodyBlocks[v.Def.Block] {
						return deltaRes{}
					}
					inst := v.Def
					var res deltaRes
					switch inst.Operation {
					case IROpChangeType:
						if len(inst.Args) == 1 {
							res = traceDelta(inst.Args[0])
						}
					case IROpPhi:
						if len(inst.PhiEdges) > 0 {
							res.ok = true
							for _, e := range inst.PhiEdges {
								sub := traceDelta(e.Value)
								if !sub.ok {
									res = deltaRes{}
									break
								}
								res.perIter = max(res.perIter, sub.perIter)
								res.onceMax = max(res.onceMax, sub.onceMax)
							}
							if res.ok {
								loopPhis = append(loopPhis, inst)
							}
						}
					case IROpCall:
						if inst.Call != nil && inst.Call.Builtin == "append" && len(inst.Call.Args) >= 2 {
							prev := traceDelta(inst.Call.Args[0])
							if !prev.ok {
								break
							}
							addPerIter := int64(len(inst.Call.Args) - 1)
							addOnce := int64(0)
							validArg := true
							if len(inst.Call.Args) == 2 {
								arg := function.Value(inst.Call.Args[1])
								if arg == nil {
									validArg = false
								} else if isByteType(base.Element) && isStringType(arg.Type) {
									if arg.IsConst() && arg.Const != nil && arg.Const.Kind() == constant.String {
										addPerIter = int64(len(constant.StringVal(arg.Const)))
									} else if arg.Def != nil && arg.Def.Operation == IROpSlice && len(arg.Def.Args) >= 3 &&
										cursorPhis[arg.Def.Args[1]] && arg.Def.Args[2] == nl.IndexPhi.ID &&
										(boundSeqID != NoValue && arg.Def.Args[0] == boundSeqID ||
											func() bool {
												if baseStr := function.Value(arg.Def.Args[0]); baseStr != nil && baseStr.IsConst() && baseStr.Const != nil && baseStr.Const.Kind() == constant.String {
													return int64(len(constant.StringVal(baseStr.Const))) <= maxTrips
												}
												return false
											}()) {
										addPerIter = 0
										addOnce = maxTrips
									} else if b, bOK := boundedStringLengthIR(arg, analysis, make(map[*ValueIR]bool)); bOK && b >= 0 {
										addPerIter = b
									} else {
										validArg = false
									}
								} else if _, isSlice := types.Unalias(arg.Type).Underlying().(*types.Slice); isSlice {
									if src, static := staticSliceLayoutOfIR(function, arg, make(map[ValueID]bool)); static && src.Length >= 0 {
										addPerIter = src.Length
									} else {
										validArg = false
									}
								}
							}
							if validArg {
								loopAppends = append(loopAppends, inst)
								res = deltaRes{
									perIter: prev.perIter + addPerIter,
									onceMax: max(prev.onceMax, addOnce),
									ok:      true,
								}
							}
						}
					}
					memo[id] = res
					return res
				}

				var maxPerIter, maxOnce int64
				allOK := true
				for _, lv := range latchVals {
					r := traceDelta(lv)
					if !r.ok {
						allOK = false
						break
					}
					maxPerIter = max(maxPerIter, r.perIter)
					maxOnce = max(maxOnce, r.onceMax)
				}
				if !allOK {
					continue
				}
				if maxTrips > 0 && maxPerIter > math.MaxInt64/maxTrips {
					continue
				}
				growth := maxTrips*maxPerIter + maxOnce
				if growth < 0 || base.Length.Max > math.MaxInt64-growth {
					continue
				}
				maxLen := base.Length.Max + growth
				if maxLen > base.Capacity.Min || maxLen > base.CapacityUpper {
					continue
				}
				phiProof := base
				phiProof.Length = mir.IntRange(base.Length.Min, maxLen)
				prevPhi, hadPhi := analysis.DynamicPhiSlicesIR[phi]
				if !hadPhi || phiProof.Length.Max < prevPhi.Length.Max || phiProof.Capacity.Min > prevPhi.Capacity.Min {
					analysis.DynamicPhiSlicesIR[phi] = phiProof
					delete(analysis.DynamicSliceBoundsIR, phi)
					changed = true
				}
				for _, lp := range loopPhis {
					prevLP, hadLP := analysis.DynamicPhiSlicesIR[lp]
					if !hadLP || phiProof.Length.Max < prevLP.Length.Max || phiProof.Capacity.Min > prevLP.Capacity.Min {
						analysis.DynamicPhiSlicesIR[lp] = phiProof
						delete(analysis.DynamicSliceBoundsIR, lp)
						changed = true
					}
				}
				for _, app := range loopAppends {
					if _, exists := analysis.DynamicAppendBoundsIR[app]; exists {
						continue
					}
					if p, pOK := dynamicAppendProofForCallIR(function, app, analysis); pOK {
						analysis.DynamicAppendBoundsIR[app] = p
						changed = true
						continue
					}
					if len(app.Call.Args) == 2 {
						arg := function.Value(app.Call.Args[1])
						appProof := dynamicAppendProofIR{Base: phiProof, Result: phiProof}
						if arg != nil && isByteType(base.Element) && isStringType(arg.Type) {
							appProof.FromString = true
							if arg.IsConst() && arg.Const != nil && arg.Const.Kind() == constant.String {
								s := constant.StringVal(arg.Const)
								appProof.StringVal = s
								appProof.AppendSize = int64(len(s))
							} else if b, bOK := boundedStringLengthIR(arg, analysis, make(map[*ValueIR]bool)); bOK && b >= 0 {
								appProof.AppendSize = b
							} else {
								appProof.AppendSize = maxTrips
							}
							analysis.DynamicAppendBoundsIR[app] = appProof
							changed = true
						} else if arg != nil {
							if src, static := staticSliceLayoutOfIR(function, arg, make(map[ValueID]bool)); static {
								appProof.Source = src
								appProof.FromSlice = true
								appProof.AppendSize = src.Length
								analysis.DynamicAppendBoundsIR[app] = appProof
								changed = true
							}
						}
					}
				}
			}
		}
		for _, blk := range function.Blocks {
			if proveNonLoopPhisAndAppends(blk) {
				changed = true
			}
		}
		if !changed {
			break
		}
	}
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
				n := exactRange(arr.Len())
				base = dynamicSliceProofIR{
					Backing:       baseValue.ID,
					Element:       arr.Elem(),
					Low:           exactRange(0),
					Length:        n,
					Capacity:      n,
					CapacityUpper: arr.Len(),
					StartOffset:   exactRange(0),
					BackingEnd:    n,
				}
				ok = true
			}
		}
	}
	if !ok || !base.Length.IsInt64() || !base.Capacity.IsInt64() {
		return dynamicSliceProofIR{}, false
	}
	low, high, maximum := exactRange(0), base.Length, base.Capacity
	if value.Def.Args[1] != NoValue {
		low = rangeOfValueIR(value.Function, value.Def.Args[1], state)
	}
	if value.Def.Args[2] != NoValue {
		high = rangeOfValueIR(value.Function, value.Def.Args[2], state)
	}
	if value.Def.Args[3] != NoValue {
		maximum = rangeOfValueIR(value.Function, value.Def.Args[3], state)
	}
	if !low.IsInt64() || low.IsEmpty() || !high.IsInt64() || high.IsEmpty() || !maximum.IsInt64() || maximum.IsEmpty() || low.Min < 0 || high.Max > base.Length.Min || maximum.Max > base.Capacity.Min || high.Min < low.Max || maximum.Min < high.Max {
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
		remMax := base.CapacityUpper
		if hasLowConst {
			low = exactRange(lowConst)
			remMax = base.CapacityUpper - lowConst
		} else {
			low = mir.IntRange(0, base.CapacityUpper)
		}
		if hasHighConst {
			high = exactRange(highConst)
			if highConst < remMax {
				remMax = highConst
			}
		} else {
			high = mir.IntRange(0, base.CapacityUpper)
		}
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
		start := mir.AddExactRanges(base.StartOffset, low)
		return dynamicSliceProofIR{
			Backing:       base.Backing,
			Element:       element,
			Low:           low,
			Length:        mir.IntRange(0, remMax),
			Capacity:      mir.IntRange(0, remMax),
			CapacityUpper: remMax,
			StartOffset:   start,
			BackingEnd:    base.BackingEnd,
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
	length := mir.SubExactRanges(high, low)
	capacity := mir.SubExactRanges(maximum, low)
	if !length.IsNonNeg() || length.IsEmpty() || !capacity.IsNonNeg() || capacity.IsEmpty() || !capacity.IsInt64() || capacity.Max > base.CapacityUpper {
		return dynamicSliceProofIR{}, false
	}
	start := mir.AddExactRanges(base.StartOffset, low)
	return dynamicSliceProofIR{Backing: base.Backing, Element: element, Low: low, Length: length, Capacity: capacity, CapacityUpper: base.CapacityUpper, StartOffset: start, BackingEnd: base.BackingEnd}, true
}

func proveDereferenceIR(function *FunctionIR, id ValueID, state flowStateIR, sizes types.Sizes, typ types.Type) bool {
	pointer, ok := state.Pointers[id]
	if !ok {
		return false
	}
	switch pointer.Kind {
	case pointerStack:
		if pointer.Allocation == NoValue && !pointer.ExternalStack || !pointer.Offset.IsNonNeg() || pointer.Extent <= 0 || pointer.AllocationExtent <= 0 {
			return false
		}
		return pointer.Offset.MaxPlusLessEqual(pointer.Extent, pointer.AllocationExtent)
	case pointerMapValue:
		return !pointer.Invalidated && (state.NonNil[id] || pointer.Origin != NoValue && state.NonNil[pointer.Origin])
	case pointerKernel:
		return pointer.Kernel != nil && (state.NonNil[id] || pointer.Origin != NoValue && state.NonNil[pointer.Origin])
	case pointerOwnedObject:
		return (state.NonNil[id] || pointer.Origin != NoValue && state.NonNil[pointer.Origin]) && pointer.Offset.IsNonNeg() && pointer.Extent > 0 && pointer.Offset.MaxPlusLessEqual(pointer.Extent, pointer.AllocationExtent)
	case pointerArena:
		return !pointer.Invalidated && (state.NonNil[id] || pointer.Origin != NoValue && state.NonNil[pointer.Origin]) && pointer.Offset.IsNonNeg() && pointer.Extent > 0 && pointer.Offset.MaxPlusLessEqual(pointer.Extent, pointer.AllocationExtent)
	case pointerGlobalData:
		if pointer.Global != nil && sizes != nil && typ != nil && sizes.Sizeof(typ) == 0 {
			return true
		}
		return pointer.Global != nil && pointer.Offset.IsNonNeg() && pointer.Extent > 0 && pointer.Offset.MaxPlusLessEqual(pointer.Extent, pointer.AllocationExtent)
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
	if method != "Alloc" {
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
	pages := max(int64(1), (size+4095)/4096)
	if pages > int64(^uint64(0)>>1)/4096 {
		return pointerFactIR{}, false
	}
	pageExtent := pages * 4096
	if size > pageExtent {
		return pointerFactIR{}, false
	}
	return pointerFactIR{
		Kind: pointerArena, Origin: instruction.ID, AllocationExtent: pageExtent,
		Offset: exactRange(0), Extent: size, Alignment: max(1, int(sizes.Alignof(element))),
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
	return mir.RangeOfValueIR(function, id, state)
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

func deleteFlowRangeIR(s *flowStateIR, id ValueID) {
	cowDelete(&s.Shared, mir.FlowShareRanges, &s.Ranges, id)
}

func deleteFlowOrderIR(s *flowStateIR, o valueOrderIR) {
	cowDelete(&s.Shared, mir.FlowShareOrders, &s.Orders, o)
}

func deleteFlowNonZeroIR(s *flowStateIR, id ValueID) {
	cowDelete(&s.Shared, mir.FlowShareNonZero, &s.NonZero, id)
}

func deleteFlowPointerIR(s *flowStateIR, id ValueID) {
	cowDelete(&s.Shared, mir.FlowSharePointers, &s.Pointers, id)
}

func deleteFlowNonNilIR(s *flowStateIR, id ValueID) {
	cowDelete(&s.Shared, mir.FlowShareNonNil, &s.NonNil, id)
}

func deleteFlowMemoryIR(s *flowStateIR, l memoryLocationIR) {
	cowDelete(&s.Shared, mir.FlowShareMemory, &s.Memory, l)
}

func deleteFlowNonZeroMemoryIR(s *flowStateIR, l memoryLocationIR) {
	cowDelete(&s.Shared, mir.FlowShareNonZeroMemory, &s.NonZeroMemory, l)
}

func deleteFlowInvalidMemoryIR(s *flowStateIR, id ValueID) {
	cowDelete(&s.Shared, mir.FlowShareInvalidMemory, &s.InvalidMemory, id)
}

func setRangeIR(state *flowStateIR, value *ValueIR, valueRange integerRange) {
	if state == nil || value == nil || !valueRange.Valid {
		return
	}
	if !valueRange.IsEmpty() {
		valueRange = clampRange(valueRange, value.Type)
	}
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

func setFlowOrderIR(s *flowStateIR, o valueOrderIR) {
	cowSetBool(&s.Shared, mir.FlowShareOrders, &s.Orders, o)
}

func setFlowNonZeroIR(s *flowStateIR, id ValueID) {
	cowSetBool(&s.Shared, mir.FlowShareNonZero, &s.NonZero, id)
}

func setFlowNonNilIR(s *flowStateIR, id ValueID) {
	cowSetBool(&s.Shared, mir.FlowShareNonNil, &s.NonNil, id)
}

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
		if lv, _, lok := valFromRange(left); lok && left.IsNonNeg() {
			if rv, _, rok := valFromRange(right); rok && right.IsNonNeg() && rv.UMin > 0 {
				return mir.UintRange(lv.UMin/rv.UMax, lv.UMax/rv.UMin)
			}
		}
	case token.AND:
		lv, _, lok := valFromRange(left)
		rv, _, rok := valFromRange(right)
		if lok && rok && left.IsNonNeg() && right.IsNonNeg() {
			if res, err := lv.ALU(asm.And, rv, false); err == nil {
				return clampRange(mir.UintRange(res.UMin, res.UMax), instruction.Type)
			}
		}
		for _, operand := range instruction.Args {
			if c, ok := constantInt64IR(function, operand); ok && c >= 0 {
				return clampRange(mir.UintRange(0, uint64(c)), instruction.Type)
			}
		}
	case token.SHR:
		if !isSigned(instruction.Type) {
			if rv, _, rok := valFromRange(right); rok && right.IsNonNeg() && rv.UMin < 64 {
				shift := uint(rv.UMin)
				if shift == 1 && rv.UMax == 1 {
					if midRange, ok := unsignedMidpointRangeIR(function, instruction, state); ok {
						return midRange
					}
				}
				_, fullMax, _, _, _, ok := scalarBounds(instruction.Type)
				if ok {
					upper := fullMax
					if lv, _, lok := valFromRange(left); lok && left.IsNonNeg() && lv.UMax < upper {
						upper = lv.UMax
					}
					return mir.UintRange(0, upper>>shift)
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
	if !aok || !bok || !aRange.IsNonNeg() || !bRange.IsNonNeg() {
		return integerRange{}, false
	}
	if (av.UMax < bv.UMax || strictLessDominatingIR(fn, aID, bID, shr.Block)) && bv.UMax > 0 && av.UMin <= bv.UMax-1 {
		return mir.UintRange(av.UMin, bv.UMax-1), true
	}
	if (bv.UMax < av.UMax || strictLessDominatingIR(fn, bID, aID, shr.Block)) && av.UMax > 0 && bv.UMin <= av.UMax-1 {
		return mir.UintRange(bv.UMin, av.UMax-1), true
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
				setRangeIR(state, value, exactRange(1))
			} else {
				setRangeIR(state, value, exactRange(0))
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
		merged := mir.IntersectRange(cur, narrowed)
		if merged.Valid && !merged.IsEmpty() {
			setRangeIR(state, src, merged)
		}
	}
	if rightConst && !leftConst {
		newRange, _ := refineIntervals(rangeOfValueIR(function, leftID, *state), right, op)
		lv := function.Value(leftID)
		setRangeIR(state, lv, newRange)
		propagateConvertRange(lv, newRange)
		if isNonZeroRange(newRange) {
			setFlowNonZeroIR(state, leftID)
		}
	} else if !leftConst && !rightConst {
		newLeft, newRight := refineIntervals(left, right, op)
		lv, rv := function.Value(leftID), function.Value(rightID)
		setRangeIR(state, lv, newLeft)
		setRangeIR(state, rv, newRight)
		propagateConvertRange(lv, newLeft)
		propagateConvertRange(rv, newRight)
		if isNonZeroRange(newLeft) {
			setFlowNonZeroIR(state, leftID)
		}
		if isNonZeroRange(newRight) {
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
	return mir.ExactConstRange(value.Const)
}

func joinPointerFactsIR(left, right pointerFactIR, widen bool) (pointerFactIR, bool) {
	if left.Kind != right.Kind || left.Allocation != right.Allocation || left.Global != right.Global || left.ExternalStack != right.ExternalStack || left.MapGlobal != right.MapGlobal || left.Extent != right.Extent || left.Kernel != right.Kernel || !left.Offset.Valid || !right.Offset.Valid {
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
	if function == nil || !indexRange.IsNonNeg() {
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
		if _, info, isROSlice := mir.RodataSliceGlobalForValue(function, base, analysis.Globals); isROSlice {
			length = info.Length
		} else if _, spInfo, isROStructPtrSlice := mir.RodataStructPtrSliceGlobalForValue(function, base, analysis.Globals); isROStructPtrSlice {
			length = int64(len(spInfo.Elems))
		} else if layout, ok := staticSliceLayoutOfIR(function, base, make(map[ValueID]bool)); ok {
			length = layout.Length
		} else if proof, ok := sliceProofForValueIR(base, analysis.ParameterSliceProofsIR, analysis); ok && proof.Length.Valid {
			if lMin, ok := proof.Length.MinInt64(); ok {
				length = lMin
			} else {
				return false
			}
		} else {
			return false
		}
	default:
		return false
	}
	return indexRange.IsInt64() && indexRange.Max < length && sizes != nil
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
		return mir.IntRange(0, arr.Len()-1), true
	case *types.Slice:
		var maxLen int64
		if _, info, ok := mir.RodataSliceGlobalForValue(fn, base, analysis.Globals); ok && info.Length > 0 {
			maxLen = info.Length
		} else if layout, ok := staticSliceLayoutOfIR(fn, base, make(map[ValueID]bool)); ok && layout.Length > 0 {
			maxLen = layout.Length
		} else if proof, ok := sliceProofForValueIR(base, analysis.ParameterSliceProofsIR, analysis); ok &&
			proof.Length.IsInt64() && proof.Length.Max > 0 {
			if isConst && base.Def != nil && base.Def.Operation == IROpMakeSlice {
				return integerRange{}, false
			}
			maxLen = proof.Length.Max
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
			return exactRange(constIdx), true
		}
		return mir.IntRange(0, maxLen-1), true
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
				return exactRange(constIdx), true
			}
			return mir.IntRange(0, maxLen-1), true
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
	if r.IsNonNeg() && r.IsInt64() && r.Max < arrLen {
		return r, true
	}
	if r.IsNonNeg() && arrLen >= 64 {
		return mir.IntRange(0, arrLen-1), true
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
		if lMin, ok := lr.MinInt64(); ok && elemMax < lMin {
			return mir.IntRange(elemMin, elemMax), true
		}
	}
	if isStringType(base.Type) {
		if maxLen, bounded := boundedStringLengthIR(base, analysis, make(map[*ValueIR]bool)); bounded && elemMax < maxLen {
			if dominatingMinLengthAtLeastIR(fn, baseID, access.Block, elemMax+1, state) {
				return mir.IntRange(elemMin, elemMax), true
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
		if rMin, ok := r.MinInt64(); ok && rMin >= want {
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
		if _, info, isROSlice := mir.RodataSliceGlobalForValue(function, base, analysis.Globals); isROSlice {
			length = info.Length
			sliceBound = true
		} else if proof, ok := sliceProofForValueIR(base, analysis.ParameterSliceProofsIR, analysis); ok && proof.Length.IsInt64() && proof.Length.Max >= 0 {
			length = proof.Length.Max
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
						return mir.IntRange(0, length-1), true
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
							return mir.IntRange(initConst, length-1), true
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
							return mir.IntRange(0, length-1), true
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
					return mir.IntRange(iStart, length-1), true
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
							return mir.IntRange(iStart, length-1), true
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
		if rng := rangeOfValueIR(function, id, state); rng.IsNonNeg() {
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
			return exactRange(c), true
		}
		return mir.IntRange(0, length-1), true
	}
	if sliceBound && index.Def.Operation == IROpBinOp && len(index.Def.Args) == 2 {
		if index.Def.Token == token.AND_NOT {
			if mask, ok := constantInt64IR(function, index.Def.Args[1]); ok && mask >= 0 && proveNonNegLessThanLen(index.Def.Args[0]) {
				return mir.IntRange(0, length-1), true
			}
		} else if index.Def.Token == token.AND {
			if mask, ok := constantInt64IR(function, index.Def.Args[1]); ok && mask == -2 && proveNonNegLessThanLen(index.Def.Args[0]) {
				return mir.IntRange(0, length-1), true
			}
		} else if index.Def.Token == token.OR && length%2 == 0 {
			if mask, ok := constantInt64IR(function, index.Def.Args[1]); ok && mask == 1 && proveNonNegLessThanLen(index.Def.Args[0]) {
				return mir.IntRange(0, length-1), true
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
	if analysis == nil || analysis.IrFunction == nil || instruction == nil || id == NoValue {
		return false
	}
	fn := analysis.IrFunction
	state, ok := analysis.StateBeforeIR[instruction]
	if !ok {
		return false
	}
	return mir.EvalValue(fn, id, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if state.NonZero[v.ID] || mir.RodataSliceElementFieldNonZero(fn, v, analysis.Globals, analysis.Sizes) || isNonZeroRange(rangeOfValueIR(fn, v.ID, state)) {
			return true
		}
		if v.Def == nil || !isInteger(v.Type) {
			return false
		}
		switch v.Def.Operation {
		case IROpConvert:
			if len(v.Def.Args) == 1 {
				if src := fn.Value(v.Def.Args[0]); src != nil && isInteger(src.Type) && scalarWidth(v.Type) >= scalarWidth(src.Type) {
					return rec(src.ID)
				}
			}
		case IROpBinOp:
			if len(v.Def.Args) != 2 {
				return false
			}
			if v.Def.Token == token.OR {
				return rec(v.Def.Args[0]) || rec(v.Def.Args[1])
			}
			if v.Def.Token == token.SHR && !isSigned(v.Type) {
				if k, ok := constantInt64IR(fn, v.Def.Args[1]); ok && k >= 0 && int(k) < scalarWidth(v.Type) {
					lhs := fn.Value(v.Def.Args[0])
					for lhs != nil && lhs.Def != nil && lhs.Def.Operation == IROpConvert && len(lhs.Def.Args) == 1 &&
						isInteger(lhs.Type) && scalarWidth(lhs.Type) == scalarWidth(v.Type) {
						lhs = fn.Value(lhs.Def.Args[0])
					}
					if lhs != nil && lhs.Def != nil && lhs.Def.Operation == IROpBinOp && lhs.Def.Token == token.SHL && len(lhs.Def.Args) == 2 {
						return isLeadingZerosShiftIR(fn, lhs.Def.Args[1], lhs.Def.Args[0]) && rec(lhs.Def.Args[0])
					}
				}
			}
		}
		return false
	})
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
	return mir.IntRange(0, maximum-1), true
}

func valueUsesUnboundedStringParameterIR(value *ValueIR, valid, _ map[*ValueIR]bool) bool {
	if value == nil || value.Function == nil {
		return false
	}
	return mir.EvalValue(value.Function, value.ID, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if v.Kind == ValParam && isStringType(v.Type) {
			return !valid[v]
		}
		if v.Def == nil {
			return false
		}
		for _, arg := range v.Def.Args {
			if rec(arg) {
				return true
			}
		}
		return false
	})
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
	if !r.Valid || r.IsEmpty() {
		return isa.Val{}, false, false
	}
	if r.Unsigned {
		return isa.ValRange(r.UMin, r.UMax, math.MinInt64, math.MaxInt64), false, true
	}
	if r.Min >= 0 {
		return isa.ValRange(uint64(r.Min), uint64(r.Max), r.Min, r.Max), false, true
	}
	if r.Max < 0 {
		return isa.ValRange(uint64(r.Min), uint64(r.Max), r.Min, r.Max), true, true
	}
	return isa.ValRange(0, math.MaxUint64, r.Min, r.Max), true, true
}

func rangeFromVal(v isa.Val, signed bool) integerRange {
	if signed {
		return mir.IntRange(v.SMin, v.SMax)
	}
	return mir.UintRange(v.UMin, v.UMax)
}

func isZeroRange(value integerRange) bool {
	return value.IsZero()
}

func isNonZeroRange(value integerRange) bool {
	if !value.Valid || value.IsEmpty() {
		return false
	}
	if value.Unsigned {
		return value.UMin > 0
	}
	return value.Min > 0 || value.Max < 0
}

func nonNegFullRange(typ types.Type) integerRange {
	bounds := fullRange(typ)
	if !bounds.Valid || bounds.Unsigned {
		return bounds
	}
	return mir.IntRange(0, bounds.Max)
}

func refineIntervals(left, right integerRange, operator token.Token) (integerRange, integerRange) {
	lv, ls, lok := valFromRange(left)
	rv, rs, rok := valFromRange(right)
	if lok && rok {
		signed := ls || rs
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
				return mir.EmptyRange(), mir.EmptyRange()
			}
		}
	}
	if !left.Valid || !right.Valid {
		return left, right
	}
	switch operator {
	case token.EQL:
		return mir.IntersectRange(left, right), mir.IntersectRange(right, left)
	case token.LSS:
		newLeft, newRight := left, right
		if rMax, ok := right.MaxInt64(); ok {
			if rMax == math.MinInt64 {
				newLeft = mir.EmptyRange()
			} else {
				newLeft = mir.IntersectRange(left, mir.IntRange(math.MinInt64, rMax-1))
			}
		}
		if lMin, ok := left.MinUint64(); ok {
			if lMin == math.MaxUint64 {
				newRight = mir.EmptyRange()
			} else {
				newRight = mir.IntersectRange(right, mir.UintRange(lMin+1, math.MaxUint64))
			}
		}
		return newLeft, newRight
	case token.LEQ:
		newLeft, newRight := left, right
		if rMax, ok := right.MaxInt64(); ok {
			newLeft = mir.IntersectRange(left, mir.IntRange(math.MinInt64, rMax))
		}
		if lMin, ok := left.MinUint64(); ok {
			newRight = mir.IntersectRange(right, mir.UintRange(lMin, math.MaxUint64))
		}
		return newLeft, newRight
	case token.GTR:
		newRight, newLeft := refineIntervals(right, left, token.LSS)
		return newLeft, newRight
	case token.GEQ:
		newRight, newLeft := refineIntervals(right, left, token.LEQ)
		return newLeft, newRight
	}
	return left, right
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
		return mir.UintRange(0, math.MaxUint64)
	}
	if signed {
		return mir.IntRange(s0, s1)
	}
	return mir.UintRange(u0, u1)
}

func exactRange(value int64) integerRange {
	return mir.ExactIntRange(value)
}

func copyRange(value integerRange) integerRange {
	return value
}

func clampRange(valueRange integerRange, typ types.Type) integerRange {
	bounds := fullRange(typ)
	if !valueRange.Valid || valueRange.IsEmpty() {
		return bounds
	}
	clamped := mir.IntersectRange(valueRange, bounds)
	if !clamped.Valid || clamped.IsEmpty() {
		return bounds
	}
	return clamped
}

func joinRange(left, right integerRange, typ types.Type, widen bool) integerRange {
	if !left.Valid || !right.Valid {
		return fullRange(typ)
	}
	if left.IsEmpty() {
		return right
	}
	if right.IsEmpty() {
		return left
	}
	u0, u1, s0, s1, signed, ok := scalarBounds(typ)
	if ok {
		if signed {
			if left.IsInt64() && right.IsInt64() {
				lo, hi := min(left.Min, right.Min), max(left.Max, right.Max)
				if widen {
					if lo < left.Min {
						lo = s0
					}
					if hi > left.Max {
						hi = s1
					}
				}
				return clampRange(mir.IntRange(lo, hi), typ)
			}
			// One side exceeds MaxInt64; upper bound saturates to s1.
			lo := s0
			if lMin, ok1 := left.MinInt64(); ok1 {
				if rMin, ok2 := right.MinInt64(); ok2 {
					lo = min(lMin, rMin)
					if widen && lo < lMin {
						lo = s0
					}
				}
			}
			return clampRange(mir.IntRange(lo, s1), typ)
		}
		if left.IsNonNeg() && right.IsNonNeg() {
			lMin, _ := left.MinUint64()
			lMax, _ := left.MaxUint64()
			rMin, _ := right.MinUint64()
			rMax, _ := right.MaxUint64()
			lo, hi := min(lMin, rMin), max(lMax, rMax)
			if widen {
				if lo < lMin {
					lo = u0
				}
				if hi > lMax {
					hi = u1
				}
			}
			return clampRange(mir.UintRange(lo, hi), typ)
		}
		// One side is negative; lower bound saturates to u0 (0).
		hi := u1
		if lMax, ok1 := left.MaxUint64(); ok1 {
			if rMax, ok2 := right.MaxUint64(); ok2 {
				hi = max(lMax, rMax)
				if widen && hi > lMax {
					hi = u1
				}
			}
		}
		return clampRange(mir.UintRange(u0, hi), typ)
	}
	return fullRange(typ)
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
					return mir.IntRange(lo, hi)
				}
				return mir.IntRange(s0, s1)
			}
			if !signed && !ls && !rs {
				lo, c1 := bits.Add64(lv.UMin, rv.UMin, 0)
				hi, c2 := bits.Add64(lv.UMax, rv.UMax, 0)
				if c1 == 0 && c2 == 0 && lo >= u0 && hi <= u1 {
					return mir.UintRange(lo, hi)
				}
				return mir.UintRange(u0, u1)
			}
		}
	}
	return fullRange(typ)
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
					return mir.IntRange(lo, hi)
				}
				return mir.IntRange(s0, s1)
			}
			if !signed && !ls && !rs {
				lo, b1 := bits.Sub64(lv.UMin, rv.UMax, 0)
				hi, b2 := bits.Sub64(lv.UMax, rv.UMin, 0)
				if b1 == 0 && b2 == 0 && lo >= u0 && hi <= u1 {
					return mir.UintRange(lo, hi)
				}
				return mir.UintRange(u0, u1)
			}
		}
	}
	return fullRange(typ)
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
					return mir.UintRange(lo, hi)
				}
				return mir.UintRange(u0, u1)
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
						return mir.IntRange(lo, hi)
					}
				}
				return mir.IntRange(s0, s1)
			}
		}
	}
	return fullRange(typ)
}

func convertRange(valueRange integerRange, destination types.Type) integerRange {
	bounds := fullRange(destination)
	if !valueRange.Valid || valueRange.IsEmpty() {
		return bounds
	}
	if valueRange.CmpMin(bounds) >= 0 && valueRange.CmpMax(bounds) <= 0 {
		return valueRange
	}
	return bounds
}

func equalRange(left, right integerRange) bool {
	return left.Equal(right)
}

func rangeString(value integerRange) string {
	return value.String()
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
	zero := exactRange(0)
	return dynamicSliceProofIR{
		Backing: NoValue, Element: slice.Elem(), Low: zero,
		Length: zero, Capacity: zero, CapacityUpper: 0,
		StartOffset: zero, BackingEnd: zero,
	}, true
}

func exactZeroRange(value integerRange) bool {
	return value.IsZero()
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
			if parameter == nil || !mir.SupportedSliceParameterType(parameter.Type) {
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
			if !ok || (!emptyWithoutBacking && (proof.Backing == NoValue || proof.CapacityUpper <= 0)) || !proof.Length.IsNonNeg() || !proof.Length.IsInt64() ||
				!proof.Capacity.IsNonNeg() || !proof.Capacity.IsInt64() || !proof.BackingEnd.IsInt64() {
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
				proof.Capacity.Max > proof.CapacityUpper || proof.Length.Max > proof.Capacity.Min {
				accumulator.valid = false
				continue
			}
			if !emptyWithoutBacking {
				proof.Backing = parameter.ID
			}
			proof.Element = element
			proof.Low = exactRange(0)
			proof.StartOffset = exactRange(0)
			proof.BackingEnd = proof.Capacity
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
					Low:           exactRange(0),
					Length:        exactRange(count),
					Capacity:      exactRange(count),
					CapacityUpper: count,
					StartOffset:   exactRange(0),
					BackingEnd:    exactRange(count),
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
				Trusted: mir.IsBTFStructPointerNamed(param.Reference, "task_struct"),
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
			if !mir.IsPointerType(parameter.Type) && !isKernelInterfaceParam {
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
	return validateSyncMutexFlowIR(function, function.Blocks, resources, path, fset, contract, nil, flow)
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

// ExactRange returns an exact singleton integer range containing value.
func ExactRange(value int64) mir.IntegerRange { return exactRange(value) }

func AddExactRanges(left, right integerRange) integerRange { return mir.AddExactRanges(left, right) }

func AddExactOffset(base integerRange, delta int64) integerRange {
	return mir.AddExactOffset(base, delta)
}

func MultiplyRange(value integerRange, factor int64) integerRange {
	return mir.MultiplyRange(value, factor)
}

func IntersectRange(left, right integerRange) integerRange { return mir.IntersectRange(left, right) }

// IsAddressablePointerKind reports whether kind refers to addressable memory.
func IsAddressablePointerKind(kind pointerKind) bool { return isAddressablePointerKind(kind) }

func SliceProofForValueIR(value *ValueIR, proofs map[*ValueIR]dynamicSliceProofIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	return sliceProofForValueIR(value, proofs, analysis)
}

func FeasibleEdgeIR(function *FunctionIR, from, to *BlockIR) bool {
	return feasibleEdgeIR(function, from, to)
}

func ConstantBoolIR(function *FunctionIR, id ValueID) (bool, bool) {
	return constantBoolIR(function, id)
}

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

// RangeString formats an integerRange for diagnostic output.
func RangeString(value integerRange) string { return rangeString(value) }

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

// PopulateFlowFacts populates dense Values, NonEscaping, BeforePkt, and
// StringCopyElidable tables on plan.Facts when plan.Facts != nil.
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
	populateBeforePktFacts(fn, facts, analysis)
	populateStringCopyElidableFacts(fn, facts, analysis)
}

func populateBeforePktFacts(fn *mir.Func, facts *mir.Facts, analysis *functionAnalysis) {
	if len(fn.Blocks) == 0 || len(facts.BeforePkt) == 0 || analysis == nil || len(analysis.PacketGuardsIR) == 0 {
		return
	}
	blkIdx := make(map[*mir.Block]int, len(fn.Blocks))
	for i, blk := range fn.Blocks {
		blkIdx[blk] = i
	}
	succs := func(i int) []int {
		out := make([]int, 0, len(fn.Blocks[i].Successors))
		for _, s := range fn.Blocks[i].Successors {
			if j, ok := blkIdx[s]; ok {
				out = append(out, j)
			}
		}
		return out
	}
	stepBlock := func(i int, in int32, record bool, emit func(int, int32)) error {
		cur := in
		blk := fn.Blocks[i]
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			if record && inst.Index >= 0 && int(inst.Index) < len(facts.BeforePkt) {
				facts.BeforePkt[inst.Index] = cur
			}
			if inst.Operation == mir.OpCall && inst.Call != nil {
				if d, ok := effectKernelCallForCallIR(inst.Call, analysis.PackagePath); ok && d.Flags&mir.CallInvalidatesPacket != 0 {
					cur = 0
				}
			}
			if g, ok := analysis.PacketGuardsIR[inst]; ok && g.Size > 0 && len(inst.Targets) == 2 && g.Success >= 0 && g.Success < 2 {
				if emit != nil {
					for tIdx, tgt := range inst.Targets {
						if j, ok := blkIdx[tgt]; ok {
							out := cur
							if tIdx == g.Success && int32(g.Size) > out {
								out = int32(g.Size)
							}
							emit(j, out)
						}
					}
				}
				return nil
			}
		}
		if emit != nil {
			for _, succ := range blk.Successors {
				if j, ok := blkIdx[succ]; ok {
					emit(j, cur)
				}
			}
		}
		return nil
	}
	inStates, err := mir.SolveCFG(len(fn.Blocks), succs, 0, int32(0),
		func(dst *int32, src int32, _ uint8) bool {
			if src < *dst {
				*dst = src
				return true
			}
			return false
		},
		func(i int, in int32, emit func(int, int32)) error {
			return stepBlock(i, in, false, emit)
		},
	)
	if err != nil {
		return
	}
	for i := range fn.Blocks {
		_ = stepBlock(i, inStates[i], true, nil)
	}
}

func populateStringCopyElidableFacts(fn *mir.Func, facts *mir.Facts, analysis *functionAnalysis) {
	if len(facts.StringCopyElidable) == 0 {
		return
	}
	mir.RebuildValueUsers(fn)
	for _, blk := range fn.Blocks {
		for convPos, conv := range blk.Instructions {
			if conv == nil || conv.Operation != mir.OpConvert || conv.ID == mir.NoValue ||
				int(conv.ID) >= len(facts.StringCopyElidable) || len(conv.Args) != 1 {
				continue
			}
			if !isStringType(conv.Type) {
				continue
			}
			src := fn.Value(conv.Args[0])
			if src == nil || !isByteSliceType(src.Type) {
				continue
			}
			if analysis != nil && analysis.Globals != nil {
				if _, _, ok := mir.RodataSliceGlobalForValue(fn, src, analysis.Globals); ok {
					facts.StringCopyElidable[conv.ID] = true
					continue
				}
			}
			// Trace src back to its backing root.
			rootID := mir.EvalValue(fn, src.ID, mir.NoValue, func(v *mir.Value, rec func(mir.ValueID) mir.ValueID) mir.ValueID {
				if v.Def != nil {
					switch v.Def.Operation {
					case mir.OpSlice, mir.OpChangeType, mir.OpConvert:
						if len(v.Def.Args) >= 1 {
							if r := rec(v.Def.Args[0]); r != mir.NoValue {
								return r
							}
						}
					}
				}
				return v.ID
			})
			rootVal := fn.Value(rootID)
			localRoot := rootVal != nil && rootVal.Def != nil &&
				(rootVal.Def.Operation == mir.OpAlloc || rootVal.Def.Operation == mir.OpMakeSlice) &&
				int(rootID) < len(facts.NonEscaping) && facts.NonEscaping[rootID]
			aliases := make(map[mir.ValueID]bool)
			if rootID != mir.NoValue {
				queue := []mir.ValueID{rootID}
				aliases[rootID] = true
				for len(queue) > 0 {
					id := queue[0]
					queue = queue[1:]
					v := fn.Value(id)
					if v == nil {
						continue
					}
					for _, u := range v.Users {
						if u == nil || u.ID == mir.NoValue || aliases[u.ID] {
							continue
						}
						switch u.Operation {
						case mir.OpSlice, mir.OpIndexAddr, mir.OpFieldAddr, mir.OpPhi, mir.OpChangeType, mir.OpConvert:
							if !isStringType(u.Type) {
								aliases[u.ID] = true
								queue = append(queue, u.ID)
							}
						case mir.OpCall:
							if u.Call != nil && (u.Call.Builtin == "append" || mir.IsUnsafeSliceDataCall(u.Call)) {
								aliases[u.ID] = true
								queue = append(queue, u.ID)
							}
						}
					}
				}
			}
			// Collect all string values derived from conv.ID and their use sites.
			strVals := map[mir.ValueID]bool{conv.ID: true}
			sQueue := []mir.ValueID{conv.ID}
			useInsts := make(map[*mir.Inst]bool)
			escapesToExit := false
			for len(sQueue) > 0 {
				sid := sQueue[0]
				sQueue = sQueue[1:]
				sv := fn.Value(sid)
				if sv == nil {
					continue
				}
				for _, u := range sv.Users {
					if u == nil {
						continue
					}
					useInsts[u] = true
					switch u.Operation {
					case mir.OpSlice, mir.OpPhi, mir.OpChangeType:
						if u.ID != mir.NoValue && !strVals[u.ID] {
							strVals[u.ID] = true
							sQueue = append(sQueue, u.ID)
						}
					case mir.OpReturn, mir.OpStore:
						escapesToExit = true
					}
				}
			}
			if escapesToExit {
				for _, b := range fn.Blocks {
					for _, ins := range b.Instructions {
						if ins != nil && ins.Operation == mir.OpReturn {
							useInsts[ins] = true
						}
					}
				}
			}
			if len(useInsts) == 0 {
				facts.StringCopyElidable[conv.ID] = true
				continue
			}
			// Forward reachability from instructions strictly after conv.
			fwdBlocks := make(map[*mir.Block]bool)
			bQueue := append([]*mir.Block(nil), blk.Successors...)
			for len(bQueue) > 0 {
				b := bQueue[0]
				bQueue = bQueue[1:]
				if fwdBlocks[b] {
					continue
				}
				fwdBlocks[b] = true
				bQueue = append(bQueue, b.Successors...)
			}
			// Backward reachability from blocks containing any useInst.
			bwdBlocks := make(map[*mir.Block]bool)
			var rQueue []*mir.Block
			useMaxPos := make(map[*mir.Block]int)
			for u := range useInsts {
				if u.Block == nil {
					continue
				}
				for idx, ins := range u.Block.Instructions {
					if ins == u {
						if prev, ok := useMaxPos[u.Block]; !ok || idx > prev {
							useMaxPos[u.Block] = idx
						}
						break
					}
				}
				rQueue = append(rQueue, u.Block.Predecessors...)
			}
			for len(rQueue) > 0 {
				b := rQueue[0]
				rQueue = rQueue[1:]
				if bwdBlocks[b] {
					continue
				}
				bwdBlocks[b] = true
				rQueue = append(rQueue, b.Predecessors...)
			}
			mutates := func(u *mir.Inst) bool {
				if u == nil {
					return false
				}
				switch u.Operation {
				case mir.OpStore:
					return len(u.Args) >= 1 && (!localRoot || aliases[u.Args[0]])
				case mir.OpCall, mir.OpGo, mir.OpDefer:
					if u.Call == nil {
						return !localRoot
					}
					switch u.Call.Builtin {
					case "len", "cap", "min", "max":
						return false
					case "copy", "append":
						return len(u.Call.Args) >= 1 && (!localRoot || aliases[u.Call.Args[0]])
					}
					if !localRoot {
						return true
					}
					for _, a := range u.Call.Args {
						if aliases[a] {
							return true
						}
					}
				}
				return false
			}
			elidable := true
			for _, b := range fn.Blocks {
				if !elidable {
					break
				}
				inFwd := fwdBlocks[b]
				inBwd := bwdBlocks[b]
				maxUse, hasUse := useMaxPos[b]
				for idx, u := range b.Instructions {
					afterConv := inFwd || (b == blk && idx > convPos)
					beforeUse := inBwd || (hasUse && idx < maxUse)
					if afterConv && beforeUse && mutates(u) {
						elidable = false
						break
					}
				}
			}
			facts.StringCopyElidable[conv.ID] = elidable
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
					if !ok || hooks.IsMemoryType == nil || !hooks.IsMemoryType(pointer.Elem()) {
						continue
					}
					// In sleepable programs (no shared per-CPU scratchpads),
					// Go SSA lowers constant-cap make([]byte, 0, 1024) as
					// alloc([1024]byte) + slice(alloc, 0, 0). Shrink such
					// zero-length slice backing arrays to a stack-safe ceiling
					// when cap() is not observed.
					const sleepableStackSliceCap = 104
					const sleepableMaxStackSliceCap = 104
					const sleepableUnusedSliceCap = 1
					if !allowMaps {
						if arr, isArr := types.Unalias(pointer.Elem()).Underlying().(*types.Array); isArr &&
							isByteType(arr.Elem()) && arr.Len() > sleepableUnusedSliceCap &&
							isZeroLenSliceBackingAllocIR(function, allocation) &&
							!sliceAllocationObservesCapIR(function, allocation.ID, arr.Len()) {
							targetCap := int64(sleepableStackSliceCap)
							if !sliceAllocationHasAppendIR(function, allocation.ID) {
								targetCap = sleepableUnusedSliceCap
							} else if est, ok := sliceAllocationMaxLenBoundIR(function, allocation.ID); ok && est > 0 {
								targetCap = min(int64(sleepableMaxStackSliceCap), max(int64(64), (est+15)&^7))
							}
							if arr.Len() > targetCap {
								shrunk := types.NewPointer(types.NewArray(arr.Elem(), targetCap))
								allocation.Type = shrunk
								value.Type = shrunk
								pointer = shrunk
							}
						}
					}
					if !PointerDoesNotEscapeIR(module, function, allocation) {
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
					if len(allocation.Args) < 2 {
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
					// Sleepable programs cannot use shared per-CPU scratchpads.
					// When a byte slice allocation has a large static capacity
					// (e.g. sync.Pool's 1024-byte buffer) and no cap() observer
					// remains after specialization, shrink its capacity to a
					// stack-safe ceiling (160 bytes) so flow analysis can prove
					// bounds directly on the BPF stack.
					const sleepableStackSliceCap = 104
					const sleepableMaxStackSliceCap = 104
					if !allowMaps && elemSize == 1 && capVal > sleepableStackSliceCap && allocation.Args[1] != mir.NoValue {
						if !sliceAllocationObservesCapIR(function, allocation.ID, capVal) {
							targetCap := int64(sleepableStackSliceCap)
							if est, ok := sliceAllocationMaxLenBoundIR(function, allocation.ID); ok && est > 0 {
								targetCap = min(int64(sleepableMaxStackSliceCap), max(int64(64), (est+15)&^7))
							}
							if capVal > targetCap {
								var capType types.Type = types.Typ[types.Int]
								if cv := function.Value(allocation.Args[1]); cv != nil && cv.Type != nil {
									capType = cv.Type
								}
								allocation.Args[1] = function.NewConst(constant.MakeInt64(targetCap), capType)
								capVal = targetCap
							}
						}
					}
					if !PointerDoesNotEscapeIR(module, function, allocation) {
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
		if barrierOff := alignTo(plan.ValueSize+32, 8); barrierOff+8 <= maxScratchpadValueSize {
			plan.BarrierOffset = barrierOff
			plan.ValueSize = barrierOff + 8
		} else if barrierOff := alignTo(plan.ValueSize, 8); barrierOff+8 <= maxScratchpadValueSize {
			plan.BarrierOffset = barrierOff
			plan.ValueSize = barrierOff + 8
		}
	}
	return compilation, nil
}

func sliceAllocationMaxLenBoundIR(fn *mir.Func, rootID mir.ValueID) (int64, bool) {
	if fn == nil || rootID == mir.NoValue {
		return 0, false
	}
	seen := map[mir.ValueID]bool{rootID: true}
	work := []mir.ValueID{rootID}
	var maxLen int64
	found := false
	for len(work) > 0 {
		cur := work[len(work)-1]
		work = work[:len(work)-1]
		v := fn.Value(cur)
		if v == nil {
			continue
		}
		if cur != rootID {
			if n, ok := staticSeqLenUpperBoundIR(fn, cur, make(map[mir.ValueID]bool), 0); ok {
				if !found || n > maxLen {
					maxLen = n
					found = true
				}
			}
		}
		for _, u := range v.Users {
			if u == nil || u.ID == mir.NoValue || seen[u.ID] {
				continue
			}
			switch u.Operation {
			case mir.OpSlice, mir.OpChangeType, mir.OpPhi:
				seen[u.ID] = true
				work = append(work, u.ID)
			case mir.OpCall:
				if u.Call != nil && u.Call.Builtin == "append" && len(u.Call.Args) >= 1 && u.Call.Args[0] == cur {
					seen[u.ID] = true
					work = append(work, u.ID)
				}
			}
		}
	}
	return maxLen, found
}

func sliceAllocationHasAppendIR(fn *mir.Func, rootID mir.ValueID) bool {
	if fn == nil || rootID == mir.NoValue {
		return true
	}
	seen := map[mir.ValueID]bool{rootID: true}
	work := []mir.ValueID{rootID}
	for len(work) > 0 {
		cur := work[len(work)-1]
		work = work[:len(work)-1]
		v := fn.Value(cur)
		if v == nil {
			continue
		}
		for _, u := range v.Users {
			if u == nil {
				continue
			}
			if u.Operation == mir.OpCall && u.Call != nil && u.Call.Builtin == "append" && len(u.Call.Args) >= 1 && u.Call.Args[0] == cur {
				return true
			}
			switch u.Operation {
			case mir.OpSlice, mir.OpChangeType, mir.OpPhi:
				if u.ID != mir.NoValue && !seen[u.ID] {
					seen[u.ID] = true
					work = append(work, u.ID)
				}
			}
		}
	}
	return false
}

func isZeroLenSliceBackingAllocIR(fn *mir.Func, alloc *mir.Inst) bool {
	if fn == nil || alloc == nil || alloc.ID == mir.NoValue {
		return false
	}
	v := fn.Value(alloc.ID)
	if v == nil || len(v.Users) == 0 {
		return false
	}
	for _, u := range v.Users {
		if u == nil || u.Operation != mir.OpSlice || len(u.Args) < 3 || u.Args[0] != alloc.ID {
			return false
		}
		// Require slice(alloc, _, 0) or slice(alloc, 0, 0).
		if u.Args[1] != mir.NoValue {
			if c, ok := mir.ConstantInt64(fn, u.Args[1]); !ok || c != 0 {
				return false
			}
		}
		if c, ok := mir.ConstantInt64(fn, u.Args[2]); !ok || c != 0 {
			return false
		}
	}
	return true
}

func sliceAllocationObservesCapIR(fn *mir.Func, rootID mir.ValueID, origCap int64) bool {
	if fn == nil || rootID == mir.NoValue {
		return true
	}
	seen := map[mir.ValueID]bool{rootID: true}
	work := []mir.ValueID{rootID}
	for len(work) > 0 {
		cur := work[len(work)-1]
		work = work[:len(work)-1]
		v := fn.Value(cur)
		if v == nil {
			continue
		}
		for _, u := range v.Users {
			if u == nil {
				continue
			}
			if u.Operation == mir.OpCall && u.Call != nil && u.Call.Builtin == "cap" {
				// Ignore dead cap() calls or upper-bound checks `cap(b) <= C`
				// where C >= origCap (equally true after shrinking capacity).
				cv := fn.Value(u.ID)
				if cv == nil || len(cv.Users) == 0 {
					continue
				}
				safeCapCheck := true
				for _, cu := range cv.Users {
					if cu == nil || cu.Operation != mir.OpBinOp || len(cu.Args) != 2 {
						safeCapCheck = false
						break
					}
					if cu.Args[0] == u.ID && (cu.Token == token.LEQ || cu.Token == token.LSS) {
						if c, ok := mir.ConstantInt64(fn, cu.Args[1]); ok && c >= origCap {
							continue
						}
					}
					safeCapCheck = false
					break
				}
				if !safeCapCheck {
					return true
				}
				continue
			}
			switch u.Operation {
			case mir.OpSlice, mir.OpChangeType, mir.OpPhi:
				if u.ID != mir.NoValue && !seen[u.ID] {
					seen[u.ID] = true
					work = append(work, u.ID)
				}
			case mir.OpCall:
				if u.Call != nil && u.Call.Builtin == "append" && len(u.Call.Args) >= 1 && u.Call.Args[0] == cur && u.ID != mir.NoValue && !seen[u.ID] {
					seen[u.ID] = true
					work = append(work, u.ID)
				}
			}
		}
	}
	return false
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

type KernelFieldAccess struct {
	Steps          []KernelFieldAccessStep
	Size           asm.Size
	ValidateTarget bool
}

type KernelFieldAccessStep struct {
	Root     btf.Type
	Accessor string
	Offset   int64
	Pointer  bool
}

func planKernelFieldAccessIR(address *InstructionIR, projection *kernelProjection, packagePath string) (KernelFieldAccess, error) {
	if address == nil || address.Block == nil || address.Block.Function == nil || len(address.Args) == 0 {
		return KernelFieldAccess{}, FormatError("kernel field address is missing from module IR")
	}
	base := address.Block.Function.Value(address.Args[0])
	if base == nil {
		return KernelFieldAccess{}, FormatError("kernel field base is missing from module IR")
	}
	return planKernelFieldAccessForType(base.Type, address.FieldIdx, projection, packagePath)
}

func planKernelFieldAccessForType(addressType types.Type, fieldIndex int, projection *kernelProjection, packagePath string) (KernelFieldAccess, error) {
	if projection == nil || !projection.Identifies(addressType, packagePath) {
		return KernelFieldAccess{}, FormatError("kernel field requires the canonical Go projection for the proven BTF root")
	}
	pointer, ok := types.Unalias(addressType).(*types.Pointer)
	if !ok {
		return KernelFieldAccess{}, FormatError("kernel field address has non-pointer type %s", addressType)
	}
	structure, ok := pointer.Elem().Underlying().(*types.Struct)
	if !ok || fieldIndex < 0 || fieldIndex >= structure.NumFields() {
		return KernelFieldAccess{}, FormatError("invalid field in kernel projection")
	}
	field := structure.Field(fieldIndex)
	fieldPath := projection.Fields[field.Name()]
	if fieldPath == "" {
		return KernelFieldAccess{}, FormatError("Go field %s has no btf projection tag in %s", field.Name(), projection.Root.Name)
	}
	steps, member, err := planKernelProjectionFieldSteps(projection.Root, fieldPath)
	if err != nil {
		return KernelFieldAccess{}, WrapError("plan kernel field "+field.Name(), err)
	}
	integer, ok := btf.As[*btf.Int](member.Type)
	wantSize, wantEncoding := 0, btf.Unsigned
	if isBool(field.Type()) {
		wantSize, wantEncoding = 1, btf.Bool
	} else if isInteger(field.Type()) {
		wantSize = scalarWidth(field.Type()) / 8
		if isSigned(field.Type()) {
			wantEncoding = btf.Signed
		}
	}
	if !ok || wantSize == 0 || int(integer.Size) != wantSize || integer.Encoding != wantEncoding || member.BitfieldSize != 0 || member.Offset%8 != 0 {
		return KernelFieldAccess{}, FormatError("kernel field %s.%s does not match its Go integer projection", projection.Root.Name, field.Name())
	}
	size := asmSize(int(integer.Size))
	if size.Sizeof() != int(integer.Size) {
		return KernelFieldAccess{}, FormatError("kernel field %s.%s does not fit a direct BPF scalar load", projection.Root.Name, field.Name())
	}
	return KernelFieldAccess{Steps: steps, Size: size, ValidateTarget: projection.Tagged}, nil
}

func planKernelProjectionFieldSteps(root *btf.Struct, fieldPath string) ([]KernelFieldAccessStep, btf.Member, error) {
	if root == nil || !validKernelBTFPath(fieldPath, false) {
		return nil, btf.Member{}, FormatError("invalid kernel projection field path %q", fieldPath)
	}
	current := btf.Type(root)
	steps := make([]KernelFieldAccessStep, 0, strings.Count(fieldPath, ".")+1)
	parts := strings.Split(fieldPath, ".")
	var leaf btf.Member
	for index, part := range parts {
		route, err := findKernelProjectionMemberRoute(current, part)
		if err != nil {
			return nil, btf.Member{}, err
		}
		indices := make([]int, len(route))
		var offset int64
		for routeIndex, member := range route {
			indices[routeIndex] = member.index
			if member.member.Offset%8 != 0 {
				return nil, btf.Member{}, FormatError("kernel projection field path %q crosses a bitfield", fieldPath)
			}
			offset += int64(member.member.Offset.Bytes())
		}
		if offset > math.MaxInt32 {
			return nil, btf.Member{}, FormatError("kernel projection field path %q exceeds BPF offset range", fieldPath)
		}
		accessorParts := make([]string, 1, len(indices)+1)
		accessorParts[0] = "0"
		for _, memberIndex := range indices {
			accessorParts = append(accessorParts, strconv.Itoa(memberIndex))
		}
		member := route[len(route)-1].member
		pointer := false
		if index < len(parts)-1 {
			if pointee, ok := btf.UnderlyingType(member.Type).(*btf.Pointer); ok {
				member.Type = pointee.Target
				pointer = true
			} else {
				switch btf.UnderlyingType(member.Type).(type) {
				case *btf.Struct, *btf.Union:
				default:
					return nil, btf.Member{}, FormatError("kernel projection path %q traverses non-composite field %q", fieldPath, part)
				}
			}
		}
		steps = append(steps, KernelFieldAccessStep{
			Root: current, Accessor: strings.Join(accessorParts, ":"), Offset: offset, Pointer: pointer,
		})
		if index == len(parts)-1 {
			leaf = route[len(route)-1].member
			break
		}
		current = btf.UnderlyingType(member.Type)
	}
	return steps, leaf, nil
}

type kernelProjectionMemberRef struct {
	index  int
	member btf.Member
}

func findKernelProjectionMemberRoute(typ btf.Type, name string) ([]kernelProjectionMemberRef, error) {
	var members []btf.Member
	switch composite := btf.UnderlyingType(typ).(type) {
	case *btf.Struct:
		members = composite.Members
	case *btf.Union:
		members = composite.Members
	default:
		return nil, FormatError("kernel projection path traverses non-composite type %T", typ)
	}
	for index, member := range members {
		if member.Name == name {
			return []kernelProjectionMemberRef{{index: index, member: member}}, nil
		}
	}
	for index, member := range members {
		if member.Name != "" {
			continue
		}
		nested, err := findKernelProjectionMemberRoute(member.Type, name)
		if err == nil {
			return append([]kernelProjectionMemberRef{{index: index, member: member}}, nested...), nil
		}
	}
	return nil, FormatError("local BTF projection has no field %q", name)
}

func isCommMethodCallIR(call *CallCommonIR, packagePath string) bool {
	path, name, signature := packetCallTargetIR(call)
	if path != packagePath || signature == nil || signature.Recv() == nil {
		return false
	}
	receiver := types.Unalias(signature.Recv().Type())
	if name == "Bytes" {
		return isContextType(receiver, packagePath, "Comm")
	}
	named, ok := receiver.(*types.Named)
	return name == "String" && ok && named.Obj().Name() == "Comm" && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == packagePath
}

func xdpFragmentReadAtCallIR(function *FunctionIR, call *InstructionIR) bool {
	if function == nil || call == nil || call.Operation != IROpCall || call.Call == nil {
		return false
	}
	callee := call.Call.ExternalFunction()
	if callee == nil || !isXDPReadAtExternal(callee, callee.PkgPath) {
		return false
	}
	if call.Call.IsInvoke {
		return call.Call.Method != nil && call.Call.Method.Name() == "ReadAt" && len(call.Call.Args) == 2
	}
	return len(call.Call.Args) == 3
}

func isUnsafeFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	if function == nil {
		return false
	}
	return function.PkgPath == "unsafe" || (function.PkgPath == "internal/abi" && function.Name == "NoEscape")
}

func isUnsafeNoEscapeFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	return function != nil && function.PkgPath == "internal/abi" && function.Name == "NoEscape"
}

func isUnsafeStringFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	return function != nil && function.PkgPath == "unsafe" && function.Name == "String"
}

func isUnsafeStringCallIR(call *CallCommonIR) bool {
	if call == nil || len(call.Args) != 2 {
		return false
	}
	return call.Builtin == "String" || isUnsafeStringFunctionIR(call.StaticExt)
}

func allUsersAreUnsafeStringIR(call *InstructionIR) bool {
	if call == nil || call.Block == nil || call.Block.Function == nil {
		return false
	}
	val := call.Block.Function.Value(call.ID)
	if val == nil || len(val.Users) == 0 {
		return false
	}
	for _, user := range val.Users {
		if user == nil || user.Operation != IROpCall || !isUnsafeStringCallIR(user.Call) || user.Call.Args[0] != call.ID {
			return false
		}
	}
	return true
}

func isUnsafeSliceDataFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	if !isUnsafeFunctionIR(function) || function.Name != "SliceData" {
		return false
	}
	signature, ok := unsafeOriginSignatureIR(function)
	if !ok || signature.Recv() != nil || signature.TypeParams().Len() != 1 ||
		signature.Params().Len() != 1 || signature.Results().Len() != 1 {
		return false
	}
	element := signature.TypeParams().At(0)
	slice, ok := types.Unalias(signature.Params().At(0).Type()).Underlying().(*types.Slice)
	if !ok || !types.Identical(types.Unalias(slice.Elem()), element) {
		return false
	}
	pointer, ok := types.Unalias(signature.Results().At(0).Type()).Underlying().(*types.Pointer)
	return ok && types.Identical(types.Unalias(pointer.Elem()), element)
}

func isUnsafeSliceFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	if !isUnsafeFunctionIR(function) || function.Name != "Slice" {
		return false
	}
	signature, ok := unsafeOriginSignatureIR(function)
	if !ok || signature.Recv() != nil || signature.TypeParams().Len() != 1 ||
		signature.Params().Len() != 2 || signature.Results().Len() != 1 {
		return false
	}
	element := signature.TypeParams().At(0)
	pointer, ok := types.Unalias(signature.Params().At(0).Type()).Underlying().(*types.Pointer)
	if !ok || !types.Identical(types.Unalias(pointer.Elem()), element) || !isInteger(signature.Params().At(1).Type()) {
		return false
	}
	slice, ok := types.Unalias(signature.Results().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(slice.Elem()), element)
}

func unsafeOriginFunctionIR(function *ExternalFunc) *ExternalFunc {
	if function != nil && function.Origin != nil {
		return function.Origin
	}
	return function
}

func unsafeOriginSignatureIR(function *ExternalFunc) (*types.Signature, bool) {
	if function == nil {
		return nil, false
	}
	if function.Object != nil {
		signature, ok := function.Object.Type().(*types.Signature)
		if ok {
			return signature, true
		}
	}
	return function.Signature, function.Signature != nil
}

func isUnsafeStringDataFunctionIR(function *ExternalFunc) bool {
	function = unsafeOriginFunctionIR(function)
	return function != nil && function.PkgPath == "unsafe" && function.Name == "StringData"
}

func isUnsafeStringDataCallIR(call *CallCommonIR) bool {
	if call == nil || len(call.Args) != 1 {
		return false
	}
	return call.Builtin == "StringData" || isUnsafeStringDataFunctionIR(call.StaticExt)
}

func isUnsafeSizeAlignOffsetCallIR(call *CallCommonIR) (string, bool) {
	if call == nil {
		return "", false
	}
	if call.Builtin == "Sizeof" || call.Builtin == "Alignof" || call.Builtin == "Offsetof" {
		return call.Builtin, true
	}
	if fn := unsafeOriginFunctionIR(call.StaticExt); fn != nil && fn.PkgPath == "unsafe" &&
		(fn.Name == "Sizeof" || fn.Name == "Alignof" || fn.Name == "Offsetof") {
		return fn.Name, true
	}
	return "", false
}

func evalUnsafeSizeAlignOffsetIR(call *InstructionIR, sizes types.Sizes) (int64, bool) {
	if call == nil || call.Call == nil || sizes == nil || call.Block == nil || call.Block.Function == nil || len(call.Call.Args) != 1 {
		return 0, false
	}
	name, ok := isUnsafeSizeAlignOffsetCallIR(call.Call)
	if !ok {
		return 0, false
	}
	arg := call.Block.Function.Value(call.Call.Args[0])
	if arg == nil || arg.Type == nil {
		return 0, false
	}
	switch name {
	case "Sizeof":
		return typeSizeof(arg.Type, sizes), true
	case "Alignof":
		return sizes.Alignof(arg.Type), true
	case "Offsetof":
		if arg.Def != nil && arg.Def.Operation == IROpFieldAddr && len(arg.Def.Args) == 1 {
			base := call.Block.Function.Value(arg.Def.Args[0])
			if base != nil {
				if ptr, ok := types.Unalias(base.Type).Underlying().(*types.Pointer); ok {
					if st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct); ok &&
						arg.Def.FieldIdx >= 0 && arg.Def.FieldIdx < st.NumFields() {
						return structOffsets(st, sizes)[arg.Def.FieldIdx], true
					}
				}
			}
		}
		return 0, false
	default:
		return 0, false
	}
}

func validateUnsafeAddCallIR(call *InstructionIR, analysis *functionAnalysis) (int64, error) {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil || !mir.IsUnsafeBuiltinCall(call.Call, "Add") || len(call.Call.Args) != 2 {
		return 0, FormatError("unsafe.Add requires (unsafe.Pointer, integer) unsafe.Pointer operands")
	}
	base, deltaValue := call.Block.Function.Value(call.Call.Args[0]), call.Block.Function.Value(call.Call.Args[1])
	if base == nil || deltaValue == nil || !isUnsafePointerType(base.Type) || !isUnsafePointerType(call.Type) {
		return 0, FormatError("unsafe.Add requires (unsafe.Pointer, integer) unsafe.Pointer operands")
	}
	if !isInteger(deltaValue.Type) {
		return 0, FormatError("unsafe.Add offset must have integer type")
	}
	if analysis == nil {
		return 0, FormatError("unsafe.Add pointer has no local provenance proof")
	}
	state, ok := analysis.StateBeforeIR[call]
	if !ok {
		return 0, FormatError("unsafe.Add pointer has no flow state at the call")
	}
	delta, constant := constantInt64IR(call.Block.Function, deltaValue.ID)
	prov := provenanceForValueIR(base, call, analysis)
	if prov.Region == regionUnknown || prov.Region == regionNull {
		return 0, FormatError("unsafe.Add result must remain within a live local allocation with fixed pointer provenance")
	}
	if constant {
		if prov.Region != regionPacket {
			if prov.MinOff+delta < 0 || prov.MaxOff+delta > prov.MaxExtent {
				return 0, FormatError("unsafe.Add result must remain within a live local allocation with fixed pointer provenance")
			}
		}
		if fact, proven := unsafeAddPointerFactIR(call, analysis); proven {
			rememberPointerFactAfterIR(call, call.ID, fact, analysis)
		}
		return delta, nil
	}
	deltaRange := rangeOfValueIR(call.Block.Function, deltaValue.ID, state)
	if !deltaRange.IsInt64() {
		return 0, FormatError("unsafe.Add offset must be a representable integer constant or proven bounded offset")
	}
	if prov.Region != regionPacket {
		if prov.MinOff+deltaRange.Min < 0 || prov.MaxOff+deltaRange.Max > prov.MaxExtent {
			return 0, FormatError("unsafe.Add offset must be a representable integer constant or proven bounded offset")
		}
	}
	if fact, proven := unsafeAddPointerFactIR(call, analysis); proven {
		rememberPointerFactAfterIR(call, call.ID, fact, analysis)
	}
	return 0, nil
}

func unsafeAddPointerFactIR(call *InstructionIR, analysis *functionAnalysis) (pointerFactIR, bool) {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil ||
		!mir.IsUnsafeBuiltinCall(call.Call, "Add") || len(call.Call.Args) != 2 || analysis == nil {
		return pointerFactIR{}, false
	}
	function := call.Block.Function
	baseValue, deltaValue := function.Value(call.Call.Args[0]), function.Value(call.Call.Args[1])
	if baseValue == nil || deltaValue == nil || !isUnsafePointerType(baseValue.Type) || !isUnsafePointerType(call.Type) || !isInteger(deltaValue.Type) {
		return pointerFactIR{}, false
	}
	state, hasState := analysis.StateBeforeIR[call]
	if !hasState {
		return pointerFactIR{}, false
	}
	deltaRange := rangeOfValueIR(function, deltaValue.ID, state)
	if !deltaRange.IsInt64() {
		return pointerFactIR{}, false
	}
	pointer, ok := localStackPointerFactIR(baseValue, call, analysis, make(map[ValueID]bool))
	if !ok {
		pointer, ok = analysis.PointerAtIR(baseValue, call)
	}
	if !ok || !isAddressablePointerKind(pointer.Kind) || pointer.AllocationExtent <= 0 ||
		!pointer.Offset.Valid {
		return pointerFactIR{}, false
	}
	newOff := mir.AddExactRanges(pointer.Offset, deltaRange)
	if !newOff.IsNonNeg() || !newOff.IsInt64() || newOff.Max > pointer.AllocationExtent {
		return pointerFactIR{}, false
	}
	pointer.Offset = newOff
	pointer.Extent = pointer.AllocationExtent - newOff.Min
	if d, ok := deltaRange.ExactInt64(); ok {
		if d < 0 {
			d = -d
		}
		pointer.Alignment = gcd(pointer.Alignment, int(d))
	} else {
		pointer.Alignment = 1
	}
	return pointer, true
}

func validateUnsafeSliceCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil || !mir.IsUnsafeSliceCall(call.Call) || len(call.Call.Args) != 2 {
		return FormatError("unsafe.Slice requires a pointer and a length")
	}
	function := call.Block.Function
	pointerValue, lengthValue := function.Value(call.Call.Args[0]), function.Value(call.Call.Args[1])
	if pointerValue == nil || lengthValue == nil {
		return FormatError("unsafe.Slice operands are missing from module IR")
	}
	pointerType, ok := types.Unalias(pointerValue.Type).Underlying().(*types.Pointer)
	if !ok {
		return FormatError("unsafe.Slice first argument is not a typed pointer")
	}
	sliceType, ok := types.Unalias(call.Type).Underlying().(*types.Slice)
	if !ok || !types.Identical(types.Unalias(sliceType.Elem()), types.Unalias(pointerType.Elem())) {
		return FormatError("unsafe.Slice result element type does not match its pointer")
	}
	if analysis == nil {
		return FormatError("unsafe.Slice pointer has no local provenance proof")
	}
	if length, ok := constantInt64IR(function, lengthValue.ID); ok && length < 0 {
		return FormatError("unsafe.Slice length must be non-negative")
	}
	proof, pointerFact, ok := unsafeSliceProofIR(call, analysis)
	if !ok {
		if _, constant := constantInt64IR(function, call.Call.Args[1]); !constant {
			return FormatError("unsafe.Slice length must be a representable integer constant or proven bounded length")
		}
		return FormatError("unsafe.Slice requires a live local pointer and a length within its allocation")
	}
	analysis.DynamicSliceBoundsIR[call] = proof
	if isAddressablePointerKind(pointerFact.Kind) {
		rememberPointerFactAfterIR(call, call.ID, pointerFact, analysis)
	}
	if result := function.Value(call.ID); result != nil {
		refreshSliceIndexProofsIR(result, proof, analysis)
	}
	return nil
}

func unsafeSliceProofIR(call *InstructionIR, analysis *functionAnalysis) (dynamicSliceProofIR, pointerFactIR, bool) {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil || analysis == nil ||
		!mir.IsUnsafeSliceCall(call.Call) || len(call.Call.Args) != 2 {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	function := call.Block.Function
	pointerValue, lengthValue := function.Value(call.Call.Args[0]), function.Value(call.Call.Args[1])
	if pointerValue == nil || lengthValue == nil {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	pointerType, ok := types.Unalias(pointerValue.Type).Underlying().(*types.Pointer)
	if !ok {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	sliceType, ok := types.Unalias(call.Type).Underlying().(*types.Slice)
	if !ok || !types.Identical(types.Unalias(sliceType.Elem()), types.Unalias(pointerType.Elem())) {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	stride := analysis.Sizes.Sizeof(sliceType.Elem())
	if stride <= 0 {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	var lengthRange integerRange
	if length, ok := constantInt64IR(function, lengthValue.ID); ok {
		if length < 0 || length > maxScratchpadValueSize/stride {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
		lengthRange = exactRange(length)
	} else if state, hasState := analysis.StateBeforeIR[call]; hasState {
		r := rangeOfValueIR(function, lengthValue.ID, state)
		if !r.IsNonNeg() || !r.IsInt64() || r.Max > maxScratchpadValueSize/stride {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
		lengthRange = r
	} else {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	maxLen := lengthRange.Max
	proof := dynamicSliceProofIR{
		Backing: pointerValue.ID, Element: sliceType.Elem(),
		Low: exactRange(0), Length: lengthRange, Capacity: lengthRange,
		CapacityUpper: maxLen, StartOffset: exactRange(0), BackingEnd: lengthRange,
	}
	if pointerValue.IsNil() {
		return proof, pointerFactIR{}, maxLen == 0
	}
	prov := provenanceForValueIR(pointerValue, call, analysis)
	if prov.Region == regionUnknown || prov.Region == regionNull {
		return dynamicSliceProofIR{}, pointerFactIR{}, false
	}
	byteLength := maxLen * stride
	if prov.Region != regionPacket {
		if prov.MinOff < 0 || prov.MaxOff+byteLength > prov.MaxExtent {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
	}
	pointer, ok := localStackPointerFactIR(pointerValue, call, analysis, make(map[ValueID]bool))
	if !ok {
		pointer, ok = analysis.PointerAtIR(pointerValue, call)
	}
	if ok && isAddressablePointerKind(pointer.Kind) {
		if maxLen > 0 && pointer.Alignment > 0 && pointer.Alignment < int(analysis.Sizes.Alignof(sliceType.Elem())) {
			return dynamicSliceProofIR{}, pointerFactIR{}, false
		}
		pointer.Extent = byteLength
		pointer.ReadOnly = pointer.ReadOnly || prov.ReadOnly
		pointer.Alignment = gcd(pointer.Alignment, int(analysis.Sizes.Alignof(sliceType.Elem())))
		return proof, pointer, true
	}
	// Rodata / StringData / Packet provenance without a stack pointerFactIR:
	if prov.Region == regionRodata || prov.Region == regionPacket || prov.ReadOnly {
		kind := pointerGlobalData
		if prov.Region == regionStack || prov.Region == regionScratch {
			kind = pointerStack
		}
		fact := pointerFactIR{
			Kind:             kind,
			Origin:           pointerValue.ID,
			Offset:           mir.IntRange(prov.MinOff, prov.MaxOff),
			Extent:           byteLength,
			AllocationExtent: prov.MaxExtent,
			Alignment:        int(analysis.Sizes.Alignof(sliceType.Elem())),
			ReadOnly:         prov.ReadOnly,
		}
		return proof, fact, true
	}
	return dynamicSliceProofIR{}, pointerFactIR{}, false
}

func validateUnsafeSliceDataCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil || !mir.IsUnsafeSliceDataCall(call.Call) {
		return FormatError("unsafe.SliceData has no supported generic declaration")
	}
	if len(call.Call.Args) != 1 {
		return FormatError("unsafe.SliceData has %d arguments; want 1", len(call.Call.Args))
	}
	function := call.Block.Function
	source := function.Value(call.Call.Args[0])
	if source == nil {
		return FormatError("unsafe.SliceData argument is missing from module IR")
	}
	slice, ok := types.Unalias(source.Type).Underlying().(*types.Slice)
	if !ok {
		return FormatError("unsafe.SliceData argument is not a slice")
	}
	pointer, ok := types.Unalias(call.Type).Underlying().(*types.Pointer)
	if !ok || !types.Identical(types.Unalias(pointer.Elem()), types.Unalias(slice.Elem())) {
		return FormatError("unsafe.SliceData result does not point to the slice element type")
	}
	if source.IsNil() {
		return nil
	}
	if analysis == nil {
		return FormatError("unsafe.SliceData slice has no local backing proof")
	}
	if _, stateOK := analysis.StateBeforeIR[call]; !stateOK {
		return FormatError("unsafe.SliceData slice has no flow state at the call")
	}
	if allUsersAreUnsafeStringIR(call) && isByteSliceType(source.Type) {
		if _, bounded := boundedByteSliceLengthIR(source, analysis, make(map[*ValueIR]bool)); bounded && byteSliceBackingIsProven(source, analysis) {
			if ptr, ok := analysis.PointerAtIR(source, call); ok {
				rememberPointerFactAfterIR(call, call.ID, ptr, analysis)
			}
			return nil
		}
	}
	proof, ok := dynamicSliceProofForValueIR(source, analysis)
	if !ok || !proof.Capacity.Valid || (!proof.Capacity.Unsigned && proof.Capacity.Min <= 0) || (proof.Capacity.Unsigned && proof.Capacity.UMin == 0) || proof.CapacityUpper <= 0 {
		return FormatError("unsafe.SliceData requires a proven positive slice capacity")
	}
	elementSize := analysis.Sizes.Sizeof(slice.Elem())
	if elementSize <= 0 || elementSize > maxStackBytes {
		return FormatError("unsafe.SliceData element has no supported positive size")
	}
	pointerFact, ok := localStackPointerFactIR(source, call, analysis, make(map[ValueID]bool))
	if !ok || !isAddressablePointerKind(pointerFact.Kind) ||
		!pointerFact.Offset.IsNonNeg() ||
		pointerFact.Extent < elementSize || pointerFact.AllocationExtent <= 0 ||
		!pointerFact.Offset.MaxPlusLessEqual(elementSize, pointerFact.AllocationExtent) {
		if prov := provenanceForValueIR(source, call, analysis); mir.CanReadProvenance(prov, elementSize) {
			fact := pointerFactIR{
				Kind:             pointerGlobalData,
				Origin:           source.ID,
				Offset:           mir.IntRange(prov.MinOff, prov.MaxOff),
				Extent:           prov.MaxExtent - prov.MinOff,
				AllocationExtent: prov.MaxExtent,
				Alignment:        int(analysis.Sizes.Alignof(slice.Elem())),
				ReadOnly:         prov.ReadOnly,
			}
			rememberPointerFactAfterIR(call, call.ID, fact, analysis)
			return nil
		}
		return FormatError("unsafe.SliceData requires a live local backing pointer with a one-element bounds proof")
	}
	rememberPointerFactAfterIR(call, call.ID, pointerFact, analysis)
	return nil
}

func validateUnsafeStringDataCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Block == nil || call.Block.Function == nil || call.Call == nil || !isUnsafeStringDataCallIR(call.Call) {
		return FormatError("unsafe.StringData has no supported declaration")
	}
	if len(call.Call.Args) != 1 {
		return FormatError("unsafe.StringData has %d arguments; want 1", len(call.Call.Args))
	}
	fn := call.Block.Function
	src := fn.Value(call.Call.Args[0])
	if src == nil || !isStringType(src.Type) {
		return FormatError("unsafe.StringData argument must be string")
	}
	maxLen, bounded := boundedStringLengthIR(src, analysis, make(map[*ValueIR]bool))
	if !bounded || maxLen < 0 {
		return FormatError("unsafe.StringData requires a bounded string")
	}
	if analysis != nil {
		fact := pointerFactIR{
			Kind:             pointerGlobalData,
			Origin:           src.ID,
			Offset:           exactRange(0),
			Extent:           maxLen,
			AllocationExtent: maxLen,
			Alignment:        1,
			ReadOnly:         true,
		}
		rememberPointerFactAfterIR(call, call.ID, fact, analysis)
	}
	return nil
}

func validateUnsafeStringCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Block == nil || call.Block.Function == nil || !isUnsafeStringCallIR(call.Call) {
		return FormatError("unsafe.String has no supported declaration")
	}
	if !isStringType(call.Type) {
		return FormatError("unsafe.String result must be string")
	}
	fn := call.Block.Function
	ptr := fn.Value(call.Call.Args[0])
	length := fn.Value(call.Call.Args[1])
	if ptr == nil || length == nil || !isInteger(length.Type) {
		return FormatError("unsafe.String has invalid operands")
	}
	if ptr.Def != nil && ptr.Def.Operation == IROpCall && ptr.Def.Call != nil && mir.IsUnsafeSliceDataCall(ptr.Def.Call) && len(ptr.Def.Call.Args) == 1 {
		src := fn.Value(ptr.Def.Call.Args[0])
		if src == nil || !isByteSliceType(src.Type) {
			return FormatError("unsafe.String requires a []byte slice backing")
		}
		if _, bounded := boundedByteSliceLengthIR(src, analysis, make(map[*ValueIR]bool)); !bounded || !byteSliceBackingIsProven(src, analysis) {
			return FormatError("unsafe.String requires a proven, bounded slice backing")
		}
		return nil
	}
	prov := provenanceForValueIR(ptr, call, analysis)
	if prov.Region == regionUnknown || prov.Region == regionNull {
		return FormatError("unsafe.String requires a pointer with proven memory backing")
	}
	if state, ok := analysis.StateBeforeIR[call]; ok {
		lenRange := rangeOfValueIR(fn, length.ID, state)
		if !lenRange.IsNonNeg() || !lenRange.IsInt64() {
			return FormatError("unsafe.String requires a non-negative bounded length")
		}
		if prov.Region != regionPacket && prov.MaxOff+lenRange.Max > prov.MaxExtent {
			return FormatError("unsafe.String length exceeds pointer backing extent")
		}
	}
	return nil
}

// PacketPlanIR is the canonical packet proof result. Its value and guard
// identities belong to ModuleIR.
type PacketPlanIR struct {
	Views  map[ValueID]PacketView
	Guards map[*InstructionIR]PacketGuard
}

func (plan PacketPlanIR) ViewIR(id ValueID) (PacketView, bool) {
	view, ok := plan.Views[id]
	return view, ok
}

func (plan PacketPlanIR) CoversIR(view PacketView, at *InstructionIR, size int64) bool {
	return packetViewCoversIR(view, at, size, plan.Guards)
}

func packetGuardForFunctionIR(branch *InstructionIR, function *FunctionIR, packets map[ValueID]PacketView) (PacketGuard, bool) {
	if branch == nil || function == nil || branch.Operation != IROpIf || len(branch.Args) != 1 {
		return PacketGuard{}, false
	}
	condition := function.Value(branch.Args[0])
	if condition == nil || condition.Def == nil || condition.Def.Operation != IROpBinOp || len(condition.Def.Args) != 2 {
		return PacketGuard{}, false
	}
	comparison := condition.Def
	left, right, operator := comparison.Args[0], comparison.Args[1], comparison.Token
	if value := function.Value(left); value != nil && value.IsConst() {
		left, right, operator = right, left, reverseComparison(operator)
	}
	length := function.Value(left)
	if length == nil || length.Def == nil || length.Def.Operation != IROpCall || length.Def.Call == nil ||
		length.Def.Call.Builtin != "len" || len(length.Def.Call.Args) != 1 {
		return PacketGuard{}, false
	}
	view, ok := packets[length.Def.Call.Args[0]]
	n, constant := constantInt64IR(function, right)
	if !ok || view.End >= 0 || !constant || n < 0 || n > 65535 {
		return PacketGuard{}, false
	}
	guard := PacketGuard{Root: view.Root, Size: view.Start + n}
	switch operator {
	case token.GEQ:
	case token.GTR:
		guard.Size++
	case token.LSS:
		guard.Success = 1
	case token.LEQ:
		guard.Size++
		guard.Success = 1
	default:
		return PacketGuard{}, false
	}
	return guard, guard.Size <= 65535
}

func packetLengthIsTotalForContext(kind ebpf.ProgramType) bool {
	switch kind {
	case ebpf.SocketFilter, ebpf.SkSKB, ebpf.SkReuseport, ebpf.SkMsg:
		return true
	default:
		return false
	}
}

func analysisHasDirectPacketAccessIR(a *functionAnalysis) bool {
	if a == nil || a.IrFunction == nil {
		return false
	}
	for _, block := range a.IrFunction.Blocks {
		for _, inst := range block.Instructions {
			switch inst.Operation {
			case IROpIndexAddr, IROpUnOp, IROpStore:
				if len(inst.Args) != 0 {
					if _, ok := analysisPacketViewForIR(a, inst.Args[0]); ok {
						return true
					}
				}
			case IROpCall:
				if inst.Call == nil {
					continue
				}
				if inst.Call.Builtin == "copy" && len(inst.Call.Args) == 2 {
					if _, ok := analysisPacketViewForIR(a, inst.Call.Args[0]); ok {
						return true
					}
					if _, ok := analysisPacketViewForIR(a, inst.Call.Args[1]); ok {
						return true
					}
				}
				if _, ok := resolveBinaryEndianOperationIR(inst.Call.ExternalFunction()); ok && len(inst.Call.Args) > 1 {
					if _, isPkt := analysisPacketViewForIR(a, inst.Call.Args[1]); isPkt {
						return true
					}
				}
				if inst.Call.StaticCallee != nil {
					for i, argID := range inst.Call.Args {
						if i < len(inst.Call.StaticCallee.Params) {
							param := inst.Call.StaticCallee.Value(inst.Call.StaticCallee.Params[i])
							if param != nil && a.PacketArgumentsIR[param] {
								if _, isPkt := analysisPacketViewForIR(a, argID); isPkt {
									return true
								}
							}
						}
					}
				}
			}
		}
	}
	return false
}

func analysisPacketProofsIR(a *functionAnalysis, function *FunctionIR) PacketPlanIR {
	if a == nil || function == nil {
		return PacketPlanIR{Views: make(map[ValueID]PacketView), Guards: make(map[*InstructionIR]PacketGuard)}
	}
	plan := PacketPlanIR{Views: make(map[ValueID]PacketView), Guards: make(map[*InstructionIR]PacketGuard)}
	for id, view := range a.PacketsIR {
		plan.Views[id] = view
	}
	for branch, guard := range a.PacketGuardsIR {
		plan.Guards[branch] = guard
	}
	return plan
}

// packetInvalidationsIR walks forward from each resize until a fresh execution
// of the same Bytes instruction. This includes loop backedges and both sides
// of an error check on the resize helper.
func packetInvalidationsIR(root *InstructionIR, resizes []*InstructionIR) map[*InstructionIR]bool {
	stale := make(map[*InstructionIR]bool)
	var walk func(*BlockIR, int)
	walk = func(block *BlockIR, start int) {
		if block == nil {
			return
		}
		for _, instruction := range block.Instructions[start:] {
			if instruction == root || stale[instruction] {
				return
			}
			stale[instruction] = true
		}
		for _, next := range block.Successors {
			walk(next, 0)
		}
	}
	for _, resize := range resizes {
		if resize == nil || resize.Block == nil {
			continue
		}
		for index, instruction := range resize.Block.Instructions {
			if instruction == resize {
				walk(resize.Block, index+1)
				break
			}
		}
	}
	return stale
}

func packetViewCoversIR(view PacketView, at *InstructionIR, size int64, guards map[*InstructionIR]PacketGuard) bool {
	if size < 0 || size > 65535 || at == nil || at.Block == nil {
		return false
	}
	if view.End >= 0 {
		return size <= view.End-view.Start
	}
	if view.TailTrim > 0 {
		size += view.TailTrim
	}
	if size == 0 {
		return true
	}
	for branch, guard := range guards {
		if guard.Root != view.Root || guard.Size < view.Start+size || len(branch.Targets) != 2 {
			continue
		}
		success := branch.Targets[guard.Success]
		if success != nil && len(success.Predecessors) == 1 && success.Dominates(at.Block) {
			return true
		}
	}
	return false
}

func packetCallTargetIR(call *CallCommonIR) (packagePath, name string, signature *types.Signature) {
	if call == nil {
		return "", "", nil
	}
	if call.StaticCallee != nil {
		return call.StaticCallee.PkgPath, call.StaticCallee.Name, call.StaticCallee.Signature
	}
	if call.StaticExt != nil {
		return call.StaticExt.PkgPath, call.StaticExt.Name, call.StaticExt.Signature
	}
	return "", "", nil
}

func packetDataCallIR(call *CallCommonIR, path string) bool {
	packagePath, name, signature := packetCallTargetIR(call)
	if packagePath != path || signature == nil || signature.Recv() == nil {
		return false
	}
	if name == "MetadataBytes" {
		return isContextType(signature.Recv().Type(), path, "TC")
	}
	if name != "Bytes" {
		return false
	}
	return mir.PacketRegion(signature.Recv().Type(), path) != RegionUnknown
}

func effectKernelCallForCallIR(call *CallCommonIR, path string) (mir.KernelCallSpec, bool) {
	packagePath, name, signature := packetCallTargetIR(call)
	if packagePath != path || signature == nil || signature.Recv() == nil {
		return mir.KernelCallSpec{}, false
	}
	receiver := types.Unalias(signature.Recv().Type())
	if pointer, ok := receiver.(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	named, ok := receiver.(*types.Named)
	if !ok || named.Obj() == nil {
		return mir.KernelCallSpec{}, false
	}
	return lookupKernelCallSpecByGoName(named.Obj().Name(), name)
}

func unwrapEmbeddedContextArgIR(function *FunctionIR, value *ValueIR, packagePath string) *ValueIR {
	_ = packagePath
	for function != nil && value != nil {
		if value.Def == nil || value.Def.Operation != IROpFieldAddr || len(value.Def.Args) == 0 {
			return value
		}
		value = function.Value(value.Def.Args[0])
	}
	return value
}

// planPacketsIR is the compatibility adapter used by analysis owners that
// still keep packet state on functionAnalysis. New IR owners can call
// planPacketProofsIR directly and retain the returned IR keyed proof plan.
func analysisPlanPacketsIR(a *functionAnalysis, function *FunctionIR, contract Contract, entry bool, fset *token.FileSet) error {
	if function == nil {
		return FormatError("packet planning requires a translated function")
	}
	localPackets := analysisPacketProofsIR(a, function).Views
	packetArguments := make(map[ValueID]bool, len(a.PacketArgumentsIR))
	for parameter := range a.PacketArgumentsIR {
		if parameter != nil {
			packetArguments[parameter.ID] = true
		}
	}
	plan, err := planPacketProofsIR(a, function, localPackets, packetArguments, a.PackagePath, contract, entry, fset)
	if err != nil {
		return err
	}
	a.PacketsIR = make(map[ValueID]PacketView, len(plan.Views))
	for id, view := range plan.Views {
		a.PacketsIR[id] = PacketView{Root: view.Root, Region: view.Region, Start: view.Start, End: view.End, TailTrim: view.TailTrim}
	}
	a.PacketGuardsIR = make(map[*InstructionIR]PacketGuard, len(plan.Guards))
	for branch, guard := range plan.Guards {
		a.PacketGuardsIR[branch] = PacketGuard{Root: guard.Root, Size: guard.Size, Success: guard.Success}
	}
	return nil
}

// planPacketProofsIR is the canonical packet planning API. Inputs and the
// returned views are keyed by translated function-local ValueID; guards use
// translated InstructionIR identities.
func planPacketProofsIR(analysis *functionAnalysis, function *FunctionIR, localPackets map[ValueID]PacketView, packetArguments map[ValueID]bool, packagePath string, contract Contract, entry bool, fset *token.FileSet) (PacketPlanIR, error) {
	views := make(map[ValueID]PacketView, len(localPackets))
	for id, view := range localPackets {
		views[id] = view
	}
	plan := PacketPlanIR{Views: views, Guards: make(map[*InstructionIR]PacketGuard)}
	localPackets = plan.Views
	var resizes []*InstructionIR
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpStore && len(instruction.Args) == 2 &&
				entry && contract.ContextClass == contextXDP &&
				IsXDPDataFieldAddrIR(function, instruction.Args[0], packagePath) {
				resizes = append(resizes, instruction)
				continue
			}
			if instruction.Operation == IROpUnOp && instruction.Token == token.MUL && len(instruction.Args) == 1 &&
				entry && contract.ContextClass == contextXDP &&
				IsXDPDataFieldAddrIR(function, instruction.Args[0], packagePath) {
				value := function.Value(instruction.ID)
				if value != nil {
					localPackets[value.ID] = PacketView{Root: value.ID, Region: regionPacketRW, End: -1}
				}
				continue
			}
			if instruction.Operation != IROpCall || instruction.Call == nil {
				continue
			}
			if descriptor, registered := effectKernelCallForCallIR(instruction.Call, packagePath); registered && descriptor.Flags&mir.CallInvalidatesPacket != 0 {
				resizes = append(resizes, instruction)
			}
			if !packetDataCallIR(instruction.Call, packagePath) {
				continue
			}
			call := instruction.Call
			if !entry || len(function.Params) != 1 || len(call.Args) == 0 {
				return PacketPlanIR{}, semanticError(fset, instruction.Position, rejectProof, "Bytes requires the original packet context")
			}
			argument := function.Value(call.Args[0])
			receiver := unwrapEmbeddedContextArgIR(function, argument, packagePath)
			if receiver == nil || receiver.ID != function.Params[0] {
				return PacketPlanIR{}, semanticError(fset, instruction.Position, rejectProof, "Bytes requires the original packet context")
			}
			if contract.ContextClass != contextXDP && contract.ContextClass != contextSKB && contract.ContextClass != contextFlowDissector &&
				contract.ContextClass != contextNetfilter && contract.ContextClass != contextReusePort && contract.ContextClass != contextSkMsg &&
				contract.Kind != ebpf.CGroupSockopt {
				return PacketPlanIR{}, semanticError(fset, instruction.Position, rejectTarget, "linear packet data is unavailable on this hook")
			}
			value := function.Value(instruction.ID)
			if value == nil {
				return PacketPlanIR{}, semanticError(fset, instruction.Position, rejectProof, "packet view has no source value identity")
			}
			view := PacketView{Root: value.ID, Region: mir.PacketRegion(argument.Type, packagePath), End: -1}
			localPackets[value.ID] = view
		}
	}
	if len(localPackets) == 0 {
		return plan, nil
	}
	stale := make(map[ValueID]map[*InstructionIR]bool)
	for _, view := range localPackets {
		if root := function.Value(view.Root); root != nil && root.Def != nil &&
			(root.Def.Operation == IROpCall || root.Def.Operation == IROpUnOp) {
			stale[view.Root] = packetInvalidationsIR(root.Def, resizes)
		}
	}
	// Canonicalize separate ctx.Data loads within the same resize epoch so a
	// length guard on one ctx.Data read covers subsequent ctx.Data reads until
	// the next packet resize.
	var dataRoots []*InstructionIR
	for _, block := range function.DomPreorder() {
		for _, instruction := range block.Instructions {
			view, ok := localPackets[instruction.ID]
			if !ok || view.Root != instruction.ID || instruction.Operation != IROpUnOp {
				continue
			}
			for _, prev := range dataRoots {
				if prev.Block.Dominates(block) && !stale[prev.ID][instruction] {
					view.Root = prev.ID
					localPackets[instruction.ID] = view
					break
				}
			}
			if localPackets[instruction.ID].Root == instruction.ID {
				dataRoots = append(dataRoots, instruction)
			}
		}
	}
	for _, block := range function.DomPreorder() {
		for _, instruction := range block.Instructions {
			reject := func(message string) error {
				return semanticError(fset, instruction.Position, rejectProof, message)
			}
			if instruction.Operation == IROpIf && !packetLengthIsTotalForContext(contract.Kind) {
				if guard, ok := packetGuardForFunctionIR(instruction, function, localPackets); ok {
					if stale[guard.Root][instruction] {
						return PacketPlanIR{}, reject("stale packet length after resize")
					}
					plan.Guards[instruction] = guard
				}
			}
			for _, operandID := range instruction.Args {
				if operandID == NoValue {
					continue
				}
				view, ok := localPackets[operandID]
				if !ok {
					continue
				}
				if stale[view.Root][instruction] {
					return PacketPlanIR{}, reject("stale packet view after resize; call Bytes again")
				}
				value := function.Value(operandID)
				if contract.Kind == ebpf.SocketFilter {
					if instruction.Operation == IROpCall && instruction.Call != nil && instruction.Call.Builtin == "len" &&
						len(instruction.Call.Args) == 1 && instruction.Call.Args[0] == operandID && isByteSliceType(value.Type) {
						continue
					}
					return PacketPlanIR{}, semanticError(fset, instruction.Position, rejectTarget,
						"SocketFilter supports packet length checks but not packet byte access")
				}
				switch instruction.Operation {
				case IROpSlice:
					low := int64(0)
					if len(instruction.Args) > 1 && instruction.Args[1] != NoValue {
						low, ok = constantInt64IR(function, instruction.Args[1])
					}
					if !ok || len(instruction.Args) > 3 && instruction.Args[3] != NoValue || !plan.CoversIR(view, instruction, low) {
						return PacketPlanIR{}, reject("packet slice requires proven constant bounds")
					}
					if len(instruction.Args) > 2 && instruction.Args[2] != NoValue {
						high, known := constantInt64IR(function, instruction.Args[2])
						if known {
							if high < low || !plan.CoversIR(view, instruction, high) {
								return PacketPlanIR{}, reject("packet slice exceeds proven packet bounds")
							}
							view.End = view.Start + high
							view.TailTrim = 0
						} else if trim, okTrim := packetLenRelativeSubIR(function, instruction.Args[2], instruction.Args[0], localPackets); okTrim && view.End < 0 {
							if trim < 0 || !plan.CoversIR(view, instruction, low+trim) {
								return PacketPlanIR{}, reject("packet slice exceeds proven packet bounds")
							}
							view.TailTrim += trim
						} else {
							return PacketPlanIR{}, reject("packet slice exceeds proven packet bounds")
						}
					}
					view.Start += low
					if result := function.Value(instruction.ID); result != nil {
						localPackets[result.ID] = view
					}
				case IROpIndexAddr:
					if len(instruction.Args) < 2 {
						return PacketPlanIR{}, reject("packet index exceeds proven packet bounds")
					}
					index, known := constantInt64IR(function, instruction.Args[1])
					if !known || index < 0 || index >= 65535 || !plan.CoversIR(view, instruction, index+1) {
						return PacketPlanIR{}, reject("packet index exceeds proven packet bounds")
					}
					view.Start += index
					view.End = view.Start + 1
					if result := function.Value(instruction.ID); result != nil {
						localPackets[result.ID] = view
					}
				case IROpUnOp:
					if instruction.Token != token.MUL || !isByteType(instruction.Type) {
						return PacketPlanIR{}, reject("unsupported packet reference")
					}
				case IROpStore:
					if len(instruction.Args) == 2 && IsXDPDataFieldAddrIR(function, instruction.Args[0], packagePath) && operandID == instruction.Args[1] {
						if view.Region != regionPacketRW {
							return PacketPlanIR{}, reject("cannot mutate a read-only packet")
						}
						baseView := PacketView{Root: view.Root, Region: view.Region, End: -1}
						const ethHLen = 14
						if view.End >= 0 {
							if view.Start < 0 || view.End-view.Start < ethHLen || !plan.CoversIR(baseView, instruction, view.End) {
								return PacketPlanIR{}, reject("ctx.Data resize requires proven packet bounds leaving at least 14 bytes")
							}
						} else {
							if view.Start < 0 || view.TailTrim < 0 || !plan.CoversIR(baseView, instruction, view.Start+view.TailTrim+ethHLen) {
								return PacketPlanIR{}, reject("ctx.Data resize requires proven packet bounds leaving at least 14 bytes")
							}
						}
						continue
					}
					if len(instruction.Args) < 2 || instruction.Args[0] != operandID {
						return PacketPlanIR{}, reject("packet view cannot escape into storage")
					}
					stored := function.Value(instruction.Args[1])
					if stored == nil || !isByteType(stored.Type) {
						return PacketPlanIR{}, reject("packet view cannot escape into storage")
					}
					if view.Region == regionPacketRO {
						return PacketPlanIR{}, reject("cannot mutate a read-only packet")
					}
				case IROpDefer:
					call := instruction.Call
					if call == nil {
						return PacketPlanIR{}, reject("deferred packet write requires a proven byte range")
					}
					operation, supported := resolveBinaryEndianOperationIR(call.ExternalFunction())
					if !supported || !operation.write || len(call.Args) != 3 || call.Args[1] != operandID || !plan.CoversIR(view, instruction, int64(operation.width)) {
						return PacketPlanIR{}, reject("deferred packet write requires a proven byte range")
					}
					if view.Region != regionPacketRW {
						return PacketPlanIR{}, reject("cannot mutate a read-only packet")
					}
					if len(resizes) != 0 {
						return PacketPlanIR{}, reject("deferred packet write may use a stale packet after resize")
					}
				case IROpCall:
					call := instruction.Call
					if call == nil {
						return PacketPlanIR{}, reject("packet view cannot grow or escape through this call")
					}
					if call.Builtin == "len" && len(call.Args) == 1 && call.Args[0] == operandID && isByteSliceType(value.Type) {
						continue
					}
					if call.Builtin == "clear" && len(call.Args) == 1 && call.Args[0] == operandID && isByteSliceType(value.Type) {
						if view.Region != regionPacketRW {
							return PacketPlanIR{}, reject("cannot mutate a read-only packet")
						}
						continue
					}
					if call.Builtin == "copy" && len(call.Args) == 2 && isByteSliceType(value.Type) {
						dstID, srcID := call.Args[0], call.Args[1]
						dstView, dstIsPkt := localPackets[dstID]
						_, srcIsPkt := localPackets[srcID]
						if dstIsPkt && srcIsPkt {
							if dstView.Region != regionPacketRW {
								return PacketPlanIR{}, reject("cannot mutate a read-only packet")
							}
							continue
						}
						if operandID == dstID && view.Region != regionPacketRW {
							return PacketPlanIR{}, reject("cannot mutate a read-only packet")
						}
						otherID := srcID
						if operandID == srcID {
							otherID = dstID
						}
						other := function.Value(otherID)
						if other == nil || !isByteSliceType(other.Type) || analysis == nil {
							return PacketPlanIR{}, reject("packet view cannot grow or escape through this call")
						}
						otherLayout, ok := copySliceLayoutOfIR(other, analysis, analysis.Sizes)
						if !ok || !isByteType(otherLayout.Element) || otherLayout.DynamicStart || !otherLayout.Length.IsExact() {
							return PacketPlanIR{}, reject("packet view cannot grow or escape through this call")
						}
						need := otherLayout.Length.Min
						if view.End >= 0 {
							if pktLen := view.End - view.Start; pktLen < need {
								need = pktLen
							}
						}
						if need < 0 || !plan.CoversIR(view, instruction, need) {
							return PacketPlanIR{}, reject("built-in copy exceeds proven packet bounds")
						}
						continue
					}
					operation, binaryOperation := resolveBinaryEndianOperationIR(call.ExternalFunction())
					if binaryOperation && len(call.Args) > 1 && call.Args[1] == operandID {
						if operation.write && view.Region == regionPacketRO {
							return PacketPlanIR{}, reject("cannot mutate a read-only packet")
						}
						if !plan.CoversIR(view, instruction, int64(operation.width)) {
							return PacketPlanIR{}, reject("binary operation exceeds proven packet bounds")
						}
						continue
					}
					if call.StaticCallee != nil {
						allowed := false
						for index, argument := range call.Args {
							if argument != operandID || index >= len(call.StaticCallee.Params) {
								continue
							}
							parameter := call.StaticCallee.Value(call.StaticCallee.Params[index])
							if packetArguments[parameter.ID] {
								allowed = true
							}
						}
						if allowed {
							continue
						}
					}
					return PacketPlanIR{}, reject("packet view cannot grow or escape through this call")
				default:
					return PacketPlanIR{}, reject("packet view cannot escape or merge with another value")
				}
			}
		}
	}
	plan.Views = localPackets
	return plan, nil
}

func analysisPacketViewForIR(a *functionAnalysis, id ValueID) (PacketView, bool) {
	if a == nil || a.IrFunction == nil {
		return PacketView{}, false
	}
	return analysisPacketProofsIR(a, a.IrFunction).ViewIR(id)
}

func analysisPacketGuardForInstructionIR(a *functionAnalysis, branch *InstructionIR) (PacketGuard, bool) {
	if a == nil || a.IrFunction == nil || branch == nil {
		return PacketGuard{}, false
	}
	return packetGuardForFunctionIR(branch, a.IrFunction, analysisPacketProofsIR(a, a.IrFunction).Views)
}

func analysisPacketInstructionIR(a *functionAnalysis, instruction *InstructionIR) bool {
	if instruction == nil {
		return false
	}
	switch instruction.Operation {
	case IROpIf:
		_, ok := analysisPacketGuardForInstructionIR(a, instruction)
		return ok
	case IROpStore:
		if len(instruction.Args) != 0 {
			_, ok := analysisPacketViewForIR(a, instruction.Args[0])
			return ok
		}
	case IROpUnOp:
		if len(instruction.Args) != 0 {
			_, ok := analysisPacketViewForIR(a, instruction.Args[0])
			return ok
		}
	case IROpCall:
		if _, ok := analysisPacketViewForIR(a, instruction.ID); ok {
			return true
		}
		if instruction.Call != nil && instruction.Call.Builtin == "len" && len(instruction.Call.Args) == 1 {
			_, ok := analysisPacketViewForIR(a, instruction.Call.Args[0])
			return ok
		}
	}
	_, ok := analysisPacketViewForIR(a, instruction.ID)
	return ok
}

func analysisFusedPacketCheckIR(a *functionAnalysis, id ValueID) bool {
	if a == nil || a.IrFunction == nil {
		return false
	}
	value := a.IrFunction.Value(id)
	if value == nil || value.Def == nil || value.Def.Operation != IROpCall || value.Def.Call == nil ||
		value.Def.Call.Builtin != "len" || len(value.Def.Call.Args) != 1 || len(value.Users) != 1 {
		return false
	}
	if _, packetView := analysisPacketViewForIR(a, value.Def.Call.Args[0]); !packetView {
		return false
	}
	branch := value.Users[0]
	if branch.Operation != IROpIf {
		return false
	}
	_, ok := analysisPacketGuardForInstructionIR(a, branch)
	return ok
}

type PacketParameterPlanIR struct {
	Parameter *ValueIR
	Arguments []*ValueIR
	Region    RegionKind
}

func specializePacketParametersIR(functions []*FunctionIR, analyses map[*FunctionIR]*functionAnalysis, path string) ([]PacketParameterPlanIR, error) {
	modes := make(map[*ValueIR]RegionKind)
	args := make(map[*ValueIR][]*ValueIR)
	for _, function := range functions {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				call := instruction.Call
				if packetDataCallIR(call, path) {
					if instructionValue := function.Value(instruction.ID); instructionValue != nil && len(call.Args) != 0 {
						argument := function.Value(call.Args[0])
						if argument != nil {
							modes[instructionValue] = mir.PacketRegion(argument.Type, path)
						}
					}
					continue
				}
				callee := call.StaticCallee
				if callee == nil || analyses[callee] == nil {
					continue
				}
				for index, parameterID := range callee.Params {
					if index >= len(call.Args) {
						continue
					}
					parameter, argument := callee.Value(parameterID), function.Value(call.Args[index])
					if parameter != nil && argument != nil && isByteSliceType(parameter.Type) {
						args[parameter] = append(args[parameter], argument)
					}
				}
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, function := range functions {
			if function == nil {
				continue
			}
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if instruction.Operation != IROpSlice || len(instruction.Args) == 0 {
						continue
					}
					dst := function.Value(instruction.ID)
					base := function.Value(instruction.Args[0])
					if dst == nil || base == nil || !isByteSliceType(dst.Type) {
						continue
					}
					if _, ok := modes[dst]; ok {
						continue
					}
					if mode, ok := modes[base]; ok {
						modes[dst] = mode
						changed = true
					}
				}
			}
		}
		for param, values := range args {
			if _, ok := modes[param]; ok {
				continue
			}
			for _, v := range values {
				if mode, ok := modes[v]; ok {
					modes[param] = mode
					changed = true
					break
				}
			}
		}
	}
	var plans []PacketParameterPlanIR
	for param, values := range args {
		mode, ok := modes[param]
		if !ok {
			continue
		}
		for _, value := range values {
			if valueMode, ok := modes[value]; !ok || valueMode != mode {
				if param.Function != nil {
					return nil, goMapSemanticErrorIR(param.Function, param.Pos, rejectProof, "packet parameter requires a common packet region at every call")
				}
				return nil, FormatError("packet parameter requires a common packet region at every call")
			}
		}
		if param.Function == nil || analyses[param.Function] == nil {
			continue
		}
		plans = append(plans, PacketParameterPlanIR{Parameter: param, Arguments: values, Region: mode})
	}
	for _, plan := range plans {
		callee := analyses[plan.Parameter.Function]
		if callee == nil {
			continue
		}
		if callee.PacketsIR == nil {
			callee.PacketsIR = make(map[ValueID]PacketView)
		}
		callee.PacketsIR[plan.Parameter.ID] = PacketView{
			Root: plan.Parameter.ID, Region: plan.Region, End: -1,
		}
		for _, argument := range plan.Arguments {
			if argument == nil || argument.Function == nil {
				continue
			}
			caller := analyses[argument.Function]
			if caller == nil {
				continue
			}
			if caller.PacketArgumentsIR == nil {
				caller.PacketArgumentsIR = make(map[*ValueIR]bool)
			}
			caller.PacketArgumentsIR[plan.Parameter] = true
		}
	}
	return plans, nil
}

func PlanKernelFieldAccessIR(address *InstructionIR, projection *kernelProjection, packagePath string) (KernelFieldAccess, error) {
	return planKernelFieldAccessIR(address, projection, packagePath)
}

func IsCommMethodCallIR(call *CallCommonIR, packagePath string) bool {
	return isCommMethodCallIR(call, packagePath)
}

func XDPFragmentReadAtCallIR(function *FunctionIR, call *InstructionIR) bool {
	return xdpFragmentReadAtCallIR(function, call)
}

func IsUnsafeFunctionIR(function *ExternalFunc) bool { return isUnsafeFunctionIR(function) }

func IsUnsafeNoEscapeFunctionIR(function *ExternalFunc) bool {
	return isUnsafeNoEscapeFunctionIR(function)
}

func IsUnsafeSliceFunctionIR(function *ExternalFunc) bool { return isUnsafeSliceFunctionIR(function) }

func IsUnsafeSliceDataFunctionIR(function *ExternalFunc) bool {
	return isUnsafeSliceDataFunctionIR(function)
}

func IsUnsafeStringFunctionIR(function *ExternalFunc) bool { return isUnsafeStringFunctionIR(function) }

func IsUnsafeStringDataFunctionIR(function *ExternalFunc) bool {
	return isUnsafeStringDataFunctionIR(function)
}

// IsUnsafeStringCallIR reports whether call invokes unsafe.String.
func IsUnsafeStringCallIR(call *CallCommonIR) bool { return isUnsafeStringCallIR(call) }

func IsUnsafeStringDataCallIR(call *CallCommonIR) bool { return isUnsafeStringDataCallIR(call) }

func AllUsersAreUnsafeStringIR(call *InstructionIR) bool {
	return allUsersAreUnsafeStringIR(call)
}

func IsUnsafeSizeAlignOffsetCallIR(call *CallCommonIR) (string, bool) {
	return isUnsafeSizeAlignOffsetCallIR(call)
}

func EvalUnsafeSizeAlignOffsetIR(call *InstructionIR, sizes types.Sizes) (int64, bool) {
	return evalUnsafeSizeAlignOffsetIR(call, sizes)
}

func IsUnsafePointerType(typ types.Type) bool { return isUnsafePointerType(typ) }

func ValidateUnsafeAddCallIR(call *InstructionIR, analysis *functionAnalysis) (int64, error) {
	return validateUnsafeAddCallIR(call, analysis)
}

func UnsafeAddPointerFactIR(call *InstructionIR, analysis *functionAnalysis) (pointerFactIR, bool) {
	return unsafeAddPointerFactIR(call, analysis)
}

func ValidateUnsafeSliceCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return validateUnsafeSliceCallIR(call, analysis)
}

func UnsafeSliceProofIR(call *InstructionIR, analysis *functionAnalysis) (dynamicSliceProofIR, pointerFactIR, bool) {
	return unsafeSliceProofIR(call, analysis)
}

func ValidateUnsafeSliceDataCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return validateUnsafeSliceDataCallIR(call, analysis)
}

func ValidateUnsafeStringDataCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return validateUnsafeStringDataCallIR(call, analysis)
}

func ValidateUnsafeStringCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return validateUnsafeStringCallIR(call, analysis)
}

func PacketGuardForFunctionIR(branch *InstructionIR, function *FunctionIR, packets map[ValueID]PacketView) (PacketGuard, bool) {
	return packetGuardForFunctionIR(branch, function, packets)
}

func PacketLengthIsTotalForContext(kind ebpf.ProgramType) bool {
	return packetLengthIsTotalForContext(kind)
}

func AnalysisHasDirectPacketAccessIR(a *functionAnalysis) bool {
	return analysisHasDirectPacketAccessIR(a)
}

func AnalysisPacketProofsIR(a *functionAnalysis, function *FunctionIR) PacketPlanIR {
	return analysisPacketProofsIR(a, function)
}

func PacketDataCallIR(call *CallCommonIR, path string) bool {
	return packetDataCallIR(call, path)
}

func UnwrapEmbeddedContextArgIR(function *FunctionIR, value *ValueIR, packagePath string) *ValueIR {
	return unwrapEmbeddedContextArgIR(function, value, packagePath)
}

func AnalysisPlanPacketsIR(a *functionAnalysis, function *FunctionIR, contract Contract, entry bool, fset *token.FileSet) error {
	return analysisPlanPacketsIR(a, function, contract, entry, fset)
}

func AnalysisPacketViewForIR(a *functionAnalysis, id ValueID) (PacketView, bool) {
	return analysisPacketViewForIR(a, id)
}

func AnalysisPacketGuardForInstructionIR(a *functionAnalysis, branch *InstructionIR) (PacketGuard, bool) {
	return analysisPacketGuardForInstructionIR(a, branch)
}

func AnalysisPacketInstructionIR(a *functionAnalysis, instruction *InstructionIR) bool {
	return analysisPacketInstructionIR(a, instruction)
}

func AnalysisFusedPacketCheckIR(a *functionAnalysis, id ValueID) bool {
	return analysisFusedPacketCheckIR(a, id)
}

func SpecializePacketParametersIR(functions []*FunctionIR, analyses map[*FunctionIR]*functionAnalysis, path string) ([]PacketParameterPlanIR, error) {
	return specializePacketParametersIR(functions, analyses, path)
}

func planPacketsIR(analysis *functionAnalysis, function *FunctionIR, contract Contract, isEntry bool, fset *token.FileSet) error {
	return analysisPlanPacketsIR(analysis, function, contract, isEntry, fset)
}

func packetViewForIR(analysis *functionAnalysis, id ValueID) (PacketView, bool) {
	return analysisPacketViewForIR(analysis, id)
}

func packetInstructionIR(analysis *functionAnalysis, instruction *InstructionIR) bool {
	return analysisPacketInstructionIR(analysis, instruction)
}

func sliceFeedsStringConversionIR(value *ValueIR) bool {
	if value == nil || value.Function == nil {
		return false
	}
	for _, user := range value.Users {
		if user != nil && user.Operation == IROpConvert && len(user.Args) == 1 && user.Args[0] == value.ID && isStringType(user.Type) {
			return true
		}
	}
	return false
}

type int64BoolResult struct {
	val int64
	ok  bool
}

type dynamicSliceProofResult struct {
	proof dynamicSliceProofIR
	ok    bool
}

type staticSliceLayoutResult struct {
	layout StaticSliceLayout
	ok     bool
}

func staticSliceLayoutOfIR(function *FunctionIR, value *ValueIR, _ map[ValueID]bool) (StaticSliceLayout, bool) {
	if function == nil || value == nil {
		return StaticSliceLayout{}, false
	}
	r := evalStaticSliceLayoutIR(function, value.ID)
	return r.layout, r.ok
}

func evalStaticSliceLayoutIR(function *FunctionIR, root ValueID) staticSliceLayoutResult {
	return mir.EvalValue(function, root, staticSliceLayoutResult{}, func(v *ValueIR, rec func(ValueID) staticSliceLayoutResult) staticSliceLayoutResult {
		return evalStaticSliceLayoutStepIR(function, v, rec)
	})
}

func evalStaticSliceLayoutStepIR(function *FunctionIR, v *ValueIR, rec func(ValueID) staticSliceLayoutResult) staticSliceLayoutResult {
	if v == nil || v.Def == nil {
		return staticSliceLayoutResult{}
	}
	switch v.Def.Operation {
	case IROpAlloc:
		pointer, ok := types.Unalias(v.Type).Underlying().(*types.Pointer)
		if !ok {
			return staticSliceLayoutResult{}
		}
		array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array)
		if !ok || !isMemoryType(array.Elem()) {
			return staticSliceLayoutResult{}
		}
		return staticSliceLayoutResult{StaticSliceLayout{Backing: v.ID, Element: array.Elem(), Length: array.Len(), Capacity: array.Len()}, true}
	case IROpMakeSlice:
		if len(v.Def.Args) < 2 {
			return staticSliceLayoutResult{}
		}
		slice, ok := types.Unalias(v.Type).Underlying().(*types.Slice)
		if !ok || !isMemoryType(slice.Elem()) {
			return staticSliceLayoutResult{}
		}
		length, lok := constantInt64ValueIR(function.Value(v.Def.Args[0]))
		capacity, cok := constantInt64ValueIR(function.Value(v.Def.Args[1]))
		if !lok || !cok || length < 0 || capacity < length {
			return staticSliceLayoutResult{}
		}
		return staticSliceLayoutResult{StaticSliceLayout{Backing: v.ID, Element: slice.Elem(), Length: length, Capacity: capacity}, true}
	case IROpSlice:
		if len(v.Def.Args) < 4 {
			return staticSliceLayoutResult{}
		}
		br := rec(v.Def.Args[0])
		if !br.ok {
			return staticSliceLayoutResult{}
		}
		layout := br.layout
		sliceType, ok := types.Unalias(v.Type).Underlying().(*types.Slice)
		if !ok || !types.Identical(types.Unalias(sliceType.Elem()), types.Unalias(layout.Element)) {
			return staticSliceLayoutResult{}
		}
		low, high, maximum := int64(0), layout.Length, layout.Capacity
		var cok bool
		if v.Def.Args[1] != NoValue {
			if low, cok = constantInt64IR(function, v.Def.Args[1]); !cok {
				return staticSliceLayoutResult{}
			}
		}
		if v.Def.Args[2] != NoValue {
			if high, cok = constantInt64IR(function, v.Def.Args[2]); !cok {
				return staticSliceLayoutResult{}
			}
		}
		if v.Def.Args[3] != NoValue {
			if maximum, cok = constantInt64IR(function, v.Def.Args[3]); !cok {
				return staticSliceLayoutResult{}
			}
		}
		if low < 0 || low > high || high > maximum || maximum > layout.Capacity {
			return staticSliceLayoutResult{}
		}
		layout.Offset += low
		layout.Length = high - low
		layout.Capacity = maximum - low
		return staticSliceLayoutResult{layout, true}
	case IROpCall:
		if v.Def.Call != nil && v.Def.Call.Builtin == "append" {
			if appended, ok := staticAppendLayoutWithRecIR(function, v.Def, rec); ok {
				return staticSliceLayoutResult{appended.Result, true}
			}
		}
	case IROpConvert:
		if len(v.Def.Args) == 1 {
			source := function.Value(v.Def.Args[0])
			if source == nil || !isStringType(source.Type) {
				return staticSliceLayoutResult{}
			}
			sliceType, ok := types.Unalias(v.Type).Underlying().(*types.Slice)
			if !ok || !isByteType(sliceType.Elem()) {
				return staticSliceLayoutResult{}
			}
			if length, ok := exactStringLength(source); ok {
				return staticSliceLayoutResult{StaticSliceLayout{Backing: v.ID, Element: sliceType.Elem(), Length: length, Capacity: length}, true}
			}
		}
	}
	return staticSliceLayoutResult{}
}

func ensureDynamicSliceBoundsIR(instruction *InstructionIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	if instruction == nil || analysis == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return dynamicSliceProofIR{}, false
	}
	if proof, ok := analysis.DynamicSliceBoundsIR[instruction]; ok {
		return proof, true
	}
	return dynamicSliceProofForValueSeenIR(instruction.Block.Function.Value(instruction.ID), analysis, nil)
}

func ensureDynamicSliceBoundsWithRecIR(instruction *InstructionIR, analysis *functionAnalysis, rec func(ValueID) dynamicSliceProofResult) (dynamicSliceProofIR, bool) {
	if instruction == nil || analysis == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return dynamicSliceProofIR{}, false
	}
	if proof, ok := analysis.DynamicSliceBoundsIR[instruction]; ok {
		return proof, true
	}
	if instruction.Operation != IROpSlice {
		return dynamicSliceProofIR{}, false
	}
	function := instruction.Block.Function
	state, ok := analysis.StateBeforeIR[instruction]
	if !ok || len(instruction.Args) < 4 {
		return dynamicSliceProofIR{}, false
	}
	baseValue := function.Value(instruction.Args[0])
	base, ok := fixedBackingSliceProofWithRecIR(baseValue, analysis, state, rec)
	if !ok || !base.Length.Valid || !base.Capacity.Valid {
		return dynamicSliceProofIR{}, false
	}
	low, high, maximum := exactRange(0), base.Length, base.Capacity
	if instruction.Args[1] != NoValue {
		low = rangeOfValueIR(function, instruction.Args[1], state)
	}
	if instruction.Args[2] != NoValue {
		high = rangeOfValueIR(function, instruction.Args[2], state)
	}
	if instruction.Args[3] != NoValue {
		maximum = rangeOfValueIR(function, instruction.Args[3], state)
	}
	if !validSliceBoundsIR(function, state, instruction.Args[0], instruction.Args[1], instruction.Args[2], instruction.Args[3], low, high, maximum, base) {
		return dynamicSliceProofIR{}, false
	}
	element := base.Element
	if element == nil {
		sliceType, slice := types.Unalias(instruction.Type).Underlying().(*types.Slice)
		if !slice {
			return dynamicSliceProofIR{}, false
		}
		element = sliceType.Elem()
	}
	if analysis.Sizes.Sizeof(element) <= 0 {
		return dynamicSliceProofIR{}, false
	}
	length := orderedDifferenceRangeIR(high, low)
	capacity := orderedDifferenceRangeIR(maximum, low)
	if !length.IsNonNeg() || length.IsEmpty() || !capacity.IsNonNeg() || capacity.IsEmpty() || !capacity.IsInt64() || capacity.Max > base.CapacityUpper {
		return dynamicSliceProofIR{}, false
	}
	proof := dynamicSliceProofIR{
		Backing: base.Backing, Element: element, Low: low, Length: length,
		Capacity: capacity, CapacityUpper: base.CapacityUpper,
		StartOffset: mir.AddExactRanges(base.StartOffset, low),
		BackingEnd:  copyRange(base.BackingEnd),
	}
	analysis.DynamicSliceBoundsIR[instruction] = proof
	return proof, true
}

func fixedBackingSliceProofWithRecIR(value *ValueIR, analysis *functionAnalysis, state flowStateIR, rec func(ValueID) dynamicSliceProofResult) (dynamicSliceProofIR, bool) {
	if value == nil || value.Function == nil || analysis == nil || analysis.Sizes == nil {
		return dynamicSliceProofIR{}, false
	}
	if _, isSlice := types.Unalias(value.Type).Underlying().(*types.Slice); isSlice {
		r := rec(value.ID)
		return r.proof, r.ok
	}
	var array *types.Array
	switch typ := types.Unalias(value.Type).Underlying().(type) {
	case *types.Array:
		array = typ
	case *types.Pointer:
		array, _ = types.Unalias(typ.Elem()).Underlying().(*types.Array)
	}
	if array == nil || !isMemoryType(array.Elem()) || array.Len() < 0 {
		return dynamicSliceProofIR{}, false
	}
	if pointer, found := state.Pointers[value.ID]; !found || pointer.Kind != pointerStack ||
		pointer.Invalidated || pointer.AllocationExtent < analysis.Sizes.Sizeof(array) {
		return dynamicSliceProofIR{}, false
	}
	length := exactRange(array.Len())
	return dynamicSliceProofIR{
		Backing: value.ID, Element: array.Elem(), Low: exactRange(0),
		Length: length, Capacity: length, CapacityUpper: array.Len(),
		StartOffset: exactRange(0), BackingEnd: length,
	}, true
}

func validSliceBoundsIR(function *FunctionIR, state flowStateIR, baseID, lowID, highID, maximumID ValueID,
	low, high, maximum integerRange, base dynamicSliceProofIR,
) bool {
	if function == nil || !low.IsNonNeg() || !high.IsNonNeg() || !maximum.IsNonNeg() {
		return false
	}
	if !rangeLessEqualIR(low, high) && !orderedValueLessEqualIR(state, lowID, highID) {
		return false
	}
	if highID != NoValue && !rangeLessEqualIR(high, base.Length) &&
		!orderedValueLessEqualIR(state, highID, sliceDescriptorValueIR(function, baseID, "len")) {
		return false
	}
	if highID != NoValue && maximumID != NoValue && highID != maximumID && !rangeLessEqualIR(high, maximum) &&
		!orderedValueLessEqualIR(state, highID, maximumID) {
		return false
	}
	if maximumID != NoValue && !rangeLessEqualIR(maximum, base.Capacity) &&
		!orderedValueLessEqualIR(state, maximumID, sliceDescriptorValueIR(function, baseID, "cap")) {
		// Rule B5: 3-index subslice s[lo:hi:hi] where high <= len(s) implies
		// max == high <= len(s) <= cap(s).
		if !(highID == maximumID && (rangeLessEqualIR(high, base.Length) || orderedValueLessEqualIR(state, highID, sliceDescriptorValueIR(function, baseID, "len")))) {
			return false
		}
	}
	return true
}

func sliceDescriptorValueIR(function *FunctionIR, sliceID ValueID, builtin string) ValueID {
	if function == nil || sliceID == NoValue || builtin != "len" && builtin != "cap" {
		return NoValue
	}
	slice := function.Value(sliceID)
	if slice == nil {
		return NoValue
	}
	if slice.Def != nil {
		switch slice.Def.Operation {
		case IROpMakeSlice:
			if builtin == "len" && len(slice.Def.Args) > 0 {
				return slice.Def.Args[0]
			}
			if builtin == "cap" && len(slice.Def.Args) > 1 {
				return slice.Def.Args[1]
			}
		case IROpSlice:
			if builtin == "len" && len(slice.Def.Args) > 2 && slice.Def.Args[2] != NoValue && slice.Def.Args[1] == NoValue {
				return slice.Def.Args[2]
			}
			if builtin == "cap" && len(slice.Def.Args) > 3 && slice.Def.Args[3] != NoValue && slice.Def.Args[1] == NoValue {
				return slice.Def.Args[3]
			}
		}
	}
	for _, candidate := range function.Values {
		if candidate == nil || candidate.Def == nil || candidate.Def.Operation != IROpCall || candidate.Def.Call == nil ||
			candidate.Def.Call.Builtin != builtin || len(candidate.Def.Call.Args) != 1 || candidate.Def.Call.Args[0] != sliceID {
			continue
		}
		return candidate.ID
	}
	return NoValue
}

func rangeLessEqualIR(left, right integerRange) bool {
	return left.Valid && right.Valid && left.CmpMaxToMin(right) <= 0
}

func orderedValueLessEqualIR(state flowStateIR, left, right ValueID) bool {
	return left != NoValue && right != NoValue && (left == right || state.Orders[valueOrderIR{Left: left, Right: right}])
}

func orderedDifferenceRangeIR(high, low integerRange) integerRange {
	diff := mir.SubExactRanges(high, low)
	if !diff.Valid {
		return integerRange{}
	}
	if diff.Min < 0 {
		diff.Min = 0
	}
	return diff
}

func dynamicMakeSliceProofIR(value *ValueIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	if value == nil || value.Function == nil || value.Def == nil || value.Def.Operation != IROpMakeSlice ||
		analysis == nil || analysis.Sizes == nil || len(value.Def.Args) < 2 {
		return dynamicSliceProofIR{}, false
	}
	sliceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
	if !ok || !isScratchpadSliceElementType(sliceType.Elem()) {
		return dynamicSliceProofIR{}, false
	}
	capacityUpper, bounded := analysis.MakeSliceBoundsIR[value.Def]
	if !bounded || capacityUpper < 0 {
		return dynamicSliceProofIR{}, false
	}
	state, ok := analysis.StateBeforeIR[value.Def]
	if !ok {
		return dynamicSliceProofIR{}, false
	}
	capID := value.Def.Args[1]
	if capID == NoValue {
		capID = value.Def.Args[0]
	}
	length := rangeOfValueIR(value.Function, value.Def.Args[0], state)
	capacity := rangeOfValueIR(value.Function, capID, state)
	stride := analysis.Sizes.Sizeof(sliceType.Elem())
	if stride <= 0 {
		if isStringType(sliceType.Elem()) {
			stride = 16
		} else if isByteSliceType(sliceType.Elem()) {
			stride = 24
		}
	}
	if (!capacity.IsInt64() || capacity.Max > capacityUpper) && capacityUpper >= 0 {
		// When makeSliceBoundsIR was proven via affine/summary/capped capacity bound,
		// tighten the capacity range upper bound to capacityUpper while keeping
		// non-negativity checks intact.
		if cMin, ok := capacity.MinInt64(); ok && cMin >= 0 {
			capacity = mir.IntRange(cMin, capacityUpper)
		}
	}
	if lMin, ok := length.MinInt64(); ok && lMin >= 0 && (!length.IsInt64() || length.Max > capacityUpper) {
		if value.Def.Args[0] == capID || orderedValueLessEqualIR(state, value.Def.Args[0], capID) {
			length = mir.IntRange(lMin, capacityUpper)
		}
	}
	lenLECap := value.Def.Args[0] == capID || (length.Valid && capacity.Valid && length.CmpMaxToMin(capacity) <= 0) || orderedValueLessEqualIR(state, value.Def.Args[0], capID)
	if !length.IsNonNeg() || !length.IsInt64() || !capacity.IsNonNeg() || !capacity.IsInt64() ||
		capacity.Max > capacityUpper ||
		!lenLECap ||
		stride < 0 || stride > 0 && capacityUpper > maxScratchpadValueSize/stride {
		return dynamicSliceProofIR{}, false
	}
	zero := exactRange(0)
	proof := dynamicSliceProofIR{
		Backing: value.ID, Element: sliceType.Elem(), Low: zero,
		Length: length, Capacity: capacity, CapacityUpper: capacityUpper,
		StartOffset: zero, BackingEnd: capacity,
	}
	refreshSliceIndexProofsIR(value, proof, analysis)
	return proof, true
}

func staticSequenceLengthIR(function *FunctionIR, value *ValueIR, builtin string) (int64, bool) {
	if function == nil || value == nil || builtin != "len" && builtin != "cap" {
		return 0, false
	}
	if value.IsNil() {
		if _, isSlice := types.Unalias(value.Type).Underlying().(*types.Slice); isSlice {
			return 0, true
		}
	}
	if layout, ok := staticSliceLayoutOfIR(function, value, make(map[ValueID]bool)); ok {
		if builtin == "len" {
			return layout.Length, true
		}
		return layout.Capacity, true
	}
	typ := types.Unalias(value.Type).Underlying()
	if basic, ok := typ.(*types.Basic); ok && basic.Kind() == types.String && builtin == "len" && value.IsConst() && value.Const != nil && value.Const.Kind() == constant.String {
		return int64(len(constant.StringVal(value.Const))), true
	}
	if array, ok := typ.(*types.Array); ok {
		return array.Len(), true
	}
	if pointer, ok := typ.(*types.Pointer); ok {
		if array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array); ok {
			return array.Len(), true
		}
	}
	return 0, false
}

type StaticAppendLayoutIR struct {
	Base       StaticSliceLayout
	Result     StaticSliceLayout
	FromSlice  bool
	Source     StaticSliceLayout
	Values     []ValueID
	AppendSize int64
}

func staticAppendLayoutForLowerIR(function *FunctionIR, call *InstructionIR) (StaticAppendLayoutIR, bool) {
	if function == nil || call == nil || call.Call == nil || call.Call.Builtin != "append" || len(call.Call.Args) == 0 {
		return StaticAppendLayoutIR{}, false
	}
	var out StaticAppendLayoutIR
	var ok bool
	// Route through a single query-scoped mir.EvalValue traversal starting at
	// call.ID so active cycles through append/slice return conservative false.
	if call.ID != NoValue && function.Value(call.ID) != nil {
		mir.EvalValue(function, call.ID, staticSliceLayoutResult{}, func(v *ValueIR, rec func(ValueID) staticSliceLayoutResult) staticSliceLayoutResult {
			if v.Def == call {
				out, ok = staticAppendLayoutWithRecIR(function, call, rec)
				if ok {
					return staticSliceLayoutResult{out.Result, true}
				}
				return staticSliceLayoutResult{}
			}
			return evalStaticSliceLayoutStepIR(function, v, rec)
		})
		return out, ok
	}
	return staticAppendLayoutWithRecIR(function, call, func(id ValueID) staticSliceLayoutResult {
		return evalStaticSliceLayoutIR(function, id)
	})
}

func staticAppendLayoutWithRecIR(function *FunctionIR, call *InstructionIR, rec func(ValueID) staticSliceLayoutResult) (StaticAppendLayoutIR, bool) {
	if function == nil || call == nil || call.Call == nil || call.Call.Builtin != "append" || len(call.Call.Args) == 0 {
		return StaticAppendLayoutIR{}, false
	}
	baseRes := rec(call.Call.Args[0])
	if !baseRes.ok || (!isScalar(baseRes.layout.Element) && !isDescriptorSliceElement(baseRes.layout.Element)) {
		return StaticAppendLayoutIR{}, false
	}
	base := baseRes.layout
	appended := StaticAppendLayoutIR{Base: base, Result: base}
	if len(call.Call.Args) == 1 {
		return appended, true
	}
	if len(call.Call.Args) == 2 {
		value := function.Value(call.Call.Args[1])
		if value == nil {
			return StaticAppendLayoutIR{}, false
		}
		if sourceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice); ok {
			srcRes := rec(call.Call.Args[1])
			if !srcRes.ok || !types.Identical(types.Unalias(sourceType.Elem()), types.Unalias(srcRes.layout.Element)) {
				return StaticAppendLayoutIR{}, false
			}
			appended.FromSlice = true
			appended.Source = srcRes.layout
			appended.AppendSize = srcRes.layout.Length
		} else {
			appended.Values = append(appended.Values, call.Call.Args[1])
			appended.AppendSize = 1
		}
	} else {
		appended.Values = append(appended.Values, call.Call.Args[1:]...)
		appended.AppendSize = int64(len(appended.Values))
	}
	for _, id := range appended.Values {
		value := function.Value(id)
		if value == nil || !types.AssignableTo(value.Type, base.Element) {
			return StaticAppendLayoutIR{}, false
		}
	}
	if appended.AppendSize < 0 || base.Length > base.Capacity-appended.AppendSize {
		return StaticAppendLayoutIR{}, false
	}
	appended.Result.Length += appended.AppendSize
	return appended, true
}

func boundedStringValueIR(value *ValueIR, analysis *functionAnalysis) bool {
	_, ok := boundedStringLengthIR(value, analysis, make(map[*ValueIR]bool))
	return ok
}

type LocalSliceMemoryLayoutIR struct {
	Backing        ValueID
	Element        types.Type
	StartOffset    int64
	StartRange     integerRange
	Length         integerRange
	Maximum        int64
	BackingMaximum int64
	DynamicStart   bool
}

func dynamicSliceProofForValueIR(value *ValueIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	proof, ok := dynamicSliceProofForValueSeenIR(value, analysis, make(map[ValueID]bool))
	if ok {
		// An append result is a slice value just like make and reslice results.
		// Cache its already-validated no-growth proof in the common slice map so
		// descriptor consumers such as len and cap see the same bound.
		if value != nil && value.Def != nil && analysis != nil &&
			(value.Def.Operation == IROpPhi || value.Def.Operation == IROpCall && value.Def.Call != nil && value.Def.Call.Builtin == "append") {
			if _, exists := analysis.DynamicSliceBoundsIR[value.Def]; !exists {
				analysis.DynamicSliceBoundsIR[value.Def] = proof
			}
		}
		refreshSliceIndexProofsIR(value, proof, analysis)
		seedSlicePointerFactIR(value, proof, analysis)
	}
	return proof, ok
}

func localStackPointerFactIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis, _ map[ValueID]bool) (pointerFactIR, bool) {
	if value == nil || value.Function == nil || at == nil || analysis == nil {
		return pointerFactIR{}, false
	}
	type res struct {
		fact pointerFactIR
		ok   bool
	}
	function := value.Function
	r := mir.EvalValue(function, value.ID, res{}, func(v *ValueIR, rec func(ValueID) res) res {
		if pointer, ok := analysis.PointerAtIR(v, at); ok && pointer.Kind == pointerStack && !pointer.Invalidated &&
			(pointer.Allocation != NoValue || pointer.ExternalStack) && pointer.Offset.IsNonNeg() && pointer.AllocationExtent > 0 {
			return res{pointer, true}
		}
		if v.Def == nil {
			return res{}
		}
		if (v.Def.Operation == IROpConvert || v.Def.Operation == IROpChangeType) && len(v.Def.Args) == 1 {
			if src := function.Value(v.Def.Args[0]); src != nil && (isUnsafePointerType(v.Type) || isUnsafePointerType(src.Type) || isSliceType(v.Type)) {
				return rec(src.ID)
			}
		}
		if v.Def.Operation == IROpCall && v.Def.Call != nil {
			call := v.Def
			if mir.IsUnsafeBuiltinCall(call.Call, "Add") && len(call.Call.Args) == 2 {
				deltaValue := function.Value(call.Call.Args[1])
				if deltaValue == nil || !isInteger(deltaValue.Type) {
					return res{}
				}
				br := rec(call.Call.Args[0])
				delta, constant := constantInt64IR(function, deltaValue.ID)
				_, exactOff := br.fact.Offset.ExactInt64()
				if !br.ok || !constant || !exactOff {
					return res{}
				}
				offset := mir.AddExactOffset(br.fact.Offset, delta)
				if !offset.IsNonNeg() || !offset.IsInt64() || offset.Max > br.fact.AllocationExtent {
					return res{}
				}
				br.fact.Offset = offset
				br.fact.Extent = br.fact.AllocationExtent - offset.Min
				if delta < 0 {
					delta = -delta
				}
				br.fact.Alignment = gcd(br.fact.Alignment, int(delta))
				return br
			}
			if mir.IsUnsafeSliceDataCall(call.Call) && len(call.Call.Args) == 1 {
				return rec(call.Call.Args[0])
			}
			if mir.IsUnsafeSliceCall(call.Call) {
				_, pointer, ok := unsafeSliceProofIR(call, analysis)
				return res{pointer, ok && pointer.Kind == pointerStack}
			}
		}
		if _, slice := types.Unalias(v.Type).Underlying().(*types.Slice); !slice {
			return res{}
		}
		proof, ok := dynamicSliceProofForValueSeenIR(v, analysis, nil)
		if !ok || proof.Backing == NoValue || proof.Element == nil || proof.CapacityUpper <= 0 {
			return res{}
		}
		if proof.Backing == v.ID {
			if pointer, ok := analysis.PointerAtIR(v, at); ok && pointer.Kind == pointerStack {
				return res{pointer, true}
			}
			return res{}
		}
		br := rec(proof.Backing)
		if !br.ok {
			return res{}
		}
		base := br.fact
		stride := analysis.Sizes.Sizeof(proof.Element)
		if stride <= 0 || proof.CapacityUpper > math.MaxInt64/stride {
			return res{}
		}
		var offsetRange integerRange
		if layout, static := staticSliceLayoutOfIR(function, v, nil); static {
			if layout.Offset < 0 || layout.Offset > math.MaxInt64/stride {
				return res{}
			}
			offsetRange = mir.AddExactOffset(base.Offset, layout.Offset*stride)
		} else if proof.StartOffset.IsNonNeg() && proof.StartOffset.IsInt64() &&
			(proof.StartOffset.IsExact() || v.Def.Operation == IROpPhi || base.ExternalStack) {
			if proof.StartOffset.Max > math.MaxInt64/stride {
				return res{}
			}
			offsetRange = mir.AddExactRanges(base.Offset, mir.MultiplyRange(proof.StartOffset, stride))
		} else {
			return res{}
		}
		if !offsetRange.IsNonNeg() || !offsetRange.IsInt64() || offsetRange.Max > base.AllocationExtent {
			return res{}
		}
		remaining := base.AllocationExtent - offsetRange.Min
		capacityBytes := min(proof.CapacityUpper*stride, remaining)
		base.Offset = offsetRange
		base.Extent = capacityBytes
		base.Alignment = gcd(base.Alignment, int(analysis.Sizes.Alignof(proof.Element)))
		return res{base, true}
	})
	return r.fact, r.ok
}

func seedSlicePointerFactIR(value *ValueIR, proof dynamicSliceProofIR, analysis *functionAnalysis) {
	if value == nil || value.Def == nil || analysis == nil || proof.CapacityUpper <= 0 {
		return
	}
	if pointer, ok := localStackPointerFactIR(value, value.Def, analysis, make(map[ValueID]bool)); ok {
		rememberPointerFactAfterIR(value.Def, value.ID, pointer, analysis)
	}
}

func rememberPointerFactAfterIR(definition *InstructionIR, id ValueID, pointer pointerFactIR, analysis *functionAnalysis) {
	if definition == nil || definition.Block == nil || definition.Block.Function == nil || analysis == nil || id == NoValue ||
		!isAddressablePointerKind(pointer.Kind) || pointer.Invalidated ||
		(pointer.Kind == pointerStack && pointer.Allocation == NoValue && !pointer.ExternalStack) {
		return
	}
	function := definition.Block.Function
	known := map[ValueID]pointerFactIR{id: pointer}
	for pass := 0; pass < len(function.Values); pass++ {
		changed := false
		for _, value := range function.Values {
			if value == nil || value.ID == id || value.Def == nil || value.Def.Block == nil {
				continue
			}
			derived, ok := pointerAliasFactIR(value, known, analysis)
			if ok {
				if prior, exists := known[value.ID]; !exists || !samePointerFactIR(prior, derived) {
					known[value.ID] = derived
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction == nil || instruction == definition || !instructionDominatedByIR(definition, instruction) {
				continue
			}
			state, ok := analysis.StateBeforeIR[instruction]
			if !ok {
				continue
			}
			for valueID, fact := range known {
				value := function.Value(valueID)
				if value == nil || value.Def == instruction || value.Def != nil && !instructionDominatedByIR(value.Def, instruction) ||
					state.InvalidMemory[fact.Allocation] {
					continue
				}
				analysis.RecordBeforePointerFactIR(instruction, valueID, fact, true)
				if instruction.Operation == IROpUnOp && instruction.Token == token.MUL && len(instruction.Args) == 1 &&
					instruction.Args[0] == valueID && analysis.Sizes != nil {
					accessSize := analysis.Sizes.Sizeof(instruction.Type)
					if accessSize > 0 && fact.Extent >= accessSize && fact.AllocationExtent > 0 &&
						fact.Offset.IsNonNeg() && fact.Offset.MaxPlusLessEqual(accessSize, fact.AllocationExtent) {
						analysis.SafeDereferencesIR[instruction] = true
					}
				}
			}
		}
	}
}

func pointerAliasFactIR(value *ValueIR, known map[ValueID]pointerFactIR, analysis *functionAnalysis) (pointerFactIR, bool) {
	if value == nil || value.Def == nil {
		return pointerFactIR{}, false
	}
	function := value.Function
	if value.Def.Operation == IROpIndexAddr && len(value.Def.Args) == 2 && analysis != nil && analysis.IndexProofsIR[value.Def] {
		baseValue := function.Value(value.Def.Args[0])
		base, ok := known[value.Def.Args[0]]
		if !ok || baseValue == nil || !isAddressablePointerKind(base.Kind) || base.Invalidated ||
			(base.Kind == pointerStack && base.Allocation == NoValue && !base.ExternalStack) || !base.Offset.Valid || base.AllocationExtent <= 0 {
			return pointerFactIR{}, false
		}
		var element types.Type
		switch typ := types.Unalias(baseValue.Type).Underlying().(type) {
		case *types.Slice:
			element = typ.Elem()
		case *types.Pointer:
			if array, ok := types.Unalias(typ.Elem()).Underlying().(*types.Array); ok {
				element = array.Elem()
			}
		case *types.Array:
			element = typ.Elem()
		}
		if !isMemoryType(element) || analysis.Sizes == nil {
			return pointerFactIR{}, false
		}
		stride := analysis.Sizes.Sizeof(element)
		if stride <= 0 {
			return pointerFactIR{}, false
		}
		indexRange, proven := analysis.IndexRangesIR[value.Def]
		if !proven {
			index, constant := constantInt64IR(function, value.Def.Args[1])
			if !constant {
				return pointerFactIR{}, false
			}
			indexRange = exactRange(index)
		}
		if !indexRange.IsNonNeg() {
			return pointerFactIR{}, false
		}
		offset := mir.AddExactRanges(base.Offset, mir.MultiplyRange(indexRange, stride))
		if !offset.IsNonNeg() || !offset.MaxPlusLessEqual(stride, base.AllocationExtent) {
			return pointerFactIR{}, false
		}
		base.Offset = offset
		base.Extent = stride
		base.Alignment = gcd(base.Alignment, int(analysis.Sizes.Alignof(element)))
		return base, true
	}
	if (value.Def.Operation == IROpConvert || value.Def.Operation == IROpChangeType) && len(value.Def.Args) == 1 {
		if pointer, ok := known[value.Def.Args[0]]; ok && (isUnsafePointerType(value.Type) || isUnsafePointerType(function.Value(value.Def.Args[0]).Type) || isSliceType(value.Type)) {
			return pointer, true
		}
	}
	if value.Def.Operation == IROpUnOp && value.Def.Token == token.MUL && mir.IsPointerType(value.Type) && len(value.Def.Args) == 1 {
		var found pointerFactIR
		for _, block := range function.Blocks {
			for _, store := range block.Instructions {
				if store == nil || store.Operation != IROpStore || len(store.Args) != 2 || store.Args[0] != value.Def.Args[0] ||
					!instructionDominatedByIR(store, value.Def) {
					continue
				}
				candidate, ok := known[store.Args[1]]
				if !ok {
					continue
				}
				if found.Kind != 0 && !samePointerFactIR(found, candidate) {
					return pointerFactIR{}, false
				}
				found = candidate
			}
		}
		return found, found.Kind == pointerStack
	}
	if value.Def.Operation == IROpPhi {
		var found pointerFactIR
		for _, edge := range value.Def.PhiEdges {
			candidate, ok := known[edge.Value]
			if !ok {
				return pointerFactIR{}, false
			}
			if found.Kind == 0 {
				found = candidate
				continue
			}
			merged, ok := joinPointerFactsIR(found, candidate, false)
			if !ok || merged.Kind != pointerStack {
				return pointerFactIR{}, false
			}
			found = merged
		}
		return found, found.Kind == pointerStack
	}
	if value.Def.Operation == IROpCall && value.Def.Call != nil && mir.IsUnsafeBuiltinCall(value.Def.Call, "Add") && len(value.Def.Call.Args) == 2 {
		base, ok := known[value.Def.Call.Args[0]]
		deltaValue := function.Value(value.Def.Call.Args[1])
		delta, constant := constantInt64IR(function, value.Def.Call.Args[1])
		if !ok || deltaValue == nil || !constant || !base.Offset.IsExact() {
			return pointerFactIR{}, false
		}
		offset := mir.AddExactOffset(base.Offset, delta)
		if !offset.IsNonNeg() || !offset.IsInt64() || offset.Max > base.AllocationExtent {
			return pointerFactIR{}, false
		}
		base.Offset = offset
		base.Extent = base.AllocationExtent - offset.Min
		absDelta := delta
		if absDelta < 0 {
			absDelta = -absDelta
		}
		base.Alignment = gcd(base.Alignment, int(absDelta))
		return base, true
	}
	return pointerFactIR{}, false
}

func samePointerFactIR(left, right pointerFactIR) bool {
	return left.Kind == right.Kind && left.Allocation == right.Allocation && left.ExternalStack == right.ExternalStack &&
		left.AllocationExtent == right.AllocationExtent && left.Offset.Valid && right.Offset.Valid &&
		left.Offset.Equal(right.Offset) && left.Extent == right.Extent && !left.Invalidated && !right.Invalidated
}

// refreshSliceIndexProofsIR refines accesses using the flow state at each
// access. A slice made with a bounded runtime length can have a minimum length
// of zero at its creation and a positive minimum after a dominating guard.
// Use that later state only when it proves the complete index range is within
// the slice's runtime length.
func refreshSliceIndexProofsIR(value *ValueIR, proof dynamicSliceProofIR, analysis *functionAnalysis) {
	if value == nil || value.Function == nil || analysis == nil || proof.Backing == NoValue || proof.Element == nil {
		return
	}
	function := value.Function
	for _, block := range function.Blocks {
		for _, access := range block.Instructions {
			if access == nil || access.Operation != IROpIndex && access.Operation != IROpIndexAddr ||
				len(access.Args) != 2 || access.Args[0] != value.ID {
				continue
			}
			state, ok := analysis.StateBeforeIR[access]
			if !ok {
				continue
			}
			indexRange := rangeOfValueIR(function, access.Args[1], state)
			lengthRange := sliceLengthRangeAtIR(value, proof, access, analysis, make(map[ValueID]bool))
			if !indexRange.IsNonNeg() {
				continue
			}
			withinLength := lengthRange.Valid && indexRange.CmpMaxToMin(lengthRange) < 0
			if !withinLength {
				withinLength = sliceIndexGuardDominatesIR(function, value.ID, access.Args[1], access)
			}
			if !withinLength {
				continue
			}
			analysis.IndexRangesIR[access] = copyRange(indexRange)
			if access.Operation == IROpIndexAddr {
				analysis.IndexProofsIR[access] = true
			} else {
				analysis.IndexValueProofsIR[access] = true
			}
		}
	}
}

func sliceLengthRangeAtIR(value *ValueIR, proof dynamicSliceProofIR, at *InstructionIR, analysis *functionAnalysis, _ map[ValueID]bool) integerRange {
	if value == nil || at == nil || analysis == nil || at.Block == nil || at.Block.Function != value.Function {
		return integerRange{}
	}
	state, ok := analysis.StateBeforeIR[at]
	if !ok {
		return integerRange{}
	}
	fn := value.Function
	return mir.EvalValue(fn, value.ID, integerRange{}, func(v *ValueIR, rec func(ValueID) integerRange) integerRange {
		curProof := proof
		if v.ID != value.ID {
			if p, ok := dynamicSliceProofForValueSeenIR(v, analysis, nil); ok {
				curProof = p
			} else {
				return integerRange{}
			}
		}
		if layout, ok := staticSliceLayoutOfIR(fn, v, nil); ok {
			return exactRange(layout.Length)
		}
		if observed := observedSliceLengthAtIR(fn, v.ID, at); observed != nil {
			observedRange := rangeOfValueIR(fn, observed.ID, state)
			if observedRange.Valid {
				bounded := mir.IntersectRange(observedRange, curProof.Length)
				if bounded.IsInt64() && state.NonZero[observed.ID] && bounded.Min == 0 {
					bounded.Min = 1
				}
				if bounded.Valid && !bounded.IsEmpty() {
					return bounded
				}
			}
		}
		if v.Def != nil {
			switch v.Def.Operation {
			case IROpMakeSlice:
				if len(v.Def.Args) > 0 {
					return rangeOfValueIR(fn, v.Def.Args[0], state)
				}
			case IROpSlice:
				if len(v.Def.Args) >= 4 {
					baseLength := rec(v.Def.Args[0])
					if baseLength.Valid {
						low, high := exactRange(0), baseLength
						if v.Def.Args[1] != NoValue {
							low = rangeOfValueIR(fn, v.Def.Args[1], state)
						}
						if v.Def.Args[2] != NoValue {
							high = rangeOfValueIR(fn, v.Def.Args[2], state)
						}
						if low.Valid && high.Valid {
							diff := orderedDifferenceRangeIR(high, low)
							if v.Def.Args[1] != NoValue && v.Def.Args[2] == NoValue &&
								sliceIndexGuardDominatesIR(fn, v.Def.Args[0], v.Def.Args[1], v.Def) {
								if diff.Unsigned {
									if diff.UMin < 1 {
										diff.UMin = 1
									}
								} else if diff.Min < 1 {
									diff.Min = 1
								}
							}
							return diff
						}
					}
				}
			case IROpCall:
				if v.Def.Call != nil && v.Def.Call.Builtin == "append" && curProof.Length.Valid {
					return curProof.Length
				}
			}
		}
		if lengthID := sliceDescriptorValueIR(fn, v.ID, "len"); lengthID != NoValue {
			return rangeOfValueIR(fn, lengthID, state)
		}
		return curProof.Length
	})
}

func observedSliceLengthAtIR(function *FunctionIR, slice ValueID, at *InstructionIR) *ValueIR {
	if function == nil || slice == NoValue || at == nil {
		return nil
	}
	var latest *ValueIR
	for _, candidate := range function.Values {
		if candidate == nil || candidate.Def == nil || candidate.Def.Operation != IROpCall || candidate.Def.Call == nil ||
			candidate.Def.Call.Builtin != "len" || len(candidate.Def.Call.Args) != 1 || candidate.Def.Call.Args[0] != slice ||
			!instructionDominatedByIR(candidate.Def, at) {
			continue
		}
		if latest == nil || candidate.Def.Position > latest.Def.Position {
			latest = candidate
		}
	}
	return latest
}

// sliceIndexGuardDominatesIR recognizes the true branch of `index < len(slice)`
// when it dominates an access. This preserves the strict relationship proved by
// the source guard even when interval analysis cannot express it as disjoint
// numeric ranges, as with a dynamic append result whose length is in [1, cap].
func sliceIndexGuardDominatesIR(function *FunctionIR, slice, index ValueID, access *InstructionIR) bool {
	if function == nil || slice == NoValue || index == NoValue || access == nil || access.Block == nil {
		return false
	}
	for _, length := range function.Values {
		if length == nil || length.Def == nil || length.Def.Operation != IROpCall || length.Def.Call == nil ||
			length.Def.Call.Builtin != "len" || len(length.Def.Call.Args) != 1 || length.Def.Call.Args[0] != slice {
			continue
		}
		for _, condition := range function.Values {
			if condition == nil || condition.Def == nil || condition.Def.Operation != IROpBinOp || len(condition.Def.Args) != 2 ||
				!instructionDominatedByIR(length.Def, condition.Def) {
				continue
			}
			strictlyBelow := condition.Def.Token == token.LSS && condition.Def.Args[0] == index && condition.Def.Args[1] == length.ID ||
				condition.Def.Token == token.GTR && condition.Def.Args[0] == length.ID && condition.Def.Args[1] == index
			if !strictlyBelow || !instructionDominatedByIR(condition.Def, access) {
				continue
			}
			for _, block := range function.Blocks {
				for _, branch := range block.Instructions {
					if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 || branch.Args[0] != condition.ID ||
						len(branch.Targets) < 1 || !instructionDominatedByIR(branch, access) {
						continue
					}
					if branch.Targets[0] != nil && branch.Targets[0].Dominates(access.Block) {
						return true
					}
				}
			}
		}
	}
	return false
}

func dynamicSliceProofForValueSeenIR(value *ValueIR, analysis *functionAnalysis, _ map[ValueID]bool) (dynamicSliceProofIR, bool) {
	if value == nil || value.Function == nil || analysis == nil {
		return dynamicSliceProofIR{}, false
	}
	fn := value.Function
	r := mir.EvalValue(fn, value.ID, dynamicSliceProofResult{}, func(v *ValueIR, rec func(ValueID) dynamicSliceProofResult) dynamicSliceProofResult {
		if layout, ok := staticSliceLayoutOfIR(fn, v, nil); ok {
			if layout.Offset < 0 || layout.Capacity < 0 || layout.Offset > math.MaxInt64-layout.Capacity {
				return dynamicSliceProofResult{}
			}
			return dynamicSliceProofResult{dynamicSliceProofIR{
				Backing: layout.Backing, Element: layout.Element,
				Low: exactRange(0), Length: exactRange(layout.Length),
				Capacity: exactRange(layout.Capacity), CapacityUpper: layout.Capacity,
				StartOffset: exactRange(layout.Offset), BackingEnd: exactRange(layout.Offset + layout.Capacity),
			}, true}
		}
		if v.Kind == ValParam {
			p, ok := analysis.ParameterSliceProofsIR[v]
			return dynamicSliceProofResult{p, ok}
		}
		if v.Def == nil {
			return dynamicSliceProofResult{}
		}
		if v.Def.Operation == IROpChangeType && len(v.Def.Args) == 1 && isSliceType(v.Type) {
			if src := fn.Value(v.Def.Args[0]); src != nil && isSliceType(src.Type) &&
				types.Identical(types.Unalias(src.Type).Underlying(), types.Unalias(v.Type).Underlying()) {
				return rec(v.Def.Args[0])
			}
		}
		if v.Def.Operation == IROpCall && v.Def.Call != nil && mir.IsUnsafeSliceCall(v.Def.Call) {
			if proof, _, ok := unsafeSliceProofIR(v.Def, analysis); ok {
				analysis.DynamicSliceBoundsIR[v.Def] = proof
				return dynamicSliceProofResult{proof, true}
			}
		}
		if proof, ok := analysis.DynamicPhiSlicesIR[v.Def]; ok {
			return dynamicSliceProofResult{proof, true}
		}
		if proof, ok := analysis.DynamicAppendBoundsIR[v.Def]; ok {
			return dynamicSliceProofResult{proof.Result, true}
		}
		if proof, ok := analysis.DynamicSliceBoundsIR[v.Def]; ok {
			return dynamicSliceProofResult{proof, true}
		}
		if v.Def.Operation == IROpMakeSlice {
			if proof, ok := dynamicMakeSliceProofIR(v, analysis); ok {
				return dynamicSliceProofResult{proof, true}
			}
		}
		if v.Def.Operation == IROpSlice {
			if proof, ok := ensureDynamicSliceBoundsWithRecIR(v.Def, analysis, rec); ok {
				return dynamicSliceProofResult{proof, true}
			}
		}
		if proof, ok := analysis.DynamicPhiSlicesIR[v.Def]; ok {
			return dynamicSliceProofResult{proof, true}
		}
		if v.Def.Operation == IROpPhi {
			if proof, ok := mergeDynamicSlicePhiProofWithRecIR(v, analysis, rec); ok {
				return dynamicSliceProofResult{proof, true}
			}
		}
		if proof, ok := analysis.DynamicAppendBoundsIR[v.Def]; ok {
			return dynamicSliceProofResult{proof.Result, true}
		}
		return dynamicSliceProofResult{}
	})
	return r.proof, r.ok
}

func mergeDynamicSlicePhiProofIR(value *ValueIR, analysis *functionAnalysis, _ map[ValueID]bool) (dynamicSliceProofIR, bool) {
	if value == nil || value.Def == nil || value.Def.Operation != IROpPhi || value.Function == nil || analysis == nil {
		return dynamicSliceProofIR{}, false
	}
	return dynamicSliceProofForValueSeenIR(value, analysis, nil)
}

func mergeDynamicSlicePhiProofWithRecIR(value *ValueIR, analysis *functionAnalysis, rec func(ValueID) dynamicSliceProofResult) (dynamicSliceProofIR, bool) {
	if value == nil || value.Def == nil || value.Def.Operation != IROpPhi || value.Function == nil || analysis == nil ||
		len(value.Def.PhiEdges) == 0 {
		return dynamicSliceProofIR{}, false
	}
	var merged dynamicSliceProofIR
	var hasNonNil, hasNil, hasSelfShrink, hasSelfAppend bool
	for _, edge := range value.Def.PhiEdges {
		incoming := value.Function.Value(edge.Value)
		if incoming != nil && incoming.IsNil() {
			hasNil = true
			continue
		}
		if incoming != nil && isSelfShrinkingSubsequenceIR(incoming, value, nil) {
			hasSelfShrink = true
			continue
		}
		if incoming != nil && isSelfAppendingSliceIR(incoming, value, nil) {
			hasSelfAppend = true
			continue
		}
		er := rec(edge.Value)
		proof := er.proof
		if !er.ok || proof.Backing == NoValue || proof.Element == nil || !proof.Low.IsInt64() ||
			!proof.Length.IsInt64() || !proof.Capacity.IsInt64() || !proof.StartOffset.IsInt64() ||
			!proof.BackingEnd.IsInt64() || proof.CapacityUpper < 0 {
			return dynamicSliceProofIR{}, false
		}
		if !hasNonNil {
			merged = proof
			hasNonNil = true
			continue
		}
		if merged.Backing != proof.Backing || !types.Identical(types.Unalias(merged.Element), types.Unalias(proof.Element)) {
			if !types.Identical(types.Unalias(merged.Element), types.Unalias(proof.Element)) ||
				!allowMultiBackingSlicePhiIR(value, merged.Backing, proof.Backing, analysis) {
				return dynamicSliceProofIR{}, false
			}
		}
		merged.StartOffset = mir.IntRange(min(merged.StartOffset.Min, proof.StartOffset.Min), max(merged.StartOffset.Max, proof.StartOffset.Max))
		merged.BackingEnd = mir.IntRange(min(merged.BackingEnd.Min, proof.BackingEnd.Min), max(merged.BackingEnd.Max, proof.BackingEnd.Max))
		merged.Low = mir.IntRange(min(merged.Low.Min, proof.Low.Min), max(merged.Low.Max, proof.Low.Max))
		merged.Length = mir.IntRange(min(merged.Length.Min, proof.Length.Min), max(merged.Length.Max, proof.Length.Max))
		merged.Capacity = mir.IntRange(min(merged.Capacity.Min, proof.Capacity.Min), max(merged.Capacity.Max, proof.Capacity.Max))
		merged.CapacityUpper = max(merged.CapacityUpper, proof.CapacityUpper)
	}
	if !hasNonNil {
		return dynamicSliceProofIR{}, false
	}
	if hasNil || hasSelfShrink {
		merged.Length.Min = 0
		merged.Capacity.Min = 0
		if hasSelfShrink && merged.BackingEnd.IsInt64() {
			merged.StartOffset.Max = merged.BackingEnd.Max
		}
	}
	if hasSelfAppend && merged.Capacity.IsInt64() {
		merged.Length.Max = merged.Capacity.Max
	}
	return merged, true
}

func isSelfAppendingSliceIR(candidate, target *ValueIR, _ map[*ValueIR]bool) bool {
	if candidate == nil || target == nil || candidate.Function == nil {
		return false
	}
	return mir.EvalValue(candidate.Function, candidate.ID, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if v == target {
			return true
		}
		if v.Def == nil {
			return false
		}
		if v.Def.Operation == IROpCall && v.Def.Call != nil && v.Def.Call.Builtin == "append" && len(v.Def.Call.Args) >= 1 {
			return rec(v.Def.Call.Args[0])
		}
		if v.Def.Operation == IROpPhi {
			for _, edge := range v.Def.PhiEdges {
				if rec(edge.Value) {
					return true
				}
			}
		}
		return false
	})
}

func localSliceMemoryLayoutOfIR(value *ValueIR, analysis *functionAnalysis, sizes types.Sizes) (LocalSliceMemoryLayoutIR, bool) {
	if value == nil || value.Function == nil {
		return LocalSliceMemoryLayoutIR{}, false
	}
	sliceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
	if !ok || !isMemoryType(sliceType.Elem()) {
		return LocalSliceMemoryLayoutIR{}, false
	}
	stride, alignment := sizes.Sizeof(sliceType.Elem()), sizes.Alignof(sliceType.Elem())
	if stride < 0 || alignment <= 0 || alignment > 8 {
		return LocalSliceMemoryLayoutIR{}, false
	}
	if value.IsNil() {
		return LocalSliceMemoryLayoutIR{Element: sliceType.Elem(), Length: exactRange(0)}, true
	}
	if layout, ok := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool)); ok {
		return LocalSliceMemoryLayoutIR{
			Backing: layout.Backing, Element: layout.Element, StartOffset: layout.Offset,
			StartRange: exactRange(layout.Offset), Length: exactRange(layout.Length),
			Maximum: layout.Length, BackingMaximum: layout.Capacity,
		}, true
	}
	proof, ok := dynamicSliceProofForValueIR(value, analysis)
	startOff, exactStart := proof.StartOffset.ExactInt64()
	if !ok || !exactStart || !proof.Length.IsNonNeg() || !proof.Length.IsInt64() || proof.CapacityUpper < 0 {
		return LocalSliceMemoryLayoutIR{}, false
	}
	maximum := proof.Length.Max
	if maximum > proof.CapacityUpper {
		return LocalSliceMemoryLayoutIR{}, false
	}
	return LocalSliceMemoryLayoutIR{
		Backing: proof.Backing, Element: proof.Element, StartOffset: startOff,
		StartRange: proof.StartOffset, Length: proof.Length,
		Maximum: maximum, BackingMaximum: proof.CapacityUpper,
	}, true
}

func copySliceLayoutOfIR(value *ValueIR, analysis *functionAnalysis, sizes types.Sizes) (LocalSliceMemoryLayoutIR, bool) {
	if value == nil || value.Function == nil {
		return LocalSliceMemoryLayoutIR{}, false
	}
	sliceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
	if !ok || !isMemoryType(sliceType.Elem()) {
		return LocalSliceMemoryLayoutIR{}, false
	}
	if value.IsNil() {
		return LocalSliceMemoryLayoutIR{Element: sliceType.Elem(), StartRange: exactRange(0), Length: exactRange(0)}, true
	}
	if _, info, isROSlice := mir.RodataSliceGlobalForValue(value.Function, value, analysis.Globals); isROSlice && info.Length >= 0 {
		return LocalSliceMemoryLayoutIR{
			Backing: value.ID, Element: sliceType.Elem(), StartOffset: 0,
			StartRange: exactRange(0), Length: exactRange(info.Length),
			Maximum: info.Length, BackingMaximum: info.Length,
		}, true
	}
	if layout, ok := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool)); ok {
		return LocalSliceMemoryLayoutIR{
			Backing: layout.Backing, Element: layout.Element, StartOffset: layout.Offset,
			StartRange: exactRange(layout.Offset), Length: exactRange(layout.Length),
			Maximum: layout.Length, BackingMaximum: layout.Capacity,
		}, true
	}
	proof, ok := dynamicSliceProofForValueIR(value, analysis)
	if !ok || proof.Backing == NoValue || !proof.StartOffset.IsNonNeg() || !proof.StartOffset.IsInt64() ||
		!proof.Length.IsNonNeg() || !proof.Length.IsInt64() ||
		!proof.BackingEnd.IsNonNeg() || !proof.BackingEnd.IsInt64() || proof.CapacityUpper < 0 {
		return LocalSliceMemoryLayoutIR{}, false
	}
	backing := value.Function.Value(proof.Backing)
	if backing == nil {
		return LocalSliceMemoryLayoutIR{}, false
	}
	backingMaximum := int64(-1)
	if layout, static := staticSliceLayoutOfIR(value.Function, backing, make(map[ValueID]bool)); static {
		backingMaximum = layout.Capacity
	} else if backingProof, bounded := dynamicSliceProofForValueIR(backing, analysis); bounded {
		backingMaximum = backingProof.CapacityUpper
	}
	if backingMaximum < 0 || proof.BackingEnd.Max > backingMaximum {
		return LocalSliceMemoryLayoutIR{}, false
	}
	maximum := proof.Length.Max
	if maximum > proof.CapacityUpper {
		return LocalSliceMemoryLayoutIR{}, false
	}
	return LocalSliceMemoryLayoutIR{
		Backing: proof.Backing, Element: proof.Element, StartOffset: proof.StartOffset.Min,
		StartRange: proof.StartOffset, Length: proof.Length, Maximum: maximum,
		BackingMaximum: backingMaximum, DynamicStart: !proof.StartOffset.IsExact(),
	}, true
}

func copySliceLayoutsOfIR(call *InstructionIR, analysis *functionAnalysis) (LocalSliceMemoryLayoutIR, LocalSliceMemoryLayoutIR, bool) {
	if call == nil || call.Call == nil || analysis == nil || call.Block == nil || call.Block.Function == nil || len(call.Call.Args) != 2 {
		return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
	}
	function := call.Block.Function
	destination, source := function.Value(call.Call.Args[0]), function.Value(call.Call.Args[1])
	if destination == nil || source == nil {
		return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
	}
	dstView, dstIsPacket := analysisPacketViewForIR(analysis, destination.ID)
	srcView, srcIsPacket := analysisPacketViewForIR(analysis, source.ID)
	if dstIsPacket && srcIsPacket {
		return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
	}
	if dstIsPacket || srcIsPacket {
		return packetCopySliceLayoutsOfIR(call, analysis, destination, source, dstView, dstIsPacket, srcView, srcIsPacket)
	}
	destinationType, destinationOK := types.Unalias(destination.Type).Underlying().(*types.Slice)
	if !destinationOK {
		return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
	}
	destinationLayout, destinationOK := copySliceLayoutOfIR(destination, analysis, analysis.Sizes)
	if !destinationOK {
		return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
	}
	// Reject read-only destinations (e.g. .rodata or unsafe.StringData-derived slices).
	if _, _, isRODst := mir.RodataSliceGlobalForValue(function, destination, analysis.Globals); isRODst {
		return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
	}
	if prov := provenanceForValueIR(destination, call, analysis); prov.ReadOnly {
		return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
	}
	if isStringType(source.Type) && isByteType(destinationType.Elem()) {
		maximum, bounded := boundedStringLengthIR(source, analysis, make(map[*ValueIR]bool))
		if !bounded {
			return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
		}
		// copy([]byte, string) is lowered by lowerBuiltinCopyStringIR, which
		// reads the runtime string descriptor directly. The shared semantic
		// proof still needs a compatible fixed upper bound for the source side,
		// but no writable backing pointer exists for a Go string.
		sourceLength := mir.IntRange(0, maximum)
		if exact, known := exactStringLength(source); known {
			sourceLength = exactRange(exact)
		}
		sourceLayout := LocalSliceMemoryLayoutIR{
			Element: destinationType.Elem(), StartRange: exactRange(0),
			Length: sourceLength, Maximum: maximum,
		}
		return destinationLayout, sourceLayout, true
	}
	sourceType, sourceOK := types.Unalias(source.Type).Underlying().(*types.Slice)
	if !sourceOK || !types.Identical(types.Unalias(destinationType.Elem()), types.Unalias(sourceType.Elem())) {
		return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
	}
	sourceLayout, sourceOK := copySliceLayoutOfIR(source, analysis, analysis.Sizes)
	if !destinationOK || !sourceOK || !types.Identical(types.Unalias(destinationLayout.Element), types.Unalias(sourceLayout.Element)) {
		return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
	}
	return destinationLayout, sourceLayout, true
}

func packetCopySliceLayoutsOfIR(call *InstructionIR, analysis *functionAnalysis, destination, source *ValueIR, dstView PacketView, dstIsPacket bool, srcView PacketView, srcIsPacket bool) (LocalSliceMemoryLayoutIR, LocalSliceMemoryLayoutIR, bool) {
	if !isByteSliceType(destination.Type) || !isByteSliceType(source.Type) {
		return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
	}
	function := call.Block.Function
	proofs := analysisPacketProofsIR(analysis, function)
	if dstIsPacket {
		if dstView.Region != regionPacketRW {
			return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
		}
		srcLayout, ok := copySliceLayoutOfIR(source, analysis, analysis.Sizes)
		if !ok || !isByteType(srcLayout.Element) || srcLayout.DynamicStart || !srcLayout.Length.IsExact() {
			return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
		}
		count := srcLayout.Length.Min
		if dstView.End >= 0 {
			if pktLen := dstView.End - dstView.Start; pktLen < count {
				count = pktLen
			}
		}
		if count < 0 || !proofs.CoversIR(dstView, call, count) {
			return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
		}
		dstLayout := LocalSliceMemoryLayoutIR{
			Backing:        destination.ID,
			Element:        srcLayout.Element,
			StartOffset:    0,
			StartRange:     exactRange(0),
			Length:         exactRange(count),
			Maximum:        count,
			BackingMaximum: count,
		}
		return dstLayout, srcLayout, true
	}
	if srcIsPacket {
		if _, _, isRODst := mir.RodataSliceGlobalForValue(function, destination, analysis.Globals); isRODst {
			return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
		}
		if prov := provenanceForValueIR(destination, call, analysis); prov.ReadOnly {
			return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
		}
		dstLayout, ok := copySliceLayoutOfIR(destination, analysis, analysis.Sizes)
		if !ok || !isByteType(dstLayout.Element) || dstLayout.DynamicStart || !dstLayout.Length.IsExact() {
			return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
		}
		count := dstLayout.Length.Min
		if srcView.End >= 0 {
			if pktLen := srcView.End - srcView.Start; pktLen < count {
				count = pktLen
			}
		}
		if count < 0 || !proofs.CoversIR(srcView, call, count) {
			return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
		}
		srcLayout := LocalSliceMemoryLayoutIR{
			Backing:        source.ID,
			Element:        dstLayout.Element,
			StartOffset:    0,
			StartRange:     exactRange(0),
			Length:         exactRange(count),
			Maximum:        count,
			BackingMaximum: count,
		}
		return dstLayout, srcLayout, true
	}
	return LocalSliceMemoryLayoutIR{}, LocalSliceMemoryLayoutIR{}, false
}

func provenanceForValueIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis) mir.MemProvenance {
	return provenanceForValueSeenIR(value, at, analysis, make(map[ValueID]bool))
}

func provenanceForValueSeenIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis, seen map[ValueID]bool) mir.MemProvenance {
	if value == nil || analysis == nil || seen[value.ID] {
		return mir.MemProvenance{Region: regionUnknown}
	}
	seen[value.ID] = true
	if value.IsNil() {
		return mir.MemProvenance{Region: regionNull}
	}
	fn := value.Function
	if fn == nil && at != nil && at.Block != nil {
		fn = at.Block.Function
	}
	if _, isPkt := analysisPacketViewForIR(analysis, value.ID); isPkt {
		return mir.MemProvenance{Region: regionPacket, AllocID: int(value.ID)}
	}
	if fn != nil && analysis.Globals != nil {
		if _, info, isRO := mir.RodataSliceGlobalForValue(fn, value, analysis.Globals); isRO {
			return mir.MemProvenance{
				Region:    regionRodata,
				AllocID:   int(value.ID),
				MinOff:    0,
				MaxOff:    0,
				MaxExtent: info.Length,
				ReadOnly:  true,
			}
		}
		if _, entry, isROStr := mir.RodataStringGlobalForValue(fn, value, analysis.Globals); isROStr {
			return mir.MemProvenance{
				Region:    regionRodata,
				AllocID:   int(value.ID),
				MinOff:    0,
				MaxOff:    0,
				MaxExtent: entry.Length,
				ReadOnly:  true,
			}
		}
		if _, memInfo, isROMemPtr := mir.RodataMemPtrForValue(fn, value, analysis.Globals); isROMemPtr {
			return mir.MemProvenance{
				Region:    regionRodata,
				AllocID:   int(value.ID),
				MinOff:    0,
				MaxOff:    0,
				MaxExtent: memInfo.Size,
				ReadOnly:  true,
			}
		}
	}
	if value.Def != nil {
		switch value.Def.Operation {
		case IROpConvert, IROpChangeType:
			if len(value.Def.Args) == 1 && fn != nil {
				src := fn.Value(value.Def.Args[0])
				if src != nil {
					if isUnsafePointerType(value.Type) && isInteger(src.Type) {
						if c, ok := constantInt64IR(fn, src.ID); ok && c == 0 {
							return mir.MemProvenance{Region: regionNull}
						}
						return mir.MemProvenance{Region: regionUnknown}
					}
					if isUnsafePointerType(value.Type) || isUnsafePointerType(src.Type) || mir.IsPointerType(value.Type) || isSliceType(value.Type) {
						return provenanceForValueSeenIR(src, at, analysis, seen)
					}
				}
			}
		case IROpCall:
			if value.Def.Call != nil && fn != nil {
				if isUnsafeStringDataCallIR(value.Def.Call) && len(value.Def.Call.Args) == 1 {
					src := fn.Value(value.Def.Call.Args[0])
					maxLen, bounded := boundedStringLengthIR(src, analysis, make(map[*ValueIR]bool))
					if !bounded || maxLen < 0 {
						return mir.MemProvenance{Region: regionUnknown, ReadOnly: true}
					}
					reg := regionRodata
					if src != nil && !src.IsConst() {
						if srcProv := provenanceForValueSeenIR(src, at, analysis, seen); srcProv.Region != regionUnknown {
							reg = srcProv.Region
						} else {
							reg = regionStack
						}
					}
					return mir.MemProvenance{
						Region:    reg,
						AllocID:   int(value.ID),
						MinOff:    0,
						MaxOff:    0,
						MaxExtent: maxLen,
						ReadOnly:  true,
					}
				}
				if mir.IsUnsafeSliceDataCall(value.Def.Call) && len(value.Def.Call.Args) == 1 {
					return provenanceForValueSeenIR(fn.Value(value.Def.Call.Args[0]), at, analysis, seen)
				}
				if mir.IsUnsafeSliceCall(value.Def.Call) && len(value.Def.Call.Args) == 2 {
					baseProv := provenanceForValueSeenIR(fn.Value(value.Def.Call.Args[0]), at, analysis, seen)
					if baseProv.Region != regionUnknown {
						return baseProv
					}
				}
				if mir.IsUnsafeBuiltinCall(value.Def.Call, "Add") && len(value.Def.Call.Args) == 2 {
					baseProv := provenanceForValueSeenIR(fn.Value(value.Def.Call.Args[0]), at, analysis, seen)
					if baseProv.Region != regionUnknown && baseProv.Region != regionNull {
						if delta, ok := constantInt64IR(fn, value.Def.Call.Args[1]); ok {
							baseProv.MinOff += delta
							baseProv.MaxOff += delta
							return baseProv
						}
						if at != nil {
							if state, ok := analysis.StateBeforeIR[at]; ok {
								dr := rangeOfValueIR(fn, value.Def.Call.Args[1], state)
								if dr.IsInt64() {
									baseProv.MinOff += dr.Min
									baseProv.MaxOff += dr.Max
									return baseProv
								}
							}
						}
					}
				}
			}
		case IROpFieldAddr:
			if len(value.Def.Args) == 1 && fn != nil && analysis.Sizes != nil {
				baseVal := fn.Value(value.Def.Args[0])
				baseProv := provenanceForValueSeenIR(baseVal, at, analysis, seen)
				if baseProv.Region != regionUnknown && baseProv.Region != regionNull && baseVal != nil {
					if ptr, ok := types.Unalias(baseVal.Type).Underlying().(*types.Pointer); ok {
						if st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct); ok &&
							value.Def.FieldIdx >= 0 && value.Def.FieldIdx < st.NumFields() {
							off := structOffsets(st, analysis.Sizes)[value.Def.FieldIdx]
							baseProv.MinOff += off
							baseProv.MaxOff += off
							return baseProv
						}
					}
				}
			}
		case IROpIndexAddr:
			if len(value.Def.Args) == 2 && fn != nil && analysis.Sizes != nil {
				baseVal := fn.Value(value.Def.Args[0])
				baseProv := provenanceForValueSeenIR(baseVal, at, analysis, seen)
				if baseProv.Region != regionUnknown && baseProv.Region != regionNull && baseVal != nil {
					var elem types.Type
					switch u := types.Unalias(baseVal.Type).Underlying().(type) {
					case *types.Slice:
						elem = u.Elem()
					case *types.Pointer:
						if arr, ok := types.Unalias(u.Elem()).Underlying().(*types.Array); ok {
							elem = arr.Elem()
						}
					case *types.Array:
						elem = u.Elem()
					}
					if elem != nil {
						stride := typeSizeof(elem, analysis.Sizes)
						if ir, ok := analysis.IndexRangesIR[value.Def]; ok && ir.IsInt64() {
							baseProv.MinOff += ir.Min * stride
							baseProv.MaxOff += ir.Max * stride
							return baseProv
						}
						if c, ok := constantInt64IR(fn, value.Def.Args[1]); ok && c >= 0 {
							baseProv.MinOff += c * stride
							baseProv.MaxOff += c * stride
							return baseProv
						}
					}
					if baseProv.ReadOnly {
						return mir.MemProvenance{
							Region:   baseProv.Region,
							AllocID:  baseProv.AllocID,
							ReadOnly: true,
						}
					}
				}
			}
		case IROpSlice:
			if len(value.Def.Args) >= 1 && fn != nil {
				baseProv := provenanceForValueSeenIR(fn.Value(value.Def.Args[0]), at, analysis, seen)
				if baseProv.Region != regionUnknown && baseProv.Region != regionNull {
					if proof, ok := analysis.DynamicSliceBoundsIR[value.Def]; ok && proof.Element != nil && analysis.Sizes != nil {
						stride := typeSizeof(proof.Element, analysis.Sizes)
						if proof.Low.IsInt64() {
							baseProv.MinOff += proof.Low.Min * stride
							baseProv.MaxOff += proof.Low.Max * stride
						}
					}
					return baseProv
				}
			}
		}
	}
	if at != nil {
		if ptr, ok := analysis.PointerAtIR(value, at); ok && !ptr.Invalidated {
			return provenanceFromPointerFactIR(ptr, analysis)
		}
		if ptr, ok := localStackPointerFactIR(value, at, analysis, make(map[ValueID]bool)); ok && !ptr.Invalidated {
			return provenanceFromPointerFactIR(ptr, analysis)
		}
	}
	if isSliceType(value.Type) {
		if proof, ok := dynamicSliceProofForValueSeenIR(value, analysis, make(map[ValueID]bool)); ok && proof.Element != nil && analysis.Sizes != nil && proof.CapacityUpper >= 0 {
			stride := typeSizeof(proof.Element, analysis.Sizes)
			if stride <= 0 {
				if isStringType(proof.Element) {
					stride = 16
				} else if isByteSliceType(proof.Element) {
					stride = 24
				}
			}
			extent := proof.CapacityUpper * stride
			if proof.Backing != NoValue && proof.Backing != value.ID && fn != nil {
				backProv := provenanceForValueSeenIR(fn.Value(proof.Backing), at, analysis, seen)
				if backProv.Region != regionUnknown {
					return backProv
				}
			}
			return mir.MemProvenance{
				Region:    regionScratch,
				AllocID:   int(proof.Backing),
				MinOff:    0,
				MaxOff:    0,
				MaxExtent: extent,
			}
		}
	}
	return mir.MemProvenance{Region: regionUnknown}
}

func provenanceFromPointerFactIR(ptr pointerFactIR, analysis *functionAnalysis) mir.MemProvenance {
	if ptr.Invalidated {
		return mir.MemProvenance{Region: regionUnknown}
	}
	prov := mir.MemProvenance{
		AllocID:   int(ptr.Allocation),
		MaxExtent: ptr.AllocationExtent,
		ReadOnly:  ptr.ReadOnly,
	}
	if prov.AllocID == 0 {
		prov.AllocID = int(ptr.Origin)
	}
	if minOff, ok := ptr.Offset.MinInt64(); ok {
		prov.MinOff = minOff
	}
	if maxOff, ok := ptr.Offset.MaxInt64(); ok {
		prov.MaxOff = maxOff
	}
	switch ptr.Kind {
	case pointerStack:
		if ptr.IsScratch {
			prov.Region = regionScratch
		} else {
			prov.Region = regionStack
		}
	case pointerGlobalData:
		prov.Region = regionData
		if ptr.Global != nil && analysis != nil && analysis.Globals != nil {
			if loc, found := analysis.Globals.Address(ptr.Global); found && strings.HasPrefix(loc.Section, ".rodata") {
				prov.Region = regionRodata
				prov.ReadOnly = true
			}
		}
		if ptr.ReadOnly {
			prov.Region = regionRodata
		}
	case pointerMapValue:
		prov.Region = regionMapVal
	default:
		prov.Region = regionUnknown
	}
	return prov
}

// makeSliceCapacityBoundIR derives a static upper bound on a MakeSlice capacity
// expression across constants, len/cap of bounded strings/slices, affine
// expressions (a*x+b, x-c, x/k, x>>k), min(a, b), and pure length-bounded
// callee summaries (utf8.RuneCount, hex.DecodedLen/EncodedLen, strings.Count).
func makeSliceCapacityBoundIR(fn *FunctionIR, id ValueID, analysis *functionAnalysis, _ flowStateIR, _ map[ValueID]bool) (int64, bool) {
	if fn == nil || id == NoValue {
		return 0, false
	}
	r := mir.EvalValue(fn, id, int64BoolResult{}, func(v *ValueIR, rec func(ValueID) int64BoolResult) int64BoolResult {
		if c, ok := constantInt64IR(fn, v.ID); ok {
			return int64BoolResult{c, c >= 0}
		}
		if v.Def == nil {
			return int64BoolResult{}
		}
		inst := v.Def
		switch inst.Operation {
		case IROpConvert, IROpChangeType:
			if len(inst.Args) == 1 {
				return rec(inst.Args[0])
			}
		case IROpCall:
			if inst.Call == nil {
				return int64BoolResult{}
			}
			if (inst.Call.Builtin == "len" || inst.Call.Builtin == "cap") && len(inst.Call.Args) == 1 {
				arg := fn.Value(inst.Call.Args[0])
				if n, ok := staticSequenceLengthIR(fn, arg, inst.Call.Builtin); ok && n >= 0 {
					return int64BoolResult{n, true}
				}
				if arg != nil && isStringType(arg.Type) {
					if n, ok := boundedStringLengthIR(arg, analysis, nil); ok && n >= 0 {
						return int64BoolResult{n, true}
					}
				}
				if arg != nil && isSliceType(arg.Type) {
					if n, ok := boundedSliceLengthIR(arg, analysis, nil); ok && n >= 0 {
						return int64BoolResult{n, true}
					}
					if proof, ok := dynamicSliceProofForValueIR(arg, analysis); ok && proof.CapacityUpper >= 0 {
						return int64BoolResult{proof.CapacityUpper, true}
					}
				}
			}
			if inst.Call.Builtin == "min" && len(inst.Call.Args) >= 1 {
				best := int64(-1)
				for _, argID := range inst.Call.Args {
					if ar := rec(argID); ar.ok && ar.val >= 0 && (best < 0 || ar.val < best) {
						best = ar.val
					}
				}
				if best >= 0 {
					return int64BoolResult{best, true}
				}
			}
			if ext := inst.Call.ExternalFunction(); ext != nil {
				switch {
				case ext.PkgPath == "unicode/utf8" && (ext.Name == "RuneCount" || ext.Name == "RuneCountInString") && len(inst.Call.Args) == 1:
					arg := fn.Value(inst.Call.Args[0])
					if arg != nil && isStringType(arg.Type) {
						n, ok := boundedStringLengthIR(arg, analysis, nil)
						return int64BoolResult{n, ok}
					}
					if arg != nil && isSliceType(arg.Type) {
						n, ok := boundedSliceLengthIR(arg, analysis, nil)
						return int64BoolResult{n, ok}
					}
				case ext.PkgPath == "encoding/hex" && ext.Name == "DecodedLen" && len(inst.Call.Args) == 1:
					if ar := rec(inst.Call.Args[0]); ar.ok && ar.val >= 0 {
						return int64BoolResult{ar.val / 2, true}
					}
				case ext.PkgPath == "encoding/hex" && ext.Name == "EncodedLen" && len(inst.Call.Args) == 1:
					if ar := rec(inst.Call.Args[0]); ar.ok && ar.val >= 0 && ar.val <= maxScratchpadValueSize/2 {
						return int64BoolResult{ar.val * 2, true}
					}
				case (ext.PkgPath == "strings" || ext.PkgPath == "bytes") && ext.Name == "Count" && len(inst.Call.Args) >= 1:
					arg := fn.Value(inst.Call.Args[0])
					if arg != nil && isStringType(arg.Type) {
						if n, ok := boundedStringLengthIR(arg, analysis, nil); ok && n >= 0 {
							return int64BoolResult{n + 1, true}
						}
					}
					if arg != nil && isSliceType(arg.Type) {
						if n, ok := boundedSliceLengthIR(arg, analysis, nil); ok && n >= 0 {
							return int64BoolResult{n + 1, true}
						}
					}
				}
			}
		case IROpBinOp:
			if len(inst.Args) != 2 {
				return int64BoolResult{}
			}
			l, r := rec(inst.Args[0]), rec(inst.Args[1])
			switch inst.Token {
			case token.ADD:
				if l.ok && r.ok && l.val <= maxScratchpadValueSize-r.val {
					return int64BoolResult{l.val + r.val, true}
				}
			case token.SUB:
				if l.ok {
					if c, isConst := constantInt64IR(fn, inst.Args[1]); isConst && c >= 0 {
						return int64BoolResult{max(l.val-c, 0), true}
					}
					return int64BoolResult{l.val, true}
				}
			case token.MUL:
				if l.ok && r.ok && (r.val == 0 || l.val <= maxScratchpadValueSize/r.val) {
					return int64BoolResult{l.val * r.val, true}
				}
			case token.QUO:
				if l.ok {
					if c, isConst := constantInt64IR(fn, inst.Args[1]); isConst && c > 0 {
						return int64BoolResult{l.val / c, true}
					}
				}
			case token.SHR:
				if l.ok {
					if c, isConst := constantInt64IR(fn, inst.Args[1]); isConst && c >= 0 && c < 63 {
						return int64BoolResult{l.val >> uint(c), true}
					}
				}
			}
		case IROpPhi:
			best := int64(-1)
			for _, edge := range inst.PhiEdges {
				er := rec(edge.Value)
				if !er.ok || er.val < 0 {
					return int64BoolResult{}
				}
				best = max(best, er.val)
			}
			if best >= 0 {
				return int64BoolResult{best, true}
			}
		}
		return int64BoolResult{}
	})
	return r.val, r.ok
}

func allowMultiBackingSlicePhiIR(phiVal *ValueIR, leftBacking, rightBacking ValueID, analysis *functionAnalysis) bool {
	if phiVal == nil || phiVal.Function == nil || analysis == nil {
		return false
	}
	fn := phiVal.Function
	isPlainLocalArray := func(id ValueID) bool {
		v := fn.Value(id)
		if v == nil || v.Def == nil || v.Def.Operation != IROpAlloc {
			return false
		}
		ptr, ok := types.Unalias(v.Type).Underlying().(*types.Pointer)
		if !ok {
			return false
		}
		_, isArr := types.Unalias(ptr.Elem()).Underlying().(*types.Array)
		return isArr
	}
	// Preserve SliceDescriptorDifferentBackingPhiRejected for two distinct plain
	// local stack arrays.
	if isPlainLocalArray(leftBacking) && isPlainLocalArray(rightBacking) {
		return false
	}
	return true
}

func boundedStringLengthIR(value *ValueIR, analysis *functionAnalysis, _ map[*ValueIR]bool) (int64, bool) {
	return boundedStringLengthWithParamsIR(value, analysis, nil, nil)
}

func samePureScalarExprIR(fn *FunctionIR, aID, bID ValueID, depth int) bool {
	if aID == bID {
		return true
	}
	if fn == nil || depth <= 0 || aID == NoValue || bID == NoValue {
		return false
	}
	a, b := fn.Value(aID), fn.Value(bID)
	if a == nil || b == nil {
		return false
	}
	if ac, aok := constantInt64IR(fn, aID); aok {
		bc, bok := constantInt64IR(fn, bID)
		return bok && ac == bc
	}
	if a.Def == nil || b.Def == nil || a.Def.Operation != b.Def.Operation || a.Def.Token != b.Def.Token || len(a.Def.Args) != len(b.Def.Args) {
		return false
	}
	switch a.Def.Operation {
	case IROpBinOp, IROpUnOp, IROpConvert, IROpChangeType:
		for i := range a.Def.Args {
			if !samePureScalarExprIR(fn, a.Def.Args[i], b.Def.Args[i], depth-1) {
				return false
			}
		}
		return true
	}
	return false
}

func boundedStringLengthWithParamsIR(value *ValueIR, analysis *functionAnalysis, paramBounds map[*ValueIR]int64, _ map[*ValueIR]bool) (int64, bool) {
	if value == nil || value.ID == NoValue || value.Function == nil || !isStringType(value.Type) {
		return 0, false
	}
	fn := value.Function
	r := mir.EvalValue(fn, value.ID, int64BoolResult{}, func(v *ValueIR, rec func(ValueID) int64BoolResult) int64BoolResult {
		if !isStringType(v.Type) {
			return int64BoolResult{}
		}
		if analysis != nil && analysis.Globals != nil {
			if _, entry, ok := mir.RodataStringGlobalForValue(fn, v, analysis.Globals); ok {
				return int64BoolResult{entry.Length, true}
			}
		}
		switch v.Kind {
		case ValConst:
			if v.Const != nil && v.Const.Kind() == constant.String {
				return int64BoolResult{int64(len(constant.StringVal(v.Const))), true}
			}
		case ValParam:
			if paramBounds != nil {
				if maximum, ok := paramBounds[v]; ok {
					return int64BoolResult{maximum, true}
				}
			}
			if analysis != nil {
				maximum, ok := analysis.ParameterStringBoundsIR[v.ID]
				return int64BoolResult{maximum, ok}
			}
		case ValInstr:
			inst := v.Def
			if inst == nil {
				return int64BoolResult{}
			}
			arg := func(i int) *ValueIR {
				if i < 0 || i >= len(inst.Args) {
					return nil
				}
				return fn.Value(inst.Args[i])
			}
			switch inst.Operation {
			case IROpConvert:
				src := arg(0)
				if src == nil {
					return int64BoolResult{}
				}
				switch s := types.Unalias(src.Type).Underlying().(type) {
				case *types.Slice:
					maximum, ok := boundedSliceLengthWithParamsIR(src, analysis, paramBounds, nil)
					if !ok {
						return int64BoolResult{}
					}
					basic, ok := types.Unalias(s.Elem()).Underlying().(*types.Basic)
					if !ok {
						return int64BoolResult{}
					}
					switch basic.Kind() {
					case types.Uint8:
						return int64BoolResult{maximum, true}
					case types.Int32:
						if maximum <= math.MaxInt64/4 {
							return int64BoolResult{maximum * 4, true}
						}
					}
				case *types.Basic:
					if isInteger(src.Type) {
						return int64BoolResult{4, true}
					}
				}
			case IROpBinOp:
				if inst.Token == token.ADD && len(inst.Args) >= 2 {
					l, r := rec(inst.Args[0]), rec(inst.Args[1])
					if l.ok && r.ok && l.val <= math.MaxInt64-r.val {
						return int64BoolResult{l.val + r.val, true}
					}
				}
			case IROpCall:
				call := inst.Call
				if call == nil {
					return int64BoolResult{}
				}
				if isUnsafeStringCallIR(call) {
					ptr := fn.Value(call.Args[0])
					if ptr != nil && ptr.Def != nil && ptr.Def.Operation == IROpCall && ptr.Def.Call != nil &&
						mir.IsUnsafeSliceDataCall(ptr.Def.Call) && len(ptr.Def.Call.Args) == 1 {
						if maxLen, ok := boundedSliceLengthWithParamsIR(fn.Value(ptr.Def.Call.Args[0]), analysis, paramBounds, nil); ok && maxLen >= 0 {
							if analysis != nil {
								if nr := analysis.RangeBeforeIR(inst, call.Args[1]); nr.IsInt64() && nr.Max >= 0 && nr.Max < maxLen {
									maxLen = nr.Max
								}
							}
							return int64BoolResult{maxLen, true}
						}
					}
				}
				if isCommCallIR(call.StaticCallee, call.StaticExt, analysis) {
					return int64BoolResult{16, true}
				}
				if (call.Builtin == "min" || call.Builtin == "max") && len(call.Args) != 0 {
					var maximum int64
					for _, id := range call.Args {
						ar := rec(id)
						if !ar.ok {
							return int64BoolResult{}
						}
						maximum = max(maximum, ar.val)
					}
					return int64BoolResult{maximum, true}
				}
				if call.StaticCallee != nil && call.StaticCallee.Signature != nil &&
					call.StaticCallee.Signature.Results().Len() == 1 &&
					isStringType(call.StaticCallee.Signature.Results().At(0).Type()) {
					n, ok := boundedCallResultStringLengthIR(call.StaticCallee, 0, call.Args, fn, analysis, paramBounds, rec)
					return int64BoolResult{n, ok}
				}
			case IROpLookup:
				if analysis != nil && analysis.Globals != nil {
					if _, info, ok := mir.RodataStringMapForLookup(fn, inst, analysis.Globals); ok && isStringType(info.ValType) {
						var maxLen int64
						for _, e := range info.Entries {
							maxLen = max(maxLen, int64(len(e.StrValue)))
						}
						return int64BoolResult{maxLen, true}
					}
				}
			case IROpExtract:
				if inst.FieldIdx < 0 || len(inst.Args) == 0 {
					return int64BoolResult{}
				}
				tuple := fn.Value(inst.Args[0])
				if tuple == nil || tuple.Def == nil {
					return int64BoolResult{}
				}
				if tuple.Def.Operation == IROpLookup && inst.FieldIdx == 0 && analysis != nil && analysis.Globals != nil {
					if _, info, ok := mir.RodataStringMapForLookup(fn, tuple.Def, analysis.Globals); ok && isStringType(info.ValType) {
						var maxLen int64
						for _, e := range info.Entries {
							maxLen = max(maxLen, int64(len(e.StrValue)))
						}
						return int64BoolResult{maxLen, true}
					}
				}
				if tuple.Def.Operation == IROpCall && tuple.Def.Call != nil {
					call := tuple.Def.Call
					sig := call.Signature()
					if call.StaticCallee != nil && sig != nil && inst.FieldIdx < sig.Results().Len() &&
						isStringType(sig.Results().At(inst.FieldIdx).Type()) {
						n, ok := boundedCallResultStringLengthIR(call.StaticCallee, inst.FieldIdx, call.Args, fn, analysis, paramBounds, rec)
						return int64BoolResult{n, ok}
					}
				}
			case IROpSlice:
				if len(inst.Args) == 0 {
					return int64BoolResult{}
				}
				br := rec(inst.Args[0])
				if !br.ok {
					return int64BoolResult{}
				}
				if hiVal, loVal := arg(2), arg(1); hiVal != nil && loVal != nil && hiVal.Def != nil &&
					hiVal.Def.Operation == IROpBinOp && hiVal.Def.Token == token.ADD && len(hiVal.Def.Args) == 2 {
					if samePureScalarExprIR(fn, hiVal.Def.Args[0], loVal.ID, 2) {
						if k, ok := constantInt64IR(fn, hiVal.Def.Args[1]); ok && k >= 0 && k <= br.val {
							return int64BoolResult{k, true}
						}
					} else if samePureScalarExprIR(fn, hiVal.Def.Args[1], loVal.ID, 2) {
						if k, ok := constantInt64IR(fn, hiVal.Def.Args[0]); ok && k >= 0 && k <= br.val {
							return int64BoolResult{k, true}
						}
					}
				}
				if high, ok := constantInt64ValueIR(arg(2)); ok && high >= 0 && high <= br.val {
					low := int64(0)
					if lowVal := arg(1); lowVal != nil {
						if low, ok = constantInt64ValueIR(lowVal); !ok {
							return int64BoolResult{high, true}
						}
						if low < 0 || low > high {
							return int64BoolResult{}
						}
					}
					return int64BoolResult{high - low, true}
				}
				return br
			case IROpPhi:
				var maximum int64
				hasBounded := false
				for _, edge := range inst.PhiEdges {
					ev := fn.Value(edge.Value)
					if isSelfShrinkingSubsequenceIR(ev, v, make(map[*ValueIR]bool)) {
						continue
					}
					er := rec(edge.Value)
					if !er.ok {
						return int64BoolResult{}
					}
					maximum = max(maximum, er.val)
					hasBounded = true
				}
				return int64BoolResult{maximum, hasBounded}
			}
		}
		return int64BoolResult{}
	})
	return r.val, r.ok
}

// isSelfShrinkingSubsequenceIR reports whether val is derived from targetPhi
// solely through IROpSlice (and nested IROpPhi of such slices), so len(val) <= len(targetPhi).
func isSelfShrinkingSubsequenceIR(val, targetPhi *ValueIR, _ map[*ValueIR]bool) bool {
	if val == nil || targetPhi == nil || val.Function == nil {
		return false
	}
	return mir.EvalValue(val.Function, val.ID, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if v == targetPhi {
			return true
		}
		if v.Def == nil {
			return false
		}
		if v.Def.Operation == IROpSlice && len(v.Def.Args) > 0 {
			return rec(v.Def.Args[0])
		}
		if v.Def.Operation == IROpPhi && len(v.Def.PhiEdges) > 0 {
			for _, edge := range v.Def.PhiEdges {
				if !rec(edge.Value) {
					return false
				}
			}
			return true
		}
		return false
	})
}

func boundedCallResultStringLengthIR(callee *FunctionIR, resultIndex int, arguments []ValueID, caller *FunctionIR, analysis *functionAnalysis, paramBounds map[*ValueIR]int64, rec func(ValueID) int64BoolResult) (int64, bool) {
	if callee == nil || caller == nil {
		return 0, false
	}
	var calleeParamBounds map[*ValueIR]int64
	if len(callee.Params) == len(arguments) {
		for index, paramID := range callee.Params {
			param := callee.Value(paramID)
			if param == nil {
				continue
			}
			var (
				length int64
				ok     bool
			)
			if isStringType(param.Type) {
				r := rec(arguments[index])
				length, ok = r.val, r.ok
			} else if _, isSlice := types.Unalias(param.Type).Underlying().(*types.Slice); isSlice {
				length, ok = boundedSliceLengthWithParamsIR(caller.Value(arguments[index]), analysis, paramBounds, nil)
			}
			if !ok {
				continue
			}
			if calleeParamBounds == nil {
				calleeParamBounds = make(map[*ValueIR]int64)
			}
			calleeParamBounds[param] = length
		}
	}
	var maximum int64
	returns := 0
	for _, block := range callee.Blocks {
		if len(block.Instructions) == 0 {
			continue
		}
		returned := block.Instructions[len(block.Instructions)-1]
		if returned.Operation != IROpReturn || resultIndex >= len(returned.Args) {
			continue
		}
		length, bounded := boundedStringLengthWithParamsIR(callee.Value(returned.Args[resultIndex]), nil, calleeParamBounds, nil)
		if !bounded {
			return 0, false
		}
		maximum = max(maximum, length)
		returns++
	}
	return maximum, returns != 0
}

func isCommCallIR(callee *FunctionIR, external *ExternalFunc, analysis *functionAnalysis) bool {
	if analysis == nil {
		return false
	}
	var object *types.Func
	var name string
	var signature *types.Signature
	if callee != nil {
		object = callee.Object
		name, signature = callee.Name, callee.Signature
	} else if external != nil {
		object, name, signature = external.Object, external.Name, external.Signature
	}
	if object == nil || signature == nil || signature.Recv() == nil || object.Pkg() == nil || object.Pkg().Path() != analysis.PackagePath {
		return false
	}
	receiver := types.Unalias(signature.Recv().Type())
	if name == "Bytes" {
		return isContextType(receiver, analysis.PackagePath, "Comm")
	}
	named, ok := receiver.(*types.Named)
	return name == "String" && ok && named.Obj().Name() == "Comm" && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == analysis.PackagePath
}

func exactStringLength(value *ValueIR) (int64, bool) {
	if value == nil || value.Function == nil || !isStringType(value.Type) {
		return 0, false
	}
	fn := value.Function
	r := mir.EvalValue(fn, value.ID, int64BoolResult{}, func(v *ValueIR, rec func(ValueID) int64BoolResult) int64BoolResult {
		if !isStringType(v.Type) {
			return int64BoolResult{}
		}
		if v.Kind == ValConst && v.Const != nil && v.Const.Kind() == constant.String {
			return int64BoolResult{int64(len(constant.StringVal(v.Const))), true}
		}
		if v.Kind != ValInstr || v.Def == nil {
			return int64BoolResult{}
		}
		inst := v.Def
		arg := func(i int) *ValueIR {
			if i < 0 || i >= len(inst.Args) {
				return nil
			}
			return fn.Value(inst.Args[i])
		}
		switch inst.Operation {
		case IROpConvert:
			src := arg(0)
			if src == nil {
				return int64BoolResult{}
			}
			if slice, ok := types.Unalias(src.Type).Underlying().(*types.Slice); ok && isByteType(slice.Elem()) {
				if layout, ok := staticSliceLayoutOfIR(fn, src, nil); ok {
					return int64BoolResult{layout.Length, true}
				}
			}
			if isInteger(src.Type) {
				if cp, ok := constantInt64ValueIR(src); ok {
					return int64BoolResult{int64(utf8RuneWidth(cp)), true}
				}
			}
		case IROpSlice:
			if len(inst.Args) == 0 {
				return int64BoolResult{}
			}
			br := rec(inst.Args[0])
			if !br.ok {
				return int64BoolResult{}
			}
			low, high := int64(0), br.val
			var ok bool
			if lv := arg(1); lv != nil {
				if low, ok = constantInt64ValueIR(lv); !ok {
					return int64BoolResult{}
				}
			}
			if hv := arg(2); hv != nil {
				if high, ok = constantInt64ValueIR(hv); !ok {
					return int64BoolResult{}
				}
			}
			if low >= 0 && high >= low && high <= br.val {
				return int64BoolResult{high - low, true}
			}
		case IROpBinOp:
			if inst.Token == token.ADD && len(inst.Args) >= 2 {
				l, r := rec(inst.Args[0]), rec(inst.Args[1])
				if l.ok && r.ok && l.val <= math.MaxInt64-r.val {
					return int64BoolResult{l.val + r.val, true}
				}
			}
		case IROpPhi:
			var length int64
			for i, edge := range inst.PhiEdges {
				er := rec(edge.Value)
				if !er.ok || (i != 0 && er.val != length) {
					return int64BoolResult{}
				}
				length = er.val
			}
			return int64BoolResult{length, len(inst.PhiEdges) != 0}
		}
		return int64BoolResult{}
	})
	return r.val, r.ok
}

func stringHasSafeReturnLifetime(value *ValueIR, _ map[*ValueIR]bool) bool {
	if value == nil || value.Function == nil || !isStringType(value.Type) {
		return false
	}
	fn := value.Function
	return mir.EvalValue(fn, value.ID, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if !isStringType(v.Type) {
			return false
		}
		if v.Kind == ValConst || v.Kind == ValParam {
			return true
		}
		if v.Kind != ValInstr || v.Def == nil {
			return false
		}
		switch v.Def.Operation {
		case IROpCall:
			return isUnsafeStringCallIR(v.Def.Call)
		case IROpSlice, IROpChangeType:
			return len(v.Def.Args) > 0 && rec(v.Def.Args[0])
		case IROpPhi:
			if len(v.Def.PhiEdges) == 0 {
				return false
			}
			for _, edge := range v.Def.PhiEdges {
				if edge.Value == v.ID {
					continue
				}
				if !rec(edge.Value) {
					return false
				}
			}
			return true
		}
		return false
	})
}

func stringSliceBoundsWithAnalysis(slice *InstructionIR, analysis *functionAnalysis) bool {
	if _, _, ok := stringSliceBounds(slice); ok {
		return true
	}
	if slice == nil || slice.Operation != IROpSlice || len(slice.Args) < 3 || slice.Block == nil || slice.Block.Function == nil {
		return false
	}
	fn := slice.Block.Function
	base := fn.Value(slice.Args[0])
	if base == nil || !isStringType(base.Type) {
		return false
	}
	if maxLen, bounded := boundedStringLengthIR(base, analysis, make(map[*ValueIR]bool)); !bounded {
		return false
	} else {
		if slice.Args[1] == NoValue && slice.Args[2] == NoValue {
			return true
		}
		lowConst, hasLowConst := int64(0), false
		highConst, hasHighConst := maxLen, false
		if slice.Args[1] != NoValue {
			lowConst, hasLowConst = constantInt64ValueIR(fn.Value(slice.Args[1]))
			if hasLowConst && lowConst < 0 {
				return false
			}
			if hasLowConst && lowConst > maxLen {
				if minLen, ok := dominatingStringLenLowerBoundIR(fn, slice, base.ID); !ok || minLen < lowConst {
					return false
				}
			}
		}
		if slice.Args[2] != NoValue {
			highConst, hasHighConst = constantInt64ValueIR(fn.Value(slice.Args[2]))
			if hasHighConst && highConst < 0 {
				return false
			}
			if hasHighConst && highConst > maxLen {
				if minLen, ok := dominatingStringLenLowerBoundIR(fn, slice, base.ID); !ok || minLen < highConst {
					return false
				}
			}
		}
		if hasLowConst && hasHighConst && lowConst > highConst {
			return false
		}
		// lowerStringSlice emits verifier-safe runtime bounds checks against
		// both len(base) and maxLen for dynamic string subslices.
		if maxLen >= 0 && maxLen <= math.MaxInt16 {
			return true
		}
	}
	// If slicing s[low:] with low proven in [0, len(s)-1] by a dominating
	// forward/reverse loop induction, 0 <= low < len(s) holds directly.
	if slice.Args[1] != NoValue && slice.Args[2] == NoValue {
		if state, ok := analysis.StateBeforeIR[slice]; ok {
			if _, ok := rangeIndexInductionRangeIR(fn, slice, base.ID, slice.Args[1], analysis, state); ok {
				return true
			}
		}
	}

	var state flowStateIR
	hasState := false
	if analysis != nil {
		state, hasState = analysis.StateBeforeIR[slice]
	}

	// Collect all len(base) ValueIDs in fn so dominating order facts
	// (e.g. len(base) >= len(prefix) or low <= len(base)) match any len(base).
	var lenBaseIDs []ValueID
	for _, blk := range fn.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst != nil && inst.Operation == IROpCall && inst.Call != nil &&
				inst.Call.Builtin == "len" && len(inst.Call.Args) == 1 && inst.Call.Args[0] == base.ID {
				lenBaseIDs = append(lenBaseIDs, inst.ID)
			}
		}
	}
	exactBaseLen, hasExactBaseLen := exactStringLength(base)

	rangeOf := func(id ValueID) integerRange {
		if id == NoValue {
			return integerRange{}
		}
		if c, ok := constantInt64ValueIR(fn.Value(id)); ok {
			return exactRange(c)
		}
		if analysis != nil {
			return analysis.RangeBeforeIR(slice, id)
		}
		return integerRange{}
	}

	proveNonNeg := func(id ValueID) bool {
		if id == NoValue {
			return true
		}
		val := fn.Value(id)
		if val == nil || !isInteger(val.Type) {
			return false
		}
		if c, ok := constantInt64ValueIR(val); ok {
			return c >= 0
		}
		if val.Def != nil && val.Def.Operation == IROpCall && val.Def.Call != nil && val.Def.Call.Builtin == "len" {
			return true
		}
		r := rangeOf(id)
		if r.IsNonNeg() {
			return true
		}
		if minVal, ok := dominatingVarLowerBoundIR(fn, slice, id); ok && minVal >= 0 {
			return true
		}
		return false
	}

	isLenOfBase := func(id ValueID) bool {
		for _, lb := range lenBaseIDs {
			if lb == id {
				return true
			}
		}
		return false
	}

	// proveLenArgLessEqualBase checks whether id == len(other) and a dominating
	// branch in fn calls a bool-returning function whose true return paths are
	// all guarded by len(paramBase) >= len(paramOther) (e.g. HasPrefix(s, p)).
	proveDominatingCalleeLenGuard := func(id ValueID) bool {
		val := fn.Value(id)
		if val == nil || val.Def == nil || val.Def.Operation != IROpCall || val.Def.Call == nil ||
			val.Def.Call.Builtin != "len" || len(val.Def.Call.Args) != 1 {
			return false
		}
		otherID := val.Def.Call.Args[0]
		if otherID == base.ID {
			return true
		}
		// Walk immediate dominators of slice.Block looking for a dominating
		// single-predecessor true-branch edge `if callee(base, other)` where
		// callee's true return requires len(paramBase) >= len(paramOther).
		cur := slice.Block
		for cur != nil && cur.Idom != nil {
			dom := cur.Idom
			if len(cur.Predecessors) == 1 && cur.Predecessors[0] == dom && len(dom.Instructions) > 0 {
				term := dom.Instructions[len(dom.Instructions)-1]
				if term.Operation == IROpIf && len(term.Args) == 1 && len(term.Targets) == 2 &&
					term.Targets[0] == cur && term.Targets[1] != cur {
					cond := fn.Value(term.Args[0])
					if cond != nil && cond.Def != nil && cond.Def.Operation == IROpCall && cond.Def.Call != nil &&
						cond.Def.Call.StaticCallee != nil {
						call := cond.Def.Call
						baseIdx, otherIdx := -1, -1
						for i, argID := range call.Args {
							if argID == base.ID {
								baseIdx = i
							}
							if argID == otherID {
								otherIdx = i
							}
						}
						if baseIdx >= 0 && otherIdx >= 0 && baseIdx != otherIdx &&
							calleeTrueRequiresParamLenGE(call.StaticCallee, baseIdx, otherIdx) {
							return true
						}
					}
				}
			}
			cur = dom
		}
		return false
	}

	proveLessEqualBaseLen := func(id ValueID) bool {
		if id == NoValue {
			return true
		}
		if c, ok := constantInt64ValueIR(fn.Value(id)); ok {
			if c == 0 {
				return true
			}
			if hasExactBaseLen && c <= exactBaseLen {
				return true
			}
			if minLen, ok := dominatingStringLenLowerBoundIR(fn, slice, base.ID); ok && c <= minLen {
				return true
			}
		}
		r := rangeOf(id)
		if hasExactBaseLen && r.IsInt64() && r.Max <= exactBaseLen {
			return true
		}
		if hasState {
			for _, lb := range lenBaseIDs {
				if orderedValueLessEqualIR(state, id, lb) {
					return true
				}
				if rangeLessEqualIR(r, rangeOf(lb)) {
					return true
				}
			}
		}
		// Also check if id is len(other) where another len(other) instruction has
		// a recorded order <= len(base) (SSA emits distinct len() calls per block).
		if val := fn.Value(id); val != nil && val.Def != nil && val.Def.Operation == IROpCall &&
			val.Def.Call != nil && val.Def.Call.Builtin == "len" && len(val.Def.Call.Args) == 1 {
			otherID := val.Def.Call.Args[0]
			if otherID == base.ID {
				return true
			}
			if hasState {
				for _, blk := range fn.Blocks {
					if blk == nil {
						continue
					}
					for _, inst := range blk.Instructions {
						if inst != nil && inst.Operation == IROpCall && inst.Call != nil &&
							inst.Call.Builtin == "len" && len(inst.Call.Args) == 1 && inst.Call.Args[0] == otherID {
							for _, lb := range lenBaseIDs {
								if orderedValueLessEqualIR(state, inst.ID, lb) {
									return true
								}
							}
						}
					}
				}
			}
			if proveDominatingCalleeLenGuard(id) {
				return true
			}
		}
		// Recognize len(base) - x when 0 <= x <= len(base) (e.g. s[:len(s)-len(suffix)]).
		if val := fn.Value(id); val != nil && val.Def != nil && val.Def.Operation == IROpBinOp &&
			val.Def.Token == token.SUB && len(val.Def.Args) == 2 && isLenOfBase(val.Def.Args[0]) {
			subtrahend := val.Def.Args[1]
			if proveNonNeg(subtrahend) {
				return true
			}
		}
		// Rule B4: direct dominating strict bound id < len(base) or id <= len(base)-1.
		if dominatingStringIndexStrictLessLenIR(fn, slice, base.ID, id) {
			return true
		}
		// Rule B4: x + 1 <= len(base) when x < len(base) (e.g. io/fs.ValidPath s[i+1:],
		// strings.TrimSpace s[:hi+1], net/http.ParseHTTPVersion vers[dot+1:]).
		if val := fn.Value(id); val != nil && val.Def != nil && val.Def.Operation == IROpBinOp &&
			val.Def.Token == token.ADD && len(val.Def.Args) == 2 {
			var xID ValueID
			var k int64
			hasK := false
			if c, ok := constantInt64ValueIR(fn.Value(val.Def.Args[1])); ok && c == 1 {
				xID, k, hasK = val.Def.Args[0], c, true
			} else if c, ok := constantInt64ValueIR(fn.Value(val.Def.Args[0])); ok && c == 1 {
				xID, k, hasK = val.Def.Args[1], c, true
			}
			if hasK && k == 1 && dominatingStringIndexStrictLessLenIR(fn, slice, base.ID, xID) {
				return true
			}
		}
		return false
	}

	proveNonNegWithSub := func(id ValueID) bool {
		if proveNonNeg(id) {
			return true
		}
		if val := fn.Value(id); val != nil && val.Def != nil && val.Def.Operation == IROpBinOp &&
			val.Def.Token == token.SUB && len(val.Def.Args) == 2 && isLenOfBase(val.Def.Args[0]) {
			return proveLessEqualBaseLen(val.Def.Args[1])
		}
		return false
	}

	proveLessEqual := func(leftID, rightID ValueID) bool {
		if leftID == NoValue || rightID == NoValue || leftID == rightID {
			return true
		}
		if c, ok := constantInt64ValueIR(fn.Value(leftID)); ok {
			if c == 0 {
				return proveNonNegWithSub(rightID)
			}
			if minRight, ok := dominatingVarLowerBoundIR(fn, slice, rightID); ok && c <= minRight {
				return true
			}
		}
		if hasState && orderedValueLessEqualIR(state, leftID, rightID) {
			return true
		}
		return rangeLessEqualIR(rangeOf(leftID), rangeOf(rightID))
	}

	lowID, highID := slice.Args[1], slice.Args[2]
	if !proveNonNegWithSub(lowID) || !proveNonNegWithSub(highID) {
		return false
	}
	if !proveLessEqualBaseLen(lowID) || !proveLessEqualBaseLen(highID) {
		return false
	}
	if lowID != NoValue && highID != NoValue && !proveLessEqual(lowID, highID) {
		return false
	}
	return true
}

// calleeTrueRequiresParamLenGE reports whether every block in callee that can
// return true is dominated by a comparison proving len(params[a]) >= len(params[b]).
func calleeTrueRequiresParamLenGE(callee *FunctionIR, aIdx, bIdx int) bool {
	if callee == nil || aIdx < 0 || bIdx < 0 || aIdx >= len(callee.Params) || bIdx >= len(callee.Params) {
		return false
	}
	paramA, paramB := callee.Params[aIdx], callee.Params[bIdx]
	isLenOf := func(id, target ValueID) bool {
		v := callee.Value(id)
		return v != nil && v.Def != nil && v.Def.Operation == IROpCall &&
			v.Def.Call != nil && v.Def.Call.Builtin == "len" && len(v.Def.Call.Args) == 1 &&
			v.Def.Call.Args[0] == target
	}
	// Check whether a single-predecessor branch edge dom -> child proves
	// len(paramA) >= len(paramB) with no alternative reconverging path.
	branchProvesGE := func(dom, child *BlockIR) bool {
		if dom == nil || child == nil || len(child.Predecessors) != 1 || child.Predecessors[0] != dom || len(dom.Instructions) == 0 {
			return false
		}
		term := dom.Instructions[len(dom.Instructions)-1]
		if term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 || term.Targets[0] == term.Targets[1] {
			return false
		}
		cond := callee.Value(term.Args[0])
		if cond == nil || cond.Def == nil || cond.Def.Operation != IROpBinOp || len(cond.Def.Args) != 2 {
			return false
		}
		op := cond.Def.Token
		if term.Targets[1] == child {
			op = inverseComparison(op)
		} else if term.Targets[0] != child {
			return false
		}
		x, y := cond.Def.Args[0], cond.Def.Args[1]
		switch op {
		case token.GEQ, token.GTR:
			return isLenOf(x, paramA) && isLenOf(y, paramB)
		case token.LEQ, token.LSS:
			return isLenOf(x, paramB) && isLenOf(y, paramA)
		}
		return false
	}
	blockGuarded := func(blk *BlockIR) bool {
		cur := blk
		for cur != nil && cur.Idom != nil {
			if branchProvesGE(cur.Idom, cur) {
				return true
			}
			cur = cur.Idom
		}
		return false
	}
	checked := false
	for _, blk := range callee.Blocks {
		if blk == nil || len(blk.Instructions) == 0 {
			continue
		}
		term := blk.Instructions[len(blk.Instructions)-1]
		if term.Operation != IROpReturn || len(term.Args) != 1 {
			continue
		}
		ret := callee.Value(term.Args[0])
		if ret == nil {
			return false
		}
		// Constant false return needs no guard.
		if ret.Kind == ValConst && ret.Const != nil && ret.Const.Kind() == constant.Bool && !constant.BoolVal(ret.Const) {
			continue
		}
		// Phi returning bool: every non-false incoming edge must be guarded.
		if ret.Def != nil && ret.Def.Operation == IROpPhi {
			for _, edge := range ret.Def.PhiEdges {
				ev := callee.Value(edge.Value)
				if ev != nil && ev.Kind == ValConst && ev.Const != nil && ev.Const.Kind() == constant.Bool && !constant.BoolVal(ev.Const) {
					continue
				}
				checked = true
				if !blockGuarded(edge.Pred) {
					return false
				}
			}
			continue
		}
		checked = true
		if !blockGuarded(blk) {
			return false
		}
	}
	return checked
}

func stringSliceBounds(slice *InstructionIR) (low, high int64, ok bool) {
	if slice == nil || slice.Operation != IROpSlice || len(slice.Args) < 3 || slice.Block == nil || slice.Block.Function == nil {
		return 0, 0, false
	}
	base := slice.Block.Function.Value(slice.Args[0])
	if base == nil || !isStringType(base.Type) {
		return 0, 0, false
	}
	if slice.Args[1] == NoValue && slice.Args[2] == NoValue {
		return 0, 0, true
	}
	length, exact := exactStringLength(base)
	if !exact {
		return 0, 0, false
	}
	low, high = 0, length
	if slice.Args[1] != NoValue {
		low, ok = constantInt64ValueIR(slice.Block.Function.Value(slice.Args[1]))
		if !ok {
			return 0, 0, false
		}
	}
	if slice.Args[2] != NoValue {
		high, ok = constantInt64ValueIR(slice.Block.Function.Value(slice.Args[2]))
		if !ok {
			return 0, 0, false
		}
	}
	return low, high, low >= 0 && low <= high && high <= length
}

func utf8RuneWidth(value int64) int {
	if value < 0 || value > 0x10ffff || value >= 0xd800 && value <= 0xdfff {
		return 3
	}
	switch {
	case value < 0x80:
		return 1
	case value < 0x800:
		return 2
	case value < 0x10000:
		return 3
	default:
		return 4
	}
}

func boundedSliceLengthIR(value *ValueIR, analysis *functionAnalysis, _ map[*ValueIR]bool) (int64, bool) {
	return boundedSliceLengthWithParamsIR(value, analysis, nil, nil)
}

func boundedSliceLengthWithParamsIR(value *ValueIR, analysis *functionAnalysis, paramBounds map[*ValueIR]int64, _ map[*ValueIR]bool) (int64, bool) {
	if value == nil || value.ID == NoValue || value.Function == nil {
		return 0, false
	}
	fn := value.Function
	r := mir.EvalValue(fn, value.ID, int64BoolResult{}, func(v *ValueIR, rec func(ValueID) int64BoolResult) int64BoolResult {
		if v.IsNil() {
			if _, ok := types.Unalias(v.Type).Underlying().(*types.Slice); ok {
				return int64BoolResult{0, true}
			}
		}
		if v.Kind == ValParam && paramBounds != nil {
			if maximum, ok := paramBounds[v]; ok {
				return int64BoolResult{maximum, true}
			}
		}
		if analysis != nil {
			if _, info, ok := mir.RodataSliceGlobalForValue(fn, v, analysis.Globals); ok {
				return int64BoolResult{info.Length, true}
			}
			if _, ssInfo, ok := mir.RodataStringSliceGlobalForValue(fn, v, analysis.Globals); ok {
				return int64BoolResult{int64(len(ssInfo.Elems)), true}
			}
			if _, spInfo, ok := mir.RodataStructPtrSliceGlobalForValue(fn, v, analysis.Globals); ok {
				return int64BoolResult{int64(len(spInfo.Elems)), true}
			}
		}
		if layout, ok := staticSliceLayoutOfIR(fn, v, nil); ok {
			return int64BoolResult{layout.Length, true}
		}
		if v.Kind != ValInstr || v.Def == nil {
			if v.Kind == ValParam && analysis != nil {
				if proof, ok := analysis.ParameterSliceProofsIR[v]; ok && proof.Length.IsInt64() && proof.Length.Max >= 0 {
					return int64BoolResult{proof.Length.Max, true}
				}
			}
			return int64BoolResult{}
		}
		inst := v.Def
		if inst.Operation == IROpChangeType && len(inst.Args) > 0 {
			if types.Identical(types.Unalias(v.Type).Underlying(), types.Unalias(fn.Value(inst.Args[0]).Type).Underlying()) {
				return rec(inst.Args[0])
			}
		}
		if paramBounds != nil && inst.Operation == IROpSlice && len(inst.Args) > 0 {
			if br := rec(inst.Args[0]); br.ok {
				return br
			}
		}
		if analysis != nil {
			if inst.Operation == IROpMakeSlice {
				if maximum, ok := analysis.MakeSliceBoundsIR[inst]; ok {
					return int64BoolResult{maximum, true}
				}
				if len(inst.Args) > 1 {
					if capacity, ok := constantInt64ValueIR(fn.Value(inst.Args[1])); ok && capacity >= 0 {
						return int64BoolResult{capacity, true}
					}
				}
			}
			if inst.Operation == IROpCall && inst.Call != nil && isCommCallIR(inst.Call.StaticCallee, inst.Call.StaticExt, analysis) {
				return int64BoolResult{16, true}
			}
			if proof, ok := analysis.DynamicSliceBoundsIR[inst]; ok && proof.Length.IsInt64() && !proof.Length.IsEmpty() && proof.Length.Max >= 0 {
				return int64BoolResult{proof.Length.Max, true}
			}
			if proof, ok := analysis.DynamicAppendBoundsIR[inst]; ok && proof.Result.Length.IsInt64() && !proof.Result.Length.IsEmpty() && proof.Result.Length.Max >= 0 {
				return int64BoolResult{proof.Result.Length.Max, true}
			}
			if proof, ok := analysis.DynamicPhiSlicesIR[inst]; ok && proof.Length.IsInt64() && !proof.Length.IsEmpty() && proof.Length.Max >= 0 {
				return int64BoolResult{proof.Length.Max, true}
			}
		}
		if inst.Operation == IROpPhi && len(inst.PhiEdges) > 0 && (paramBounds != nil || analysis != nil) {
			var maximum int64
			hasBounded := false
			for _, edge := range inst.PhiEdges {
				ev := fn.Value(edge.Value)
				if isSelfShrinkingSubsequenceIR(ev, v, make(map[*ValueIR]bool)) {
					continue
				}
				er := rec(edge.Value)
				if !er.ok {
					return int64BoolResult{}
				}
				maximum = max(maximum, er.val)
				hasBounded = true
			}
			if hasBounded {
				return int64BoolResult{maximum, true}
			}
		}
		return int64BoolResult{}
	})
	return r.val, r.ok
}

func byteSliceBackingIsProven(value *ValueIR, analysis *functionAnalysis) bool {
	if value == nil {
		return false
	}
	if value.IsNil() {
		_, ok := types.Unalias(value.Type).Underlying().(*types.Slice)
		return ok
	}
	if _, ok := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool)); ok {
		return true
	}
	if analysis == nil || value.Kind != ValInstr || value.Def == nil {
		if analysis != nil && value.Kind == ValParam {
			_, ok := analysis.ParameterSliceProofsIR[value]
			return ok
		}
		return false
	}
	instruction := value.Def
	switch instruction.Operation {
	case IROpMakeSlice:
		_, ok := analysis.MakeSliceBoundsIR[instruction]
		return ok
	case IROpSlice:
		_, ok := analysis.DynamicSliceBoundsIR[instruction]
		return ok
	case IROpCall:
		if instruction.Call == nil {
			return false
		}
		if _, ok := analysis.DynamicAppendBoundsIR[instruction]; ok {
			return true
		}
		if isCommCallIR(instruction.Call.StaticCallee, instruction.Call.StaticExt, analysis) {
			return true
		}
		return false
	case IROpPhi:
		_, ok := analysis.DynamicPhiSlicesIR[instruction]
		return ok
	case IROpChangeType:
		if len(instruction.Args) == 0 {
			return false
		}
		source := value.Function.Value(instruction.Args[0])
		if source != nil && types.Identical(types.Unalias(value.Type).Underlying(), types.Unalias(source.Type).Underlying()) {
			return byteSliceBackingIsProven(source, analysis)
		}
		return false
	case IROpConvert:
		if len(instruction.Args) == 0 {
			return false
		}
		source := value.Function.Value(instruction.Args[0])
		return source != nil && isStringType(source.Type) && isByteSliceType(value.Type) && boundedStringValueIR(source, analysis)
	}
	return false
}

func isLenOfStringIR(fn *FunctionIR, id, baseID ValueID) bool {
	if fn == nil || id == NoValue || baseID == NoValue {
		return false
	}
	val := fn.Value(id)
	return val != nil && val.Def != nil && val.Def.Operation == IROpCall &&
		val.Def.Call != nil && val.Def.Call.Builtin == "len" &&
		len(val.Def.Call.Args) == 1 && val.Def.Call.Args[0] == baseID
}

// dominatingStringLenLowerBoundIR implements Rule B3: walks immediate dominators
// of inst.Block for single-predecessor If edges proving len(base) >= k
// (e.g. utf8.ValidString's `len(s) >= 8` / `!(len(s) < 8)` guards).
func dominatingStringLenLowerBoundIR(fn *FunctionIR, inst *InstructionIR, baseID ValueID) (int64, bool) {
	if fn == nil || inst == nil || inst.Block == nil || baseID == NoValue {
		return 0, false
	}
	var best int64
	found := false
	record := func(minLen int64) {
		if !found || minLen > best {
			best = minLen
			found = true
		}
	}
	cur := inst.Block
	for cur != nil && cur.Idom != nil {
		dom := cur.Idom
		if len(cur.Predecessors) == 1 && cur.Predecessors[0] == dom && len(dom.Instructions) > 0 {
			term := dom.Instructions[len(dom.Instructions)-1]
			if term.Operation == IROpIf && len(term.Args) == 1 && len(term.Targets) == 2 && term.Targets[0] != term.Targets[1] {
				taken := term.Targets[0] == cur
				if !taken && term.Targets[1] != cur {
					cur = dom
					continue
				}
				cond := fn.Value(term.Args[0])
				if cond != nil && cond.Def != nil && cond.Def.Operation == IROpBinOp && len(cond.Def.Args) == 2 {
					lhs, rhs := cond.Def.Args[0], cond.Def.Args[1]
					tok := cond.Def.Token
					if isLenOfStringIR(fn, lhs, baseID) {
						if k, ok := constantInt64ValueIR(fn.Value(rhs)); ok {
							switch {
							case taken && (tok == token.GEQ || tok == token.EQL), !taken && tok == token.LSS:
								record(k)
							case taken && tok == token.GTR, !taken && tok == token.LEQ:
								record(k + 1)
							}
						}
					} else if isLenOfStringIR(fn, rhs, baseID) {
						if k, ok := constantInt64ValueIR(fn.Value(lhs)); ok {
							switch {
							case taken && (tok == token.LEQ || tok == token.EQL), !taken && tok == token.GTR:
								record(k)
							case taken && tok == token.LSS, !taken && tok == token.GEQ:
								record(k + 1)
							}
						}
					}
				}
			}
		}
		cur = dom
	}
	return best, found
}

// dominatingVarLowerBoundIR walks immediate dominators of inst.Block for
// single-predecessor If edges proving varID >= k (e.g. !(dot <= 5) -> dot >= 6
// in net/http.ParseHTTPVersion).
func dominatingVarLowerBoundIR(fn *FunctionIR, inst *InstructionIR, varID ValueID) (int64, bool) {
	if fn == nil || inst == nil || inst.Block == nil || varID == NoValue {
		return 0, false
	}
	var best int64
	found := false
	record := func(minVal int64) {
		if !found || minVal > best {
			best = minVal
			found = true
		}
	}
	cur := inst.Block
	for cur != nil && cur.Idom != nil {
		dom := cur.Idom
		if len(cur.Predecessors) == 1 && cur.Predecessors[0] == dom && len(dom.Instructions) > 0 {
			term := dom.Instructions[len(dom.Instructions)-1]
			if term.Operation == IROpIf && len(term.Args) == 1 && len(term.Targets) == 2 && term.Targets[0] != term.Targets[1] {
				taken := term.Targets[0] == cur
				if !taken && term.Targets[1] != cur {
					cur = dom
					continue
				}
				cond := fn.Value(term.Args[0])
				if cond != nil && cond.Def != nil && cond.Def.Operation == IROpBinOp && len(cond.Def.Args) == 2 {
					lhs, rhs := cond.Def.Args[0], cond.Def.Args[1]
					tok := cond.Def.Token
					if lhs == varID {
						if k, ok := constantInt64ValueIR(fn.Value(rhs)); ok {
							switch {
							case taken && (tok == token.GEQ || tok == token.EQL), !taken && tok == token.LSS:
								record(k)
							case taken && tok == token.GTR, !taken && tok == token.LEQ:
								record(k + 1)
							}
						}
					} else if rhs == varID {
						if k, ok := constantInt64ValueIR(fn.Value(lhs)); ok {
							switch {
							case taken && (tok == token.LEQ || tok == token.EQL), !taken && tok == token.GTR:
								record(k)
							case taken && tok == token.LSS, !taken && tok == token.GEQ:
								record(k + 1)
							}
						}
					}
				}
			}
		}
		cur = dom
	}
	return best, found
}

// isCountdownFromLenMinusOneIR recognizes Rule B2/B4 countdown cursors such as
// strings.TrimSpace's `hi := len(s) - 1; for hi >= 0; hi--`, where hi <= len(s)-1
// holds on every iteration.
func isCountdownFromLenMinusOneIR(fn *FunctionIR, baseID, idxID ValueID) bool {
	val := fn.Value(idxID)
	if val == nil || val.Def == nil {
		return false
	}
	// Direct `len(base) - 1`.
	if val.Def.Operation == IROpBinOp && val.Def.Token == token.SUB && len(val.Def.Args) == 2 {
		if isLenOfStringIR(fn, val.Def.Args[0], baseID) {
			if c, ok := constantInt64ValueIR(fn.Value(val.Def.Args[1])); ok && c >= 1 {
				return true
			}
		}
		return false
	}
	if val.Def.Operation != IROpPhi || len(val.Def.PhiEdges) < 2 {
		return false
	}
	hasInit := false
	for _, edge := range val.Def.PhiEdges {
		ev := fn.Value(edge.Value)
		if ev == nil || ev.Def == nil {
			return false
		}
		if ev.Def.Operation == IROpBinOp && ev.Def.Token == token.SUB && len(ev.Def.Args) == 2 {
			if isLenOfStringIR(fn, ev.Def.Args[0], baseID) {
				if c, ok := constantInt64ValueIR(fn.Value(ev.Def.Args[1])); ok && c >= 1 {
					hasInit = true
					continue
				}
			}
			if ev.Def.Args[0] == idxID {
				if c, ok := constantInt64ValueIR(fn.Value(ev.Def.Args[1])); ok && c >= 1 {
					continue
				}
			}
		}
		return false
	}
	return hasInit
}

// dominatingStringIndexStrictLessLenIR implements Rule B4: proves idxID < len(base)
// (so idxID + 1 <= len(base)) from:
//   - dominating `idxID < len(base)` or `!(idxID >= len(base))`
//   - dominating `idxID != len(base)` or `!(idxID == len(base))` (e.g. io/fs.ValidPath)
//   - dominating `idxID + 1 < len(base)` or `!(idxID + 1 >= len(base))` (e.g. net/http.ParseHTTPVersion)
//   - countdown loop `hi := len(s) - 1; for hi >= 0; hi--` (e.g. strings.TrimSpace)
func dominatingStringIndexStrictLessLenIR(fn *FunctionIR, inst *InstructionIR, baseID, idxID ValueID) bool {
	if fn == nil || inst == nil || inst.Block == nil || baseID == NoValue || idxID == NoValue {
		return false
	}
	if isCountdownFromLenMinusOneIR(fn, baseID, idxID) {
		return true
	}
	isIdxOrIdxPlusK := func(id ValueID) (isPlus, ok bool) {
		if id == idxID {
			return false, true
		}
		v := fn.Value(id)
		if v != nil && v.Def != nil && v.Def.Operation == IROpBinOp && v.Def.Token == token.ADD && len(v.Def.Args) == 2 {
			if v.Def.Args[0] == idxID {
				if c, ok := constantInt64ValueIR(fn.Value(v.Def.Args[1])); ok && c >= 1 {
					return true, true
				}
			}
			if v.Def.Args[1] == idxID {
				if c, ok := constantInt64ValueIR(fn.Value(v.Def.Args[0])); ok && c >= 1 {
					return true, true
				}
			}
		}
		return false, false
	}
	cur := inst.Block
	for cur != nil && cur.Idom != nil {
		dom := cur.Idom
		if len(cur.Predecessors) == 1 && cur.Predecessors[0] == dom && len(dom.Instructions) > 0 {
			term := dom.Instructions[len(dom.Instructions)-1]
			if term.Operation == IROpIf && len(term.Args) == 1 && len(term.Targets) == 2 && term.Targets[0] != term.Targets[1] {
				taken := term.Targets[0] == cur
				if !taken && term.Targets[1] != cur {
					cur = dom
					continue
				}
				cond := fn.Value(term.Args[0])
				if cond != nil && cond.Def != nil && cond.Def.Operation == IROpBinOp && len(cond.Def.Args) == 2 {
					lhs, rhs := cond.Def.Args[0], cond.Def.Args[1]
					tok := cond.Def.Token
					if isPlus, ok := isIdxOrIdxPlusK(lhs); ok && isLenOfStringIR(fn, rhs, baseID) {
						switch {
						case taken && tok == token.LSS, !taken && tok == token.GEQ:
							return true
						case isPlus && (taken && tok == token.LEQ || !taken && tok == token.GTR):
							return true
						case !isPlus && (taken && tok == token.NEQ || !taken && tok == token.EQL):
							return true
						}
					} else if isPlus, ok := isIdxOrIdxPlusK(rhs); ok && isLenOfStringIR(fn, lhs, baseID) {
						switch {
						case taken && tok == token.GTR, !taken && tok == token.LEQ:
							return true
						case isPlus && (taken && tok == token.GEQ || !taken && tok == token.LSS):
							return true
						case !isPlus && (taken && tok == token.NEQ || !taken && tok == token.EQL):
							return true
						}
					}
				}
			}
		}
		cur = dom
	}
	return false
}

func boundedByteSliceLengthIR(value *ValueIR, analysis *functionAnalysis, _ map[*ValueIR]bool) (int64, bool) {
	if value == nil || value.Function == nil {
		return 0, false
	}
	fn := value.Function
	r := mir.EvalValue(fn, value.ID, int64BoolResult{}, func(v *ValueIR, rec func(ValueID) int64BoolResult) int64BoolResult {
		if v.IsNil() {
			if _, ok := types.Unalias(v.Type).Underlying().(*types.Slice); ok {
				return int64BoolResult{0, true}
			}
		}
		if v.Kind == ValInstr && v.Def != nil {
			switch v.Def.Operation {
			case IROpConvert:
				if len(v.Def.Args) == 1 {
					if src := fn.Value(v.Def.Args[0]); src != nil && isStringType(src.Type) && isByteSliceType(v.Type) {
						n, ok := boundedStringLengthIR(src, analysis, nil)
						return int64BoolResult{n, ok}
					}
				}
			case IROpCall:
				if v.Def.Call != nil && len(v.Def.Call.Args) == 2 {
					if op, ok := ResolveByteSliceOperationIR(v.Def.Call.ExternalFunction()); ok && op == ByteSliceTrim {
						return rec(v.Def.Call.Args[0])
					}
				}
			case IROpPhi:
				if analysis != nil {
					if proof, ok := analysis.DynamicPhiSlicesIR[v.Def]; ok && proof.Length.IsInt64() && proof.Length.Max >= 0 {
						return int64BoolResult{proof.Length.Max, true}
					}
					if len(v.Def.PhiEdges) != 0 {
						var maximum int64
						for _, edge := range v.Def.PhiEdges {
							er := rec(edge.Value)
							if !er.ok {
								return int64BoolResult{}
							}
							maximum = max(maximum, er.val)
						}
						return int64BoolResult{maximum, true}
					}
					return int64BoolResult{}
				}
			}
		}
		n, ok := boundedSliceLengthIR(v, analysis, nil)
		return int64BoolResult{n, ok}
	})
	return r.val, r.ok
}

func SliceFeedsStringConversionIR(value *ValueIR) bool { return sliceFeedsStringConversionIR(value) }

func StaticSliceLayoutOfIR(function *FunctionIR, value *ValueIR, visiting map[ValueID]bool) (StaticSliceLayout, bool) {
	return staticSliceLayoutOfIR(function, value, visiting)
}

func StaticAppendLayoutForLowerIR(function *FunctionIR, call *InstructionIR) (StaticAppendLayoutIR, bool) {
	return staticAppendLayoutForLowerIR(function, call)
}

func StaticSequenceLengthIR(function *FunctionIR, value *ValueIR, builtin string) (int64, bool) {
	return staticSequenceLengthIR(function, value, builtin)
}

func DynamicSliceProofForValueIR(value *ValueIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	return dynamicSliceProofForValueIR(value, analysis)
}

func LocalStackPointerFactIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool) (pointerFactIR, bool) {
	return localStackPointerFactIR(value, at, analysis, visiting)
}

func LocalSliceMemoryLayoutOfIR(value *ValueIR, analysis *functionAnalysis, sizes types.Sizes) (LocalSliceMemoryLayoutIR, bool) {
	return localSliceMemoryLayoutOfIR(value, analysis, sizes)
}

func CopySliceLayoutOfIR(value *ValueIR, analysis *functionAnalysis, sizes types.Sizes) (LocalSliceMemoryLayoutIR, bool) {
	return copySliceLayoutOfIR(value, analysis, sizes)
}

func CopySliceLayoutsOfIR(call *InstructionIR, analysis *functionAnalysis) (LocalSliceMemoryLayoutIR, LocalSliceMemoryLayoutIR, bool) {
	return copySliceLayoutsOfIR(call, analysis)
}

// PacketDynptrCopyAllowedIR reports whether copy(dst, src) operates on two
// byte slices backed by the writable packet context (allowing overlapping
// memmove via bpf_dynptr_copy or bounded packet move).
func PacketDynptrCopyAllowedIR(call *InstructionIR, analysis *functionAnalysis) bool {
	if call == nil || call.Call == nil || len(call.Call.Args) != 2 || analysis == nil || call.Block == nil || call.Block.Function == nil {
		return false
	}
	fn := call.Block.Function
	dst, src := fn.Value(call.Call.Args[0]), fn.Value(call.Call.Args[1])
	if dst == nil || src == nil || !isByteSliceType(dst.Type) || !isByteSliceType(src.Type) {
		return false
	}
	dstView, dstOK := analysisPacketViewForIR(analysis, dst.ID)
	srcView, srcOK := analysisPacketViewForIR(analysis, src.ID)
	return dstOK && srcOK && dstView.Region == regionPacketRW &&
		(srcView.Region == regionPacketRW || srcView.Region == regionPacketRO)
}

// PacketDynptrClearAllowedIR reports whether clear(buf) operates on a writable
// packet-backed byte slice.
func PacketDynptrClearAllowedIR(call *InstructionIR, analysis *functionAnalysis) bool {
	if call == nil || call.Call == nil || len(call.Call.Args) != 1 || analysis == nil || call.Block == nil || call.Block.Function == nil {
		return false
	}
	arg := call.Block.Function.Value(call.Call.Args[0])
	if arg == nil || !isByteSliceType(arg.Type) {
		return false
	}
	view, ok := analysisPacketViewForIR(analysis, arg.ID)
	return ok && view.Region == regionPacketRW
}

// IsXDPDataFieldAddrIR reports whether id is FieldAddr(&ctx.Data) on the entry
// *ruraq.XDP context parameter.
func IsXDPDataFieldAddrIR(fn *FunctionIR, id ValueID, packagePath string) bool {
	if fn == nil || len(fn.Params) == 0 {
		return false
	}
	v := fn.Value(id)
	if v == nil || v.Def == nil || v.Def.Operation != IROpFieldAddr || v.Def.FieldIdx != 0 || len(v.Def.Args) != 1 {
		return false
	}
	base := unwrapEmbeddedContextArgIR(fn, fn.Value(v.Def.Args[0]), packagePath)
	return base != nil && base.ID == fn.Params[0] && isContextType(base.Type, packagePath, "XDP")
}

// StringFactsIR records statically proven properties of a Go string value so
// kernel string kfuncs are only emitted when 1:1 Go equivalence is guaranteed.
type StringFactsIR struct {
	IsConstRodata   bool
	ProvablyNULFree bool
	ProvablyASCII   bool
	ExactLen        int64
}

// StringFactsOfIR returns conservative static facts for value id. Dynamic
// strings always report ProvablyNULFree=false and ProvablyASCII=false.
func StringFactsOfIR(fn *FunctionIR, id ValueID) StringFactsIR {
	if fn == nil {
		return StringFactsIR{ExactLen: -1}
	}
	v := fn.Value(id)
	if v == nil || v.Kind != ValConst || v.Const == nil || v.Const.Kind() != constant.String {
		return StringFactsIR{ExactLen: -1}
	}
	s := constant.StringVal(v.Const)
	ascii := true
	nulFree := true
	for i := 0; i < len(s); i++ {
		if s[i] == 0 {
			nulFree = false
		}
		if s[i] >= 0x80 {
			ascii = false
		}
	}
	return StringFactsIR{
		IsConstRodata:   true,
		ProvablyNULFree: nulFree,
		ProvablyASCII:   ascii,
		ExactLen:        int64(len(s)),
	}
}

// packetLenRelativeSubIR recognizes `len(base) - k` (or `len(base)`) where k >= 0
// is a compile-time constant, returning k.
func packetLenRelativeSubIR(fn *FunctionIR, exprID, baseID ValueID, localPackets map[ValueID]PacketView) (int64, bool) {
	samePacketBase := func(argID ValueID) bool {
		if argID == baseID {
			return true
		}
		v1, ok1 := localPackets[argID]
		v2, ok2 := localPackets[baseID]
		return ok1 && ok2 && v1.Root == v2.Root && v1.Start == v2.Start && v1.End == v2.End && v1.TailTrim == v2.TailTrim
	}
	v := fn.Value(exprID)
	if v == nil || v.Kind != ValInstr || v.Def == nil {
		return 0, false
	}
	inst := v.Def
	if inst.Operation == IROpCall && inst.Call != nil && inst.Call.Builtin == "len" && len(inst.Call.Args) == 1 && samePacketBase(inst.Call.Args[0]) {
		return 0, true
	}
	if inst.Operation == IROpBinOp && inst.Token == token.SUB && len(inst.Args) == 2 {
		lhs := fn.Value(inst.Args[0])
		if lhs != nil && lhs.Kind == ValInstr && lhs.Def != nil &&
			lhs.Def.Operation == IROpCall && lhs.Def.Call != nil && lhs.Def.Call.Builtin == "len" &&
			len(lhs.Def.Call.Args) == 1 && samePacketBase(lhs.Def.Call.Args[0]) {
			if k, ok := constantInt64IR(fn, inst.Args[1]); ok && k >= 0 {
				return k, true
			}
		}
	}
	return 0, false
}

func ProvenanceForValueIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis) mir.MemProvenance {
	return provenanceForValueIR(value, at, analysis)
}

func MakeSliceCapacityBoundIR(fn *FunctionIR, id ValueID, analysis *functionAnalysis, state flowStateIR, seen map[ValueID]bool) (int64, bool) {
	return makeSliceCapacityBoundIR(fn, id, analysis, state, seen)
}

func BoundedStringLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return boundedStringLengthIR(value, analysis, seen)
}

func BoundedSliceLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return boundedSliceLengthIR(value, analysis, seen)
}

func BoundedByteSliceLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return boundedByteSliceLengthIR(value, analysis, seen)
}

func ByteSliceBackingIsProven(value *ValueIR, analysis *functionAnalysis) bool {
	return byteSliceBackingIsProven(value, analysis)
}

func StringHasSafeReturnLifetime(value *ValueIR, seen map[*ValueIR]bool) bool {
	return stringHasSafeReturnLifetime(value, seen)
}

func asmSize(size int) asm.Size {
	switch size {
	case 1:
		return asm.Byte
	case 2:
		return asm.Half
	case 4:
		return asm.Word
	default:
		return asm.DWord
	}
}

func structOffsets(structure *types.Struct, sizes types.Sizes) []int64 {
	return sizes.Offsetsof(structFields(structure))
}

func goMapSemanticErrorIR(function *FunctionIR, position token.Pos, reason rejectionReason, message string) error {
	if function != nil && function.Source != nil && function.Source.Fset != nil {
		return semanticError(function.Source.Fset, position, reason, message)
	}
	return FormatError("ruraq: %v: %s", reason, message)
}

func isDescriptorSliceElement(elem types.Type) bool {
	return isStringType(elem) || isByteSliceType(elem)
}

func DominatingStringLenLowerBoundIR(fn *FunctionIR, inst *InstructionIR, baseID ValueID) (int64, bool) {
	return dominatingStringLenLowerBoundIR(fn, inst, baseID)
}

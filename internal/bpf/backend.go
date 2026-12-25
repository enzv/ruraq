// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"encoding/binary"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"hash/fnv"
	"io"
	"math"
	"math/big"
	"path/filepath"
	"sort"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
)

// Package-internal aliases to diag, isa, obj, and mir so lowering files
// migrated from package internal can reference IR and plan types directly.
type (
	diagnosticError = diag.Error

	callConvention       = isa.CallConvention
	VerifierPointerClass = isa.VerifierPointerClass
	bpfRegAttr           = isa.RegAttr
	insnAttr             = isa.InsnAttr

	SlogField          = obj.SlogField
	SlogSite           = obj.SlogSite
	rodataBuilder      = obj.RodataBuilder
	coreRelocation     = obj.CORERelocation
	kernelProjection   = obj.KernelProjection
	objectDataSection  = obj.DataSection
	objectDataVariable = obj.DataVariable

	memProvenance           = mir.MemProvenance
	SourcePackage           = mir.SourcePackage
	sourcePackage           = mir.SourcePackage
	sourcePackageMap        = map[*types.Package]*mir.SourcePackage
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
	MemoryRef               = mir.MemoryRef
	RegionKind              = mir.RegionKind
	ABIField                = mir.ABIField
	CallLayout              = mir.CallLayout
	boundedRecursiveCall    = mir.BoundedRecursiveCall

	globalLayout             = mir.GlobalLayout
	rodataSliceInfo          = mir.RodataSliceInfo
	rodataStructPtrInfo      = mir.RodataStructPtrInfo
	rodataStringEntry        = mir.RodataStringEntry
	rodataStructPtrFieldInfo = mir.RodataStructPtrFieldInfo
	rodataStringMapEntry     = mir.RodataStringMapEntry
	rodataStringMapInfo      = mir.RodataStringMapInfo

	rejectionReason             = mir.RejectionReason
	contractID                  = int
	programContract             = mir.ContractView
	contextFieldRead            = mir.ContextFieldRead
	PacketView                  = mir.PacketView
	PacketGuard                 = mir.PacketGuard
	functionAnalysis            = mir.FunctionAnalysis
	flowStateIR                 = mir.FlowStateIR
	valueOrderIR                = mir.ValueOrderIR
	integerRange                = mir.IntegerRange
	pointerFactIR               = mir.PointerFactIR
	dynamicSliceProofIR         = mir.DynamicSliceProofIR
	dynamicAppendProofIR        = mir.DynamicAppendProofIR
	memoryEffects               = mir.MemoryEffects
	staticTypeAssertPlanIR      = mir.StaticTypeAssertPlanIR
	mapResource                 = mir.MapResource
	mapOperationContract        = mir.MapOperationContract
	persistentResourcePlan      = mir.PersistentResourcePlan
	stackPushPlan               = mir.StackPushPlan
	stackPopPeekPlan            = mir.StackPopPeekPlan
	redirectFusionPlan          = mir.RedirectFusionPlan
	objectCallee                = mir.ObjectCallee
	dynamicObjectCall           = mir.DynamicObjectCall
	objectOwnershipFunctionPlan = mir.ObjectOwnershipFunctionPlan
	arenaOperation              = mir.ArenaOperation
	arenaFunctionPlan           = mir.ArenaFunctionPlan
	channelResource             = mir.ChannelResource
	localChannelResource        = mir.LocalChannelResource
	channelResolution           = mir.ChannelResolution
	channelSelect               = mir.ChannelSelect
	channelCase                 = mir.ChannelCase
	channelCompilation          = mir.ChannelCompilation
	asyncSite                   = mir.AsyncSite
	asyncCompilation            = mir.AsyncCompilation
	asyncKfuncIDs               = mir.AsyncKfuncIDs
	scratchpadLocal             = mir.ScratchpadLocal
	scratchpadFunction          = mir.ScratchpadFunction
	scratchpadCompilation       = mir.ScratchpadCompilation
	CallSiteIRPlan              = mir.CallSiteIRPlan
	CallSitePlan                = mir.CallSitePlan
	FunctionPlan                = mir.FunctionPlan
	sourceLoopPlan              = mir.LoopPlan
	IterNumLoop                 = mir.IterNumLoop
)

const (
	VerifierScalar           = isa.VerifierScalar
	VerifierStackPointer     = isa.VerifierStackPointer
	VerifierContextPointer   = isa.VerifierContextPointer
	VerifierUnknownPointer   = isa.VerifierUnknownPointer
	helperPure               = isa.HelperPure
	helperReadOnly           = isa.HelperReadOnly
	helperMapLookup          = isa.HelperMapLookup
	helperMapUpdate          = isa.HelperMapUpdate
	helperMapDelete          = isa.HelperMapDelete

	coreFieldByteOffset = obj.COREFieldByteOffset
	coreFieldExists     = obj.COREFieldExists
	coreTypeIDLocal     = obj.CORETypeIDLocal

	bpfFlagSleepable         uint32 = 0x10
	bpfMapUpdateAny          int32  = 0
	bpfMapUpdateNoExist      int32  = 1
	bpfLocalStorageGetCreate int32  = 1

	linuxAFInet4       = 2
	linuxAFInet6       = 10
	linuxSockDgram     = 2
	linuxIPProtoUDP    = 17
	linuxEtherTypeIP   = 0x0800
	linuxEtherTypeIPv6 = 0x86dd
	linuxErrnoEIO      = 5
	linuxErrnoEBADF    = 9
	linuxErrnoEFAULT   = 14
	linuxErrnoEEXIST   = 17
	linuxErrnoEINVAL   = 22
	linuxErrnoEMSGSIZE = 90

	regionUnknown = mir.MemUnknown
	regionNull    = mir.MemNull
	regionPacket  = mir.MemPacket
	regionRodata  = mir.MemRodata
	regionData    = mir.MemData
	regionMapVal  = mir.MemMapVal
	regionStack   = mir.MemStack
	regionScratch = mir.MemScratch

	NoValue    = mir.NoValue
	ValParam   = mir.ValParam
	ValFreeVar = mir.ValFreeVar
	ValConst   = mir.ValConst
	ValGlobal  = mir.ValGlobal
	ValFunc    = mir.ValFunc
	ValInstr   = mir.ValInstr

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
	IROpMultiConvert        = mir.OpMultiConvert
	IROpSliceToArrayPointer = mir.OpSliceToArrayPointer

	CallInterface = mir.CallInterface

	exactContractMathRandV2        = mir.ExactContractMathRandV2
	exactContractTimeStdlib        = mir.ExactContractTimeStdlib
	exactContractTaskIdentity      = mir.ExactContractTaskIdentity
	exactContractContextBackground = mir.ExactContractContextBackground
	exactContractBoolToUint8       = mir.ExactContractBoolToUint8
	exactContractEnvTelemetry   = mir.ExactContractEnvTelemetry
	exactContractByteAlgLeaf    = mir.ExactContractByteAlgLeaf
	exactContractErrorsIs       = mir.ExactContractErrorsIs
	exactContractNetip          = mir.ExactContractNetip
	exactContractRuntimeCallers = mir.ExactContractRuntimeCallers
	exactContractNetUDPAddr     = mir.ExactContractNetUDPAddr
	exactContractPtraceRegsPC   = mir.ExactContractPtraceRegsPC

	RegionUnknown      = mir.RegionUnknown
	regionPacketRO     = mir.RegionPacketRO
	regionPacketRW     = mir.RegionPacketRW
	trampolineSlotSize = mir.TrampolineSlotSize
	RegABI             = mir.RegABI
	FrameABI           = mir.FrameABI
	maxRodataBlobBytes = mir.MaxRodataBlobBytes

	rejectRuntime        = mir.RejectRuntime
	rejectImplementation = mir.RejectImplementation
	rejectTarget         = mir.RejectTarget
	rejectProof          = mir.RejectProof

	contractCgroupBind4        = mir.ContractCgroupBind4
	contractCgroupBind6        = mir.ContractCgroupBind6
	contractCgroupConnect4     = mir.ContractCgroupConnect4
	contractCgroupConnect6     = mir.ContractCgroupConnect6
	contractCgroupSendMsg4     = mir.ContractCgroupSendMsg4
	contractCgroupSendMsg6     = mir.ContractCgroupSendMsg6
	contractCgroupRecvMsg4     = mir.ContractCgroupRecvMsg4
	contractCgroupRecvMsg6     = mir.ContractCgroupRecvMsg6
	contractCgroupGetSockOpt   = mir.ContractCgroupGetSockOpt
	contractCgroupGetSockName6 = mir.ContractCgroupGetSockName6
	contractCgroupGetPeerName6 = mir.ContractCgroupGetPeerName6

	contextXDP           = mir.ContextXDP
	contextSKB           = mir.ContextSKB
	contextNetfilter     = mir.ContextNetfilter
	contextReusePort     = mir.ContextReusePort
	contextSkMsg         = mir.ContextSkMsg
	contextFlowDissector = mir.ContextFlowDissector

	returnSocketFilter  = mir.ReturnSocketFilter
	returnCgroupEgress  = mir.ReturnCgroupEgress
	returnCgroupBind    = mir.ReturnCgroupBind
	returnStreamParser  = mir.ReturnStreamParser
	returnFlowDissector = mir.ReturnFlowDissector

	paramRoleContext       = mir.ParamRoleContext
	paramRoleVariadic      = mir.ParamRoleVariadic
	locationDirectRegister = mir.LocationDirectRegister

	pointerStack      = mir.PointerStack
	pointerGlobalData = mir.PointerGlobalData
	pointerMapValue   = mir.PointerMapValue
	pointerKernel     = mir.PointerKernel

	mapOpLookup                 = mir.MapOpLookup
	mapOpUpdate                 = mir.MapOpUpdate
	mapOpDelete                 = mir.MapOpDelete
	mapOpPerfOutput             = mir.MapOpPerfOutput
	mapOpAllocPages             = mir.MapOpAllocPages
	mapOpFreePages              = mir.MapOpFreePages
	mapOpRedirect               = mir.MapOpRedirect
	mapOpPush                   = mir.MapOpPush
	mapOpPop                    = mir.MapOpPop
	mapOpPeek                   = mir.MapOpPeek
	mapOpBloomInsert            = mir.MapOpBloomInsert
	mapOpBloomContains          = mir.MapOpBloomContains
	mapOpStackCapture           = mir.MapOpStackCapture
	mapOpSockRedirectSKB        = mir.MapOpSockRedirectSKB
	mapOpSockRedirectMsg        = mir.MapOpSockRedirectMsg
	mapOpTaskStorageLookup      = mir.MapOpTaskStorageLookup
	mapOpTaskStorageLoadOrStore = mir.MapOpTaskStorageLoadOrStore
	mapOpTaskStorageDelete      = mir.MapOpTaskStorageDelete
	bpfFlagCurrentCPU           = mir.BPFFlagCurrentCPU

	dynamicObjectAllocate       = mir.DynamicObjectAllocate
	dynamicObjectRelease        = mir.DynamicObjectRelease
	dynamicObjectKptrAcquire    = mir.DynamicObjectKptrAcquire
	dynamicObjectKptrSwap       = mir.DynamicObjectKptrSwap
	dynamicObjectKptrStore      = mir.DynamicObjectKptrStore
	dynamicObjectKptrSet        = mir.DynamicObjectKptrSet
	dynamicObjectKptrClear      = mir.DynamicObjectKptrClear
	dynamicObjectDialUDP        = mir.DynamicObjectDialUDP
	dynamicObjectSocketWrite    = mir.DynamicObjectSocketWrite
	dynamicObjectSocketRelease  = mir.DynamicObjectSocketRelease
	dynamicObjectFragmentReader = mir.DynamicObjectFragmentReader
	dynamicObjectBinaryFile     = mir.DynamicObjectBinaryFile
	dynamicObjectFileReadAt     = mir.DynamicObjectFileReadAt
	taskReleaseKfunc            = mir.TaskReleaseKfunc

	arenaAllocatePages = mir.ArenaAllocatePages
	arenaFree          = mir.ArenaFree

	channelHeadOffset          = mir.ChannelHeadOffset
	channelTailOffset          = mir.ChannelTailOffset
	channelCountOffset         = mir.ChannelCountOffset
	channelSlotsOffset         = mir.ChannelSlotsOffset
	localChannelClosedOffset   = mir.LocalChannelClosedOffset
	localChannelCapacityOffset = mir.LocalChannelCapacityOffset
	localChannelSlotsOffset    = mir.LocalChannelSlotsOffset
	maxChannelBufferBytes      = mir.MaxChannelBufferBytes

	asyncWorkItemCount      = mir.AsyncWorkItemCount
	asyncStateOffset        = mir.AsyncStateOffset
	asyncStateUninitialized = mir.AsyncStateUninitialized
	asyncStateInitializing  = mir.AsyncStateInitializing
	asyncStateIdle          = mir.AsyncStateIdle
	asyncStateBusy          = mir.AsyncStateBusy
	asyncStateDead          = mir.AsyncStateDead
	asyncTimerSite          = mir.AsyncTimerSite
	bpfResLockKfunc         = mir.BPFResLockKfunc
	bpfResUnlockKfunc       = mir.BPFResUnlockKfunc
	bpfWQInitKfunc          = mir.BPFWQInitKfunc
	bpfWQSetCallbackKfunc   = mir.BPFWQSetCallbackKfunc
	bpfWQSetCallbackImpl    = mir.BPFWQSetCallbackImpl
	bpfWQStartKfunc         = mir.BPFWQStartKfunc
	bpfIterNumNewKfunc      = mir.BPFIterNumNewKfunc
	bpfIterNumNextKfunc     = mir.BPFIterNumNextKfunc
	bpfIterNumDestroyKfunc  = mir.BPFIterNumDestroyKfunc
	bpfIterNumStructName    = mir.BPFIterNumStructName

	maxScratchpadValueSize = mir.MaxScratchpadValueSize
)

var (
	currentBPF                 = isa.Current
	taskProjection             = obj.TaskProjection
	registersProjection        = obj.RegistersProjection
	netfilterPacketProjection  = obj.NetfilterPacketProjection
	netfilterContextBTF        = obj.NetfilterContextBTF
	kernelInodeProjection      = obj.KernelInodeProjection
	kernelFileProjection       = obj.KernelFileProjection
	binaryParametersProjection = obj.BinaryParametersProjection
)

func FormatError(format string, args ...any) error { return diag.Errorf(format, args...) }
func WrapError(operation string, cause error) error { return diag.Wrap(operation, cause) }

func classifyHelperEffect(fn asm.BuiltinFunc) isa.HelperEffectKind {
	return isa.ClassifyHelperEffect(fn)
}
func evalPacketBoundsBranch(inst asm.Instruction, state insnAttr) (known bool, taken bool) {
	return isa.EvalPacketBoundsBranch(inst, state)
}
func regMaskBit(r asm.Register) uint16          { return isa.RegMaskBit(r) }
func insnReadMask(inst asm.Instruction) uint16  { return isa.InsnReadMask(inst) }
func insnWriteMask(inst asm.Instruction) uint16 { return isa.InsnWriteMask(inst) }
func initialVerifyRegsForContract(entry bool, kind ebpf.ProgramType) [11]bpfRegAttr {
	return isa.InitialVerifyRegsForContract(entry, kind)
}
func analyzeAndVerifyInstructionsWithInit(insns asm.Instructions, frameUsed int16, initRegs [11]bpfRegAttr) ([]insnAttr, error) {
	return isa.AnalyzeAndVerifyWithInit(insns, frameUsed, initRegs)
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
func kernelProjectionFromGoType(typ types.Type, packagePath string, sizes types.Sizes) (*kernelProjection, error) {
	return obj.KernelProjectionFromGoType(typ, packagePath, sizes)
}
func kernelProjectionFieldAccessor(projection *kernelProjection, fieldPath string) (string, error) {
	return obj.KernelProjectionFieldAccessor(projection, fieldPath)
}
func validateKernelProjectionTypes(relocations []coreRelocation, reference *btf.Spec) error {
	return obj.ValidateKernelProjectionTypes(relocations, reference)
}
func uapiContextFieldLayout(fieldPath string) (contextFieldRead, bool) {
	member, offset, size, ok := obj.UAPIContextFieldLayout(fieldPath)
	if !ok {
		return contextFieldRead{}, false
	}
	return contextFieldRead{Member: member, Offset: offset, Size: asmSize(size), Path: fieldPath}, true
}
func sectionSize(section objectDataSection) uint64 { return obj.SectionSize(section) }
func rodataScalarElementSize(typ types.Type) (uint8, bool) {
	return obj.RodataScalarElementSize(typ)
}
func serializeRodataScalarArray(elemType types.Type, values []int64, byteOrder binary.ByteOrder) ([]byte, uint8, bool) {
	return obj.SerializeRodataScalarArray(elemType, values, byteOrder)
}

func qualifiedFunctionIR(fn *FunctionIR) string                 { return fn.QualifiedName() }
func sameType(l, r types.Type) bool                             { return mir.SameType(l, r) }
func constantInt64IR(fn *FunctionIR, id ValueID) (int64, bool)  { return mir.ConstantInt64(fn, id) }
func packetRegion(t types.Type, path string) RegionKind         { return mir.PacketRegion(t, path) }
func isUnsafeBuiltinCallIR(c *CallCommonIR, n string) bool      { return mir.IsUnsafeBuiltinCall(c, n) }
func isUnsafeSliceDataCallIR(c *CallCommonIR) bool              { return mir.IsUnsafeSliceDataCall(c) }
func isUnsafeSliceCallIR(c *CallCommonIR) bool                  { return mir.IsUnsafeSliceCall(c) }
func isUnsafePointerConversionIR(s, d types.Type) bool          { return mir.IsUnsafePointerConversion(s, d) }
func isInterfaceType(typ types.Type) bool                       { return mir.IsInterfaceType(typ) }
func isPointerType(typ types.Type) bool                         { return mir.IsPointerType(typ) }
func isIOReaderAtType(typ types.Type) bool                      { return mir.IsIOReaderAtType(typ) }
func supportedInterfaceConcreteValue(typ types.Type) bool       { return mir.SupportedInterfaceConcreteValue(typ) }
func identicalFunctionTypes(l, r types.Type) bool               { return mir.IdenticalFunctionTypes(l, r) }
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
func layoutSubprogramResults(sig *types.Signature, sizes types.Sizes) (mir.SubprogramResultLayout, error) {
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
func planSubprogramABISignatureIR(sig *types.Signature, freeVars []types.Type, sizes types.Sizes, asyncFailure bool, cb map[int]FunctionParameterPlanIR, fp map[int]bool, forceFrame ...bool) (CallLayout, error) {
	return mir.PlanSubprogramABISignature(sig, freeVars, sizes, asyncFailure, cb, fp, forceFrame...)
}
func typeSizeof(typ types.Type, sizes types.Sizes) int64      { return mir.TypeSizeof(typ, sizes) }
func structOffsets(st *types.Struct, sizes types.Sizes) []int64 { return mir.StructOffsets(st, sizes) }
func canReadProvenance(p memProvenance, width int64) bool     { return mir.CanReadProvenance(p, width) }
func rodataStructPtrGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataStructPtrInfo, bool) {
	return mir.RodataStructPtrGlobalForValue(fn, val, globals)
}
func rodataStructValFieldPtrForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (rodataStructPtrFieldInfo, bool) {
	return mir.RodataStructValFieldPtrForValue(fn, val, globals)
}
func rodataSliceGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataSliceInfo, bool) {
	return mir.RodataSliceGlobalForValue(fn, val, globals)
}
func rodataStringMapForLookupIR(fn *FunctionIR, lookup *InstructionIR, globals *globalLayout) (*GlobalIR, rodataStringMapInfo, bool) {
	return mir.RodataStringMapForLookup(fn, lookup, globals)
}
func RodataStringGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataStringEntry, bool) {
	return mir.RodataStringGlobalForValue(fn, val, globals)
}
func rodataStringSliceGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, mir.RodataStringSliceInfo, bool) {
	return mir.RodataStringSliceGlobalForValue(fn, val, globals)
}
func rodataMemPtrForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, mir.RodataMemFieldInfo, bool) {
	return mir.RodataMemPtrForValue(fn, val, globals)
}
func foldedOnceValuePtrAddressForValueIR(fn *FunctionIR, addr *ValueIR, globals *globalLayout) (*GlobalIR, mir.RodataMemFieldInfo, bool) {
	return mir.FoldedOnceValuePtrAddressForValue(fn, addr, globals)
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

// Host supplies sibling-package queries into internal/check, internal/loader,
// and root internal/compile.go, registered once by internal/foundation.go.
type Host struct {
	ProvesNonZeroIR                           func(analysis *FunctionAnalysis, id ValueID, inst *InstructionIR) bool
	ExactRange                                func(value *big.Int) integerRange
	CopyRange                                 func(value integerRange) integerRange
	AddExactRanges                            func(left, right integerRange) integerRange
	AddExactOffset                            func(base integerRange, delta int64) integerRange
	MultiplyRange                             func(value integerRange, factor int64) integerRange
	IntersectRange                            func(left, right integerRange) integerRange
	MinBig                                    func(left, right *big.Int) *big.Int
	MaxBig                                    func(left, right *big.Int) *big.Int
	GCD                                       func(left, right int) int
	ReverseComparison                         func(operator token.Token) token.Token
	InverseComparison                         func(operator token.Token) token.Token
	IsAddressablePointerKind                  func(kind mir.PointerKind) bool
	JoinPointerFactsIR                        func(left, right pointerFactIR, widen bool) (pointerFactIR, bool)
	SliceProofForValueIR                      func(value *ValueIR, proofs map[*ValueIR]dynamicSliceProofIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool)
	RangeIndexInductionRangeIR                func(function *FunctionIR, access *InstructionIR, baseID, indexID ValueID, analysis *functionAnalysis, state flowStateIR) (integerRange, bool)
	FeasibleEdgeIR                            func(function *FunctionIR, from, to *BlockIR) bool
	ConstantBoolIR                            func(function *FunctionIR, id ValueID) (bool, bool)
	TypeAssertExtractsIR                      func(assertion *InstructionIR) (ValueID, ValueID)
	StaticInterfaceAlternativesIR             func(function *FunctionIR, id ValueID, visiting map[ValueID]bool) ([]*InstructionIR, bool)
	StaticInterfacePhiNeedsTagIR              func(function *FunctionIR, phi *InstructionIR) bool
	PlanStaticTypeAssertIR                    func(assertion *InstructionIR) (*staticTypeAssertPlanIR, bool)
	CallbackClosureAllocationCanStayOnStackIR func(allocation *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool
	AppendUniqueFunctionIR                    func(list []*FunctionIR, function *FunctionIR) []*FunctionIR
	SourceError                               func(fset *token.FileSet, pos token.Pos, message string) *diagnosticError
	WrapSourceError                           func(fset *token.FileSet, pos token.Pos, err error) error
	SemanticError                             func(fset *token.FileSet, pos token.Pos, reason rejectionReason, message string) error
	SyncMutexOperationIR                      func(call *CallCommonIR) (string, bool)
	IsSyncMutexType                           func(typ types.Type) bool
	HasSemanticReferrersIR                    func(value *ValueIR) bool
	IsContextAllocationIR                     func(instruction *InstructionIR, packagePath string) bool
	IsSupportedClosureFreeVarIR               func(function *FunctionIR, freevar *ValueIR) bool
	IsEmptyRangeLoopIR                        func(function *FunctionIR, block *BlockIR) bool
	IsSentinelErrorPanicIR                    func(function *FunctionIR, panicInstr *InstructionIR, packagePath string) bool
	IsSentinelErrorPanicArgValueIR            func(function *FunctionIR, arg *ValueIR, packagePath string) bool
	IsUnreachablePanicArgumentIR              func(fn *FunctionIR, value *ValueIR, analysis *functionAnalysis) bool
	PanicIsStaticallyUnreachableIR            func(fn *FunctionIR, inst *InstructionIR, analysis *functionAnalysis) bool
	SemanticUnsafePointerConversionIR         func(source, destination types.Type) bool
	SupportedStaticInterfaceValueIR           func(function *FunctionIR, instruction *InstructionIR) bool
	PlanSourceLoop                            func(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool)
	ConstantInteger                           func(expression ast.Expr, info *types.Info) (*big.Int, bool)
	RangeFuncProtocolPanicProvenIR            func(panicInstruction *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool
	IsRangeFuncProtocolPanicArgumentIR        func(value *ValueIR, plans map[*ValueIR]FunctionParameterPlanIR) bool
	RefineFunctionIR                          func(fn *FunctionIR, analysis *functionAnalysis) int
	MatchEndianWriteCalleeIR                  func(fn *FunctionIR) (int, bool, int, int, bool)
	PersistentHandlesIR                       func(p *persistentResourcePlan, i *InstructionIR) bool
	PersistentGlobalForInstructionIR          func(p *persistentResourcePlan, i *InstructionIR) *GlobalIR
	PersistentGlobalForValueIR                func(p *persistentResourcePlan, fn *FunctionIR, id ValueID) *GlobalIR
	ResolveMapOperationIR                     func(function *ExternalFunc, packagePath string) (mapOperationContract, bool)
	MapOperationFunctionIR                    func(call *CallCommonIR) *ExternalFunc
	MapResourceType                           func(t types.Type, path string) (mir.MapKindContract, bool)
	MapResourceTypeForGlobal                  func(global *GlobalIR, path string) (mir.MapKindContract, bool)
	NativeResourceType                        func(t types.Type, path string) bool
	IsMapDescriptorIR                         func(global *GlobalIR, packagePath string) bool
	IsProgramArrayType                        func(t types.Type, packagePath string) bool
	IsNetInterfaceType                        func(t types.Type) bool
	IsNetConnType                             func(t types.Type) bool
	MapParameterType                          func(typ types.Type) bool
	IsNilableValueIR                          func(function *FunctionIR, id ValueID) bool
	ResourceGlobalFromValueIR                 func(function *FunctionIR, id ValueID, seen map[ValueID]bool) *GlobalIR
	ProgramArrayElementIR                     func(fn *FunctionIR, id ValueID, packagePath string) (*GlobalIR, ValueID, bool)
	ProgramArrayInvocationIR                  func(call *InstructionIR, packagePath string) (*GlobalIR, ValueID, *types.Signature, bool)
	ProgramArrayNonNilGuardIR                 func(operation *InstructionIR, packagePath string) bool
	ValidMapRedirectFallbackIR                func(fn *FunctionIR, id ValueID) bool
	UniqueCanonicalMapName                    func(typeID string) string
	RegisterSlogRingBufMap                    func(resources map[string]mapResource, specs map[string]*ebpf.MapSpec, sizeBytes uint32) error
	IsDynamicObjectIntrinsicIR                func(callee objectCallee, packagePath string) bool
	IsObjectReaderAt                          func(callee objectCallee, packagePath string) bool
	ValidKernelBTFPath                        func(path string, allowEmpty bool) bool
	ChannelResolveIR                          func(channels *channelCompilation, fn *FunctionIR, id ValueID) channelResolution
	IsChannelType                             func(typ types.Type) bool
	ChannelResolutionCapacity                 func(resolution channelResolution) uint32
	ChannelResolutionElement                  func(resolution channelResolution) (types.Type, int, int)
	SelectionHasBufferedChannel               func(selection channelSelect) bool
	SelectionHasPersistentChannel             func(selection channelSelect) bool
	ResolveAsyncKfuncIDs                      func(kernelTypes *btf.Spec) (asyncKfuncIDs, error)
	WorkqueueKfuncMetadata                    func() []*btf.Func
	IsReadOnlyStringMapGlobalType             func(typ types.Type) bool
	RodataStringMapModifiedIR                 func(functions []*FunctionIR, target *GlobalIR) bool
	SentinelErrorCodeObject                   func(object *types.Var, ruraqPackagePath string) (uint64, bool)
	ProgramContracts                          func() []programContract
	AcceptsResult                             func(contract programContract, result types.Type, path string) bool
	IsRURAQType                               func(typ types.Type, packagePath, name string) bool
	XDPFragmentReaderIR                       func(function *FunctionIR) bool
	XDPFragmentReaderExternal                 func(function *ExternalFunc) bool
}

// FunctionAnalysis is a type alias to mir.FunctionAnalysis.
type FunctionAnalysis = mir.FunctionAnalysis

var host Host

// RegisterHost installs the host callbacks used by internal/bpf.
func RegisterHost(h Host) { host = h }

func rangeOfValueIR(function *FunctionIR, id ValueID, state flowStateIR) integerRange {
	return mir.RangeOfValueIR(function, id, state)
}
func exactRange(value *big.Int) integerRange                    { return host.ExactRange(value) }
func copyRange(value integerRange) integerRange                 { return host.CopyRange(value) }
func addExactRanges(left, right integerRange) integerRange      { return host.AddExactRanges(left, right) }
func addExactOffset(base integerRange, delta int64) integerRange { return host.AddExactOffset(base, delta) }
func multiplyRange(value integerRange, factor int64) integerRange {
	return host.MultiplyRange(value, factor)
}
func intersectRange(left, right integerRange) integerRange { return host.IntersectRange(left, right) }
func minBig(left, right *big.Int) *big.Int                 { return host.MinBig(left, right) }
func maxBig(left, right *big.Int) *big.Int                 { return host.MaxBig(left, right) }
func gcd(left, right int) int                              { return host.GCD(left, right) }
func reverseComparison(operator token.Token) token.Token   { return host.ReverseComparison(operator) }
func inverseComparison(operator token.Token) token.Token   { return host.InverseComparison(operator) }
func isAddressablePointerKind(kind mir.PointerKind) bool   { return host.IsAddressablePointerKind(kind) }
func joinPointerFactsIR(left, right pointerFactIR, widen bool) (pointerFactIR, bool) {
	return host.JoinPointerFactsIR(left, right, widen)
}
func sliceProofForValueIR(value *ValueIR, proofs map[*ValueIR]dynamicSliceProofIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	return host.SliceProofForValueIR(value, proofs, analysis)
}
func rangeIndexInductionRangeIR(function *FunctionIR, access *InstructionIR, baseID, indexID ValueID, analysis *functionAnalysis, state flowStateIR) (integerRange, bool) {
	return host.RangeIndexInductionRangeIR(function, access, baseID, indexID, analysis, state)
}
func feasibleEdgeIR(function *FunctionIR, from, to *BlockIR) bool {
	return host.FeasibleEdgeIR(function, from, to)
}
func constantBoolIR(function *FunctionIR, id ValueID) (bool, bool) {
	return host.ConstantBoolIR(function, id)
}
func typeAssertExtractsIR(assertion *InstructionIR) (ValueID, ValueID) {
	return host.TypeAssertExtractsIR(assertion)
}
func staticInterfaceAlternativesIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool) ([]*InstructionIR, bool) {
	return host.StaticInterfaceAlternativesIR(function, id, visiting)
}
func staticInterfacePhiNeedsTagIR(function *FunctionIR, phi *InstructionIR) bool {
	return host.StaticInterfacePhiNeedsTagIR(function, phi)
}
func planStaticTypeAssertIR(assertion *InstructionIR) (*staticTypeAssertPlanIR, bool) {
	return host.PlanStaticTypeAssertIR(assertion)
}
func callbackClosureAllocationCanStayOnStackIR(allocation *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	return host.CallbackClosureAllocationCanStayOnStackIR(allocation, plans)
}
func appendUniqueFunctionIR(list []*FunctionIR, function *FunctionIR) []*FunctionIR {
	return host.AppendUniqueFunctionIR(list, function)
}
func sourceError(fset *token.FileSet, pos token.Pos, message string) *diagnosticError {
	return host.SourceError(fset, pos, message)
}
func wrapSourceError(fset *token.FileSet, pos token.Pos, err error) error {
	return host.WrapSourceError(fset, pos, err)
}
func semanticError(fset *token.FileSet, pos token.Pos, reason rejectionReason, message string) error {
	return host.SemanticError(fset, pos, reason, message)
}
func syncMutexOperationIR(call *CallCommonIR) (string, bool) { return host.SyncMutexOperationIR(call) }
func isSyncMutexType(typ types.Type) bool                    { return host.IsSyncMutexType(typ) }
func hasSemanticReferrersIR(value *ValueIR) bool             { return host.HasSemanticReferrersIR(value) }
func isContextAllocationIR(instruction *InstructionIR, packagePath string) bool {
	return host.IsContextAllocationIR(instruction, packagePath)
}
func isSupportedClosureFreeVarIR(function *FunctionIR, freevar *ValueIR) bool {
	return host.IsSupportedClosureFreeVarIR(function, freevar)
}
func isEmptyRangeLoopIR(function *FunctionIR, block *BlockIR) bool {
	return host.IsEmptyRangeLoopIR(function, block)
}
func isSentinelErrorPanicIR(function *FunctionIR, panicInstr *InstructionIR, packagePath string) bool {
	return host.IsSentinelErrorPanicIR(function, panicInstr, packagePath)
}
func isSentinelErrorPanicArgValueIR(function *FunctionIR, arg *ValueIR, packagePath string) bool {
	return host.IsSentinelErrorPanicArgValueIR(function, arg, packagePath)
}
func isUnreachablePanicArgumentIR(fn *FunctionIR, value *ValueIR, analysis *functionAnalysis) bool {
	return host.IsUnreachablePanicArgumentIR(fn, value, analysis)
}
func panicIsStaticallyUnreachableIR(fn *FunctionIR, inst *InstructionIR, analysis *functionAnalysis) bool {
	return host.PanicIsStaticallyUnreachableIR(fn, inst, analysis)
}
func semanticUnsafePointerConversionIR(source, destination types.Type) bool {
	return host.SemanticUnsafePointerConversionIR(source, destination)
}
func supportedStaticInterfaceValueIR(function *FunctionIR, instruction *InstructionIR) bool {
	return host.SupportedStaticInterfaceValueIR(function, instruction)
}
func planSourceLoop(loop *ast.ForStmt, info *types.Info, functionBody *ast.BlockStmt) (sourceLoopPlan, bool) {
	return host.PlanSourceLoop(loop, info, functionBody)
}
func constantInteger(expression ast.Expr, info *types.Info) (*big.Int, bool) {
	return host.ConstantInteger(expression, info)
}
func rangeFuncProtocolPanicProvenIR(panicInstruction *InstructionIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	return host.RangeFuncProtocolPanicProvenIR(panicInstruction, plans)
}
func isRangeFuncProtocolPanicArgumentIR(value *ValueIR, plans map[*ValueIR]FunctionParameterPlanIR) bool {
	return host.IsRangeFuncProtocolPanicArgumentIR(value, plans)
}
func refineFunctionIR(fn *FunctionIR, analysis *functionAnalysis) int {
	return host.RefineFunctionIR(fn, analysis)
}
func matchEndianWriteCalleeIR(fn *FunctionIR) (int, bool, int, int, bool) {
	return host.MatchEndianWriteCalleeIR(fn)
}
func persistentHandlesIR(p *persistentResourcePlan, i *InstructionIR) bool {
	return host.PersistentHandlesIR(p, i)
}
func persistentGlobalForInstructionIR(p *persistentResourcePlan, i *InstructionIR) *GlobalIR {
	return host.PersistentGlobalForInstructionIR(p, i)
}
func persistentGlobalForValueIR(p *persistentResourcePlan, fn *FunctionIR, id ValueID) *GlobalIR {
	return host.PersistentGlobalForValueIR(p, fn, id)
}
func resolveMapOperationIR(function *ExternalFunc, packagePath string) (mapOperationContract, bool) {
	return host.ResolveMapOperationIR(function, packagePath)
}
func mapOperationFunctionIR(call *CallCommonIR) *ExternalFunc {
	return host.MapOperationFunctionIR(call)
}
func mapResourceType(t types.Type, path string) (mir.MapKindContract, bool) {
	return host.MapResourceType(t, path)
}
func mapResourceTypeForGlobal(global *GlobalIR, path string) (mir.MapKindContract, bool) {
	return host.MapResourceTypeForGlobal(global, path)
}
func nativeResourceType(t types.Type, path string) bool { return host.NativeResourceType(t, path) }
func isMapDescriptorIR(global *GlobalIR, packagePath string) bool {
	return host.IsMapDescriptorIR(global, packagePath)
}
func isProgramArrayType(t types.Type, packagePath string) bool {
	return host.IsProgramArrayType(t, packagePath)
}
func isNetInterfaceType(t types.Type) bool { return host.IsNetInterfaceType(t) }
func isNetConnType(t types.Type) bool      { return host.IsNetConnType(t) }
func mapParameterType(typ types.Type) bool { return host.MapParameterType(typ) }
func isNilableValueIR(function *FunctionIR, id ValueID) bool {
	return host.IsNilableValueIR(function, id)
}
func resourceGlobalFromValueIR(function *FunctionIR, id ValueID, seen map[ValueID]bool) *GlobalIR {
	return host.ResourceGlobalFromValueIR(function, id, seen)
}
func programArrayElementIR(fn *FunctionIR, id ValueID, packagePath string) (*GlobalIR, ValueID, bool) {
	return host.ProgramArrayElementIR(fn, id, packagePath)
}
func programArrayInvocationIR(call *InstructionIR, packagePath string) (*GlobalIR, ValueID, *types.Signature, bool) {
	return host.ProgramArrayInvocationIR(call, packagePath)
}
func programArrayNonNilGuardIR(operation *InstructionIR, packagePath string) bool {
	return host.ProgramArrayNonNilGuardIR(operation, packagePath)
}
func validMapRedirectFallbackIR(fn *FunctionIR, id ValueID) bool {
	return host.ValidMapRedirectFallbackIR(fn, id)
}
func UniqueCanonicalMapName(typeID string) string { return host.UniqueCanonicalMapName(typeID) }
func RegisterSlogRingBufMap(resources map[string]mapResource, specs map[string]*ebpf.MapSpec, sizeBytes uint32) error {
	return host.RegisterSlogRingBufMap(resources, specs, sizeBytes)
}
func isDynamicObjectIntrinsicIR(callee objectCallee, packagePath string) bool {
	return host.IsDynamicObjectIntrinsicIR(callee, packagePath)
}
func isObjectReaderAt(callee objectCallee, packagePath string) bool {
	return host.IsObjectReaderAt(callee, packagePath)
}
func validKernelBTFPath(path string, allowEmpty bool) bool {
	return host.ValidKernelBTFPath(path, allowEmpty)
}
func channelResolveIR(channels *channelCompilation, fn *FunctionIR, id ValueID) channelResolution {
	return host.ChannelResolveIR(channels, fn, id)
}
func isChannelType(typ types.Type) bool { return host.IsChannelType(typ) }
func channelResolutionCapacity(resolution channelResolution) uint32 {
	return host.ChannelResolutionCapacity(resolution)
}
func channelResolutionElement(resolution channelResolution) (types.Type, int, int) {
	return host.ChannelResolutionElement(resolution)
}
func selectionHasBufferedChannel(selection channelSelect) bool {
	return host.SelectionHasBufferedChannel(selection)
}
func selectionHasPersistentChannel(selection channelSelect) bool {
	return host.SelectionHasPersistentChannel(selection)
}
func resolveAsyncKfuncIDs(kernelTypes *btf.Spec) (asyncKfuncIDs, error) {
	return host.ResolveAsyncKfuncIDs(kernelTypes)
}
func workqueueKfuncMetadata() []*btf.Func { return host.WorkqueueKfuncMetadata() }
func isReadOnlyStringMapGlobalType(typ types.Type) bool {
	return host.IsReadOnlyStringMapGlobalType(typ)
}
func rodataStringMapModifiedIR(functions []*FunctionIR, target *GlobalIR) bool {
	return host.RodataStringMapModifiedIR(functions, target)
}
func sentinelErrorCodeObject(object *types.Var, ruraqPackagePath string) (uint64, bool) {
	return host.SentinelErrorCodeObject(object, ruraqPackagePath)
}
func programContracts() []programContract { return host.ProgramContracts() }
func isRURAQType(typ types.Type, packagePath, name string) bool {
	return host.IsRURAQType(typ, packagePath, name)
}

const (
	// MaxStackBytes is the Linux BPF stack limit per function frame.
	MaxStackBytes = 512
	// MaxProgramInstructions is the maximum emitted instruction budget.
	MaxProgramInstructions = 100_000
	maxStackBytes          = MaxStackBytes
	maxProgramInstructions = MaxProgramInstructions
)

var calleeSavedRegisters = [...]asm.Register{asm.R6, asm.R7, asm.R8, asm.R9}

// emitter holds instruction emission state, label bookkeeping, canonical
// scalar tracking, and optional codegen metrics. Embedded in backend.
type emitter struct {
	functionSym           string
	code                  asm.Instructions
	attrs                 []insnAttr
	coreRelocations       []coreRelocation
	pendingSymbols        []string
	symbolAliases         map[string]string
	labelIndex            int
	metrics               backendMetrics
	collectMetrics        bool
	allowCanonicalElision bool
	canonicalRegisters    [11]scalarRepresentation
	canonicalRegisterMask uint16
}

func (e *emitter) freshLabel(prefix string) string {
	label := fmt.Sprintf("%s_%s_%d", e.functionSym, prefix, e.labelIndex)
	e.labelIndex++
	return label
}

func (e *emitter) mark(symbol string) {
	if symbol != "" {
		e.canonicalRegisterMask = 0
		e.pendingSymbols = append(e.pendingSymbols, symbol)
	}
}

func (e *emitter) emit(instructions ...asm.Instruction) {
	for _, instruction := range instructions {
		if len(e.pendingSymbols) != 0 {
			symbol := instruction.Symbol()
			if symbol == "" {
				symbol = e.pendingSymbols[0]
				instruction = instruction.WithSymbol(symbol)
			}
			for _, alias := range e.pendingSymbols {
				e.symbolAliases[alias] = symbol
			}
			e.pendingSymbols = e.pendingSymbols[:0]
		}
		e.code = append(e.code, instruction)
		e.invalidateCanonical(instruction)
		if !e.collectMetrics {
			continue
		}
		e.metrics.instructionCount++
		e.metrics.instructionSlots += int(instruction.Size() / 8)
		if instruction.OpCode.ALUOp() == asm.Mov && instruction.OpCode.Source() == asm.RegSource {
			e.metrics.registerMoves++
		}
		switch instruction.OpCode.Class() {
		case asm.LdXClass:
			if instruction.Src == asm.R10 {
				e.metrics.stackLoads++
			}
		case asm.StXClass, asm.StClass:
			if instruction.Dst == asm.R10 {
				e.metrics.stackStores++
			}
		}
	}
}

func (e *emitter) invalidateCanonical(instruction asm.Instruction) {
	switch instruction.OpCode.Class() {
	case asm.ALUClass, asm.ALU64Class, asm.LdClass, asm.LdXClass:
		if instruction.Dst <= asm.R10 {
			e.canonicalRegisterMask &^= uint16(1) << uint(instruction.Dst)
		}
	case asm.JumpClass, asm.Jump32Class:
		if instruction.OpCode.JumpOp() == asm.Call {
			for register := asm.R0; register <= asm.R5; register++ {
				e.canonicalRegisterMask &^= uint16(1) << uint(register)
			}
		}
	}
}

func (e *emitter) loadStack(dst asm.Register, off int16, size asm.Size) {
	e.emit(asm.LoadMem(dst, asm.R10, off, size))
}

func (e *emitter) storeStack(off int16, src asm.Register, size asm.Size) {
	e.emit(asm.StoreMem(asm.R10, off, src, size))
}

func (e *emitter) zeroStack(off int16, size int) {
	for position := 0; position < size; {
		width, step := largestAlignedChunk(size-position, int(off)+position)
		e.emit(asm.StoreImm(asm.R10, off+int16(position), 0, width))
		position += step
	}
}

func largestAlignedChunk(remaining int, offsets ...int) (asm.Size, int) {
	aligned := func(n int) bool {
		if remaining < n {
			return false
		}
		for _, off := range offsets {
			if off%n != 0 {
				return false
			}
		}
		return true
	}
	switch {
	case aligned(8):
		return asm.DWord, 8
	case aligned(4):
		return asm.Word, 4
	case aligned(2):
		return asm.Half, 2
	default:
		return asm.Byte, 1
	}
}

// stackFrame tracks downward BPF stack frame allocations with a useful zero value.
type stackFrame struct {
	used   int
	limit  int // 0 implies MaxStackBytes
	fnName string
}

func (f *stackFrame) bytes() int {
	return f.used
}

func (f *stackFrame) alloc(size, alignment int) (int16, error) {
	if alignment < 1 {
		alignment = 1
	}
	limit := f.limit
	if limit <= 0 || limit > maxStackBytes {
		limit = maxStackBytes
	}
	next := alignTo(f.used+size, alignment)
	if next > limit {
		fn := f.fnName
		if fn == "" {
			fn = "current function"
		}
		return 0, FormatError("%s stack frame requires %d bytes; FunctionPlan limit is %d", fn, next, limit)
	}
	f.used = next
	return int16(-f.used), nil
}

// featureLowerer encapsulates subsystem-specific register reservation, stack
// allocation, and instruction lowering.
type featureLowerer interface {
	reservedRegs(fn *FunctionIR) []asm.Register
	reserveStack(b *backend) error
	lower(b *backend, block *BlockIR, inst *InstructionIR) (handled bool, err error)
}

// BackendConfig carries all inputs required to construct a function backend.
type BackendConfig struct {
	Function       *FunctionIR
	Fset           *token.FileSet
	Sizes          types.Sizes
	PackagePath    string
	FunctionSym    string
	Entry          bool
	Contract       programContract
	CoreEnabled    bool
	CallSymbols    map[*FunctionIR]string
	FunctionPlans  map[*FunctionIR]FunctionPlan
	MapResources   map[string]mapResource
	StringLiterals map[string]uint32
	LocalRodata    *localRodataPlan
	Analysis       *functionAnalysis
	CollectMetrics bool
	Async          *asyncCompilation
	Channels       *channelCompilation
	GoMaps         *goMapCompilation
	Scratchpads    *scratchpadCompilation
	Slog           *slogCompilation
	IterNumLoops   map[*BlockIR]*IterNumLoop
	Features       []featureLowerer
}

func defaultFeatureLowerers(cfg BackendConfig) []featureLowerer {
	if len(cfg.Features) > 0 {
		return cfg.Features
	}
	return []featureLowerer{
		&channelLowerer{compilation: cfg.Channels},
		&goMapLowerer{compilation: cfg.GoMaps},
		&asyncLowerer{compilation: cfg.Async},
		&unwindLowerer{},
		&stringLowerer{},
		&softFloatLowerer{},
		&stdlibLowerer{slog: cfg.Slog},
	}
}

type backend struct {
	emitter
	frame                   stackFrame
	features                []featureLowerer
	irFunction              *FunctionIR
	fset                    *token.FileSet
	sizes                   types.Sizes
	packagePath             string
	entry                   bool
	contract                programContract
	coreEnabled             bool
	globals                 *globalLayout
	contextSlot             int16
	cgroupFlagSlot          int16
	abiVerdictValues        map[ValueID]bool
	stackPopSlots           map[*InstructionIR]int16
	callSymbolsIR           map[*FunctionIR]string
	mapResources            map[string]mapResource
	channels                *channelCompilation
	slog                    *slogCompilation
	goMaps                  *goMapCompilation
	async                   *asyncCompilation
	asyncFailureOffset      int16
	asyncFailurePointer     int16
	asyncFailureFlag        bool
	asyncScratch            map[*InstructionIR]asyncLaunchScratch
	asyncTimerScratch       map[*InstructionIR]asyncLaunchScratch
	analysis                *functionAnalysis
	registersIR             map[ValueID]asm.Register
	scalarSpillColorsIR     map[ValueID]int
	spillSlots              []int16
	callSaveOffset          int16
	hasCallSaveArea         bool
	slotsIR                 map[ValueID]int16
	localsIR                map[ValueID]localStorage
	opaqueLocalIR           map[ValueID]bool
	scratchpad              *scratchpadFunction
	scratchPointerSlot      int16
	scratchKeySlot          int16
	scratchNilLabel         string
	aggregatesIR            map[ValueID]localStorage
	makeSliceStorageIR      map[ValueID]localStorage
	sliceLengthSlotsIR      map[ValueID]int16
	sliceCapacitySlotsIR    map[ValueID]int16
	sliceStartSlotsIR       map[ValueID]int16
	variadicBackings        map[ValueID]int16
	deferredRingbufZeroIR   map[ValueID]mapResource
	stringLengthSlotsIR     map[ValueID]int16
	stringStorageIR         map[ValueID]localStorage
	byteSliceStorageIR      map[ValueID]localStorage
	stringLiterals          map[string]uint32
	localRodata             *localRodataPlan
	missingStringLiteral    bool
	stringIteratorsIR       map[*InstructionIR]stringIteratorStorage
	goMapIteratorsIR        map[*InstructionIR]int16
	goMapNextScratchIR      map[*InstructionIR]int16
	interfaceTagSlotsIR     map[*InstructionIR]int16
	functionTagSlotsIR      map[*InstructionIR]int16
	slicePhiScratchIR       map[*InstructionIR]sliceDescriptorScratch
	stringPhiScratchIR      map[*InstructionIR]int16
	aggregateParams         map[ValueID]int16
	resultPointer           int16
	argumentFramePointer    int16
	resultFramePointer      int16
	functionABI             CallLayout
	functionPlan            FunctionPlan
	functionPlans           map[*FunctionIR]FunctionPlan
	fragmentReadAtStub      bool
	asyncFailureFunctionsIR map[*FunctionIR]bool
	functionParameters      map[*ValueIR]FunctionParameterPlanIR
	softFloatScratch        *softFloatScratch
	floatConvertScratch     *floatConvertScratch
	softFloatOverride       *softFloatOperationOverride
	callFrames              map[callFrameKey]callFrameStorage
	hasIndirectResult       bool
	stringsIR               map[*InstructionIR]int16
	resourceScratch         mapCallScratch
	mapScratchIR            map[*InstructionIR]mapCallScratch
	randomScratchSlot       int16
	uniqueKeyScratch        int16
	uniqueKeyScratchSize    int
	goMapStorageIR          map[*InstructionIR]localStorage
	channelLocalStorageIR   map[*InstructionIR]localStorage
	goMapScratchIR          map[*InstructionIR]goMapScratch
	channelScratch          map[*InstructionIR]channelScratch
	channelSelectScratch    map[*InstructionIR]channelSelectScratch
	channelRangeEntries     map[*BlockIR]bool
	deferFlags              map[*InstructionIR]int16
	deferReceiverSlots      map[*InstructionIR]int16
	deferLoopStorage        map[*InstructionIR]repeatedDeferStorageIR
	deferOverrides          map[ValueID][]int16
	deferOverrideUses       map[ValueID]int
	deferResultStorage      map[*InstructionIR]localStorage
	tuplePtrSlotsIR         map[*InstructionIR]int16
	tupleErrSlotsIR         map[*InstructionIR]int16
	dialErrOutSlotsIR       map[*InstructionIR]int16
	ksockScratch            int16
	objectValueScratch      int16
	objectValueScratchSize  int
	fileDynptrSlot          int16
	fileReadScratch         int16
	zeroAggregateScratch    int16
	labelsIR                map[*BlockIR]string
	edgeLabels              map[string]string
	iterNumLoops            map[*BlockIR]*IterNumLoop
	iterNumScopes           map[*BlockIR]*iterNumScope
	activeIterSlots         []*iterNumScope
	iterNumSkipSteps        map[*InstructionIR]bool
	currentBlock            *BlockIR
	blockItersDestroyed     bool
}

type backendMetrics struct {
	instructionCount          int
	instructionSlots          int
	normalizationRequests     int
	normalizations            int
	normalizationInstructions int
	normalizationElided       int
	registerMoves             int
	stackLoads                int
	stackStores               int
	scalarSpillValues         int
	scalarSpillSlots          int
	superoptRulesApplied      int
}

type phiEdgeCopy struct {
	destination ValueID
	source      ValueID
	scratch     bool
}

type stringIteratorStorage struct {
	pointer  int16
	length   int16
	position int16
	byte0    int16
	byte1    int16
	byte2    int16
	byte3    int16
	rune     int16
	width    int16
	maxLen   int64
}

func (b *backend) rememberSliceDescriptorSlotsIR(value *ValueIR, length, capacity int16) {
	if b == nil || value == nil {
		return
	}
	b.sliceLengthSlotsIR[value.ID] = length
	b.sliceCapacitySlotsIR[value.ID] = capacity
}

func (b *backend) rememberSliceStartSlotIR(value *ValueIR, start int16) {
	if b == nil || value == nil {
		return
	}
	b.sliceStartSlotsIR[value.ID] = start
}

func (b *backend) rememberTuplePointerSlot(instruction *InstructionIR, offset int16) {
	if b == nil || instruction == nil {
		return
	}
	b.tuplePtrSlotsIR[instruction] = offset
}

func (b *backend) rememberTupleSlots(instruction *InstructionIR, pointer, err int16) {
	if b == nil || instruction == nil {
		return
	}
	b.rememberTuplePointerSlot(instruction, pointer)
	b.tupleErrSlotsIR[instruction] = err
}

func tupleResultsHaveSameBlockExtractsIR(function *FunctionIR, call *InstructionIR) bool {
	if function == nil || call == nil || call.Operation != IROpCall || call.Block == nil {
		return false
	}
	value := function.Value(call.ID)
	if value == nil || len(value.Users) == 0 {
		return false
	}
	callIndex := -1
	for index, instruction := range call.Block.Instructions {
		if instruction == call {
			callIndex = index
			break
		}
	}
	if callIndex < 0 {
		return false
	}
	users := make(map[*InstructionIR]bool, len(value.Users))
	lastUserIndex := callIndex
	for _, user := range value.Users {
		if user == nil || user.Operation != IROpExtract || user.Block != call.Block {
			return false
		}
		userIndex := -1
		for index, instruction := range call.Block.Instructions {
			if instruction == user {
				userIndex = index
				break
			}
		}
		if userIndex <= callIndex {
			return false
		}
		users[user] = true
		lastUserIndex = max(lastUserIndex, userIndex)
	}
	for index := callIndex + 1; index <= lastUserIndex; index++ {
		if !users[call.Block.Instructions[index]] {
			return false
		}
	}
	return true
}

func (b *backend) tupleSlotsForIR(instruction *InstructionIR) (pointer, err int16, ok bool) {
	if b == nil || instruction == nil {
		return 0, 0, false
	}
	pointer, ok = b.tuplePtrSlotsIR[instruction]
	if !ok {
		return 0, 0, false
	}
	return pointer, b.tupleErrSlotsIR[instruction], true
}

func (b *backend) allocateValueSlotIR(value *ValueIR) (int16, error) {
	if value == nil {
		return 0, FormatError("cannot allocate a slot for a missing IR value")
	}
	if b.collectMetrics && isScalar(value.Type) {
		b.metrics.scalarSpillValues++
	}
	if color, ok := b.scalarSpillColorsIR[value.ID]; ok {
		if color < 0 || color >= len(b.spillSlots) {
			return 0, FormatError("IR value %d has an invalid scalar spill color", value.ID)
		}
		if offset := b.spillSlots[color]; offset != 0 {
			return offset, nil
		}
		offset, err := b.allocate(8)
		if err != nil {
			return 0, err
		}
		b.spillSlots[color] = offset
		if b.collectMetrics && isScalar(value.Type) {
			b.metrics.scalarSpillSlots++
		}
		return offset, nil
	}
	offset, err := b.allocate(8)
	if err == nil && isScalar(value.Type) && b.collectMetrics {
		b.metrics.scalarSpillSlots++
	}
	return offset, err
}

func deferredOpaqueContextCaptureIR(allocation *InstructionIR, packagePath string) bool {
	if allocation == nil || allocation.Operation != IROpAlloc || allocation.ID == NoValue ||
		allocation.Block == nil || allocation.Block.Function == nil {
		return false
	}
	function := allocation.Block.Function
	value := function.Value(allocation.ID)
	if value == nil || value.Type == nil || len(value.Users) == 0 {
		return false
	}
	isContextCapture := isContextPointerType(value.Type, packagePath)
	if pointer, ok := types.Unalias(value.Type).Underlying().(*types.Pointer); ok {
		isContextCapture = isContextCapture || isContextPointerType(pointer.Elem(), packagePath)
	}
	if !isContextCapture {
		return false
	}
	for _, makeClosure := range value.Users {
		if makeClosure == nil || makeClosure.Operation != IROpMakeClosure || len(makeClosure.Args) < 2 ||
			!containsValueID(makeClosure.Args[1:], value.ID) {
			continue
		}
		closure := function.Value(makeClosure.ID)
		if closure == nil || len(makeClosure.Args) == 0 {
			continue
		}
		functionValue := function.Value(makeClosure.Args[0])
		if functionValue == nil || functionValue.Callee == nil {
			continue
		}
		for _, use := range closure.Users {
			if use == nil || use.Operation != IROpDefer || use.Call == nil || use.Call.Value != closure.ID {
				continue
			}
			if !supportedDeferredClosureIR(closure, use, functionValue.Callee) {
				return true
			}
		}
	}
	return false
}

func newBackend(cfg BackendConfig) (*backend, error) {
	functionIR := cfg.Function
	fset := cfg.Fset
	sizes := cfg.Sizes
	packagePath := cfg.PackagePath
	functionSymbol := cfg.FunctionSym
	entry := cfg.Entry
	contract := cfg.Contract
	coreEnabled := cfg.CoreEnabled
	callSymbols := cfg.CallSymbols
	functionPlans := cfg.FunctionPlans
	mapResources := cfg.MapResources
	stringLiterals := cfg.StringLiterals
	analysis := cfg.Analysis
	collectMetrics := cfg.CollectMetrics
	async := cfg.Async
	channels := cfg.Channels
	goMaps := cfg.GoMaps
	scratchpads := cfg.Scratchpads
	slog := cfg.Slog
	if functionIR == nil {
		return nil, sourceError(fset, token.NoPos, "function IR is missing for backend lowering")
	}
	if analysis == nil || analysis.IrFunction != functionIR {
		return nil, sourceError(fset, functionIR.Pos, "function analysis does not match the supplied function IR")
	}
	functionPlan, ok := functionPlans[functionIR]
	if !ok || functionPlan.Function == nil || functionPlan.Function != functionIR {
		return nil, sourceError(fset, functionIR.Pos, "function plan is missing or belongs to a different IR function")
	}
	if functionPlan.Entry != entry || functionPlan.Entry == functionPlan.HasABI {
		return nil, sourceError(fset, functionIR.Pos, "function plan entry classification and ABI do not match the BPF function role")
	}
	fragmentReadAtStub := xdpFragmentReadAtIntrinsicIR(functionIR, functionPlans)
	functionParameters, err := backendFunctionParameterPlans(functionPlan)
	if err != nil {
		return nil, sourceError(fset, functionIR.Pos, err.Error())
	}
	if async == nil {
		async = &asyncCompilation{
			ByLaunchIR:         make(map[*InstructionIR]*asyncSite),
			ByTimerCallIR:      make(map[*InstructionIR]*asyncSite),
			CapturedValues:     make(map[*ValueIR]struct{}),
			FailureFunctionsIR: make(map[*FunctionIR]bool),
		}
	}
	asyncFailureFunctionsIR := async.FailureFunctionsIR
	channelRangeEntries := make(map[*BlockIR]bool)
	if channels != nil {
		for receive := range channels.RangeReceivesIR {
			if receive.Block == nil || receive.Block.Function != functionIR {
				continue
			}
			entryBlock, ok := channelRangeEntryBlock(receive)
			if !ok {
				return nil, sourceError(fset, functionIR.Pos, "channel range has no unique preheader for its bounded iteration state")
			}
			channelRangeEntries[entryBlock] = true
		}
	}
	features := defaultFeatureLowerers(cfg)
	var reservedRegisters []asm.Register
	for _, feature := range features {
		reservedRegisters = append(reservedRegisters, feature.reservedRegs(functionIR)...)
	}
	refineFunctionIR(functionIR, analysis)
	scalarAllocation := allocateScalars(functionIR, analysis, reservedRegisters...)
	registersIR := make(map[ValueID]asm.Register, len(scalarAllocation.registers))
	for id, register := range scalarAllocation.registers {
		registersIR[id] = register
	}
	spillColorsIR, spillColorCount := colorSpilledScalars(scalarAllocation.intervals, scalarAllocation.registers)
	if testing.Testing() {
		if err := verifyScalarAllocation(scalarAllocation, spillColorsIR, reservedRegisters...); err != nil {
			return nil, err
		}
	}
	frameName := "current function"
	if functionPlan.Function != nil {
		frameName = qualifiedFunctionIR(functionPlan.Function)
	}
	b := &backend{
		emitter: emitter{
			functionSym:           functionSymbol,
			symbolAliases:         make(map[string]string),
			collectMetrics:        collectMetrics,
			allowCanonicalElision: !hasControlFlowCycleIR(analysis.IrFunction.Blocks),
		},
		frame: stackFrame{
			limit:  functionPlan.Budget.StackLimit,
			fnName: frameName,
		},
		features:                features,
		irFunction:              analysis.IrFunction,
		fset:                    fset,
		sizes:                   sizes,
		packagePath:             packagePath,
		entry:                   entry,
		contract:                contract,
		coreEnabled:             coreEnabled,
		callSymbolsIR:           callSymbols,
		abiVerdictValues:        make(map[ValueID]bool),
		stackPopSlots:           make(map[*InstructionIR]int16),
		functionPlan:            functionPlan,
		functionPlans:           functionPlans,
		fragmentReadAtStub:      fragmentReadAtStub,
		asyncFailureFunctionsIR: asyncFailureFunctionsIR,
		functionParameters:      functionParameters,
		mapResources:            mapResources,
		channels:                channels,
		slog:                    slog,
		goMaps:                  goMaps,
		async:                   async,
		analysis:                analysis,
		globals:                 analysis.Globals,
		registersIR:             registersIR,
		slotsIR:                 make(map[ValueID]int16),
		localsIR:                make(map[ValueID]localStorage),
		opaqueLocalIR:           make(map[ValueID]bool),
		scratchpad:              scratchpads.Function(analysis.IrFunction),
		aggregatesIR:            make(map[ValueID]localStorage),
		makeSliceStorageIR:      make(map[ValueID]localStorage),
		sliceLengthSlotsIR:      make(map[ValueID]int16),
		sliceCapacitySlotsIR:    make(map[ValueID]int16),
		sliceStartSlotsIR:       make(map[ValueID]int16),
		variadicBackings:        make(map[ValueID]int16),
		deferredRingbufZeroIR:   make(map[ValueID]mapResource),
		stringLengthSlotsIR:     make(map[ValueID]int16),
		stringStorageIR:         make(map[ValueID]localStorage),
		byteSliceStorageIR:      make(map[ValueID]localStorage),
		stringLiterals:          stringLiterals,
		localRodata:             cfg.LocalRodata,
		stringIteratorsIR:       make(map[*InstructionIR]stringIteratorStorage),
		goMapIteratorsIR:        make(map[*InstructionIR]int16),
		goMapNextScratchIR:      make(map[*InstructionIR]int16),
		interfaceTagSlotsIR:     make(map[*InstructionIR]int16),
		functionTagSlotsIR:      make(map[*InstructionIR]int16),
		slicePhiScratchIR:       make(map[*InstructionIR]sliceDescriptorScratch),
		stringPhiScratchIR:      make(map[*InstructionIR]int16),
		aggregateParams:         make(map[ValueID]int16),
		callFrames:              make(map[callFrameKey]callFrameStorage),
		stringsIR:               make(map[*InstructionIR]int16),
		mapScratchIR:            make(map[*InstructionIR]mapCallScratch),
		goMapStorageIR:          make(map[*InstructionIR]localStorage),
		channelLocalStorageIR:   make(map[*InstructionIR]localStorage),
		iterNumLoops:            cfg.IterNumLoops,
		goMapScratchIR:          make(map[*InstructionIR]goMapScratch),
		channelScratch:          make(map[*InstructionIR]channelScratch),
		channelSelectScratch:    make(map[*InstructionIR]channelSelectScratch),
		channelRangeEntries:     channelRangeEntries,
		asyncScratch:            make(map[*InstructionIR]asyncLaunchScratch),
		asyncTimerScratch:       make(map[*InstructionIR]asyncLaunchScratch),
		deferFlags:              make(map[*InstructionIR]int16),
		deferReceiverSlots:      make(map[*InstructionIR]int16),
		deferLoopStorage:        make(map[*InstructionIR]repeatedDeferStorageIR),
		deferOverrides:          make(map[ValueID][]int16),
		deferOverrideUses:       make(map[ValueID]int),
		deferResultStorage:      make(map[*InstructionIR]localStorage),
		tuplePtrSlotsIR:         make(map[*InstructionIR]int16),
		tupleErrSlotsIR:         make(map[*InstructionIR]int16),
		dialErrOutSlotsIR:       make(map[*InstructionIR]int16),
		labelsIR:                make(map[*BlockIR]string),
		edgeLabels:              make(map[string]string),
	}
	if b.scratchpad != nil {
		keyOffset, err := b.allocateAligned(4, 4)
		if err != nil {
			return nil, wrapSourceError(fset, functionIR.Pos, err)
		}
		pointerOffset, err := b.allocate(8)
		if err != nil {
			return nil, wrapSourceError(fset, functionIR.Pos, err)
		}
		b.scratchKeySlot = keyOffset
		b.scratchPointerSlot = pointerOffset
		b.scratchNilLabel = b.newLabel("scratchpad_lookup_failed")
	}
	needsRandomScratch := false
	maxUniqueKeySize := 0
	for _, block := range analysis.IrFunction.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpCall || instruction.Call == nil {
				continue
			}
			if operation, ok := resolveMathRandV2OperationIR(instruction.Call.StaticExt); ok && operation.width == 64 {
				needsRandomScratch = true
			}
			if leafKind, ok := resolveRuntimeLeafOpIR(instruction.Call.StaticExt); ok {
				switch leafKind {
				case runtimeLeafMaphashRand:
					needsRandomScratch = true
				case runtimeLeafUniqueMake:
					if len(instruction.Call.Args) == 1 {
						if arg := analysis.IrFunction.Value(instruction.Call.Args[0]); arg != nil && arg.Type != nil {
							sz := alignTo(int(sizes.Sizeof(arg.Type)), 8)
							if sz > maxUniqueKeySize {
								maxUniqueKeySize = sz
							}
						}
					}
				}
			}
		}
	}
	if needsRandomScratch {
		slot, err := b.allocate(8)
		if err != nil {
			return nil, wrapSourceError(fset, functionIR.Pos, err)
		}
		b.randomScratchSlot = slot
	}
	if maxUniqueKeySize > 0 {
		slot, err := b.allocateAligned(maxUniqueKeySize, 8)
		if err != nil {
			return nil, wrapSourceError(fset, functionIR.Pos, err)
		}
		b.uniqueKeyScratch = slot
		b.uniqueKeyScratchSize = maxUniqueKeySize
	}
	if entry {
		needsCgroupFlag := false
		for _, blk := range functionIR.Blocks {
			for _, inst := range blk.Instructions {
				if inst.Operation == IROpCall && inst.Call != nil {
					ext := inst.Call.ExternalFunction()
					if isCgroupReportCongestion(ext, packagePath) || isCgroupBypassCap(ext, packagePath) {
						needsCgroupFlag = true
						break
					}
				}
			}
			if needsCgroupFlag {
				break
			}
		}
		if needsCgroupFlag {
			slot, err := b.allocate(4)
			if err != nil {
				return nil, wrapSourceError(fset, functionIR.Pos, err)
			}
			b.cgroupFlagSlot = slot
		}
	}
	if !entry {
		if !functionPlan.HasABI {
			return nil, sourceError(fset, functionIR.Pos, "subprogram ABI is missing from the pre-codegen resource plan")
		}
		b.functionABI = functionPlan.ABI
		b.hasIndirectResult = functionPlan.ABI.Kind == RegABI && subprogramUsesIndirectResult(functionIR.Signature)
	}
	b.scalarSpillColorsIR = spillColorsIR
	b.spillSlots = make([]int16, spillColorCount)
	allocColors, allocGroups := colorNonEscapingAllocs(functionIR, analysis.OmittedRangeInstrsIR, sizes)
	allocGroupOffsets := make([]int16, len(allocGroups))
	aggColors, aggGroups := colorDisjointAggregates(functionIR, analysis.OmittedRangeInstrsIR, sizes)
	aggGroupOffsets := make([]int16, len(aggGroups))
	entryParams := len(currentBPF.Entry.ArgumentRegisters)
	if contract.ABIPlan != nil {
		entryParams = len(contract.ABIPlan.Params)
	} else if contract.EntryABI != nil {
		entryParams = len(contract.EntryABI)
	}
	if (entry && len(functionIR.Params) != entryParams) || len(functionIR.Blocks) == 0 {
		return nil, FormatError("ruraq: entry SSA has an invalid shape")
	}
	mapKeyScratchSize, mapValueScratchSize := b.mapScratchSizes()
	if goMaps != nil && goMaps.persistent != nil {
		var key, value int
		for inst, g := range goMaps.persistent.OperationsIR {
			if inst != nil && inst.Block != nil && inst.Block.Function == b.irFunction {
				r := mapResources[g.Name]
				if goMaps.persistent.InnerIR[inst] != nil && r.InnerMap != nil {
					r = *r.InnerMap
				}
				key = max(key, r.KeySize)
				value = max(value, r.ValueSize, r.EventSize)
				if r.Kind == ebpf.Queue {
					key = max(key, 4)
				}
			}
		}
		if key > 0 {
			var err error
			b.resourceScratch.key, err = b.allocateAligned(key, 8)
			if err != nil {
				return nil, err
			}
		}
		if value > 0 {
			var err error
			b.resourceScratch.value, err = b.allocateAligned(value, 8)
			if err != nil {
				return nil, err
			}
		}
	}
	var sharedMapScratch mapCallScratch
	sharedMapScratchAllocated := false
	helperScratchSize := b.helperScratchSize()
	var sharedHelperScratch int16
	sharedHelperScratchAllocated := false
	var sharedDynamicObjectTuple localStorage
	sharedDynamicObjectTupleAllocated := false
	if entry && contract.PreserveContext {
		contextSlot, err := b.allocate(8)
		if err != nil {
			return nil, wrapSourceError(fset, functionIR.Pos, err)
		}
		b.contextSlot = contextSlot
	}
	if entry && contract.ABIPlan != nil {
		for _, param := range contract.ABIPlan.Params {
			if param.SourceIndex < 0 || param.SourceIndex >= len(functionIR.Params) {
				return nil, sourceError(fset, functionIR.Pos, "parameter has no module IR value")
			}
			parameterIR := functionIR.Value(functionIR.Params[param.SourceIndex])
			if parameterIR == nil {
				return nil, sourceError(fset, functionIR.Pos, "parameter has no module IR value")
			}
			if param.Role == paramRoleContext {
				continue
			}
			if param.Role == paramRoleVariadic {
				dataOffset, err := b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, parameterIR.Pos, err)
				}
				lengthOffset, err := b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, parameterIR.Pos, err)
				}
				capacityOffset, err := b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, parameterIR.Pos, err)
				}
				b.slotsIR[parameterIR.ID] = dataOffset
				b.sliceLengthSlotsIR[parameterIR.ID] = lengthOffset
				b.sliceCapacitySlotsIR[parameterIR.ID] = capacityOffset
				b.rememberSliceDescriptorSlotsIR(parameterIR, lengthOffset, capacityOffset)
				if param.VariadicCount > 0 {
					sliceType, ok := param.Typ.(*types.Slice)
					if !ok {
						return nil, wrapSourceError(fset, parameterIR.Pos, FormatError("variadic parameter has non-slice type %s", param.Typ))
					}
					elemType := sliceType.Elem()
					elemSize := int(sizes.Sizeof(elemType))
					backingSize := param.VariadicCount * elemSize
					backingOffset, err := b.allocateAligned(backingSize, int(sizes.Alignof(elemType)))
					if err != nil {
						return nil, wrapSourceError(fset, parameterIR.Pos, err)
					}
					b.variadicBackings[parameterIR.ID] = backingOffset
				}
				continue
			}
			if _, assigned := b.registersIR[parameterIR.ID]; assigned {
				continue
			}
			offset, err := b.allocateValueSlotIR(parameterIR)
			if err != nil {
				return nil, wrapSourceError(fset, parameterIR.Pos, err)
			}
			b.slotsIR[parameterIR.ID] = offset
		}
	} else if entry && contract.EntryABI != nil {
		for _, parameterID := range functionIR.Params {
			parameterIR := functionIR.Value(parameterID)
			if parameterIR == nil {
				return nil, sourceError(fset, functionIR.Pos, "parameter has no module IR value")
			}
			if _, assigned := b.registersIR[parameterIR.ID]; assigned {
				continue
			}
			offset, err := b.allocateValueSlotIR(parameterIR)
			if err != nil {
				return nil, wrapSourceError(fset, parameterIR.Pos, err)
			}
			b.slotsIR[parameterIR.ID] = offset
		}
	}
	if async.FailureFunctionsIR[b.irFunction] {
		b.asyncFailureFlag = true
		if entry {
			offset, err := b.allocate(4)
			if err != nil {
				return nil, wrapSourceError(fset, functionIR.Pos, err)
			}
			b.asyncFailureOffset = offset
		} else {
			offset, err := b.allocate(8)
			if err != nil {
				return nil, wrapSourceError(fset, functionIR.Pos, err)
			}
			b.asyncFailurePointer = offset
		}
	}
	if !entry {
		allowedParams := functionParameterIndexesIR(b.irFunction, b.functionParameters)
		if b.analysis != nil && len(b.analysis.InterfaceParamTypesIR) != 0 {
			for idx, parameterID := range b.irFunction.Params {
				parameter := b.irFunction.Value(parameterID)
				if parameter != nil && b.analysis.InterfaceParamTypesIR[parameter] != nil {
					if allowedParams == nil {
						allowedParams = make(map[int]bool)
					}
					allowedParams[idx] = true
				}
			}
		}
		if !b.fragmentReadAtStub {
			if err := validateSubprogramSignatureWithFunctionParameters(currentBPF.Subprogram, functionIR.Signature, allowedParams); err != nil {
				return nil, wrapSourceError(fset, functionIR.Pos, err)
			}
		}
		if b.functionABI.Kind == FrameABI {
			argumentOffset, err := b.allocate(8)
			if err != nil {
				return nil, wrapSourceError(fset, functionIR.Pos, err)
			}
			b.argumentFramePointer = argumentOffset
			if b.functionABI.HasResults {
				resultOffset, err := b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, functionIR.Pos, err)
				}
				b.resultFramePointer = resultOffset
			}
		} else if b.hasIndirectResult {
			if _, err := layoutSubprogramResults(functionIR.Signature, sizes); err != nil {
				return nil, wrapSourceError(fset, functionIR.Pos, err)
			}
			offset, err := b.allocate(8)
			if err != nil {
				return nil, wrapSourceError(fset, functionIR.Pos, err)
			}
			b.resultPointer = offset
		}
		for _, parameterID := range functionIR.Params {
			parameterIR := functionIR.Value(parameterID)
			if parameterIR == nil {
				return nil, sourceError(fset, functionIR.Pos, "parameter has no module IR value")
			}
			if _, callbackParameter := b.functionParameters[parameterIR]; callbackParameter {
				continue
			}
			if isAggregateType(parameterIR.Type) {
				size := int(sizes.Sizeof(parameterIR.Type))
				alignment := int(sizes.Alignof(parameterIR.Type))
				if size <= 0 || alignment <= 0 || alignment > 8 {
					return nil, sourceError(fset, parameterIR.Pos, "aggregate parameter has an unsupported size or alignment")
				}
				offset, err := b.allocateAligned(size, alignment)
				if err != nil {
					return nil, wrapSourceError(fset, parameterIR.Pos, err)
				}
				b.aggregatesIR[parameterIR.ID] = localStorage{offset: offset, size: size}
				if b.functionABI.Kind != FrameABI {
					pointerOffset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, parameterIR.Pos, err)
					}
					b.aggregateParams[parameterIR.ID] = pointerOffset
				}
				continue
			}
			if supportedSliceParameterType(parameterIR.Type) {
				lengthOffset, err := b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, parameterIR.Pos, err)
				}
				capacityOffset, err := b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, parameterIR.Pos, err)
				}
				b.sliceLengthSlotsIR[parameterIR.ID] = lengthOffset
				b.sliceCapacitySlotsIR[parameterIR.ID] = capacityOffset
				b.rememberSliceDescriptorSlotsIR(parameterIR, lengthOffset, capacityOffset)
			}
			if isStringType(parameterIR.Type) {
				lengthOffset, err := b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, parameterIR.Pos, err)
				}
				b.stringLengthSlotsIR[parameterIR.ID] = lengthOffset
			}
			if _, assigned := b.registersIR[parameterIR.ID]; assigned {
				continue
			}
			offset, err := b.allocateValueSlotIR(parameterIR)
			if err != nil {
				return nil, wrapSourceError(fset, parameterIR.Pos, err)
			}
			b.slotsIR[parameterIR.ID] = offset
		}
		for _, freevarID := range functionIR.FreeVars {
			freevarIR := functionIR.Value(freevarID)
			if freevarIR == nil {
				return nil, sourceError(fset, functionIR.Pos, "closure free variable has no module IR value")
			}
			if isScalar(freevarIR.Type) {
				offset, err := b.allocateValueSlotIR(freevarIR)
				if err != nil {
					return nil, wrapSourceError(fset, freevarIR.Pos, err)
				}
				b.slotsIR[freevarIR.ID] = offset
				continue
			}
			pointer, ok := types.Unalias(freevarIR.Type).Underlying().(*types.Pointer)
			if !ok || !isMemoryType(pointer.Elem()) {
				return nil, sourceError(fset, freevarIR.Pos, "closure free variable must point to supported local memory")
			}
			offset, err := b.allocate(8)
			if err != nil {
				return nil, wrapSourceError(fset, freevarIR.Pos, err)
			}
			b.slotsIR[freevarIR.ID] = offset
		}
	}
	for _, block := range b.irFunction.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpMakeChan {
				continue
			}
			var local *localChannelResource
			if channels != nil {
				local = channels.ByLocalIR[instruction]
			}
			if local == nil {
				return nil, sourceError(fset, instruction.Position, "local channel has no resource plan")
			}
			storageSize := localChannelSlotsOffset + int(local.Capacity)*local.ElementSize
			offset, err := b.allocateAligned(storageSize, max(4, local.ElementAlign))
			if err != nil {
				return nil, wrapSourceError(fset, instruction.Position, WrapError("local channel backing", err))
			}
			b.channelLocalStorageIR[instruction] = localStorage{offset: offset, size: storageSize}
		}
	}
	// Plan instruction storage in MIR order. Source nodes are looked up only
	// for allocation helpers that have not yet moved to typed IR inputs.
	for _, blockIR := range b.irFunction.Blocks {
		label := b.newLabel("block")
		b.labelsIR[blockIR] = label
		for _, instructionIR := range blockIR.Instructions {
			if b.analysis.OmittedRangeInstrsIR[instructionIR] {
				continue
			}
			if instructionIR.Operation == IROpCall && goMaps != nil && persistentHandlesIR(goMaps.persistent, instructionIR) {
				if g := goMaps.persistent.OperationsIR[instructionIR]; g != nil && goMaps.persistent.InnerIR[instructionIR] == nil && mapResources[g.Name].InnerMap != nil {
					off, err := b.allocate(8)
					if err != nil {
						return nil, err
					}
					b.rememberTuplePointerSlot(instructionIR, off)
					b.slotsIR[instructionIR.ID] = off
					continue
				}
			}
			if goMaps != nil && goMaps.persistent != nil {
				if global := goMaps.persistent.OperationsIR[instructionIR]; global != nil && goMaps.persistent.InnerIR[instructionIR] == nil && mapResources[global.Name].InnerMap != nil {
					switch instructionIR.Operation {
					case IROpLookup, IROpIndexAddr:
						off, err := b.allocate(8)
						if err != nil {
							return nil, err
						}
						b.rememberTuplePointerSlot(instructionIR, off)
						b.slotsIR[instructionIR.ID] = off
					}
				}
			}
			if instructionIR.Operation == IROpMakeMap {
				instance, planned := goMaps.instanceForIR(instructionIR)
				if !planned {
					return nil, sourceError(fset, instructionIR.Position, "native Go map has no resource plan")
				}
				offset, err := b.allocateAligned(instance.size, instance.alignment)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				b.goMapStorageIR[instructionIR] = localStorage{offset: offset, size: instance.size}
			}
			_, plannedMapOperation := goMaps.instanceForIR(instructionIR)
			isRange := instructionIR.Operation == IROpRange
			isNext := instructionIR.Operation == IROpNext
			if plannedMapOperation && !isRange && !isNext {
				scratch, err := b.allocateGoMapScratchIR(instructionIR)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				b.goMapScratchIR[instructionIR] = scratch
			}
			if instructionIR.Operation == IROpDefer {
				deferredIR := instructionIR
				var err error
				if rawPlan, repeated := analysis.DeferLoopPlansIR[deferredIR]; repeated {
					plan, _ := rawPlan.Raw.(repeatedDeferPlanIR)
					offset, err := b.allocateAligned(int(plan.totalSize), int(plan.alignment))
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.deferLoopStorage[deferredIR] = repeatedDeferStorageIR{plan: plan, offset: offset}
				} else {
					offset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.deferFlags[deferredIR] = offset
				}
				if ownership := functionPlanOwnership(b.functionPlan); ownership != nil {
					if _, isConsuming := ownership.DeferredRelease(deferredIR); isConsuming {
						recvOffset, err := b.allocate(8)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						b.deferReceiverSlots[deferredIR] = recvOffset
						continue
					}
				}
				if arena := functionPlanArena(b.functionPlan); arena != nil {
					if _, isArenaRelease := arena.Defers[deferredIR]; isArenaRelease {
						continue
					}
				}
				if calleeIR := deferredIR.Call.StaticCallee; calleeIR != nil {
					if err := b.allocateCallFramesIR(deferredIR, []*FunctionIR{calleeIR}); err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
				}
				if calleeIR := deferredIR.Call.StaticCallee; calleeIR != nil {
					var calleeABI CallLayout
					if callSitePlan, ok := b.plannedCallSiteIR(deferredIR, calleeIR); ok {
						calleeABI = callSitePlan.Layout
					} else {
						if _, sourceModuleCall := b.functionPlans[calleeIR]; sourceModuleCall {
							return nil, sourceError(fset, instructionIR.Position, "deferred callee call plan is missing from the pre-codegen resource plan")
						}
						// BPF API methods are lowered as compiler intrinsics and are
						// not members of the source module's reachable subprogram set.
						freeVarTypes := make([]types.Type, 0, len(calleeIR.FreeVars))
						for _, freevarID := range calleeIR.FreeVars {
							freevar := calleeIR.Value(freevarID)
							if freevar == nil {
								return nil, sourceError(fset, instructionIR.Position, "deferred callee has an invalid closure capture")
							}
							freeVarTypes = append(freeVarTypes, freevar.Type)
						}
						calleeABI, err = planSubprogramABISignatureIR(calleeIR.Signature, freeVarTypes, sizes, b.asyncFailureFunctionsIR[calleeIR], nil, nil)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
					}
					if calleeABI.Kind == RegABI && subprogramUsesIndirectResult(calleeIR.Signature) {
						resultLayout, err := layoutSubprogramResults(calleeIR.Signature, sizes)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						resultOffset, err := b.allocateAligned(resultLayout.Size, resultLayout.Alignment)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						b.deferResultStorage[deferredIR] = localStorage{offset: resultOffset, size: resultLayout.Size}
					}
				}
				continue
			}
			if instructionIR.Operation == IROpCall {
				callIR := instructionIR
				if callIR.Call == nil {
					return nil, sourceError(fset, callIR.Position, "call is missing from module IR")
				}
				byteOperation, isByteOperation := resolveByteSliceOperationIR(callIR.Call.StaticExt)
				stringOperation, isStringOperation := resolveStringSequenceOperationIR(callIR.Call.StaticExt)
				if isByteOperation && (byteOperation == byteSliceCutPrefix || byteOperation == byteSliceCutSuffix) ||
					isStringOperation && (stringOperation == byteSliceCutPrefix || stringOperation == byteSliceCutSuffix) {
					if isByteOperation {
						for _, argumentID := range callIR.Call.Args {
							argument := b.irFunction.Value(argumentID)
							if argument == nil || !isSliceType(argument.Type) {
								continue
							}
							if _, exactLength := staticSequenceLengthIR(b.irFunction, argument, "len"); !exactLength {
								continue
							}
							if _, exactCapacity := staticSequenceLengthIR(b.irFunction, argument, "cap"); !exactCapacity {
								continue
							}
							if _, exists := b.sliceLengthSlotsIR[argumentID]; !exists {
								offset, err := b.allocate(8)
								if err != nil {
									return nil, wrapSourceError(fset, callIR.Position, err)
								}
								b.sliceLengthSlotsIR[argumentID] = offset
							}
							if _, exists := b.sliceCapacitySlotsIR[argumentID]; !exists {
								offset, err := b.allocate(8)
								if err != nil {
									return nil, wrapSourceError(fset, callIR.Position, err)
								}
								b.sliceCapacitySlotsIR[argumentID] = offset
							}
						}
					}
					resultType := callIR.Call.Signature().Results().At(0).Type()
					descriptorSize := int(sizes.Sizeof(resultType))
					descriptorAlignment := int(sizes.Alignof(resultType))
					if descriptorSize <= 0 || descriptorAlignment <= 0 || descriptorAlignment > 8 {
						return nil, sourceError(fset, callIR.Position, "CutPrefix/CutSuffix result descriptor has unsupported size or alignment")
					}
					descriptorOffset, err := b.allocateAligned(descriptorSize, descriptorAlignment)
					if err != nil {
						return nil, wrapSourceError(fset, callIR.Position, err)
					}
					foundOffset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, callIR.Position, err)
					}
					b.rememberTupleSlots(instructionIR, descriptorOffset, foundOffset)
				}
				if isNetfilterPacketReadAtIntrinsic(callIR.Call.ExternalFunction(), b.packagePath) {
					off, err := b.allocate(16)
					if err != nil {
						return nil, wrapSourceError(fset, callIR.Position, err)
					}
					b.rememberTupleSlots(instructionIR, off, off+8)
				}
				if fnvReceiver(callIR) != nil && callIR.Call.Method != nil && callIR.Call.Method.Name() == "Write" {
					off, err := b.allocate(16)
					if err != nil {
						return nil, err
					}
					b.rememberTupleSlots(instructionIR, off, off+8)
					if len(callIR.Call.Args) == 1 {
						data := b.irFunction.Value(callIR.Call.Args[0])
						if data != nil {
							if _, static := staticSliceLayoutOfIR(b.irFunction, data, make(map[ValueID]bool)); static {
								if _, exists := b.sliceLengthSlotsIR[data.ID]; !exists {
									lengthOffset, err := b.allocate(8)
									if err != nil {
										return nil, wrapSourceError(fset, callIR.Position, err)
									}
									b.sliceLengthSlotsIR[data.ID] = lengthOffset
								}
							}
						}
					}
				}

				if ownership := functionPlanOwnership(b.functionPlan); ownership != nil {
					if op, hasOp := ownership.Call(callIR); hasOp {
						switch op.Kind {
						case dynamicObjectDialUDP, dynamicObjectSocketWrite, dynamicObjectFileReadAt:
							var ptrOff, errOff int16
							if tupleResultsHaveSameBlockExtractsIR(b.irFunction, callIR) {
								if !sharedDynamicObjectTupleAllocated {
									off, err := b.allocateAligned(16, 8)
									if err != nil {
										return nil, wrapSourceError(fset, callIR.Position, err)
									}
									sharedDynamicObjectTuple = localStorage{offset: off, size: 16}
									sharedDynamicObjectTupleAllocated = true
								}
								ptrOff, errOff = sharedDynamicObjectTuple.offset, sharedDynamicObjectTuple.offset+8
							} else {
								var err error
								ptrOff, err = b.allocate(8)
								if err != nil {
									return nil, wrapSourceError(fset, callIR.Position, err)
								}
								errOff, err = b.allocate(8)
								if err != nil {
									return nil, wrapSourceError(fset, callIR.Position, err)
								}
							}
							b.rememberTupleSlots(instructionIR, ptrOff, errOff)
						}
						if op.Kind == dynamicObjectDialUDP {
							if len(callIR.Call.Args) > 0 {
								if arg := b.irFunction.Value(callIR.Call.Args[0]); arg != nil && arg.IsConst() && b.zeroAggregateScratch == 0 {
									off, err := b.allocateAligned(32, 8)
									if err != nil {
										return nil, wrapSourceError(fset, callIR.Position, err)
									}
									b.zeroAggregateScratch = off
								}
							}
						}
						switch op.Kind {
						case dynamicObjectDialUDP:
							scratchSize := 32
							if kl, ok := ownership.KsockLayout.(*ksockBTFLayout); ok && kl != nil && int(kl.addrUnionSize) > scratchSize {
								scratchSize = int(kl.addrUnionSize)
							}
							scratchSize = alignTo(scratchSize, 8)
							if b.ksockScratch == 0 {
								off, err := b.allocateAligned(scratchSize, 8)
								if err != nil {
									return nil, wrapSourceError(fset, callIR.Position, err)
								}
								b.ksockScratch = off
							}
						case dynamicObjectKptrAcquire, dynamicObjectKptrSwap, dynamicObjectKptrStore, dynamicObjectKptrSet, dynamicObjectKptrClear, dynamicObjectSocketWrite:
							if b.ksockScratch == 0 {
								off, err := b.allocateAligned(16, 8)
								if err != nil {
									return nil, wrapSourceError(fset, callIR.Position, err)
								}
								b.ksockScratch = off
							}
							if op.Kind == dynamicObjectKptrSet {
								size := int(sizes.Sizeof(op.Object))
								if size <= b.objectValueScratchSize {
									break
								}
								off, err := b.allocateAligned(size, 8)
								if err != nil {
									return nil, wrapSourceError(fset, callIR.Position, err)
								}
								b.objectValueScratch = off
								b.objectValueScratchSize = size
							}
						case dynamicObjectFileReadAt:
							if b.fileDynptrSlot == 0 {
								off, err := b.allocateAligned(16, 8)
								if err != nil {
									return nil, wrapSourceError(fset, callIR.Position, err)
								}
								b.fileDynptrSlot = off
							}
							if b.fileReadScratch == 0 {
								off, err := b.allocateAligned(32, 8)
								if err != nil {
									return nil, wrapSourceError(fset, callIR.Position, err)
								}
								b.fileReadScratch = off
							}
						}
					}
				}
				if callIR.Call != nil && b.fileDynptrSlot == 0 &&
					(isNetfilterPacketReadAtIntrinsic(callIR.Call.StaticExt, b.packagePath) ||
						(callIR.Call.IsInvoke && callIR.Call.Method != nil && callIR.Call.Method.Name() == "ReadAt" && b.contract.Kind == ebpf.Netfilter)) {
					off, err := b.allocateAligned(16, 8)
					if err != nil {
						return nil, wrapSourceError(fset, callIR.Position, err)
					}
					b.fileDynptrSlot = off
				}
				if callIR.Call != nil &&
					(callIR.Call.StaticResolution.Contract == exactContractNetip || isResourceMethodIR(callIR.Call.StaticExt, b.packagePath)) && b.zeroAggregateScratch == 0 {
					for _, argID := range callIR.Call.Args {
						arg := b.irFunction.Value(argID)
						if arg != nil && arg.IsConst() && isAggregateType(arg.Type) {
							off, err := b.allocateAligned(32, 8)
							if err != nil {
								return nil, wrapSourceError(fset, callIR.Position, err)
							}
							b.zeroAggregateScratch = off
							break
						}
					}
				}
				var irTargets []*FunctionIR
				for _, plannedCall := range b.functionPlan.CallSites {
					if plannedCall.IR.Site == instructionIR && plannedCall.IR.Callee != nil {
						irTargets = appendUniqueFunctionIR(irTargets, plannedCall.IR.Callee)
					}
				}
				if len(irTargets) == 0 {
					if callValue := b.irFunction.Value(instructionIR.Call.Value); callValue != nil && callValue.Kind == ValParam {
						if callback, planned := b.functionParameters[callValue]; planned && callback.Target != nil {
							irTargets = appendUniqueFunctionIR(irTargets, callback.Target)
						}
					}
				}
				for _, target := range irTargets {
					if callSite, planned := b.plannedCallSiteIR(instructionIR, target); planned &&
						callSite.Layout.Kind == FrameABI && callSite.Layout.Arguments.Size == 0 &&
						invalidStringReturnLifetimeIR(target) {
						return nil, sourceError(fset, callIR.Position, "returned string must have bounded storage whose backing outlives the callee")
					}
				}
				if err := b.allocateCallFramesIR(instructionIR, irTargets); err != nil {
					return nil, wrapSourceError(fset, callIR.Position, err)
				}
			}
			if instructionIR.Operation == IROpGo {
				site := async.ByLaunchIR[instructionIR]
				if site == nil {
					return nil, sourceError(fset, instructionIR.Position, "asynchronous launch has no validated workqueue site")
				}
				scratch := asyncLaunchScratch{arguments: make([]int16, len(site.Arguments))}
				var err error
				scratch.key, err = b.allocate(4)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				scratch.value, err = b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				for index, argument := range site.Arguments {
					width := max(1, scalarWidth(argument.Typ)/8)
					scratch.arguments[index], err = b.allocateAligned(width, min(8, width))
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
				}
				b.asyncScratch[instructionIR] = scratch
				continue
			}
			if instructionIR.Operation == IROpCall && async.ByTimerCallIR[instructionIR] != nil {
				scratch := asyncLaunchScratch{}
				var err error
				scratch.key, err = b.allocate(4)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				scratch.value, err = b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				b.asyncTimerScratch[instructionIR] = scratch
			}
			if instructionIR.Operation == IROpSelect {
				selectIR := instructionIR
				selection, supported := channels.SelectsIR[selectIR]
				if !supported {
					continue
				}
				if selectionHasBufferedChannel(selection) {
					scratch, err := b.allocateChannelSelectScratch(selectIR, selection)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.channelSelectScratch[selectIR] = scratch
				}
				continue
			}
			if instructionIR.Operation == IROpRange {
				if len(instructionIR.Args) != 1 {
					return nil, sourceError(fset, instructionIR.Position, "range instruction has invalid IR operands")
				}
				rangeValueIR := b.irFunction.Value(instructionIR.Args[0])
				if rangeValueIR == nil {
					return nil, sourceError(fset, instructionIR.Position, "range source is missing from module IR")
				}
				if isStringType(rangeValueIR.Type) {
					rangeIR := instructionIR
					maximum, proven := boundedStringLengthIR(rangeValueIR, analysis, make(map[*ValueIR]bool))
					if !proven {
						return nil, sourceError(fset, instructionIR.Position, "string range requires a statically proven byte-length bound")
					}
					if err := b.allocateStringIterator(rangeIR, maximum); err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
				} else if _, isMap := types.Unalias(rangeValueIR.Type).Underlying().(*types.Map); isMap {
					rangeIR := instructionIR
					if _, planned := goMaps.instanceForIR(rangeIR); !planned {
						return nil, sourceError(fset, instructionIR.Position, "Go map range has no bounded iteration plan")
					}
					offset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.goMapIteratorsIR[rangeIR] = offset
				}
				continue
			}
			if instructionIR.Operation == IROpNext {
				nextIR := instructionIR
				if instance, planned := goMaps.instanceForIR(nextIR); planned {
					extractsIR := goMapNextExtracts(nextIR)
					if isAggregateType(instance.keyType) && extractsIR[1] != nil && isAggregateType(extractsIR[1].Type) && extractsIR[2] != nil {
						offset, err := b.allocate(8)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						b.goMapNextScratchIR[nextIR] = offset
						b.goMapNextScratchIR[nextIR] = offset
					}
				}
				continue
			}
			if instructionIR.Operation == IROpLookup && instructionIR.CommaOk {
				continue
			}
			value := b.irFunction.Value(instructionIR.ID)
			if value == nil {
				continue
			}
			if instructionIR.Operation == IROpSelect {
				continue
			}
			if instructionIR.Operation == IROpFieldAddr {
				if _, kernel := analysis.KernelFieldsIR[instructionIR]; kernel {
					continue
				}
			}
			if instructionIR.Operation == IROpUnOp && instructionIR.Token == token.MUL && len(instructionIR.Args) == 1 && b.globals != nil {
				if operand := b.irFunction.Value(instructionIR.Args[0]); operand != nil && operand.Kind == ValGlobal && operand.Global != nil {
					if _, isFoldedOnceVal := b.globals.FoldedOnceValuesIR[operand.Global]; isFoldedOnceVal {
						continue
					}
				}
			}
			if instructionIR.Operation == IROpCall && b.globals != nil {
				if _, info, isFoldedOnceVal := mir.FoldedOnceValueCallForInst(b.irFunction, instructionIR, b.globals); isFoldedOnceVal && len(info.Results) > 1 {
					continue
				}
			}
			constantNetipDereference := false
			if instructionIR.Operation == IROpUnOp && instructionIR.Token == token.MUL && len(instructionIR.Args) == 1 &&
				isNetipType(value.Type) && b.globals != nil {
				operand := b.irFunction.Value(instructionIR.Args[0])
				constantNetipDereference = operand != nil && operand.Kind == ValGlobal && operand.Global != nil &&
					b.globals.NetipValuesIR[operand.Global] != nil
			}
			if value.IsConst() && !constantNetipDereference {
				continue
			}
			if _, staticFunctionValue := staticFunctionValueTargetsIR(value, make(map[ValueID]bool)); staticFunctionValue {
				if instructionIR.Operation == IROpPhi && staticFunctionPhiNeedsTagIR(instructionIR) {
					offset, err := b.allocate(1)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.functionTagSlotsIR[instructionIR] = offset
				}
				continue
			}
			if isStringType(value.Type) {
				if _, exists := b.stringLengthSlotsIR[instructionIR.ID]; !exists {
					offset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.stringLengthSlotsIR[instructionIR.ID] = offset
				}
				if (instructionIR.Operation == IROpBinOp && instructionIR.Token == token.ADD) || instructionIR.Operation == IROpConvert {
					stringIR := value
					maximum, proven := boundedStringLengthIR(stringIR, analysis, make(map[*ValueIR]bool))
					if !proven {
						message := "string conversion requires statically bounded source storage"
						if instructionIR.Operation == IROpBinOp {
							message = "string concatenation requires statically bounded operands"
						}
						return nil, sourceError(fset, instructionIR.Position, message)
					}
					if err := b.allocateStringBacking(stringIR, maximum); err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
				}
			}
			if instructionIR.Operation == IROpExtract && instructionIR.FieldIdx == 0 && isByteSliceType(instructionIR.Type) {
				if len(instructionIR.Args) == 1 {
					tuple := b.irFunction.Value(instructionIR.Args[0])
					if tuple != nil && tuple.Def != nil && tuple.Def.Call != nil {
						operation, supported := resolveByteSliceOperationIR(tuple.Def.Call.StaticExt)
						if supported && (operation == byteSliceCutPrefix || operation == byteSliceCutSuffix) {
							lengthOffset, err := b.allocate(8)
							if err != nil {
								return nil, wrapSourceError(fset, instructionIR.Position, err)
							}
							capacityOffset, err := b.allocate(8)
							if err != nil {
								return nil, wrapSourceError(fset, instructionIR.Position, err)
							}
							b.sliceLengthSlotsIR[instructionIR.ID] = lengthOffset
							b.sliceCapacitySlotsIR[instructionIR.ID] = capacityOffset
							b.rememberSliceDescriptorSlotsIR(b.irFunction.Value(instructionIR.ID), lengthOffset, capacityOffset)
						}
					}
				}
			}
			if instructionIR.Operation == IROpConvert {
				conversionSource := b.irFunction.Value(instructionIR.Args[0])
				if sliceType, ok := types.Unalias(instructionIR.Type).Underlying().(*types.Slice); ok && conversionSource != nil && isByteType(sliceType.Elem()) && isStringType(conversionSource.Type) {
					conversionValueIR := b.irFunction.Value(instructionIR.Args[0])
					maximum, proven := boundedStringLengthIR(conversionValueIR, analysis, make(map[*ValueIR]bool))
					if !proven {
						return nil, sourceError(fset, instructionIR.Position, "string to byte slice conversion requires a statically proven length bound")
					}
					if err := b.allocateByteSliceBacking(b.irFunction.Value(instructionIR.ID), maximum); err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
				}
			}
			if instructionIR.Operation == IROpAlloc {
				if goMaps != nil && goMaps.persistent != nil && goMaps.persistent.OmittedIR[instructionIR] {
					continue
				}
				if b.localRodata != nil && b.localRodata.omitted[instructionIR] {
					continue
				}
				allocationValue := b.irFunction.Value(instructionIR.ID)
				_, capturedForAsync := async.CapturedValues[allocationValue]
				callbackAllocation := callbackClosureAllocationCanStayOnStackIR(instructionIR, analysis.FunctionParameterIR)
				deferredOpaqueCapture := deferredOpaqueContextCaptureIR(instructionIR, b.packagePath)
				if instructionIR.Heap && !capturedForAsync && !canKeepCommOnStackIR(instructionIR, b.irFunction, b.packagePath) && !canKeepNonEscapingAllocationOnStackIR(instructionIR, analysis) && !isContextAllocationIR(instructionIR, b.packagePath) && !callbackAllocation && !deferredOpaqueCapture {
					return nil, sourceError(fset, instructionIR.Position, "heap allocation is not supported")
				}
				pointer, ok := types.Unalias(instructionIR.Type).Underlying().(*types.Pointer)
				if ok && isContextPointerType(instructionIR.Type, b.packagePath) {
					b.opaqueLocalIR[instructionIR.ID] = true
					continue
				}
				if !ok || !isMemoryType(pointer.Elem()) && !isChannelType(pointer.Elem()) && !isUniqueHandleWordType(pointer.Elem()) && !isAggregateWithUniqueHandle(pointer.Elem()) && !isNetInterfaceType(pointer.Elem()) {
					return nil, sourceError(fset, instructionIR.Position, fmt.Sprintf("local values of type %s are not supported", instructionIR.Type))
				}
				size := int(sizes.Sizeof(pointer.Elem()))
				alignment := int(sizes.Alignof(pointer.Elem()))
				if size < 0 || alignment <= 0 || alignment > 8 {
					return nil, sourceError(fset, instructionIR.Position, "local type has an unsupported size or alignment")
				}
				if scratch, planned := b.scratchpadAlloc(instructionIR); planned {
					b.localsIR[instructionIR.ID] = localStorage{
						size: scratch.Size, scratchMap: b.scratchpad.MapName,
						scratchOffset: scratch.Offset, scratchPointer: b.scratchPointerSlot,
					}
					continue
				}
				if color, colored := allocColors[instructionIR.ID]; colored {
					localOffset := allocGroupOffsets[color]
					if localOffset == 0 {
						group := allocGroups[color]
						var err error
						localOffset, err = b.allocateAligned(group.size, group.alignment)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						allocGroupOffsets[color] = localOffset
					}
					b.localsIR[instructionIR.ID] = localStorage{offset: localOffset, size: size}
					continue
				}
				localOffset, err := b.allocateAligned(size, alignment)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				b.localsIR[instructionIR.ID] = localStorage{offset: localOffset, size: size}
				continue
			}
			if instructionIR.Operation == IROpMakeSlice {
				capacity, proven := analysis.MakeSliceBoundsIR[instructionIR]
				if !proven {
					return nil, sourceError(fset, instructionIR.Position, "slice allocation has no bounded backing proof")
				}
				sliceType, ok := types.Unalias(instructionIR.Type).Underlying().(*types.Slice)
				if !ok {
					return nil, sourceError(fset, instructionIR.Position, "slice allocation has an invalid type")
				}
				elementSize := sizes.Sizeof(sliceType.Elem())
				alignment := int(sizes.Alignof(sliceType.Elem()))
				if elementSize < 0 || elementSize > 0 && capacity > int64(math.MaxInt)/elementSize || alignment <= 0 || alignment > 8 {
					return nil, sourceError(fset, instructionIR.Position, "slice allocation has an unsupported backing size or alignment")
				}
				backingSize := int(capacity * elementSize)
				var backing localStorage
				if scratch, planned := b.scratchpadAlloc(instructionIR); planned {
					backing = localStorage{
						size: scratch.Size, scratchMap: b.scratchpad.MapName,
						scratchOffset: scratch.Offset, scratchPointer: b.scratchPointerSlot,
					}
				} else {
					backingOffset, err := b.allocateAligned(backingSize, alignment)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					backing = localStorage{offset: backingOffset, size: backingSize}
				}
				b.makeSliceStorageIR[instructionIR.ID] = backing
				lengthOffset, err := b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				capacityOffset, err := b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				b.sliceLengthSlotsIR[instructionIR.ID] = lengthOffset
				b.sliceCapacitySlotsIR[instructionIR.ID] = capacityOffset
				b.rememberSliceDescriptorSlotsIR(b.irFunction.Value(instructionIR.ID), lengthOffset, capacityOffset)
			}
			if instructionIR.Operation == IROpSlice {
				if goMaps != nil && goMaps.persistent != nil && goMaps.persistent.OmittedIR[instructionIR] {
					continue
				}
				sliceIR := instructionIR
				sliceValueIR := b.irFunction.Value(sliceIR.ID)
				if sliceValueIR == nil {
					return nil, sourceError(fset, instructionIR.Position, "slice value is missing from module IR")
				}
				if len(sliceIR.Args) == 0 {
					return nil, sourceError(fset, instructionIR.Position, "slice instruction has no IR operand")
				}
				sliceSource := b.irFunction.Value(sliceIR.Args[0])
				if sliceSource == nil {
					return nil, sourceError(fset, instructionIR.Position, "slice source is missing from module IR")
				}
				if isStringType(sliceSource.Type) {
					// String slices carry a pointer and runtime byte length, not a Go
					// slice descriptor with independently tracked capacity slots.
					// Keep the backing pointer in a verifier-recognized stack spill so
					// later lowering can reload it after scratch registers are reused.
					if _, exists := b.slotsIR[instructionIR.ID]; !exists {
						offset, err := b.allocateValueSlotIR(sliceValueIR)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						b.slotsIR[instructionIR.ID] = offset
					}
					continue
				}
				_, packetView := analysis.PacketsIR[sliceIR.ID]
				if _, _, isROSlice := rodataSliceGlobalForValueIR(b.irFunction, sliceValueIR, b.globals); isROSlice {
					if _, assigned := b.registersIR[instructionIR.ID]; !assigned {
						if _, exists := b.slotsIR[instructionIR.ID]; !exists {
							offset, err := b.allocateValueSlotIR(sliceValueIR)
							if err != nil {
								return nil, wrapSourceError(fset, instructionIR.Position, err)
							}
							b.slotsIR[instructionIR.ID] = offset
						}
					}
					continue
				}
				if _, static := staticSliceLayoutOfIR(b.irFunction, sliceValueIR, make(map[ValueID]bool)); !static && !packetView {
					if _, proven := analysis.DynamicSliceBoundsIR[instructionIR]; !proven {
						return nil, sourceError(fset, instructionIR.Position, "slice has no dynamic bounds proof")
					}
					lengthOffset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					capacityOffset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.sliceLengthSlotsIR[instructionIR.ID] = lengthOffset
					b.sliceCapacitySlotsIR[instructionIR.ID] = capacityOffset
					b.rememberSliceDescriptorSlotsIR(sliceValueIR, lengthOffset, capacityOffset)
					proof := analysis.DynamicSliceBoundsIR[instructionIR]
					if sliceFeedsOnlyCopyIR(instructionIR) && proof.StartOffset.Min.Cmp(proof.StartOffset.Max) != 0 {
						startOffset, err := b.allocate(8)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						b.sliceStartSlotsIR[instructionIR.ID] = startOffset
						b.rememberSliceStartSlotIR(sliceValueIR, startOffset)
					}
				}
			}
			if instructionIR.Operation == IROpCall && instructionIR.Call != nil {
				callIR := instructionIR
				if isTrimRight(callIR) || isUnsafeSliceCallIR(callIR.Call) || (isCommMethod(callIR.Call.StaticExt, b.packagePath) && isByteSliceType(callIR.Type)) {
					if isUnsafeSliceCallIR(callIR.Call) {
						if err := validateUnsafeSliceCallIR(callIR, analysis); err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
					}
					lengthOffset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					capacityOffset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.sliceLengthSlotsIR[instructionIR.ID] = lengthOffset
					b.sliceCapacitySlotsIR[instructionIR.ID] = capacityOffset
					b.rememberSliceDescriptorSlotsIR(b.irFunction.Value(instructionIR.ID), lengthOffset, capacityOffset)
				}
				if channels != nil && callIR != nil && callIR.Call != nil && callIR.Call.Builtin == "len" {
					if resolution := channels.LengthsIR[callIR]; resolution.Resource != nil {
						scratch, err := b.allocateChannelScratch(callIR, resolution)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						b.channelScratch[callIR] = scratch
					}
				}
				if _, proven := analysis.DynamicAppendBoundsIR[instructionIR]; proven {
					lengthOffset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					capacityOffset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.sliceLengthSlotsIR[instructionIR.ID] = lengthOffset
					b.sliceCapacitySlotsIR[instructionIR.ID] = capacityOffset
					b.rememberSliceDescriptorSlotsIR(b.irFunction.Value(instructionIR.ID), lengthOffset, capacityOffset)
				}
			}
			if instructionIR.Operation == IROpPhi {
				if isStringType(instructionIR.Type) {
					if _, bounded := boundedStringLengthIR(b.irFunction.Value(instructionIR.ID), analysis, make(map[*ValueIR]bool)); bounded {
						scratchLength, err := b.allocate(8)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						b.stringPhiScratchIR[instructionIR] = scratchLength
					}
				}
				if _, proven := analysis.DynamicPhiSlicesIR[instructionIR]; proven {
					lengthOffset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					capacityOffset, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.sliceLengthSlotsIR[instructionIR.ID] = lengthOffset
					b.sliceCapacitySlotsIR[instructionIR.ID] = capacityOffset
					b.rememberSliceDescriptorSlotsIR(b.irFunction.Value(instructionIR.ID), lengthOffset, capacityOffset)
					scratchLength, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					scratchCapacity, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.slicePhiScratchIR[instructionIR] = sliceDescriptorScratch{length: scratchLength, capacity: scratchCapacity}
				}
			}
			resultStorageAllocated := false
			isFoldedOnceValCall := false
			if instructionIR.Operation == IROpCall && b.globals != nil {
				_, _, isFoldedOnceValCall = mir.FoldedOnceValueCallForInst(b.irFunction, instructionIR, b.globals)
			}
			callSignature := callSignatureIR(b.irFunction, instructionIR)
			if !isFoldedOnceValCall && instructionIR.Operation == IROpCall && callSignature != nil {
				if frame, found := b.callFrameForResultsIR(instructionIR); found && frame.layout.HasResults &&
					(callSignature.Results().Len() > 1 || isAggregateType(instructionIR.Type)) {
					b.aggregatesIR[instructionIR.ID] = frame.results
					resultStorageAllocated = true
				}
			}
			if !isFoldedOnceValCall && instructionIR.Operation == IROpCall && callSignature != nil && !resultStorageAllocated && subprogramUsesIndirectResult(callSignature) && !b.hasFrameCallIR(instructionIR) {
				layout, err := layoutSubprogramResults(callSignature, sizes)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				var offset int16
				if color, colored := aggColors[instructionIR.ID]; colored &&
					aggGroups[color].size >= layout.Size && aggGroups[color].alignment >= layout.Alignment {
					offset = aggGroupOffsets[color]
					if offset == 0 {
						group := aggGroups[color]
						offset, err = b.allocateAligned(group.size, group.alignment)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						aggGroupOffsets[color] = offset
					}
				} else {
					offset, err = b.allocateAligned(layout.Size, layout.Alignment)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
				}
				b.aggregatesIR[instructionIR.ID] = localStorage{offset: offset, size: layout.Size}
				resultStorageAllocated = true
			} else if !resultStorageAllocated && (isAggregateType(instructionIR.Type) || isAggregateWithUniqueHandle(instructionIR.Type)) {
				if b.localRodata != nil && b.localRodata.omitted[instructionIR] {
					continue
				}
				size := int(sizes.Sizeof(instructionIR.Type))
				alignment := int(sizes.Alignof(instructionIR.Type))
				if size < 0 || alignment <= 0 || alignment > 8 {
					return nil, sourceError(fset, instructionIR.Position, "aggregate value has an unsupported size or alignment")
				}
				var offset int16
				if color, colored := aggColors[instructionIR.ID]; colored {
					offset = aggGroupOffsets[color]
					if offset == 0 {
						group := aggGroups[color]
						var err error
						offset, err = b.allocateAligned(group.size, group.alignment)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						aggGroupOffsets[color] = offset
					}
				} else {
					var err error
					offset, err = b.allocateAligned(size, alignment)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
				}
				b.aggregatesIR[instructionIR.ID] = localStorage{offset: offset, size: size}
				resultStorageAllocated = true
			}
			if !resultStorageAllocated {
				if instructionIR.Operation == IROpCall && callSignature != nil && callSignature.Results().Len() == 0 &&
					!isDebugPrint(instructionIR) {
					continue
				}
			}
			if !resultStorageAllocated {
				if _, assigned := b.registersIR[instructionIR.ID]; !assigned {
					if _, exists := b.slotsIR[instructionIR.ID]; !exists {
						valueIR := b.irFunction.Value(instructionIR.ID)
						if b.canSkipDeadValueSlotIR(instructionIR, valueIR) {
							continue
						}
						offset, err := b.allocateValueSlotIR(valueIR)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
						b.slotsIR[instructionIR.ID] = offset
					}
				}
			}
			if instructionIR.Operation == IROpPhi && staticInterfacePhiNeedsTagIR(b.irFunction, instructionIR) {
				offset, err := b.allocate(1)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				b.interfaceTagSlotsIR[instructionIR] = offset
			}
			if instructionIR.Operation != IROpCall || instructionIR.Call == nil {
				continue
			}
			if isDebugPrint(instructionIR) {
				message, _, err := debugFormat(instructionIR)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				offset, err := b.allocate(alignTo(len(message)+1, 8))
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				b.stringsIR[instructionIR] = offset
				continue
			}
			op, isMapOp := resolveMapOperationIR(instructionIR.Call.StaticExt, b.packagePath)
			if isMapOp && op.Op == mapOpStackCapture {
				off, err := b.allocate(16)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				b.rememberTupleSlots(instructionIR, off, off+8)
			}
			if isMapOp && (op.NeedsKeyScratch || op.NeedsValueScratch) {
				resource, found := b.mapResourceForInstructionIR(instructionIR)
				if !found {
					return nil, sourceError(fset, instructionIR.Position, "map declaration was not discovered")
				}
				needKey, needValue := resource.KeySize, max(resource.ValueSize, resource.EventSize)
				if !sharedMapScratchAllocated {
					var err error
					if mapKeyScratchSize != 0 {
						sharedMapScratch.key, err = b.allocate(mapKeyScratchSize)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
					}
					if mapValueScratchSize != 0 {
						sharedMapScratch.value, err = b.allocate(mapValueScratchSize)
						if err != nil {
							return nil, wrapSourceError(fset, instructionIR.Position, err)
						}
					}
					sharedMapScratchAllocated = true
				}
				var callScratch mapCallScratch
				if op.NeedsKeyScratch {
					if needKey > mapKeyScratchSize {
						return nil, sourceError(fset, instructionIR.Position, "map key exceeds shared helper scratch")
					}
					callScratch.key = sharedMapScratch.key
				}
				if op.NeedsValueScratch {
					if needValue > mapValueScratchSize {
						return nil, sourceError(fset, instructionIR.Position, "map value exceeds shared helper scratch")
					}
					callScratch.value = sharedMapScratch.value
				}
				b.mapScratchIR[instructionIR] = callScratch
				if op.Op == mapOpPop || op.Op == mapOpPeek || op.Kind.Kind == ebpf.LPMTrie && op.Op == mapOpLookup {
					errOff, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					b.rememberTupleSlots(instructionIR, callScratch.value, errOff)
				}
			}
			_, isProbe := probeReadHelper(instructionIR.Call.StaticExt, b.packagePath)
			if isCurrentCommIntrinsic(instructionIR.Call.StaticExt, b.packagePath) || isProbe {
				if !sharedHelperScratchAllocated && helperScratchSize != 0 {
					var err error
					sharedHelperScratch, err = b.allocate(helperScratchSize)
					if err != nil {
						return nil, wrapSourceError(fset, instructionIR.Position, err)
					}
					sharedHelperScratchAllocated = true
				}
				errOff, err := b.allocate(8)
				if err != nil {
					return nil, wrapSourceError(fset, instructionIR.Position, err)
				}
				b.rememberTupleSlots(instructionIR, sharedHelperScratch, errOff)
			}
		}
	}
	if functionCallsSubprogram(b.irFunction, b.callSymbolsIR) {
		offset, err := b.allocate(8 * len(calleeSavedRegisters))
		if err != nil {
			return nil, wrapSourceError(fset, functionIR.Pos, err)
		}
		b.callSaveOffset = offset
		b.hasCallSaveArea = true
	}
	if ownership := functionPlanOwnership(b.functionPlan); ownership != nil {
		for _, block := range b.irFunction.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall {
					continue
				}
				if op, hasOp := ownership.Call(instruction); hasOp && op.Kind == dynamicObjectDialUDP {
					off, err := b.allocate(8)
					if err != nil {
						return nil, wrapSourceError(fset, instruction.Position, err)
					}
					b.dialErrOutSlotsIR[instruction] = off
				}
			}
		}
	}
	if err := b.reserveIterNumSlots(); err != nil {
		return nil, err
	}
	for _, feature := range b.features {
		if err := feature.reserveStack(b); err != nil {
			return nil, err
		}
	}
	// Guarantee every live MIR value and parameter that does not fit in R6-R9
	// has a dedicated 8-byte (or 16-byte string pair) stack spill slot across calls.
	if err := b.ensureCrossCallSpillSlotsIR(); err != nil {
		return nil, wrapSourceError(fset, functionIR.Pos, err)
	}
	return b, nil
}

func (b *backend) ensureCrossCallSpillSlotsIR() error {
	if b.irFunction == nil {
		return nil
	}
	for _, parameterID := range b.irFunction.Params {
		if b.entry {
			continue
		}
		parameter := b.irFunction.Value(parameterID)
		if parameter == nil {
			continue
		}
		if _, callback := b.functionParameters[parameter]; callback {
			continue
		}
		if _, ok := b.aggregatesIR[parameterID]; ok {
			continue
		}
		if _, ok := b.registersIR[parameterID]; !ok {
			if _, ok := b.slotsIR[parameterID]; !ok {
				offset, err := b.allocateValueSlotIR(parameter)
				if err != nil {
					return err
				}
				b.slotsIR[parameterID] = offset
			}
		}
		if isStringType(parameter.Type) {
			if _, ok := b.stringLengthSlotsIR[parameterID]; !ok {
				offset, err := b.allocate(8)
				if err != nil {
					return err
				}
				b.stringLengthSlotsIR[parameterID] = offset
			}
		}
	}
	for _, block := range b.irFunction.Blocks {
		for _, instruction := range block.Instructions {
			if instruction == nil || instruction.ID == NoValue {
				continue
			}
			if b.analysis != nil && b.analysis.OmittedRangeInstrsIR[instruction] {
				continue
			}
			if b.goMaps != nil && b.goMaps.persistent != nil && b.goMaps.persistent.OmittedIR[instruction] {
				continue
			}
			if b.localRodata != nil && b.localRodata.omitted[instruction] {
				continue
			}
			if instruction.Operation == IROpRange || instruction.Operation == IROpGo {
				continue
			}
			if b.localRodata != nil && b.localRodata.omitted[instruction] {
				continue
			}
			switch instruction.Operation {
			case IROpRange, IROpSelect, IROpGo:
				continue
			case IROpNext:
				_, mapIterator := b.goMaps.instanceForIR(instruction)
				if instruction.IsString || mapIterator {
					continue
				}
			case IROpLookup:
				if instruction.CommaOk {
					continue
				}
			case IROpFieldAddr:
				if b.analysis != nil {
					if _, kernel := b.analysis.KernelFieldsIR[instruction]; kernel {
						continue
					}
				}
			case IROpCall:
				if sig := callSignatureIR(b.irFunction, instruction); sig != nil &&
					sig.Results().Len() == 0 && !isDebugPrint(instruction) {
					continue
				}
			case IROpAlloc:
				if _, local := b.localsIR[instruction.ID]; local || b.opaqueLocalIR[instruction.ID] {
					continue
				}
			}
			value := b.irFunction.Value(instruction.ID)
			if value == nil || value.Kind == ValConst {
				continue
			}
			if b.canSkipDeadValueSlotIR(instruction, value) {
				continue
			}
			if _, staticFn := staticFunctionValueTargetsIR(value, make(map[ValueID]bool)); staticFn {
				continue
			}
			if _, ok := b.aggregatesIR[instruction.ID]; ok {
				continue
			}
			if _, ok := b.registersIR[instruction.ID]; !ok {
				if _, ok := b.slotsIR[instruction.ID]; !ok {
					offset, err := b.allocateValueSlotIR(value)
					if err != nil {
						return err
					}
					b.slotsIR[instruction.ID] = offset
				}
			}
			if isStringType(value.Type) {
				if _, ok := b.stringLengthSlotsIR[instruction.ID]; !ok {
					offset, err := b.allocate(8)
					if err != nil {
						return err
					}
					b.stringLengthSlotsIR[instruction.ID] = offset
				}
			}
		}
	}
	return nil
}

func backendFunctionParameterPlans(functionPlan FunctionPlan) (map[*ValueIR]FunctionParameterPlanIR, error) {
	plans := functionPlan.FunctionParameters
	for parameter, plan := range plans {
		if parameter == nil || parameter.Function != functionPlan.Function || parameter.Kind != ValParam || plan.Parameter != parameter || plan.Target == nil {
			return nil, FormatError("function parameter IR plan is incomplete for backend lowering")
		}
		if plan.Index < 0 || plan.Index >= len(functionPlan.Function.Params) || functionPlan.Function.Params[plan.Index] != parameter.ID {
			return nil, FormatError("function parameter IR plan has an invalid parameter index")
		}
		for _, freeVar := range plan.FreeVars {
			if freeVar == nil || freeVar.Function != plan.Target || freeVar.Kind != ValFreeVar {
				return nil, FormatError("function parameter IR plan has an invalid closure capture for backend lowering")
			}
		}
		for _, call := range plan.Calls {
			if call == nil || call.Operation != IROpCall {
				return nil, FormatError("function parameter IR plan has an invalid call site for backend lowering")
			}
		}
	}
	return plans, nil
}

func functionParameterIndexesIR(function *FunctionIR, plans map[*ValueIR]FunctionParameterPlanIR) map[int]bool {
	var indexes map[int]bool
	for parameter, plan := range plans {
		if parameter == nil || parameter.Function != function || parameter.Kind != ValParam || plan.Parameter != parameter {
			continue
		}
		if indexes == nil {
			indexes = make(map[int]bool)
		}
		indexes[plan.Index] = true
	}
	return indexes
}

func (b *backend) recoveryFunctionsIR() map[*FunctionIR]struct{} {
	functions := make(map[*FunctionIR]struct{})
	if b == nil {
		return functions
	}
	for _, plan := range b.functionPlans {
		if plan.Function != nil {
			functions[plan.Function] = struct{}{}
		}
	}
	if b.irFunction != nil {
		functions[b.irFunction] = struct{}{}
	}
	return functions
}

func (b *backend) loadValueIR(id ValueID, register asm.Register) error {
	value := b.irValue(id)
	if value == nil {
		return FormatError("cannot load missing IR value %d", id)
	}
	if value.Kind == ValConst {
		return b.loadIRConstant(value, register)
	}
	if assigned, ok := b.registersIR[id]; ok {
		if assigned != register {
			b.emit(asm.Mov.Reg(register, assigned))
		}
		b.rememberCanonical(register, value.Type)
		b.normalize(register, value.Type)
		return nil
	}
	if offset, ok := b.slotsIR[id]; ok {
		b.emit(asm.LoadMem(register, asm.R10, offset, asm.DWord))
		b.rememberCanonical(register, value.Type)
		b.normalize(register, value.Type)
		return nil
	}
	return FormatError("IR value %d has no backend register or stack slot", id)
}

func (b *backend) storeValueIR(id ValueID, register asm.Register) error {
	value := b.irValue(id)
	if value == nil {
		return FormatError("cannot store missing IR value %d", id)
	}
	if assigned, ok := b.registersIR[id]; ok {
		b.normalize(register, value.Type)
		if assigned != register {
			b.emit(asm.Mov.Reg(assigned, register))
		}
		return nil
	}
	if offset, ok := b.slotsIR[id]; ok {
		b.normalize(register, value.Type)
		b.emit(asm.StoreMem(asm.R10, offset, register, asm.DWord))
		return nil
	}
	if len(value.Users) == 0 && (isScalar(value.Type) || isPointerType(value.Type)) {
		return nil
	}
	return FormatError("IR value %d has no backend register or stack slot", id)
}

func (b *backend) canSkipDeadValueSlotIR(inst *InstructionIR, value *ValueIR) bool {
	if inst == nil || value == nil || len(value.Users) != 0 {
		return false
	}
	if !isScalar(value.Type) && !isPointerType(value.Type) {
		return false
	}
	switch inst.Operation {
	case IROpAlloc, IROpSlice, IROpMakeClosure, IROpPhi:
		return false
	}
	if _, isPkt := analysisPacketViewForIR(b.analysis, value.ID); isPkt {
		return false
	}
	if inst.Operation == IROpCall && inst.Call != nil && inst.Call.Builtin == "copy" {
		dst, src, ok := copySliceLayoutsOfIR(inst, b.analysis)
		if !ok || dst.length.Min.Cmp(dst.length.Max) != 0 || src.length.Min.Cmp(src.length.Max) != 0 {
			return false
		}
	}
	return true
}

func (b *backend) valueLabelIR(id ValueID, suffix string) string {
	if value := b.irValue(id); value != nil && value.Name != "" {
		return fmt.Sprintf("%s_v%s_%s", b.functionSym, value.Name, suffix)
	}
	return fmt.Sprintf("%s_v%d_%s", b.functionSym, id, suffix)
}

type staticFunctionTargetIR struct {
	function *FunctionIR
	external *ExternalFunc
}

func functionValuePhiIR(function *FunctionIR, id ValueID) *InstructionIR {
	seen := make(map[ValueID]bool)
	for function != nil && id != NoValue && !seen[id] {
		seen[id] = true
		value := function.Value(id)
		if value == nil || value.Kind != ValInstr || value.Def == nil {
			return nil
		}
		switch value.Def.Operation {
		case IROpPhi:
			return value.Def
		case IROpChangeType:
			if len(value.Def.Args) != 1 {
				return nil
			}
			id = value.Def.Args[0]
		default:
			return nil
		}
	}
	return nil
}

func staticFunctionValueTargetsIR(value *ValueIR, visiting map[ValueID]bool) ([]staticFunctionTargetIR, bool) {
	if value == nil || visiting[value.ID] || value.Function == nil {
		return nil, false
	}
	if _, ok := types.Unalias(value.Type).Underlying().(*types.Signature); !ok {
		return nil, false
	}
	visiting[value.ID] = true
	defer delete(visiting, value.ID)

	appendTarget := func(target staticFunctionTargetIR) ([]staticFunctionTargetIR, bool) {
		if target.function == nil && target.external == nil {
			return nil, false
		}
		var signature *types.Signature
		if target.function != nil {
			if target.function.Signature == nil || len(target.function.FreeVars) != 0 {
				return nil, false
			}
			signature = target.function.Signature
		} else {
			signature = target.external.Signature
		}
		if signature == nil || !identicalFunctionTypes(value.Type, signature) {
			return nil, false
		}
		return []staticFunctionTargetIR{target}, true
	}

	switch value.Kind {
	case ValFunc:
		return appendTarget(staticFunctionTargetIR{function: value.Callee, external: value.ExtFunc})
	case ValInstr:
		instruction := value.Def
		if instruction == nil {
			return nil, false
		}
		switch instruction.Operation {
		case IROpMakeClosure:
			if len(instruction.Args) != 1 {
				return nil, false
			}
			function := value.Function.Value(instruction.Args[0])
			if function == nil || function.Kind != ValFunc {
				return nil, false
			}
			return appendTarget(staticFunctionTargetIR{function: function.Callee, external: function.ExtFunc})
		case IROpChangeType:
			if len(instruction.Args) != 1 {
				return nil, false
			}
			source := value.Function.Value(instruction.Args[0])
			if source == nil || !identicalFunctionTypes(value.Type, source.Type) {
				return nil, false
			}
			return staticFunctionValueTargetsIR(source, visiting)
		case IROpPhi:
			if len(instruction.PhiEdges) == 0 {
				return nil, false
			}
			var targets []staticFunctionTargetIR
			for _, edge := range instruction.PhiEdges {
				source := value.Function.Value(edge.Value)
				if source == nil || !identicalFunctionTypes(value.Type, source.Type) {
					return nil, false
				}
				edgeTargets, ok := staticFunctionValueTargetsIR(source, visiting)
				if !ok {
					return nil, false
				}
				for _, target := range edgeTargets {
					if !containsStaticFunctionTargetIR(targets, target) {
						targets = append(targets, target)
					}
				}
			}
			return targets, len(targets) != 0
		}
	}
	return nil, false
}

func containsStaticFunctionTargetIR(targets []staticFunctionTargetIR, target staticFunctionTargetIR) bool {
	for _, candidate := range targets {
		if candidate == target {
			return true
		}
	}
	return false
}

func staticFunctionPhiNeedsTagIR(phi *InstructionIR) bool {
	if phi == nil || phi.Operation != IROpPhi || len(phi.PhiEdges) < 2 || phi.Block == nil || phi.Block.Function == nil {
		return false
	}
	var targets []staticFunctionTargetIR
	for _, edge := range phi.PhiEdges {
		edgeTargets, ok := staticFunctionValueTargetsIR(phi.Block.Function.Value(edge.Value), make(map[ValueID]bool))
		if !ok || len(edgeTargets) != 1 {
			return false
		}
		if !containsStaticFunctionTargetIR(targets, edgeTargets[0]) {
			targets = append(targets, edgeTargets[0])
		}
	}
	return len(targets) > 1
}

func staticFunctionPhiTagIndexIR(phi *InstructionIR, source ValueID) (int, bool) {
	if !staticFunctionPhiNeedsTagIR(phi) || phi.Block == nil || phi.Block.Function == nil {
		return 0, false
	}
	targets, ok := staticFunctionValueTargetsIR(phi.Block.Function.Value(source), make(map[ValueID]bool))
	if !ok || len(targets) != 1 {
		return 0, false
	}
	index := 0
	var seen []staticFunctionTargetIR
	for _, edge := range phi.PhiEdges {
		edgeTargets, ok := staticFunctionValueTargetsIR(phi.Block.Function.Value(edge.Value), make(map[ValueID]bool))
		if !ok || len(edgeTargets) != 1 {
			return 0, false
		}
		edgeTarget := edgeTargets[0]
		if edgeTarget == targets[0] {
			return index, true
		}
		if !containsStaticFunctionTargetIR(seen, edgeTarget) {
			seen = append(seen, edgeTarget)
			index++
		}
	}
	return 0, false
}

func functionHasNullableClosureCapturesIR(function *FunctionIR) bool {
	if function == nil {
		return false
	}
	for _, freevarID := range function.FreeVars {
		if closureCaptureNeedsNullGuardIR(function, function.Value(freevarID)) {
			return true
		}
	}
	return false
}

func (b *backend) newLabel(prefix string) string {
	return b.freshLabel(prefix)
}

func (b *backend) lower() (asm.Instructions, error) {
	if b.fragmentReadAtStub {
		b.mark(b.functionSym)
		b.emit(asm.Mov.Imm(asm.R0, 0), asm.Return())
		return b.code, nil
	}
	nilCaptureLabel := ""
	if functionHasNullableClosureCapturesIR(b.irFunction) {
		nilCaptureLabel = b.newLabel("nil_closure_capture")
	}
	if b.functionSym != "" {
		b.mark(b.functionSym)
	}
	// The verifier starts each BPF subprogram with R6-R9 unreadable. Initialize
	// them before allocating IR values; callers save and restore them around local calls.
	for _, register := range calleeSavedRegisters {
		b.emit(asm.Mov.Imm(register, 0))
	}
	if b.contextSlot != 0 {
		b.emit(asm.StoreMem(asm.R10, b.contextSlot, currentBPF.Entry.ArgumentRegisters[0], asm.DWord))
	}
	if b.cgroupFlagSlot != 0 {
		b.emit(asm.StoreImm(asm.R10, b.cgroupFlagSlot, 0, asm.Word))
	}
	if b.entry && b.contract.ABIPlan != nil {
		for _, param := range b.contract.ABIPlan.Params {
			if param.SourceIndex < 0 || param.SourceIndex >= len(b.irFunction.Params) {
				return nil, sourceError(b.fset, b.irFunction.Pos, "parameter has no module IR value")
			}
			parameterID := b.irFunction.Params[param.SourceIndex]
			parameter := b.irFunction.Value(parameterID)
			if parameter == nil {
				return nil, sourceError(b.fset, b.irFunction.Pos, "parameter has no module IR value")
			}
			switch param.Role {
			case paramRoleContext:
				// Already saved to b.contextSlot from R1.
			case paramRoleVariadic:
				if param.VariadicCount == 0 {
					b.emit(
						asm.Mov.Imm(asm.R0, 0),
						asm.StoreMem(asm.R10, b.slotsIR[parameterID], asm.R0, asm.DWord),
						asm.StoreMem(asm.R10, b.sliceLengthSlotsIR[parameterID], asm.R0, asm.DWord),
						asm.StoreMem(asm.R10, b.sliceCapacitySlotsIR[parameterID], asm.R0, asm.DWord),
					)
					continue
				}
				sliceType, ok := param.Typ.(*types.Slice)
				if !ok {
					return nil, FormatError("variadic parameter has non-slice type %s", param.Typ)
				}
				elemType := sliceType.Elem()
				elemSize := int(b.sizes.Sizeof(elemType))
				backingOffset := b.variadicBackings[parameterID]
				for i := 0; i < param.VariadicCount; i++ {
					slotOffset := int16((param.SlotIndex + i) * trampolineSlotSize)
					b.emit(asm.LoadMem(asm.R0, currentBPF.Entry.ArgumentRegisters[0], slotOffset, asm.DWord))
					b.normalize(asm.R0, elemType)
					b.emit(asm.StoreMem(asm.R10, backingOffset+int16(i*elemSize), asm.R0, asmSize(elemSize)))
				}
				b.emit(
					asm.Mov.Reg(asm.R0, asm.R10),
					asm.Add.Imm(asm.R0, int32(backingOffset)),
					asm.StoreMem(asm.R10, b.slotsIR[parameterID], asm.R0, asm.DWord),
					asm.Mov.Imm(asm.R0, int32(param.VariadicCount)),
					asm.StoreMem(asm.R10, b.sliceLengthSlotsIR[parameterID], asm.R0, asm.DWord),
					asm.StoreMem(asm.R10, b.sliceCapacitySlotsIR[parameterID], asm.R0, asm.DWord),
				)
			default:
				if param.Location == locationDirectRegister {
					b.emit(asm.Mov.Reg(asm.R0, currentBPF.Subprogram.ArgumentRegisters[param.SlotIndex]))
				} else {
					offset := int16(param.SlotIndex * trampolineSlotSize)
					b.emit(asm.LoadMem(asm.R0, currentBPF.Entry.ArgumentRegisters[0], offset, asm.DWord))
				}
				if param.KernelPointer == "" {
					b.normalize(asm.R0, parameter.Type)
				}
				_ = b.storeIR(parameterID, asm.R0)
			}
		}
	} else if b.entry && b.contract.EntryABI != nil {
		for index, parameterID := range b.irFunction.Params {
			if b.contract.Kind == ebpf.Extension {
				b.emit(asm.Mov.Reg(asm.R0, currentBPF.Subprogram.ArgumentRegisters[index]))
			} else {
				offset := int16(index * trampolineSlotSize)
				b.emit(asm.LoadMem(asm.R0, currentBPF.Entry.ArgumentRegisters[0], offset, asm.DWord))
			}
			_ = b.storeIR(parameterID, asm.R0)
		}
	}
	if b.entry && b.asyncFailureFlag {
		b.emit(asm.StoreImm(asm.R10, b.asyncFailureOffset, 0, asm.Word))
	}
	if !b.entry {
		if b.functionABI.Kind == FrameABI {
			if err := b.lowerFrameABIPrologue(nilCaptureLabel); err != nil {
				return nil, wrapSourceError(b.fset, b.irFunction.Pos, err)
			}
		} else {
			parameterRegisterOffset := 0
			if b.hasIndirectResult {
				b.emit(asm.StoreMem(asm.R10, b.resultPointer, asm.R1, asm.DWord))
				parameterRegisterOffset = 1
			}
			for index, parameterID := range b.irFunction.Params {
				parameter := b.irFunction.Value(parameterID)
				if parameter == nil {
					return nil, sourceError(b.fset, b.irFunction.Pos, "parameter has no module IR value")
				}
				registerOffset, err := signatureArgumentRegisterOffset(b.irFunction.Signature, index)
				if err != nil {
					return nil, wrapSourceError(b.fset, parameter.Pos, err)
				}
				if pointerOffset, ok := b.aggregateParams[parameterID]; ok {
					register, err := currentBPF.Subprogram.ArgumentRegister(registerOffset + parameterRegisterOffset)
					if err != nil {
						return nil, wrapSourceError(b.fset, parameter.Pos, err)
					}
					b.emit(asm.StoreMem(asm.R10, pointerOffset, register, asm.DWord))
				}
			}
			for index, parameterID := range b.irFunction.Params {
				parameter := b.irFunction.Value(parameterID)
				if parameter == nil {
					return nil, sourceError(b.fset, b.irFunction.Pos, "parameter has no module IR value")
				}
				registerOffset, err := signatureArgumentRegisterOffset(b.irFunction.Signature, index)
				if err != nil {
					return nil, wrapSourceError(b.fset, parameter.Pos, err)
				}
				registerIndex := registerOffset + parameterRegisterOffset
				if isAggregateType(parameter.Type) {
					continue
				}
				register, err := currentBPF.Subprogram.ArgumentRegister(registerIndex)
				if err != nil {
					return nil, wrapSourceError(b.fset, parameter.Pos, err)
				}
				b.normalize(register, parameter.Type)
				_ = b.storeIR(parameterID, register)
				if supportedSliceParameterType(parameter.Type) {
					lengthOffset, hasLength := b.sliceLengthSlotsIR[parameterID]
					capacityOffset, hasCapacity := b.sliceCapacitySlotsIR[parameterID]
					if !hasLength || !hasCapacity {
						return nil, sourceError(b.fset, parameter.Pos, "slice parameter has no descriptor slots")
					}
					lengthRegister, err := currentBPF.Subprogram.ArgumentRegister(registerIndex + 1)
					if err != nil {
						return nil, wrapSourceError(b.fset, parameter.Pos, err)
					}
					capacityRegister, err := currentBPF.Subprogram.ArgumentRegister(registerIndex + 2)
					if err != nil {
						return nil, wrapSourceError(b.fset, parameter.Pos, err)
					}
					b.emit(
						asm.StoreMem(asm.R10, lengthOffset, lengthRegister, asm.DWord),
						asm.StoreMem(asm.R10, capacityOffset, capacityRegister, asm.DWord),
					)
				}
			}
			for _, parameterID := range b.irFunction.Params {
				parameter := b.irFunction.Value(parameterID)
				if parameter == nil {
					return nil, sourceError(b.fset, b.irFunction.Pos, "parameter has no module IR value")
				}
				pointerOffset, ok := b.aggregateParams[parameterID]
				if !ok {
					continue
				}
				b.emit(asm.LoadMem(asm.R1, asm.R10, pointerOffset, asm.DWord))
				_ = b.loadIR(parameterID, asm.R2)
				if err := b.copyMemory(parameter.Type, asm.R1, asm.R2); err != nil {
					return nil, wrapSourceError(b.fset, parameter.Pos, err)
				}
			}
			freeVariableOffset := signatureArgumentRegisterCount(b.irFunction.Signature) + parameterRegisterOffset
			for index, freevarID := range b.irFunction.FreeVars {
				freevar := b.irFunction.Value(freevarID)
				if freevar == nil {
					return nil, sourceError(b.fset, b.irFunction.Pos, "closure free variable has no module IR value")
				}
				if isScalar(freevar.Type) {
					register, err := currentBPF.Subprogram.ArgumentRegister(freeVariableOffset + index)
					if err != nil {
						return nil, wrapSourceError(b.fset, freevar.Pos, err)
					}
					_ = b.storeIR(freevarID, register)
					continue
				}
				pointer, ok := types.Unalias(freevar.Type).Underlying().(*types.Pointer)
				if !ok || !isMemoryType(pointer.Elem()) {
					return nil, sourceError(b.fset, freevar.Pos, "closure free variable must point to supported local memory")
				}
				register, err := currentBPF.Subprogram.ArgumentRegister(freeVariableOffset + index)
				if err != nil {
					return nil, wrapSourceError(b.fset, freevar.Pos, err)
				}
				if nilCaptureLabel != "" && closureCaptureNeedsNullGuardIR(b.irFunction, freevar) {
					// BTF describes pointer arguments without a non-null guarantee.
					// Go closure construction guarantees these pointers are valid, but
					// the verifier checks each global subprogram independently. Keep
					// the generated ABI safe for its nullable entry state.
					b.emit(asm.JEq.Imm(register, 0, nilCaptureLabel))
				}
				b.emit(asm.StoreMem(asm.R10, b.slotsIR[freevarID], register, asm.DWord))
			}
			if b.asyncFailureFlag {
				failureRegisterIndex := signatureArgumentRegisterCount(b.irFunction.Signature) + len(b.irFunction.FreeVars) + parameterRegisterOffset
				register, err := currentBPF.Subprogram.ArgumentRegister(failureRegisterIndex)
				if err != nil {
					return nil, wrapSourceError(b.fset, b.irFunction.Pos, err)
				}
				b.emit(asm.StoreMem(asm.R10, b.asyncFailurePointer, register, asm.DWord))
			}
		}
	}
	if b.scratchpad != nil {
		b.emit(
			asm.StoreImm(asm.R10, b.scratchKeySlot, 0, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference(b.scratchpad.MapName),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.scratchKeySlot)),
			kernelHelperInstruction(asm.FnMapLookupElem),
			asm.JEq.Imm(asm.R0, 0, b.scratchNilLabel),
			asm.StoreMem(asm.R10, b.scratchPointerSlot, asm.R0, asm.DWord),
		)
	}
	deferOffsets := make([]int, 0, len(b.deferFlags))
	for _, offset := range b.deferFlags {
		deferOffsets = append(deferOffsets, int(offset))
	}
	sort.Ints(deferOffsets)
	for _, offset := range deferOffsets {
		b.emit(asm.StoreImm(asm.R10, int16(offset), 0, asm.Byte))
	}
	deferLoopSites := make([]*InstructionIR, 0, len(b.deferLoopStorage))
	for deferred := range b.deferLoopStorage {
		deferLoopSites = append(deferLoopSites, deferred)
	}
	sort.Slice(deferLoopSites, func(i, j int) bool { return deferLoopSites[i].Position < deferLoopSites[j].Position })
	for _, deferred := range deferLoopSites {
		storage := b.deferLoopStorage[deferred]
		b.storeDeferImmediate(b.deferLoopCountOffset(storage), 0, 8)
		for slot := range storage.plan.maxCalls {
			for index, size := range storage.plan.argumentSizes {
				offset := b.deferLoopArgumentOffset(storage, slot, index)
				b.storeDeferImmediate(offset, 0, int(size))
			}
		}
	}
	// Emission follows the verified MIR block and instruction order. The
	// remaining legacy cases receive their source nodes through the adapters
	// indexed during planning above.
	for _, blockIR := range b.irFunction.Blocks {
		b.currentBlock = blockIR
		b.blockItersDestroyed = false
		b.mark(b.labelsIR[blockIR])
		if scope, isIterHeader := b.iterNumScopes[blockIR]; isIterHeader {
			var pos token.Pos
			if len(blockIR.Instructions) > 0 {
				pos = blockIR.Instructions[0].Position
			}
			if err := b.lowerIterNumHeader(scope); err != nil {
				return nil, wrapSourceError(b.fset, pos, err)
			}
			continue
		}
		for _, instructionIR := range blockIR.Instructions {
			if b.analysis.OmittedRangeInstrsIR[instructionIR] || b.iterNumSkipSteps[instructionIR] {
				continue
			}
			if err := b.lowerInstruction(blockIR, instructionIR); err != nil {
				return nil, wrapSourceError(b.fset, instructionIR.Position, err)
			}
			if instructionIR.Operation == IROpSend && b.channels != nil && b.channels.PanicSendsIR[instructionIR].Ok {
				// A proven send to a closed channel never reaches the normal
				// SSA continuation. Do not emit its return/cleanup tail: kernels
				// reject unreachable instructions even when an earlier EXIT
				// prevents them from executing.
				break
			}
		}
	}
	b.currentBlock = nil
	for _, block := range b.irFunction.Blocks {
		for _, predecessor := range block.Predecessors {
			if !feasibleEdgeIR(b.irFunction, predecessor, block) {
				continue
			}
			// Edge labels are created while lowering an actual branch target.
			// Creating them here for every feasible phi edge also emits stubs
			// for constant-folded-away branches. Those stubs have no incoming
			// jump, and their trailing Ja instructions become unreachable BPF
			// instructions after the preceding stub jumps elsewhere.
			label := b.emittedEdgeLabelIR(predecessor, block)
			if label == "" {
				continue
			}
			b.mark(label)
			if err := b.emitEdgeIterTransitions(predecessor, block); err != nil {
				return nil, err
			}
			if err := b.lowerPhiCopies(block, predecessor); err != nil {
				return nil, err
			}
			b.emit(asm.Ja.Label(b.labelsIR[block]))
		}
	}
	if nilCaptureLabel != "" {
		b.mark(nilCaptureLabel)
		b.emit(asm.Mov.Imm(currentBPF.Subprogram.ResultRegister, 0), asm.Return())
	}
	if b.scratchNilLabel != "" {
		b.mark(b.scratchNilLabel)
		b.emit(asm.Mov.Imm(currentBPF.Subprogram.ResultRegister, 0), asm.Return())
	}
	if len(b.pendingSymbols) != 0 {
		return nil, FormatError("ruraq: generated labels have no instruction target")
	}
	if len(b.code) == 0 {
		return nil, FormatError("ruraq: generated function has no instructions")
	}
	if err := b.resolveSymbolAliases(); err != nil {
		return nil, err
	}
	if err := b.resolveCoreRelocationSymbols(); err != nil {
		return nil, err
	}
	symbols, err := b.code.SymbolOffsets()
	if err != nil {
		return nil, WrapError("ruraq: generated duplicate labels", err)
	}
	for _, instruction := range b.code {
		if instruction.IsLoadFromMap() || instruction.Src == asm.PseudoMapValue || instruction.IsKfuncCall() ||
			(instruction.IsFunctionReference() && instruction.Src == asm.PseudoFunc) {
			continue
		}
		if reference := instruction.Reference(); reference != "" && instruction.OpCode.JumpOp() != asm.Call {
			if _, ok := symbols[reference]; !ok {
				return nil, FormatError("ruraq: generated branch references missing label %q", reference)
			}
		}
	}
	if b.missingStringLiteral {
		return nil, sourceError(b.fset, b.irFunction.Pos, "string literal backing was not planned before lowering")
	}
	coreSymbols := make(map[string]bool, len(b.coreRelocations))
	for _, rel := range b.coreRelocations {
		if rel.Symbol != "" {
			coreSymbols[rel.Symbol] = true
		}
	}
	initRegs := initialVerifyRegsForContract(b.entry, b.contract.Kind)
	b.code = pruneUnreachableInstructions(b.code, coreSymbols)
	if optimized, optAttrs, rulesApplied, err := refineBytecode(b.code, int16(b.frame.used), initRegs, coreSymbols, b.entry); err == nil {
		b.code = optimized
		b.attrs = optAttrs
		b.metrics.superoptRulesApplied += rulesApplied
	} else if testing.Testing() {
		return nil, err
	}
	if b.collectMetrics {
		b.recomputeCodeMetrics()
	}
	if testing.Testing() {
		attrs, err := analyzeAndVerifyInstructionsWithInit(b.code, int16(b.frame.used), initRegs)
		if err != nil {
			return nil, err
		}
		b.attrs = attrs
	}
	return b.code, nil
}

func (e *emitter) recomputeCodeMetrics() {
	e.metrics.instructionCount = 0
	e.metrics.instructionSlots = 0
	e.metrics.registerMoves = 0
	e.metrics.stackLoads = 0
	e.metrics.stackStores = 0
	for _, instruction := range e.code {
		e.metrics.instructionCount++
		e.metrics.instructionSlots += int(instruction.Size() / 8)
		if instruction.OpCode.ALUOp() == asm.Mov && instruction.OpCode.Source() == asm.RegSource {
			e.metrics.registerMoves++
		}
		switch instruction.OpCode.Class() {
		case asm.LdXClass:
			if instruction.Src == asm.R10 {
				e.metrics.stackLoads++
			}
		case asm.StXClass, asm.StClass:
			if instruction.Dst == asm.R10 {
				e.metrics.stackStores++
			}
		}
	}
}

// onRefinedBytecode is an optional test-only observer invoked with the final
// verified instruction sequence produced by refineBytecode. It is always nil
// in production builds.
var onRefinedBytecode func(asm.Instructions)

// refineBytecode runs the deterministic Merlin Tier 2 + EPSO bytecode
// refinement loop (up to 4 iterations) gated by per-instruction K2 §6 verifier
// attributes.
func refineBytecode(code asm.Instructions, frameUsed int16, initRegs [11]bpfRegAttr, coreSymbols map[string]bool, entry bool) (asm.Instructions, []insnAttr, int, error) {
	if len(code) == 0 {
		return code, nil, 0, nil
	}
	cur := code
	var attrs []insnAttr
	var err error
	totalRules := 0
	for iter := 0; iter < 4; iter++ {
		attrs, err = analyzeAndVerifyInstructionsWithInit(cur, frameUsed, initRegs)
		if err != nil {
			return nil, nil, totalRules, err
		}
		next, changed := refineBytecodePass(cur, attrs, coreSymbols, entry)
		if changed {
			cur = next
			attrs, err = analyzeAndVerifyInstructionsWithInit(cur, frameUsed, initRegs)
			if err != nil {
				return nil, nil, totalRules, err
			}
		}
		sup, applied := ApplySuperopt(cur, attrs, coreSymbols)
		if applied > 0 {
			if _, verifyErr := analyzeAndVerifyInstructionsWithInit(sup, frameUsed, initRegs); verifyErr == nil {
				cur = sup
				totalRules += applied
				changed = true
			} else {
				// Verified rollback: fall back to contiguous-window rules if
				// block-slice recomposition violates any verifier invariant.
				fallback, fbApplied := applySuperoptContiguous(cur, attrs, coreSymbols, defaultCostModel())
				if fbApplied > 0 {
					cur = fallback
					totalRules += fbApplied
					changed = true
				}
			}
		}
		if !changed {
			if onRefinedBytecode != nil {
				onRefinedBytecode(cur)
			}
			return cur, attrs, totalRules, nil
		}
	}
	attrs, err = analyzeAndVerifyInstructionsWithInit(cur, frameUsed, initRegs)
	if err != nil {
		return nil, nil, totalRules, err
	}
	if onRefinedBytecode != nil {
		onRefinedBytecode(cur)
	}
	return cur, attrs, totalRules, nil
}

const (
	calleeSavedBitMask uint16 = (1 << uint(asm.R6)) | (1 << uint(asm.R7)) | (1 << uint(asm.R8)) | (1 << uint(asm.R9))
	callerSavedBitMask uint16 = (1 << uint(asm.R0)) | (1 << uint(asm.R1)) | (1 << uint(asm.R2)) | (1 << uint(asm.R3)) | (1 << uint(asm.R4)) | (1 << uint(asm.R5))
)

// mapLookupEntry records an intra-block bpf_map_lookup_elem result cached for
// redundant lookup elimination (L4.6 / K2 §4.3).
type mapLookupEntry struct {
	valid       bool
	mapRef      string
	keyStackOff int16
	stackEpoch  uint32
	resultReg   asm.Register
}

// mapLookupCache is a fixed-capacity, zero-allocation intra-block cache of
// bpf_map_lookup_elem results. Its zero value is empty and ready for use.
type mapLookupCache struct {
	entries    [8]mapLookupEntry
	nextSlot   uint8
	stackEpoch uint32
}

func (c *mapLookupCache) invalidateAll() {
	c.entries = [8]mapLookupEntry{}
	c.nextSlot = 0
}

func (c *mapLookupCache) invalidateMap(mapRef string) {
	if mapRef == "" {
		c.invalidateAll()
		return
	}
	for i := range c.entries {
		if c.entries[i].valid && c.entries[i].mapRef == mapRef {
			c.entries[i].valid = false
		}
	}
}

func (c *mapLookupCache) invalidateStack() {
	c.stackEpoch++
	for i := range c.entries {
		if c.entries[i].valid && c.entries[i].stackEpoch != c.stackEpoch {
			c.entries[i].valid = false
		}
	}
}

func (c *mapLookupCache) clobberReg(reg asm.Register) {
	for i := range c.entries {
		if c.entries[i].valid && c.entries[i].resultReg == reg {
			c.entries[i].valid = false
		}
	}
}

func (c *mapLookupCache) clobberMask(mask uint16) {
	if mask == 0 {
		return
	}
	for i := range c.entries {
		if c.entries[i].valid && (mask&regMaskBit(c.entries[i].resultReg)) != 0 {
			c.entries[i].valid = false
		}
	}
}

func (c *mapLookupCache) transferReg(src, dst asm.Register) {
	if src == dst {
		return
	}
	c.clobberReg(dst)
	for i := range c.entries {
		if c.entries[i].valid && c.entries[i].resultReg == src && dst >= asm.R6 && dst <= asm.R9 {
			c.entries[i].resultReg = dst
		}
	}
}

func (c *mapLookupCache) lookup(mapRef string, keyOff int16) (asm.Register, bool) {
	for i := range c.entries {
		e := c.entries[i]
		if e.valid && e.mapRef == mapRef && e.keyStackOff == keyOff && e.stackEpoch == c.stackEpoch {
			return e.resultReg, true
		}
	}
	return 0, false
}

func (c *mapLookupCache) record(mapRef string, keyOff int16, reg asm.Register) {
	for i := range c.entries {
		if !c.entries[i].valid {
			c.entries[i] = mapLookupEntry{
				valid:       true,
				mapRef:      mapRef,
				keyStackOff: keyOff,
				stackEpoch:  c.stackEpoch,
				resultReg:   reg,
			}
			return
		}
	}
	slot := int(c.nextSlot) % len(c.entries)
	c.nextSlot++
	c.entries[slot] = mapLookupEntry{
		valid:       true,
		mapRef:      mapRef,
		keyStackOff: keyOff,
		stackEpoch:  c.stackEpoch,
		resultReg:   reg,
	}
}

// usedCalleeSavedMask returns the bitmask of R6..R9 registers read or written
// outside the zero-initializing prologue.
func usedCalleeSavedMask(insns asm.Instructions) uint16 {
	var used uint16
	prologueEnd := 0
	for prologueEnd < len(insns) && prologueEnd < len(calleeSavedRegisters) {
		inst := insns[prologueEnd]
		if inst.OpCode != asm.Mov.Op(asm.ImmSource) || inst.Constant != 0 ||
			inst.Dst < asm.R6 || inst.Dst > asm.R9 {
			break
		}
		prologueEnd++
	}
	for i := prologueEnd; i < len(insns); i++ {
		used |= (insnReadMask(insns[i]) | insnWriteMask(insns[i])) & calleeSavedBitMask
	}
	return used
}

func refineBytecodePass(insns asm.Instructions, attrs []insnAttr, coreSymbols map[string]bool, entry bool) (asm.Instructions, bool) {
	n := len(insns)
	if n == 0 {
		return insns, false
	}
	// Preserve subprogram R6..R9 zero-init and post-subprogram-call R6..R9
	// caller-save restores. For entry functions, prune unused R6..R9 prologue
	// zeroing based on exact usedCalleeSavedMask + liveOutRegs.
	abiPreserved := make([]bool, n)
	usedCS := usedCalleeSavedMask(insns)
	for i := 0; i < n && i < len(calleeSavedRegisters); i++ {
		inst := insns[i]
		if inst.OpCode == asm.Mov.Op(asm.ImmSource) && inst.Dst >= asm.R6 && inst.Dst <= asm.R9 && inst.Constant == 0 {
			if !entry || (usedCS&regMaskBit(inst.Dst) != 0 && attrs[i].LiveOutRegs&regMaskBit(inst.Dst) != 0) {
				abiPreserved[i] = true
			}
		}
	}
	for i, inst := range insns {
		if inst.OpCode.Class() == asm.JumpClass && inst.OpCode.JumpOp() == asm.Call && inst.Reference() != "" && !inst.IsKfuncCall() {
			for k := 1; k <= len(calleeSavedRegisters) && i+k < n; k++ {
				ld := insns[i+k]
				if ld.OpCode == asm.LoadMemOp(asm.DWord) && ld.Src == asm.R10 && ld.Dst >= asm.R6 && ld.Dst <= asm.R9 {
					abiPreserved[i+k] = true
				}
			}
		}
	}

	pinned := func(i int) bool {
		if abiPreserved[i] {
			return true
		}
		sym := insns[i].Symbol()
		return sym != "" && coreSymbols[sym]
	}

	// Build label map for jump threading.
	labelIdx := make(map[string]int, n/4+1)
	for i, inst := range insns {
		if sym := inst.Symbol(); sym != "" {
			labelIdx[sym] = i
		}
	}

	// Fixed-capacity intra-block stack value table for store-to-load forwarding
	// without heap allocation. Updated inside emit() so no rewrite path can
	// emit a register/memory write without keeping the table consistent.
	type stackValEntry struct {
		off      int16
		size     asm.Size
		isConst  bool
		constVal int64
		reg      asm.Register
		valid    bool
	}
	var stackVals [16]stackValEntry
	clearStackVals := func() {
		for k := range stackVals {
			stackVals[k].valid = false
		}
	}
	invalidateStackRange := func(off int16, sz int) {
		for k := range stackVals {
			if !stackVals[k].valid {
				continue
			}
			eOff := int(stackVals[k].off)
			eSz := stackVals[k].size.Sizeof()
			if int(off) < eOff+eSz && eOff < int(off)+sz {
				stackVals[k].valid = false
			}
		}
	}
	invalidateStackReg := func(mask uint16) {
		if mask == 0 {
			return
		}
		for k := range stackVals {
			if stackVals[k].valid && !stackVals[k].isConst && (mask&regMaskBit(stackVals[k].reg)) != 0 {
				stackVals[k].valid = false
			}
		}
	}
	recordStackVal := func(off int16, sz asm.Size, isConst bool, constVal int64, reg asm.Register) {
		invalidateStackRange(off, sz.Sizeof())
		slot := -1
		for k := range stackVals {
			if !stackVals[k].valid {
				slot = k
				break
			}
		}
		if slot < 0 {
			slot = 0
		}
		stackVals[slot] = stackValEntry{off: off, size: sz, isConst: isConst, constVal: constVal, reg: reg, valid: true}
	}
	lookupStackVal := func(off int16, sz asm.Size) (stackValEntry, bool) {
		for k := range stackVals {
			if stackVals[k].valid && stackVals[k].off == off && stackVals[k].size == sz {
				return stackVals[k], true
			}
		}
		return stackValEntry{}, false
	}

	var mapCache mapLookupCache
	var regMapRef [11]string
	clearMapRefs := func() {
		regMapRef = [11]string{}
	}
	curStoreMayTouchStack := true

	out := make(asm.Instructions, 0, n)
	changed := false
	pendingSym := ""
	emit := func(inst asm.Instruction) {
		if pendingSym != "" {
			if inst.Symbol() == "" {
				inst = inst.WithSymbol(pendingSym)
				pendingSym = ""
			} else {
				pendingSym = ""
			}
		}
		if inst.Symbol() != "" {
			clearStackVals()
			mapCache.invalidateAll()
			clearMapRefs()
		}
		op := inst.OpCode
		class := op.Class()
		eff := currentBPF.Instructions.Effect(inst)
		if eff.IsJump || eff.IsBranch || eff.IsExit || eff.IsAtomic {
			clearStackVals()
			mapCache.invalidateAll()
			clearMapRefs()
		} else if eff.IsCall {
			clearStackVals()
			if inst.IsBuiltinCall() {
				fn := asm.BuiltinFunc(inst.Constant)
				switch classifyHelperEffect(fn) {
				case helperPure, helperReadOnly, helperMapLookup:
					mapCache.clobberMask(callerSavedBitMask)
				case helperMapUpdate, helperMapDelete:
					mapCache.invalidateMap(regMapRef[asm.R1])
					mapCache.clobberMask(callerSavedBitMask)
				default:
					mapCache.invalidateAll()
				}
			} else {
				mapCache.invalidateAll()
			}
			for r := asm.R0; r <= asm.R5; r++ {
				regMapRef[r] = ""
			}
		} else if class == asm.StXClass && op.Mode() == asm.MemMode {
			if inst.Dst == asm.R10 {
				recordStackVal(inst.Offset, op.Size(), false, 0, inst.Src)
				mapCache.invalidateStack()
			} else {
				clearStackVals()
				if curStoreMayTouchStack {
					mapCache.invalidateStack()
				}
			}
		} else if class == asm.StClass && op.Mode() == asm.MemMode {
			if inst.Dst == asm.R10 {
				recordStackVal(inst.Offset, op.Size(), true, inst.Constant, 0)
				mapCache.invalidateStack()
			} else {
				clearStackVals()
				if curStoreMayTouchStack {
					mapCache.invalidateStack()
				}
			}
		} else {
			wm := insnWriteMask(inst)
			invalidateStackReg(wm)
			if class == asm.ALU64Class && op.ALUOp() == asm.Mov && op.Source() == asm.RegSource && inst.Offset == 0 && inst.Dst <= asm.R10 && inst.Src <= asm.R10 {
				regMapRef[inst.Dst] = regMapRef[inst.Src]
				mapCache.transferReg(inst.Src, inst.Dst)
			} else if class == asm.LdClass && inst.IsLoadFromMap() && inst.Reference() != "" && inst.Dst <= asm.R10 {
				regMapRef[inst.Dst] = inst.Reference()
				mapCache.clobberReg(inst.Dst)
			} else {
				for r := asm.R0; r <= asm.R10; r++ {
					if wm&regMaskBit(r) != 0 {
						regMapRef[r] = ""
					}
				}
				mapCache.clobberMask(wm)
			}
		}
		out = append(out, inst)
	}
	canDrop := func(i int) bool {
		if pinned(i) {
			return false
		}
		sym := insns[i].Symbol()
		if sym == "" && pendingSym == "" {
			return true
		}
		if sym != "" && pendingSym != "" {
			return false
		}
		// A live symbol (pendingSym or sym) must transfer cleanly to i+1.
		return i+1 < n && insns[i+1].Symbol() == ""
	}
	drop := func(i int) {
		if sym := insns[i].Symbol(); sym != "" {
			pendingSym = sym
		}
		changed = true
	}

	for i := 0; i < n; i++ {
		inst := insns[i]
		if inst.Symbol() != "" {
			clearStackVals()
			mapCache.invalidateAll()
			clearMapRefs()
		}
		op := inst.OpCode
		class := op.Class()
		eff := currentBPF.Instructions.Effect(inst)
		curStoreMayTouchStack = true
		if (class == asm.StClass || class == asm.StXClass) && inst.Dst <= asm.R10 {
			baseAttr := attrs[i].Regs[inst.Dst]
			if baseAttr.Initialized && baseAttr.Class != VerifierStackPointer && baseAttr.Class != VerifierUnknownPointer {
				curStoreMayTouchStack = false
			}
		}

		// L4.6: intra-block redundant bpf_map_lookup_elem elimination.
		if eff.IsCall && inst.IsBuiltinCall() && asm.BuiltinFunc(inst.Constant) == asm.FnMapLookupElem && !pinned(i) {
			mapRef := regMapRef[asm.R1]
			keyAttr := attrs[i].Regs[asm.R2]
			if mapRef != "" && keyAttr.Class == VerifierStackPointer && keyAttr.OffsetKnown {
				keyOff := int16(keyAttr.Offset)
				if cachedReg, ok := mapCache.lookup(mapRef, keyOff); ok {
					rep := asm.Mov.Reg(asm.R0, cachedReg)
					if sym := inst.Symbol(); sym != "" {
						rep = rep.WithSymbol(sym)
					}
					emit(rep)
					changed = true
					continue
				}
				emit(inst)
				mapCache.record(mapRef, keyOff, asm.R0)
				continue
			}
		}

		// Stack Dead Store Elimination (DSE) via backward stackLiveMask.
		if canDrop(i) && (class == asm.StClass || (class == asm.StXClass && op.Mode() == asm.MemMode)) &&
			inst.Dst == asm.R10 && !attrs[i].LiveOutStack.AnyInRange(inst.Offset, int(eff.MemSize)) {
			drop(i)
			continue
		}

		// Multi-instruction intra-block store-to-load forwarding on stack.
		if class == asm.LdXClass && op.Mode() == asm.MemMode && inst.Src == asm.R10 && !pinned(i) {
			if entry, ok := lookupStackVal(inst.Offset, op.Size()); ok {
				if entry.isConst {
					var rep asm.Instruction
					canFold := false
					if op.Size() == asm.DWord && entry.constVal >= math.MinInt32 && entry.constVal <= math.MaxInt32 {
						rep = asm.Mov.Imm(inst.Dst, int32(entry.constVal))
						canFold = true
					} else if op.Size() != asm.DWord {
						mask := (uint64(1) << uint(op.Size().Sizeof()*8)) - 1
						v := uint64(entry.constVal) & mask
						if v <= math.MaxInt32 {
							rep = asm.Mov.Imm(inst.Dst, int32(v))
							canFold = true
						}
					}
					if canFold {
						if sym := inst.Symbol(); sym != "" {
							rep = rep.WithSymbol(sym)
						}
						emit(rep)
						changed = true
						continue
					}
				} else if op.Size() == asm.DWord {
					if inst.Dst == entry.reg && canDrop(i) {
						drop(i)
						continue
					}
					rep := asm.Mov.Reg(inst.Dst, entry.reg)
					if sym := inst.Symbol(); sym != "" {
						rep = rep.WithSymbol(sym)
					}
					emit(rep)
					changed = true
					continue
				}
			}
		}

		// Dominated packet bounds-check pruning (L4.7a): prune packet bounds
		// branches proven redundant by packetValidatedBytes.
		if eff.IsBranch && !pinned(i) && attrs[i].Regs[asm.R10].Initialized {
			if branchKnown, branchTaken := evalPacketBoundsBranch(inst, attrs[i]); branchKnown {
				if !branchTaken && canDrop(i) {
					drop(i)
					continue
				}
				if branchTaken && inst.Reference() != "" {
					rep := asm.Ja.Label(inst.Reference())
					if sym := inst.Symbol(); sym != "" {
						rep = rep.WithSymbol(sym)
					}
					emit(rep)
					changed = true
					continue
				}
			}
		}

		// Jump threading: if a jump targets a bare `Ja L2`, retarget directly to L2.
		if (eff.IsJump || eff.IsBranch) && !pinned(i) {
			if ref := inst.Reference(); ref != "" {
				if idx, ok := labelIdx[ref]; ok && idx != i {
					tgt := insns[idx]
					if tgt.OpCode.Class() == asm.JumpClass && tgt.OpCode.JumpOp() == asm.Ja {
						if ref2 := tgt.Reference(); ref2 != "" && ref2 != ref {
							inst = inst.WithReference(ref2)
							changed = true
						}
					}
				}
			}
		}

		// Drop fallthrough `Ja L` where L is the immediately following instruction.
		if eff.IsJump && inst.Reference() != "" && i+1 < n && insns[i+1].Symbol() == inst.Reference() && canDrop(i) {
			drop(i)
			continue
		}

		// Drop pure 64-bit self-move (`rX = rX`, Offset == 0 so BPF_ADDR_SPACE_CAST is preserved)
		// or no-op ALU64-imm-0 (`rX += 0`, etc.).
		if class == asm.ALU64Class && canDrop(i) {
			alu := op.ALUOp()
			if alu == asm.Mov && op.Source() == asm.RegSource && inst.Dst == inst.Src && inst.Offset == 0 {
				drop(i)
				continue
			}
			if op.Source() == asm.ImmSource && inst.Constant == 0 {
				switch alu {
				case asm.Add, asm.Sub, asm.Or, asm.Xor, asm.LSh, asm.RSh, asm.ArSh:
					drop(i)
					continue
				}
			}
		}

		// Merlin Opt 5 + knownBits: elide redundant `wX = wX` when attrs proves upper 32 bits are zero.
		if class == asm.ALUClass && op.ALUOp() == asm.Mov && op.Source() == asm.RegSource && inst.Dst == inst.Src && canDrop(i) {
			ra := attrs[i].Regs[inst.Dst]
			if ra.Initialized && ra.Class == VerifierScalar && (ra.Bits.IsUpper32Zero() || ra.MaxU <= math.MaxUint32) {
				drop(i)
				continue
			}
		}

		// Narrow pure LD_IMM64 constants (src == 0, no reference) into 1-slot MovImm / MovImm32.
		if class == asm.LdClass && op == asm.LoadImmOp(asm.DWord) && inst.Reference() == "" && inst.Src == 0 && !pinned(i) {
			if inst.Constant >= math.MinInt32 && inst.Constant <= math.MaxInt32 {
				rep := asm.Mov.Imm(inst.Dst, int32(inst.Constant))
				if sym := inst.Symbol(); sym != "" {
					rep = rep.WithSymbol(sym)
				}
				emit(rep)
				changed = true
				continue
			}
			if uint64(inst.Constant) <= math.MaxUint32 {
				rep := asm.Mov.Imm32(inst.Dst, int32(uint32(inst.Constant)))
				if sym := inst.Symbol(); sym != "" {
					rep = rep.WithSymbol(sym)
				}
				emit(rep)
				changed = true
				continue
			}
		}

		// Merlin Opt 5 (demand-driven ALU64 -> ALU32 demotion): when a pure
		// scalar ALU64 op is immediately followed by `wX = wX` and high 32 bits
		// are never needed, demote directly to ALU32 (which zero-extends).
		if class == asm.ALU64Class && !pinned(i) && i+1 < n && insns[i+1].Symbol() == "" && !pinned(i+1) {
			next := insns[i+1]
			if next.OpCode == asm.Mov.Op32(asm.RegSource) && next.Dst == inst.Dst && next.Src == inst.Dst &&
				attrs[i].NeedHigh32&regMaskBit(inst.Dst) == 0 &&
				attrs[i].Regs[inst.Dst].Class == VerifierScalar &&
				(op.Source() == asm.ImmSource || attrs[i].Regs[inst.Src].Class == VerifierScalar) {
				alu := op.ALUOp()
				demotable := alu == asm.Add || alu == asm.Sub || alu == asm.And || alu == asm.Or || alu == asm.Xor || alu == asm.Mul ||
					(alu == asm.LSh && op.Source() == asm.ImmSource && inst.Constant >= 0 && inst.Constant < 32)
				if demotable {
					rep := inst
					rep.OpCode = alu.Op32(op.Source())
					emit(rep)
					i++
					changed = true
					continue
				}
			}
		}

		// Inter-block DCE: drop dead pure register writes (ALU, LdImm const, stack LdX).
		// Preserve BPF_ADDR_SPACE_CAST (MovReg with Offset != 0).
		if canDrop(i) && eff.WritesDst && !eff.IsCall && !eff.IsMemoryStore && !eff.IsAtomic && inst.Dst <= asm.R9 {
			isAddrSpaceCast := class == asm.ALU64Class && op.ALUOp() == asm.Mov && op.Source() == asm.RegSource && inst.Offset != 0
			isPure := !isAddrSpaceCast && (class == asm.ALUClass || class == asm.ALU64Class ||
				(class == asm.LdClass && !inst.IsLoadFromMap() && inst.Src != asm.PseudoMapValue && !(inst.IsFunctionReference() && inst.Src == asm.PseudoFunc)) ||
				(class == asm.LdXClass && inst.Src == asm.R10))
			if isPure && attrs[i].LiveOutRegs&regMaskBit(inst.Dst) == 0 {
				drop(i)
				continue
			}
		}

		// Two-instruction peephole patterns (require no label on i+1 and not CO-RE pinned).
		if i+1 < n && insns[i+1].Symbol() == "" && !pinned(i) && !pinned(i+1) {
			next := insns[i+1]
			nextOp := next.OpCode
			nextClass := nextOp.Class()

			// Merlin Opt 1: `mov rX, imm; stx [rBase+o], rX` -> `st [rBase+o], imm`
			// Guarded by K2 rule: rBase must NOT be VerifierContextPointer.
			if (class == asm.ALU64Class || class == asm.ALUClass) && op.ALUOp() == asm.Mov && op.Source() == asm.ImmSource &&
				nextClass == asm.StXClass && nextOp.Mode() == asm.MemMode && next.Src == inst.Dst && next.Dst != inst.Dst {
				baseClass := attrs[i+1].Regs[next.Dst].Class
				if (baseClass == VerifierStackPointer || baseClass == isa.VerifierMapValuePointer) && attrs[i+1].LiveOutRegs&regMaskBit(inst.Dst) == 0 {
					imm := inst.Constant
					if class == asm.ALUClass {
						imm = int64(int32(uint32(imm)))
					}
					if int64(int32(imm)) == imm {
						folded := asm.StoreImm(next.Dst, next.Offset, imm, nextOp.Size())
						if sym := inst.Symbol(); sym != "" {
							folded = folded.WithSymbol(sym)
						}
						emit(folded)
						i++
						changed = true
						continue
					}
				}
			}

			// Store-to-load forwarding on stack:
			// `stx [r10+o], rA (DW); ldx rB, [r10+o] (DW)` -> keep store, drop load (if rA==rB) or `mov rB, rA`.
			if class == asm.StXClass && op.Mode() == asm.MemMode && inst.Dst == asm.R10 && op.Size() == asm.DWord &&
				nextClass == asm.LdXClass && nextOp.Mode() == asm.MemMode && next.Src == asm.R10 &&
				nextOp.Size() == asm.DWord && next.Offset == inst.Offset {
				emit(inst)
				if next.Dst != inst.Src {
					emit(asm.Mov.Reg(next.Dst, inst.Src))
				}
				i++
				changed = true
				continue
			}
			// `st [r10+o], imm (DW); ldx rB, [r10+o] (DW)` -> keep store, `mov rB, imm`.
			if class == asm.StClass && op.Mode() == asm.MemMode && inst.Dst == asm.R10 && op.Size() == asm.DWord &&
				nextClass == asm.LdXClass && nextOp.Mode() == asm.MemMode && next.Src == asm.R10 &&
				nextOp.Size() == asm.DWord && next.Offset == inst.Offset {
				emit(inst)
				emit(asm.Mov.Imm(next.Dst, int32(inst.Constant)))
				i++
				changed = true
				continue
			}

			// Merlin Opt 2 (SLM): merge adjacent stack StoreImm pairs into double-width StoreImm.
			if class == asm.StClass && op.Mode() == asm.MemMode && inst.Dst == asm.R10 &&
				nextClass == asm.StClass && nextOp.Mode() == asm.MemMode && next.Dst == asm.R10 &&
				op.Size() == nextOp.Size() && op.Size() != asm.DWord {
				sz := int16(op.Size().Sizeof())
				diff := next.Offset - inst.Offset
				if diff == sz || diff == -sz {
					loOff := min(inst.Offset, next.Offset)
					wideBytes := sz * 2
					if loOff%wideBytes == 0 {
						loVal, hiVal := inst.Constant, next.Constant
						if diff < 0 {
							loVal, hiVal = next.Constant, inst.Constant
						}
						if loVal == 0 && hiVal == 0 {
							merged := asm.StoreImm(asm.R10, loOff, 0, asmSize(int(wideBytes)))
							if sym := inst.Symbol(); sym != "" {
								merged = merged.WithSymbol(sym)
							}
							emit(merged)
							i++
							changed = true
							continue
						}
						if wideBytes <= 4 {
							mask := int64((uint64(1) << (8 * uint(sz))) - 1)
							combined := (loVal & mask) | ((hiVal & mask) << (8 * uint(sz)))
							merged := asm.StoreImm(asm.R10, loOff, int64(int32(combined)), asmSize(int(wideBytes)))
							if sym := inst.Symbol(); sym != "" {
								merged = merged.WithSymbol(sym)
							}
							emit(merged)
							i++
							changed = true
							continue
						}
					}
				}
			}

			// Merlin Opt 5: `lsh64 rX, 32; rsh64 rX, 32` -> `mov32 rX, rX`.
			if class == asm.ALU64Class && op.ALUOp() == asm.LSh && op.Source() == asm.ImmSource && inst.Constant == 32 &&
				nextClass == asm.ALU64Class && nextOp.ALUOp() == asm.RSh && nextOp.Source() == asm.ImmSource && next.Constant == 32 &&
				inst.Dst == next.Dst {
				rep := asm.Mov.Reg32(inst.Dst, inst.Dst)
				if sym := inst.Symbol(); sym != "" {
					rep = rep.WithSymbol(sym)
				}
				emit(rep)
				i++
				changed = true
				continue
			}

			// Merlin Opt 6: prune redundant `lsh64 rX, 32; arsh64 rX, 32` when rX is already signed 32-bit.
			if class == asm.ALU64Class && op.ALUOp() == asm.LSh && op.Source() == asm.ImmSource && inst.Constant == 32 &&
				nextClass == asm.ALU64Class && nextOp.ALUOp() == asm.ArSh && nextOp.Source() == asm.ImmSource && next.Constant == 32 &&
				inst.Dst == next.Dst && canDrop(i) {
				ra := attrs[i].Regs[inst.Dst]
				if ra.Initialized && ra.Class == VerifierScalar && ra.MinS >= math.MinInt32 && ra.MaxS <= math.MaxInt32 {
					drop(i)
					i++
					continue
				}
			}

			// Copy forwarding: `mov rA, rB; mov rC, rA` -> `mov rC, rB` when rA is dead.
			// Preserve BPF_ADDR_SPACE_CAST (Offset != 0).
			if class == asm.ALU64Class && op.ALUOp() == asm.Mov && op.Source() == asm.RegSource && inst.Offset == 0 &&
				nextClass == asm.ALU64Class && nextOp.ALUOp() == asm.Mov && nextOp.Source() == asm.RegSource && next.Offset == 0 &&
				next.Src == inst.Dst && attrs[i+1].LiveOutRegs&regMaskBit(inst.Dst) == 0 {
				rep := asm.Mov.Reg(next.Dst, inst.Src)
				if sym := inst.Symbol(); sym != "" {
					rep = rep.WithSymbol(sym)
				}
				emit(rep)
				i++
				changed = true
				continue
			}
		}

		emit(inst)
	}

	if !changed {
		return insns, false
	}
	return pruneUnreachableInstructions(out, coreSymbols), true
}

// pruneUnreachableInstructions removes instructions that are syntactically
// unreachable from PC 0 (e.g. jump trampolines orphaned by jump threading).
func pruneUnreachableInstructions(insns asm.Instructions, coreSymbols map[string]bool) asm.Instructions {
	n := len(insns)
	if n == 0 {
		return insns
	}
	symbols := make(map[string]int, n/4+1)
	for i, inst := range insns {
		if sym := inst.Symbol(); sym != "" {
			symbols[sym] = i
		}
	}
	reachable := make([]bool, n)
	queue := make([]int, 0, n)
	reachable[0] = true
	queue = append(queue, 0)
	for len(queue) > 0 {
		pc := queue[0]
		queue = queue[1:]
		inst := insns[pc]
		eff := currentBPF.Instructions.Effect(inst)
		if eff.IsExit {
			continue
		}
		if eff.IsJump || eff.IsBranch {
			target := pc + 1 + int(inst.Offset)
			if ref := inst.Reference(); ref != "" {
				if idx, ok := symbols[ref]; ok {
					target = idx
				} else {
					target = -1
				}
			}
			if target >= 0 && target < n && !reachable[target] {
				reachable[target] = true
				queue = append(queue, target)
			}
			if eff.IsBranch && pc+1 < n && !reachable[pc+1] {
				reachable[pc+1] = true
				queue = append(queue, pc+1)
			}
			continue
		}
		if pc+1 < n && !reachable[pc+1] {
			reachable[pc+1] = true
			queue = append(queue, pc+1)
		}
	}
	allReachable := true
	for i := range n {
		if !reachable[i] {
			if sym := insns[i].Symbol(); sym != "" && coreSymbols[sym] {
				return insns
			}
			allReachable = false
		}
	}
	if allReachable {
		return insns
	}
	pruned := make(asm.Instructions, 0, n)
	for i, inst := range insns {
		if reachable[i] {
			pruned = append(pruned, inst)
		}
	}
	return pruned
}

func (b *backend) scratchpadAlloc(allocation *InstructionIR) (scratchpadLocal, bool) {
	if b == nil || b.scratchpad == nil || allocation == nil {
		return scratchpadLocal{}, false
	}
	local, ok := b.scratchpad.Allocations[allocation]
	return local, ok
}

func (b *backend) lowerPhiCopies(block, predecessor *BlockIR) error {
	if block == nil || predecessor == nil || block.Function != predecessor.Function {
		return FormatError("ruraq: inconsistent IR predecessor")
	}
	index := -1
	for edgeIndex, candidate := range block.Predecessors {
		if candidate == predecessor {
			index = edgeIndex
			break
		}
	}
	if index < 0 {
		return FormatError("ruraq: inconsistent IR predecessor")
	}
	phiEdge := func(phi *InstructionIR) (ValueID, bool) {
		if phi == nil || index >= len(phi.PhiEdges) || phi.PhiEdges[index].Pred != predecessor {
			return NoValue, false
		}
		return phi.PhiEdges[index].Value, true
	}
	skipPhiID := NoValue
	if scope, isIterHeader := b.iterNumScopes[block]; isIterHeader {
		skipPhiID = scope.loop.IndexValue
	}

	for _, phi := range block.Instructions {
		if phi.Operation != IROpPhi {
			break
		}
		if skipPhiID != NoValue && phi.ID == skipPhiID {
			continue
		}
		sourceID, hasSource := phiEdge(phi)
		if !hasSource {
			return FormatError("ruraq: inconsistent IR phi node")
		}
		if sourceID == phi.ID {
			continue
		}
		if scratch, planned := b.stringPhiScratchIR[phi]; planned {
			if err := b.loadStringLength(b.irFunction.Value(sourceID), asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R10, scratch, asm.R0, asm.DWord))
		}
		if scratch, planned := b.slicePhiScratchIR[phi]; planned {
			if err := b.loadSliceDescriptorIR(sourceID, "len", asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R10, scratch.length, asm.R0, asm.DWord))
			if err := b.loadSliceDescriptorIR(sourceID, "cap", asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R10, scratch.capacity, asm.R0, asm.DWord))
		}
	}

	copies := make([]phiEdgeCopy, 0)
	for _, phi := range block.Instructions {
		if phi.Operation != IROpPhi {
			break
		}
		if skipPhiID != NoValue && phi.ID == skipPhiID {
			continue
		}
		if _, staticFunctionValue := staticFunctionValueTargetsIR(b.irFunction.Value(phi.ID), make(map[ValueID]bool)); staticFunctionValue {
			continue
		}
		if _, isMap := types.Unalias(phi.Type).Underlying().(*types.Map); isMap && b.goMaps != nil && b.goMaps.resolveIR(b.irFunction, phi.ID) != nil {
			// Map descriptors are represented by their statically proven identity;
			// copying a stack pointer into another stack slot would lose verifier
			// provenance and is unnecessary for aliases of the same table.
			continue
		}
		if b.goMaps != nil && persistentHandlesIR(b.goMaps.persistent, phi) {
			continue
		}
		sourceID, hasSource := phiEdge(phi)
		if !hasSource {
			return FormatError("ruraq: inconsistent IR phi node")
		}
		if destStorage, isAgg := b.aggregatesIR[phi.ID]; isAgg {
			if sourceID == phi.ID || destStorage.size <= 0 {
				continue
			}
			srcVal := b.irFunction.Value(sourceID)
			if srcVal != nil && srcVal.IsConst() {
				b.zeroMemory(destStorage.offset, destStorage.size)
				continue
			}
			if srcStorage, hasSrc := b.aggregatesIR[sourceID]; hasSrc {
				if srcStorage.offset == destStorage.offset {
					continue
				}
				for copied := 0; copied < destStorage.size; {
					rem := destStorage.size - copied
					srcOff := srcStorage.offset + int16(copied)
					dstOff := destStorage.offset + int16(copied)
					switch {
					case rem >= 8 && int(srcOff)%8 == 0 && int(dstOff)%8 == 0:
						b.emit(asm.LoadMem(asm.R0, asm.R10, srcOff, asm.DWord), asm.StoreMem(asm.R10, dstOff, asm.R0, asm.DWord))
						copied += 8
					case rem >= 4 && int(srcOff)%4 == 0 && int(dstOff)%4 == 0:
						b.emit(asm.LoadMem(asm.R0, asm.R10, srcOff, asm.Word), asm.StoreMem(asm.R10, dstOff, asm.R0, asm.Word))
						copied += 4
					case rem >= 2 && int(srcOff)%2 == 0 && int(dstOff)%2 == 0:
						b.emit(asm.LoadMem(asm.R0, asm.R10, srcOff, asm.Half), asm.StoreMem(asm.R10, dstOff, asm.R0, asm.Half))
						copied += 2
					default:
						b.emit(asm.LoadMem(asm.R0, asm.R10, srcOff, asm.Byte), asm.StoreMem(asm.R10, dstOff, asm.R0, asm.Byte))
						copied++
					}
				}
				continue
			}
			return FormatError("aggregate phi edge %d -> %d has no stack storage", sourceID, phi.ID)
		}
		if sourceID != phi.ID {
			copies = append(copies, phiEdgeCopy{destination: phi.ID, source: sourceID})
		}
	}

	remainingUses := make(map[ValueID]int, len(copies))
	for _, copy := range copies {
		if !copy.scratch {
			remainingUses[copy.source]++
		}
	}
	for len(copies) != 0 {
		ready := -1
		for copyIndex, copy := range copies {
			if remainingUses[copy.destination] == 0 {
				ready = copyIndex
				break
			}
		}
		if ready < 0 {
			copy := copies[0]
			if err := b.loadIR(copy.destination, asm.R5); err != nil {
				return err
			}
			for copyIndex := range copies {
				if !copies[copyIndex].scratch && copies[copyIndex].source == copy.destination {
					copies[copyIndex].scratch = true
					remainingUses[copy.destination]--
				}
			}
			continue
		}

		copy := copies[ready]
		if copy.scratch {
			b.emit(asm.Mov.Reg(asm.R0, asm.R5))
		} else {
			if err := b.loadIR(copy.source, asm.R0); err != nil {
				return err
			}
			remainingUses[copy.source]--
		}
		if err := b.storeIR(copy.destination, asm.R0); err != nil {
			return err
		}
		copies = append(copies[:ready], copies[ready+1:]...)
	}

	for _, phi := range block.Instructions {
		if phi.Operation != IROpPhi {
			break
		}
		if skipPhiID != NoValue && phi.ID == skipPhiID {
			continue
		}
		if offset, tagged := b.interfaceTagSlotsIR[phi]; tagged {
			sourceID, hasSource := phiEdge(phi)
			if !hasSource {
				return FormatError("ruraq: inconsistent IR interface phi node")
			}
			tag, ok := staticInterfacePhiTagIndexIR(b.irFunction, phi, sourceID)
			if !ok {
				return FormatError("ruraq: interface phi edge has no concrete type tag")
			}
			b.emit(asm.StoreImm(asm.R10, offset, int64(tag), asm.Byte))
		}
		if offset, tagged := b.functionTagSlotsIR[phi]; tagged {
			sourceID, hasSource := phiEdge(phi)
			if !hasSource {
				return FormatError("ruraq: inconsistent IR function-value phi node")
			}
			tag, ok := staticFunctionPhiTagIndexIR(phi, sourceID)
			if !ok {
				return FormatError("function-value phi edge has no statically proven function target")
			}
			b.emit(asm.StoreImm(asm.R10, offset, int64(tag), asm.Byte))
		}
		if scratch, tagged := b.slicePhiScratchIR[phi]; tagged {
			sourceID, hasSource := phiEdge(phi)
			if !hasSource {
				return FormatError("ruraq: inconsistent IR slice phi node")
			}
			if sourceID == phi.ID {
				continue
			}
			lengthSlot, hasLength := b.sliceLengthSlotsIR[phi.ID]
			capacitySlot, hasCapacity := b.sliceCapacitySlotsIR[phi.ID]
			if !hasLength || !hasCapacity {
				return FormatError("slice phi has no descriptor slots")
			}
			b.emit(
				asm.LoadMem(asm.R0, asm.R10, scratch.length, asm.DWord),
				asm.StoreMem(asm.R10, lengthSlot, asm.R0, asm.DWord),
				asm.LoadMem(asm.R0, asm.R10, scratch.capacity, asm.DWord),
				asm.StoreMem(asm.R10, capacitySlot, asm.R0, asm.DWord),
			)
		}
		if scratch, tagged := b.stringPhiScratchIR[phi]; tagged {
			sourceID, hasSource := phiEdge(phi)
			if !hasSource {
				return FormatError("ruraq: inconsistent IR string phi node")
			}
			if sourceID == phi.ID {
				continue
			}
			lengthSlot, hasLength := b.stringLengthSlotsIR[phi.ID]
			if !hasLength {
				return FormatError("string phi has no length descriptor")
			}
			b.emit(
				asm.LoadMem(asm.R0, asm.R10, scratch, asm.DWord),
				asm.StoreMem(asm.R10, lengthSlot, asm.R0, asm.DWord),
			)
		}
	}
	return nil
}

func staticInterfacePhiTagIndexIR(function *FunctionIR, phi *InstructionIR, sourceID ValueID) (int, bool) {
	if function == nil || phi == nil || !staticInterfacePhiNeedsTagIR(function, phi) {
		return 0, false
	}
	source := function.Value(sourceID)
	if source == nil || source.Kind != ValInstr || source.Def == nil || source.Def.Operation != IROpMakeInterface || len(source.Def.Args) != 1 {
		return 0, false
	}
	alternatives, ok := staticInterfaceAlternativesIR(function, phi.ID, make(map[ValueID]bool))
	if !ok {
		return 0, false
	}
	sourceConcrete := function.Value(source.Def.Args[0])
	if sourceConcrete == nil {
		return 0, false
	}
	seen := make([]types.Type, 0, len(alternatives))
	for _, alternative := range alternatives {
		if len(alternative.Args) != 1 {
			return 0, false
		}
		concrete := function.Value(alternative.Args[0])
		if concrete == nil {
			return 0, false
		}
		duplicate := false
		for _, prior := range seen {
			if types.Identical(types.Unalias(prior), types.Unalias(concrete.Type)) {
				duplicate = true
				break
			}
		}
		if duplicate {
			continue
		}
		if types.Identical(types.Unalias(sourceConcrete.Type), types.Unalias(concrete.Type)) {
			return len(seen), true
		}
		seen = append(seen, concrete.Type)
	}
	return 0, false
}

func validateInstructionEncoding(instructions asm.Instructions, kind ebpf.ProgramType) error {
	for index, instruction := range instructions {
		if instruction.OpCode == 0 {
			return FormatError("instruction %d has no opcode", index)
		}
		if err := currentBPF.Instructions.Validate(instruction); err != nil {
			start := max(0, index-5)
			return WrapError(fmt.Sprintf("instruction %d (%#v opcode=0x%02x dst=%d src=%d off=%d imm=%d), context=%#v", index, instruction, uint8(instruction.OpCode), instruction.Dst, instruction.Src, instruction.Offset, instruction.Constant, instructions[start:index+1]), err)
		}
		if kind == ebpf.RawTracepoint && instruction.IsKfuncCall() {
			return FormatError("instruction %d calls a kfunc, which ruraq has not enabled for raw tracepoints", index)
		}
	}
	symbols := make(map[string]int64)
	iterator := instructions.Iterate()
	for iterator.Next() {
		if name := iterator.Ins.Symbol(); name != "" {
			symbols[name] = int64(iterator.Offset)
		}
	}
	iterator = instructions.Iterate()
	for iterator.Next() {
		if reference := iterator.Ins.Reference(); reference != "" && iterator.Ins.OpCode.Class().IsJump() && iterator.Ins.OpCode.JumpOp() != asm.Call {
			distance := symbols[reference] - int64(iterator.Offset) - 1
			if distance < math.MinInt16 || distance > math.MaxInt16 {
				return FormatError("branch to %q exceeds the eBPF jump range", reference)
			}
		}
	}
	copyOfInstructions := append(asm.Instructions(nil), instructions...)
	return copyOfInstructions.Marshal(io.Discard, currentBPF.ByteOrder)
}

func (b *backend) lowerBranchIR(block *BlockIR, branch *InstructionIR) error {
	if block == nil || branch == nil || branch.Operation != IROpIf || len(branch.Targets) != 2 || len(branch.Args) != 1 {
		return FormatError("conditional branch has invalid IR targets or condition")
	}
	if isEmptyRangeLoopIR(b.irFunction, block) {
		b.emit(asm.Ja.Label(b.edgeTargetIR(block, branch.Targets[1])))
		return nil
	}
	if condition, known := constantBoolIR(b.irFunction, branch.Args[0]); known {
		successor := branch.Targets[1]
		if condition {
			successor = branch.Targets[0]
		}
		b.emit(asm.Ja.Label(b.edgeTargetIR(block, successor)))
		return nil
	}
	trueTarget := b.edgeTargetIR(block, branch.Targets[0])
	falseTarget := b.edgeTargetIR(block, branch.Targets[1])
	condition := b.irFunction.Value(branch.Args[0])
	if condition != nil && condition.Def != nil && condition.Def.Operation == IROpBinOp && len(condition.Def.Args) == 2 {
		comparison := condition.Def
		left := b.irFunction.Value(comparison.Args[0])
		right := b.irFunction.Value(comparison.Args[1])
		if left != nil && right != nil && isErrorType(left.Type) && isErrorType(right.Type) &&
			(comparison.Token == token.EQL || comparison.Token == token.NEQ) && (left.IsNil() || right.IsNil()) {
			errValue := left
			if left.IsNil() {
				errValue = right
			}
			if corrPtr, invert := b.correlatedErrorBranchPointerIR(errValue.ID); corrPtr != NoValue {
				checkReg := asm.R0
				if reg, inReg := b.registersIR[corrPtr]; inReg {
					checkReg = reg
				} else if err := b.loadIR(corrPtr, asm.R0); err != nil {
					return err
				}
				wantEqZero := (comparison.Token == token.NEQ) != invert
				if wantEqZero {
					b.emit(asm.JEq.Imm(checkReg, 0, trueTarget), asm.Ja.Label(falseTarget))
				} else {
					b.emit(asm.JNE.Imm(checkReg, 0, trueTarget), asm.Ja.Label(falseTarget))
				}
				return nil
			}
		}
		if isFusedNilComparisonIR(comparison, block) {
			left, right := b.irFunction.Value(comparison.Args[0]), b.irFunction.Value(comparison.Args[1])
			pointer := left
			if left.IsNil() {
				pointer = right
			}
			checkReg := asm.R0
			if reg, inReg := b.registersIR[pointer.ID]; inReg {
				checkReg = reg
			} else if err := b.loadIR(pointer.ID, asm.R0); err != nil {
				return err
			}
			if result, needsZero := b.deferredRingbufZeroIR[pointer.ID]; needsZero {
				nilTarget, nonNilTarget := trueTarget, falseTarget
				if comparison.Token == token.NEQ {
					nilTarget, nonNilTarget = falseTarget, trueTarget
				}
				b.emit(asm.JEq.Imm(checkReg, 0, nilTarget), asm.Mov.Reg(asm.R1, checkReg))
				if err := b.zeroMemoryAt(asm.R1, 0, result.ValueSize, int(b.sizes.Alignof(result.ValueType))); err != nil {
					return err
				}
				b.emit(asm.Ja.Label(nonNilTarget))
				return nil
			}
			jump := asm.JEq
			if comparison.Token == token.NEQ {
				jump = asm.JNE
			}
			b.emit(jump.Imm(checkReg, 0, trueTarget), asm.Ja.Label(falseTarget))
			return nil
		}
	}
	if err := b.loadIR(branch.Args[0], asm.R0); err != nil {
		return err
	}
	b.emit(asm.JNE.Imm(asm.R0, 0, trueTarget), asm.Ja.Label(falseTarget))
	return nil
}

func (b *backend) lowerJumpIR(block *BlockIR, jump *InstructionIR) error {
	if block == nil || jump == nil || jump.Operation != IROpJump || len(jump.Targets) != 1 {
		return FormatError("jump has invalid IR targets")
	}
	if b.channelRangeEntries[block] {
		// R9 is reserved for the range's induction state. Initialize it on
		// the preheader edge so backedges preserve the verifier-visible bound.
		b.emit(asm.Mov.Imm(asm.R9, 0))
	}
	b.emit(asm.Ja.Label(b.edgeTargetIR(block, jump.Targets[0])))
	return nil
}

func isFusedNilComparisonIR(operation *InstructionIR, block *BlockIR) bool {
	if operation == nil || block == nil || operation.Operation != IROpBinOp ||
		(operation.Token != token.EQL && operation.Token != token.NEQ) || len(operation.Args) != 2 ||
		len(block.Instructions) == 0 {
		return false
	}
	branch := block.Instructions[len(block.Instructions)-1]
	if branch == nil || branch.Operation != IROpIf || len(branch.Args) != 1 || branch.Args[0] != operation.ID {
		return false
	}
	left, right := block.Function.Value(operation.Args[0]), block.Function.Value(operation.Args[1])
	if left == nil || right == nil {
		return false
	}
	leftPointer := isPointerType(left.Type)
	rightPointer := isPointerType(right.Type)
	if !leftPointer || !right.IsNil() {
		if !rightPointer || !left.IsNil() {
			return false
		}
	}
	result := block.Function.Value(operation.ID)
	return result != nil && len(result.Users) == 1 && result.Users[0] == branch
}

func (b *backend) exactConvertedByteSliceElementAddressIR(address *ValueIR) bool {
	if b == nil || b.irFunction == nil || address == nil || address.Function != b.irFunction ||
		address.Def == nil || address.Def.Operation != IROpIndexAddr || len(address.Def.Args) != 2 {
		return false
	}
	base := b.irFunction.Value(address.Def.Args[0])
	index := b.irFunction.Value(address.Def.Args[1])
	if base == nil || index == nil || !isByteSliceType(base.Type) {
		return false
	}
	layout, exact := staticSliceLayoutOfIR(b.irFunction, base, make(map[ValueID]bool))
	if !exact || !isByteType(layout.element) {
		return false
	}
	if _, localBacking := b.byteSliceStorageIR[layout.backing]; !localBacking {
		return false
	}
	indexValue, constant := constantInt64IR(b.irFunction, index.ID)
	return constant && indexValue >= 0 && indexValue < layout.length
}

func (b *backend) lowerInstruction(blockIR *BlockIR, instructionIR *InstructionIR) error {
	if instructionIR == nil {
		return FormatError("cannot lower a missing IR instruction")
	}
	if b.goMaps != nil && persistentHandlesIR(b.goMaps.persistent, instructionIR) {
		return b.lowerResourceInstructionIR(instructionIR)
	}
	if analysisPacketInstructionIR(b.analysis, instructionIR) &&
		!(instructionIR.Operation == IROpIf &&
			b.usesPacketTotalLengthGuard()) {
		b.lowerPacketInstructionIR(instructionIR)
		return nil
	}
	if analysisFusedPacketCheckIR(b.analysis, instructionIR.ID) && !b.usesPacketTotalLengthGuard() {
		return nil
	}
	for _, feature := range b.features {
		handled, err := feature.lower(b, blockIR, instructionIR)
		if err != nil {
			return err
		}
		if handled {
			return nil
		}
	}
	switch instructionIR.Operation {
	case IROpAlloc:
		if local, ok := b.localsIR[instructionIR.ID]; ok {
			// An SSA allocation represents a new Go zero-valued object each time
			// its block executes, including repeated executions in a loop.
			if local.scratchMap != "" {
				_ = b.loadIR(instructionIR.ID, asm.R1)
				pointer, ok := types.Unalias(instructionIR.Type).Underlying().(*types.Pointer)
				if !ok {
					return FormatError("scratch allocation has non-pointer type %s", instructionIR.Type)
				}
				if err := b.zeroMemoryAt(asm.R1, 0, local.size, int(b.sizes.Alignof(pointer.Elem()))); err != nil {
					return err
				}
			} else {
				b.zeroMemory(local.offset, local.size)
			}
		}
		return nil
	case IROpStore:
		if b.localRodata != nil && b.localRodata.omitted[instructionIR] {
			return nil
		}
		if len(instructionIR.Args) != 2 {
			return FormatError("store is missing its IR address or value")
		}
		addressID, valueID := instructionIR.Args[0], instructionIR.Args[1]
		addressValue, value := b.irFunction.Value(addressID), b.irFunction.Value(valueID)
		if addressValue == nil || value == nil {
			return FormatError("store has a missing IR address or value")
		}
		isAllocation := addressValue.Def != nil && addressValue.Def.Operation == IROpAlloc
		if isAllocation && b.opaqueLocalIR[addressID] {
			if len(b.irFunction.Params) == 1 && valueID == b.irFunction.Params[0] {
				return nil
			}
			return FormatError("tracepoint context cannot be copied or modified")
		}
		if b.sizes.Sizeof(value.Type) == 0 && isAllocation && isMemoryType(value.Type) {
			return nil
		}
		isFreevar := addressValue.Kind == ValFreeVar
		freevarScalar := false
		if isFreevar && isSupportedClosureFreeVarIR(b.irFunction, addressValue) {
			pointer, ok := types.Unalias(addressValue.Type).Underlying().(*types.Pointer)
			freevarScalar = ok && isScalar(pointer.Elem()) && isScalar(value.Type)
		}
		if !freevarScalar && !b.analysis.HasAddressPointerIR(addressValue, instructionIR, b.sizes.Sizeof(value.Type)) &&
			!b.exactConvertedByteSliceElementAddressIR(addressValue) {
			return FormatError("writes through non-local pointers are not supported")
		}
		if !isScalar(value.Type) {
			if isChannelType(value.Type) || isErrorType(value.Type) || isUniqueHandleWordType(value.Type) {
				_ = b.loadIR(valueID, asm.R0)
				_ = b.loadIR(addressID, asm.R1)
				b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
				return nil
			}
			if !isAggregateType(value.Type) && !isAggregateWithUniqueHandle(value.Type) {
				return FormatError("aggregate copies require fixed arrays or structs of supported values")
			}
			if value.IsNil() {
				_ = b.loadIR(addressID, asm.R1)
				return b.zeroMemoryAt(asm.R1, 0, int(b.sizes.Sizeof(value.Type)), int(b.sizes.Alignof(value.Type)))
			}
			_ = b.loadIR(valueID, asm.R1)
			_ = b.loadIR(addressID, asm.R2)
			b.castArenaAllocationResultIR(addressID, asm.R2)
			return b.copyMemory(value.Type, asm.R1, asm.R2)
		}
		_ = b.loadIR(valueID, asm.R0)
		_ = b.loadIR(addressID, asm.R1)
		b.castArenaAllocationResultIR(addressID, asm.R1)
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, b.scalarSize(value.Type)))
		return nil
	case IROpSend:
		if b.channels != nil && b.channels.PanicSendsIR[instructionIR].Ok {
			unwind, supported := planClosedChannelSendRecoveryIR(b.irFunction, b.irFunction.Blocks, instructionIR)
			if !supported {
				return FormatError("closed-channel send has no bounded recovery plan")
			}
			b.emitDestroyActiveItersForBlock(blockIR)
			return b.lowerRecoveredPanic(unwind)
		}
		if b.channels != nil && b.channels.ReadySendsIR[instructionIR].Ok {
			return b.lowerReadyLocalChannelSend(instructionIR)
		}
		return FormatError("channel send has no nonblocking local-channel proof")
	case IROpUnOp:
		if b.localRodata != nil && b.localRodata.omitted[instructionIR] {
			return nil
		}
		if len(instructionIR.Args) != 1 {
			return FormatError("unary operation has no IR operand")
		}
		if instructionIR.Token == token.MUL {
			if _, _, programArrayElement := programArrayElementIR(b.irFunction, instructionIR.ID, b.packagePath); programArrayElement {
				return nil
			}
		}
		operandID := instructionIR.Args[0]
		operand := b.irFunction.Value(operandID)
		if operand == nil {
			return FormatError("unary operation has a missing IR operand")
		}
		if operand.Kind == ValGlobal && operand.Global != nil && b.globals != nil && b.globals.NetipValuesIR[operand.Global] != nil {
			return b.emitNetipConstant(instructionIR, b.globals.NetipValuesIR[operand.Global])
		}
		if instructionIR.Token == token.MUL && operand.Kind == ValGlobal && operand.Global != nil && b.globals != nil {
			if _, isROSlice := b.globals.RodataSlicesIR[operand.Global]; isROSlice {
				return nil
			}
			if _, isROStructPtr := b.globals.RodataStructPtrsIR[operand.Global]; isROStructPtr {
				return nil
			}
			if _, isROStringMap := b.globals.RodataStringMapsIR[operand.Global]; isROStringMap {
				return nil
			}
			if _, isROPtrSlice := b.globals.RodataStructPtrSlicesIR[operand.Global]; isROPtrSlice {
				return nil
			}
			if _, isROStrSlice := b.globals.RodataStringSlicesIR[operand.Global]; isROStrSlice {
				return nil
			}
			if _, isROStructVal := b.globals.RodataStructValsIR[operand.Global]; isROStructVal {
				return nil
			}
			if entry, isROStr := b.globals.RodataStringsIR[operand.Global]; isROStr {
				b.emit(asm.Instruction{
					OpCode:   asm.LoadImmOp(asm.DWord),
					Dst:      asm.R0,
					Src:      asm.PseudoMapValue,
					Constant: entry.Offset,
				}.WithReference(".rodata"))
				if offset, hasLen := b.stringLengthSlotsIR[instructionIR.ID]; hasLen {
					b.emit(asm.LoadImm(asm.R1, entry.Length, asm.DWord))
					b.emit(asm.StoreMem(asm.R10, offset, asm.R1, asm.DWord))
				}
				return b.storeIR(instructionIR.ID, asm.R0)
			}
			if _, isROEmbed := b.globals.RodataEmbedFSIR[operand.Global]; isROEmbed {
				return nil
			}
			if _, isDataSlice := b.globals.DataSlicesIR[operand.Global]; isDataSlice {
				return nil
			}
			if info, isROHandle := b.globals.RodataUniqueHandlesIR[operand.Global]; isROHandle {
				if info.IsNil {
					b.emit(asm.Mov.Imm(asm.R0, 0))
				} else {
					b.emit(asm.Instruction{
						OpCode:   asm.LoadImmOp(asm.DWord),
						Dst:      asm.R0,
						Src:      asm.PseudoMapValue,
						Constant: info.Offset,
					}.WithReference(".rodata"))
				}
				return b.storeIR(instructionIR.ID, asm.R0)
			}
			if b.globals.FoldedOnceFuncsIR[operand.Global] || b.globals.FoldedSyncOnceIR[operand.Global] {
				return nil
			}
			if _, isFoldedOnceVal := b.globals.FoldedOnceValuesIR[operand.Global]; isFoldedOnceVal {
				return nil
			}
		}
		if instructionIR.Token == token.MUL && operand.Def != nil && operand.Def.Operation == IROpFieldAddr && len(operand.Def.Args) == 1 && b.globals != nil {
			if fieldPtr, isROFieldPtr := rodataStructValFieldPtrForValueIR(b.irFunction, b.irFunction.Value(instructionIR.ID), b.globals); isROFieldPtr {
				if fieldPtr.IsNil {
					b.emit(asm.Mov.Imm(asm.R0, 0))
				} else {
					b.emit(asm.Instruction{
						OpCode:   asm.LoadImmOp(asm.DWord),
						Dst:      asm.R0,
						Src:      asm.PseudoMapValue,
						Constant: fieldPtr.Offset,
					}.WithReference(".rodata"))
				}
				return b.storeIR(instructionIR.ID, asm.R0)
			}
			if _, spInfo, isROStructPtr := rodataStructPtrGlobalForValueIR(b.irFunction, b.irFunction.Value(operand.Def.Args[0]), b.globals); isROStructPtr {
				if _, isSliceField := spInfo.SliceFields[operand.Def.FieldIdx]; isSliceField {
					return nil
				}
				if cv, isScalarField := spInfo.ScalarFields[operand.Def.FieldIdx]; isScalarField && cv != nil {
					var raw int64
					if cv.Kind() == constant.Bool {
						if constant.BoolVal(cv) {
							raw = 1
						}
					} else if cv.Kind() == constant.Int {
						if iv, ok := constant.Int64Val(cv); ok {
							raw = iv
						}
					}
					b.emit(asm.Mov.Imm(asm.R0, int32(raw)))
					if raw != int64(int32(raw)) {
						b.emit(asm.LoadImm(asm.R0, raw, asm.DWord))
					}
					b.normalize(asm.R0, instructionIR.Type)
					return b.storeIR(instructionIR.ID, asm.R0)
				}
			}
		}

		if instructionIR.Token == token.MUL && operand.Def != nil && operand.Def.Operation == IROpIndexAddr {
			indexAddr := operand.Def
			if b.localRodata != nil {
				if tbl, ok := b.localRodata.readAddrs[indexAddr]; ok {
					return b.lowerRodataTableLoadIR(instructionIR, tbl.offset, tbl.length, tbl.elemType, b.irFunction.Value(indexAddr.Args[1]))
				}
			}
			if tbl, ok := b.globalRodataArrayForIndexAddr(indexAddr); ok {
				return b.lowerRodataTableLoadIR(instructionIR, tbl.offset, tbl.length, tbl.elemType, b.irFunction.Value(indexAddr.Args[1]))
			}
			if tbl, ok := b.rodataSliceScalarForIndexAddr(indexAddr); ok {
				return b.lowerRodataTableLoadIR(instructionIR, tbl.offset, tbl.length, tbl.elemType, b.irFunction.Value(indexAddr.Args[1]))
			}
		}
		if instructionIR.Token == token.MUL && operand.Def != nil && operand.Def.Operation == IROpFieldAddr {
			fieldIR := operand.Def
			if rawAccess, kernel := b.analysis.KernelFieldsIR[fieldIR]; kernel {
				if access, ok := rawAccess.(kernelFieldAccess); ok {
					b.lowerKernelFieldReadIR(instructionIR, fieldIR, access)
					return nil
				}
			}
		}
		if instructionIR.Token == token.ARROW && b.channels != nil && b.channels.ReadyReceivesIR[instructionIR].Ok {
			return b.lowerReadyLocalChannelReceive(instructionIR)
		}
		if instructionIR.Token == token.ARROW && b.channels != nil && b.channels.ClosedReceivesIR[instructionIR].Ok {
			return b.lowerClosedLocalChannelReceive(instructionIR)
		}
		if instructionIR.Token == token.MUL && b.lowerChannelValueLoad(instructionIR) {
			return nil
		}
		if instructionIR.Token == token.MUL && isAggregateType(instructionIR.Type) && b.sizes.Sizeof(instructionIR.Type) == 0 {
			if operand.Kind == ValGlobal && operand.Global != nil && b.globals != nil {
				if location, found := b.globals.Address(operand.Global); found && location.Size == 0 {
					return nil
				}
			}
		}
		if instructionIR.Token != token.MUL {
			if instructionIR.Token == token.ADD || instructionIR.Token == token.SUB || instructionIR.Token == token.XOR {
				return b.lowerUnaryOp(instructionIR)
			}
			if instructionIR.Token != token.NOT || !isBool(instructionIR.Type) {
				return FormatError("unary operation %s is not supported", instructionIR.Token)
			}
			_ = b.loadIR(operandID, asm.R0)
			notLabel := b.valueLabelIR(instructionIR.ID, "not")
			doneLabel := b.valueLabelIR(instructionIR.ID, "done")
			b.emit(asm.Mov.Imm(asm.R1, 0), asm.JEq.Reg(asm.R0, asm.R1, notLabel), asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(doneLabel))
			b.mark(notLabel)
			b.emit(asm.Mov.Imm(asm.R0, 1))
			b.mark(doneLabel)
			_ = b.storeIR(instructionIR.ID, asm.R0)
			return nil
		}
		if operand.Kind == ValFreeVar {
			_, supported := b.slotsIR[operandID]
			pointer, pointerOK := types.Unalias(operand.Type).Underlying().(*types.Pointer)
			if supported && pointerOK && isScalar(pointer.Elem()) && types.Identical(types.Unalias(pointer.Elem()), types.Unalias(instructionIR.Type)) {
				_ = b.loadIR(operandID, asm.R1)
				b.emit(asm.LoadMem(asm.R0, asm.R1, 0, b.scalarSize(pointer.Elem())))
				b.normalize(asm.R0, instructionIR.Type)
				_ = b.storeIR(instructionIR.ID, asm.R0)
				return nil
			}
			if !supported || !pointerOK || !isMemoryType(pointer.Elem()) || !types.Identical(types.Unalias(pointer.Elem()), types.Unalias(instructionIR.Type)) {
				return FormatError("closure free variable does not have a supported captured value")
			}
		}
		if operand.Kind == ValGlobal && operand.Global != nil {
			if code, isSentinel := sentinelErrorCode(operand.Global, b.packagePath); isSentinel && isErrorType(instructionIR.Type) {
				b.emit(asm.LoadImm(asm.R0, int64(code), asm.DWord))
				_ = b.storeIR(instructionIR.ID, asm.R0)
				return nil
			}
		}
		if isErrorType(instructionIR.Type) || isUniqueHandleWordType(instructionIR.Type) {
			_ = b.loadIR(operandID, asm.R1)
			b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord))
			_ = b.storeIR(instructionIR.ID, asm.R0)
			return nil
		}
		if operand.Kind == ValGlobal && operand.Global != nil {
			if _, ok := b.mapResources[operand.Global.Name]; ok {
				// The package global is a static map descriptor, not runtime data.
				return nil
			}
		}
		if b.globals != nil {
			if _, _, isFoldedPtr := mir.FoldedOnceValuePtrAddressForValue(b.irFunction, operand, b.globals); isFoldedPtr {
				if b.sizes.Sizeof(instructionIR.Type) == 0 && isAggregateType(instructionIR.Type) {
					return nil
				}
				if !isScalar(instructionIR.Type) {
					if !hasSemanticReferrersIR(b.irFunction.Value(instructionIR.ID)) {
						return nil
					}
					if !isAggregateType(instructionIR.Type) && !isAggregateWithUniqueHandle(instructionIR.Type) {
						return FormatError("aggregate value loads require a fixed local array or struct")
					}
					if err := b.loadIR(operandID, asm.R1); err != nil {
						return err
					}
					if err := b.loadIR(instructionIR.ID, asm.R2); err != nil {
						return err
					}
					return b.copyMemory(instructionIR.Type, asm.R1, asm.R2)
				}
				if err := b.loadIR(operandID, asm.R1); err != nil {
					return err
				}
				b.emit(asm.LoadMem(asm.R0, asm.R1, 0, b.scalarSize(instructionIR.Type)))
				b.normalize(asm.R0, instructionIR.Type)
				return b.storeIR(instructionIR.ID, asm.R0)
			}
		}
		pointer, hasPointer := b.analysis.PointerAtIR(operand, instructionIR)
		zeroSizedGlobal := false
		if hasPointer && pointer.Kind == pointerGlobalData && pointer.Global != nil && b.globals != nil && b.sizes.Sizeof(instructionIR.Type) == 0 {
			if location, found := b.globals.Address(pointer.Global); found {
				zeroSizedGlobal = location.Size == 0
			}
		}
		if !hasPointer || pointer.Kind != pointerMapValue && !zeroSizedGlobal && !b.analysis.HasAddressPointerIR(operand, instructionIR, b.sizes.Sizeof(instructionIR.Type)) {
			if !b.exactConvertedByteSliceElementAddressIR(operand) {
				if address := b.irValue(operandID); address != nil && address.Def != nil &&
					address.Def.Operation == IROpIndexAddr && len(address.Def.Args) == 2 {
					base := b.irFunction.Value(address.Def.Args[0])
					if base != nil {
						if proof, proven := dynamicSliceProofForValueIR(base, b.analysis); proven &&
							proof.Low.Min != nil && proof.Low.Max != nil && proof.Low.Min.Cmp(proof.Low.Max) != 0 &&
							proof.Backing != NoValue {
							backing := b.irFunction.Value(proof.Backing)
							if backing != nil {
								if local, isLocal := b.localsIR[backing.ID]; isLocal && local.scratchMap != "" {
									_ = b.loadIR(operandID, asm.R1)
									b.emit(asm.LoadMem(asm.R0, asm.R1, 0, b.scalarSize(instructionIR.Type)))
									b.normalize(asm.R0, instructionIR.Type)
									return b.storeIR(instructionIR.ID, asm.R0)
								}
							}
							if _, stackBacked := localStackPointerFactIR(backing, instructionIR, b.analysis, make(map[ValueID]bool)); stackBacked {
								return FormatError("dynamic slice low offset cannot address local stack backing")
							}
						}
					}
				}
				return FormatError("pointer dereferences are not supported for this value")
			}
			_ = b.loadIR(operandID, asm.R1)
			b.emit(asm.LoadMem(asm.R0, asm.R1, 0, b.scalarSize(instructionIR.Type)))
			b.normalize(asm.R0, instructionIR.Type)
			return b.storeIR(instructionIR.ID, asm.R0)
		}
		if pointer.Kind == pointerMapValue && !b.analysis.SafeDereferencesIR[instructionIR] {
			return FormatError("map lookup results must be checked against nil before dereferencing")
		}
		if isAddressablePointerKind(pointer.Kind) && b.sizes.Sizeof(instructionIR.Type) == 0 && isAggregateType(instructionIR.Type) {
			return nil
		}
		if isAddressablePointerKind(pointer.Kind) && !b.analysis.SafeDereferencesIR[instructionIR] {
			return FormatError("stack pointer dereference has no valid allocation and bounds proof")
		}
		if !isScalar(instructionIR.Type) {
			if isAddressablePointerKind(pointer.Kind) && isNetInterfaceType(instructionIR.Type) {
				_ = b.loadIR(operandID, asm.R1)
				b.castArenaAllocationResultIR(operandID, asm.R1)
				b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord))
				_ = b.storeIR(instructionIR.ID, asm.R0)
				return nil
			}
			if isAddressablePointerKind(pointer.Kind) && !hasSemanticReferrersIR(b.irFunction.Value(instructionIR.ID)) {
				return nil
			}
			if !isAddressablePointerKind(pointer.Kind) || (!isAggregateType(instructionIR.Type) && !isAggregateWithUniqueHandle(instructionIR.Type)) {
				return FormatError("aggregate value loads require a fixed local array or struct")
			}
			_ = b.loadIR(operandID, asm.R1)
			b.castArenaAllocationResultIR(operandID, asm.R1)
			_ = b.loadIR(instructionIR.ID, asm.R2)
			return b.copyMemory(instructionIR.Type, asm.R1, asm.R2)
		}
		_ = b.loadIR(operandID, asm.R1)
		b.castArenaAllocationResultIR(operandID, asm.R1)
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, b.scalarSize(instructionIR.Type)))
		b.normalize(asm.R0, instructionIR.Type)
		_ = b.storeIR(instructionIR.ID, asm.R0)
		return nil
	case IROpFieldAddr:
		if isEmbeddedContextMixin(instructionIR.Type, b.packagePath) {
			return nil
		}
		if len(instructionIR.Args) == 1 {
			if _, _, isROStructPtr := rodataStructPtrGlobalForValueIR(b.irFunction, b.irFunction.Value(instructionIR.Args[0]), b.globals); isROStructPtr {
				return nil
			}
		}
		return b.lowerFieldAddrIR(instructionIR)
	case IROpField:
		return b.lowerFieldIR(instructionIR)
	case IROpIndexAddr:
		if b.localRodata != nil && b.localRodata.omitted[instructionIR] {
			return nil
		}
		if b.localRodata != nil {
			if _, ok := b.localRodata.readAddrs[instructionIR]; ok {
				return nil
			}
		}
		if _, ok := b.globalRodataArrayForIndexAddr(instructionIR); ok {
			return nil
		}
		if _, ok := b.rodataSliceScalarForIndexAddr(instructionIR); ok {
			return nil
		}
		if len(instructionIR.Args) == 2 {
			indexed := b.irFunction.Value(instructionIR.Args[0])
			if _, info, isROSlice := rodataSliceGlobalForValueIR(b.irFunction, indexed, b.globals); isROSlice {
				return b.lowerRodataSliceIndexAddrIR(instructionIR, info)
			}
			if indexed != nil && isProgramArrayType(indexed.Type, b.packagePath) {
				return nil
			}
		}
		return b.lowerIndexAddrIR(instructionIR)
	case IROpIndex:
		if b.localRodata != nil {
			if tbl, ok := b.localRodata.readIndices[instructionIR]; ok {
				return b.lowerRodataTableLoadIR(instructionIR, tbl.offset, tbl.length, tbl.elemType, b.irFunction.Value(instructionIR.Args[1]))
			}
		}
		if len(instructionIR.Args) != 2 {
			return FormatError("index operation has invalid IR operands")
		}
		indexed := b.irFunction.Value(instructionIR.Args[0])
		if indexed == nil {
			return FormatError("indexed value is missing from module IR")
		}
		if isProgramArrayType(indexed.Type, b.packagePath) {
			return nil
		}
		if isStringType(indexed.Type) {
			return b.lowerStringIndexIR(instructionIR)
		}
		return b.lowerIndexIR(instructionIR)
	case IROpSlice:
		if len(instructionIR.Args) == 0 {
			return FormatError("slice operation has no IR operand")
		}
		sliced := b.irFunction.Value(instructionIR.Args[0])
		if sliced == nil {
			return FormatError("sliced value is missing from module IR")
		}
		if isStringType(sliced.Type) {
			return b.lowerStringSlice(instructionIR)
		}
		if _, _, isROSlice := rodataSliceGlobalForValueIR(b.irFunction, b.irFunction.Value(instructionIR.ID), b.globals); isROSlice {
			return nil
		}
		if _, copyStartPlanned := b.sliceStartSlotsIR[instructionIR.ID]; copyStartPlanned {
			return b.lowerDynamicCopySliceIR(instructionIR)
		}
		return b.lowerSliceIR(instructionIR)
	case IROpSliceToArrayPointer:
		if len(instructionIR.Args) != 1 {
			return FormatError("slice-to-array-pointer conversion has no IR operand")
		}
		if err := b.loadIR(instructionIR.Args[0], asm.R0); err != nil {
			return err
		}
		return b.storeIR(instructionIR.ID, asm.R0)
	case IROpMakeSlice:
		return b.lowerMakeSliceIR(instructionIR)
	case IROpMakeClosure:
		return nil
	case IROpMakeMap:
		return b.lowerGoMapMakeIR(instructionIR, b.goMapStorageIR[instructionIR])
	case IROpMakeChan:
		return b.lowerLocalChannelMake(instructionIR)
	case IROpMapUpdate:
		return b.lowerGoMapUpdateIR(instructionIR, b.goMapScratchIR[instructionIR])
	case IROpLookup:
		if _, info, isROStringMap := rodataStringMapForLookupIR(b.irFunction, instructionIR, b.globals); isROStringMap {
			return b.lowerRodataStringMapLookupIR(instructionIR, info)
		}
		return b.lowerGoMapLookupIR(instructionIR, b.goMapScratchIR[instructionIR])
	case IROpChangeInterface:
		if isSentinelErrorPanicArgValueIR(b.irFunction, b.irFunction.Value(instructionIR.ID), b.packagePath) {
			return nil
		}
		return FormatError("dynamic interface conversion is not supported")
	case IROpMakeInterface:
		if v := b.irFunction.Value(instructionIR.ID); v != nil && len(v.Users) == 0 {
			return nil
		}
		if isUnreachablePanicArgumentIR(b.irFunction, b.irFunction.Value(instructionIR.ID), b.analysis) ||
			isSentinelErrorPanicArgValueIR(b.irFunction, b.irFunction.Value(instructionIR.ID), b.packagePath) {
			return nil
		}
		if len(instructionIR.Args) != 1 {
			return FormatError("interface construction has no IR operand")
		}
		concrete := b.irFunction.Value(instructionIR.Args[0])
		if concrete == nil {
			return FormatError("interface construction has a missing IR operand")
		}
		if isErrorType(instructionIR.Type) {
			if isSyscallErrnoType(concrete.Type) {
				_ = b.loadIR(concrete.ID, asm.R0)
				b.emit(
					asm.Mov.Reg32(asm.R0, asm.R0),
					asm.LoadImm(asm.R1, int64(bpfErrorTagErrno), asm.DWord),
					asm.Or.Reg(asm.R0, asm.R1),
				)
				_ = b.storeIR(instructionIR.ID, asm.R0)
				return nil
			}
			if isScalar(concrete.Type) && !isBool(concrete.Type) {
				h := fnv.New32a()
				_, _ = h.Write([]byte(types.TypeString(concrete.Type, nil)))
				typeTag := (uint64(h.Sum32()) & 0x0fffffff) << 32
				tag := bpfErrorTagSentinel | typeTag
				_ = b.loadIR(concrete.ID, asm.R0)
				b.normalize(asm.R0, concrete.Type)
				b.emit(
					asm.Mov.Reg32(asm.R0, asm.R0),
					asm.LoadImm(asm.R1, int64(tag), asm.DWord),
					asm.Or.Reg(asm.R0, asm.R1),
				)
				_ = b.storeIR(instructionIR.ID, asm.R0)
				return nil
			}
			return FormatError("unsupported dynamic error type %s", concrete.Type)
		}
		if unwind, supported := planExplicitPanicRecoveryIR(b.irFunction, b.irFunction.Blocks); supported && unwind.panic != nil && unwind.panic.Operation == IROpPanic && len(unwind.panic.Args) == 1 {
			if unwind.panic.Args[0] == instructionIR.ID {
				return nil
			}
		}
		if isRangeFuncProtocolPanicArgumentIR(b.irFunction.Value(instructionIR.ID), b.analysis.FunctionParameterIR) {
			return nil
		}
		if !supportedStaticInterfaceValueIR(b.irFunction, instructionIR) &&
			!lowerInterfaceValueHasResolvedCallTargetsIR(b.irFunction, instructionIR) {
			return FormatError("interface value has no statically supported use")
		}
		_ = b.loadIR(concrete.ID, asm.R0)
		b.normalize(asm.R0, concrete.Type)
		_ = b.storeIR(instructionIR.ID, asm.R0)
		return nil
	case IROpTypeAssert:
		return b.lowerStaticTypeAssertIR(instructionIR)
	case IROpBinOp:
		if isComplex(instructionIR.Type) {
			return b.lowerComplexBinary(instructionIR)
		}
		if instructionIR.Token == token.QUO || instructionIR.Token == token.REM {
			return b.lowerDivision(instructionIR)
		}
		return b.lowerBinOpIR(instructionIR)
	case IROpConvert:
		if len(instructionIR.Args) != 1 {
			return FormatError("conversion has invalid IR operands")
		}
		converted := b.irFunction.Value(instructionIR.Args[0])
		if converted == nil {
			return FormatError("conversion source is missing from module IR")
		}
		if isComplex(converted.Type) || isComplex(instructionIR.Type) {
			return b.lowerComplexConvert(instructionIR, instructionIR.Args[0])
		}
		if isStringType(converted.Type) || isStringType(instructionIR.Type) {
			return b.lowerStringConvert(instructionIR)
		}
		return b.lowerConvert(instructionIR)
	case IROpChangeType:
		if len(instructionIR.Args) != 1 {
			return FormatError("type change has invalid IR operands")
		}
		converted := b.irFunction.Value(instructionIR.Args[0])
		if converted == nil {
			return FormatError("type change source is missing from module IR")
		}
		if isComplex(converted.Type) || isComplex(instructionIR.Type) {
			return b.lowerComplexConvert(instructionIR, instructionIR.Args[0])
		}
		return b.lowerConvert(instructionIR)
	case IROpCall:
		return b.lowerCall(instructionIR)
	case IROpSelect:
		if b.goMaps != nil && persistentHandlesIR(b.goMaps.persistent, instructionIR) {
			return b.lowerResourceInstructionIR(instructionIR)
		}
		return b.lowerChannelSelect(instructionIR)
	case IROpExtract:
		if len(instructionIR.Args) != 1 {
			return FormatError("tuple extraction has no IR tuple operand")
		}
		tupleValue := b.irFunction.Value(instructionIR.Args[0])
		if tupleValue == nil || tupleValue.Def == nil {
			return FormatError("tuple extraction source is missing from module IR")
		}
		tupleIR := tupleValue.Def
		switch tupleIR.Operation {
		case IROpSelect:
			if b.goMaps != nil && persistentHandlesIR(b.goMaps.persistent, tupleIR) {
				return nil
			}
			if b.channels != nil {
				if _, supported := b.channels.SelectsIR[tupleIR]; supported {
					return nil
				}
			}
		case IROpTypeAssert:
			if _, supported := planStaticTypeAssertIR(tupleIR); supported || recoverTypeAssertAlwaysFailsIR(tupleIR, b.recoveryFunctionsIR()) {
				return nil
			}
		case IROpCall:
			if b.globals != nil {
				if _, info, isFoldedOnceVal := mir.FoldedOnceValueCallForInst(b.irFunction, tupleIR, b.globals); isFoldedOnceVal {
					if instructionIR.FieldIdx < 0 || instructionIR.FieldIdx >= len(info.Results) {
						return FormatError("folded sync.OnceValues extract index %d out of range", instructionIR.FieldIdx)
					}
					return b.lowerFoldedOnceValueResultIR(instructionIR, info.Results[instructionIR.FieldIdx])
				}
			}
			if ptrOff, errOff, hasPtr := b.tupleSlotsForIR(tupleIR); hasPtr {
				if instructionIR.FieldIdx == 0 {
					if isStringType(instructionIR.Type) {
						lengthOffset, exists := b.stringLengthSlotsIR[instructionIR.ID]
						if !exists {
							return FormatError("CutPrefix/CutSuffix string result has no length descriptor")
						}
						b.emit(asm.LoadMem(asm.R0, asm.R10, ptrOff, asm.DWord))
						_ = b.storeIR(instructionIR.ID, asm.R0)
						b.emit(asm.LoadMem(asm.R0, asm.R10, ptrOff+8, asm.DWord), asm.StoreMem(asm.R10, lengthOffset, asm.R0, asm.DWord))
						return nil
					}
					if isByteSliceType(instructionIR.Type) {
						lengthOffset, hasLength := b.sliceLengthSlotsIR[instructionIR.ID]
						capacityOffset, hasCapacity := b.sliceCapacitySlotsIR[instructionIR.ID]
						if !hasLength || !hasCapacity {
							return FormatError("bytes.CutPrefix/CutSuffix result has no slice descriptor")
						}
						b.emit(
							asm.LoadMem(asm.R0, asm.R10, ptrOff, asm.DWord),
						)
						_ = b.storeIR(instructionIR.ID, asm.R0)
						b.emit(
							asm.LoadMem(asm.R0, asm.R10, ptrOff+8, asm.DWord),
							asm.StoreMem(asm.R10, lengthOffset, asm.R0, asm.DWord),
							asm.LoadMem(asm.R0, asm.R10, ptrOff+16, asm.DWord),
							asm.StoreMem(asm.R10, capacityOffset, asm.R0, asm.DWord),
						)
						return nil
					}
					if isAggregateType(instructionIR.Type) {
						b.emit(asm.Mov.Reg(asm.R1, asm.R10), asm.Add.Imm(asm.R1, int32(ptrOff)))
						_ = b.loadIR(instructionIR.ID, asm.R2)
						return b.copyMemory(instructionIR.Type, asm.R1, asm.R2)
					}
					size := asm.DWord
					if isScalar(instructionIR.Type) {
						size = b.scalarSize(instructionIR.Type)
					}
					b.emit(asm.LoadMem(asm.R0, asm.R10, ptrOff, size))
					if isScalar(instructionIR.Type) {
						b.normalize(asm.R0, instructionIR.Type)
					}
					_ = b.storeIR(instructionIR.ID, asm.R0)
					return nil
				}
				if instructionIR.FieldIdx == 1 {
					b.emit(asm.LoadMem(asm.R0, asm.R10, errOff, asm.DWord))
					_ = b.storeIR(instructionIR.ID, asm.R0)
					return nil
				}
			}
			return b.lowerSubprogramResultExtractIR(instructionIR, tupleIR)
		case IROpLookup:
			if tupleIR.CommaOk {
				return nil
			}
		case IROpUnOp:
			if tupleIR.Token == token.ARROW && b.channels != nil &&
				(b.channels.ReadyReceivesIR[tupleIR].Ok || b.channels.ClosedReceivesIR[tupleIR].Ok) {
				return nil
			}
		case IROpNext:
			_, mapIterator := b.goMaps.instanceForIR(tupleIR)
			if tupleIR.IsString || mapIterator {
				return nil
			}
		}
		return FormatError("tuple extraction is supported only for a validated nonblocking select or an indirect subprogram result")
	case IROpGo:
		return b.lowerAsyncCall(instructionIR)
	case IROpRange:
		if len(instructionIR.Args) != 1 {
			return FormatError("range instruction has no IR source")
		}
		source := b.irFunction.Value(instructionIR.Args[0])
		if source == nil {
			return FormatError("range source is missing from module IR")
		}
		if isStringType(source.Type) {
			return b.lowerStringRange(instructionIR)
		}
		if _, isMap := types.Unalias(source.Type).Underlying().(*types.Map); isMap {
			offset, planned := b.goMapIteratorsIR[instructionIR]
			if !planned {
				return FormatError("Go map range has no iterator state")
			}
			return b.lowerGoMapRangeIR(instructionIR, offset)
		}
		return FormatError("range over non-string values is not supported")
	case IROpNext:
		if instructionIR.IsString {
			return b.lowerStringNext(instructionIR)
		}
		if _, planned := b.goMaps.instanceForIR(instructionIR); planned {
			if instructionIR.Block == nil || instructionIR.Block.Function == nil || len(instructionIR.Args) != 1 {
				return FormatError("Go map iterator has invalid IR operands")
			}
			rangeValueIR := instructionIR.Block.Function.Value(instructionIR.Args[0])
			if rangeValueIR == nil || rangeValueIR.Def == nil || rangeValueIR.Def.Operation != IROpRange {
				return FormatError("Go map iterator does not originate from a range expression")
			}
			rangeIR := rangeValueIR.Def
			state, hasState := b.goMapIteratorsIR[rangeIR]
			if !hasState {
				return FormatError("Go map iterator has no state slot")
			}
			scratch, needsScratch := b.goMapNextScratchIR[instructionIR]
			return b.lowerGoMapNextIR(instructionIR, state, scratch, needsScratch)
		}
		return FormatError("range over maps is not supported")
	case IROpDefer:
		deferredIR := instructionIR
		if storage, ok := b.deferLoopStorage[deferredIR]; ok {
			return b.lowerRepeatedDeferRegistration(deferredIR, storage)
		}
		offset, ok := b.deferFlags[deferredIR]
		if !ok {
			return FormatError("deferred call has no execution flag")
		}
		if recvOff, hasRecv := b.deferReceiverSlots[deferredIR]; hasRecv && deferredIR.Call != nil && len(deferredIR.Call.Args) == 1 {
			if err := b.loadIR(deferredIR.Call.Args[0], asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R10, recvOff, asm.R0, asm.DWord))
		}
		b.emit(asm.StoreImm(asm.R10, offset, 1, asm.Byte))
		return nil
	case IROpRunDefers:
		b.emitDestroyActiveItersForBlock(blockIR)
		return b.lowerDefers()
	case IROpPanic:
		b.emitDestroyActiveItersForBlock(blockIR)
		if !rangeFuncProtocolPanicProvenIR(instructionIR, b.analysis.FunctionParameterIR) &&
			!panicIsStaticallyUnreachableIR(b.irFunction, instructionIR, b.analysis) &&
			!isSentinelErrorPanicIR(b.irFunction, instructionIR, b.packagePath) {
			unwind, supported := planExplicitPanicRecoveryIR(b.irFunction, b.irFunction.Blocks)
			if !supported || unwind.panic != instructionIR {
				return FormatError("panic lowering requires a verified rangefunc guard or bounded explicit-recovery plan")
			}
			return b.lowerRecoveredPanic(unwind)
		}
		resultRegister := currentBPF.Entry.ResultRegister
		if !b.entry {
			resultRegister = currentBPF.Subprogram.ResultRegister
		}
		// The accepted iterator proof makes this protocol-violation path
		// unreachable. Return the hook's abort value if verifier-visible state
		// nevertheless violates that proof at runtime.
		b.emit(asm.Mov.Imm(resultRegister, 0), asm.Return())
		return nil
	case IROpPhi:
		return nil
	case IROpIf:
		return b.lowerBranchIR(blockIR, instructionIR)
	case IROpJump:
		return b.lowerJumpIR(blockIR, instructionIR)
	case IROpReturn:
		b.emitDestroyActiveItersForBlock(blockIR)
		if len(instructionIR.Args) == 0 && b.entry && (b.contract.Observes || b.contract.ABIPlan != nil && b.contract.ABIPlan.Result.VoidObserver) {
			b.emit(asm.Mov.Imm(currentBPF.Entry.ResultRegister, 0))
			b.emit(asm.Return())
			return nil
		}
		if len(instructionIR.Args) == 0 && !b.entry {
			b.emit(asm.Mov.Imm(currentBPF.Subprogram.ResultRegister, 0))
			b.emit(asm.Return())
			return nil
		}
		if b.entry && len(instructionIR.Args) != 1 {
			return FormatError("entry must return one value")
		}
		returnIR := instructionIR
		if !b.entry && b.functionABI.Kind == FrameABI {
			if err := b.lowerFrameResults(returnIR.Args); err != nil {
				return err
			}
			b.emit(asm.Mov.Imm(currentBPF.Subprogram.ResultRegister, 0), asm.Return())
			return nil
		}
		if !b.entry && b.hasIndirectResult {
			if err := b.lowerIndirectResultsIR(returnIR.Args); err != nil {
				return err
			}
			b.emit(asm.Mov.Imm(currentBPF.Subprogram.ResultRegister, 0), asm.Return())
			return nil
		}
		if len(instructionIR.Args) != 1 {
			return FormatError("subprogram return does not match its supported ABI")
		}
		result := b.irFunction.Value(instructionIR.Args[0])
		if result == nil {
			return FormatError("return value is missing from module IR")
		}
		if isAggregateType(result.Type) {
			if b.entry || !b.hasIndirectResult {
				return FormatError("aggregate return has no caller-provided result storage")
			}
			b.emit(asm.LoadMem(asm.R2, asm.R10, b.resultPointer, asm.DWord))
			if result.IsNil() {
				if err := b.zeroMemoryAt(asm.R2, 0, int(b.sizes.Sizeof(result.Type)), int(b.sizes.Alignof(result.Type))); err != nil {
					return err
				}
			} else {
				_ = b.loadIR(result.ID, asm.R1)
				if err := b.copyMemory(result.Type, asm.R1, asm.R2); err != nil {
					return err
				}
			}
			b.emit(asm.Mov.Imm(currentBPF.Subprogram.ResultRegister, 0))
			b.emit(asm.Return())
			return nil
		}
		resultRegister := currentBPF.Entry.ResultRegister
		if !b.entry {
			resultRegister = currentBPF.Subprogram.ResultRegister
		}
		_ = b.loadIR(result.ID, resultRegister)
		if b.entry && b.contract.ReturnsErrno {
			// The low word contains errno or zero. Drop the interface tag before negation.
			if b.contract.Kind == ebpf.LSM {
				// Mask to MAX_ERRNO (4095) and subtract from zero rather than using
				// BPF_NEG so Linux 6.12 verifiers retain [-4095, 0] bounds on dynamic
				// errnos such as syscall.Errno(-previous).
				b.emit(
					asm.Mov.Reg(asm.R1, resultRegister),
					asm.And.Imm(asm.R1, 0xfff),
					asm.Mov.Imm(resultRegister, 0),
					asm.Sub.Reg(resultRegister, asm.R1),
				)
			} else {
				b.emit(asm.Mov.Reg32(resultRegister, resultRegister), asm.Neg.Imm(resultRegister, 0))
			}
		} else if b.entry && b.contract.Returns == returnFlowDissector {
			// FlowDissector returns bool: true -> 0 (BPF_OK), false -> 2 (BPF_DROP).
			b.normalize(resultRegister, types.Typ[types.Bool])
			b.emit(asm.Xor.Imm(resultRegister, 1), asm.LSh.Imm(resultRegister, 1))
		} else if b.entry && isRURAQType(result.Type, b.packagePath, "Verdict") {
			if !b.abiVerdictValues[result.ID] {
				b.emitVerdictABITranslation(resultRegister, result)
			}
		} else if b.entry && (b.contract.Returns == returnSocketFilter || b.contract.Returns == returnStreamParser) {
			b.normalize(resultRegister, types.Typ[types.Int32])
		} else {
			b.normalize(resultRegister, result.Type)
		}
		if b.entry && b.cgroupFlagSlot != 0 {
			done := b.newLabel("cgroup_flag_done")
			b.emit(
				asm.LoadMem(asm.R1, asm.R10, b.cgroupFlagSlot, asm.Word),
				asm.JEq.Imm(asm.R1, 0, done),
				asm.Or.Imm(resultRegister, 2),
			)
			b.mark(done)
		}
		if b.entry && b.asyncFailureFlag {
			success := b.newLabel("async_admitted")
			failureAction := int32(2)
			if b.contract.Kind == ebpf.XDP {
				failureAction = 1
			}
			b.emit(asm.Mov.Reg(asm.R6, resultRegister), asm.LoadMem(asm.R0, asm.R10, b.asyncFailureOffset, asm.Word), asm.JEq.Imm(asm.R0, 0, success), asm.Mov.Imm(resultRegister, failureAction), asm.Return())
			b.mark(success)
			b.emit(asm.Mov.Reg(resultRegister, asm.R6), asm.Return())
			return nil
		}
		b.emit(asm.Return())
		return nil
	default:
		return FormatError("IR operation %d is not supported", instructionIR.Operation)
	}
}

func (b *backend) emitVerdictABITranslation(reg asm.Register, result *ValueIR) {
	abiMap := b.contract.VerdictABIMap
	if len(abiMap) == 0 {
		b.normalize(reg, types.Typ[types.Uint8])
		return
	}
	if result != nil && result.Kind == ValConst && result.Const != nil {
		if v, ok := constant.Int64Val(result.Const); ok {
			if abiVal, exists := abiMap[v]; exists {
				b.emit(asm.Mov.Imm(reg, abiVal))
				return
			}
		}
	}
	identity := true
	for goVal, abiVal := range abiMap {
		if int64(abiVal) != goVal {
			identity = false
			break
		}
	}
	if identity {
		b.normalize(reg, types.Typ[types.Uint8])
		return
	}
	keys := make([]int64, 0, len(abiMap))
	for k := range abiMap {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool { return keys[i] < keys[j] })
	done := b.newLabel("verdict_done")
	b.emit(asm.And.Imm32(reg, 0xff))
	for i, k := range keys {
		if i == len(keys)-1 {
			b.emit(asm.Mov.Imm(reg, abiMap[k]))
			break
		}
		next := b.newLabel("verdict_next")
		b.emit(
			asm.JNE.Imm(reg, int32(k), next),
			asm.Mov.Imm(reg, abiMap[k]),
			asm.Ja.Label(done),
		)
		b.mark(next)
	}
	b.mark(done)
}

func hasControlFlowCycleIR(blocks []*BlockIR) bool {
	type frame struct {
		block *BlockIR
		next  int
	}

	if len(blocks) == 0 || blocks[0] == nil {
		return false
	}
	reachable := make(map[*BlockIR]bool, len(blocks))
	work := []*BlockIR{blocks[0]}
	for len(work) != 0 {
		block := work[len(work)-1]
		work = work[:len(work)-1]
		if block == nil || reachable[block] {
			continue
		}
		reachable[block] = true
		work = append(work, block.Successors...)
	}

	state := make(map[*BlockIR]uint8, len(blocks))
	for _, root := range blocks {
		if root == nil || root.Function == nil || !reachable[root] {
			continue
		}
		if state[root] != 0 {
			continue
		}
		state[root] = 1
		stack := []frame{{block: root}}
		for len(stack) != 0 {
			current := &stack[len(stack)-1]
			if current.next == len(current.block.Successors) {
				state[current.block] = 2
				stack = stack[:len(stack)-1]
				continue
			}
			successor := current.block.Successors[current.next]
			current.next++
			if successor == nil || !feasibleEdgeIR(current.block.Function, current.block, successor) {
				continue
			}
			switch state[successor] {
			case 1:
				return true
			case 0:
				state[successor] = 1
				stack = append(stack, frame{block: successor})
			}
		}
	}
	return false
}

func sliceFeedsOnlyCopyIR(slice *InstructionIR) bool {
	if slice == nil || slice.Operation != IROpSlice || slice.Block == nil || slice.Block.Function == nil {
		return false
	}
	function := slice.Block.Function
	visiting := make(map[ValueID]bool)
	memo := make(map[ValueID]bool)
	var visit func(ValueID) (consumed, valid bool)
	visit = func(id ValueID) (bool, bool) {
		if result, ok := memo[id]; ok {
			return result, true
		}
		if visiting[id] {
			return false, false
		}
		value := function.Value(id)
		if value == nil || len(value.Users) == 0 {
			return false, false
		}
		visiting[id] = true
		consumed := false
		for _, user := range value.Users {
			if user == nil {
				delete(visiting, id)
				return false, false
			}
			switch user.Operation {
			case IROpSlice:
				if len(user.Args) == 0 || user.Args[0] != id {
					delete(visiting, id)
					return false, false
				}
				childConsumed, childValid := visit(user.ID)
				if !childConsumed || !childValid {
					delete(visiting, id)
					return false, false
				}
				consumed = true
			case IROpCall:
				if user.Call == nil || user.Call.Builtin != "copy" || len(user.Call.Args) != 2 ||
					user.Call.Args[0] != id && user.Call.Args[1] != id {
					delete(visiting, id)
					return false, false
				}
				consumed = true
			default:
				delete(visiting, id)
				return false, false
			}
		}
		delete(visiting, id)
		memo[id] = consumed
		return consumed, true
	}
	consumed, valid := visit(slice.ID)
	return consumed && valid
}

func (b *backend) resolveSymbolAliases() error {
	symbols, err := b.code.SymbolOffsets()
	if err != nil {
		return WrapError("ruraq: generated duplicate labels", err)
	}
	for index, instruction := range b.code {
		reference := instruction.Reference()
		if reference == "" || instruction.IsLoadFromMap() || instruction.Src == asm.PseudoMapValue || instruction.IsKfuncCall() ||
			(instruction.IsFunctionReference() && instruction.Src == asm.PseudoFunc) {
			continue
		}
		if target, ok := b.symbolAliases[reference]; ok {
			reference = target
			b.code[index] = instruction.WithReference(reference)
		}
		if instruction.OpCode.JumpOp() != asm.Call {
			if _, ok := symbols[reference]; !ok {
				return FormatError("ruraq: generated branch references missing label %q", reference)
			}
		}
	}
	return nil
}

func (b *backend) resolveCoreRelocationSymbols() error {
	symbols, err := b.code.SymbolOffsets()
	if err != nil {
		return WrapError("ruraq: resolve CO-RE labels", err)
	}
	for index := range b.coreRelocations {
		relocation := &b.coreRelocations[index]
		if alias, ok := b.symbolAliases[relocation.Symbol]; ok {
			relocation.Symbol = alias
		}
		if _, ok := symbols[relocation.Symbol]; !ok {
			return FormatError("ruraq: CO-RE relocation label %q has no emitted instruction", relocation.Symbol)
		}
	}
	return nil
}

func (b *backend) edgeTargetIR(from, to *BlockIR) string {
	if from == nil || to == nil || from.Function != to.Function {
		return ""
	}
	if label := b.edgeLabelIR(from, to); label != "" {
		return label
	}
	return b.labelsIR[to]
}

func (b *backend) edgeLabelIR(from, to *BlockIR) string {
	if from == nil || to == nil || from.Function != to.Function {
		return ""
	}
	needsCopy := len(b.exitedIterScopes(from, to)) > 0 || len(b.enteredIterScopes(from, to)) > 0
	if !needsCopy {
		skipPhiID := NoValue
		if scope, isIterHeader := b.iterNumScopes[to]; isIterHeader {
			skipPhiID = scope.loop.IndexValue
		}
		for _, instruction := range to.Instructions {
			if instruction.Operation != IROpPhi {
				break
			}
			if skipPhiID != NoValue && instruction.ID == skipPhiID {
				continue
			}
			for _, edge := range instruction.PhiEdges {
				if edge.Pred == from {
					needsCopy = true
					break
				}
			}
			if needsCopy {
				break
			}
		}
	}
	if !needsCopy {
		return ""
	}
	key := fmt.Sprintf("%d:%d", from.Index, to.Index)
	if label, ok := b.edgeLabels[key]; ok {
		return label
	}
	label := b.newLabel("edge")
	b.edgeLabels[key] = label
	return label
}

func (b *backend) emittedEdgeLabelIR(from, to *BlockIR) string {
	if from == nil || to == nil || from.Function != to.Function {
		return ""
	}
	return b.edgeLabels[fmt.Sprintf("%d:%d", from.Index, to.Index)]
}

type scalarRepresentation struct {
	width  int
	signed bool
}

func (b *backend) lowerBinOpIR(operation *InstructionIR) error {
	if operation == nil || operation.Operation != IROpBinOp || len(operation.Args) != 2 {
		return FormatError("binary operation is missing from module IR")
	}
	left, right := b.irFunction.Value(operation.Args[0]), b.irFunction.Value(operation.Args[1])
	if left == nil || right == nil {
		return FormatError("binary operation has a missing IR operand")
	}
	if isComplex(left.Type) || isComplex(right.Type) || isComplex(operation.Type) {
		return b.lowerComplexBinary(operation)
	}
	if isStringType(left.Type) && isStringType(right.Type) {
		if operation.Token == token.ADD {
			return b.lowerStringConcat(operation)
		}
		if isComparison(operation.Token) {
			return b.lowerStringCompare(operation)
		}
	}
	if isFloat(left.Type) || isFloat(right.Type) || isFloat(operation.Type) {
		if !isFloat(left.Type) || !isFloat(right.Type) ||
			!types.Identical(types.Unalias(left.Type), types.Unalias(right.Type)) {
			return FormatError("runtime floating-point operation requires operands with one identical float type")
		}
		if isComparison(operation.Token) {
			if !isBool(operation.Type) {
				return FormatError("runtime floating-point comparison must produce bool")
			}
			return b.lowerFloatComparison(operation)
		}
		return b.lowerSoftFloatBinary(operation)
	}
	if result, proven := recoverNilComparisonIR(operation, b.recoveryFunctionsIR()); proven {
		if result {
			b.emit(asm.Mov.Imm(asm.R0, 1))
		} else {
			b.emit(asm.Mov.Imm(asm.R0, 0))
		}
		return b.storeIR(operation.ID, asm.R0)
	}
	if programArrayNonNilGuardIR(operation, b.packagePath) {
		b.emit(asm.Mov.Imm(asm.R0, 1))
		return b.storeIR(operation.ID, asm.R0)
	}
	if operation.Token == token.EQL || operation.Token == token.NEQ {
		if isBool(operation.Type) && isComparableFixedArray(left.Type) &&
			types.Identical(types.Unalias(left.Type), types.Unalias(right.Type)) {
			return b.lowerFixedArrayCompareIR(operation, left, right)
		}
		if isSliceType(left.Type) && right.IsNil() || isSliceType(right.Type) && left.IsNil() {
			return b.lowerSliceNilComparisonIR(operation, left, right)
		}
		if isMapType(left.Type) && isNilableValueIR(b.irFunction, right.ID) ||
			isMapType(right.Type) && isNilableValueIR(b.irFunction, left.ID) ||
			isPointerType(left.Type) && right.IsNil() || isPointerType(right.Type) && left.IsNil() {
			return b.lowerMapPointerComparisonIR(operation, left, right)
		}
		if isPointerType(left.Type) && isPointerType(right.Type) {
			return b.lowerLocalPointerEqualityIR(operation, left, right)
		}
	}
	if (isErrorType(left.Type) && isErrorType(right.Type) ||
		isUniqueHandleWordType(left.Type) && isUniqueHandleWordType(right.Type)) &&
		(operation.Token == token.EQL || operation.Token == token.NEQ) {
		_ = b.loadIR(left.ID, asm.R0)
		_ = b.loadIR(right.ID, asm.R1)
		trueLabel := b.valueLabelIR(operation.ID, "err_true")
		doneLabel := b.valueLabelIR(operation.ID, "err_done")
		if operation.Token == token.EQL {
			b.emit(asm.JEq.Reg(asm.R0, asm.R1, trueLabel))
		} else {
			b.emit(asm.JNE.Reg(asm.R0, asm.R1, trueLabel))
		}
		b.emit(asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(doneLabel))
		b.mark(trueLabel)
		b.emit(asm.Mov.Imm(asm.R0, 1))
		b.mark(doneLabel)
		return b.storeIR(operation.ID, asm.R0)
	}
	if operation.Token == token.OR {
		if swapRoot, swapWidth, matched := matchByteSwapIR(b.irFunction, operation); matched && b.swapRootUnclobberedIR(swapRoot.ID, operation) {
			if err := b.loadIR(swapRoot.ID, asm.R0); err != nil {
				return err
			}
			b.normalize(asm.R0, swapRoot.Type)
			order := asm.BE
			if currentBPF.ByteOrder == binary.BigEndian {
				order = asm.LE
			}
			b.emit(asm.HostTo(order, asm.R0, asmSize(swapWidth/8)))
			b.normalize(asm.R0, operation.Type)
			return b.storeIR(operation.ID, asm.R0)
		}
	}
	if operation.Token == token.SHL || operation.Token == token.SHR {
		if !isScalar(left.Type) || !(isShiftCountType(right.Type) || right.IsConst()) || !isScalar(operation.Type) {
			return FormatError("operation %s requires supported scalar values", operation.Token)
		}
		return b.lowerShiftIR(operation, left, right)
	}
	if !isScalar(left.Type) || !isScalar(right.Type) || !isScalar(operation.Type) {
		return FormatError("operation %s requires supported scalar values", operation.Token)
	}
	_ = b.loadIR(left.ID, asm.R0)
	_ = b.loadIR(right.ID, asm.R1)
	width := scalarWidth(left.Type)
	if isComparison(operation.Token) {
		b.normalize(asm.R0, left.Type)
		b.normalize(asm.R1, right.Type)
		jump, ok := comparisonJump(operation.Token, isSigned(left.Type))
		if !ok {
			return FormatError("comparison %s is not supported", operation.Token)
		}
		trueLabel := b.valueLabelIR(operation.ID, "true")
		doneLabel := b.valueLabelIR(operation.ID, "done")
		if width <= 32 {
			b.emit(jump.Reg32(asm.R0, asm.R1, trueLabel))
		} else {
			b.emit(jump.Reg(asm.R0, asm.R1, trueLabel))
		}
		b.emit(asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(doneLabel))
		b.mark(trueLabel)
		b.emit(asm.Mov.Imm(asm.R0, 1))
		b.mark(doneLabel)
		return b.storeIR(operation.ID, asm.R0)
	}
	var op asm.ALUOp
	switch operation.Token {
	case token.ADD:
		op = asm.Add
	case token.SUB:
		op = asm.Sub
	case token.MUL:
		op = asm.Mul
	case token.AND:
		op = asm.And
	case token.OR:
		op = asm.Or
	case token.XOR:
		op = asm.Xor
	case token.AND_NOT:
		if width <= 32 {
			b.emit(asm.Xor.Imm32(asm.R1, -1), asm.And.Reg32(asm.R0, asm.R1))
		} else {
			b.emit(asm.Xor.Imm(asm.R1, -1), asm.And.Reg(asm.R0, asm.R1))
		}
		b.normalize(asm.R0, operation.Type)
		return b.storeIR(operation.ID, asm.R0)
	default:
		return FormatError("operation %s is not supported", operation.Token)
	}
	if width <= 32 {
		b.emit(op.Reg32(asm.R0, asm.R1))
	} else {
		b.emit(op.Reg(asm.R0, asm.R1))
	}
	b.normalize(asm.R0, operation.Type)
	return b.storeIR(operation.ID, asm.R0)
}

func (b *backend) lowerSliceNilComparisonIR(operation *InstructionIR, left, right *ValueIR) error {
	slice := left
	if left.IsNil() {
		slice = right
	}
	if slice == nil || !isSliceType(slice.Type) {
		return FormatError("slice nil comparison has no slice operand")
	}
	_ = b.loadIR(slice.ID, asm.R0)
	trueLabel := b.valueLabelIR(operation.ID, "true")
	doneLabel := b.valueLabelIR(operation.ID, "done")
	jump := asm.JEq
	if operation.Token == token.NEQ {
		jump = asm.JNE
	}
	b.emit(jump.Imm(asm.R0, 0, trueLabel), asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(doneLabel))
	b.mark(trueLabel)
	b.emit(asm.Mov.Imm(asm.R0, 1))
	b.mark(doneLabel)
	return b.storeIR(operation.ID, asm.R0)
}

func (b *backend) lowerFixedArrayCompareIR(operation *InstructionIR, left, right *ValueIR) error {
	size := int(b.sizes.Sizeof(left.Type))
	equalResult, unequalResult := int32(1), int32(0)
	if operation.Token == token.NEQ {
		equalResult, unequalResult = 0, 1
	}
	xZero, yZero := left.IsNil(), right.IsNil()
	if size == 0 || xZero && yZero {
		b.emit(asm.Mov.Imm(asm.R0, equalResult))
		return b.storeIR(operation.ID, asm.R0)
	}
	unequal := b.valueLabelIR(operation.ID, "arr_cmp_neq")
	done := b.valueLabelIR(operation.ID, "arr_cmp_done")
	if !xZero {
		_ = b.loadIR(left.ID, asm.R1)
	}
	if !yZero {
		_ = b.loadIR(right.ID, asm.R2)
	}
	for off := 0; off < size; {
		rem := size - off
		var chunkSize asm.Size
		var step int
		switch {
		case rem >= 8:
			chunkSize, step = asm.DWord, 8
		case rem >= 4:
			chunkSize, step = asm.Word, 4
		case rem >= 2:
			chunkSize, step = asm.Half, 2
		default:
			chunkSize, step = asm.Byte, 1
		}
		switch {
		case xZero:
			b.emit(asm.LoadMem(asm.R4, asm.R2, int16(off), chunkSize), asm.JNE.Imm(asm.R4, 0, unequal))
		case yZero:
			b.emit(asm.LoadMem(asm.R3, asm.R1, int16(off), chunkSize), asm.JNE.Imm(asm.R3, 0, unequal))
		default:
			b.emit(asm.LoadMem(asm.R3, asm.R1, int16(off), chunkSize), asm.LoadMem(asm.R4, asm.R2, int16(off), chunkSize), asm.JNE.Reg(asm.R3, asm.R4, unequal))
		}
		off += step
	}
	b.emit(asm.Mov.Imm(asm.R0, equalResult), asm.Ja.Label(done))
	b.mark(unequal)
	b.emit(asm.Mov.Imm(asm.R0, unequalResult))
	b.mark(done)
	return b.storeIR(operation.ID, asm.R0)
}

func (b *backend) lowerMapPointerComparisonIR(operation *InstructionIR, left, right *ValueIR) error {
	if isFusedNilComparisonIR(operation, operation.Block) {
		return nil
	}
	pointer := left
	if left.IsNil() {
		pointer = right
	}
	if pointer == nil {
		return FormatError("pointer comparison has no non-nilable operand")
	}
	_ = b.loadIR(pointer.ID, asm.R0)
	trueLabel := b.valueLabelIR(operation.ID, "true")
	doneLabel := b.valueLabelIR(operation.ID, "done")
	jump := asm.JEq
	if operation.Token == token.NEQ {
		jump = asm.JNE
	}
	b.emit(jump.Imm(asm.R0, 0, trueLabel), asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(doneLabel))
	b.mark(trueLabel)
	b.emit(asm.Mov.Imm(asm.R0, 1))
	b.mark(doneLabel)
	return b.storeIR(operation.ID, asm.R0)
}

func (b *backend) lowerLocalPointerEqualityIR(operation *InstructionIR, left, right *ValueIR) error {
	if b.analysis != nil {
		lp, lOK := b.analysis.PointerAtIR(left, operation)
		rp, rOK := b.analysis.PointerAtIR(right, operation)
		if lOK && rOK && lp.Kind == rp.Kind &&
			lp.Offset.Min != nil && lp.Offset.Max != nil && lp.Offset.Min.Cmp(lp.Offset.Max) == 0 &&
			rp.Offset.Min != nil && rp.Offset.Max != nil && rp.Offset.Min.Cmp(rp.Offset.Max) == 0 &&
			lp.Offset.Min.Cmp(rp.Offset.Min) == 0 {
			sameBase := (lp.Kind == pointerStack && lp.Allocation != NoValue && lp.Allocation == rp.Allocation) ||
				(lp.Kind == pointerGlobalData && lp.Global != nil && lp.Global == rp.Global)
			if sameBase {
				res := int32(0)
				if operation.Token == token.EQL {
					res = 1
				}
				b.emit(asm.Mov.Imm(asm.R0, res))
				return b.storeIR(operation.ID, asm.R0)
			}
		}
	}
	if err := b.loadIR(left.ID, asm.R0); err != nil {
		return err
	}
	if err := b.loadIR(right.ID, asm.R1); err != nil {
		return err
	}
	trueLabel := b.valueLabelIR(operation.ID, "ptr_eq_true")
	doneLabel := b.valueLabelIR(operation.ID, "ptr_eq_done")
	if operation.Token == token.EQL {
		b.emit(asm.JEq.Reg(asm.R0, asm.R1, trueLabel))
	} else {
		b.emit(asm.JNE.Reg(asm.R0, asm.R1, trueLabel))
	}
	b.emit(asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(doneLabel))
	b.mark(trueLabel)
	b.emit(asm.Mov.Imm(asm.R0, 1))
	b.mark(doneLabel)
	return b.storeIR(operation.ID, asm.R0)
}

func (b *backend) lowerShiftIR(operation *InstructionIR, left, right *ValueIR) error {
	width := scalarWidth(left.Type)
	if count, constant := constantInt64ValueIR(right); constant {
		if count < 0 {
			return FormatError("negative shift counts are not supported")
		}
		_ = b.loadIR(left.ID, asm.R0)
		if count >= int64(width) {
			if operation.Token == token.SHR && isSigned(left.Type) {
				negative := b.valueLabelIR(operation.ID, "negative")
				done := b.valueLabelIR(operation.ID, "done")
				b.emit(asm.JSLT.Imm(asm.R0, 0, negative), asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(done))
				b.mark(negative)
				b.emit(asm.LoadImm(asm.R0, -1, asm.DWord))
				b.mark(done)
			} else {
				b.emit(asm.Mov.Imm(asm.R0, 0))
			}
			return b.storeIR(operation.ID, asm.R0)
		}
		b.emit(shiftALUOp(operation.Token, isSigned(left.Type)).Imm(asm.R0, int32(count)))
		return b.storeIR(operation.ID, asm.R0)
	}
	if isSigned(right.Type) {
		return FormatError("runtime shift counts must be unsigned")
	}
	large := b.valueLabelIR(operation.ID, "large")
	done := b.valueLabelIR(operation.ID, "done")
	_ = b.loadIR(left.ID, asm.R0)
	_ = b.loadIR(right.ID, asm.R1)
	b.emit(asm.JGE.Imm(asm.R1, int32(width), large))
	b.emit(shiftALUOp(operation.Token, isSigned(left.Type)).Reg(asm.R0, asm.R1))
	b.normalize(asm.R0, operation.Type)
	b.emit(asm.Ja.Label(done))
	b.mark(large)
	if operation.Token == token.SHR && isSigned(left.Type) {
		negative := b.valueLabelIR(operation.ID, "large_negative")
		b.emit(asm.JSLT.Imm(asm.R0, 0, negative), asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(done))
		b.mark(negative)
		b.emit(asm.LoadImm(asm.R0, -1, asm.DWord))
	} else {
		b.emit(asm.Mov.Imm(asm.R0, 0))
	}
	b.mark(done)
	return b.storeIR(operation.ID, asm.R0)
}

func isComparableFixedArray(typ types.Type) bool {
	if typ == nil {
		return false
	}
	arr, ok := types.Unalias(typ).Underlying().(*types.Array)
	if !ok || arr.Len() < 0 {
		return false
	}
	return isInteger(arr.Elem()) || isBool(arr.Elem())
}

func isSliceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, ok := types.Unalias(typ).Underlying().(*types.Slice)
	return ok
}

func isMapType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, ok := types.Unalias(typ).Underlying().(*types.Map)
	return ok
}

func (b *backend) lowerUnaryOp(operationIR *InstructionIR) error {
	if operationIR == nil || operationIR.Operation != IROpUnOp || len(operationIR.Args) != 1 {
		return FormatError("unary operation is missing from module IR")
	}
	if isFloat(operationIR.Type) {
		return b.lowerSoftFloatUnary(operationIR)
	}
	_ = b.loadIR(operationIR.Args[0], asm.R0)
	width := scalarWidth(operationIR.Type)
	switch operationIR.Token {
	case token.ADD:
	case token.SUB:
		if width <= 32 {
			b.emit(asm.Neg.Imm32(asm.R0, 0))
		} else {
			b.emit(asm.Neg.Imm(asm.R0, 0))
		}
	case token.XOR:
		if width <= 32 {
			b.emit(asm.Xor.Imm32(asm.R0, -1))
		} else {
			b.emit(asm.Xor.Imm(asm.R0, -1))
		}
	default:
		return FormatError("unary operation %s is not supported", operationIR.Token)
	}
	b.normalize(asm.R0, operationIR.Type)
	_ = b.storeIR(operationIR.ID, asm.R0)
	return nil
}

func isStdlibPkgPath(pkgPath string) bool {
	if pkgPath == "" || pkgPath == "main" || pkgPath == "command-line-arguments" {
		return false
	}
	for i := 0; i < len(pkgPath); i++ {
		if pkgPath[i] == '/' {
			return true
		}
		if pkgPath[i] == '.' {
			return false
		}
	}
	return true
}

func (b *backend) emitRuntimeTrap() {
	if b.currentBlock != nil && len(b.activeIterSlots) > 0 {
		b.emitDestroyIterScopesLIFO(b.activeIterScopesAt(b.currentBlock))
	}
	resultReg := currentBPF.Entry.ResultRegister
	if !b.entry {
		resultReg = currentBPF.Subprogram.ResultRegister
	}
	b.emit(asm.Mov.Imm(resultReg, 0), asm.Return())
}

func (b *backend) isHydratedNonRootPos(pos token.Pos) bool {
	if !pos.IsValid() || b.fset == nil {
		return false
	}
	opFile := b.fset.File(pos)
	if opFile == nil {
		return false
	}
	opPath := filepath.Clean(opFile.Name())
	if b.irFunction != nil && b.irFunction.Pos.IsValid() {
		if fnFile := b.fset.File(b.irFunction.Pos); fnFile != nil {
			if filepath.Dir(opPath) != filepath.Dir(filepath.Clean(fnFile.Name())) {
				return true
			}
		}
	}
	return false
}

func (b *backend) lowerDivision(operation *InstructionIR) error {
	if operation == nil || len(operation.Args) != 2 {
		return FormatError("division is missing IR operands")
	}
	left, right := b.irFunction.Value(operation.Args[0]), b.irFunction.Value(operation.Args[1])
	if left == nil || right == nil {
		return FormatError("division has a missing IR operand")
	}
	if isFloat(left.Type) && isFloat(right.Type) && isFloat(operation.Type) {
		return b.lowerSoftFloatBinary(operation)
	}
	runtimeZeroTrap := false
	if !host.ProvesNonZeroIR(b.analysis, operation.Args[1], operation) {
		isHydrated := (!b.entry && b.irFunction != nil && isStdlibPkgPath(b.irFunction.PkgPath)) ||
			b.isHydratedNonRootPos(operation.Position)
		if !isHydrated {
			return FormatError("division or remainder by zero is not proven unreachable")
		}
		runtimeZeroTrap = true
	}
	_ = b.loadIR(left.ID, asm.R0)
	_ = b.loadIR(right.ID, asm.R1)
	b.normalize(asm.R0, left.Type)
	b.normalize(asm.R1, right.Type)
	width := scalarWidth(left.Type)
	if runtimeZeroTrap {
		nonZeroLabel := b.newLabel("division_nonzero")
		if width <= 32 {
			b.emit(asm.JNE.Imm32(asm.R1, 0, nonZeroLabel))
		} else {
			b.emit(asm.JNE.Imm(asm.R1, 0, nonZeroLabel))
		}
		b.emitRuntimeTrap()
		b.mark(nonZeroLabel)
	}
	if isSigned(left.Type) {
		b.emit(asm.Mov.Imm(asm.R2, 0), asm.Mov.Imm(asm.R3, 0))
		leftNonNegative := b.newLabel("division_left_nonnegative")
		rightNonNegative := b.newLabel("division_right_nonnegative")
		b.emit(asm.JSGE.Imm(asm.R0, 0, leftNonNegative))
		if width <= 32 {
			b.emit(asm.Neg.Imm32(asm.R0, 0))
		} else {
			b.emit(asm.Neg.Imm(asm.R0, 0))
		}
		b.emit(asm.Mov.Imm(asm.R3, 1), asm.Xor.Imm(asm.R2, 1))
		b.mark(leftNonNegative)
		b.emit(asm.JSGE.Imm(asm.R1, 0, rightNonNegative))
		if width <= 32 {
			b.emit(asm.Neg.Imm32(asm.R1, 0))
		} else {
			b.emit(asm.Neg.Imm(asm.R1, 0))
		}
		b.emit(asm.Xor.Imm(asm.R2, 1))
		b.mark(rightNonNegative)
	}
	if width <= 32 {
		if operation.Token == token.REM {
			b.emit(asm.Mod.Reg32(asm.R0, asm.R1))
		} else {
			b.emit(asm.Div.Reg32(asm.R0, asm.R1))
		}
	} else if operation.Token == token.REM {
		b.emit(asm.Mod.Reg(asm.R0, asm.R1))
	} else {
		b.emit(asm.Div.Reg(asm.R0, asm.R1))
	}
	if isSigned(left.Type) {
		negativeResult := asm.R2
		if operation.Token == token.REM {
			negativeResult = asm.R3
		}
		negate := b.newLabel("division_negate_result")
		done := b.newLabel("division_result_done")
		b.emit(asm.JNE.Imm(negativeResult, 0, negate), asm.Ja.Label(done))
		b.mark(negate)
		if width <= 32 {
			b.emit(asm.Neg.Imm32(asm.R0, 0))
		} else {
			b.emit(asm.Neg.Imm(asm.R0, 0))
		}
		b.mark(done)
	}
	b.normalize(asm.R0, operation.Type)
	return b.storeIR(operation.ID, asm.R0)
}

func shiftALUOp(operator token.Token, signed bool) asm.ALUOp {
	if operator == token.SHL {
		return asm.LSh
	}
	if signed {
		return asm.ArSh
	}
	return asm.RSh
}

func isShiftCountType(typ types.Type) bool {
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && (isInteger(typ) || basic.Kind() == types.UntypedInt)
}

func comparisonJump(operator token.Token, signed bool) (asm.JumpOp, bool) {
	switch operator {
	case token.EQL:
		return asm.JEq, true
	case token.NEQ:
		return asm.JNE, true
	case token.LSS:
		if signed {
			return asm.JSLT, true
		}
		return asm.JLT, true
	case token.LEQ:
		if signed {
			return asm.JSLE, true
		}
		return asm.JLE, true
	case token.GTR:
		if signed {
			return asm.JSGT, true
		}
		return asm.JGT, true
	case token.GEQ:
		if signed {
			return asm.JSGE, true
		}
		return asm.JGE, true
	default:
		return 0, false
	}
}

func (b *backend) lowerConvert(conversion *InstructionIR) error {
	if conversion == nil || len(conversion.Args) != 1 {
		return FormatError("conversion is missing its IR source")
	}
	if _, staticFunctionValue := staticFunctionValueTargetsIR(b.irFunction.Value(conversion.ID), make(map[ValueID]bool)); staticFunctionValue {
		return nil
	}
	source := b.irFunction.Value(conversion.Args[0])
	if source == nil {
		return FormatError("conversion source is missing from module IR")
	}
	if isFloat(source.Type) || isFloat(conversion.Type) {
		return b.lowerNumericConversion(conversion.ID, conversion.Args[0])
	}
	if semanticUnsafePointerConversionIR(source.Type, conversion.Type) {
		accessType := source.Type
		if isUnsafePointerType(accessType) {
			accessType = conversion.Type
		}
		pointer, ok := types.Unalias(accessType).Underlying().(*types.Pointer)
		if !ok || b.analysis == nil || b.sizes == nil {
			return FormatError("unsafe.Pointer conversion requires a proven local stack pointer")
		}
		accessSize := b.sizes.Sizeof(pointer.Elem())
		isKernelCast := false
		if ptr, ok := b.analysis.PointerAtIR(source, conversion); ok && ptr.Kind == pointerKernel && ptr.Kernel != nil {
			isKernelCast = true
		}
		if !isKernelCast && (accessSize <= 0 || !b.analysis.HasStackPointerIR(source, conversion, accessSize)) {
			return FormatError("unsafe.Pointer conversion requires a proven local stack pointer")
		}
		if err := b.loadIR(source.ID, asm.R0); err != nil {
			return err
		}
		return b.storeIR(conversion.ID, asm.R0)
	}
	if !isInteger(source.Type) || !isInteger(conversion.Type) {
		return FormatError("conversion is supported only between fixed-width integer types")
	}
	_ = b.loadIR(source.ID, asm.R0)
	b.normalize(asm.R0, conversion.Type)
	_ = b.storeIR(conversion.ID, asm.R0)
	return nil
}

func (b *backend) normalize(register asm.Register, typ types.Type) {
	width := scalarWidth(typ)
	if isBool(typ) {
		width = 1
	}
	if width == 64 {
		return
	}
	if b.collectMetrics {
		b.metrics.normalizationRequests++
	}
	representation := scalarRepresentation{width: width, signed: isSigned(typ)}
	if b.allowCanonicalElision && b.isCanonical(register, representation) {
		if b.collectMetrics {
			b.metrics.normalizationElided += normalizationInstructionCount(representation)
		}
		return
	}
	start := len(b.code)
	b.emit(asm.Mov.Reg32(register, register))
	if isSigned(typ) {
		shift := int32(64 - width)
		b.emit(asm.LSh.Imm(register, shift), asm.ArSh.Imm(register, shift))
	} else if width < 32 {
		mask := int32((uint64(1) << width) - 1)
		b.emit(asm.And.Imm32(register, mask))
	}
	if b.collectMetrics {
		b.metrics.normalizations++
		b.metrics.normalizationInstructions += len(b.code) - start
	}
	b.setCanonical(register, representation)
}

func normalizationInstructionCount(representation scalarRepresentation) int {
	if representation.signed {
		return 3
	}
	if representation.width < 32 {
		return 2
	}
	return 1
}

func (b *backend) rememberCanonical(register asm.Register, typ types.Type) {
	if scalar, ok := canonicalScalarRepresentation(typ); ok {
		b.setCanonical(register, scalar)
	}
}

func (b *backend) isCanonical(register asm.Register, representation scalarRepresentation) bool {
	if register > asm.R10 {
		return false
	}
	bit := uint16(1) << uint(register)
	return b.canonicalRegisterMask&bit != 0 && b.canonicalRegisters[register] == representation
}

func (b *backend) setCanonical(register asm.Register, representation scalarRepresentation) {
	if register > asm.R10 {
		return
	}
	b.canonicalRegisters[register] = representation
	b.canonicalRegisterMask |= uint16(1) << uint(register)
}

func canonicalScalarRepresentation(typ types.Type) (scalarRepresentation, bool) {
	if !isScalar(typ) {
		return scalarRepresentation{}, false
	}
	width := scalarWidth(typ)
	if isBool(typ) {
		width = 1
	}
	if width == 64 {
		return scalarRepresentation{}, false
	}
	return scalarRepresentation{width: width, signed: isSigned(typ)}, true
}

func normalizeIntegerConstant(value int64, typ types.Type) int64 {
	width := scalarWidth(typ)
	if width >= 64 {
		return value
	}
	mask := (uint64(1) << width) - 1
	bits := uint64(value) & mask
	if isSigned(typ) && bits&(uint64(1)<<(width-1)) != 0 {
		bits |= ^mask
	}
	return int64(bits)
}

func isScalar(typ types.Type) bool { return isBool(typ) || isInteger(typ) || isFloat(typ) }

func isComplex(typ types.Type) bool {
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

func isFloat(typ types.Type) bool {
	if typ == nil {
		return false
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	return basic.Kind() == types.Float32 || basic.Kind() == types.Float64 || basic.Kind() == types.UntypedFloat
}

func isBool(typ types.Type) bool {
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && (basic.Kind() == types.Bool || basic.Kind() == types.UntypedBool)
}

func isInteger(typ types.Type) bool {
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

func scalarWidth(typ types.Type) int {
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

func constantInt64(value constant.Value) (int64, bool) {
	integer, ok := constant.Int64Val(value)
	if ok {
		return integer, true
	}
	unsigned, ok := constant.Uint64Val(value)
	return int64(unsigned), ok
}

func functionCallsSubprogram(function *FunctionIR, callSymbols map[*FunctionIR]string) bool {
	if function == nil {
		return false
	}
	for _, call := range function.Calls {
		if call == nil || call.Callee == nil {
			continue
		}
		if _, ok := callSymbols[call.Callee]; ok {
			return true
		}
	}
	return false
}

func (b *backend) emitSubprogramCall(symbol string) error {
	if !b.hasCallSaveArea {
		return FormatError("subprogram call has no callee-saved register area")
	}
	for index, register := range calleeSavedRegisters {
		offset := b.callSaveOffset + int16(index*8)
		b.emit(asm.StoreMem(asm.R10, offset, register, asm.DWord))
	}
	b.emit(asm.Call.Label(symbol))
	for index, register := range calleeSavedRegisters {
		offset := b.callSaveOffset + int16(index*8)
		b.emit(asm.LoadMem(register, asm.R10, offset, asm.DWord))
	}
	return nil
}

// lowerPhiCopies applies the Phi assignments for one CFG edge simultaneously.
// R5 is available as a scratch register here: scalar allocation uses R6-R9,
// and the edge block contains no calls.
func (b *backend) panicRecoveryPlan() (explicitPanicRecoveryPlanIR, bool) {
	if unwind, ok := planExplicitPanicRecoveryIR(b.irFunction, b.irFunction.Blocks); ok {
		return unwind, true
	}
	if b.channels != nil {
		for send, resolution := range b.channels.PanicSendsIR {
			if !resolution.Ok || send == nil || send.Block == nil || send.Block.Function != b.irFunction {
				continue
			}
			return planClosedChannelSendRecoveryIR(b.irFunction, b.irFunction.Blocks, send)
		}
	}
	return explicitPanicRecoveryPlanIR{}, false
}

func (b *backend) lowerDefers() error {
	var deferred []*InstructionIR
	if unwind, ok := b.panicRecoveryPlan(); ok {
		deferred = unwind.defers
	} else {
		var ok bool
		deferred, ok = deferredCallsForAnalysisIR(b.irFunction, b.analysis)
		if !ok {
			return FormatError("defer requires a statically ordered normal-return path")
		}
	}
	for index := len(deferred) - 1; index >= 0; index-- {
		if storage, repeated := b.deferLoopStorage[deferred[index]]; repeated {
			if err := b.lowerRepeatedDeferredCalls(deferred[index], storage); err != nil {
				return err
			}
			continue
		}
		offset, ok := b.deferFlags[deferred[index]]
		if !ok {
			return FormatError("deferred call has no execution flag")
		}
		skip := b.newLabel("defer_skip")
		b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.Byte), asm.JEq.Imm(asm.R0, 0, skip))
		if err := b.lowerDeferredCall(deferred[index]); err != nil {
			return err
		}
		b.mark(skip)
	}
	return nil
}

func (b *backend) lowerRecoveredPanic(unwind explicitPanicRecoveryPlanIR) error {
	if unwind.site == nil || unwind.result == nil {
		return FormatError("recovered panic has no verified trigger or named result")
	}
	if err := b.lowerDefers(); err != nil {
		return err
	}
	storage, ok := b.localsIR[unwind.result.ID]
	if !ok {
		return FormatError("recovered panic result has no caller-visible local storage")
	}
	resultRegister := currentBPF.Subprogram.ResultRegister
	if b.entry {
		resultRegister = currentBPF.Entry.ResultRegister
	}
	b.emit(asm.Mov.Reg(asm.R1, asm.R10))
	if storage.offset != 0 {
		b.emit(asm.Add.Imm(asm.R1, int32(storage.offset)))
	}
	b.emit(asm.LoadMem(resultRegister, asm.R1, 0, b.scalarSize(b.irFunction.Signature.Results().At(0).Type())))
	b.normalize(resultRegister, b.irFunction.Signature.Results().At(0).Type())
	b.emit(asm.Return())
	return nil
}

func (b *backend) lowerDeferredCall(deferredIR *InstructionIR) error {
	if deferredIR == nil || deferredIR.Operation != IROpDefer || deferredIR.Call == nil {
		return FormatError("deferred call has no valid IR instruction")
	}
	if operation, ok := syncMutexOperationIR(deferredIR.Call); ok && operation == "Unlock" && len(deferredIR.Call.Args) == 1 {
		if err := b.loadIR(deferredIR.Call.Args[0], asm.R1); err != nil {
			return err
		}
		b.emit(kernelHelperInstruction(asm.FnSpinUnlock))
		return nil
	}
	if arena := functionPlanArena(b.functionPlan); arena != nil {
		if operation, isArenaRelease := arena.Defers[deferredIR]; isArenaRelease {
			return b.lowerArenaDeferredCall(deferredIR, operation)
		}
	}
	if ownership := functionPlanOwnership(b.functionPlan); ownership != nil {
		if defCall, isConsuming := ownership.DeferredRelease(deferredIR); isConsuming {
			recvOff, ok := b.deferReceiverSlots[deferredIR]
			if !ok {
				return FormatError("deferred consuming release has no saved receiver slot")
			}
			skip := b.newLabel("defer_rel_nil")
			b.emit(
				asm.LoadMem(asm.R1, asm.R10, recvOff, asm.DWord),
				asm.JEq.Imm(asm.R1, 0, skip),
			)
			if defCall.Kfunc != "" {
				b.emit(kfuncCall(defCall.Kfunc))
			} else {
				b.emit(asm.Mov.Imm(asm.R2, 0), kfuncCall("bpf_obj_drop_impl"))
			}
			b.mark(skip)
			return nil
		}
	}
	common := deferredIR.Call
	if width, big, sliceArgIdx, valArgIdx, ok := matchEndianWriteCalleeIR(common.StaticCallee); ok &&
		sliceArgIdx < len(common.Args) && valArgIdx < len(common.Args) {
		view, packet := b.analysis.PacketsIR[common.Args[sliceArgIdx]]
		if !packet {
			return FormatError("deferred endian write has no packet proof")
		}
		if err := b.loadIR(view.Root, asm.R2); err != nil {
			return err
		}
		if view.Start != 0 {
			b.emit(asm.Add.Imm(asm.R2, int32(view.Start)))
		}
		if err := b.loadIR(common.Args[valArgIdx], asm.R0); err != nil {
			return err
		}
		size := asmSize(width)
		order := asm.LE
		if big {
			order = asm.BE
		}
		b.emit(asm.HostTo(order, asm.R0, size), asm.StoreMem(asm.R2, 0, asm.R0, size))
		return nil
	}
	callee := common.StaticCallee
	var captures []ValueID
	closure := b.irFunction.Value(common.Value)
	resolvedCallee, resolvedCaptures, resolved := resolveStaticFunctionArgumentIR(b.irFunction, common.Value)
	if resolved {
		if callee != nil && callee != resolvedCallee {
			return FormatError("deferred call target differs from its statically known closure")
		}
		callee = resolvedCallee
		captures = resolvedCaptures
	} else if callee == nil {
		if closure == nil {
			return FormatError("deferred call target is not a supported source subprogram")
		}
	}
	for closure != nil && closure.Def != nil && closure.Def.Operation == IROpChangeType && len(closure.Def.Args) == 1 {
		closure = b.irFunction.Value(closure.Def.Args[0])
	}
	if closure != nil && closure.Def != nil && closure.Def.Operation == IROpMakeClosure {
		if !supportedDeferredClosureIR(closure, deferredIR, callee) {
			return FormatError("deferred closure target or captures are not statically supported")
		}
	}
	if callee == nil || callee.PkgPath == b.packagePath {
		return FormatError("deferred call target is not a supported source subprogram")
	}
	if len(captures) != len(callee.FreeVars) {
		return FormatError("deferred function with free variables requires its statically known closure")
	}
	arguments, captures, err := b.plannedCallValuesIR(deferredIR, callee, common.Args, captures)
	if err != nil {
		return err
	}
	if frame, ok := b.callFrameIR(deferredIR, callee); ok && frame.layout.Kind == FrameABI {
		plan, planned := b.plannedCallSiteIR(deferredIR, callee)
		if !planned {
			return FormatError("deferred frame call has no IR call-site plan")
		}
		return b.lowerFrameCall(deferredIR, callee, plan.Arguments, plan.Captures, NoValue, nil)
	}
	captureCount := len(captures)
	for index, argument := range arguments {
		parameterType := signatureArgumentType(callee.Signature, index)
		value := b.irFunction.Value(argument)
		if parameterType == nil || value == nil || !types.AssignableTo(value.Type, parameterType) || !isScalar(parameterType) {
			return FormatError("deferred call arguments must be supported scalar values")
		}
	}
	passesAsyncFailure := b.asyncFailureFunctionsIR[callee]
	indirectResult := subprogramUsesIndirectResult(callee.Signature)
	argumentOffset := 0
	if indirectResult {
		argumentOffset = 1
	}
	registerCount := signatureArgumentRegisterCount(callee.Signature) + captureCount + argumentOffset
	if passesAsyncFailure {
		registerCount++
	}
	registers, err := currentBPF.Subprogram.Arguments(registerCount)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Subprogram); err != nil {
		return err
	}
	symbol, ok := b.callSymbolsIR[callee]
	if !ok {
		return FormatError("deferred callee was not added to the compilation unit")
	}
	if indirectResult {
		storage, ok := b.deferResultStorage[deferredIR]
		if !ok {
			return FormatError("deferred indirect result has no caller-owned storage")
		}
		b.emit(asm.Mov.Reg(registers[0], asm.R10))
		if storage.offset != 0 {
			b.emit(asm.Add.Imm(registers[0], int32(storage.offset)))
		}
	}
	for index, argument := range arguments {
		registerOffset, err := signatureArgumentRegisterOffset(callee.Signature, index)
		if err != nil {
			return err
		}
		register := registers[registerOffset+argumentOffset]
		if err := b.loadIR(argument, register); err != nil {
			return err
		}
		b.normalize(register, signatureArgumentType(callee.Signature, index))
	}
	if len(captures) != 0 {
		for index, binding := range captures {
			freevar := callee.Value(callee.FreeVars[index])
			bindingValue := b.irFunction.Value(binding)
			if freevar == nil || bindingValue == nil {
				return FormatError("deferred closure capture %d is missing from module IR", index+1)
			}
			freevarType, ok := types.Unalias(freevar.Type).Underlying().(*types.Pointer)
			bindingType, bindingOK := types.Unalias(bindingValue.Type).Underlying().(*types.Pointer)
			if !ok || !isMemoryType(freevarType.Elem()) || !bindingOK ||
				!types.Identical(types.Unalias(bindingType.Elem()), types.Unalias(freevarType.Elem())) {
				return FormatError("deferred closure capture must be a pointer to matching local memory")
			}
			registerIndex := signatureArgumentRegisterCount(callee.Signature) + argumentOffset + index
			if registerIndex >= len(registers) {
				return FormatError("deferred closure capture %d has no ABI register", index+1)
			}
			if err := b.loadIR(binding, registers[registerIndex]); err != nil {
				return err
			}
		}
	}
	if passesAsyncFailure {
		b.loadAsyncFailurePointer(registers[registerCount-1])
	}
	if err := b.emitSubprogramCall(symbol); err != nil {
		return err
	}
	return nil
}

func supportedDeferredClosureIR(closure *ValueIR, deferred *InstructionIR, callee *FunctionIR) bool {
	if closure == nil || closure.Def == nil || closure.Def.Operation != IROpMakeClosure || deferred == nil || callee == nil {
		return false
	}
	closureCaptureCheck := *closure
	closureCaptureCheck.Users = nil
	if !supportedDirectClosureIR(&closureCaptureCheck) {
		return false
	}
	deferredUseFound := false
	for _, user := range closure.Users {
		if user == nil || user.Call == nil || user.Call.Value != closure.ID || user.Call.StaticCallee != callee {
			return false
		}
		if user == deferred {
			if user.Operation != IROpDefer {
				return false
			}
			deferredUseFound = true
			continue
		}
		if user.Operation != IROpCall {
			return false
		}
	}
	return deferredUseFound
}

func xdpFragmentReadAtIntrinsicIR(function *FunctionIR, plans map[*FunctionIR]FunctionPlan) bool {
	if function == nil || function.Signature == nil || function.Signature.Recv() == nil || function.Object == nil {
		return false
	}
	ownerPackagePath := function.PkgPath
	callee := objectCallee{
		PkgPath:   ownerPackagePath,
		Name:      function.Name,
		Signature: function.Signature,
		Object:    function.Object,
	}
	if !isObjectReaderAt(callee, ownerPackagePath) || !isContextType(function.Signature.Recv().Type(), ownerPackagePath, "XDP") {
		return false
	}
	found := false
	for _, caller := range plans {
		for _, callSite := range caller.CallSites {
			if callSite.IR.Callee != function || callSite.IR.Site == nil {
				continue
			}
			if !xdpFragmentReadAtCallIR(caller.Function, callSite.IR.Site) {
				return false
			}
			found = true
		}
	}
	return found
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

func invalidStringReturnLifetimeIR(function *FunctionIR) bool {
	if function == nil || function.Signature == nil {
		return false
	}
	resultIndex := -1
	for index := range function.Signature.Results().Len() {
		if isStringType(function.Signature.Results().At(index).Type()) {
			resultIndex = index
			break
		}
	}
	if resultIndex < 0 {
		return false
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpReturn {
				continue
			}
			if resultIndex >= len(instruction.Args) {
				return true
			}
			result := function.Value(instruction.Args[resultIndex])
			if !stringHasSafeReturnLifetime(result, make(map[*ValueIR]bool)) {
				return true
			}
		}
	}
	return false
}

func (b *backend) lowerDynamicCopySliceIR(slice *InstructionIR) error {
	if slice == nil || slice.Operation != IROpSlice || len(slice.Args) < 4 {
		return FormatError("dynamic copy slice is missing from module IR")
	}
	value := b.irValue(slice.ID)
	layout, ok := copySliceLayoutOfIR(value, b.analysis, b.sizes)
	if !ok || !layout.dynamicStart || layout.backing == NoValue {
		return FormatError("dynamic copy slice has no bounded local backing proof")
	}
	if layout.backingMaximum > 8 {
		return FormatError("dynamic slice offsets in copy require fixed backing arrays of at most 8 elements")
	}
	startSlot, hasStart := b.sliceStartSlotsIR[slice.ID]
	lengthSlot, hasLength := b.sliceLengthSlotsIR[slice.ID]
	capacitySlot, hasCapacity := b.sliceCapacitySlotsIR[slice.ID]
	if !hasStart || !hasLength || !hasCapacity {
		return FormatError("dynamic copy slice has no planned descriptors")
	}
	backing := b.irValue(layout.backing)
	base := b.irValue(slice.Args[0])
	if backing == nil || base == nil {
		return FormatError("dynamic copy slice backing is missing from module IR")
	}
	if err := b.loadIR(backing.ID, asm.R0); err != nil {
		return err
	}
	if err := b.storeIR(slice.ID, asm.R0); err != nil {
		return err
	}
	if parentStart, hasParentStart := b.sliceStartSlotsForValueIR(base); hasParentStart {
		b.emit(asm.LoadMem(asm.R0, asm.R10, parentStart, asm.DWord))
	} else {
		parentStart, fixed := b.fixedSliceStartIR(base)
		if !fixed {
			return FormatError("copy slice start has no statically identified parent offset")
		}
		b.emit(asm.LoadImm(asm.R0, parentStart, asm.DWord))
	}
	if slice.Args[1] != NoValue {
		low := b.irValue(slice.Args[1])
		if low == nil {
			return FormatError("copy slice low bound is missing from module IR")
		}
		if err := b.loadIR(low.ID, asm.R1); err != nil {
			return err
		}
		b.normalize(asm.R1, low.Type)
		b.emit(asm.Add.Reg(asm.R0, asm.R1))
	}
	b.emit(asm.StoreMem(asm.R10, startSlot, asm.R0, asm.DWord))
	return b.lowerSliceDescriptorBoundsIR(slice, lengthSlot, capacitySlot)
}

func (b *backend) lowerCall(callIR *InstructionIR) error {
	if callIR == nil || callIR.Operation != IROpCall || callIR.Call == nil {
		return FormatError("call instruction is missing from module IR")
	}
	if site := b.slog.site(callIR); site != nil {
		return b.lowerSlogCall(callIR, site)
	}
	if global, index, signature, ok := programArrayInvocationIR(callIR, b.packagePath); ok {
		return b.lowerProgramArrayInvocationIR(callIR, global, index, signature)
	}
	if fnvWidth(callIR.Call.StaticExt) != 0 {
		return b.lowerHasher(callIR)
	}
	if fnvReceiver(callIR) != nil {
		if callIR.Call.Method != nil && callIR.Call.Method.Name() == "Write" && len(callIR.Call.Args) == 1 {
			data := b.irFunction.Value(callIR.Call.Args[0])
			if data != nil {
				if layout, static := staticSliceLayoutOfIR(b.irFunction, data, make(map[ValueID]bool)); static {
					if offset, planned := b.sliceLengthSlotsIR[data.ID]; planned {
						b.emit(asm.StoreImm(asm.R10, offset, layout.length, asm.DWord))
					}
				}
			}
		}
		return b.lowerHasher(callIR)
	}
	if isWriteString(callIR.Call.StaticExt) {
		return b.lowerKernelSocketWriteIR(callIR, callIR.Call.Args[0], callIR.Call.Args[1])
	}
	if plan, ok := b.irFunction.BoundedRecursionIR[callIR]; ok {
		return b.lowerBoundedRecursiveCall(callIR, plan)
	}
	if xdpFragmentReadAtCallIR(b.irFunction, callIR) {
		return b.lowerFragmentReadIR(callIR)
	}
	if callIR.Call.IsInvoke {
		if ownership := functionPlanOwnership(b.functionPlan); ownership != nil {
			if op, ok := ownership.Call(callIR); ok {
				switch op.Kind {
				case dynamicObjectSocketWrite:
					return b.lowerKernelSocketWriteIR(callIR, callIR.Call.Value, callIR.Call.Args[0])
				case dynamicObjectFileReadAt:
					if op.Kfunc == "bpf_dynptr_from_xdp" {
						return b.lowerFragmentReadIR(callIR)
					}
					return b.lowerKernelFileReadAtIR(callIR, callIR.Call.Value, callIR.Call.Args[0], callIR.Call.Args[1])
				}
			}
		}
		return b.lowerStaticInterfaceCallIR(callIR)
	}
	if site := b.async.ByTimerCallIR[callIR]; site != nil {
		return b.lowerAsyncTimerCall(callIR, site)
	}
	if b.globals != nil {
		if _, info, isFoldedOnceVal := mir.FoldedOnceValueCallForInst(b.irFunction, callIR, b.globals); isFoldedOnceVal {
			if len(info.Results) == 1 {
				return b.lowerFoldedOnceValueResultIR(callIR, info.Results[0])
			}
			return nil
		}
	}
	if callIR.Call.StaticCallee == nil && callIR.Call.StaticExt == nil {
		if builtin := callIR.Call.Builtin; builtin != "" {
			switch builtin {
			case "print", "println":
				return b.lowerDebugPrint(callIR)
			case "recover":
				return nil
			case "complex", "real", "imag":
				return b.lowerComplexBuiltin(callIR, builtin)
			case "SliceData":
				return b.lowerUnsafeSliceDataCallIR(callIR)
			case "StringData":
				return b.lowerUnsafeStringDataCallIR(callIR)
			case "String":
				return b.lowerUnsafeStringCallIR(callIR)
			case "Slice":
				return b.lowerUnsafeSliceCallIR(callIR)
			case "Add":
				return b.lowerUnsafeAddCallIR(callIR)
			case "len", "cap":
				return b.lowerBuiltinLenCap(callIR, builtin)
			case "min", "max":
				return b.lowerBuiltinMinMaxIR(callIR, builtin)
			case "append":
				return b.lowerBuiltinAppend(callIR)
			case "copy":
				if handled, err := b.lowerDescriptorSliceCopyIR(callIR); handled || err != nil {
					return err
				}
				return b.lowerBuiltinCopyIR(callIR)
			case "clear":
				if b.goMaps != nil && b.goMaps.supportsCallIR(callIR) {
					return b.lowerGoMapCallIR(callIR, "clear", b.goMapScratchIR[callIR])
				}
				if handled, err := b.lowerDynamicSliceClearIR(callIR); handled || err != nil {
					return err
				}
				return b.lowerBuiltinClearIR(callIR)
			case "delete":
				return b.lowerGoMapCallIR(callIR, "delete", b.goMapScratchIR[callIR])
			case "close":
				return b.lowerChannelClose(callIR)
			}
		}
		return b.lowerStaticFunctionValueCallIR(callIR)
	}
	return b.lowerResolvedCall(callIR, callIR.Call.StaticCallee)
}

func (b *backend) lowerResolvedCall(callIR *InstructionIR, calleeIR *FunctionIR) error {
	if callIR == nil || callIR.Call == nil {
		return FormatError("resolved call is missing from module IR")
	}
	calleeExt := callIR.Call.StaticExt
	if calleeExt != nil {
		if handled, err := b.lowerExactContractCall(callIR, calleeExt); handled || err != nil {
			return err
		}
	}
	if operation, ok := syncMutexOperationIR(callIR.Call); ok {
		if len(callIR.Call.Args) != 1 {
			return FormatError("sync.Mutex.%s requires one receiver", operation)
		}
		if err := b.loadIR(callIR.Call.Args[0], asm.R1); err != nil {
			return err
		}
		if operation == "Lock" {
			b.emit(kernelHelperInstruction(asm.FnSpinLock))
		} else {
			b.emit(kernelHelperInstruction(asm.FnSpinUnlock))
		}
		return nil
	}
	if isDynamicObjectIntrinsicIR(objectCalleeFromExternal(calleeExt), b.packagePath) || isFileReaderIntrinsic(calleeExt, b.packagePath) {
		return b.lowerDynamicObjectCallIR(callIR)
	}
	if _, atomic := syncAtomicOperationExternal(calleeExt); atomic {
		return b.lowerAtomicCall(callIR)
	}
	if calleeIR == nil && callIR.Call.StaticCallee == nil && calleeExt == nil {
		return FormatError("indirect function calls are not supported")
	}
	if calleeExt != nil && isMathFloatBitsFunction(calleeExt.Object) {
		return b.lowerFloatBitsCall(callIR)
	}
	if isUnsafeFunctionIR(calleeExt) {
		if isUnsafeNoEscapeFunctionIR(calleeExt) && len(callIR.Call.Args) == 1 {
			if err := b.loadIR(callIR.Call.Args[0], asm.R0); err != nil {
				return err
			}
			return b.storeIR(callIR.ID, asm.R0)
		}
		if isUnsafeStringFunctionIR(calleeExt) && isUnsafeStringCallIR(callIR.Call) {
			return b.lowerUnsafeStringCallIR(callIR)
		}
		if isUnsafeSliceFunctionIR(calleeExt) && isUnsafeSliceCallIR(callIR.Call) {
			return b.lowerUnsafeSliceCallIR(callIR)
		}
		if isUnsafeSliceDataFunctionIR(calleeExt) && isUnsafeSliceDataCallIR(callIR.Call) {
			return b.lowerUnsafeSliceDataCallIR(callIR)
		}
		if isUnsafeStringDataFunctionIR(calleeExt) && isUnsafeStringDataCallIR(callIR.Call) {
			return b.lowerUnsafeStringDataCallIR(callIR)
		}
		return FormatError("unsafe.%s is outside the supported pointer intrinsic subset", calleeExt.Name)
	}

	if isTCContextRedirect(calleeExt, b.packagePath) {
		return b.lowerRedirect(callIR)
	}
	if isFieldExistsIntrinsic(calleeExt, b.packagePath) {
		return b.lowerKernelFieldExists(callIR)
	}
	if operation, ok := kernelOperationForExternal(calleeExt, b.packagePath); ok {
		return b.lowerKernelOperation(callIR, operation)
	}
	if isRawTracepointArg(calleeExt, b.packagePath) {
		return b.lowerRawTracepointArg(callIR)
	}
	if isSockAddrContextAddrPort(calleeExt, b.packagePath) {
		return b.lowerSockAddrContextAddrPort(callIR)
	}
	if isSockOpsLocalPort(calleeExt, b.packagePath) {
		return b.lowerSockAddrContextPort(callIR)
	}
	if isNetfilterPacketReadAtIntrinsic(calleeExt, b.packagePath) {
		return b.lowerNetfilterPacketReadAt(callIR)
	}
	if isSockAddrSetAddrPort(calleeExt, b.packagePath) {
		return b.lowerSockAddrSetAddrPort(callIR)
	}
	if isSockOptSetBytes(calleeExt, b.packagePath) {
		return b.lowerSockOptSetBytes(callIR)
	}
	if isSockOptSetRetVal(calleeExt, b.packagePath) {
		return b.lowerSockOptSetRetVal(callIR)
	}
	if contextFieldReadIntrinsic(calleeExt, b.packagePath) {
		return b.lowerContextScalar(callIR)
	}
	if isCgroupReportCongestion(calleeExt, b.packagePath) {
		if !b.entry || b.contract.Returns != returnCgroupEgress {
			return FormatError("CgroupSKB.ReportCongestion is only valid in cgroup_skb/egress programs")
		}
		if err := b.requireOriginalContext(callIR, "ReportCongestion"); err != nil {
			return err
		}
		b.emit(asm.StoreImm(asm.R10, b.cgroupFlagSlot, 2, asm.Word))
		return nil
	}
	if isCgroupBypassCap(calleeExt, b.packagePath) {
		if !b.entry || b.contract.Returns != returnCgroupBind {
			return FormatError("SockAddr.BypassCap is only valid in cgroup/bind4 and cgroup/bind6 programs")
		}
		if err := b.requireOriginalContext(callIR, "BypassCap"); err != nil {
			return err
		}
		b.emit(asm.StoreImm(asm.R10, b.cgroupFlagSlot, 2, asm.Word))
		return nil
	}
	if isFlowWrite(calleeExt, b.packagePath) {
		return b.lowerFlowWrite(callIR)
	}
	if calleeExt != nil && calleeExt.PkgPath == b.packagePath {
		if isXDPAdjustIntrinsic(calleeExt, b.packagePath) {
			return b.lowerXDPAdjust(callIR)
		}
		if isResourceMethodIR(calleeExt, b.packagePath) {
			return b.lowerMapCallIR(callIR, b.mapScratchIR[callIR])
		}
		if helperContract, ok := resolveScalarHelper(calleeExt, b.packagePath); ok {
			return b.lowerScalarHelper(callIR, helperContract)
		}
		if isCommMethod(calleeExt, b.packagePath) {
			return b.lowerCommView(callIR)
		}
		if isCurrentCommIntrinsic(calleeExt, b.packagePath) {
			return b.lowerCurrentComm(callIR)
		}
		if helper, ok := probeReadHelper(calleeExt, b.packagePath); ok {
			return b.lowerProbeRead(callIR, helper)
		}

	}
	if calleeIR == nil {
		calleeIR = callIR.Call.StaticCallee
	}
	if calleeIR == nil {
		return FormatError("resolved call target is missing from module IR")
	}
	closureValue := b.irFunction.Value(callIR.Call.Value)
	isClosure := closureValue != nil && closureValue.Def != nil && closureValue.Def.Operation == IROpMakeClosure
	var captures []ValueID
	if isClosure {
		if !supportedDirectClosureIR(closureValue) || len(closureValue.Def.Args) == 0 || closureValue.Def.Args[0] == NoValue ||
			b.irFunction.Value(closureValue.Def.Args[0]) == nil || b.irFunction.Value(closureValue.Def.Args[0]).Callee != calleeIR ||
			len(closureValue.Def.Args)-1 != len(calleeIR.FreeVars) {
			return FormatError("closure call target or captures are not statically supported")
		}
		captures = append(captures, closureValue.Def.Args[1:]...)
	} else if len(calleeIR.FreeVars) != 0 {
		return FormatError("function with free variables requires its statically known closure")
	}
	argumentsIR, captures, err := b.plannedCallValuesIR(callIR, calleeIR, callIR.Call.Args, captures)
	if err != nil {
		return err
	}
	if len(argumentsIR) != len(callIR.Call.Args) {
		return FormatError("call arguments differ from the pre-codegen IR call-site plan")
	}
	captureCount := len(captures)
	calleeFunctionPlan, planned := b.functionPlans[calleeIR]
	if !planned {
		return FormatError("resolved call target %s has no function plan", qualifiedFunctionIR(calleeIR))
	}
	allowedParams := functionParameterIndexesIR(calleeIR, calleeFunctionPlan.FunctionParameters)
	if b.analysis != nil && len(b.analysis.InterfaceParamTypesIR) != 0 {
		for index, parameterID := range calleeIR.Params {
			parameter := calleeIR.Value(parameterID)
			if parameter != nil && b.analysis.InterfaceParamTypesIR[parameter] != nil {
				if allowedParams == nil {
					allowedParams = make(map[int]bool)
				}
				allowedParams[index] = true
			}
		}
	}
	if err := validateCallWithFunctionParameters(currentBPF.Subprogram, calleeIR.Signature, len(argumentsIR), allowedParams); err != nil {
		return err
	}
	for index, argumentID := range argumentsIR {
		argument := b.irFunction.Value(argumentID)
		if argument == nil {
			return FormatError("call argument %d is missing from module IR", index+1)
		}
		parameterType := signatureArgumentType(calleeIR.Signature, index)
		if parameterType == nil {
			return FormatError("call argument %d has no matching parameter", index+1)
		}
		if !types.AssignableTo(argument.Type, parameterType) {
			return FormatError("call argument %d is not assignable to parameter type %s", index+1, parameterType)
		}
	}
	siteIR := callIR
	if frame, ok := b.callFrameIR(siteIR, calleeIR); ok && frame.layout.Kind == FrameABI {
		plan, planned := b.plannedCallSiteIR(siteIR, calleeIR)
		if !planned {
			return FormatError("frame call has no IR call-site plan")
		}
		return b.lowerFrameCall(siteIR, calleeIR, plan.Arguments, plan.Captures, siteIR.ID, nil)
	}
	indirectResult := subprogramUsesIndirectResult(calleeIR.Signature)
	argumentOffset := 0
	if indirectResult {
		argumentOffset = 1
	}
	passesAsyncFailure := b.asyncFailureFunctionsIR[calleeIR]
	registerCount := signatureArgumentRegisterCount(calleeIR.Signature) + captureCount + argumentOffset
	if passesAsyncFailure {
		registerCount++
	}
	registers, err := currentBPF.Subprogram.Arguments(registerCount)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Subprogram); err != nil {
		return err
	}
	symbol, ok := b.callSymbolsIR[calleeIR]
	if !ok {
		return FormatError("called function was not added to the compilation unit")
	}
	if indirectResult {
		_ = b.loadIR(callIR.ID, registers[0])
	}
	for index, argumentID := range argumentsIR {
		registerOffset, err := signatureArgumentRegisterOffset(calleeIR.Signature, index)
		if err != nil {
			return err
		}
		registerIndex := registerOffset + argumentOffset
		register := registers[registerIndex]
		_ = b.loadIR(argumentID, register)
		parameterType := signatureArgumentType(calleeIR.Signature, index)
		if isScalar(parameterType) {
			b.normalize(register, parameterType)
		} else if supportedSliceParameterType(parameterType) {
			if err := b.loadSliceDescriptorIR(argumentID, "len", registers[registerIndex+1]); err != nil {
				return err
			}
			if err := b.loadSliceDescriptorIR(argumentID, "cap", registers[registerIndex+2]); err != nil {
				return err
			}
		}
	}
	if len(captures) != 0 {
		for index, binding := range captures {
			register := registers[signatureArgumentRegisterCount(calleeIR.Signature)+argumentOffset+index]
			bindingIR := b.irFunction.Value(binding)
			if bindingIR == nil || index >= len(calleeIR.FreeVars) {
				return FormatError("closure capture is missing from module IR")
			}
			freevar := calleeIR.Value(calleeIR.FreeVars[index])
			if freevar == nil {
				return FormatError("closure free variable is missing from module IR")
			}
			if isBoundMethodThunkIR(calleeIR) {
				freevarType := types.Unalias(freevar.Type)
				if pointer, ok := freevarType.Underlying().(*types.Pointer); ok {
					bindingType, bindingOK := types.Unalias(bindingIR.Type).Underlying().(*types.Pointer)
					if !bindingOK || !isMemoryType(pointer.Elem()) ||
						!types.Identical(types.Unalias(bindingType.Elem()), types.Unalias(pointer.Elem())) {
						return FormatError("pointer method value capture must preserve its receiver pointer")
					}
					_ = b.loadIR(binding, register)
				} else {
					if !isScalar(freevarType) || !types.Identical(freevarType, types.Unalias(bindingIR.Type)) {
						return FormatError("value method receiver capture must be a matching scalar")
					}
					_ = b.loadIR(binding, register)
					b.normalize(register, freevarType)
				}
			} else if isScalar(freevar.Type) {
				if !types.Identical(types.Unalias(freevar.Type), types.Unalias(bindingIR.Type)) {
					return FormatError("closure value capture must have the matching scalar type")
				}
				_ = b.loadIR(binding, register)
				b.normalize(register, freevar.Type)
			} else {
				freevarType, ok := types.Unalias(freevar.Type).Underlying().(*types.Pointer)
				if !ok || !isMemoryType(freevarType.Elem()) {
					return FormatError("closure capture must refer to supported local memory")
				}
				bindingType, bindingOK := types.Unalias(bindingIR.Type).Underlying().(*types.Pointer)
				if !bindingOK || !types.Identical(types.Unalias(bindingType.Elem()), types.Unalias(freevarType.Elem())) {
					return FormatError("closure capture must be a pointer to the matching local value")
				}
				_ = b.loadIR(binding, register)
			}
		}
	}
	if passesAsyncFailure {
		b.loadAsyncFailurePointer(registers[registerCount-1])
	}
	if err := b.emitSubprogramCall(symbol); err != nil {
		return err
	}
	if calleeIR.Signature.Results().Len() == 1 && !indirectResult {
		_ = b.storeIR(callIR.ID, currentBPF.Subprogram.ResultRegister)
	}
	return nil
}

func (b *backend) lowerStaticFunctionValueCallIR(call *InstructionIR) error {
	if call == nil || call.Call == nil {
		return FormatError("indirect function call has no IR call-site representation")
	}
	value := b.irFunction.Value(call.Call.Value)
	if value != nil && value.Kind == ValParam {
		plan, planned := b.functionParameters[value]
		if !planned {
			return FormatError("function parameter call has no closed callback plan")
		}
		if plan.Index < 0 || plan.Index >= len(b.functionABI.Arguments.Fields) {
			return FormatError("function parameter callback has no ABI frame field")
		}
		return b.lowerFunctionParameterCallbackCall(call, plan, b.functionABI.Arguments.Fields[plan.Index])
	}
	targets, ok := staticFunctionValueTargetsIR(value, make(map[ValueID]bool))
	if !ok || len(targets) == 0 {
		return FormatError("indirect function call has no statically proven target set")
	}
	for _, target := range targets {
		if target.function == nil || target.external != nil {
			return FormatError("indirect function call has an external or missing target")
		}
	}
	if len(targets) == 1 {
		return b.lowerCallWithStaticFunctionTargetIR(call, targets[0].function)
	}
	phi := functionValuePhiIR(b.irFunction, call.Call.Value)
	if phi == nil {
		return FormatError("multi-target function call requires a function-value Phi")
	}
	tagOffset, ok := b.functionTagSlotsIR[phi]
	if !ok {
		return FormatError("multi-target function call has no dispatch-tag slot")
	}
	targetLabels := make([]string, len(targets))
	for index := range targetLabels {
		targetLabels[index] = b.newLabel("function_target")
	}
	done := b.newLabel("function_done")
	b.emit(asm.LoadMem(asm.R0, asm.R10, tagOffset, asm.Byte))
	for index := 0; index < len(targets)-1; index++ {
		b.emit(asm.JEq.Imm(asm.R0, int32(index), targetLabels[index]))
	}
	b.emit(asm.Ja.Label(targetLabels[len(targetLabels)-1]))
	for index, target := range targets {
		b.mark(targetLabels[index])
		if err := b.lowerCallWithStaticFunctionTargetIR(call, target.function); err != nil {
			return err
		}
		if index != len(targets)-1 {
			b.emit(asm.Ja.Label(done))
		}
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerCallWithStaticFunctionTargetIR(call *InstructionIR, target *FunctionIR) error {
	if target == nil {
		return FormatError("static function call target is missing from module IR")
	}
	return b.lowerResolvedCall(call, target)
}

func (b *backend) lowerFoldedOnceValueResultIR(dst *InstructionIR, res mir.FoldedOnceValueResult) error {
	if dst == nil {
		return FormatError("folded sync.OnceValue result has no IR instruction")
	}
	if val := b.irFunction.Value(dst.ID); val != nil && len(val.Users) == 0 {
		return nil
	}
	switch res.Kind {
	case mir.FoldedOnceValueNil:
		b.emit(asm.Mov.Imm(asm.R0, 0))
		return b.storeIR(dst.ID, asm.R0)
	case mir.FoldedOnceValueScalar:
		if isFloat(dst.Type) {
			if scalarWidth(dst.Type) == 32 {
				b.emit(asm.Mov.Imm32(asm.R0, int32(uint32(res.ScalarBits))))
			} else {
				b.emit(asm.LoadImm(asm.R0, int64(res.ScalarBits), asm.DWord))
			}
			return b.storeIR(dst.ID, asm.R0)
		}
		raw := int64(res.ScalarBits)
		if res.Scalar != nil && res.Scalar.Kind() == constant.Int {
			if iv, ok := constantInt64(res.Scalar); ok {
				raw = normalizeIntegerConstant(iv, dst.Type)
			}
		}
		if int64(int32(raw)) == raw {
			b.emit(asm.Mov.Imm(asm.R0, int32(raw)))
		} else if uint64(raw) <= math.MaxUint32 {
			b.emit(asm.Mov.Imm32(asm.R0, int32(uint32(raw))))
		} else {
			b.emit(asm.LoadImm(asm.R0, raw, asm.DWord))
		}
		return b.storeIR(dst.ID, asm.R0)
	case mir.FoldedOnceValueString:
		b.emit(asm.Instruction{
			OpCode:   asm.LoadImmOp(asm.DWord),
			Dst:      asm.R0,
			Src:      asm.PseudoMapValue,
			Constant: res.String.Offset,
		}.WithReference(".rodata"))
		if offset, hasLen := b.stringLengthSlotsIR[dst.ID]; hasLen {
			b.emit(asm.LoadImm(asm.R1, res.String.Length, asm.DWord))
			b.emit(asm.StoreMem(asm.R10, offset, asm.R1, asm.DWord))
		}
		return b.storeIR(dst.ID, asm.R0)
	case mir.FoldedOnceValueMem:
		if res.Mem.Size <= 0 {
			return nil
		}
		b.emit(asm.Instruction{
			OpCode:   asm.LoadImmOp(asm.DWord),
			Dst:      asm.R1,
			Src:      asm.PseudoMapValue,
			Constant: res.Mem.Offset,
		}.WithReference(".rodata"))
		if err := b.loadIR(dst.ID, asm.R2); err != nil {
			return err
		}
		return b.copyMemory(dst.Type, asm.R1, asm.R2)
	case mir.FoldedOnceValuePtr:
		if res.IsNil {
			b.emit(asm.Mov.Imm(asm.R0, 0))
		} else {
			b.emit(asm.Instruction{
				OpCode:   asm.LoadImmOp(asm.DWord),
				Dst:      asm.R0,
				Src:      asm.PseudoMapValue,
				Constant: res.Mem.Offset,
			}.WithReference(".rodata"))
		}
		return b.storeIR(dst.ID, asm.R0)
	case mir.FoldedOnceValueSlice:
		if res.IsNil {
			b.emit(asm.Mov.Imm(asm.R0, 0))
		} else {
			b.emit(asm.Instruction{
				OpCode:   asm.LoadImmOp(asm.DWord),
				Dst:      asm.R0,
				Src:      asm.PseudoMapValue,
				Constant: res.Slice.Offset,
			}.WithReference(".rodata"))
		}
		if offset, hasLen := b.sliceLengthSlotsIR[dst.ID]; hasLen {
			b.emit(asm.LoadImm(asm.R1, res.Slice.Length, asm.DWord))
			b.emit(asm.StoreMem(asm.R10, offset, asm.R1, asm.DWord))
		}
		if offset, hasCap := b.sliceCapacitySlotsIR[dst.ID]; hasCap {
			b.emit(asm.LoadImm(asm.R1, res.Slice.Length, asm.DWord))
			b.emit(asm.StoreMem(asm.R10, offset, asm.R1, asm.DWord))
		}
		return b.storeIR(dst.ID, asm.R0)
	case mir.FoldedOnceValueStringSlice:
		if res.IsNil {
			b.emit(asm.Mov.Imm(asm.R0, 0))
		} else {
			b.emit(asm.Instruction{
				OpCode:   asm.LoadImmOp(asm.DWord),
				Dst:      asm.R0,
				Src:      asm.PseudoMapValue,
				Constant: 0,
			}.WithReference(".rodata"))
		}
		return b.storeIR(dst.ID, asm.R0)
	case mir.FoldedOnceValueStringMap:
		if res.IsNil {
			b.emit(asm.Mov.Imm(asm.R0, 0))
		} else {
			b.emit(asm.Mov.Imm(asm.R0, 1))
		}
		return b.storeIR(dst.ID, asm.R0)
	default:
		return FormatError("unsupported folded sync.OnceValue result kind %d", res.Kind)
	}
}

func (b *backend) lowerFunctionParameterCallbackCall(call *InstructionIR, plan FunctionParameterPlanIR, field ABIField) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil || plan.Parameter == nil || plan.Target == nil || field.Function == nil || field.Function.TargetIR != plan.Target {
		return FormatError("callback call does not match its planned function parameter frame")
	}
	callSite, planned := b.plannedCallSiteIR(call, plan.Target)
	if !planned || callSite.FunctionParameter != plan.Parameter {
		return FormatError("callback call site is missing its function parameter proof")
	}
	targetPlan, planned := b.functionPlans[plan.Target]
	if !planned || !targetPlan.HasABI || targetPlan.ABI.Kind != RegABI {
		return FormatError("callback target must have a register ABI")
	}
	if b.functionABI.Kind != FrameABI || b.argumentFramePointer == 0 {
		return FormatError("callback parameter requires a typed incoming frame")
	}
	if err := validateCall(currentBPF.Subprogram, plan.Target.Signature, len(call.Call.Args)); err != nil {
		return err
	}
	if subprogramUsesIndirectResult(plan.Target.Signature) || b.asyncFailureFunctionsIR[plan.Target] {
		return FormatError("callback target results and async admission state must fit the register ABI")
	}
	for index, argumentID := range call.Call.Args {
		argument := b.irFunction.Value(argumentID)
		if argument == nil {
			return FormatError("callback call argument has no IR value")
		}
		parameterType := signatureArgumentType(plan.Target.Signature, index)
		if parameterType == nil || !types.AssignableTo(argument.Type, parameterType) || !isScalar(parameterType) {
			return FormatError("callback arguments must be assignable scalar values")
		}
	}
	registerCount := signatureArgumentRegisterCount(plan.Target.Signature) + len(plan.FreeVars)
	registers, err := currentBPF.Subprogram.Arguments(registerCount)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Subprogram); err != nil {
		return err
	}
	symbol := b.callSymbolsIR[plan.Target]
	if symbol == "" {
		return FormatError("callback target was not added to the compilation unit")
	}
	for index, argument := range call.Call.Args {
		registerIndex, err := signatureArgumentRegisterOffset(plan.Target.Signature, index)
		if err != nil {
			return err
		}
		if err := b.loadIR(argument, registers[registerIndex]); err != nil {
			return err
		}
		b.normalize(registers[registerIndex], signatureArgumentType(plan.Target.Signature, index))
	}
	if len(plan.FreeVars) != len(field.Function.CaptureFields) {
		return FormatError("callback capture count differs from its frame descriptor")
	}
	for index, freevar := range plan.FreeVars {
		captureField := field.Function.CaptureFields[index]
		freevarType := types.Unalias(freevar.Type)
		freevarPtr, isPtr := freevarType.Underlying().(*types.Pointer)
		if !types.Identical(freevarType, types.Unalias(captureField.SourceType)) || !isPtr || !isMemoryType(freevarPtr.Elem()) {
			return FormatError("callback capture %d is not a matching local-memory pointer", index+1)
		}
		offset := field.Offset + captureField.Offset
		if offset < 0 || offset > math.MaxInt16 {
			return FormatError("callback capture %d exceeds the BPF frame addressing range", index+1)
		}
		registerIndex := signatureArgumentRegisterCount(plan.Target.Signature) + index
		if registerIndex >= len(registers) {
			return FormatError("callback capture %d has no ABI register", index+1)
		}
		// R1 may already contain the callback's first source argument. Use the
		// return/scratch register while walking the captured function-value frame
		// so loading captures cannot overwrite arguments prepared for the call.
		b.emit(asm.LoadMem(asm.R0, asm.R10, b.argumentFramePointer, asm.DWord))
		if offset != 0 {
			b.emit(asm.Add.Imm(asm.R0, int32(offset)))
		}
		b.emit(asm.LoadMem(registers[registerIndex], asm.R0, 0, asm.DWord))
	}
	if err := b.emitSubprogramCall(symbol); err != nil {
		return err
	}
	if plan.Target.Signature.Results().Len() == 1 {
		resultType := plan.Target.Signature.Results().At(0).Type()
		if !isScalar(resultType) || !types.AssignableTo(resultType, call.Type) {
			return FormatError("callback result must be an assignable scalar")
		}
		if err := b.storeIR(call.ID, currentBPF.Subprogram.ResultRegister); err != nil {
			return err
		}
	}
	return nil
}

func (b *backend) lowerAsyncCall(launch *InstructionIR) error {
	site := b.async.ByLaunchIR[launch]
	scratch, hasScratch := b.asyncScratch[launch]
	if site == nil || !hasScratch || !b.asyncFailureFlag {
		return FormatError("asynchronous launch has incomplete admission state")
	}
	done := b.newLabel("async_done")
	if b.entry {
		b.emit(asm.LoadMem(asm.R0, asm.R10, b.asyncFailureOffset, asm.Word))
	} else {
		b.emit(
			asm.LoadMem(asm.R0, asm.R10, b.asyncFailurePointer, asm.DWord),
			asm.JEq.Imm(asm.R0, 0, done),
			asm.LoadMem(asm.R0, asm.R0, 0, asm.Word),
		)
	}
	b.emit(asm.JNE.Imm(asm.R0, 0, done))

	// Snapshot all arguments before looking for a work item. The callback never
	// observes packet context or caller stack memory.
	for index, argument := range site.Arguments {
		// Captures name the closure's local allocation, whose backend location is
		// its planned local storage rather than a scalar register or spill slot.
		// Load through the MIR location planner before reading the captured scalar.
		load := b.loadValueIR
		if argument.Capture {
			load = b.loadIR
		}
		if err := load(argument.ValueID, asm.R0); err != nil {
			return err
		}
		if argument.Capture {
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, b.scalarSize(argument.Typ)))
		}
		b.normalize(asm.R0, argument.Typ)
		b.emit(asm.StoreMem(asm.R10, scratch.arguments[index], asm.R0, b.scalarSize(argument.Typ)))
	}

	for slot := 0; slot < asyncWorkItemCount; slot++ {
		next := b.newLabel("async_next_slot")
		initialize := b.newLabel("async_initialize")
		idle := b.newLabel("async_idle")
		reserved := b.newLabel("async_reserved")
		initFailed := b.newLabel("async_init_failed")
		startFailed := b.newLabel("async_start_failed")
		b.emit(
			asm.StoreImm(asm.R10, scratch.key, int64(slot), asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference(site.MapName),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(scratch.key)),
			kernelHelperInstruction(asm.FnMapLookupElem),
			asm.JEq.Imm(asm.R0, 0, next),
			asm.StoreMem(asm.R10, scratch.value, asm.R0, asm.DWord),
			asm.Mov.Reg(asm.R1, asm.R0),
			asm.LoadMem(asm.R0, asm.R1, asyncStateOffset, asm.Word),
			asm.JEq.Imm(asm.R0, asyncStateUninitialized, initialize),
			asm.JEq.Imm(asm.R0, asyncStateIdle, idle),
			asm.Ja.Label(next),
		)
		b.mark(idle)
		b.emit(
			asm.Mov.Imm(asm.R0, asyncStateIdle),
			asm.Mov.Imm(asm.R2, asyncStateBusy),
			asyncCompareAndSwapInstruction(asm.R1, asm.R2, asm.Word, asyncStateOffset),
			asm.JEq.Imm(asm.R0, asyncStateIdle, reserved),
			asm.Ja.Label(next),
		)
		b.mark(initialize)
		callbackPointer := asm.LoadImm(asm.R2, -1, asm.DWord)
		callbackPointer.Src = asm.PseudoFunc
		callbackPointer = callbackPointer.WithReference(site.CallbackSymbol)
		b.emit(
			asm.Mov.Imm(asm.R0, asyncStateUninitialized),
			asm.Mov.Imm(asm.R2, asyncStateInitializing),
			asyncCompareAndSwapInstruction(asm.R1, asm.R2, asm.Word, asyncStateOffset),
			asm.JNE.Imm(asm.R0, asyncStateUninitialized, next),
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			asm.LoadMapPtr(asm.R2, 0).WithReference(site.MapName),
			asm.Mov.Imm(asm.R3, 0),
			kfuncCall(bpfWQInitKfunc),
			asm.JNE.Imm(asm.R0, 0, initFailed),
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			callbackPointer,
			asm.Mov.Imm(asm.R3, 0),
			kfuncCall(bpfWQSetCallbackKfunc),
			asm.JNE.Imm(asm.R0, 0, initFailed),
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			asm.StoreImm(asm.R1, asyncStateOffset, asyncStateBusy, asm.Word),
			asm.Ja.Label(reserved),
		)
		b.mark(initFailed)
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			asm.StoreImm(asm.R1, asyncStateOffset, asyncStateDead, asm.Word),
		)
		b.markAsyncFailure()
		b.emit(asm.Ja.Label(done))

		b.mark(reserved)
		for index, argument := range site.Arguments {
			b.emit(
				asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
				asm.LoadMem(asm.R0, asm.R10, scratch.arguments[index], b.scalarSize(argument.Typ)),
				asm.StoreMem(asm.R1, argument.Offset, asm.R0, b.scalarSize(argument.Typ)),
			)
		}
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			asm.Mov.Imm(asm.R2, 0),
			kfuncCall(bpfWQStartKfunc),
			asm.JNE.Imm(asm.R0, 0, startFailed),
			asm.Ja.Label(done),
		)
		b.mark(startFailed)
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			asm.StoreImm(asm.R1, asyncStateOffset, asyncStateIdle, asm.Word),
		)
		b.markAsyncFailure()
		b.emit(asm.Ja.Label(done))
		b.mark(next)
	}
	b.markAsyncFailure()
	b.mark(done)
	return nil
}

func (b *backend) lowerAsyncTimerCall(call *InstructionIR, site *asyncSite) error {
	scratch, hasScratch := b.asyncTimerScratch[call]
	if site == nil || site.Kind != asyncTimerSite || !hasScratch || !b.asyncFailureFlag {
		return FormatError("time.AfterFunc has incomplete timer admission state")
	}
	done := b.newLabel("timer_done")
	if b.entry {
		b.emit(asm.LoadMem(asm.R0, asm.R10, b.asyncFailureOffset, asm.Word))
	} else {
		b.emit(
			asm.LoadMem(asm.R0, asm.R10, b.asyncFailurePointer, asm.DWord),
			asm.JEq.Imm(asm.R0, 0, done),
			asm.LoadMem(asm.R0, asm.R0, 0, asm.Word),
		)
	}
	b.emit(asm.JNE.Imm(asm.R0, 0, done))

	for slot := 0; slot < asyncWorkItemCount; slot++ {
		next := b.newLabel("timer_next_slot")
		initialize := b.newLabel("timer_initialize")
		idle := b.newLabel("timer_idle")
		reserved := b.newLabel("timer_reserved")
		initFailed := b.newLabel("timer_init_failed")
		startFailed := b.newLabel("timer_start_failed")
		callbackPointer := asm.LoadImm(asm.R2, -1, asm.DWord)
		callbackPointer.Src = asm.PseudoFunc
		callbackPointer = callbackPointer.WithReference(site.CallbackSymbol)

		b.emit(
			asm.StoreImm(asm.R10, scratch.key, int64(slot), asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference(site.MapName),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(scratch.key)),
			kernelHelperInstruction(asm.FnMapLookupElem),
			asm.JEq.Imm(asm.R0, 0, next),
			asm.StoreMem(asm.R10, scratch.value, asm.R0, asm.DWord),
			asm.Mov.Reg(asm.R1, asm.R0),
			asm.LoadMem(asm.R0, asm.R1, asyncStateOffset, asm.Word),
			asm.JEq.Imm(asm.R0, asyncStateUninitialized, initialize),
			asm.JEq.Imm(asm.R0, asyncStateIdle, idle),
			asm.Ja.Label(next),
		)
		b.mark(idle)
		b.emit(
			asm.Mov.Imm(asm.R0, asyncStateIdle),
			asm.Mov.Imm(asm.R2, asyncStateBusy),
			asyncCompareAndSwapInstruction(asm.R1, asm.R2, asm.Word, asyncStateOffset),
			asm.JEq.Imm(asm.R0, asyncStateIdle, reserved),
			asm.Ja.Label(next),
		)
		b.mark(initialize)
		b.emit(
			asm.Mov.Imm(asm.R0, asyncStateUninitialized),
			asm.Mov.Imm(asm.R2, asyncStateInitializing),
			asyncCompareAndSwapInstruction(asm.R1, asm.R2, asm.Word, asyncStateOffset),
			asm.JNE.Imm(asm.R0, asyncStateUninitialized, next),
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			asm.LoadMapPtr(asm.R2, 0).WithReference(site.MapName),
			asm.Mov.Imm(asm.R3, 1), // CLOCK_MONOTONIC
			kernelHelperInstruction(asm.FnTimerInit),
			asm.JNE.Imm(asm.R0, 0, initFailed),
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			callbackPointer,
			kernelHelperInstruction(asm.FnTimerSetCallback),
			asm.JNE.Imm(asm.R0, 0, initFailed),
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			asm.StoreImm(asm.R1, asyncStateOffset, asyncStateBusy, asm.Word),
			asm.Ja.Label(reserved),
		)
		b.mark(initFailed)
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			asm.StoreImm(asm.R1, asyncStateOffset, asyncStateDead, asm.Word),
		)
		b.markAsyncFailure()
		b.emit(asm.Ja.Label(done))

		b.mark(reserved)
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			asm.LoadImm(asm.R2, site.DelayNanos, asm.DWord),
			asm.Mov.Imm(asm.R3, 0),
			kernelHelperInstruction(asm.FnTimerStart),
			asm.JNE.Imm(asm.R0, 0, startFailed),
			asm.Ja.Label(done),
		)
		b.mark(startFailed)
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, scratch.value, asm.DWord),
			asm.StoreImm(asm.R1, asyncStateOffset, asyncStateIdle, asm.Word),
		)
		b.markAsyncFailure()
		b.emit(asm.Ja.Label(done))
		b.mark(next)
	}
	b.markAsyncFailure()
	b.mark(done)
	return nil
}

func (b *backend) markAsyncFailure() {
	if b.entry {
		b.emit(asm.StoreImm(asm.R10, b.asyncFailureOffset, 1, asm.Word))
		return
	}
	done := b.newLabel("async_failure_pointer_nil")
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, b.asyncFailurePointer, asm.DWord),
		asm.JEq.Imm(asm.R0, 0, done),
		asm.StoreImm(asm.R0, 0, 1, asm.Word),
	)
	b.mark(done)
}

func (b *backend) loadAsyncFailurePointer(register asm.Register) {
	if b.entry {
		b.emit(asm.Mov.Reg(register, asm.R10), asm.Add.Imm(register, int32(b.asyncFailureOffset)))
		return
	}
	b.emit(asm.LoadMem(register, asm.R10, b.asyncFailurePointer, asm.DWord))
}

type staticInterfaceTargetIR struct {
	function      *FunctionIR
	concreteType  types.Type
	payloadInSlot bool
}

func lowerInterfaceValueHasResolvedCallTargetsIR(function *FunctionIR, boxed *InstructionIR) bool {
	if function == nil || boxed == nil || boxed.Operation != IROpMakeInterface || boxed.ID == NoValue || len(boxed.Args) != 1 {
		return false
	}
	concrete := function.Value(boxed.Args[0])
	if concrete == nil || !supportedInterfaceConcreteValue(concrete.Type) {
		return false
	}
	return lowerResolvedInterfaceUsesIR(function, boxed.ID, make(map[ValueID]bool))
}

func lowerResolvedInterfaceUsesIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool) bool {
	if function == nil || id == NoValue || visiting[id] {
		return false
	}
	value := function.Value(id)
	if value == nil || len(value.Users) == 0 {
		return false
	}
	visiting[id] = true
	defer delete(visiting, id)
	for _, user := range value.Users {
		if user == nil {
			return false
		}
		switch user.Operation {
		case IROpPhi:
			containsValue := false
			for _, edge := range user.PhiEdges {
				containsValue = containsValue || edge.Value == id
			}
			if !containsValue || !isInterfaceType(user.Type) || !lowerResolvedInterfaceUsesIR(function, user.ID, visiting) {
				return false
			}
		case IROpChangeInterface:
			if !lowerResolvedInterfaceUsesIR(function, user.ID, visiting) {
				return false
			}
		case IROpCall:
			call := user.Call
			if call == nil || !call.IsInvoke || call.Value != id || len(call.StaticTargets) == 0 || len(call.ExternalTargets) != 0 {
				return false
			}
			seen := make(map[*FunctionIR]bool, len(call.StaticTargets))
			for _, edge := range function.Calls {
				if edge == nil || edge.CallSite != user || edge.Kind != CallInterface {
					continue
				}
				if edge.External || edge.Callee == nil || seen[edge.Callee] {
					return false
				}
				listed := false
				for _, target := range call.StaticTargets {
					if target == edge.Callee {
						listed = true
						break
					}
				}
				if !listed {
					return false
				}
				seen[edge.Callee] = true
			}
			if len(seen) != len(call.StaticTargets) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func (b *backend) lowerStaticInterfaceCallIR(callIR *InstructionIR) error {
	if callIR == nil || callIR.Call == nil || !callIR.Call.IsInvoke {
		return FormatError("interface call is missing from module IR")
	}
	if len(callIR.Call.StaticTargets) == 0 || len(callIR.Call.ExternalTargets) != 0 {
		return FormatError("interface call does not have a closed in-module target set")
	}
	edges := make(map[*FunctionIR]*CallEdgeIR, len(callIR.Call.StaticTargets))
	for _, edge := range b.irFunction.Calls {
		if edge == nil || edge.CallSite != callIR || edge.Kind != CallInterface {
			continue
		}
		if edge.External || edge.Callee == nil {
			return FormatError("interface call has an external or missing IR target")
		}
		if _, duplicate := edges[edge.Callee]; duplicate {
			return FormatError("interface call has duplicate IR edges for %s", qualifiedFunctionIR(edge.Callee))
		}
		edges[edge.Callee] = edge
	}

	// StaticTargets is the call's canonical, deterministic dispatch set. Join
	// each target to its CallEdgeIR for the receiver ValueID and ABI arguments.
	targets := make([]staticInterfaceTargetIR, 0, len(callIR.Call.StaticTargets))
	for _, target := range callIR.Call.StaticTargets {
		if target == nil || target.Signature == nil {
			return FormatError("interface call has a target without a complete signature")
		}
		edge := edges[target]
		if edge == nil {
			return FormatError("interface target %s has no matching IR call edge", qualifiedFunctionIR(target))
		}
		delete(edges, target)
		receiver := target.Signature.Recv()
		if receiver == nil || len(edge.Arguments) != len(callIR.Call.Args)+1 {
			return FormatError("interface target %s has incomplete IR receiver arguments", qualifiedFunctionIR(target))
		}
		for index, argument := range callIR.Call.Args {
			if edge.Arguments[index+1] != argument {
				return FormatError("interface target %s has mismatched IR argument %d", qualifiedFunctionIR(target), index+1)
			}
		}
		receiverValue := b.irFunction.Value(edge.Arguments[0])
		if receiverValue == nil {
			return FormatError("interface target %s has a missing IR receiver", qualifiedFunctionIR(target))
		}
		targets = append(targets, staticInterfaceTargetIR{
			function: target, concreteType: receiver.Type(), payloadInSlot: isInterfaceType(receiverValue.Type),
		})
	}
	if len(edges) != 0 {
		return FormatError("interface call has IR edges outside its static target set")
	}
	if len(targets) == 1 {
		return b.lowerStaticInterfaceTargetIR(callIR, targets[0])
	}
	phi := functionValuePhiIR(b.irFunction, callIR.Call.Value)
	if phi == nil {
		return FormatError("multi-target interface dispatch requires a concrete-type Phi")
	}
	tagOffset, ok := b.interfaceTagSlotsIR[phi]
	if !ok {
		return FormatError("multi-target interface dispatch has no type-tag slot")
	}
	targetLabels := make([]string, len(targets))
	targetTags := make([]int, len(targets))
	usedTags := make(map[int]bool, len(targets))
	for index, target := range targets {
		tag := -1
		for _, edge := range phi.PhiEdges {
			candidateTag, tagged := staticInterfacePhiTagIndexIR(b.irFunction, phi, edge.Value)
			candidate := b.irFunction.Value(edge.Value)
			if !tagged || candidate == nil || candidate.Def == nil || len(candidate.Def.Args) != 1 {
				return FormatError("interface phi has an incomplete concrete-type tag")
			}
			concrete := b.irFunction.Value(candidate.Def.Args[0])
			if concrete != nil && types.Identical(types.Unalias(concrete.Type), types.Unalias(target.concreteType)) {
				tag = candidateTag
				break
			}
		}
		if tag < 0 || tag >= len(targets) || usedTags[tag] {
			return FormatError("interface target %s has no unique concrete-type tag", qualifiedFunctionIR(target.function))
		}
		targetTags[index] = tag
		usedTags[tag] = true
		targetLabels[index] = b.newLabel("interface_target")
	}
	if len(usedTags) != len(targets) {
		return FormatError("interface dispatch tags do not cover the complete static target set")
	}
	done := b.newLabel("interface_done")
	b.emit(asm.LoadMem(asm.R0, asm.R10, tagOffset, asm.Byte))
	lastTag := len(targets) - 1
	lastTarget := -1
	for index, tag := range targetTags {
		if tag == lastTag {
			lastTarget = index
			continue
		}
		b.emit(asm.JEq.Imm(asm.R0, int32(tag), targetLabels[index]))
	}
	if lastTarget < 0 {
		return FormatError("interface dispatch is missing its final concrete-type tag")
	}
	b.emit(asm.Ja.Label(targetLabels[lastTarget]))
	for index, target := range targets {
		b.mark(targetLabels[index])
		if err := b.lowerStaticInterfaceTargetIR(callIR, target); err != nil {
			return err
		}
		if index != len(targets)-1 {
			b.emit(asm.Ja.Label(done))
		}
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerStaticInterfaceTargetIR(callSiteIR *InstructionIR, target staticInterfaceTargetIR) error {
	if callSiteIR == nil || callSiteIR.Call == nil || target.function == nil {
		return FormatError("interface call target is missing from module IR")
	}
	calleeIR := target.function
	callSitePlan, planned := b.plannedCallSiteIR(callSiteIR, calleeIR)
	if !planned {
		return FormatError("interface call to %s has no pre-codegen CallSitePlan", qualifiedFunctionIR(calleeIR))
	}
	argumentIDs := callSitePlan.Arguments
	if len(argumentIDs) != len(callSiteIR.Call.Args)+1 {
		return FormatError("interface receiver or arguments differ from the pre-codegen CallSitePlan for %s", qualifiedFunctionIR(calleeIR))
	}
	for index, argumentID := range callSiteIR.Call.Args {
		if argumentIDs[index+1] != argumentID {
			return FormatError("interface receiver or arguments differ from the pre-codegen CallSitePlan for %s", qualifiedFunctionIR(calleeIR))
		}
	}
	if err := validateCall(currentBPF.Subprogram, calleeIR.Signature, len(argumentIDs)); err != nil {
		return err
	}
	for index, argumentID := range argumentIDs {
		argument := b.irFunction.Value(argumentID)
		if argument == nil {
			return FormatError("interface call argument %d is missing from module IR", index+1)
		}
		parameterType := signatureArgumentType(calleeIR.Signature, index)
		argumentType := argument.Type
		if index == 0 && target.payloadInSlot {
			argumentType = target.concreteType
		}
		if parameterType == nil || !types.AssignableTo(argumentType, parameterType) {
			return FormatError("interface method argument %d is not assignable to %s", index+1, parameterType)
		}
	}
	if frame, ok := b.callFrameIR(callSiteIR, calleeIR); ok && frame.layout.Kind == FrameABI {
		overrides := make(map[int]types.Type)
		if target.payloadInSlot {
			overrides[0] = target.concreteType
		}
		return b.lowerFrameCall(callSiteIR, calleeIR, callSitePlan.Arguments, callSitePlan.Captures, callSiteIR.ID, overrides)
	}
	indirectResult := subprogramUsesIndirectResult(calleeIR.Signature)
	argumentOffset := 0
	if indirectResult {
		argumentOffset = 1
	}
	passesAsyncFailure := b.asyncFailureFunctionsIR[calleeIR]
	registerCount := signatureArgumentRegisterCount(calleeIR.Signature) + argumentOffset
	if passesAsyncFailure {
		registerCount++
	}
	registers, err := currentBPF.Subprogram.Arguments(registerCount)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Subprogram); err != nil {
		return err
	}
	symbol, ok := b.callSymbolsIR[calleeIR]
	if !ok {
		return FormatError("concrete interface method was not added to the compilation unit")
	}
	if indirectResult {
		_ = b.loadIR(callSiteIR.ID, registers[0])
	}
	for index, argumentID := range argumentIDs {
		registerOffset, err := signatureArgumentRegisterOffset(calleeIR.Signature, index)
		if err != nil {
			return err
		}
		registerIndex := registerOffset + argumentOffset
		register := registers[registerIndex]
		_ = b.loadIR(argumentID, register)
		parameterType := signatureArgumentType(calleeIR.Signature, index)
		if index == 0 && target.payloadInSlot {
			b.normalize(register, target.concreteType)
		} else if isScalar(parameterType) {
			b.normalize(register, parameterType)
		} else if supportedSliceParameterType(parameterType) {
			if err := b.loadSliceDescriptorIR(argumentID, "len", registers[registerIndex+1]); err != nil {
				return err
			}
			if err := b.loadSliceDescriptorIR(argumentID, "cap", registers[registerIndex+2]); err != nil {
				return err
			}
		}
	}
	if passesAsyncFailure {
		b.loadAsyncFailurePointer(registers[registerCount-1])
	}
	if err := b.emitSubprogramCall(symbol); err != nil {
		return err
	}
	if calleeIR.Signature.Results().Len() == 1 && !indirectResult {
		_ = b.storeIR(callSiteIR.ID, currentBPF.Subprogram.ResultRegister)
	}
	return nil
}

func (b *backend) lowerBuiltinLenCap(call *InstructionIR, name string) error {
	if call == nil || call.Call == nil || len(call.Call.Args) != 1 {
		return FormatError("built-in %s has an invalid argument count", name)
	}
	value := b.irFunction.Value(call.Call.Args[0])
	if value == nil {
		return FormatError("built-in %s argument is missing from module IR", name)
	}
	if isProgramArrayType(value.Type, b.packagePath) {
		global := value.Global
		if global == nil && b.goMaps != nil && b.goMaps.persistent != nil {
			global = persistentGlobalForValueIR(b.goMaps.persistent, b.irFunction, value.ID)
		}
		if global == nil {
			return FormatError("ProgramArray length requires a static package declaration")
		}
		resource, ok := b.mapResources[global.Name]
		if !ok || resource.Kind != ebpf.ProgramArray {
			return FormatError("ProgramArray length has no discovered map resource")
		}
		b.emit(asm.LoadImm(asm.R0, int64(resource.MaxEntries), asm.DWord))
		b.normalize(asm.R0, call.Type)
		_ = b.storeIR(call.ID, asm.R0)
		return nil
	}
	if value.Kind == ValGlobal && isMapDescriptorIR(value.Global, b.packagePath) {
		if kind, ok := mapResourceTypeForGlobal(value.Global, b.packagePath); ok && (kind.Kind == ebpf.Array || kind.Kind == ebpf.PerCPUArray) {
			resource, exists := b.mapResources[value.Global.Name]
			if !exists || resource.Kind != kind.Kind {
				return FormatError("array map length has no discovered map resource")
			}
			b.emit(asm.LoadImm(asm.R0, int64(resource.MaxEntries), asm.DWord))
			b.normalize(asm.R0, call.Type)
			_ = b.storeIR(call.ID, asm.R0)
			return nil
		}
	}
	if isChannelType(value.Type) {
		return b.lowerChannelLenCap(call, name)
	}
	if _, ok := types.Unalias(value.Type).Underlying().(*types.Map); ok {
		if name != "len" {
			return FormatError("built-in cap is not defined for map values")
		}
		if b.goMaps == nil || !b.goMaps.supportsCallIR(call) {
			return FormatError("built-in len call is missing from module IR")
		}
		return b.lowerGoMapCallIR(call, "len", b.goMapScratchIR[call])
	}
	length, ok := staticSequenceLengthIR(b.irFunction, value, name)
	if ok {
		b.emit(asm.LoadImm(asm.R0, length, asm.DWord))
		b.normalize(asm.R0, call.Type)
		_ = b.storeIR(call.ID, asm.R0)
		return nil
	}
	if isStringType(value.Type) && name == "len" {
		if err := b.loadStringLength(value, asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, call.Type)
		_ = b.storeIR(call.ID, asm.R0)
		return nil
	}
	if _, info, isROSlice := rodataSliceGlobalForValueIR(b.irFunction, value, b.globals); isROSlice {
		b.emit(asm.LoadImm(asm.R0, info.Length, asm.DWord))
		b.normalize(asm.R0, call.Type)
		_ = b.storeIR(call.ID, asm.R0)
		return nil
	}
	if _, ssInfo, isROStrSlice := rodataStringSliceGlobalForValueIR(b.irFunction, value, b.globals); isROStrSlice {
		b.emit(asm.LoadImm(asm.R0, int64(len(ssInfo.Elems)), asm.DWord))
		b.normalize(asm.R0, call.Type)
		_ = b.storeIR(call.ID, asm.R0)
		return nil
	}
	if _, hasDescriptor := b.sliceLengthSlotsIR[value.ID]; !hasDescriptor {
		return FormatError("built-in %s requires a statically representable or proven bounded local slice", name)
	}
	slot, exists := b.sliceLengthSlotsIR[value.ID]
	if name == "cap" {
		slot, exists = b.sliceCapacitySlotsIR[value.ID]
	}
	if !exists {
		return FormatError("built-in %s has no bounded slice descriptor", name)
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, slot, asm.DWord))
	b.normalize(asm.R0, call.Type)
	_ = b.storeIR(call.ID, asm.R0)
	return nil
}

type lowerStaticAppendLayoutIR struct {
	base       staticSliceLayoutIR
	result     staticSliceLayoutIR
	fromSlice  bool
	source     staticSliceLayoutIR
	values     []ValueID
	appendSize int64
}

func staticAppendLayoutForLowerIR(function *FunctionIR, call *InstructionIR) (lowerStaticAppendLayoutIR, bool) {
	if function == nil || call == nil || call.Call == nil || call.Call.Builtin != "append" || len(call.Call.Args) == 0 {
		return lowerStaticAppendLayoutIR{}, false
	}
	base, ok := staticSliceLayoutOfIR(function, function.Value(call.Call.Args[0]), make(map[ValueID]bool))
	if !ok || (!isScalar(base.element) && !isDescriptorSliceElement(base.element)) {
		return lowerStaticAppendLayoutIR{}, false
	}
	appended := lowerStaticAppendLayoutIR{base: base, result: base}
	if len(call.Call.Args) == 1 {
		return appended, true
	}
	if len(call.Call.Args) == 2 {
		value := function.Value(call.Call.Args[1])
		if value == nil {
			return lowerStaticAppendLayoutIR{}, false
		}
		if sourceType, ok := types.Unalias(value.Type).Underlying().(*types.Slice); ok {
			source, ok := staticSliceLayoutOfIR(function, value, make(map[ValueID]bool))
			if !ok || !types.Identical(types.Unalias(sourceType.Elem()), types.Unalias(base.element)) {
				return lowerStaticAppendLayoutIR{}, false
			}
			appended.fromSlice = true
			appended.source = source
			appended.appendSize = source.length
		} else {
			appended.values = append(appended.values, call.Call.Args[1])
			appended.appendSize = 1
		}
	} else {
		appended.values = append(appended.values, call.Call.Args[1:]...)
		appended.appendSize = int64(len(appended.values))
	}
	for _, id := range appended.values {
		value := function.Value(id)
		if value == nil || !types.AssignableTo(value.Type, base.element) {
			return lowerStaticAppendLayoutIR{}, false
		}
	}
	if appended.appendSize < 0 || base.length > base.capacity-appended.appendSize {
		return lowerStaticAppendLayoutIR{}, false
	}
	appended.result.length += appended.appendSize
	return appended, true
}

func (b *backend) lowerBuiltinAppend(call *InstructionIR) error {
	appended, ok := staticAppendLayoutForLowerIR(b.irFunction, call)
	if !ok {
		if proof, proven := b.analysis.DynamicAppendBoundsIR[call]; proven {
			return b.lowerDynamicAppend(call, proof)
		}
		if handled, err := b.lowerZeroCapOrDeleteAppendIR(call); handled || err != nil {
			return err
		}
		return FormatError("built-in append requires fixed backing storage and a proven no-growth result")
	}
	stride := b.sizes.Sizeof(appended.base.element)
	if stride <= 0 || appended.base.length < 0 || appended.result.capacity < 0 {
		return FormatError("built-in append has an invalid fixed backing layout")
	}
	destinationOffset := appended.base.length * stride
	if destinationOffset < 0 || destinationOffset > math.MaxInt16 {
		return FormatError("built-in append destination exceeds the stack addressing range")
	}
	_ = b.loadIR(call.Call.Args[0], asm.R1)
	if appended.fromSlice {
		if appended.source.offset < 0 || appended.source.offset > math.MaxInt16 {
			return FormatError("built-in append source exceeds the stack addressing range")
		}
		_ = b.loadIR(call.Call.Args[1], asm.R2)
		backwards := false
		if appended.base.backing == appended.source.backing {
			destinationStart := appended.base.offset + appended.base.length
			backwards = destinationStart > appended.source.offset &&
				destinationStart < appended.source.offset+appended.source.length
		}
		for copied := int64(0); copied < appended.appendSize; copied++ {
			index := copied
			if backwards {
				index = appended.appendSize - copied - 1
			}
			sourceElementOffset := index * stride
			destinationElementOffset := destinationOffset + index*stride
			if sourceElementOffset < 0 || sourceElementOffset+stride > math.MaxInt16 ||
				destinationElementOffset < 0 || destinationElementOffset+stride > math.MaxInt16 {
				return FormatError("built-in append element exceeds the stack addressing range")
			}
			if isDescriptorSliceElement(appended.base.element) {
				b.emitDescriptorElementCopy(asm.R1, asm.R2, int16(destinationElementOffset), int16(sourceElementOffset), stride)
			} else {
				b.emit(
					asm.LoadMem(asm.R0, asm.R2, int16(sourceElementOffset), b.scalarSize(appended.base.element)),
					asm.StoreMem(asm.R1, int16(destinationElementOffset), asm.R0, b.scalarSize(appended.base.element)),
				)
			}
		}
	} else {
		for index, valueID := range appended.values {
			elementOffset := destinationOffset + int64(index)*stride
			if elementOffset < 0 || elementOffset+stride > math.MaxInt16 {
				return FormatError("built-in append element exceeds the stack addressing range")
			}
			if isDescriptorSliceElement(appended.base.element) {
				if err := b.emitDescriptorElementStore(asm.R1, int16(elementOffset), valueID, appended.base.element); err != nil {
					return err
				}
			} else {
				_ = b.loadIR(valueID, asm.R0)
				b.normalize(asm.R0, appended.base.element)
				b.emit(asm.StoreMem(asm.R1, int16(elementOffset), asm.R0, b.scalarSize(appended.base.element)))
			}
		}
	}
	_ = b.loadIR(call.Call.Args[0], asm.R0)
	_ = b.storeIR(call.ID, asm.R0)
	return nil
}

func (b *backend) lowerDynamicAppend(call *InstructionIR, proof dynamicAppendProofIR) error {
	if call == nil || call.Call == nil || proof.AppendSize <= 0 ||
		(!proof.FromSlice && !proof.FromString && len(call.Call.Args) != int(proof.AppendSize)+1) ||
		((proof.FromSlice || proof.FromString) && len(call.Call.Args) != 2) ||
		!proof.Base.Length.Min.IsInt64() || !proof.Base.Length.Max.IsInt64() {
		return FormatError("dynamic append has an invalid no-growth proof")
	}
	stride := b.sizes.Sizeof(proof.Base.Element)
	if stride <= 0 || (!isScalar(proof.Base.Element) && !isDescriptorSliceElement(proof.Base.Element)) {
		return FormatError("dynamic append requires scalar or descriptor elements with a supported stride")
	}
	lengthSlot, hasLength := b.sliceLengthSlotsIR[call.ID]
	capacitySlot, hasCapacity := b.sliceCapacitySlotsIR[call.ID]
	if !hasLength || !hasCapacity {
		return FormatError("dynamic append result has no slice descriptor slots")
	}
	base := call.Call.Args[0]
	minimum := proof.Base.Length.Min.Int64()
	maximum := proof.Base.Length.Max.Int64()
	if proof.NeedsCapCheck {
		maxAllowed := proof.Base.CapacityUpper - proof.AppendSize
		if maximum > maxAllowed {
			maximum = maxAllowed
		}
	}
	if minimum < 0 || maximum < minimum || maximum >= proof.Base.CapacityUpper ||
		maximum > math.MaxInt32 || stride > math.MaxInt16 ||
		(maximum+proof.AppendSize)*stride > math.MaxInt16 {
		return FormatError("dynamic append element offset exceeds the local stack addressing range")
	}
	if err := b.loadSliceDescriptorIR(base, "len", asm.R2); err != nil {
		return err
	}
	done := b.newLabel("append_done")
	if proof.NeedsCapCheck {
		if err := b.loadSliceDescriptorIR(base, "cap", asm.R0); err != nil {
			return err
		}
		b.emit(
			asm.Mov.Reg(asm.R4, asm.R2),
			asm.Add.Imm(asm.R4, int32(proof.AppendSize)),
			asm.JGT.Reg(asm.R4, asm.R0, done),
			asm.JGT.Imm(asm.R4, int32(proof.Base.CapacityUpper), done),
		)
	}
	_ = b.loadIR(base, asm.R1)
	if proof.FromSlice {
		_ = b.loadIR(call.Call.Args[1], asm.R3)
	}
	for length := minimum; length <= maximum; length++ {
		next := b.newLabel("append_next")
		b.emit(asm.JNE.Imm(asm.R2, int32(length), next))
		if proof.FromString {
			for index := int64(0); index < proof.AppendSize; index++ {
				destinationOffset := (length + index) * stride
				if destinationOffset < 0 || destinationOffset > math.MaxInt16 {
					return FormatError("dynamic append element exceeds the stack addressing range")
				}
				b.emit(asm.StoreImm(asm.R1, int16(destinationOffset), int64(proof.StringVal[index]), asm.Byte))
			}
		} else if proof.FromSlice {
			for index := int64(0); index < proof.AppendSize; index++ {
				sourceOffset := index * stride
				destinationOffset := (length + index) * stride
				if sourceOffset < 0 || sourceOffset+stride > math.MaxInt16 || destinationOffset < 0 || destinationOffset+stride > math.MaxInt16 {
					return FormatError("dynamic append element exceeds the stack addressing range")
				}
				if isDescriptorSliceElement(proof.Base.Element) {
					b.emitDescriptorElementCopy(asm.R1, asm.R3, int16(destinationOffset), int16(sourceOffset), stride)
				} else {
					b.emit(
						asm.LoadMem(asm.R0, asm.R3, int16(sourceOffset), b.scalarSize(proof.Base.Element)),
						asm.StoreMem(asm.R1, int16(destinationOffset), asm.R0, b.scalarSize(proof.Base.Element)),
					)
				}
			}
		} else {
			for index, valueID := range call.Call.Args[1:] {
				offset := (length + int64(index)) * stride
				if offset < 0 || offset+stride > math.MaxInt16 {
					return FormatError("dynamic append element exceeds the stack addressing range")
				}
				if isDescriptorSliceElement(proof.Base.Element) {
					if err := b.emitDescriptorElementStore(asm.R1, int16(offset), valueID, proof.Base.Element); err != nil {
						return err
					}
				} else {
					_ = b.loadIR(valueID, asm.R0)
					b.normalize(asm.R0, proof.Base.Element)
					b.emit(asm.StoreMem(asm.R1, int16(offset), asm.R0, b.scalarSize(proof.Base.Element)))
				}
			}
		}
		b.emit(asm.Ja.Label(done))
		b.mark(next)
	}
	// The analysis proves the runtime length is in the dispatched interval.
	// Keep a safe branch target if that invariant is ever broken by a later
	// frontend change; the source operation remains guarded by that proof.
	b.emit(asm.Ja.Label(done))
	b.mark(done)
	_ = b.loadIR(base, asm.R0)
	_ = b.storeIR(call.ID, asm.R0)
	if err := b.loadSliceDescriptorIR(base, "len", asm.R0); err != nil {
		return err
	}
	b.emit(asm.Add.Imm(asm.R0, int32(proof.AppendSize)), asm.StoreMem(asm.R10, lengthSlot, asm.R0, asm.DWord))
	if err := b.loadSliceDescriptorIR(base, "cap", asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, capacitySlot, asm.R0, asm.DWord))
	return nil
}

// isDescriptorSliceElement reports whether elem is string (16 B) or []byte (24 B),
// which are supported as pointer-safe scratchpad slice element descriptors.
func isDescriptorSliceElement(elem types.Type) bool {
	return isStringType(elem) || isByteSliceType(elem)
}

func (b *backend) emitDescriptorElementCopy(dstReg, srcReg asm.Register, dstOff, srcOff int16, stride int64) {
	for off := int64(0); off < stride; off += 8 {
		b.emit(
			asm.LoadMem(asm.R0, srcReg, srcOff+int16(off), asm.DWord),
			asm.StoreMem(dstReg, dstOff+int16(off), asm.R0, asm.DWord),
		)
	}
}

func (b *backend) emitDescriptorElementStore(dstReg asm.Register, dstOff int16, valID ValueID, elemType types.Type) error {
	val := b.irValue(valID)
	if val == nil {
		return FormatError("descriptor slice element value is missing from module IR")
	}
	if err := b.loadIR(valID, asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(dstReg, dstOff, asm.R0, asm.DWord))
	if isStringType(elemType) {
		if err := b.loadStringLength(val, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(dstReg, dstOff+8, asm.R0, asm.DWord))
		return nil
	}
	if err := b.loadSliceDescriptorIR(valID, "len", asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(dstReg, dstOff+8, asm.R0, asm.DWord))
	if err := b.loadSliceDescriptorIR(valID, "cap", asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(dstReg, dstOff+16, asm.R0, asm.DWord))
	return nil
}

func (b *backend) emitLocalStorageAddress(storage localStorage, dst asm.Register) {
	if storage.scratchMap != "" {
		b.emit(asm.LoadMem(dst, asm.R10, storage.scratchPointer, asm.DWord))
		if storage.scratchOffset != 0 {
			b.emit(asm.Add.Imm(dst, int32(storage.scratchOffset)))
		}
		return
	}
	b.emit(asm.Mov.Reg(dst, asm.R10), asm.Add.Imm(dst, int32(storage.offset)))
}

// lowerZeroCapOrDeleteAppendIR lowers two common Go stdlib append idioms:
//  1. Zero-cap cloning: append([]T(nil), s...) / append([]byte(""), s...) into
//     a pre-allocated backing buffer (b.makeSliceStorageIR or b.byteSliceStorageIR).
//  2. In-place shrinking slices.Delete: append(s[:i], s[j:]...) via a bounded
//     forward overlapping element move loop on s's existing backing.
func (b *backend) lowerZeroCapOrDeleteAppendIR(call *InstructionIR) (bool, error) {
	if call == nil || call.Call == nil || len(call.Call.Args) != 2 {
		return false, nil
	}
	sliceType, ok := types.Unalias(call.Type).Underlying().(*types.Slice)
	if !ok {
		return false, nil
	}
	elem := sliceType.Elem()
	stride := b.sizes.Sizeof(elem)
	if stride <= 0 || (!isScalar(elem) && !isDescriptorSliceElement(elem)) {
		return false, nil
	}
	dstVal := b.irValue(call.Call.Args[0])
	srcVal := b.irValue(call.Call.Args[1])
	if dstVal == nil || srcVal == nil {
		return false, nil
	}
	// Case 1: Zero-cap append into a fresh local/scratchpad backing.
	if backing, hasBacking := b.makeSliceStorageIR[call.ID]; hasBacking {
		maxElems := int64(backing.size) / stride
		if maxElems < 0 {
			return false, nil
		}
		b.emitLocalStorageAddress(backing, asm.R1)
		if err := b.loadIR(srcVal.ID, asm.R2); err != nil {
			return true, err
		}
		if isStringType(srcVal.Type) {
			if err := b.loadStringLength(srcVal, asm.R3); err != nil {
				return true, err
			}
		} else if err := b.loadSliceDescriptorIR(srcVal.ID, "len", asm.R3); err != nil {
			return true, err
		}
		b.emitBoundedElementMoveLoop(call.ID, "append_zcap", stride, maxElems, isDescriptorSliceElement(elem), elem)
		b.emitLocalStorageAddress(backing, asm.R0)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return true, err
		}
		if lengthSlot, ok := b.sliceLengthSlotsIR[call.ID]; ok {
			b.emit(asm.StoreMem(asm.R10, lengthSlot, asm.R3, asm.DWord))
		}
		if capSlot, ok := b.sliceCapacitySlotsIR[call.ID]; ok {
			b.emit(asm.StoreImm(asm.R10, capSlot, maxElems, asm.DWord))
		}
		return true, nil
	}
	// Case 2: In-place shrinking slices.Delete: append(s[:i], s[j:]...) sharing backing.
	dstSlice := dstVal.Def
	srcSlice := srcVal.Def
	if dstSlice != nil && dstSlice.Operation == IROpSlice &&
		srcSlice != nil && srcSlice.Operation == IROpSlice &&
		len(dstSlice.Args) >= 3 && len(srcSlice.Args) >= 3 &&
		dstSlice.Args[0] == srcSlice.Args[0] {
		maxElems := int64(256)
		if bound, bounded := boundedSliceLengthIR(b.irValue(dstSlice.Args[0]), b.analysis, make(map[*ValueIR]bool)); bounded && bound >= 0 && bound < maxElems {
			maxElems = bound
		}
		if err := b.loadIR(dstVal.ID, asm.R1); err != nil {
			return true, err
		}
		if err := b.loadSliceDescriptorIR(dstVal.ID, "len", asm.R4); err != nil {
			return true, err
		}
		// Advance dst pointer by len(dst) * stride (clamped for verifier).
		lenOK := b.valueLabelIR(call.ID, "del_dstlen_ok")
		b.emit(
			asm.JLE.Imm(asm.R4, int32(maxElems), lenOK),
			asm.Mov.Imm(asm.R4, int32(maxElems)),
		)
		b.mark(lenOK)
		if stride > 1 {
			b.emit(asm.Mov.Reg(asm.R5, asm.R4), asm.Mul.Imm(asm.R5, int32(stride)), asm.Add.Reg(asm.R1, asm.R5))
		} else {
			b.emit(asm.Add.Reg(asm.R1, asm.R4))
		}
		if err := b.loadIR(srcVal.ID, asm.R2); err != nil {
			return true, err
		}
		if err := b.loadSliceDescriptorIR(srcVal.ID, "len", asm.R3); err != nil {
			return true, err
		}
		b.emitBoundedElementMoveLoop(call.ID, "append_del", stride, maxElems, isDescriptorSliceElement(elem), elem)
		if err := b.loadIR(dstVal.ID, asm.R0); err != nil {
			return true, err
		}
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return true, err
		}
		if lengthSlot, ok := b.sliceLengthSlotsIR[call.ID]; ok {
			if err := b.loadSliceDescriptorIR(dstVal.ID, "len", asm.R0); err != nil {
				return true, err
			}
			b.emit(asm.Add.Reg(asm.R0, asm.R3), asm.StoreMem(asm.R10, lengthSlot, asm.R0, asm.DWord))
		}
		if capSlot, ok := b.sliceCapacitySlotsIR[call.ID]; ok {
			if err := b.loadSliceDescriptorIR(dstVal.ID, "cap", asm.R0); err != nil {
				return true, err
			}
			b.emit(asm.StoreMem(asm.R10, capSlot, asm.R0, asm.DWord))
		}
		return true, nil
	}
	return false, nil
}

// emitBoundedElementMoveLoop emits a verifier-safe forward loop copying
// min(R3, maxElems) elements of size stride from R2 to R1. Preserves R3 (clamped count).
func (b *backend) emitBoundedElementMoveLoop(id ValueID, prefix string, stride, maxElems int64, isDesc bool, elem types.Type) {
	done := b.valueLabelIR(id, prefix+"_done")
	lenOK := b.valueLabelIR(id, prefix+"_len_ok")
	loop := b.valueLabelIR(id, prefix+"_loop")
	b.emit(
		asm.JSLE.Imm(asm.R3, 0, done),
		asm.JLE.Imm(asm.R3, int32(maxElems), lenOK),
		asm.Mov.Imm(asm.R3, int32(maxElems)),
	)
	b.mark(lenOK)
	b.emit(asm.Mov.Imm(asm.R4, 0))
	b.mark(loop)
	b.emit(
		asm.JGE.Reg(asm.R4, asm.R3, done),
		asm.JGE.Imm(asm.R4, int32(maxElems), done),
	)
	if isDesc {
		b.emitDescriptorElementCopy(asm.R1, asm.R2, 0, 0, stride)
	} else {
		b.emit(
			asm.LoadMem(asm.R0, asm.R2, 0, b.scalarSize(elem)),
			asm.StoreMem(asm.R1, 0, asm.R0, b.scalarSize(elem)),
		)
	}
	b.emit(
		asm.Add.Imm(asm.R1, int32(stride)),
		asm.Add.Imm(asm.R2, int32(stride)),
		asm.Add.Imm(asm.R4, 1),
		asm.Ja.Label(loop),
	)
	b.mark(done)
}

// lowerDescriptorSliceCopyIR lowers copy(dst, src) for []string (16 B) and
// [][]byte (24 B) scratchpad slices using a verifier-safe bounded loop.
func (b *backend) lowerDescriptorSliceCopyIR(call *InstructionIR) (bool, error) {
	if call == nil || call.Call == nil || len(call.Call.Args) != 2 {
		return false, nil
	}
	dstVal := b.irValue(call.Call.Args[0])
	srcVal := b.irValue(call.Call.Args[1])
	if dstVal == nil || srcVal == nil {
		return false, nil
	}
	dstType, ok := types.Unalias(dstVal.Type).Underlying().(*types.Slice)
	if !ok || !isDescriptorSliceElement(dstType.Elem()) {
		return false, nil
	}
	elem := dstType.Elem()
	stride := b.sizes.Sizeof(elem)
	maxElems := int64(256)
	if bound, bounded := boundedSliceLengthIR(dstVal, b.analysis, make(map[*ValueIR]bool)); bounded && bound >= 0 && bound < maxElems {
		maxElems = bound
	}
	if bound, bounded := boundedSliceLengthIR(srcVal, b.analysis, make(map[*ValueIR]bool)); bounded && bound >= 0 && bound < maxElems {
		maxElems = bound
	}
	if err := b.loadIR(dstVal.ID, asm.R1); err != nil {
		return true, err
	}
	if err := b.loadIR(srcVal.ID, asm.R2); err != nil {
		return true, err
	}
	if err := b.loadSliceDescriptorIR(dstVal.ID, "len", asm.R3); err != nil {
		return true, err
	}
	if err := b.loadSliceDescriptorIR(srcVal.ID, "len", asm.R5); err != nil {
		return true, err
	}
	minDone := b.valueLabelIR(call.ID, "dcopy_min_done")
	b.emit(
		asm.JLE.Reg(asm.R3, asm.R5, minDone),
		asm.Mov.Reg(asm.R3, asm.R5),
	)
	b.mark(minDone)
	b.emitBoundedElementMoveLoop(call.ID, "dcopy", stride, maxElems, true, elem)
	if call.ID != NoValue {
		if err := b.storeIR(call.ID, asm.R3); err != nil {
			return true, err
		}
	}
	return true, nil
}

// lowerDynamicSliceClearIR lowers clear(s) for dynamic-length, scratchpad, or
// descriptor ([]string / [][]byte) slices via a bounded zero-fill loop.
func (b *backend) lowerDynamicSliceClearIR(call *InstructionIR) (bool, error) {
	if call == nil || call.Call == nil || len(call.Call.Args) != 1 {
		return false, nil
	}
	arg := b.irValue(call.Call.Args[0])
	if arg == nil {
		return false, nil
	}
	sliceType, ok := types.Unalias(arg.Type).Underlying().(*types.Slice)
	if !ok {
		return false, nil
	}
	elem := sliceType.Elem()
	stride := b.sizes.Sizeof(elem)
	if stride <= 0 {
		return true, nil
	}
	// Only intercept when static clear won't handle it (descriptor elements or dynamic length slot).
	_, hasDynLen := b.sliceLengthSlotsIR[arg.ID]
	_, hasMakeBacking := b.makeSliceStorageIR[arg.ID]
	if !isDescriptorSliceElement(elem) && !hasDynLen && !hasMakeBacking {
		return false, nil
	}
	if _, static := staticSliceLayoutOfIR(b.irFunction, arg, make(map[ValueID]bool)); static && !isDescriptorSliceElement(elem) {
		return false, nil
	}
	maxElems := int64(256)
	if bound, bounded := boundedSliceLengthIR(arg, b.analysis, make(map[*ValueIR]bool)); bounded && bound >= 0 && bound < maxElems {
		maxElems = bound
	}
	if backing, ok := b.makeSliceStorageIR[arg.ID]; ok {
		if capElems := int64(backing.size) / stride; capElems >= 0 && capElems < maxElems {
			maxElems = capElems
		}
	}
	if err := b.loadIR(arg.ID, asm.R1); err != nil {
		return true, err
	}
	if err := b.loadSliceDescriptorIR(arg.ID, "len", asm.R2); err != nil {
		return true, err
	}
	done := b.valueLabelIR(call.ID, "clear_done")
	lenOK := b.valueLabelIR(call.ID, "clear_len_ok")
	loop := b.valueLabelIR(call.ID, "clear_loop")
	b.emit(
		asm.JSLE.Imm(asm.R2, 0, done),
		asm.JLE.Imm(asm.R2, int32(maxElems), lenOK),
		asm.Mov.Imm(asm.R2, int32(maxElems)),
	)
	b.mark(lenOK)
	b.emit(asm.Mov.Imm(asm.R3, 0))
	b.mark(loop)
	b.emit(
		asm.JGE.Reg(asm.R3, asm.R2, done),
		asm.JGE.Imm(asm.R3, int32(maxElems), done),
	)
	for off := int64(0); off < stride; {
		width, step := largestAlignedChunk(int(stride-off), int(off))
		b.emit(asm.StoreImm(asm.R1, int16(off), 0, width))
		off += int64(step)
	}
	b.emit(
		asm.Add.Imm(asm.R1, int32(stride)),
		asm.Add.Imm(asm.R3, 1),
		asm.Ja.Label(loop),
	)
	b.mark(done)
	return true, nil
}

// matchByteSwapIR recognizes canonical 16-, 32-, and 64-bit byte-reversal
// OR-trees (and butterfly shifts such as math/bits.ReverseBytes{16,32,64}) in
// MIR regardless of package origin using exact byte-lane provenance evaluation.
func matchByteSwapIR(fn *FunctionIR, op *InstructionIR) (*ValueIR, int, bool) {
	if fn == nil || op == nil || op.Operation != IROpBinOp || op.Token != token.OR || !isInteger(op.Type) {
		return nil, 0, false
	}
	width := scalarWidth(op.Type)
	if width != 16 && width != 32 && width != 64 {
		return nil, 0, false
	}
	if isSigned(op.Type) {
		return nil, 0, false
	}
	numBytes := width / 8
	var root *ValueIR
	const (
		laneZero    int8 = -2
		laneUnknown int8 = -1
	)
	var eval func(id ValueID, depth int) ([8]int8, bool)
	eval = func(id ValueID, depth int) ([8]int8, bool) {
		var lanes [8]int8
		for i := range lanes {
			lanes[i] = laneZero
		}
		if depth > 16 {
			return lanes, false
		}
		v := fn.Value(id)
		if v == nil || !isInteger(v.Type) || isSigned(v.Type) || scalarWidth(v.Type) != width {
			return lanes, false
		}
		if v.Def != nil && v.Def.Operation == IROpBinOp && len(v.Def.Args) == 2 {
			switch v.Def.Token {
			case token.OR:
				l, lok := eval(v.Def.Args[0], depth+1)
				if !lok {
					return lanes, false
				}
				r, rok := eval(v.Def.Args[1], depth+1)
				if !rok {
					return lanes, false
				}
				for i := 0; i < numBytes; i++ {
					switch {
					case l[i] == laneZero:
						lanes[i] = r[i]
					case r[i] == laneZero:
						lanes[i] = l[i]
					case l[i] == r[i] && l[i] >= 0:
						lanes[i] = l[i]
					default:
						return lanes, false
					}
				}
				return lanes, true
			case token.AND:
				var exprID ValueID
				var mask uint64
				if c, ok := constantInt64ValueIR(fn.Value(v.Def.Args[1])); ok {
					exprID, mask = v.Def.Args[0], uint64(c)
				} else if c, ok := constantInt64ValueIR(fn.Value(v.Def.Args[0])); ok {
					exprID, mask = v.Def.Args[1], uint64(c)
				} else {
					return lanes, false
				}
				sub, ok := eval(exprID, depth+1)
				if !ok {
					return lanes, false
				}
				for i := 0; i < numBytes; i++ {
					b := (mask >> (8 * i)) & 0xff
					switch b {
					case 0xff:
						lanes[i] = sub[i]
					case 0x00:
						lanes[i] = laneZero
					default:
						if sub[i] == laneZero {
							lanes[i] = laneZero
						} else {
							return lanes, false
						}
					}
				}
				return lanes, true
			case token.SHL, token.SHR:
				shift, ok := constantInt64ValueIR(fn.Value(v.Def.Args[1]))
				if !ok || shift < 0 || shift%8 != 0 || shift >= int64(width) {
					return lanes, false
				}
				sub, ok := eval(v.Def.Args[0], depth+1)
				if !ok {
					return lanes, false
				}
				byteShift := int(shift / 8)
				if v.Def.Token == token.SHL {
					for i := 0; i < numBytes; i++ {
						if i >= byteShift {
							lanes[i] = sub[i-byteShift]
						} else {
							lanes[i] = laneZero
						}
					}
				} else {
					for i := 0; i < numBytes; i++ {
						if i+byteShift < numBytes {
							lanes[i] = sub[i+byteShift]
						} else {
							lanes[i] = laneZero
						}
					}
				}
				return lanes, true
			}
		}
		if root == nil {
			root = v
		} else if root.ID != v.ID {
			return lanes, false
		}
		for i := 0; i < numBytes; i++ {
			lanes[i] = int8(i)
		}
		_ = laneUnknown
		return lanes, true
	}
	lanes, ok := eval(op.ID, 0)
	if !ok || root == nil || root.ID == op.ID {
		return nil, 0, false
	}
	for i := 0; i < numBytes; i++ {
		if lanes[i] != int8(numBytes-1-i) {
			return nil, 0, false
		}
	}
	return root, width, true
}

// swapRootUnclobberedIR reports whether swapRoot's assigned register (if any)
// is not overwritten between swapRoot's definition and op, guaranteeing that
// reloading swapRoot at op observes its original value.
func (b *backend) swapRootUnclobberedIR(id ValueID, op *InstructionIR) bool {
	reg, inReg := b.registersIR[id]
	if !inReg {
		return true
	}
	if op == nil || op.Block == nil {
		return false
	}
	v := b.irFunction.Value(id)
	if v != nil && v.Def != nil && v.Def.Block != op.Block {
		for otherID, otherReg := range b.registersIR {
			if otherID != id && otherReg == reg {
				return false
			}
		}
		return true
	}
	started := v == nil || v.Kind == ValParam || v.Def == nil
	for _, inst := range op.Block.Instructions {
		if inst == op {
			return started
		}
		if v != nil && inst == v.Def {
			started = true
			continue
		}
		if started && inst != nil && inst.ID != NoValue && inst.ID != id {
			if otherReg, ok := b.registersIR[inst.ID]; ok && otherReg == reg {
				return false
			}
		}
	}
	return false
}

func (b *backend) validateCallStorage(convention callConvention) error {
	if err := convention.ValidateEffects(); err != nil {
		return err
	}
	for _, parameterID := range b.irFunction.Params {
		if b.entry {
			continue
		}
		parameter := b.irFunction.Value(parameterID)
		if parameter == nil {
			return FormatError("subprogram parameter is missing from module IR")
		}
		if _, ok := b.aggregatesIR[parameterID]; ok {
			continue
		}
		if _, ok := b.slotsIR[parameterID]; !ok {
			if _, assigned := b.registersIR[parameterID]; assigned {
				continue
			}
			return FormatError("subprogram parameter %s has no stack slot across calls", parameter.Name)
		}
	}
	for _, block := range b.irFunction.Blocks {
		for _, instruction := range block.Instructions {
			if b.analysis.OmittedRangeInstrsIR[instruction] || instruction.ID == NoValue {
				continue
			}
			if b.goMaps != nil && b.goMaps.persistent != nil && b.goMaps.persistent.OmittedIR[instruction] {
				continue
			}
			if b.localRodata != nil && b.localRodata.omitted[instruction] {
				continue
			}
			if instruction.Operation == IROpRange || instruction.Operation == IROpGo {
				continue
			}
			if instruction.Operation == IROpCall {
				if signature := callSignatureIR(b.irFunction, instruction); signature != nil &&
					signature.Results().Len() == 0 && !isDebugPrint(instruction) {
					continue
				}
			}
			if instruction.Operation == IROpFieldAddr {
				if _, kernel := b.analysis.KernelFieldsIR[instruction]; kernel {
					continue
				}
			}
			if instruction.Operation == IROpSelect {
				continue
			}
			if instruction.Operation == IROpNext {
				_, mapIterator := b.goMaps.instanceForIR(instruction)
				if instruction.IsString || mapIterator {
					continue
				}
			}
			if instruction.Operation == IROpLookup && instruction.CommaOk {
				continue
			}
			value := b.irFunction.Value(instruction.ID)
			if value == nil || value.Kind == ValConst {
				continue
			}
			if b.canSkipDeadValueSlotIR(instruction, value) {
				continue
			}
			if _, staticFunctionValue := staticFunctionValueTargetsIR(value, make(map[ValueID]bool)); staticFunctionValue {
				continue
			}
			if instruction.Operation == IROpAlloc {
				if _, local := b.localsIR[instruction.ID]; local || b.opaqueLocalIR[instruction.ID] {
					continue
				}
			}
			if _, ok := b.aggregatesIR[instruction.ID]; ok {
				continue
			}
			if _, ok := b.slotsIR[instruction.ID]; !ok {
				if _, assigned := b.registersIR[instruction.ID]; assigned {
					continue
				}
				return FormatError("IR value %s has no stack slot across calls", value.Name)
			}
		}
	}
	return nil
}

// lowerFragmentReadIR limits the transfer to the bytes remaining in the packet.
// A short read reports both the transferred count and io.EOF.
func (b *backend) lowerFragmentReadIR(call *InstructionIR) error {
	if call == nil || call.Call == nil {
		return FormatError("fragment ReadAt requires a destination and offset")
	}
	var dst, offset ValueID
	switch {
	case call.Call.IsInvoke && len(call.Call.Args) == 2:
		dst, offset = call.Call.Args[0], call.Call.Args[1]
	case !call.Call.IsInvoke && len(call.Call.Args) == 3:
		if err := b.requireOriginalContext(call, "XDP.ReadAt"); err != nil {
			return err
		}
		dst, offset = call.Call.Args[1], call.Call.Args[2]
	default:
		return FormatError("fragment ReadAt requires a destination and offset")
	}
	dstIR := b.irFunction.Value(dst)
	maxLen, ok := boundedByteSliceLength(dstIR, b.analysis)
	if !ok || maxLen < 0 || maxLen > maxStackBytes || !byteSliceBackingIsProven(dstIR, b.analysis) {
		return FormatError("fragment ReadAt requires a bounded writable byte slice")
	}
	count, errSlot, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("fragment ReadAt tuple storage was not allocated")
	}
	amount, requested := b.fileReadScratch, b.fileReadScratch+8
	invalid := b.valueLabelIR(call.ID, "fragment_invalid_offset")
	eof := b.valueLabelIR(call.ID, "fragment_short_read")
	fail := b.valueLabelIR(call.ID, "fragment_read_error")
	done := b.valueLabelIR(call.ID, "fragment_read_done")
	ready := b.valueLabelIR(call.ID, "fragment_read_ready")
	b.emit(asm.StoreImm(asm.R10, count, 0, asm.DWord), asm.StoreImm(asm.R10, errSlot, 0, asm.DWord))
	if err := b.loadIR(offset, asm.R0); err != nil {
		return err
	}
	b.emit(asm.JSLT.Imm(asm.R0, 0, invalid))
	if err := b.loadSliceDescriptorIR(dst, "len", asm.R2); err != nil {
		return err
	}
	b.emit(asm.JEq.Imm(asm.R2, 0, done), asm.StoreMem(asm.R10, requested, asm.R2, asm.DWord),
		asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord), kernelHelperInstruction(asm.FnXdpGetBuffLen))
	if err := b.loadIR(offset, asm.R1); err != nil {
		return err
	}
	b.emit(asm.JGE.Reg(asm.R1, asm.R0, eof), asm.Sub.Reg(asm.R0, asm.R1),
		asm.LoadMem(asm.R2, asm.R10, requested, asm.DWord), asm.JLE.Reg(asm.R0, asm.R2, ready), asm.Mov.Reg(asm.R0, asm.R2))
	b.mark(ready)
	b.emit(asm.StoreMem(asm.R10, amount, asm.R0, asm.DWord), asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
		asm.Mov.Imm(asm.R2, 0), asm.Mov.Reg(asm.R3, asm.R10), asm.Add.Imm(asm.R3, int32(b.fileDynptrSlot)), kfuncCall("bpf_dynptr_from_xdp"), asm.JNE.Imm(asm.R0, 0, fail))
	if err := b.loadIR(dst, asm.R1); err != nil {
		return err
	}
	if err := b.loadIR(offset, asm.R4); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R2, asm.R10, amount, asm.DWord), asm.JEq.Imm(asm.R2, 0, eof), asm.JGT.Imm(asm.R2, int32(maxLen), invalid),
		asm.Mov.Reg(asm.R3, asm.R10), asm.Add.Imm(asm.R3, int32(b.fileDynptrSlot)), asm.Mov.Imm(asm.R5, 0), kernelHelperInstruction(asm.FnDynptrRead), asm.JNE.Imm(asm.R0, 0, fail),
		asm.LoadMem(asm.R0, asm.R10, amount, asm.DWord), asm.StoreMem(asm.R10, count, asm.R0, asm.DWord), asm.LoadMem(asm.R1, asm.R10, requested, asm.DWord), asm.JEq.Reg(asm.R0, asm.R1, done))
	b.mark(eof)
	b.emit(asm.LoadImm(asm.R1, int64(bpfSentinelErrEOF), asm.DWord), asm.StoreMem(asm.R10, errSlot, asm.R1, asm.DWord), asm.Ja.Label(done))
	b.mark(invalid)
	b.emit(asm.Mov.Imm(asm.R0, -int32(linuxErrnoEINVAL)))
	b.mark(fail)
	b.emit(asm.LSh.Imm(asm.R0, 32), asm.ArSh.Imm(asm.R0, 32))
	b.emitErrnoFromSignedR0(asm.R1, "fragment_errno")
	b.emit(asm.StoreMem(asm.R10, errSlot, asm.R1, asm.DWord))
	b.mark(done)
	return nil
}

type callFrameKey struct {
	site   *InstructionIR
	callee *FunctionIR
}

type callFrameStorage struct {
	layout    CallLayout
	arguments localStorage
	results   localStorage
}

func (b *backend) allocateCallFramesIR(site *InstructionIR, targets []*FunctionIR) error {
	var sharedResults *localStorage
	for _, target := range targets {
		if target == nil || b.callSymbolsIR[target] == "" {
			continue
		}
		callSitePlan, ok := b.plannedCallSiteIR(site, target)
		if !ok {
			return FormatError("callee ABI is missing from the pre-codegen resource plan")
		}
		layout := callSitePlan.Layout
		if layout.Kind != FrameABI {
			continue
		}
		if layout.Arguments.Size <= 0 {
			return FormatError("frame ABI call has an empty argument frame")
		}
		argumentOffset, err := b.allocateAligned(layout.Arguments.Size, layout.Arguments.Alignment)
		if err != nil {
			return err
		}
		storage := callFrameStorage{layout: layout, arguments: localStorage{offset: argumentOffset, size: layout.Arguments.Size}}
		if layout.HasResults {
			if sharedResults != nil {
				if sharedResults.size != layout.Results.Size {
					return FormatError("closed call targets have incompatible result frame sizes")
				}
				storage.results = *sharedResults
			} else {
				resultOffset, err := b.allocateAligned(layout.Results.Size, layout.Results.Alignment)
				if err != nil {
					return err
				}
				storage.results = localStorage{offset: resultOffset, size: layout.Results.Size}
				sharedResults = &storage.results
			}
		}
		b.callFrames[callFrameKey{site: site, callee: target}] = storage
	}
	return nil
}

func (b *backend) plannedCallSiteIR(site *InstructionIR, callee *FunctionIR) (CallSiteIRPlan, bool) {
	if b == nil || site == nil || callee == nil {
		return CallSiteIRPlan{}, false
	}
	for _, callSite := range b.functionPlan.CallSites {
		if callSite.IR.Site == site && callSite.IR.Callee == callee {
			return callSite.IR, true
		}
	}
	return CallSiteIRPlan{}, false
}

func equalValueIDs(left, right []ValueID) bool {
	if len(left) != len(right) {
		return false
	}
	for index := range left {
		if left[index] != right[index] {
			return false
		}
	}
	return true
}

func (b *backend) plannedCallValuesIR(site *InstructionIR, callee *FunctionIR, arguments, captures []ValueID) ([]ValueID, []ValueID, error) {
	plan, ok := b.plannedCallSiteIR(site, callee)
	if !ok {
		if callee != nil {
			if _, sourceModuleCall := b.callSymbolsIR[callee]; sourceModuleCall {
				return nil, nil, FormatError("call to %s has no pre-codegen CallSitePlan", callee.Name)
			}
		}
		return arguments, captures, nil
	}
	if !equalValueIDs(arguments, plan.Arguments) || !equalValueIDs(captures, plan.Captures) {
		return nil, nil, FormatError("call arguments or closure captures differ from the pre-codegen CallSitePlan for %s", callee.Name)
	}
	return plan.Arguments, plan.Captures, nil
}

func (b *backend) callFrameIR(site *InstructionIR, callee *FunctionIR) (callFrameStorage, bool) {
	frame, ok := b.callFrames[callFrameKey{site: site, callee: callee}]
	return frame, ok
}

func (b *backend) hasFrameCallIR(call *InstructionIR) bool {
	if call == nil {
		return false
	}
	for key, frame := range b.callFrames {
		if key.site == call && frame.layout.Kind == FrameABI {
			return true
		}
	}
	return false
}

func (b *backend) callFrameForResultsIR(call *InstructionIR) (callFrameStorage, bool) {
	if call == nil {
		return callFrameStorage{}, false
	}
	for key, frame := range b.callFrames {
		if key.site == call && frame.layout.Kind == FrameABI {
			return frame, true
		}
	}
	return callFrameStorage{}, false
}

func (b *backend) emitFrameAddress(register asm.Register, storage localStorage, fieldOffset int64) error {
	if fieldOffset < 0 || fieldOffset > math.MaxInt16 {
		return FormatError("ABI frame field offset exceeds the BPF stack addressing range")
	}
	b.emit(asm.Mov.Reg(register, asm.R10))
	offset := int32(storage.offset) + int32(fieldOffset)
	if offset < math.MinInt16 || offset > math.MaxInt16 {
		return FormatError("ABI frame address exceeds the BPF stack addressing range")
	}
	if offset != 0 {
		b.emit(asm.Add.Imm(register, offset))
	}
	return nil
}

func (b *backend) marshalFrameValueIR(valueID ValueID, sourceType types.Type, field ABIField, frame localStorage) error {
	valueIR := b.irFunction.Value(valueID)
	if valueIR == nil || sourceType == nil {
		return FormatError("ABI argument has no value or source type")
	}
	if field.Function != nil {
		functionIR, captures, ok := resolveStaticFunctionArgumentIR(b.irFunction, valueID)
		if !ok || functionIR != field.Function.TargetIR || len(captures) != len(field.Function.CaptureFields) {
			return FormatError("callback argument does not match its planned target and capture layout")
		}
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.Function.TagOffset); err != nil {
			return err
		}
		b.emit(asm.StoreImm(asm.R1, 0, 1, asm.Word))
		for index, captureID := range captures {
			captureField := field.Function.CaptureFields[index]
			captureField.Offset += field.Offset
			if b.irFunction.Value(captureID) == nil {
				return FormatError("callback capture %d has no IR value", index+1)
			}
			if err := b.marshalFrameValueIR(captureID, captureField.SourceType, captureField, frame); err != nil {
				return WrapError(fmt.Sprintf("callback capture %d", index+1), err)
			}
		}
		return nil
	}
	if supportedSliceParameterType(sourceType) {
		if field.Slice == nil {
			return FormatError("slice argument has no descriptor layout")
		}
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.Slice.DataOffset); err != nil {
			return err
		}
		if err := b.loadIR(valueID, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.Slice.LenOffset); err != nil {
			return err
		}
		if err := b.loadSliceDescriptorIR(valueID, "len", asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.Slice.CapOffset); err != nil {
			return err
		}
		if err := b.loadSliceDescriptorIR(valueID, "cap", asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
		return nil
	}
	if isStringType(sourceType) {
		if field.String == nil {
			return FormatError("string argument has no descriptor layout")
		}
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.String.DataOffset); err != nil {
			return err
		}
		if err := b.loadIR(valueID, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.String.LenOffset); err != nil {
			return err
		}
		if err := b.loadStringLength(valueIR, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
		return nil
	}
	if isAggregateType(sourceType) {
		if field.Offset > math.MaxInt16 {
			return FormatError("aggregate argument exceeds the BPF stack addressing range")
		}
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset); err != nil {
			return err
		}
		if valueIR.IsNil() {
			return b.zeroMemoryAt(asm.R1, 0, int(b.sizes.Sizeof(sourceType)), int(b.sizes.Alignof(sourceType)))
		}
		if err := b.loadIR(valueID, asm.R0); err != nil {
			return err
		}
		return b.copyMemory(sourceType, asm.R0, asm.R1)
	}
	if !isScalar(sourceType) && !mapParameterType(sourceType) && !isChannelType(sourceType) && !isPointerType(sourceType) && !isErrorType(sourceType) && !isInterfaceType(sourceType) {
		return FormatError("argument type %s has no frame lowering", sourceType)
	}
	if err := b.loadIR(valueID, asm.R0); err != nil {
		return err
	}
	if isScalar(sourceType) {
		b.normalize(asm.R0, sourceType)
	}
	if err := b.emitFrameAddress(asm.R1, frame, field.Offset); err != nil {
		return err
	}
	width := asm.DWord
	if isScalar(sourceType) {
		width = b.scalarSize(sourceType)
	}
	b.emit(asm.StoreMem(asm.R1, 0, asm.R0, width))
	return nil
}

func (b *backend) loadFrameParameterIR(parameter *ValueIR, field ABIField, framePointerOffset int16) error {
	if parameter == nil || parameter.Kind != ValParam {
		return FormatError("frame parameter has no IR parameter value")
	}
	if field.Function != nil {
		if callback, ok := b.functionPlan.FunctionParameters[parameter]; !ok || callback.Target != field.Function.TargetIR {
			return FormatError("callback parameter does not match its planned frame descriptor")
		}
		return nil
	}
	if field.Offset > math.MaxInt16 {
		return FormatError("parameter frame offset exceeds the BPF stack addressing range")
	}
	b.emit(asm.LoadMem(asm.R1, asm.R10, framePointerOffset, asm.DWord))
	if field.Offset != 0 {
		b.emit(asm.Add.Imm(asm.R1, int32(field.Offset)))
	}
	typ := parameter.Type
	if supportedSliceParameterType(typ) {
		if field.Slice == nil {
			return FormatError("slice parameter has no descriptor layout")
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(field.Slice.DataOffset), asm.DWord))
		if err := b.storeIR(parameter.ID, asm.R0); err != nil {
			return err
		}
		lengthOffset, hasLength := b.sliceLengthSlotsIR[parameter.ID]
		capacityOffset, hasCapacity := b.sliceCapacitySlotsIR[parameter.ID]
		if !hasLength || !hasCapacity {
			return FormatError("slice parameter has no local descriptor storage")
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, int16(field.Slice.LenOffset), asm.DWord),
			asm.StoreMem(asm.R10, lengthOffset, asm.R0, asm.DWord),
			asm.LoadMem(asm.R0, asm.R1, int16(field.Slice.CapOffset), asm.DWord),
			asm.StoreMem(asm.R10, capacityOffset, asm.R0, asm.DWord),
		)
		return nil
	}
	if isStringType(typ) {
		if field.String == nil {
			return FormatError("string parameter has no descriptor layout")
		}
		lengthOffset, hasLength := b.stringLengthSlotsIR[parameter.ID]
		if !hasLength {
			return FormatError("string parameter has no local length descriptor")
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, int16(field.String.DataOffset), asm.DWord),
		)
		if err := b.storeIR(parameter.ID, asm.R0); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, int16(field.String.LenOffset), asm.DWord),
			asm.StoreMem(asm.R10, lengthOffset, asm.R0, asm.DWord),
		)
		return nil
	}
	if isAggregateType(typ) {
		if err := b.loadIR(parameter.ID, asm.R2); err != nil {
			return WrapError("load aggregate parameter backing", err)
		}
		return b.copyMemory(typ, asm.R1, asm.R2)
	}
	if !isScalar(typ) && !mapParameterType(typ) && !isChannelType(typ) && !isPointerType(typ) && !isErrorType(typ) && !isInterfaceType(typ) {
		return FormatError("parameter type %s has no frame lowering", typ)
	}
	width := asm.DWord
	if isScalar(typ) {
		width = b.scalarSize(typ)
	}
	b.emit(asm.LoadMem(asm.R0, asm.R1, 0, width))
	if isScalar(typ) {
		b.normalize(asm.R0, typ)
	}
	return b.storeIR(parameter.ID, asm.R0)
}

func (b *backend) lowerFrameABIPrologue(nilCaptureLabel string) error {
	if b.functionABI.Kind != FrameABI || b.argumentFramePointer == 0 {
		return FormatError("frame ABI prologue has no argument frame")
	}
	b.emit(asm.StoreMem(asm.R10, b.argumentFramePointer, asm.R1, asm.DWord))
	if b.functionABI.HasResults {
		if b.resultFramePointer == 0 {
			return FormatError("frame ABI result pointer has no local storage")
		}
		b.emit(asm.StoreMem(asm.R10, b.resultFramePointer, asm.R2, asm.DWord))
	}
	if b.irFunction == nil {
		return FormatError("frame ABI prologue has no function IR")
	}
	if len(b.irFunction.Params) != b.functionABI.SourceArgCount {
		return FormatError("function has %d IR parameters for %d ABI arguments", len(b.irFunction.Params), b.functionABI.SourceArgCount)
	}
	for index, parameterID := range b.irFunction.Params {
		parameter := b.irFunction.Value(parameterID)
		if index >= len(b.functionABI.Arguments.Fields) {
			return FormatError("parameter %d has no argument frame field", index+1)
		}
		if err := b.loadFrameParameterIR(parameter, b.functionABI.Arguments.Fields[index], b.argumentFramePointer); err != nil {
			name := fmt.Sprintf("%d", index)
			if parameter != nil && parameter.Name != "" {
				name = parameter.Name
			}
			return WrapError(fmt.Sprintf("load parameter %s", name), err)
		}
	}
	for index, freevarID := range b.irFunction.FreeVars {
		freevar := b.irFunction.Value(freevarID)
		if freevar == nil || freevar.Type == nil {
			return FormatError("closure capture %d has no backend value", index+1)
		}
		fieldIndex := b.functionABI.SourceArgCount + index
		if fieldIndex >= len(b.functionABI.Arguments.Fields) {
			return FormatError("closure capture %d has no argument frame field", index+1)
		}
		field := b.functionABI.Arguments.Fields[fieldIndex]
		if field.Offset > math.MaxInt16 {
			return FormatError("closure capture exceeds the BPF stack addressing range")
		}
		b.emit(asm.LoadMem(asm.R1, asm.R10, b.argumentFramePointer, asm.DWord))
		if field.Offset != 0 {
			b.emit(asm.Add.Imm(asm.R1, int32(field.Offset)))
		}
		if isAggregateType(freevar.Type) {
			if err := b.loadIR(freevar.ID, asm.R2); err != nil {
				return WrapError("load aggregate closure capture backing", err)
			}
			if err := b.copyMemory(freevar.Type, asm.R1, asm.R2); err != nil {
				return err
			}
			continue
		}
		width := asm.DWord
		if isScalar(freevar.Type) {
			width = b.scalarSize(freevar.Type)
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, width))
		if isScalar(freevar.Type) {
			b.normalize(asm.R0, freevar.Type)
		}
		if nilCaptureLabel != "" && closureCaptureNeedsNullGuardIR(b.irFunction, freevar) {
			b.emit(asm.JEq.Imm(asm.R0, 0, nilCaptureLabel))
		}
		if err := b.storeIR(freevar.ID, asm.R0); err != nil {
			return err
		}
	}
	if b.functionABI.HasAsyncFailure {
		fieldIndex := b.functionABI.AsyncFailureIndex
		if fieldIndex >= len(b.functionABI.Arguments.Fields) {
			return FormatError("async failure pointer has no argument frame field")
		}
		field := b.functionABI.Arguments.Fields[fieldIndex]
		b.emit(asm.LoadMem(asm.R1, asm.R10, b.argumentFramePointer, asm.DWord))
		if field.Offset != 0 {
			b.emit(asm.Add.Imm(asm.R1, int32(field.Offset)))
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord), asm.StoreMem(asm.R10, b.asyncFailurePointer, asm.R0, asm.DWord))
	}
	return nil
}

func (b *backend) lowerFrameResults(results []ValueID) error {
	if !b.functionABI.HasResults || b.resultFramePointer == 0 || len(results) != len(b.functionABI.Results.Fields) {
		return FormatError("function results do not match its ABI result frame")
	}
	for index, valueID := range results {
		value := b.irFunction.Value(valueID)
		if value == nil {
			return FormatError("function result %d has no IR value", index+1)
		}
		field := b.functionABI.Results.Fields[index]
		if field.Offset > math.MaxInt16 {
			return FormatError("result frame field exceeds the BPF stack addressing range")
		}
		b.emit(asm.LoadMem(asm.R1, asm.R10, b.resultFramePointer, asm.DWord))
		if field.Offset != 0 {
			b.emit(asm.Add.Imm(asm.R1, int32(field.Offset)))
		}
		if isAggregateType(field.SourceType) {
			if value.IsNil() {
				if err := b.zeroMemoryAt(asm.R1, 0, int(b.sizes.Sizeof(field.SourceType)), int(b.sizes.Alignof(field.SourceType))); err != nil {
					return WrapError(fmt.Sprintf("zero result %d", index+1), err)
				}
				continue
			}
			if err := b.loadIR(valueID, asm.R0); err != nil {
				return err
			}
			if err := b.copyMemory(field.SourceType, asm.R0, asm.R1); err != nil {
				return WrapError(fmt.Sprintf("write result %d", index+1), err)
			}
			continue
		}
		if isStringType(field.SourceType) {
			if field.String == nil {
				return FormatError("string result %d has no descriptor layout", index+1)
			}
			if err := b.loadIR(valueID, asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R1, int16(field.String.DataOffset), asm.R0, asm.DWord))
			if err := b.loadStringLength(value, asm.R0); err != nil {
				return WrapError(fmt.Sprintf("load string result %d length", index+1), err)
			}
			b.emit(asm.StoreMem(asm.R1, int16(field.String.LenOffset), asm.R0, asm.DWord))
			continue
		}
		if !isScalar(field.SourceType) && !isChannelType(field.SourceType) && !isErrorType(field.SourceType) {
			return FormatError("result type %s has no frame lowering", field.SourceType)
		}
		if err := b.loadIR(valueID, asm.R0); err != nil {
			return err
		}
		width := asm.DWord
		if isScalar(field.SourceType) {
			b.normalize(asm.R0, field.SourceType)
			width = b.scalarSize(field.SourceType)
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, width))
	}
	return nil
}

func (b *backend) lowerFrameCall(site *InstructionIR, callee *FunctionIR, arguments []ValueID, captures []ValueID, resultCall ValueID, resultOverride map[int]types.Type) error {
	frame, ok := b.callFrameIR(site, callee)
	if !ok || frame.layout.Kind != FrameABI {
		return FormatError("call has no planned frame ABI")
	}
	argumentIDs, captureIDs, err := b.plannedCallValuesIR(site, callee, arguments, captures)
	if err != nil {
		return err
	}
	if len(argumentIDs) != frame.layout.SourceArgCount || len(captureIDs) != frame.layout.CaptureCount {
		return FormatError("call has %d arguments and %d captures for ABI frame with %d arguments and %d captures", len(arguments), len(captures), frame.layout.SourceArgCount, frame.layout.CaptureCount)
	}
	if err := b.validateCallStorage(currentBPF.Subprogram); err != nil {
		return err
	}
	for index, valueID := range argumentIDs {
		typ := signatureArgumentType(callee.Signature, index)
		if override, exists := resultOverride[index]; exists {
			typ = override
		}
		if typ == nil || index >= len(frame.layout.Arguments.Fields) {
			return FormatError("call argument %d has no frame field", index+1)
		}
		if err := b.marshalFrameValueIR(valueID, typ, frame.layout.Arguments.Fields[index], frame.arguments); err != nil {
			return WrapError(fmt.Sprintf("marshal argument %d", index+1), err)
		}
	}
	for index, captureID := range captureIDs {
		fieldIndex := frame.layout.SourceArgCount + index
		if fieldIndex >= len(frame.layout.Arguments.Fields) {
			return FormatError("closure capture %d has no frame field", index+1)
		}
		field := frame.layout.Arguments.Fields[fieldIndex]
		if err := b.marshalFrameValueIR(captureID, field.SourceType, field, frame.arguments); err != nil {
			return WrapError(fmt.Sprintf("marshal closure capture %d", index+1), err)
		}
	}
	if frame.layout.HasAsyncFailure {
		field := frame.layout.Arguments.Fields[frame.layout.AsyncFailureIndex]
		if err := b.emitFrameAddress(asm.R1, frame.arguments, field.Offset); err != nil {
			return err
		}
		b.loadAsyncFailurePointer(asm.R0)
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
	}
	if err := b.emitFrameAddress(asm.R1, frame.arguments, 0); err != nil {
		return err
	}
	if frame.layout.HasResults {
		if err := b.emitFrameAddress(asm.R2, frame.results, 0); err != nil {
			return err
		}
	}
	calleeSymbol := b.callSymbolsIR[callee]
	if calleeSymbol == "" {
		return FormatError("frame ABI callee has no backend symbol identity")
	}
	if err := b.emitSubprogramCall(calleeSymbol); err != nil {
		return err
	}
	if resultCall != NoValue && callee.Signature.Results().Len() == 1 && !isAggregateType(callee.Signature.Results().At(0).Type()) {
		field := frame.layout.Results.Fields[0]
		resultType := callee.Signature.Results().At(0).Type()
		if isStringType(resultType) {
			if field.String == nil {
				return FormatError("string result has no descriptor layout")
			}
			if err := b.emitFrameAddress(asm.R1, frame.results, field.Offset+field.String.DataOffset); err != nil {
				return err
			}
			b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord))
			if err := b.storeIR(resultCall, asm.R0); err != nil {
				return err
			}
			if err := b.emitFrameAddress(asm.R1, frame.results, field.Offset+field.String.LenOffset); err != nil {
				return err
			}
			b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord))
			if b.irFunction.Value(resultCall) == nil {
				return FormatError("string call result has no IR value for length lowering")
			}
			lengthOffset, ok := b.stringLengthSlotsIR[resultCall]
			if !ok {
				return FormatError("string call result has no local length descriptor")
			}
			b.emit(asm.StoreMem(asm.R10, lengthOffset, asm.R0, asm.DWord))
			return nil
		}
		if err := b.emitFrameAddress(asm.R1, frame.results, field.Offset); err != nil {
			return err
		}
		width := asm.DWord
		if isScalar(resultType) {
			width = b.scalarSize(resultType)
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, width))
		if isScalar(resultType) {
			b.normalize(asm.R0, resultType)
		}
		if err := b.storeIR(resultCall, asm.R0); err != nil {
			return err
		}
	}
	return nil
}

// lowerBoundedRecursiveCall lowers a proven finite input domain to a sequence
// of comparisons and precomputed results. The final zero case is unreachable
// when the range proof used to create the plan is sound.
func (b *backend) lowerBoundedRecursiveCall(call *InstructionIR, plan boundedRecursiveCall) error {
	if call == nil || call.Call == nil || len(call.Call.Args) != 1 || len(plan.Results) == 0 {
		return FormatError("bounded recursive call has an invalid specialization plan")
	}
	if b.irFunction == nil {
		return FormatError("bounded recursive call is missing from module IR")
	}
	callValue := b.irFunction.Value(call.ID)
	if callValue == nil {
		return FormatError("bounded recursive call result is missing from module IR")
	}
	resultRegister, ok := b.registersIR[callValue.ID]
	if !ok {
		return FormatError("bounded recursive call result has no allocated register")
	}
	argument := b.irFunction.Value(call.Call.Args[0])
	if argument == nil {
		return FormatError("bounded recursive call argument is missing from module IR")
	}
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	done := b.newLabel("bounded_recursion_done")
	for index, result := range plan.Results {
		if result == nil || result.Kind() != constant.Int {
			return FormatError("bounded recursive result %d is not an integer constant", index)
		}
		next := b.newLabel("bounded_recursion_next")
		input := plan.MinInput + int64(index)
		inputID := b.irFunction.NewConst(constant.MakeInt64(input), argument.Type)
		if err := b.loadIR(inputID, asm.R1); err != nil {
			return err
		}
		b.emit(asm.JNE.Reg(asm.R0, asm.R1, next))
		resultID := b.irFunction.NewConst(result, call.Type)
		if err := b.loadIR(resultID, resultRegister); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
		b.mark(next)
	}
	// The call site's incoming value is proven to match one of the cases above.
	zeroID := b.irFunction.NewConst(constant.MakeInt64(0), call.Type)
	if err := b.loadIR(zeroID, resultRegister); err != nil {
		return err
	}
	b.mark(done)
	return nil
}

func (b *backend) interfaceTagSlotForIR(phi *InstructionIR) (int16, bool) {
	if b == nil || b.irFunction == nil || phi == nil || phi.Operation != IROpPhi {
		return 0, false
	}
	offset, ok := b.interfaceTagSlotsIR[phi]
	return offset, ok
}

func (b *backend) lowerStaticTypeAssertIR(assertionIR *InstructionIR) error {
	if assertionIR == nil || assertionIR.Operation != IROpTypeAssert || len(assertionIR.Args) != 1 {
		return FormatError("type assertion has no MIR representation")
	}
	if recoverTypeAssertAlwaysFailsIR(assertionIR, b.callSymbolsIR) {
		valueResult, okResult := typeAssertExtractsIR(assertionIR)
		if valueResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(valueResult, asm.R0); err != nil {
				return err
			}
		}
		if okResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(okResult, asm.R0); err != nil {
				return err
			}
		}
		return nil
	}
	plan, supported := planStaticTypeAssertIR(assertionIR)
	if !supported {
		return FormatError("type assertion has no closed set of scalar concrete types")
	}
	valueResult := assertionIR.ID
	okResult := NoValue
	if assertionIR.CommaOk {
		valueResult, okResult = typeAssertExtractsIR(assertionIR)
		if valueResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(valueResult, asm.R0); err != nil {
				return err
			}
		}
		if okResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(okResult, asm.R0); err != nil {
				return err
			}
		}
	}
	if plan.AlwaysFails() {
		return nil
	}
	storeResult := func() error {
		if valueResult == NoValue {
			return nil
		}
		return b.storeIR(valueResult, asm.R0)
	}
	if plan.TagPhi == nil || plan.AlwaysSucceeds() {
		if err := b.loadIR(assertionIR.Args[0], asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, assertionIR.Asserted)
		if err := storeResult(); err != nil {
			return err
		}
		if okResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 1))
			if err := b.storeIR(okResult, asm.R0); err != nil {
				return err
			}
		}
		return nil
	}
	tagOffset, ok := b.interfaceTagSlotForIR(plan.TagPhi)
	if !ok {
		return FormatError("type assertion has no concrete-type tag slot")
	}
	matches := plan.TagMatches()
	labels := make([]string, len(matches))
	for index := range labels {
		labels[index] = b.newLabel("type_assert_match")
	}
	done := b.newLabel("type_assert_done")
	b.emit(asm.LoadMem(asm.R0, asm.R10, tagOffset, asm.Byte))
	for index, concreteIndex := range matches {
		b.emit(asm.JEq.Imm(asm.R0, int32(concreteIndex), labels[index]))
	}
	b.emit(asm.Ja.Label(done))
	for _, label := range labels {
		b.mark(label)
		if err := b.loadIR(assertionIR.Args[0], asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, assertionIR.Asserted)
		if err := storeResult(); err != nil {
			return err
		}
		if okResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 1))
			if err := b.storeIR(okResult, asm.R0); err != nil {
				return err
			}
		}
		b.emit(asm.Ja.Label(done))
	}
	b.mark(done)
	return nil
}

// arenaAddressSpaceCast converts an arena pointer into the verifier's arena
// pointer register class. Emit it only after the source nil check because the
// address-space conversion rebases the value.
func arenaAddressSpaceCast(register asm.Register) asm.Instruction {
	return asm.Instruction{
		OpCode:   asm.Mov.Reg(register, register).OpCode,
		Dst:      register,
		Src:      register,
		Offset:   1, // BPF_ADDR_SPACE_CAST
		Constant: 1, // (dst_as << 16) | src_as == (0 << 16) | 1
	}
}


// --- Exported API for root internal/ and sibling host bridges ---

// Backend lowers one verified MIR function into BPF instructions.
type Backend = backend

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

// NewBackend creates a BPF lowering backend for one function.
func NewBackend(cfg BackendConfig) (*Backend, error) { return newBackend(cfg) }

// SetIRFunction sets the MIR function lowered by this backend.
func (b *backend) SetIRFunction(fn *FunctionIR) { b.irFunction = fn }

// SetGlobals sets the module global layout used by this backend.
func (b *backend) SetGlobals(globals *globalLayout) { b.globals = globals }

// Lower emits and verifies BPF instructions for the configured function.
func (b *backend) Lower() (asm.Instructions, error) { return b.lower() }

// UsesIterNum reports whether this lowered function emitted bpf_iter_num kfuncs.
func (b *backend) UsesIterNum() bool { return len(b.iterNumScopes) > 0 }

// FrameBytes returns the allocated BPF stack frame size in bytes.
func (b *backend) FrameBytes() int { return b.frame.bytes() }

// SpillCount returns the number of spilled scalar values.
func (b *backend) SpillCount() int { return len(b.scalarSpillColorsIR) }

// CORERelocations returns CO-RE relocations recorded during lowering.
func (b *backend) CORERelocations() []coreRelocation { return b.coreRelocations }

// FinishMetrics returns exported codegen metrics for the lowered function.
func (b *backend) FinishMetrics(symbol string, insns asm.Instructions) BackendMetrics {
	return BackendMetrics{
		Function:                  symbol,
		InstructionCount:          len(insns),
		InstructionSlots:          int(insns.Size() / 8),
		NormalizationRequests:     b.metrics.normalizationRequests,
		Normalizations:            b.metrics.normalizations,
		NormalizationInstructions: b.metrics.normalizationInstructions,
		NormalizationElided:       b.metrics.normalizationElided,
		RegisterMoves:             b.metrics.registerMoves,
		StackLoads:                b.metrics.stackLoads,
		StackStores:               b.metrics.stackStores,
		StackBytes:                b.frame.bytes(),
		MaxStackBytes:             b.frame.bytes(),
		SSAStackValues:            len(b.slotsIR) + len(b.aggregatesIR),
		ScalarSpillValues:         b.metrics.scalarSpillValues,
		ScalarSpillSlots:          b.metrics.scalarSpillSlots,
		SuperoptRulesApplied:      b.metrics.superoptRulesApplied,
	}
}

// ValidateInstructionEncoding verifies the encoded BPF instruction stream.
func ValidateInstructionEncoding(instructions asm.Instructions, kind ebpf.ProgramType) error {
	return validateInstructionEncoding(instructions, kind)
}

// GoMapCompilation holds planned invocation-local Go maps for one module.
type GoMapCompilation = goMapCompilation

// BuildGoMapCompilationIR plans invocation-local Go maps from MIR.
func BuildGoMapCompilationIR(module *ModuleIR, persistent *persistentResourcePlan, packagePath string) (*GoMapCompilation, error) {
	return buildGoMapCompilationIR(module, persistent, packagePath)
}

// HasInstance reports whether inst operates on a planned local Go map.
func (g *goMapCompilation) HasInstance(inst *InstructionIR) bool {
	if g == nil {
		return false
	}
	instance, ok := g.instanceForIR(inst)
	return ok && instance != nil
}

// IsNilLookup reports whether inst is a lookup on a proven-nil local Go map.
func (g *goMapCompilation) IsNilLookup(inst *InstructionIR) bool {
	return g != nil && g.nilLookupsIR[inst]
}

// Persistent returns the module's persistent resource plan.
func (g *goMapCompilation) Persistent() *persistentResourcePlan {
	if g == nil {
		return nil
	}
	return g.persistent
}

// SupportsCall reports whether inst is a supported local Go map call.
func (g *goMapCompilation) SupportsCall(inst *InstructionIR) bool {
	return g != nil && g.supportsCallIR(inst)
}

// StackBytesIR returns the per-function stack bytes reserved for local Go maps.
func (g *goMapCompilation) StackBytesIR() map[*FunctionIR]uint64 {
	if g == nil {
		return nil
	}
	return g.stackBytesIR
}

// SlogCompilation holds planned log/slog ringbuf call sites.
type SlogCompilation = slogCompilation

// SlogOperation describes a recognized log/slog call.
type SlogOperation = slogOperation

// PreflightSlogCalls rejects unsupported log/slog calls early.
func PreflightSlogCalls(entry *FunctionIR, sources sourcePackageMap) error {
	return preflightSlogCalls(entry, sources)
}

// PlanSlogSites plans binary ringbuf log/slog call sites across functions.
func PlanSlogSites(functions []*FunctionIR, analyses map[*FunctionIR]*functionAnalysis, sources sourcePackageMap) (*SlogCompilation, error) {
	return planSlogSites(functions, analyses, sources)
}

// Consumed returns the per-function map of instructions consumed by slog lowering.
func (c *slogCompilation) Consumed() map[*FunctionIR]map[*InstructionIR]bool {
	if c == nil {
		return nil
	}
	return c.consumed
}

// Sites returns the planned slog site metadata for ELF note emission.
func (c *slogCompilation) Sites() []SlogSite { return c.sites() }

// StringLiteralOmissions returns string literal instructions consumed by slog.
func (c *slogCompilation) StringLiteralOmissions() map[*FunctionIR]map[*InstructionIR]bool {
	return c.stringLiteralOmissions()
}

// AddResources registers the .ruraq.slog ringbuf map if any slog sites exist.
func (c *slogCompilation) AddResources(resources map[string]mapResource, specs map[string]*ebpf.MapSpec, sources sourcePackageMap) error {
	return c.addResources(resources, specs, sources)
}

// MergeDataSections merges slog metadata sections into object data sections.
func (c *slogCompilation) MergeDataSections(sections []objectDataSection) ([]objectDataSection, error) {
	return c.mergeDataSections(sections)
}

// HasFunction reports whether function contains any planned slog site.
func (c *slogCompilation) HasFunction(fn *FunctionIR) bool { return c.hasFunction(fn) }

// LocalRodataPlan holds promoted local constant scalar arrays.
type LocalRodataPlan = localRodataPlan

// PlanLocalRodataArraysIR promotes function-local constant scalar arrays to .rodata.
func PlanLocalRodataArraysIR(module *ModuleIR, byteOrder binary.ByteOrder, rodata *rodataBuilder) (*LocalRodataPlan, error) {
	return planLocalRodataArraysIR(module, byteOrder, rodata)
}

// InternStringLiteralsFromIR interns string literals referenced by MIR into .rodata.
func InternStringLiteralsFromIR(module *ModuleIR, omitted map[*InstructionIR]bool, rodata *rodataBuilder) (map[string]uint32, error) {
	return internStringLiteralsFromIR(module, omitted, rodata)
}

// LowerAsyncCallback emits a BPF workqueue or timer callback trampoline.
func LowerAsyncCallback(site *asyncSite, targetSymbol string) (asm.Instructions, error) {
	return lowerAsyncCallback(site, targetSymbol)
}

// ResolveAsyncKfuncCalls resolves workqueue kfunc BTF IDs on a ProgramSpec.
func ResolveAsyncKfuncCalls(program *ebpf.ProgramSpec) error {
	return resolveAsyncKfuncCalls(program)
}

// ResolveAsyncKfuncObjectReferences resolves workqueue kfunc references for ELF emission.
func ResolveAsyncKfuncObjectReferences(program *ebpf.ProgramSpec, kernelBTF *btf.Spec) error {
	return resolveAsyncKfuncObjectReferences(program, kernelBTF)
}

// ChannelSelectStackRequirement computes the minimum stack budget for a buffered select.
func ChannelSelectStackRequirement(localChannelBytes int, selection channelSelect) (int, int, error) {
	return channelSelectStackRequirement(localChannelBytes, selection)
}

// KernelOperationContract exposes a registered kfunc contract.
type KernelOperationContract = kernelOperationContract

// KernelResourceContract exposes a registered kernel resource contract.
type KernelResourceContract = kernelResourceContract

// KfuncFlag exposes kfunc attribute flags.
type KfuncFlag = kfuncFlag

// KfuncOwnershipEffect exposes kfunc ownership transition kinds.
type KfuncOwnershipEffect = kfuncOwnershipEffect

// KfuncExecutionPolicy exposes kfunc execution policy constraints.
type KfuncExecutionPolicy = kfuncExecutionPolicy

const (
	KfuncRCU                  = kfRCU
	KfuncAcquire              = kfAcquire
	KfuncOwnershipNone        = kfuncOwnershipNone
	KfuncOwnershipBorrow      = kfuncOwnershipBorrow
	KfuncOwnershipInitSlot    = kfuncOwnershipInitSlot
	KfuncOwnershipRelease     = kfuncOwnershipRelease
	KfuncOwnershipReleaseSlot = kfuncOwnershipReleaseSlot
)

// LookupKernelCallByGoName looks up a registered kernel helper/kfunc by Go receiver and name.
func LookupKernelCallByGoName(receiver, name string) (KernelCallSpec, bool) {
	return lookupKernelCallByGoName(receiver, name)
}

// LookupKernelOperationContract looks up a registered kfunc contract by kernel symbol.
func LookupKernelOperationContract(symbol string) (KernelOperationContract, bool) {
	return lookupKernelOperationContract(symbol)
}

// LookupKernelResourceContract looks up a registered kernel resource contract by Go type name.
func LookupKernelResourceContract(goTypeName string) (KernelResourceContract, bool) {
	return lookupKernelResourceContract(goTypeName)
}

// ResolveKernelResourceType resolves a Go type to its registered kernel resource contract.
func ResolveKernelResourceType(typ types.Type, packagePath string) (KernelResourceContract, bool) {
	return resolveKernelResourceType(typ, packagePath)
}

// KernelOperationForExternal resolves a kernel projection helper external call.
func KernelOperationForExternal(function *ExternalFunc, packagePath string) (mir.KernelOperation, bool) {
	op, ok := kernelOperationForExternal(function, packagePath)
	return mir.KernelOperation{
		Receiver:        op.receiver,
		Result:          op.result,
		Trusted:         op.trusted,
		ContextReceiver: op.contextReceiver,
	}, ok
}

// ValidateKfuncBTFPrototype validates a Go kfunc declaration against kernel BTF.
func ValidateKfuncBTFPrototype(symbol string, kernelBTF *btf.Spec) (*btf.Func, error) {
	return validateKfuncBTFPrototype(symbol, kernelBTF)
}

// ValidateKfuncExecutionContract checks whether a kfunc is admitted in prog.
func ValidateKfuncExecutionContract(op KernelOperationContract, prog programContract, entryName string) error {
	return validateKfuncExecutionContract(op, prog, entryName)
}

// ValidateKfuncDeclarationSignature checks a Go //ruraq:kfunc declaration signature against contract.
func ValidateKfuncDeclarationSignature(sig *types.Signature, contract KernelOperationContract, packagePath string) error {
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

// ResolveKsockBTFLayout resolves kernel socket BTF struct layouts.
func ResolveKsockBTFLayout(kernelBTF *btf.Spec) (*ksockBTFLayout, error) {
	return resolveKsockBTFLayout(kernelBTF)
}

// ResolveFileReaderBTFLayout resolves kernel file dynptr BTF struct layouts.
func ResolveFileReaderBTFLayout(kernelBTF *btf.Spec) (*fileReaderBTFLayout, error) {
	return resolveFileReaderBTFLayout(kernelBTF)
}

// ContractContextRead checks whether function is a fixed-ABI context field read.
func ContractContextRead(contract programContract, function *ExternalFunc, packagePath string) (contextFieldRead, bool) {
	return contractContextRead(contract, function, packagePath)
}

// ToMIRKernelResourceContract converts a bpf KernelResourceContract to mir.KernelResourceContract.
func ToMIRKernelResourceContract(c KernelResourceContract) mir.KernelResourceContract {
	return mir.KernelResourceContract{
		GoTypeName: c.goTypeName, BTFStructName: c.btfStructName, KernelManaged: c.kernelManaged,
		StackOnly: c.stackOnly, KptrSupported: c.kptrSupported, AcquireKfunc: c.acquireKfunc,
		ReleaseKfunc: c.releaseKfunc, RequiresRCUOnKptrAcq: c.requiresRCUOnKptrAcq,
		OpaqueNonAllocatable: c.opaqueNonAllocatable, ABIVariant: c.abiVariant,
	}
}

// ToMIRKernelOperationContract converts a bpf KernelOperationContract to mir.KernelOperationContract.
func ToMIRKernelOperationContract(c KernelOperationContract) mir.KernelOperationContract {
	return mir.KernelOperationContract{
		Symbol: c.symbol, Resource: c.resource, Flags: mir.KfuncFlag(c.flags), Ownership: mir.KfuncOwnershipEffect(c.ownership),
		MemoryEffect: c.memoryEffect,
		Execution: mir.KfuncExecutionPolicy{
			AllowedKinds: c.execution.allowedKinds, AllowedHooks: c.execution.allowedHooks,
			RequireSleepable: c.execution.requireSleepable, ForbiddenHooks: c.execution.forbiddenHooks,
			ForbidInRCU: c.execution.forbidInRCU,
		},
		RequiresGPL: c.requiresGPL, RequiresKernelBTF: c.requiresKernelBTF,
		ParamCount: c.paramCount, ReturnsPointer: c.returnsPointer,
	}
}

// FromMIRKernelOperationContract converts a mir.KernelOperationContract back to bpf.KernelOperationContract.
func FromMIRKernelOperationContract(op mir.KernelOperationContract) KernelOperationContract {
	return KernelOperationContract{
		symbol: op.Symbol, resource: op.Resource, flags: kfuncFlag(op.Flags), ownership: kfuncOwnershipEffect(op.Ownership),
		memoryEffect: op.MemoryEffect,
		execution: kfuncExecutionPolicy{
			allowedKinds: op.Execution.AllowedKinds, allowedHooks: op.Execution.AllowedHooks,
			requireSleepable: op.Execution.RequireSleepable, forbiddenHooks: op.Execution.ForbiddenHooks,
			forbidInRCU: op.Execution.ForbidInRCU,
		},
		requiresGPL: op.RequiresGPL, requiresKernelBTF: op.RequiresKernelBTF,
		paramCount: op.ParamCount, returnsPointer: op.ReturnsPointer,
	}
}

// --- Thin bridge exports for internal/foundation.go (check.Host & loader/compile hooks) ---

func IsContextType(typ types.Type, packagePath, name string) bool {
	return isContextType(typ, packagePath, name)
}
func IsErrorType(typ types.Type) bool { return isErrorType(typ) }
func IsNamedPointerType(typ types.Type, packagePath, name string) bool {
	return isNamedPointerType(typ, packagePath, name)
}
func IsKernelSocketPointerType(typ types.Type, packagePath string) bool {
	return isKernelSocketPointerType(typ, packagePath)
}
func IsKernelFilePointerType(typ types.Type, packagePath string) bool {
	return isKernelFilePointerType(typ, packagePath)
}
func IsFileDynptrPointerType(typ types.Type, packagePath string) bool {
	return isFileDynptrPointerType(typ, packagePath)
}
func IsCompilerIntrinsic(function *ExternalFunc, packagePath string) bool {
	return isCompilerIntrinsic(function, packagePath)
}
func IsXDPContextRedirect(function *ExternalFunc, packagePath string) bool {
	return isXDPContextRedirect(function, packagePath)
}
func IsSKContextRedirect(function *ExternalFunc, packagePath string) bool {
	return isSKContextRedirect(function, packagePath)
}
func ObjectCalleeFromExternal(fn *ExternalFunc) objectCallee {
	return objectCalleeFromExternal(fn)
}
func ResolveTaskIdentityCallIR(function *ExternalFunc) (string, bool) {
	c, ok := resolveTaskIdentityCallIR(function)
	return c.name, ok
}
func TaskIdentityAdmittedInContract(contract programContract) bool {
	return taskIdentityAdmittedInContract(contract)
}

func AtomicCallObject(call *CallCommonIR) *types.Func { return atomicCallObject(call) }
func SyncAtomicOperationObject(object *types.Func) (string, bool) {
	op, ok := syncAtomicOperationObject(object)
	return string(op), ok
}
func PlanAtomicCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	_, err := planAtomicCallIR(call, analysis)
	return err
}

func ResolveSlogOperationIR(function *ExternalFunc) (any, bool) {
	return resolveSlogOperationIR(function)
}
func IsSlogAttrConstructorIR(function *ExternalFunc) bool {
	return isSlogAttrConstructorIR(function)
}
func PlanSlogCallIR(instruction *InstructionIR, operation any, analysis *functionAnalysis) error {
	op, _ := operation.(slogOperation)
	_, err := planSlogCallIR(instruction, op, analysis)
	return err
}
func SlogConstantStringIR(value *ValueIR) (string, bool) { return slogConstantStringIR(value) }

func ResolveNetipOperationCodeIR(function *ExternalFunc) (int, bool) {
	op, ok := resolveNetipOperationIR(function)
	if !ok {
		return 0, false
	}
	switch op {
	case netipOpAddrFrom4:
		return 1, true
	case netipOpAddrPortFrom:
		return 2, true
	case netipOpAddrUnmap:
		return 3, true
	case netipOpAddrBitLen:
		return 4, true
	case netipOpAddrPrefix:
		return 5, true
	case netipOpAddrPortAddr:
		return 6, true
	case netipOpParse:
		return 7, true
	case netipOpPrefixFrom:
		return 8, true
	default:
		return 100 + int(op), true
	}
}
func ValidateNetipCall(instruction *InstructionIR) error { return validateNetipCall(instruction) }
func ParseNetipConstantIR(instruction *InstructionIR) (any, error) {
	return parseNetipConstantIR(instruction)
}
func NetipInitializer(global *GlobalIR, module *ModuleIR) (any, error) {
	return netipInitializer(global, module)
}
func ResolveTimeStdlibOperationCodeIR(function *ExternalFunc) (int, bool) {
	op, ok := resolveTimeStdlibOperationIR(function)
	if !ok {
		return 0, false
	}
	switch op {
	case timeStdlibNow:
		return 1, true
	case timeStdlibSince:
		return 2, true
	case timeStdlibSub:
		return 3, true
	case timeStdlibAdd:
		return 4, true
	case timeStdlibBefore:
		return 5, true
	case timeStdlibAfter:
		return 6, true
	case timeStdlibEqual:
		return 7, true
	case timeStdlibNanoseconds:
		return 8, true
	case timeStdlibMicroseconds:
		return 9, true
	case timeStdlibMilliseconds:
		return 10, true
	default:
		return 100 + int(op), true
	}
}
func ResolveMathRandV2OperationIR(function *ExternalFunc) (string, bool, bool) {
	op, ok := resolveMathRandV2OperationIR(function)
	return op.name, op.bounded, ok
}
func ResolveRuntimeLeafOpIR(ext *ExternalFunc) bool {
	_, ok := resolveRuntimeLeafOpIR(ext)
	return ok
}
func ResolveStringSequenceOperationIR(function *ExternalFunc) bool {
	_, ok := resolveStringSequenceOperationIR(function)
	return ok
}
func ValidateStringSequenceCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return validateStringSequenceCallIR(call, analysis)
}
func ResolveByteAlgLeafIR(function *ExternalFunc) bool {
	_, ok := resolveByteAlgLeafIR(function)
	return ok
}
func ValidateByteAlgLeafCallIR(instruction *InstructionIR, analysis *functionAnalysis) error {
	return validateByteAlgLeafCallIR(instruction, analysis)
}
func ResolveFloatBitsOperation(object *types.Func) bool {
	_, ok := resolveFloatBitsOperation(object)
	return ok
}
func IsMathFloatBitsFunction(object *types.Func) bool { return isMathFloatBitsFunction(object) }
func ValidateFloatBitsCall(callee types.Object, arguments []types.Type, result types.Type) error {
	return validateFloatBitsCall(callee, arguments, result)
}
func ValidateHasher(ctor *InstructionIR, a *functionAnalysis) error {
	return validateHasher(ctor, a)
}
func FNVWidthIR(fn *ExternalFunc) int               { return fnvWidthIR(fn) }
func FNVReceiver(call *InstructionIR) *InstructionIR { return fnvReceiver(call) }
func SentinelErrorCodeIR(global *GlobalIR, ruraqPackagePath string) (uint64, bool) {
	return sentinelErrorCodeIR(global, ruraqPackagePath)
}
func IsWriteString(fn *ExternalFunc) bool                 { return isWriteString(fn) }
func IsWriteStringIR(fn *ExternalFunc) bool               { return isWriteStringIR(fn) }
func IsSequenceIndexCallIR(call *CallCommonIR) bool       { return isSequenceIndexCallIR(call) }
func IsByteIndexSearchCallIR(call *CallCommonIR) bool     { return isByteIndexSearchCallIR(call) }
func IsBoolToUint8Intrinsic(object *types.Func) bool      { return isBoolToUint8Intrinsic(object) }
func IsErrorsIsFunctionIR(function *ExternalFunc) bool    { return isErrorsIsFunctionIR(function) }
func IsRuntimeCallersIR(fn *ExternalFunc) bool            { return isRuntimeCallersIR(fn) }
func IsNetUDPAddrFromAddrPortIR(fn *ExternalFunc) bool    { return isNetUDPAddrFromAddrPortIR(fn) }
func IsUnixPtraceRegsPCIR(fn *ExternalFunc) bool          { return isUnixPtraceRegsPCIR(fn) }

func StaticSliceLayoutOfIR(function *FunctionIR, value *ValueIR, visiting map[ValueID]bool) (mir.StaticSliceLayout, bool) {
	l, ok := staticSliceLayoutOfIR(function, value, visiting)
	return mir.StaticSliceLayout{Backing: l.backing, Element: l.element, Offset: l.offset, Length: l.length, Capacity: l.capacity}, ok
}
func StaticAppendLayoutForLowerIR(function *FunctionIR, call *InstructionIR) (mir.StaticAppendLayout, bool) {
	l, ok := staticAppendLayoutForLowerIR(function, call)
	return mir.StaticAppendLayout{
		Base:   mir.StaticSliceLayout{Backing: l.base.backing, Element: l.base.element, Offset: l.base.offset, Length: l.base.length, Capacity: l.base.capacity},
		Result: mir.StaticSliceLayout{Backing: l.result.backing, Element: l.result.element, Offset: l.result.offset, Length: l.result.length, Capacity: l.result.capacity},
	}, ok
}
func StaticSequenceLengthIR(function *FunctionIR, value *ValueIR, builtin string) (int64, bool) {
	return staticSequenceLengthIR(function, value, builtin)
}
func LocalSliceMemoryLayoutOfIR(value *ValueIR, analysis *functionAnalysis, sizes types.Sizes) (mir.LocalSliceMemoryLayout, bool) {
	l, ok := localSliceMemoryLayoutOfIR(value, analysis, sizes)
	return mir.LocalSliceMemoryLayout{Element: l.element}, ok
}
func CopySliceLayoutOfIR(value *ValueIR, analysis *functionAnalysis, sizes types.Sizes) (mir.LocalSliceMemoryLayout, bool) {
	l, ok := copySliceLayoutOfIR(value, analysis, sizes)
	return mir.LocalSliceMemoryLayout{Element: l.element}, ok
}
func CopySliceLayoutsOfIR(call *InstructionIR, analysis *functionAnalysis) (mir.LocalSliceMemoryLayout, mir.LocalSliceMemoryLayout, bool) {
	a, b, ok := copySliceLayoutsOfIR(call, analysis)
	return mir.LocalSliceMemoryLayout{Element: a.element}, mir.LocalSliceMemoryLayout{Element: b.element}, ok
}
func DynamicSliceProofForValueIR(value *ValueIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	return dynamicSliceProofForValueIR(value, analysis)
}
func DynamicMakeSliceProofIR(value *ValueIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	return dynamicMakeSliceProofIR(value, analysis)
}
func EnsureDynamicSliceBoundsIR(instruction *InstructionIR, analysis *functionAnalysis) (dynamicSliceProofIR, bool) {
	return ensureDynamicSliceBoundsIR(instruction, analysis)
}
func MergeDynamicSlicePhiProofIR(value *ValueIR, analysis *functionAnalysis, visiting map[ValueID]bool) (dynamicSliceProofIR, bool) {
	return mergeDynamicSlicePhiProofIR(value, analysis, visiting)
}
func MakeSliceCapacityBoundIR(fn *FunctionIR, id ValueID, analysis *functionAnalysis, state flowStateIR, seen map[ValueID]bool) (int64, bool) {
	return makeSliceCapacityBoundIR(fn, id, analysis, state, seen)
}
func RefreshSliceIndexProofsIR(value *ValueIR, proof dynamicSliceProofIR, analysis *functionAnalysis) {
	refreshSliceIndexProofsIR(value, proof, analysis)
}
func ObservedSliceLengthAtIR(function *FunctionIR, slice ValueID, at *InstructionIR) *ValueIR {
	return observedSliceLengthAtIR(function, slice, at)
}
func LocalStackPointerFactIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis, visiting map[ValueID]bool) (pointerFactIR, bool) {
	return localStackPointerFactIR(value, at, analysis, visiting)
}
func ProvenanceForValueIR(value *ValueIR, at *InstructionIR, analysis *functionAnalysis) memProvenance {
	return provenanceForValueIR(value, at, analysis)
}
func SliceFeedsStringConversionIR(value *ValueIR) bool { return sliceFeedsStringConversionIR(value) }
func SpecializePacketParametersIR(functions []*FunctionIR, analyses map[*FunctionIR]*functionAnalysis, path string) (bool, error) {
	plans, err := specializePacketParametersIR(functions, analyses, path)
	return len(plans) != 0, err
}
func AnalysisPlanPacketsIR(analysis *functionAnalysis, function *FunctionIR, contract programContract, isEntry bool, fset *token.FileSet) error {
	return analysisPlanPacketsIR(analysis, function, contract, isEntry, fset)
}
func AnalysisPacketViewForIR(analysis *functionAnalysis, id ValueID) (PacketView, bool) {
	v, ok := analysisPacketViewForIR(analysis, id)
	return PacketView{Root: v.root, Region: v.region, Start: v.start, End: v.end}, ok
}
func AnalysisPacketInstructionIR(analysis *functionAnalysis, instruction *InstructionIR) bool {
	return analysisPacketInstructionIR(analysis, instruction)
}
func PlanKernelFieldAccessIR(address *InstructionIR, projection *kernelProjection, packagePath string) (any, error) {
	return planKernelFieldAccessIR(address, projection, packagePath)
}
func XDPFragmentReadAtCallIR(function *FunctionIR, call *InstructionIR) bool {
	return xdpFragmentReadAtCallIR(function, call)
}
func IsCommMethodCallIR(call *CallCommonIR, packagePath string) bool {
	return isCommMethodCallIR(call, packagePath)
}

func IsUnsafeFunctionIR(function *ExternalFunc) bool          { return isUnsafeFunctionIR(function) }
func IsUnsafeNoEscapeFunctionIR(function *ExternalFunc) bool  { return isUnsafeNoEscapeFunctionIR(function) }
func IsUnsafeSliceFunctionIR(function *ExternalFunc) bool     { return isUnsafeSliceFunctionIR(function) }
func IsUnsafeSliceDataFunctionIR(function *ExternalFunc) bool { return isUnsafeSliceDataFunctionIR(function) }
func IsUnsafeStringFunctionIR(function *ExternalFunc) bool    { return isUnsafeStringFunctionIR(function) }
func IsUnsafeStringDataFunctionIR(function *ExternalFunc) bool {
	return isUnsafeStringDataFunctionIR(function)
}
func IsUnsafeSizeAlignOffsetCallIR(call *CallCommonIR) (string, bool) {
	return isUnsafeSizeAlignOffsetCallIR(call)
}
func EvalUnsafeSizeAlignOffsetIR(call *InstructionIR, sizes types.Sizes) (int64, bool) {
	return evalUnsafeSizeAlignOffsetIR(call, sizes)
}
func ValidateUnsafeAddCallIR(call *InstructionIR, analysis *functionAnalysis) (int64, error) {
	return validateUnsafeAddCallIR(call, analysis)
}
func ValidateUnsafeSliceCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return validateUnsafeSliceCallIR(call, analysis)
}
func ValidateUnsafeSliceDataCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return validateUnsafeSliceDataCallIR(call, analysis)
}
func ValidateUnsafeStringCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return validateUnsafeStringCallIR(call, analysis)
}
func ValidateUnsafeStringDataCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return validateUnsafeStringDataCallIR(call, analysis)
}

func BoundedStringLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	return boundedStringLengthIR(value, analysis, seen)
}
func BoundedStringValueIR(value *ValueIR, analysis *functionAnalysis) bool {
	return boundedStringValueIR(value, analysis)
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
func ExactStringLength(value *ValueIR) (int64, bool) { return exactStringLength(value) }
func StringSliceBoundsWithAnalysis(slice *InstructionIR, analysis *functionAnalysis) bool {
	return stringSliceBoundsWithAnalysis(slice, analysis)
}
func IsSelfShrinkingSubsequenceIR(val, targetPhi *ValueIR, seen map[*ValueIR]bool) bool {
	return isSelfShrinkingSubsequenceIR(val, targetPhi, seen)
}
func IsCommCallIR(callee *FunctionIR, external *ExternalFunc, analysis *functionAnalysis) bool {
	return isCommCallIR(callee, external, analysis)
}
func IsMemoryType(typ types.Type) bool                 { return isMemoryType(typ) }
func IsScratchpadSliceElementType(typ types.Type) bool { return isScratchpadSliceElementType(typ) }
func IsScalar(typ types.Type) bool                     { return isScalar(typ) }
func AsmSize(size int) asm.Size                        { return asmSize(size) }

func PlanExplicitPanicRecoveryIR(function *FunctionIR, blocks []*BlockIR) (mir.ExplicitPanicRecoveryPlan, bool) {
	p, ok := planExplicitPanicRecoveryIR(function, blocks)
	return mir.ExplicitPanicRecoveryPlan{Panic: p.panic, Recover: p.recover, Defers: p.defers}, ok
}
func PlanClosedChannelSendRecoveryIR(function *FunctionIR, blocks []*BlockIR, send *InstructionIR) (mir.ExplicitPanicRecoveryPlan, bool) {
	p, ok := planClosedChannelSendRecoveryIR(function, blocks, send)
	return mir.ExplicitPanicRecoveryPlan{Panic: p.panic, Recover: p.recover, Defers: p.defers}, ok
}
func PlanRepeatedDefersIR(function *FunctionIR, info *types.Info, blocks []*BlockIR, sizes types.Sizes, packagePath string) map[*InstructionIR]mir.RepeatedDeferPlan {
	raw := planRepeatedDefersIR(function, info, blocks, sizes, packagePath)
	if len(raw) == 0 {
		return nil
	}
	out := make(map[*InstructionIR]mir.RepeatedDeferPlan, len(raw))
	for k, v := range raw {
		out[k] = mir.RepeatedDeferPlan{MaxCalls: v.maxCalls, Raw: v}
	}
	return out
}
func RepeatedDeferStorageBytesFromPlansIR(plans map[*InstructionIR]mir.RepeatedDeferPlan) (int, error) {
	rawPlans := make(map[*InstructionIR]repeatedDeferPlanIR, len(plans))
	for k, v := range plans {
		if rp, ok := v.Raw.(repeatedDeferPlanIR); ok {
			rawPlans[k] = rp
		}
	}
	return repeatedDeferStorageBytesIR(rawPlans)
}
func DeferredCallsForAnalysisIR(function *FunctionIR, analysis *functionAnalysis) ([]*InstructionIR, bool) {
	return deferredCallsForAnalysisIR(function, analysis)
}
func DeferredCallsForBlocksIR(function *FunctionIR, blocks []*BlockIR) ([]*InstructionIR, bool) {
	return deferredCallsForBlocksIR(function, blocks)
}
func IsRecoverBuiltinCallIR(call *InstructionIR) bool { return isRecoverBuiltinCallIR(call) }
func RecoverAlwaysReturnsNilIR(call *InstructionIR, functions map[*FunctionIR]struct{}) bool {
	return recoverAlwaysReturnsNilIR(call, functions)
}
func RecoverTypeAssertAlwaysFailsIR(assertion *InstructionIR, functions map[*FunctionIR]struct{}) bool {
	return recoverTypeAssertAlwaysFailsIR(assertion, functions)
}
func RecoverNilComparisonIR(operation *InstructionIR, functions map[*FunctionIR]struct{}) (bool, bool) {
	return recoverNilComparisonIR(operation, functions)
}
func RecoverResultUsesSupportedOperationsIR(call *InstructionIR, functions map[*FunctionIR]struct{}) bool {
	return recoverResultUsesSupportedOperationsIR(call, functions)
}
func RecoverCallHasExplicitPanicPlanIR(call *InstructionIR, functions map[*FunctionIR]struct{}) bool {
	return recoverCallHasExplicitPanicPlanIR(call, functions)
}

// --- Test-helper exports for root internal/*_test.go ---

func CanKeepNonEscapingAllocationOnStackIR(allocation *InstructionIR, analysis *functionAnalysis) bool {
	return canKeepNonEscapingAllocationOnStackIR(allocation, analysis)
}
func IsArenaAddressSpaceCast(instruction asm.Instruction) bool {
	return isArenaAddressSpaceCast(instruction)
}
func ArenaAddressSpaceCast(register asm.Register) asm.Instruction {
	return arenaAddressSpaceCast(register)
}
func AsyncCompareAndSwapInstruction(dst, src asm.Register, size asm.Size, offset int16) asm.Instruction {
	return asyncCompareAndSwapInstruction(dst, src, size, offset)
}
func KfuncCall(symbol string) asm.Instruction { return kfuncCall(symbol) }
func AlignTo(value, align int) int            { return alignTo(value, align) }
func AtomicAddressAligned(pointer pointerFactIR, storageType types.Type, sizes types.Sizes) bool {
	return atomicAddressAligned(pointer, storageType, sizes)
}
func ScalarWidth(typ types.Type) int { return scalarWidth(typ) }

// GoMapKeyPart describes one comparable key part for a Go map key type.
type GoMapKeyPart struct {
	Offset int64
	Size   int
	Typ    types.Type
}

func PlanGoMapKeyParts(keyType types.Type, sizes types.Sizes) ([]GoMapKeyPart, bool) {
	parts, ok := planGoMapKeyParts(keyType, sizes)
	if !ok {
		return nil, false
	}
	out := make([]GoMapKeyPart, len(parts))
	for i, p := range parts {
		out[i] = GoMapKeyPart{Offset: int64(p.offset), Size: p.size, Typ: p.typ}
	}
	return out, true
}

func HasControlFlowCycleIR(blocks []*BlockIR) bool { return hasControlFlowCycleIR(blocks) }
func TupleResultsHaveSameBlockExtractsIR(fn *FunctionIR, instruction *InstructionIR) bool {
	return tupleResultsHaveSameBlockExtractsIR(fn, instruction)
}
func NormalizeIntegerConstant(value int64, typ types.Type) int64 {
	return normalizeIntegerConstant(value, typ)
}

// PacketContextLayout describes BPF packet context data/data_end/length offsets.
type PacketContextLayout struct {
	DataOffset    int16
	DataEndOffset int16
	LengthOffset  int16
	DataSize      asm.Size
	HasDirectData bool
}

func PacketLayoutForContract(contract programContract) PacketContextLayout {
	b := &backend{contract: contract}
	l := b.packetLayout()
	return PacketContextLayout{
		DataOffset: l.dataOffset, DataEndOffset: l.dataEndOffset, LengthOffset: l.lengthOffset,
		DataSize: l.dataSize, HasDirectData: l.hasDirectData,
	}
}
func AllocateAlignedForTest(plan FunctionPlan, size, align int) (int16, int, error) {
	b := &backend{functionPlan: plan}
	off, err := b.allocateAligned(size, align)
	return off, b.frame.bytes(), err
}
func PacketDataCallIR(call *CallCommonIR, packagePath string) bool {
	return packetDataCallIR(call, packagePath)
}
func PacketGuardForFunctionIR(branch *InstructionIR, function *FunctionIR, views map[ValueID]PacketView) (PacketGuard, bool) {
	rawViews := make(map[ValueID]packetViewIR, len(views))
	for k, v := range views {
		rawViews[k] = packetViewIR{root: v.Root, region: v.Region, start: v.Start, end: v.End}
	}
	g, ok := packetGuardForFunctionIR(branch, function, rawViews)
	return PacketGuard{Root: g.root, Size: g.size, Success: g.success}, ok
}
func MemoryCopyValueRegister(source, destination asm.Register) (asm.Register, bool) {
	return memoryCopyValueRegister(source, destination)
}
func ValidateKernelContractCatalog() error { return validateKernelContractCatalog() }
func ValidateKernelOperationContractForTest(symbol, memoryEffect, abiVariant string, requiresGPL, returnsVoid bool, flags KfuncFlag, ownership KfuncOwnershipEffect) error {
	return validateKernelOperationContract(symbol, kernelOperationContract{
		symbol: symbol, memoryEffect: memoryEffect, abiVariant: abiVariant,
		requiresGPL: requiresGPL, returnsVoid: returnsVoid, flags: flags, ownership: ownership,
	})
}
func ValidateKernelHelperLicense(insns asm.Instructions, relocs []coreRelocation, license string) error {
	return validateKernelHelperLicense(insns, relocs, license)
}
func CalleeSavedRegisters() [4]asm.Register { return calleeSavedRegisters }
func SlogConstantIntIR(value *ValueIR) (int64, bool) { return slogConstantIntIR(value) }
func ResolveSlogLogAttrsIR(function *ExternalFunc) bool {
	op, ok := resolveSlogOperationIR(function)
	return ok && op.logAttrs
}
func ResolveMathRandV2DetailsIR(function *ExternalFunc) (name string, bounded, signed, ok bool) {
	op, ok := resolveMathRandV2OperationIR(function)
	return op.name, op.bounded, op.signed, ok
}
func PlanExplicitPanicRecoveryDetailsIR(function *FunctionIR, blocks []*BlockIR) (panicInst, recoverInst *InstructionIR, defers []*InstructionIR, hasResult, ok bool) {
	p, ok := planExplicitPanicRecoveryIR(function, blocks)
	return p.panic, p.recover, p.defers, p.result != nil, ok
}
func PlanClosedChannelSendRecoveryDetailsIR(function *FunctionIR, blocks []*BlockIR, send *InstructionIR) (sendInst, recoverInst *InstructionIR, defers []*InstructionIR, ok bool) {
	p, ok := planClosedChannelSendRecoveryIR(function, blocks, send)
	return p.send, p.recover, p.defers, ok
}
func PlanRepeatedDeferArgsIR(function *FunctionIR, info *types.Info, blocks []*BlockIR, sizes types.Sizes, packagePath string) map[*InstructionIR]struct {
	MaxCalls      int
	Arguments     []ValueID
	ArgumentTypes int
	RecordSize    int64
	TotalSize     int64
} {
	raw := planRepeatedDefersIR(function, info, blocks, sizes, packagePath)
	out := make(map[*InstructionIR]struct {
		MaxCalls      int
		Arguments     []ValueID
		ArgumentTypes int
		RecordSize    int64
		TotalSize     int64
	}, len(raw))
	for k, v := range raw {
		out[k] = struct {
			MaxCalls      int
			Arguments     []ValueID
			ArgumentTypes int
			RecordSize    int64
			TotalSize     int64
		}{MaxCalls: v.maxCalls, Arguments: v.arguments, ArgumentTypes: len(v.argumentTypes), RecordSize: v.recordSize, TotalSize: v.totalSize}
	}
	return out
}

func NewGoMapCompilationWithStackBytes(stackBytes map[*FunctionIR]uint64) *GoMapCompilation {
	return &goMapCompilation{stackBytesIR: stackBytes}
}

func PlanSlogCallSiteIR(instruction *InstructionIR, operation any, analysis *functionAnalysis) (SlogSite, []struct {
	ValueID  ValueID
	Function *FunctionIR
}, error) {
	op, _ := operation.(slogOperation)
	planned, err := planSlogCallIR(instruction, op, analysis)
	if err != nil {
		return SlogSite{}, nil, err
	}
	fields := make([]struct {
		ValueID  ValueID
		Function *FunctionIR
	}, len(planned.fields))
	for i, f := range planned.fields {
		fields[i].ValueID = f.valueID
		fields[i].Function = f.function
	}
	return planned.site, fields, nil
}

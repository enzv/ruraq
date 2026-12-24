// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Instruction encoding
//
// ruraq targets the standard 64-bit little-endian BPF ISA defined by RFC 9669. Emitted
// code uses 64-bit basic instructions and 128-bit wide instructions.
//
// A basic instruction occupies 64 bits. On a little-endian host, dst_reg occupies the
// low four bits of byte 1 and src_reg occupies the high four bits.
//
// The 64 bits contain these fields:
//
//	class      bits 0..2   instruction class, 0x00 through 0x07
//	specific   bits 3..7   class-specific operation, source, or size modifier
//	dst_reg    bits 8..11  destination register number, 0 through 10
//	src_reg    bits 12..15 source register number, 0 through 10, or LDDW modifier
//	off        bits 16..31 signed byte offset for memory, jump, or address-space cast
//	imm        bits 32..63 signed 32-bit immediate value
//
// A wide instruction appends a second 64-bit word immediately following a basic LDDW
// (0x18) instruction for 128 bits total. Bits 64..95 are reserved (0) and bits
// 96..127 hold next_imm. Wide instructions are used exclusively for 64-bit immediate
// loads, map file descriptor pointer loads, and function pointer references.
//
// # Instruction classes and conformance groups
//
// Programs emitted by ruraq require the RFC 9669 conformance groups base32, base64,
// divmul32, and divmul64. Programs using asynchronous workqueue items additionally
// require atomic32 or atomic64 for compare-and-exchange state transitions.
//
// The instruction classes cover loads, stores, arithmetic, jumps, and 64-bit arithmetic:
//
//	BPF_LD     (0x00) emits wide LDDW instructions for immediates, map pointers,
//	                   and function references.
//	BPF_LDX    (0x01) loads register-indirect values of width B, H, W, or DW.
//	BPF_ST     (0x02) stores immediate values.
//	BPF_STX    (0x03) stores register values and supports atomic CMPXCHG.
//	BPF_ALU    (0x04) emits 32-bit arithmetic and conversion operations. END may
//	                   also operate on 16-bit or 64-bit values.
//	BPF_JMP    (0x05) emits 64-bit comparisons, unconditional jumps, calls, and exits.
//	BPF_JMP32  (0x06) emits 32-bit comparisons.
//	BPF_ALU64  (0x07) emits 64-bit arithmetic and bitwise operations.
//
// Deprecated classic BPF packet-load instructions (LD_ABS, LD_IND) are never
// emitted. Arena address-space casts emit the Linux-reserved instruction formed
// from BPF_ALU64, BPF_MOV, and BPF_X, with offset = 1.
package internal

import (
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"sort"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"golang.org/x/tools/go/ssa"
)

// ModuleIR is the typed representation of the reachable source module used by
// validation, planning, and code generation. It contains no frontend SSA
// identities; those exist only while BuildModuleIR translates the source.
type ModuleIR struct {
	Entry               *FunctionIR
	Functions           []*FunctionIR
	Globals             []*GlobalIR
	CallEdges           []*CallEdgeIR
	FunctionParameterIR map[*ValueIR]FunctionParameterPlanIR
	InterfaceParamIR    map[*ValueIR]types.Type
	BoundedRecursionIR  map[*InstructionIR]boundedRecursiveCall
	Proofs              []ProofWitness
	EscapeSummaries     map[*FunctionIR]EscapeSummary
	Ownership           *dynamicObjectCompilation
	Arena               *arenaCompilation
	FusedLPMLookups     map[*InstructionIR]bool
	ClosedWorldTypeIDs  map[string]uint64
	ClosedWorldTypes    []types.Type
	SourcePackagePath   string
}

// ValueID identifies a value within one FunctionIR. NoValue represents an
// absent value, such as an omitted slice bound or a void instruction result.
type ValueID uint32

const NoValue ValueID = 0

type ValueKind uint8

const (
	ValInvalid ValueKind = iota
	ValParam
	ValFreeVar
	ValConst
	ValGlobal
	ValFunc
	ValBuiltin
	ValInstr
)

// ValueIR is a value owned by a single function in ModuleIR. IDs are dense
// within that function and can index FunctionIR.Values directly.
type ValueIR struct {
	ID       ValueID
	Kind     ValueKind
	Name     string
	Type     types.Type
	Pos      token.Pos
	Function *FunctionIR
	Def      *InstructionIR
	Users    []*InstructionIR

	Index   int
	Const   constant.Value
	Global  *GlobalIR
	Callee  *FunctionIR
	ExtFunc *ExternalFunc
	Builtin string
}

func (v *ValueIR) IsConst() bool { return v != nil && v.Kind == ValConst }

func (v *ValueIR) IsNil() bool {
	return v != nil && v.Kind == ValConst && v.Const == nil
}

func (v *ValueIR) Int64() int64 {
	if v == nil || v.Const == nil {
		return 0
	}
	value, _ := constant.Int64Val(constant.ToInt(v.Const))
	return value
}

func (v *ValueIR) Uint64() uint64 {
	if v == nil || v.Const == nil {
		return 0
	}
	value, _ := constant.Uint64Val(constant.ToInt(v.Const))
	return value
}

func (v *ValueIR) Float64() float64 {
	if v == nil || v.Const == nil {
		return 0
	}
	value, _ := constant.Float64Val(constant.ToFloat(v.Const))
	return value
}

func (v *ValueIR) Complex128() complex128 {
	if v == nil || v.Const == nil {
		return 0
	}
	real, _ := constant.Float64Val(constant.ToFloat(constant.Real(v.Const)))
	imag, _ := constant.Float64Val(constant.ToFloat(constant.Imag(v.Const)))
	return complex(real, imag)
}

func (v *ValueIR) String() string {
	if v == nil {
		return "<nil>"
	}
	if v.Kind == ValConst && v.Const != nil {
		return v.Const.ExactString()
	}
	if v.Name != "" {
		return v.Name
	}
	return fmt.Sprintf("v%d", v.ID)
}

// ExternalFunc identifies a statically referenced function which is not part
// of the compiled module, such as a standard-library intrinsic.
type ExternalFunc struct {
	PkgPath    string
	Name       string
	RelName    string
	Signature  *types.Signature
	Object     *types.Func
	Origin     *ExternalFunc
	TypeArgs   []types.Type
	TypeParams *types.TypeParamList
	Synthetic  string
}

// GlobalIR describes one package-level variable referenced by the module.
type GlobalIR struct {
	Name          string
	PkgPath       string
	Type          types.Type
	Object        *types.Var
	Pos           token.Pos
	MapDirective  *mapDirectiveBinding
	NativeMapKind ebpf.MapType
}

// FunctionIR records one reachable function and its function-local values,
// blocks, calls, and compiler analyses.
type FunctionIR struct {
	ID         int
	Name       string
	RelName    string
	PkgPath    string
	Signature  *types.Signature
	Object     *types.Func
	Pos        token.Pos
	Synthetic  string
	Origin     *FunctionIR
	OriginExt  *ExternalFunc
	TypeArgs   []types.Type
	TypeParams *types.TypeParamList
	Parent     *FunctionIR
	Syntax     ast.Node
	Params     []ValueID
	FreeVars   []ValueID
	Values     []*ValueIR
	Blocks     []*BlockIR
	Recover    *BlockIR
	Source     *sourcePackage
	Calls      []*CallEdgeIR
	Effects    EffectSummary

	BoundedRecursionIR map[*InstructionIR]boundedRecursiveCall
}

// Value returns the value with id, or nil if id is outside fn.
func (fn *FunctionIR) Value(id ValueID) *ValueIR {
	if fn == nil || id == NoValue || int(id) >= len(fn.Values) {
		return nil
	}
	return fn.Values[id]
}

// NewConst adds a function-local constant to fn and returns its identifier.
func (fn *FunctionIR) NewConst(value constant.Value, typ types.Type) ValueID {
	if fn == nil {
		return NoValue
	}
	if len(fn.Values) == 0 {
		fn.Values = []*ValueIR{nil}
	}
	id := ValueID(len(fn.Values))
	fn.Values = append(fn.Values, &ValueIR{
		ID:       id,
		Kind:     ValConst,
		Type:     typ,
		Const:    value,
		Function: fn,
	})
	return id
}

// Dominates reports whether b dominates other in the function's CFG.
func (b *BlockIR) Dominates(other *BlockIR) bool {
	return b != nil && other != nil && b.Function == other.Function &&
		b.domPre <= other.domPre && other.domPost <= b.domPost
}

// DomPreorder returns the dominator tree in deterministic preorder.
func (fn *FunctionIR) DomPreorder() []*BlockIR {
	if fn == nil || len(fn.Blocks) == 0 {
		return nil
	}
	var result []*BlockIR
	seen := make(map[*BlockIR]struct{}, len(fn.Blocks))
	var visit func(*BlockIR)
	visit = func(block *BlockIR) {
		if block == nil {
			return
		}
		if _, duplicate := seen[block]; duplicate {
			return
		}
		seen[block] = struct{}{}
		result = append(result, block)
		for _, child := range block.Dominees {
			visit(child)
		}
	}
	visit(fn.Blocks[0])
	return result
}

// BlockIR records a function's control-flow edges and dominator relationships.
type BlockIR struct {
	Function     *FunctionIR
	Index        int
	Instructions []*InstructionIR
	Predecessors []*BlockIR
	Successors   []*BlockIR
	Idom         *BlockIR
	Dominees     []*BlockIR
	domPre       int
	domPost      int
}

// InstructionIR records an operation, ordered ValueID operands, typed
// operation data, and memory annotations for one source instruction.
type InstructionIR struct {
	ID       ValueID
	Args     []ValueID
	Token    token.Token
	CommaOk  bool
	FieldIdx int
	Heap     bool
	ChanDir  types.ChanDir
	IsString bool
	Asserted types.Type
	Call     *CallCommonIR
	PhiEdges []PhiEdgeIR
	Select   *SelectDataIR
	Targets  []*BlockIR

	Operation IROperation
	Type      types.Type
	Position  token.Pos
	Block     *BlockIR
	Reads     []MemoryRef
	Writes    []MemoryRef
}

type callResolutionKind uint8

const (
	callResolveOrdinaryBody callResolutionKind = iota
	callResolveMandatoryBoundary
	callResolveNecessarySpecialization
	callResolveUnavailableExternal
)

type exactCallContract uint8

const (
	// exactContractNone denotes an ordinary Go call compiled from its reachable SSA body.
	exactContractNone exactCallContract = iota
	// exactContractCompilerIntrinsic binds ruraq.dev kernel helpers, kfuncs, maps, and context methods.
	exactContractCompilerIntrinsic
	// exactContractSemanticOp binds sync/atomic, sync.Mutex, and time.AfterFunc concurrency/memory boundaries.
	exactContractSemanticOp
	// exactContractMathRandV2 binds math/rand/v2 to bpf_get_prandom_u32 (kernel PRNG boundary).
	exactContractMathRandV2
	// exactContractTimeStdlib binds time.Now and monotonic clock ops to bpf_ktime_get_ns (kernel clock boundary).
	exactContractTimeStdlib
	// exactContractTaskIdentity binds os.Getpid/Getuid/Getgid and unix.Gettid to bpf_get_current_pid_tgid/uid_gid.
	exactContractTaskIdentity
	// exactContractSlog binds log/slog to BPF ringbuf/trace observability output.
	exactContractSlog
	// exactContractContextBackground binds context.Background as the static sentinel for slog.LogAttrs.
	exactContractContextBackground
	// exactContractUnsafe binds unsafe pointer/slice/string compiler primitives.
	exactContractUnsafe
	// exactContractMathFloatBits binds math.Float32bits/Float64bits unsafe bit-reinterpretation leaves.
	exactContractMathFloatBits
	// exactContractBoolToUint8 binds Go 1.27's compiler-intrinsicifying crypto/internal/constanttime.boolToUint8.
	exactContractBoolToUint8
	// exactContractFIPSIndicator binds Go 1.27's linkname FIPS service-indicator hooks.
	exactContractFIPSIndicator
	// exactContractWriteString binds io.WriteString for *ruraq.KernelSocket (bpf_ksock_send leaf).
	exactContractWriteString
	// exactContractByteAlgLeaf binds bodyless Go assembly leaves in internal/bytealg.
	exactContractByteAlgLeaf
	// exactContractErrorsIs binds errors.Is whose Go 1.27 body invokes internal/reflectlite reflection.
	exactContractErrorsIs
	// exactContractFNV binds hash/fnv constructors whose Go 1.27 bodies heap-allocate escaping hash.Hash interfaces.
	exactContractFNV
	// exactContractNetip binds net/netip value-type constructors/methods backed by unique.Handle and ruraq ABI types.
	exactContractNetip
	// exactContractRuntimeCallers binds runtime.Callers to bpf_get_stack.
	exactContractRuntimeCallers
	// exactContractNetUDPAddr binds net.UDPAddrFromAddrPort for net.DialUDP lowering.
	exactContractNetUDPAddr
	// exactContractPtraceRegsPC binds (*unix.PtraceRegs).PC to CO-RE pt_regs IP read.
	exactContractPtraceRegsPC
)

type callResolution struct {
	kind     callResolutionKind
	contract exactCallContract
	reason   string
}

func (r callResolution) visitsBody() bool {
	return r.kind == callResolveOrdinaryBody
}

func (r callResolution) isNonRetainingContract() bool {
	switch r.contract {
	case exactContractMathRandV2,
		exactContractTimeStdlib,
		exactContractTaskIdentity,
		exactContractSlog,
		exactContractContextBackground,
		exactContractMathFloatBits,
		exactContractBoolToUint8,
		exactContractFIPSIndicator,
		exactContractByteAlgLeaf,
		exactContractErrorsIs,
		exactContractFNV,
		exactContractNetip,
		exactContractRuntimeCallers,
		exactContractNetUDPAddr,
		exactContractPtraceRegsPC:
		return true
	default:
		return false
	}
}

// resolveCallTarget is the single per-target call classification shared across
// SSA discovery, MIR edge construction, escape analysis, semantic validation,
// and backend lowering. It binds only physically irreducible kernel, runtime,
// and bodyless-leaf boundaries and never rejects or skips ordinary Go bodies
// based on package path alone.
func resolveCallTarget(external *ExternalFunc, ruraqPackagePath string, hasBody bool) callResolution {
	if external == nil {
		return callResolution{kind: callResolveOrdinaryBody}
	}
	if isCompilerIntrinsic(external, ruraqPackagePath) {
		return callResolution{kind: callResolveMandatoryBoundary, contract: exactContractCompilerIntrinsic}
	}
	if _, ok := resolveSemanticOperationIR(external); ok {
		return callResolution{kind: callResolveMandatoryBoundary, contract: exactContractSemanticOp}
	}
	if external.PkgPath == "context" && external.Name == "Background" {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractContextBackground}
	}
	if _, ok := resolveMathRandV2OperationIR(external); ok {
		return callResolution{kind: callResolveMandatoryBoundary, contract: exactContractMathRandV2}
	}
	if _, ok := resolveTimeStdlibOperationIR(external); ok {
		return callResolution{kind: callResolveMandatoryBoundary, contract: exactContractTimeStdlib}
	}
	if _, ok := resolveTaskIdentityCallIR(external); ok {
		return callResolution{kind: callResolveMandatoryBoundary, contract: exactContractTaskIdentity}
	}
	if isSlogAttrConstructorIR(external) {
		return callResolution{kind: callResolveMandatoryBoundary, contract: exactContractSlog}
	}
	if _, ok := resolveSlogOperationIR(external); ok {
		return callResolution{kind: callResolveMandatoryBoundary, contract: exactContractSlog}
	}
	if isUnsafeFunctionIR(external) {
		return callResolution{kind: callResolveMandatoryBoundary, contract: exactContractUnsafe}
	}
	if isMathFloatBitsFunction(external.Object) {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractMathFloatBits}
	}
	if isBoolToUint8Intrinsic(external.Object) {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractBoolToUint8}
	}
	if isFIPSIndicatorIntrinsic(external) {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractFIPSIndicator}
	}
	if isWriteString(external) {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractWriteString}
	}
	if _, ok := resolveByteAlgLeafIR(external); ok {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractByteAlgLeaf}
	}
	if isErrorsIsFunctionIR(external) {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractErrorsIs}
	}
	if fnvWidthIR(external) != 0 {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractFNV}
	}
	if _, ok := resolveNetipOperationIR(external); ok {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractNetip}
	}
	if isRuntimeCallersIR(external) {
		return callResolution{kind: callResolveMandatoryBoundary, contract: exactContractRuntimeCallers}
	}
	if isNetUDPAddrFromAddrPortIR(external) {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractNetUDPAddr}
	}
	if _, supported := resolveRuntimeLeafOpIR(external); supported {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractCompilerIntrinsic}
	}
	if isUnixPtraceRegsPCIR(external) {
		return callResolution{kind: callResolveNecessarySpecialization, contract: exactContractPtraceRegsPC}
	}
	if external.PkgPath == "iter" && (external.Name == "Pull" || external.Name == "Pull2" ||
		strings.HasPrefix(external.Name, "Pull[") || strings.HasPrefix(external.Name, "Pull2[") ||
		external.Name == "newcoro" || external.Name == "coroswitch") {
		return callResolution{
			kind:   callResolveUnavailableExternal,
			reason: "pull iterators require Go runtime stack-switching coroutines (use for-range over iter.Seq)",
		}
	}
	if external.PkgPath == "runtime" && (external.Name == "newcoro" || external.Name == "coroswitch") {
		return callResolution{
			kind:   callResolveUnavailableExternal,
			reason: "pull iterators require Go runtime stack-switching coroutines (use for-range over iter.Seq)",
		}
	}
	if hasBody {
		return callResolution{kind: callResolveOrdinaryBody}
	}
	return callResolution{
		kind:   callResolveUnavailableExternal,
		reason: "declaration has no Go SSA body or exact compiler contract",
	}
}

type CallCommonIR struct {
	IsInvoke          bool
	Value             ValueID
	Method            *types.Func
	CallSignature     *types.Signature
	TypeArgs          []types.Type
	StaticCallee      *FunctionIR
	StaticExt         *ExternalFunc
	StaticResolution  callResolution
	StaticTargets     []*FunctionIR
	ExternalTargets   []*ExternalFunc
	TargetResolutions []callResolution
	Builtin           string
	Args              []ValueID
	Pos               token.Pos
}

type PhiEdgeIR struct {
	Pred  *BlockIR
	Value ValueID
}

type SelectDataIR struct {
	Blocking bool
	States   []SelectStateIR
}

type SelectStateIR struct {
	Dir  types.ChanDir
	Chan ValueID
	Send ValueID
	Pos  token.Pos
}

// CallEdgeIR records one statically known call target. A closed interface call
// has one edge per possible target; a target outside the compiled module is
// marked External and is handled by intrinsic or standard-library resolution.
type CallEdgeIR struct {
	Caller            *FunctionIR
	Callee            *FunctionIR
	CallSite          *InstructionIR
	Kind              CallKind
	Arguments         []ValueID
	Captures          []ValueID
	External          bool
	TargetName        string
	Position          token.Pos
	FunctionParameter *ValueIR
}

// FunctionParameterPlanIR is the sealed IR form of a statically resolved
// synchronous function parameter. It contains no frontend identities.
type FunctionParameterPlanIR struct {
	Parameter *ValueIR
	Index     int
	Target    *FunctionIR
	FreeVars  []*ValueIR
	Calls     []*InstructionIR
}

// IROperation identifies the SSA operation family consumed by compiler passes.
type IROperation uint8

const (
	IROpUnknown IROperation = iota
	IROpAlloc
	IROpPhi
	IROpCall
	IROpGo
	IROpDefer
	IROpRunDefers
	IROpStore
	IROpUnOp
	IROpBinOp
	IROpConvert
	IROpChangeType
	IROpField
	IROpFieldAddr
	IROpIndex
	IROpIndexAddr
	IROpSlice
	IROpMakeSlice
	IROpMakeMap
	IROpMakeChan
	IROpMakeClosure
	IROpSend
	IROpSelect
	IROpLookup
	IROpMapUpdate
	IROpRange
	IROpNext
	IROpIf
	IROpJump
	IROpReturn
	IROpPanic
	IROpExtract
	IROpChangeInterface
	IROpMakeInterface
	IROpTypeAssert
	IROpTypeSwitch
	IROpMultiConvert
	IROpSliceToArrayPointer
)

// CallKind distinguishes ordinary calls from operations with different
// lifetime and effect rules.
type CallKind uint8

const (
	CallDirect CallKind = iota
	CallDeferred
	CallAsynchronous
	CallInterface
)

// ProofRule names the property established by a compiler proof pass.
type ProofRule uint8

const (
	ProofStaticCallTarget ProofRule = iota + 1
	ProofStableRegionIdentity
	ProofPointerClassPreserved
	ProofBoundedResource
	ProofSubprogramABI
	ProofMemoryRegion
	ProofMemoryRange
	ProofMemoryUnknown
	ProofPointerClass
	ProofEscapeAnalysis
	ProofRepeatedDeferBound
	ProofPanicRecovery
	ProofOwnership
)

type MemoryAccessMode uint8

const (
	MemoryRead MemoryAccessMode = iota + 1
	MemoryWrite
)

// ProofWitness retains the source site and reason for an established fact.
type ProofWitness struct {
	Rule            ProofRule
	Function        string
	Position        token.Pos
	Subject         string
	Reason          string
	Origin          *ValueIR
	AccessMode      MemoryAccessMode
	MemoryAccess    MemoryAccess
	HasMemoryAccess bool
	Target          string
}

// BuildModuleIR creates the typed compiler view for the reachable functions.
// Function order is retained because it is also the stable code-generation
// order used by the current backend.
type moduleIRBuilder struct {
	module              *ModuleIR
	functions           map[*ssa.Function]*FunctionIR
	sources             map[*FunctionIR]*ssa.Function
	values              map[*FunctionIR]map[ssa.Value]ValueID
	instructions        map[*FunctionIR]map[ssa.Instruction]*InstructionIR
	globals             map[*ssa.Global]*GlobalIR
	interfaceParamTypes map[*ssa.Parameter]types.Type
	hydratedAliases     map[*ssa.Function]*ssa.Function
	boundedRecursion    map[*ssa.Call]boundedRecursiveCall
}

func (builder *moduleIRBuilder) valueID(function *FunctionIR, value ssa.Value) ValueID {
	if builder == nil || function == nil || value == nil {
		return NoValue
	}
	return builder.values[function][value]
}

func (builder *moduleIRBuilder) requireValueID(function *FunctionIR, value ssa.Value, role string) (ValueID, error) {
	if value == nil {
		return NoValue, FormatError("ruraq: nil %s in translated call", role)
	}
	id := builder.valueID(function, value)
	if id == NoValue {
		return NoValue, FormatError("ruraq: %s %s in %s has no MIR value", role, value.Name(), function.RelName)
	}
	return id, nil
}

// functionForSSA resolves a source function through the builder's transient
// frontend index. The returned FunctionIR does not retain the source object.
func (builder *moduleIRBuilder) functionForSSA(function *ssa.Function) *FunctionIR {
	if builder == nil || function == nil {
		return nil
	}
	return builder.functions[function]
}

// instructionForSSA resolves a source instruction through the builder's
// transient frontend index. It is intentionally unavailable from FunctionIR.
func (builder *moduleIRBuilder) instructionForSSA(function *FunctionIR, instruction ssa.Instruction) *InstructionIR {
	if builder == nil || function == nil || instruction == nil {
		return nil
	}
	return builder.instructions[function][instruction]
}

// addCallEdges translates call relationships for one already translated
// function. It is idempotent for a source instruction so frontend discovery
// can request an edge after the initial translation without duplicating it.
func (builder *moduleIRBuilder) addCallEdges(function *FunctionIR, instruction ssa.Instruction) error {
	if builder == nil || function == nil || instruction == nil {
		return FormatError("ruraq: cannot add a call edge without a translated function and instruction")
	}
	callIR := builder.instructionForSSA(function, instruction)
	if callIR == nil {
		return FormatError("ruraq: source call in %s has no MIR instruction", function.RelName)
	}
	for _, edge := range function.Calls {
		if edge != nil && edge.CallSite == callIR {
			return nil
		}
	}
	return addIRCallEdges(builder, function, instruction)
}

func BuildModuleIR(functions []*ssa.Function, sources sourcePackageMap, sourcePackagePath string) (*ModuleIR, error) {
	return buildModuleIRWithOptions(functions, sources, sourcePackagePath, false)
}

// buildModuleIRWithOptions builds a complete MIR module, optionally omitting
// memory proofs and dominator metadata when a caller only needs the translated
// operations and call graph. The reduced form is used for package-global write
// discovery and must not be passed to lowering.
func buildModuleIRWithOptions(functions []*ssa.Function, sources sourcePackageMap, sourcePackagePath string, skipMemoryRefs bool) (*ModuleIR, error) {
	module, _, err := buildModuleIRFrontendWithOptions(functions, sources, sourcePackagePath, skipMemoryRefs, nil)
	if err != nil {
		return nil, err
	}
	if !skipMemoryRefs {
		if err := VerifyModuleIR(module); err != nil {
			return nil, err
		}
		if testing.Testing() {
			if err := module.verify(); err != nil {
				return nil, err
			}
		}
	}
	return module, nil
}

func buildModuleIRFrontend(functions []*ssa.Function, sources sourcePackageMap, sourcePackagePath string) (*ModuleIR, *moduleIRBuilder, error) {
	return buildModuleIRFrontendWithOptions(functions, sources, sourcePackagePath, false, nil)
}

func buildModuleIRFrontendWithAliases(functions []*ssa.Function, sources sourcePackageMap, sourcePackagePath string, aliases map[*ssa.Function]*ssa.Function) (*ModuleIR, *moduleIRBuilder, error) {
	return buildModuleIRFrontendWithOptions(functions, sources, sourcePackagePath, false, aliases)
}

func buildModuleIRFrontendWithOptions(functions []*ssa.Function, sources sourcePackageMap, sourcePackagePath string, skipMemoryRefs bool, aliases map[*ssa.Function]*ssa.Function) (*ModuleIR, *moduleIRBuilder, error) {
	if len(functions) == 0 || functions[0] == nil {
		return nil, nil, FormatError("ruraq: cannot build compiler IR without an entry function")
	}

	module := &ModuleIR{
		SourcePackagePath:   sourcePackagePath,
		Functions:           make([]*FunctionIR, 0, len(functions)),
		FunctionParameterIR: make(map[*ValueIR]FunctionParameterPlanIR),
		InterfaceParamIR:    make(map[*ValueIR]types.Type),
		BoundedRecursionIR:  make(map[*InstructionIR]boundedRecursiveCall),
		EscapeSummaries:     make(map[*FunctionIR]EscapeSummary),
	}
	builder := &moduleIRBuilder{
		module:          module,
		functions:       make(map[*ssa.Function]*FunctionIR, len(functions)),
		sources:         make(map[*FunctionIR]*ssa.Function, len(functions)),
		values:          make(map[*FunctionIR]map[ssa.Value]ValueID, len(functions)),
		instructions:    make(map[*FunctionIR]map[ssa.Instruction]*InstructionIR, len(functions)),
		globals:         make(map[*ssa.Global]*GlobalIR),
		hydratedAliases: aliases,
	}
	for _, source := range functions {
		if source == nil || source.Signature == nil {
			return nil, nil, FormatError("ruraq: reachable function has no SSA signature")
		}
		if _, exists := builder.functions[source]; exists {
			return nil, nil, FormatError("ruraq: duplicate reachable function %s", qualifiedFunction(source))
		}
		object, _ := source.Object().(*types.Func)
		pkgPath := ""
		if source.Pkg != nil && source.Pkg.Pkg != nil {
			pkgPath = source.Pkg.Pkg.Path()
		} else if object != nil && object.Pkg() != nil {
			pkgPath = object.Pkg().Path()
		}
		function := &FunctionIR{
			ID: len(module.Functions), Name: source.Name(), RelName: source.RelString(nil),
			PkgPath: pkgPath, Signature: source.Signature, Object: object,
			Pos: source.Pos(), Synthetic: source.Synthetic,
			TypeArgs: append([]types.Type(nil), source.TypeArgs()...), TypeParams: source.TypeParams(),
			Source: sourcePackageForFunction(source, sources), Syntax: functionSyntax(source),
		}
		builder.functions[source] = function
		builder.sources[function] = source
		builder.values[function] = make(map[ssa.Value]ValueID)
		builder.instructions[function] = make(map[ssa.Instruction]*InstructionIR)
		module.Functions = append(module.Functions, function)
	}
	for oldFn, newFn := range aliases {
		if fnIR := builder.functions[newFn]; fnIR != nil {
			builder.functions[oldFn] = fnIR
		}
	}
	for _, function := range module.Functions {
		source := builder.sources[function]
		if parent := source.Parent(); parent != nil {
			function.Parent = builder.functions[parent]
		}
		origin := source.Origin()
		if origin != nil && origin != source {
			function.Origin = builder.functions[origin]
			if function.Origin == nil {
				function.Origin = functionDescriptorIR(origin)
			}
		}
	}
	module.Entry = module.Functions[0]

	for _, function := range module.Functions {
		if err := buildFunctionIR(builder, function, skipMemoryRefs); err != nil {
			return nil, nil, err
		}
	}
	monomorphizeFuncParamsIR(module, skipMemoryRefs)
	fuseFuncReturningProducersIR(module, skipMemoryRefs)
	parameters, err := planFunctionValueParametersIR(module)
	if err != nil {
		return nil, nil, err
	}
	module.FunctionParameterIR = parameters
	for parameter, plan := range parameters {
		for _, call := range plan.Calls {
			if call == nil || call.Call == nil || call.Block == nil {
				return nil, nil, FormatError("ruraq: callback plan has an incomplete call site")
			}
			edge := &CallEdgeIR{
				Caller: call.Block.Function, Callee: plan.Target, CallSite: call,
				Kind:      CallDirect,
				Arguments: append([]ValueID(nil), call.Call.Args...),
				External:  false, TargetName: qualifiedFunctionIR(plan.Target),
				Position: call.Position, FunctionParameter: parameter,
			}
			call.Block.Function.Calls = append(call.Block.Function.Calls, edge)
			module.CallEdges = append(module.CallEdges, edge)
		}
	}
	if err := annotateGlobalMapDescriptorsIR(module, sources, sourcePackagePath); err != nil {
		return nil, nil, err
	}
	fuseCanonicalLPMLoopsIR(module, sourcePackagePath)
	return module, builder, nil
}

func buildFunctionIR(builder *moduleIRBuilder, function *FunctionIR, skipMemoryRefs bool) error {
	module := builder.module
	source := builder.sources[function]
	blocks := reachableBlocks(source)
	bySourceBlock := make(map[*ssa.BasicBlock]*BlockIR, len(blocks))
	function.Blocks = make([]*BlockIR, 0, len(blocks))
	function.Values = []*ValueIR{nil}
	for index, sourceBlock := range blocks {
		block := &BlockIR{Function: function, Index: index}
		bySourceBlock[sourceBlock] = block
		function.Blocks = append(function.Blocks, block)
	}
	if source.Recover != nil {
		function.Recover = bySourceBlock[source.Recover]
	}
	for _, sourceBlock := range blocks {
		block := bySourceBlock[sourceBlock]
		for _, predecessor := range sourceBlock.Preds {
			if translated := bySourceBlock[predecessor]; translated != nil {
				block.Predecessors = append(block.Predecessors, translated)
			}
		}
		for _, successor := range sourceBlock.Succs {
			if translated := bySourceBlock[successor]; translated != nil {
				block.Successors = append(block.Successors, translated)
			}
		}
	}

	addValue := func(value ssa.Value, kind ValueKind, index int) *ValueIR {
		if value == nil {
			return nil
		}
		if id := builder.valueID(function, value); id != NoValue {
			return function.Value(id)
		}
		id := ValueID(len(function.Values))
		translated := &ValueIR{ID: id, Kind: kind, Name: value.Name(), Type: value.Type(), Pos: value.Pos(), Function: function, Index: index}
		function.Values = append(function.Values, translated)
		builder.values[function][value] = id
		return translated
	}
	for index, parameter := range source.Params {
		function.Params = append(function.Params, addValue(parameter, ValParam, index).ID)
	}
	for index, freeVar := range source.FreeVars {
		function.FreeVars = append(function.FreeVars, addValue(freeVar, ValFreeVar, index).ID)
	}
	for _, sourceBlock := range blocks {
		for _, instruction := range sourceBlock.Instrs {
			if _, debug := instruction.(*ssa.DebugRef); debug {
				continue
			}
			if value, ok := instruction.(ssa.Value); ok {
				addValue(value, ValInstr, 0)
			}
		}
	}

	valueFor := func(value ssa.Value) (ValueID, error) {
		if value == nil {
			return NoValue, nil
		}
		if id := builder.valueID(function, value); id != NoValue {
			return id, nil
		}
		var kind ValueKind
		switch value := value.(type) {
		case *ssa.Const:
			kind = ValConst
		case *ssa.Global:
			kind = ValGlobal
		case *ssa.Function:
			kind = ValFunc
		case *ssa.Builtin:
			kind = ValBuiltin
		case *ssa.Parameter, *ssa.FreeVar:
			return NoValue, FormatError("ruraq: IR value %s belongs to a different function", value.Name())
		case ssa.Instruction:
			return NoValue, FormatError("ruraq: IR value instruction %T was not assigned an ID", value)
		default:
			return NoValue, FormatError("ruraq: unsupported SSA value %T while building IR", value)
		}
		translated := addValue(value, kind, 0)
		switch value := value.(type) {
		case *ssa.Const:
			translated.Const = value.Value
		case *ssa.Global:
			global := builder.globals[value]
			if global == nil {
				object, _ := value.Object().(*types.Var)
				pkgPath := ""
				if object != nil && object.Pkg() != nil {
					pkgPath = object.Pkg().Path()
				}
				global = &GlobalIR{Name: value.Name(), PkgPath: pkgPath, Type: value.Type(), Object: object, Pos: value.Pos()}
				builder.globals[value] = global
				module.Globals = append(module.Globals, global)
			}
			translated.Global = global
		case *ssa.Function:
			translated.Callee = builder.functions[value]
			if translated.Callee == nil {
				translated.ExtFunc = externalFunctionIR(value)
			}
		case *ssa.Builtin:
			translated.Builtin = value.Name()
		}
		return translated.ID, nil
	}

	for _, sourceBlock := range blocks {
		block := bySourceBlock[sourceBlock]
		for _, instruction := range sourceBlock.Instrs {
			if _, debug := instruction.(*ssa.DebugRef); debug {
				continue
			}
			translated, err := translateSSAInstruction(builder, function, instruction, block, bySourceBlock, valueFor)
			if err != nil {
				return err
			}
			block.Instructions = append(block.Instructions, translated)
			builder.instructions[function][instruction] = translated
			seen := make(map[ValueID]struct{}, len(translated.Args))
			for _, id := range translated.Args {
				if id == NoValue {
					continue
				}
				if _, exists := seen[id]; exists {
					continue
				}
				seen[id] = struct{}{}
				if value := function.Value(id); value != nil {
					value.Users = append(value.Users, translated)
				}
			}
		}
	}
	for _, sourceBlock := range blocks {
		for _, instruction := range sourceBlock.Instrs {
			if _, debug := instruction.(*ssa.DebugRef); debug {
				continue
			}
			if err := addIRCallEdges(builder, function, instruction); err != nil {
				return err
			}
		}
	}
	if !skipMemoryRefs {
		buildIRDominatorTree(function, bySourceBlock, blocks)
		populateIRMemoryRefs(module, function)
	}
	return nil
}

func externalFunctionIR(function *ssa.Function) *ExternalFunc {
	if function == nil {
		return nil
	}
	object, _ := function.Object().(*types.Func)
	pkgPath := ""
	if function.Pkg != nil && function.Pkg.Pkg != nil {
		pkgPath = function.Pkg.Pkg.Path()
	} else if object != nil && object.Pkg() != nil {
		pkgPath = object.Pkg().Path()
	}
	result := &ExternalFunc{
		PkgPath: pkgPath, Name: function.Name(), RelName: function.RelString(nil),
		Signature: function.Signature, Object: object,
		TypeArgs:   append([]types.Type(nil), function.TypeArgs()...),
		TypeParams: function.TypeParams(), Synthetic: function.Synthetic,
	}
	if origin := function.Origin(); origin != nil && origin != function {
		originObject, _ := origin.Object().(*types.Func)
		originPath := ""
		if origin.Pkg != nil && origin.Pkg.Pkg != nil {
			originPath = origin.Pkg.Pkg.Path()
		} else if originObject != nil && originObject.Pkg() != nil {
			originPath = originObject.Pkg().Path()
		}
		result.Origin = &ExternalFunc{
			PkgPath: originPath, Name: origin.Name(), RelName: origin.RelString(nil),
			Signature: origin.Signature, Object: originObject,
			TypeArgs:   append([]types.Type(nil), origin.TypeArgs()...),
			TypeParams: origin.TypeParams(), Synthetic: origin.Synthetic,
		}
	}
	return result
}

// functionDescriptorIR preserves metadata from a generic origin when its
// function body isn't part of the reachable module. It is not executable IR.
func functionDescriptorIR(function *ssa.Function) *FunctionIR {
	if function == nil {
		return nil
	}
	object, _ := function.Object().(*types.Func)
	pkgPath := ""
	if function.Pkg != nil && function.Pkg.Pkg != nil {
		pkgPath = function.Pkg.Pkg.Path()
	} else if object != nil && object.Pkg() != nil {
		pkgPath = object.Pkg().Path()
	}
	return &FunctionIR{
		Name: function.Name(), RelName: function.RelString(nil), PkgPath: pkgPath,
		Signature: function.Signature, Object: object, Pos: function.Pos(),
		Synthetic: function.Synthetic, TypeArgs: append([]types.Type(nil), function.TypeArgs()...),
		TypeParams: function.TypeParams(),
	}
}

func buildIRDominatorTree(function *FunctionIR, blocks map[*ssa.BasicBlock]*BlockIR, sourceBlocks []*ssa.BasicBlock) {
	for _, sourceBlock := range sourceBlocks {
		block := blocks[sourceBlock]
		if idom := sourceBlock.Idom(); idom != nil {
			block.Idom = blocks[idom]
			if block.Idom != nil {
				block.Idom.Dominees = append(block.Idom.Dominees, block)
			}
		}
	}
	clock := 0
	var visit func(*BlockIR)
	visit = func(block *BlockIR) {
		clock++
		block.domPre = clock
		for _, child := range block.Dominees {
			visit(child)
		}
		clock++
		block.domPost = clock
	}
	if len(function.Blocks) != 0 {
		visit(function.Blocks[0])
	}
}

func translateSSAInstruction(builder *moduleIRBuilder, function *FunctionIR, instruction ssa.Instruction, block *BlockIR, blocks map[*ssa.BasicBlock]*BlockIR, valueFor func(ssa.Value) (ValueID, error)) (*InstructionIR, error) {
	if _, debug := instruction.(*ssa.DebugRef); debug {
		return nil, FormatError("ruraq: debug references are omitted from compiler IR")
	}
	operation := classifyIROperation(instruction)
	if operation == IROpUnknown {
		return nil, FormatError("ruraq: unsupported SSA instruction %T while building compiler IR", instruction)
	}
	result := &InstructionIR{
		Operation: operation, Position: instruction.Pos(), Block: block,
	}
	if value, ok := instruction.(ssa.Value); ok {
		id, err := valueFor(value)
		if err != nil {
			return nil, err
		}
		result.ID = id
		result.Type = value.Type()
		if irValue := function.Value(id); irValue != nil {
			irValue.Def = result
		}
	}
	if phi, ok := instruction.(*ssa.Phi); ok {
		// Phi edges follow the source block's complete predecessor list. The
		// translated CFG can omit predecessors, so filter values and edges as
		// matching pairs instead of indexing the already-filtered list.
		predecessors := instruction.Block().Preds
		if len(predecessors) != len(phi.Edges) {
			return nil, FormatError("ruraq: phi in %s has %d incoming values for %d predecessors", function.RelName, len(phi.Edges), len(predecessors))
		}
		for index, sourcePredecessor := range predecessors {
			predecessor := blocks[sourcePredecessor]
			if predecessor == nil {
				continue
			}
			id, err := valueFor(phi.Edges[index])
			if err != nil {
				return nil, err
			}
			result.Args = append(result.Args, id)
			result.PhiEdges = append(result.PhiEdges, PhiEdgeIR{Pred: predecessor, Value: id})
		}
	} else {
		operands, err := instructionOperandsInIROrder(instruction)
		if err != nil {
			return nil, err
		}
		for _, operand := range operands {
			id, err := valueFor(operand)
			if err != nil {
				return nil, err
			}
			result.Args = append(result.Args, id)
		}
	}
	var err error
	switch instruction := instruction.(type) {
	case *ssa.Alloc:
		result.Heap = instruction.Heap
	case *ssa.UnOp:
		result.Token, result.CommaOk = instruction.Op, instruction.CommaOk
	case *ssa.BinOp:
		result.Token = instruction.Op
	case *ssa.Field:
		result.FieldIdx = instruction.Field
	case *ssa.FieldAddr:
		result.FieldIdx = instruction.Field
	case *ssa.Extract:
		result.FieldIdx = instruction.Index
	case *ssa.TypeAssert:
		result.Asserted, result.CommaOk = instruction.AssertedType, instruction.CommaOk
	case *ssa.Lookup:
		result.CommaOk = instruction.CommaOk
	case *ssa.Next:
		result.IsString = instruction.IsString
	case *ssa.MakeChan:
		if channel, ok := types.Unalias(instruction.Type()).Underlying().(*types.Chan); ok {
			result.ChanDir = channel.Dir()
		}
	case *ssa.Select:
		result.Select = &SelectDataIR{Blocking: instruction.Blocking}
		for _, state := range instruction.States {
			channelID, err := valueFor(state.Chan)
			if err != nil {
				return nil, err
			}
			sendID, err := valueFor(state.Send)
			if err != nil {
				return nil, err
			}
			result.Select.States = append(result.Select.States, SelectStateIR{
				Dir: state.Dir, Chan: channelID, Send: sendID, Pos: state.Pos,
			})
		}
	case *ssa.If:
		if len(block.Successors) == 1 {
			// Feasible-CFG pruning can remove one constant branch. Preserve the
			// two-way SSA branch shape for lowering by directing both arms to the
			// sole reachable successor.
			result.Targets = []*BlockIR{block.Successors[0], block.Successors[0]}
		} else {
			result.Targets = append(result.Targets, block.Successors...)
		}
	case *ssa.Jump:
		for _, successor := range instruction.Block().Succs {
			if target := blocks[successor]; target != nil {
				result.Targets = append(result.Targets, target)
			}
		}
	case *ssa.Call:
		result.Call, err = translateCallCommon(builder, function, &instruction.Call, valueFor)
		if err != nil {
			return nil, err
		}
		if result.Call != nil && result.Call.StaticExt != nil &&
			isExternalPackageFunction(result.Call.StaticExt, "internal/bytealg") &&
			result.Call.StaticExt.Name == "MakeNoZero" && len(result.Call.Args) == 1 {
			n := result.Call.Args[0]
			result.Operation = IROpMakeSlice
			result.Args = []ValueID{n, n}
			result.Call = nil
		}
	case *ssa.Go:
		result.Call, err = translateCallCommon(builder, function, &instruction.Call, valueFor)
		if err != nil {
			return nil, err
		}
	case *ssa.Defer:
		result.Call, err = translateCallCommon(builder, function, &instruction.Call, valueFor)
		if err != nil {
			return nil, err
		}
	}
	return result, nil
}

func instructionOperandsInIROrder(instruction ssa.Instruction) ([]ssa.Value, error) {
	switch instruction := instruction.(type) {
	case *ssa.Alloc, *ssa.RunDefers, *ssa.Jump:
		return nil, nil
	case *ssa.Phi:
		return append([]ssa.Value(nil), instruction.Edges...), nil
	case *ssa.Call:
		return callOperandsInIROrder(&instruction.Call), nil
	case *ssa.Go:
		return callOperandsInIROrder(&instruction.Call), nil
	case *ssa.Defer:
		return callOperandsInIROrder(&instruction.Call), nil
	case *ssa.Store:
		return []ssa.Value{instruction.Addr, instruction.Val}, nil
	case *ssa.UnOp:
		return []ssa.Value{instruction.X}, nil
	case *ssa.BinOp:
		return []ssa.Value{instruction.X, instruction.Y}, nil
	case *ssa.Convert:
		return []ssa.Value{instruction.X}, nil
	case *ssa.MultiConvert:
		return []ssa.Value{instruction.X}, nil
	case *ssa.ChangeType:
		return []ssa.Value{instruction.X}, nil
	case *ssa.ChangeInterface:
		return []ssa.Value{instruction.X}, nil
	case *ssa.MakeInterface:
		return []ssa.Value{instruction.X}, nil
	case *ssa.SliceToArrayPointer:
		return []ssa.Value{instruction.X}, nil
	case *ssa.TypeAssert:
		return []ssa.Value{instruction.X}, nil
	case *ssa.Field:
		return []ssa.Value{instruction.X}, nil
	case *ssa.FieldAddr:
		return []ssa.Value{instruction.X}, nil
	case *ssa.Index:
		return []ssa.Value{instruction.X, instruction.Index}, nil
	case *ssa.IndexAddr:
		return []ssa.Value{instruction.X, instruction.Index}, nil
	case *ssa.Extract:
		return []ssa.Value{instruction.Tuple}, nil
	case *ssa.Slice:
		return []ssa.Value{instruction.X, instruction.Low, instruction.High, instruction.Max}, nil
	case *ssa.MakeSlice:
		return []ssa.Value{instruction.Len, instruction.Cap}, nil
	case *ssa.MakeMap:
		return []ssa.Value{instruction.Reserve}, nil
	case *ssa.MakeChan:
		return []ssa.Value{instruction.Size}, nil
	case *ssa.MakeClosure:
		return append([]ssa.Value{instruction.Fn}, instruction.Bindings...), nil
	case *ssa.Send:
		return []ssa.Value{instruction.Chan, instruction.X}, nil
	case *ssa.Select:
		var values []ssa.Value
		for _, state := range instruction.States {
			values = append(values, state.Chan)
			if state.Dir == types.SendOnly {
				values = append(values, state.Send)
			}
		}
		return values, nil
	case *ssa.Lookup:
		return []ssa.Value{instruction.X, instruction.Index}, nil
	case *ssa.MapUpdate:
		return []ssa.Value{instruction.Map, instruction.Key, instruction.Value}, nil
	case *ssa.Range:
		return []ssa.Value{instruction.X}, nil
	case *ssa.Next:
		return []ssa.Value{instruction.Iter}, nil
	case *ssa.If:
		return []ssa.Value{instruction.Cond}, nil
	case *ssa.Return:
		return append([]ssa.Value(nil), instruction.Results...), nil
	case *ssa.Panic:
		return []ssa.Value{instruction.X}, nil
	default:
		return nil, FormatError("ruraq: no operand translation for SSA instruction %T", instruction)
	}
}

func callOperandsInIROrder(call *ssa.CallCommon) []ssa.Value {
	if call == nil {
		return nil
	}
	values := make([]ssa.Value, 0, len(call.Args)+1)
	values = append(values, call.Value)
	values = append(values, call.Args...)
	return values
}

// staticCallTarget prefers a closure's actual function object over SSA's
// convenience StaticCallee result. For bound method values, StaticCallee may
// describe the method body while MakeClosure.Fn is the generated thunk that
// owns the receiver capture.
func staticCallTarget(call *ssa.CallCommon) *ssa.Function {
	if call == nil {
		return nil
	}
	if closure, ok := call.Value.(*ssa.MakeClosure); ok {
		if target, ok := closure.Fn.(*ssa.Function); ok {
			return target
		}
	}
	return call.StaticCallee()
}

func translateCallCommon(builder *moduleIRBuilder, caller *FunctionIR, common *ssa.CallCommon, valueFor func(ssa.Value) (ValueID, error)) (*CallCommonIR, error) {
	if common == nil {
		return nil, nil
	}
	valueID, err := valueFor(common.Value)
	if err != nil {
		return nil, err
	}
	call := &CallCommonIR{
		IsInvoke: common.IsInvoke(), Value: valueID, Method: common.Method,
		CallSignature: common.Signature(), Pos: common.Pos(),
	}
	for _, argument := range common.Args {
		id, err := valueFor(argument)
		if err != nil {
			return nil, err
		}
		call.Args = append(call.Args, id)
	}
	if callee := staticCallTarget(common); callee != nil {
		call.StaticCallee = builder.functions[callee]
		if call.StaticCallee == nil {
			call.StaticExt = externalFunctionIR(callee)
		}
		call.TypeArgs = append([]types.Type(nil), callee.TypeArgs()...)
	}
	if call.Value != NoValue {
		if value := caller.Value(call.Value); value != nil {
			call.Builtin = value.Builtin
		}
	}
	return call, nil
}

func classifyIROperation(instruction ssa.Instruction) IROperation {
	switch instruction.(type) {
	case *ssa.Alloc:
		return IROpAlloc
	case *ssa.Phi:
		return IROpPhi
	case *ssa.Call:
		return IROpCall
	case *ssa.Go:
		return IROpGo
	case *ssa.Defer:
		return IROpDefer
	case *ssa.RunDefers:
		return IROpRunDefers
	case *ssa.Store:
		return IROpStore
	case *ssa.UnOp:
		return IROpUnOp
	case *ssa.BinOp:
		return IROpBinOp
	case *ssa.Convert:
		return IROpConvert
	case *ssa.ChangeType:
		return IROpChangeType
	case *ssa.Field:
		return IROpField
	case *ssa.FieldAddr:
		return IROpFieldAddr
	case *ssa.Index:
		return IROpIndex
	case *ssa.IndexAddr:
		return IROpIndexAddr
	case *ssa.Slice:
		return IROpSlice
	case *ssa.MakeSlice:
		return IROpMakeSlice
	case *ssa.MakeMap:
		return IROpMakeMap
	case *ssa.MakeChan:
		return IROpMakeChan
	case *ssa.MakeClosure:
		return IROpMakeClosure
	case *ssa.Send:
		return IROpSend
	case *ssa.Select:
		return IROpSelect
	case *ssa.Lookup:
		return IROpLookup
	case *ssa.MapUpdate:
		return IROpMapUpdate
	case *ssa.Range:
		return IROpRange
	case *ssa.Next:
		return IROpNext
	case *ssa.If:
		return IROpIf
	case *ssa.Jump:
		return IROpJump
	case *ssa.Return:
		return IROpReturn
	case *ssa.Panic:
		return IROpPanic
	case *ssa.Extract:
		return IROpExtract
	case *ssa.ChangeInterface:
		return IROpChangeInterface
	case *ssa.MakeInterface:
		return IROpMakeInterface
	case *ssa.TypeAssert:
		return IROpTypeAssert
	case *ssa.MultiConvert:
		return IROpMultiConvert
	case *ssa.SliceToArrayPointer:
		return IROpSliceToArrayPointer
	default:
		return IROpUnknown
	}
}

func addIRCallEdges(builder *moduleIRBuilder, caller *FunctionIR, instruction ssa.Instruction) error {
	if call, ok := instruction.(*ssa.Call); ok && builder.boundedRecursion[call].results != nil {
		return nil
	}
	common, kind, call := instructionCall(instruction)
	if common == nil {
		return nil
	}
	arguments := append([]ssa.Value(nil), common.Args...)
	if kind == CallAsynchronous {
		callee, closure, err := asyncLaunchTarget(common)
		if err != nil {
			return WrapError(fmt.Sprintf("ruraq: build IR for %s at %s", caller.RelName, caller.Source.Fset.Position(instruction.Pos())), err)
		}
		captures := closureBindings(closure)
		if _, err := appendIRCallEdge(builder, caller, instruction, kind, callee, arguments, captures); err != nil {
			return err
		}
		return nil
	}
	if common.IsInvoke() && call != nil {
		targets, resolved := resolveStaticInterfaceCallsWithAliases(call, builder.interfaceParamTypes, builder.hydratedAliases)
		if !resolved || len(targets) == 0 {
			return nil // reachableFunctions emits the source-located diagnostic.
		}
		callIR := builder.instructionForSSA(caller, instruction)
		if callIR == nil || callIR.Call == nil {
			return FormatError("ruraq: interface call in %s has no translated call metadata", caller.RelName)
		}
		for _, target := range targets {
			invokeArgs := make([]ssa.Value, 0, len(arguments)+1)
			receiver := target.receiver
			if target.payloadInSlot {
				// MakeInterface snapshots its concrete value at the conversion
				// point. Calls must read that payload, rather than reload the
				// source variable after it may have changed.
				receiver = call.Call.Value
			}
			invokeArgs = append(invokeArgs, receiver)
			invokeArgs = append(invokeArgs, arguments...)
			edge, err := appendIRCallEdge(builder, caller, instruction, CallInterface, target.function, invokeArgs, nil)
			if err != nil {
				return err
			}
			if edge.Callee != nil {
				callIR.Call.StaticTargets = appendUniqueFunctionIR(callIR.Call.StaticTargets, edge.Callee)
			} else {
				ext := externalFunctionIR(target.function)
				prevLen := len(callIR.Call.ExternalTargets)
				callIR.Call.ExternalTargets = appendUniqueExternalIR(callIR.Call.ExternalTargets, ext)
				if len(callIR.Call.ExternalTargets) > prevLen {
					callIR.Call.TargetResolutions = append(callIR.Call.TargetResolutions, resolveCallTarget(ext, builder.module.SourcePackagePath, false))
				}
			}
		}
		if len(callIR.Call.StaticTargets) == 1 && len(callIR.Call.ExternalTargets) == 0 {
			callIR.Call.StaticCallee = callIR.Call.StaticTargets[0]
			callIR.Call.StaticResolution = callResolution{kind: callResolveOrdinaryBody}
		} else if len(callIR.Call.StaticTargets) == 0 && len(callIR.Call.ExternalTargets) == 1 {
			callIR.Call.StaticResolution = callIR.Call.TargetResolutions[0]
		}
		return nil
	}
	if call != nil && staticCallTarget(common) == nil {
		targets, resolved := resolveStaticFunctionCallTargets(call)
		if !resolved {
			return nil // reachableFunctions emits the source-located diagnostic.
		}
		callIR := builder.instructionForSSA(caller, instruction)
		if callIR == nil || callIR.Call == nil {
			return FormatError("ruraq: function-value call in %s has no translated call metadata", caller.RelName)
		}
		for _, target := range targets {
			edge, err := appendIRCallEdge(builder, caller, instruction, CallDirect, target, arguments, nil)
			if err != nil {
				return err
			}
			if edge.Callee != nil {
				callIR.Call.StaticTargets = appendUniqueFunctionIR(callIR.Call.StaticTargets, edge.Callee)
			} else {
				ext := externalFunctionIR(target)
				prevLen := len(callIR.Call.ExternalTargets)
				callIR.Call.ExternalTargets = appendUniqueExternalIR(callIR.Call.ExternalTargets, ext)
				if len(callIR.Call.ExternalTargets) > prevLen {
					callIR.Call.TargetResolutions = append(callIR.Call.TargetResolutions, resolveCallTarget(ext, builder.module.SourcePackagePath, false))
				}
			}
		}
		if len(callIR.Call.StaticTargets) == 1 && len(callIR.Call.ExternalTargets) == 0 {
			callIR.Call.StaticCallee = callIR.Call.StaticTargets[0]
			callIR.Call.StaticResolution = callResolution{kind: callResolveOrdinaryBody}
		} else if len(callIR.Call.StaticTargets) == 0 && len(callIR.Call.ExternalTargets) == 1 {
			callIR.Call.StaticResolution = callIR.Call.TargetResolutions[0]
		}
		return nil
	}
	callee := staticCallTarget(common)
	if callee == nil {
		return nil // Builtins and compiler intrinsics are resolved by later passes.
	}
	external := externalFunctionIR(callee)
	hasBody := len(callee.Blocks) != 0 || builder.functionForSSA(callee) != nil
	res := resolveCallTarget(external, builder.module.SourcePackagePath, hasBody)
	if callIR := builder.instructionForSSA(caller, instruction); callIR != nil && callIR.Call != nil {
		callIR.Call.StaticResolution = res
	}
	if !res.visitsBody() {
		return nil // Mandatory boundary or exact specialization is lowered directly.
	}
	closure, _ := common.Value.(*ssa.MakeClosure)
	if _, err := appendIRCallEdge(builder, caller, instruction, kind, callee, arguments, closureBindings(closure)); err != nil {
		return err
	}
	return nil
}

func appendUniqueExternalIR(functions []*ExternalFunc, function *ExternalFunc) []*ExternalFunc {
	if function == nil {
		return functions
	}
	for _, existing := range functions {
		if existing == function || existing.PkgPath == function.PkgPath && existing.RelName == function.RelName &&
			types.Identical(existing.Signature, function.Signature) {
			return functions
		}
	}
	return append(functions, function)
}

func instructionCall(instruction ssa.Instruction) (*ssa.CallCommon, CallKind, *ssa.Call) {
	switch instruction := instruction.(type) {
	case *ssa.Call:
		kind := CallDirect
		if instruction.Call.IsInvoke() {
			kind = CallInterface
		}
		return &instruction.Call, kind, instruction
	case *ssa.Go:
		return &instruction.Call, CallAsynchronous, nil
	case *ssa.Defer:
		return &instruction.Call, CallDeferred, nil
	default:
		return nil, 0, nil
	}
}

func closureBindings(closure *ssa.MakeClosure) []ssa.Value {
	if closure == nil {
		return nil
	}
	return append([]ssa.Value(nil), closure.Bindings...)
}

func appendIRCallEdge(builder *moduleIRBuilder, caller *FunctionIR, callsite ssa.Instruction, kind CallKind, callee *ssa.Function, arguments, captures []ssa.Value) (*CallEdgeIR, error) {
	if builder == nil || caller == nil || callsite == nil || callee == nil {
		return nil, FormatError("ruraq: cannot translate an incomplete call edge")
	}
	module := builder.module
	calleeIR := builder.functionForSSA(callee)
	callsiteIR := builder.instructionForSSA(caller, callsite)
	if callsiteIR == nil {
		return nil, FormatError("ruraq: call in %s at %d has no translated instruction", caller.RelName, callsite.Pos())
	}
	edge := &CallEdgeIR{
		Caller:     caller,
		Callee:     calleeIR,
		CallSite:   callsiteIR,
		Kind:       kind,
		External:   calleeIR == nil,
		TargetName: qualifiedFunction(callee),
		Position:   callsite.Pos(),
	}
	for _, argument := range arguments {
		id, err := builder.requireValueID(caller, argument, "call argument")
		if err != nil {
			return nil, err
		}
		edge.Arguments = append(edge.Arguments, id)
	}
	for _, capture := range captures {
		id, err := builder.requireValueID(caller, capture, "closure capture")
		if err != nil {
			return nil, err
		}
		edge.Captures = append(edge.Captures, id)
	}
	caller.Calls = append(caller.Calls, edge)
	module.CallEdges = append(module.CallEdges, edge)
	if edge.Callee != nil {
		module.Proofs = append(module.Proofs, ProofWitness{
			Rule:     ProofStaticCallTarget,
			Function: qualifiedFunctionIR(caller),
			Position: edge.Position,
			Subject:  edge.TargetName,
			Reason:   "call target is statically known in the reachable module",
		})
	}
	return edge, nil
}

// VerifyModuleIR checks the structural invariants shared by semantic analysis,
// resource planning, and code generation. It deliberately does not bless an
// unknown operation; the semantic validator still decides whether that
// operation has a supported lowering.
func VerifyModuleIR(module *ModuleIR) error {
	if module == nil || module.Entry == nil || len(module.Functions) == 0 {
		return rejectIR("module has no entry function")
	}
	if module.Functions[0] != module.Entry {
		return rejectIR("entry function is not first in deterministic function order")
	}
	proofs := indexModuleProofs(module.Proofs)

	functions := make(map[*FunctionIR]struct{}, len(module.Functions))
	moduleEdges := make(map[*CallEdgeIR]int, len(module.CallEdges))
	for _, edge := range module.CallEdges {
		if edge == nil {
			return rejectIR("module contains a nil call edge")
		}
		moduleEdges[edge]++
	}
	for _, function := range module.Functions {
		if function == nil {
			return rejectIR("module contains a nil function")
		}
		if _, exists := functions[function]; exists {
			return rejectIR("module contains a duplicate function")
		}
		functions[function] = struct{}{}
	}
	for _, function := range module.Functions {
		if err := verifyFunctionIR(module, function, functions, proofs); err != nil {
			return err
		}
		if err := verifyFunctionSealedIR(function); err != nil {
			return err
		}
		if err := verifyFunctionEffectProofs(module, function, proofs); err != nil {
			return err
		}
		if err := verifyFunctionEscapeProofs(module, function, proofs); err != nil {
			return err
		}
	}
	functionEdges := make(map[*CallEdgeIR]int, len(module.CallEdges))
	for _, function := range module.Functions {
		for _, edge := range function.Calls {
			if edge == nil {
				return rejectIR("function contains a nil call edge")
			}
			functionEdges[edge]++
		}
	}
	for _, edge := range module.CallEdges {
		if edge.Caller == nil || edge.CallSite == nil {
			return rejectIR("module contains an incomplete call edge")
		}
		if moduleEdges[edge] != 1 || functionEdges[edge] != 1 {
			return rejectIR("call edge is missing from or duplicated in its owning function")
		}
		if _, ok := functions[edge.Caller]; !ok {
			return rejectIR("call edge caller is outside the module")
		}
		if edge.Callee != nil {
			if _, ok := functions[edge.Callee]; !ok || edge.External {
				return rejectIR("internal call edge has inconsistent target classification")
			}
		} else if !edge.External {
			return rejectIR("unresolved call edge is not marked external")
		}
		if edge.CallSite.Block == nil || edge.CallSite.Block.Function != edge.Caller {
			return rejectIR("call edge site is outside its caller")
		}
		if !isCallOperationIR(edge.CallSite.Operation) || !containsInstruction(edge.CallSite.Block.Instructions, edge.CallSite) {
			return rejectIR("call edge site is not a call instruction in its caller")
		}
		for _, id := range edge.Arguments {
			if edge.Caller.Value(id) == nil {
				return rejectIR("call edge argument refers outside its caller")
			}
		}
		for _, id := range edge.Captures {
			if edge.Caller.Value(id) == nil {
				return rejectIR("call edge capture refers outside its caller")
			}
		}
		if edge.FunctionParameter != nil && (edge.FunctionParameter.Function != edge.Caller || edge.FunctionParameter.Kind != ValParam) {
			return rejectIR("callback call edge parameter is outside its caller")
		}
	}
	for edge := range functionEdges {
		if moduleEdges[edge] != 1 {
			return rejectIR("function call edge is absent from the module call list")
		}
	}
	return nil
}

type moduleProofIndex struct {
	memory  map[irMemoryProofKey]struct{}
	escapes map[irEscapeProofKey]struct{}
}

type irMemoryProofKey struct {
	rule       ProofRule
	function   string
	position   token.Pos
	origin     *ValueIR
	accessMode MemoryAccessMode
	hasAccess  bool
	access     MemoryAccess
}

type irEscapeProofKey struct {
	function string
	position token.Pos
	origin   *ValueIR
	subject  string
	reason   string
}

func indexModuleProofs(proofs []ProofWitness) moduleProofIndex {
	index := moduleProofIndex{
		memory:  make(map[irMemoryProofKey]struct{}, len(proofs)),
		escapes: make(map[irEscapeProofKey]struct{}),
	}
	for _, proof := range proofs {
		switch proof.Rule {
		case ProofMemoryUnknown:
			index.memory[irMemoryProofKey{
				rule: proof.Rule, function: proof.Function, position: proof.Position,
				origin: proof.Origin, accessMode: proof.AccessMode,
			}] = struct{}{}
		case ProofMemoryRegion, ProofMemoryRange, ProofPointerClass:
			index.memory[irMemoryProofKey{
				rule: proof.Rule, function: proof.Function, position: proof.Position,
				origin: proof.Origin, accessMode: proof.AccessMode,
				hasAccess: proof.HasMemoryAccess, access: proof.MemoryAccess,
			}] = struct{}{}
		case ProofEscapeAnalysis:
			index.escapes[irEscapeProofKey{
				function: proof.Function, position: proof.Position, origin: proof.Origin,
				subject: proof.Subject, reason: proof.Reason,
			}] = struct{}{}
		}
	}
	return index
}

func isCallOperationIR(operation IROperation) bool {
	return operation == IROpCall || operation == IROpGo || operation == IROpDefer
}

func containsInstruction(instructions []*InstructionIR, target *InstructionIR) bool {
	for _, instruction := range instructions {
		if instruction == target {
			return true
		}
	}
	return false
}

func verifyFunctionEscapeProofs(module *ModuleIR, function *FunctionIR, proofs moduleProofIndex) error {
	if len(module.EscapeSummaries) == 0 {
		return nil
	}
	summary, ok := module.EscapeSummaries[function]
	if !ok {
		return rejectIR("function is missing its escape summary")
	}
	for index := range summary.Parameters {
		if index < 0 || index >= len(function.Params) {
			return rejectIR("escape summary refers to a nonexistent parameter")
		}
	}
	for index := range summary.Captures {
		if index < 0 || index >= len(function.FreeVars) {
			return rejectIR("escape summary refers to a nonexistent closure capture")
		}
	}
	for region := range summary.Regions {
		found := false
		for fact := range summary.Facts {
			if fact.Region == region {
				found = true
				break
			}
		}
		if !found {
			return rejectIR("escape region has no source-value provenance")
		}
	}
	for index := range summary.Parameters {
		if !escapeSummaryHasFormalFact(summary, RegionBorrowed, index) {
			return rejectIR("escaped parameter has no source-value provenance")
		}
	}
	for index := range summary.Captures {
		if !escapeSummaryHasFormalFact(summary, RegionCaptured, index) {
			return rejectIR("escaped closure capture has no source-value provenance")
		}
	}
	for fact := range summary.Facts {
		origin := "<unknown>"
		if fact.Origin != nil {
			origin = fact.Origin.String()
		}
		subject := fmt.Sprintf("%s rooted at %s crosses a lifetime boundary", origin, memoryRegionOwnerName(fact.Region))
		_, found := proofs.escapes[irEscapeProofKey{
			function: qualifiedFunctionIR(function), position: fact.Position, origin: fact.Origin,
			subject: subject, reason: fact.Reason,
		}]
		if !found || fact.Origin == nil {
			return rejectIR("escape fact lacks a source-located lifetime witness")
		}
	}
	return nil
}

func escapeSummaryHasFormalFact(summary EscapeSummary, kind RegionKind, index int) bool {
	for fact := range summary.Facts {
		if fact.Region.Kind != kind {
			continue
		}
		if kind == RegionBorrowed && fact.Region.ParameterIndex == index || kind == RegionCaptured && fact.Region.CaptureIndex == index {
			return true
		}
	}
	return false
}

func verifyFunctionIR(module *ModuleIR, function *FunctionIR, moduleFunctions map[*FunctionIR]struct{}, proofs moduleProofIndex) error {
	blocks := make(map[*BlockIR]struct{}, len(function.Blocks))
	for index, block := range function.Blocks {
		if block == nil || block.Index != index || block.Function != function {
			return rejectIR("function block order or identity is invalid")
		}
		if _, exists := blocks[block]; exists {
			return rejectIR("function contains a duplicate basic block")
		}
		blocks[block] = struct{}{}
		for _, instructionIR := range block.Instructions {
			if instructionIR == nil || instructionIR.Block != block {
				return rejectIR("IR instruction order or parent block is invalid")
			}
			if err := verifyInstructionMemoryAnnotations(module, function, instructionIR); err != nil {
				return err
			}
			// IROpUnknown is recorded for the semantic pass to reject at the source
			// location if no operation-specific rule handles it.
			for _, operandID := range instructionIR.Args {
				if operandID == NoValue {
					continue
				}
				operand := function.Value(operandID)
				if operand == nil || operand.Type == nil {
					return rejectIR("instruction has a nil or untyped operand")
				}
			}
			if err := verifyMemoryRefs(instructionIR.Reads); err != nil {
				return err
			}
			if err := verifyMemoryRefs(instructionIR.Writes); err != nil {
				return err
			}
			if err := verifyMemoryRefProofs(proofs, function, instructionIR, instructionIR.Reads, MemoryRead); err != nil {
				return err
			}
			if err := verifyMemoryRefProofs(proofs, function, instructionIR, instructionIR.Writes, MemoryWrite); err != nil {
				return err
			}
		}
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			switch instruction.Operation {
			case IROpIf:
				if len(instruction.Targets) != 2 ||
					!(len(block.Successors) == 2 && instruction.Targets[0] == block.Successors[0] && instruction.Targets[1] == block.Successors[1]) &&
						!(len(block.Successors) == 1 && instruction.Targets[0] == block.Successors[0] && instruction.Targets[1] == block.Successors[0]) {
					return rejectIR("if instruction targets do not match its two CFG successors")
				}
			case IROpJump:
				if len(instruction.Targets) != 1 || len(block.Successors) != 1 || instruction.Targets[0] != block.Successors[0] {
					return rejectIR("jump instruction target does not match its CFG successor")
				}
			default:
				if len(instruction.Targets) != 0 {
					return rejectIR("non-branch instruction contains control-flow targets")
				}
			}
		}
		for _, successor := range block.Successors {
			if _, exists := blocks[successor]; successor == nil || !exists || successor.Function != function || !containsBlock(successor.Predecessors, block) {
				return rejectIR("CFG successor and predecessor lists disagree")
			}
		}
		for _, predecessor := range block.Predecessors {
			if _, exists := blocks[predecessor]; predecessor == nil || !exists || predecessor.Function != function || !containsBlock(predecessor.Successors, block) {
				return rejectIR("CFG predecessor and successor lists disagree")
			}
		}
	}
	for _, edge := range function.Calls {
		if edge == nil {
			return rejectIR("function contains a nil call edge")
		}
		if edge.Caller != function {
			return rejectIR("function call edge has a different caller")
		}
		if edge.Callee != nil {
			if _, ok := moduleFunctions[edge.Callee]; !ok {
				return rejectIR("call edge target is outside the reachable function set")
			}
		}
		for _, id := range edge.Arguments {
			if function.Value(id) == nil {
				return rejectIR("call edge argument refers outside its caller")
			}
		}
		for _, id := range edge.Captures {
			if function.Value(id) == nil {
				return rejectIR("call edge capture refers outside its caller")
			}
		}
	}
	return nil
}

func verifyFunctionSealedIR(function *FunctionIR) error {
	if function == nil || len(function.Values) == 0 || function.Values[0] != nil {
		return rejectIR("function value table must reserve ValueID 0 for NoValue")
	}
	blocks := make(map[*BlockIR]struct{}, len(function.Blocks))
	instructionOrder := make(map[*InstructionIR]int)
	for _, block := range function.Blocks {
		if block == nil || block.Function != function {
			return rejectIR("block has no owning function")
		}
		blocks[block] = struct{}{}
		for index, instruction := range block.Instructions {
			if instruction == nil || instruction.Block != block {
				return rejectIR("instruction has no owning block")
			}
			if _, duplicate := instructionOrder[instruction]; duplicate {
				return rejectIR("instruction appears in multiple block positions")
			}
			instructionOrder[instruction] = index
		}
	}
	for index, value := range function.Values {
		if index == 0 {
			continue
		}
		if value == nil || value.Function != function || value.ID != ValueID(index) || value.Kind == ValInvalid {
			return rejectIR("function value table has an invalid or non-dense ValueID")
		}
		if value.Kind == ValInstr {
			if value.Def == nil || value.Def.ID != value.ID || value.Def.Block == nil || value.Def.Block.Function != function {
				return rejectIR("instruction value has no matching definition")
			}
			if _, present := instructionOrder[value.Def]; !present {
				return rejectIR("instruction value definition is absent from its block")
			}
		} else if value.Def != nil {
			return rejectIR("non-instruction value has an instruction definition")
		}
		switch value.Kind {
		case ValParam:
			if value.Index < 0 || value.Index >= len(function.Params) || function.Params[value.Index] != value.ID {
				return rejectIR("parameter value has an invalid function index")
			}
		case ValFreeVar:
			if value.Index < 0 || value.Index >= len(function.FreeVars) || function.FreeVars[value.Index] != value.ID {
				return rejectIR("free variable value has an invalid function index")
			}
		case ValConst:
			if value.Type == nil {
				return rejectIR("constant value has no Go type")
			}
		case ValGlobal:
			if value.Global == nil {
				return rejectIR("global value has no global descriptor")
			}
		case ValFunc:
			if value.Callee == nil && value.ExtFunc == nil {
				return rejectIR("function value has no function descriptor")
			}
		}
		seenUsers := make(map[*InstructionIR]struct{}, len(value.Users))
		for _, user := range value.Users {
			if user == nil || user.Block == nil || user.Block.Function != function {
				return rejectIR("value use refers outside its owning function")
			}
			if _, duplicate := seenUsers[user]; duplicate {
				return rejectIR("value use list contains a duplicate instruction")
			}
			seenUsers[user] = struct{}{}
			found := false
			for _, arg := range user.Args {
				if arg == value.ID {
					found = true
					break
				}
			}
			if !found {
				return rejectIR("value user edge is not represented by an instruction argument")
			}
		}
	}
	for _, block := range function.Blocks {
		if block == nil || block.Function != function {
			return rejectIR("block has no owning function")
		}
		for _, instruction := range block.Instructions {
			if instruction == nil || instruction.Operation == IROpUnknown {
				return rejectIR("instruction is missing a supported operation")
			}
			if instruction.ID != NoValue {
				value := function.Value(instruction.ID)
				if value == nil || value.Def != instruction || !sameType(value.Type, instruction.Type) {
					return rejectIR("instruction result ID does not match its value definition")
				}
			}
			for _, arg := range instruction.Args {
				if arg == NoValue {
					continue
				}
				value := function.Value(arg)
				if value == nil {
					return rejectIR("instruction argument refers to an unknown ValueID")
				}
				foundUser := false
				for _, user := range value.Users {
					if user == instruction {
						foundUser = true
						break
					}
				}
				if !foundUser {
					return rejectIR("instruction argument has no matching value user edge")
				}
			}
			if instruction.Operation != IROpPhi {
				for _, arg := range instruction.Args {
					if arg == NoValue {
						continue
					}
					if !valueAvailableAtInstruction(function.Value(arg), instruction, instructionOrder) {
						return rejectIR("instruction operand is not defined along every path to its use")
					}
				}
			}
			if instruction.Operation == IROpPhi {
				if len(instruction.PhiEdges) != len(block.Predecessors) {
					return rejectIR("phi edge count differs from block predecessor count")
				}
				if len(instruction.Args) != len(instruction.PhiEdges) {
					return rejectIR("phi operand count differs from its incoming edge count")
				}
				for index, edge := range instruction.PhiEdges {
					value := function.Value(edge.Value)
					if edge.Pred != block.Predecessors[index] || value == nil || instruction.Args[index] != edge.Value {
						return rejectIR("phi edge does not match its predecessor or value")
					}
					if !sameType(value.Type, instruction.Type) || !valueAvailableAtBlockEnd(value, edge.Pred, instructionOrder) {
						return rejectIR("phi operand has an incompatible type or is unavailable on its incoming edge")
					}
				}
			}
			for _, target := range instruction.Targets {
				if target == nil || target.Function != function || !containsBlock(block.Successors, target) {
					return rejectIR("control-flow target is not a successor of its block")
				}
			}
		}
	}
	domPreorder := function.DomPreorder()
	if len(domPreorder) != len(function.Blocks) {
		return rejectIR("dominator tree does not cover every function block")
	}
	if len(function.Blocks) != 0 && domPreorder[0] != function.Blocks[0] {
		return rejectIR("dominator preorder does not start at the entry block")
	}
	preorderBlocks := make(map[*BlockIR]struct{}, len(domPreorder))
	domineeParents := make(map[*BlockIR]int, len(function.Blocks))
	preIntervals := make(map[int]*BlockIR, len(function.Blocks))
	postIntervals := make(map[int]*BlockIR, len(function.Blocks))
	for _, block := range domPreorder {
		if _, exists := blocks[block]; !exists {
			return rejectIR("dominator preorder contains a block outside its function")
		}
		if _, duplicate := preorderBlocks[block]; duplicate {
			return rejectIR("dominator preorder contains a duplicate block")
		}
		preorderBlocks[block] = struct{}{}
	}
	if len(function.Blocks) != 0 && function.Blocks[0].Idom != nil {
		return rejectIR("entry block has an immediate dominator")
	}
	for index, block := range function.Blocks {
		if block.domPre <= 0 || block.domPost <= block.domPre {
			return rejectIR("dominator interval is invalid")
		}
		if previous := preIntervals[block.domPre]; previous != nil && previous != block {
			return rejectIR("dominator preorder intervals overlap at an entry timestamp")
		}
		if previous := postIntervals[block.domPost]; previous != nil && previous != block {
			return rejectIR("dominator preorder intervals overlap at an exit timestamp")
		}
		preIntervals[block.domPre] = block
		postIntervals[block.domPost] = block
		if index != 0 && (block.Idom == nil || block.Idom.Function != function || !block.Idom.Dominates(block)) {
			return rejectIR("non-entry block has no valid immediate dominator")
		}
		children := make(map[*BlockIR]struct{}, len(block.Dominees))
		for _, child := range block.Dominees {
			if child == nil || child.Function != function || child.Idom != block {
				return rejectIR("dominator parent and child lists disagree")
			}
			if _, duplicate := children[child]; duplicate {
				return rejectIR("dominator child is listed more than once")
			}
			children[child] = struct{}{}
			if block.domPre >= child.domPre || child.domPost >= block.domPost {
				return rejectIR("dominator child interval is outside its parent")
			}
			domineeParents[child]++
		}
		childrenByPreorder := append([]*BlockIR(nil), block.Dominees...)
		sort.Slice(childrenByPreorder, func(i, j int) bool {
			return childrenByPreorder[i].domPre < childrenByPreorder[j].domPre
		})
		for childIndex := 1; childIndex < len(childrenByPreorder); childIndex++ {
			if childrenByPreorder[childIndex-1].domPost >= childrenByPreorder[childIndex].domPre {
				return rejectIR("sibling dominator intervals overlap")
			}
		}
	}
	for index, block := range function.Blocks {
		if index == 0 {
			if domineeCount := domineeParents[block]; domineeCount != 0 {
				return rejectIR("entry block is listed as a dominator child")
			}
		} else if domineeParents[block] != 1 {
			return rejectIR("non-entry block is not listed exactly once under its immediate dominator")
		}
	}
	return nil
}

func valueAvailableAtInstruction(value *ValueIR, use *InstructionIR, order map[*InstructionIR]int) bool {
	if value == nil || use == nil || use.Block == nil || value.Function != use.Block.Function {
		return false
	}
	if value.Kind != ValInstr {
		return true
	}
	definition := value.Def
	if definition == nil || definition.Block == nil {
		return false
	}
	if definition.Block == use.Block {
		definitionIndex, defined := order[definition]
		useIndex, used := order[use]
		return defined && used && definitionIndex < useIndex
	}
	return definition.Block.Dominates(use.Block)
}

func (m *ModuleIR) verify() error {
	if m == nil {
		return FormatError("ruraq: nil ModuleIR")
	}
	var errs []error
	for _, fn := range m.Functions {
		if err := fn.verify(); err != nil {
			errs = append(errs, err)
		}
	}
	return errors.Join(errs...)
}

func (fn *FunctionIR) verify() error {
	if fn == nil || len(fn.Blocks) == 0 {
		return nil
	}
	var errs []error
	defBlock := make(map[ValueID]*BlockIR, len(fn.Values))
	for _, v := range fn.Values {
		if v != nil && v.Def != nil {
			defBlock[v.ID] = v.Def.Block
		}
	}

	for idx, blk := range fn.Blocks {
		if blk.Function != fn || blk.Index != idx {
			errs = append(errs, FormatError("%s: block[%d] metadata mismatch", fn.Name, idx))
		}
		for _, succ := range blk.Successors {
			if !slices.Contains(succ.Predecessors, blk) {
				errs = append(errs, FormatError("%s: block %d -> %d missing predecessor back-edge", fn.Name, blk.Index, succ.Index))
			}
		}
		seenNonPhi := false
		for _, inst := range blk.Instructions {
			if inst.Block != blk {
				errs = append(errs, FormatError("%s: inst %d block pointer mismatch", fn.Name, inst.ID))
			}
			if inst.Operation == IROpPhi {
				if seenNonPhi {
					errs = append(errs, FormatError("%s: block %d has Phi after non-Phi instruction", fn.Name, blk.Index))
				}
				if len(inst.PhiEdges) != len(blk.Predecessors) {
					errs = append(errs, FormatError("%s: block %d Phi has %d edges, want %d predecessors", fn.Name, blk.Index, len(inst.PhiEdges), len(blk.Predecessors)))
				}
				continue
			}
			seenNonPhi = true
			for _, arg := range inst.Args {
				if defBlk := defBlock[arg]; defBlk != nil && !defBlk.Dominates(blk) {
					errs = append(errs, FormatError("%s: value %d in block %d does not dominate use in block %d", fn.Name, arg, defBlk.Index, blk.Index))
				}
			}
		}
	}
	return errors.Join(errs...)
}

func valueAvailableAtBlockEnd(value *ValueIR, block *BlockIR, order map[*InstructionIR]int) bool {
	if value == nil || block == nil || value.Function != block.Function {
		return false
	}
	if value.Kind != ValInstr {
		return true
	}
	definition := value.Def
	if definition == nil || definition.Block == nil {
		return false
	}
	if definition.Block == block {
		_, defined := order[definition]
		return defined
	}
	return definition.Block.Dominates(block)
}

func verifyInstructionMemoryAnnotations(module *ModuleIR, function *FunctionIR, instruction *InstructionIR) error {
	expectedReads, expectedWrites := instructionMemoryOperandsIR(instruction)
	if err := verifyMemoryOperandReferences(module, function, expectedReads, instruction.Reads); err != nil {
		return &diagnosticError{Message: fmt.Sprintf("%v: read annotation for %v", err, instruction), Cause: err}
	}
	if err := verifyMemoryOperandReferences(module, function, expectedWrites, instruction.Writes); err != nil {
		return &diagnosticError{Message: fmt.Sprintf("%v: write annotation for %v", err, instruction), Cause: err}
	}
	return nil
}

func verifyMemoryOperandReferences(module *ModuleIR, function *FunctionIR, values []ValueID, references []MemoryRef) error {
	if len(values) != len(references) {
		return rejectIR(fmt.Sprintf("memory instruction has %d IR operands but %d typed region references", len(values), len(references)))
	}
	resolver := memoryRegionResolver{module: module}
	if function.Source != nil {
		resolver.sizes = function.Source.TypesSizes
	}
	for index, value := range values {
		got := references[index]
		want := resolver.referenceIR(function, value)
		if !equalMemoryRef(got, want) {
			return rejectIR(fmt.Sprintf("memory operand %d lost or fabricated its typed region metadata", index))
		}
	}
	return nil
}

func equalMemoryRef(left, right MemoryRef) bool {
	if left.Origin != right.Origin || left.PointerClass != right.PointerClass ||
		!sameType(left.Type, right.Type) || !sameType(left.ValueType, right.ValueType) ||
		left.Size != right.Size || left.Range != right.Range || left.Alignment != right.Alignment ||
		left.Lifetime != right.Lifetime || left.Mutable != right.Mutable || left.Nullable != right.Nullable ||
		left.Unknown != right.Unknown || len(left.Regions) != len(right.Regions) {
		return false
	}
	for index := range left.Regions {
		if left.Regions[index] != right.Regions[index] {
			return false
		}
	}
	return true
}

func sameType(left, right types.Type) bool {
	if left == nil || right == nil {
		return left == nil && right == nil
	}
	return types.Identical(left, right) || sameHydratedType(left, right, make(map[[2]types.Type]bool))
}

func verifyMemoryRefProofs(proofs moduleProofIndex, function *FunctionIR, instruction *InstructionIR, refs []MemoryRef, mode MemoryAccessMode) error {
	functionName := qualifiedFunctionIR(function)
	for _, ref := range refs {
		origin := memoryRefOriginValue(ref)
		if ref.Unknown || len(ref.Regions) == 0 {
			_, found := proofs.memory[irMemoryProofKey{
				rule: ProofMemoryUnknown, function: functionName, position: instruction.Position,
				origin: origin, accessMode: mode,
			}]
			if !found {
				return rejectIR("unknown memory reference has no explicit conservative-alias witness")
			}
			continue
		}
		for _, region := range ref.Regions {
			access := MemoryAccess{Region: region, Range: ref.Range}
			for _, rule := range []ProofRule{ProofMemoryRegion, ProofMemoryRange} {
				_, found := proofs.memory[irMemoryProofKey{
					rule: rule, function: functionName, position: instruction.Position,
					origin: origin, accessMode: mode, hasAccess: true, access: access,
				}]
				if !found {
					return rejectIR("memory reference lacks its region or range witness")
				}
			}
			if ref.PointerClass != VerifierScalar && ref.PointerClass != VerifierUnknownPointer {
				_, found := proofs.memory[irMemoryProofKey{
					rule: ProofPointerClass, function: functionName, position: instruction.Position,
					origin: origin, accessMode: mode, hasAccess: true, access: access,
				}]
				if !found {
					return rejectIR("memory reference lacks its pointer-class witness")
				}
			}
		}
	}
	return nil
}

func verifyFunctionEffectProofs(module *ModuleIR, function *FunctionIR, proofs moduleProofIndex) error {
	functionName := qualifiedFunctionIR(function)
	for _, effects := range []struct {
		mode     MemoryAccessMode
		accesses map[MemoryAccess]struct{}
	}{
		{mode: MemoryRead, accesses: function.Effects.ReadAccesses},
		{mode: MemoryWrite, accesses: function.Effects.WriteAccesses},
	} {
		for access := range effects.accesses {
			for _, rule := range []ProofRule{ProofMemoryRegion, ProofMemoryRange} {
				_, found := proofs.memory[irMemoryProofKey{
					rule: rule, function: functionName, position: function.Pos,
					origin: memoryRegionOwnerValue(access.Region), accessMode: effects.mode,
					hasAccess: true, access: access,
				}]
				if !found {
					return rejectIR("function effect lacks its region or range witness")
				}
			}
		}
	}
	return nil
}

func verifyMemoryRefs(refs []MemoryRef) error {
	for _, ref := range refs {
		if ref.Size < 0 {
			return rejectIR("memory reference has a negative access size")
		}
		if ref.Alignment < 0 {
			return rejectIR("memory reference has a negative alignment")
		}
		if ref.Range.SizeKnown && ref.Range.Size < 0 {
			return rejectIR("memory reference has a negative byte range")
		}
		if ref.Unknown && len(ref.Regions) != 0 {
			return rejectIR("memory reference is both unknown and given a closed region set")
		}
		if ref.ValueType != nil {
			_, isPointer := types.Unalias(ref.ValueType).Underlying().(*types.Pointer)
			_, isSlice := types.Unalias(ref.ValueType).Underlying().(*types.Slice)
			basic, isBasic := types.Unalias(ref.ValueType).Underlying().(*types.Basic)
			isString := isBasic && basic.Kind() == types.String
			if (isPointer || isSlice || isString) && ref.PointerClass == VerifierScalar {
				return rejectIR("pointer-typed memory reference lost its verifier pointer class")
			}
		}
		if ref.Mutable && len(ref.Regions) == 0 {
			return rejectIR("unknown memory reference is marked mutable")
		}
		for _, region := range ref.Regions {
			if region.Kind == RegionUnknown || region.Owner == nil && region.Global == nil {
				return rejectIR("memory region has no stable SSA identity")
			}
		}
	}
	return nil
}

func containsBlock(blocks []*BlockIR, candidate *BlockIR) bool {
	for _, block := range blocks {
		if block == candidate {
			return true
		}
	}
	return false
}

func rejectIR(message string) error {
	return FormatError("ruraq: compiler IR invariant failed: %s", message)
}

// refineFunctionIR performs semantics-preserving SSA IR refinements (Merlin
// Tier 1 + SROA): single-block scalar SROA on non-escaping IROpAlloc, trivial
// IROpPhi folding, scalar algebraic identity simplification, and pure DCE.
// Returns the number of simplified or eliminated instructions.
func refineFunctionIR(fn *FunctionIR, analysis *functionAnalysis) int {
	if fn == nil || len(fn.Blocks) == 0 {
		return 0
	}
	total := 0
	for iter := 0; iter < 4; iter++ {
		changed := 0
		changed += refineScalarSROAIR(fn, analysis)
		if len(fn.Blocks) > 1 {
			dt := buildDomTree(fn)
			changed += refineMultiBlockSROAIR(fn, dt, analysis)
			changed += refineGVNIR(fn, dt, analysis)
			changed += refineLICMIR(fn, dt, analysis)
		}
		changed += refineAlgebraicAndPhiIR(fn, analysis)
		changed += refineDeadPureIR(fn, analysis)
		if changed == 0 {
			break
		}
		rebuildValueUsersIR(fn)
		total += changed
	}
	return total
}

// domTree stores immediate dominators, dominator-tree children, and dominance
// frontiers for a FunctionIR using dense 0..n-1 block indices (Cooper-Harvey-Kennedy).
type domTree struct {
	blockIdx map[*BlockIR]int
	rpo      []int
	rpoPos   []int
	idom     []int
	children [][]int
	df       [][]int
}

func buildDomTree(fn *FunctionIR) *domTree {
	n := len(fn.Blocks)
	dt := &domTree{
		blockIdx: make(map[*BlockIR]int, n),
		rpoPos:   make([]int, n),
		idom:     make([]int, n),
		children: make([][]int, n),
		df:       make([][]int, n),
	}
	for i, blk := range fn.Blocks {
		dt.blockIdx[blk] = i
		dt.rpoPos[i] = -1
		dt.idom[i] = -1
	}
	if n == 0 {
		return dt
	}
	// Compute RPO via iterative DFS from block 0.
	visited := make([]bool, n)
	postorder := make([]int, 0, n)
	type frame struct {
		idx  int
		next int
	}
	stack := []frame{{idx: 0, next: 0}}
	visited[0] = true
	for len(stack) > 0 {
		top := &stack[len(stack)-1]
		succs := fn.Blocks[top.idx].Successors
		if top.next < len(succs) {
			s := succs[top.next]
			top.next++
			if sIdx, ok := dt.blockIdx[s]; ok && !visited[sIdx] {
				visited[sIdx] = true
				stack = append(stack, frame{idx: sIdx, next: 0})
			}
			continue
		}
		postorder = append(postorder, top.idx)
		stack = stack[:len(stack)-1]
	}
	dt.rpo = make([]int, len(postorder))
	for i := range postorder {
		b := postorder[len(postorder)-1-i]
		dt.rpo[i] = b
		dt.rpoPos[b] = i
	}

	entry := dt.rpo[0]
	dt.idom[entry] = entry
	for changed := true; changed; {
		changed = false
		for _, b := range dt.rpo[1:] {
			newIDom := -1
			for _, p := range fn.Blocks[b].Predecessors {
				pIdx, ok := dt.blockIdx[p]
				if !ok || dt.idom[pIdx] == -1 {
					continue
				}
				if newIDom == -1 {
					newIDom = pIdx
				} else {
					newIDom = dt.intersect(pIdx, newIDom)
				}
			}
			if newIDom != -1 && dt.idom[b] != newIDom {
				dt.idom[b] = newIDom
				changed = true
			}
		}
	}
	for _, b := range dt.rpo[1:] {
		if parent := dt.idom[b]; parent >= 0 && parent != b {
			dt.children[parent] = append(dt.children[parent], b)
		}
	}
	for _, b := range dt.rpo {
		preds := fn.Blocks[b].Predecessors
		if len(preds) < 2 {
			continue
		}
		for _, p := range preds {
			runner, ok := dt.blockIdx[p]
			if !ok || dt.idom[runner] == -1 {
				continue
			}
			for runner != dt.idom[b] && runner >= 0 {
				found := false
				for _, existing := range dt.df[runner] {
					if existing == b {
						found = true
						break
					}
				}
				if !found {
					dt.df[runner] = append(dt.df[runner], b)
				}
				if dt.idom[runner] == runner {
					break
				}
				runner = dt.idom[runner]
			}
		}
	}
	return dt
}

func (dt *domTree) intersect(b1, b2 int) int {
	for b1 != b2 {
		for dt.rpoPos[b1] > dt.rpoPos[b2] {
			b1 = dt.idom[b1]
		}
		for dt.rpoPos[b2] > dt.rpoPos[b1] {
			b2 = dt.idom[b2]
		}
	}
	return b1
}

func (dt *domTree) dominates(a, b int) bool {
	if a < 0 || b < 0 || a >= len(dt.rpoPos) || b >= len(dt.rpoPos) || dt.rpoPos[a] < 0 || dt.rpoPos[b] < 0 {
		return false
	}
	for b != a {
		parent := dt.idom[b]
		if parent == b || parent < 0 {
			return false
		}
		b = parent
	}
	return true
}

// refineMultiBlockSROAIR promotes non-escaping integer IROpAlloc slots used
// across multiple basic blocks to SSA values with IROpPhi nodes at dominance
// frontiers (mem2reg).
func refineMultiBlockSROAIR(fn *FunctionIR, dt *domTree, analysis *functionAnalysis) int {
	if fn == nil || dt == nil || len(dt.rpo) == 0 {
		return 0
	}
	type candidate struct {
		alloc    *InstructionIR
		elemType types.Type
		zeroID   ValueID
		stores   []int // block indices containing stores
	}
	var cands []candidate
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if inst.Operation != IROpAlloc || inst.Heap || inst.ID == NoValue {
				continue
			}
			if analysis != nil && analysis.omittedRangeInstrsIR[inst] {
				continue
			}
			val := fn.Value(inst.ID)
			if val == nil || val.Type == nil || len(val.Users) == 0 {
				continue
			}
			ptr, ok := types.Unalias(val.Type).Underlying().(*types.Pointer)
			if !ok || !isInteger(ptr.Elem()) {
				continue
			}
			eligible := true
			storeBlocks := make(map[int]bool)
			multiBlock := false
			for _, u := range val.Users {
				if u.Block == nil {
					eligible = false
					break
				}
				bIdx, ok := dt.blockIdx[u.Block]
				if !ok || dt.rpoPos[bIdx] < 0 {
					eligible = false
					break
				}
				if u.Block != blk {
					multiBlock = true
				}
				switch u.Operation {
				case IROpStore:
					if len(u.Args) != 2 || u.Args[0] != inst.ID || u.Args[1] == inst.ID {
						eligible = false
					} else {
						storeBlocks[bIdx] = true
					}
				case IROpUnOp:
					if u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != inst.ID || u.ID == NoValue {
						eligible = false
					} else if uv := fn.Value(u.ID); uv == nil || !types.Identical(types.Unalias(uv.Type), types.Unalias(ptr.Elem())) {
						eligible = false
					}
				default:
					eligible = false
				}
				if !eligible {
					break
				}
			}
			if !eligible || !multiBlock || len(storeBlocks) == 0 {
				continue
			}
			zeroID := ValueID(len(fn.Values))
			fn.Values = append(fn.Values, &ValueIR{
				ID:       zeroID,
				Kind:     ValConst,
				Type:     ptr.Elem(),
				Function: fn,
				Const:    constant.MakeInt64(0),
			})
			sb := make([]int, 0, len(storeBlocks))
			for bIdx := range storeBlocks {
				sb = append(sb, bIdx)
			}
			cands = append(cands, candidate{
				alloc:    inst,
				elemType: ptr.Elem(),
				zeroID:   zeroID,
				stores:   sb,
			})
		}
	}
	if len(cands) == 0 {
		return 0
	}

	changed := 0
	for _, cand := range cands {
		allocID := cand.alloc.ID
		hasPhi := make(map[int]*InstructionIR)
		inWork := make(map[int]bool)
		work := append([]int(nil), cand.stores...)
		for _, b := range work {
			inWork[b] = true
		}
		for len(work) > 0 {
			b := work[len(work)-1]
			work = work[:len(work)-1]
			for _, f := range dt.df[b] {
				if hasPhi[f] != nil {
					continue
				}
				fBlk := fn.Blocks[f]
				phiID := ValueID(len(fn.Values))
				edges := make([]PhiEdgeIR, len(fBlk.Predecessors))
				for i, p := range fBlk.Predecessors {
					edges[i] = PhiEdgeIR{Pred: p, Value: cand.zeroID}
				}
				phi := &InstructionIR{
					ID:        phiID,
					Operation: IROpPhi,
					Type:      cand.elemType,
					Block:     fBlk,
					PhiEdges:  edges,
				}
				fn.Values = append(fn.Values, &ValueIR{
					ID:       phiID,
					Kind:     ValInstr,
					Type:     cand.elemType,
					Function: fn,
					Def:      phi,
				})
				fBlk.Instructions = append([]*InstructionIR{phi}, fBlk.Instructions...)
				hasPhi[f] = phi
				if !inWork[f] {
					inWork[f] = true
					work = append(work, f)
				}
			}
		}

		// Preorder rename over dominator tree.
		valStack := []ValueID{cand.zeroID}
		removed := make(map[*InstructionIR]bool)
		var rename func(bIdx int)
		rename = func(bIdx int) {
			depth := len(valStack)
			blk := fn.Blocks[bIdx]
			if phi := hasPhi[bIdx]; phi != nil {
				valStack = append(valStack, phi.ID)
			}
			for _, inst := range blk.Instructions {
				if inst == cand.alloc {
					removed[inst] = true
					continue
				}
				if inst.Operation == IROpStore && len(inst.Args) == 2 && inst.Args[0] == allocID {
					valStack = append(valStack, inst.Args[1])
					removed[inst] = true
					continue
				}
				if inst.Operation == IROpUnOp && inst.Token == token.MUL && len(inst.Args) == 1 && inst.Args[0] == allocID {
					replaceValueUsesIR(fn, inst.ID, valStack[len(valStack)-1])
					removed[inst] = true
				}
			}
			curVal := valStack[len(valStack)-1]
			for _, succ := range blk.Successors {
				sIdx, ok := dt.blockIdx[succ]
				if !ok {
					continue
				}
				if phi := hasPhi[sIdx]; phi != nil {
					for i := range phi.PhiEdges {
						if phi.PhiEdges[i].Pred == blk {
							phi.PhiEdges[i].Value = curVal
						}
					}
				}
			}
			for _, child := range dt.children[bIdx] {
				rename(child)
			}
			valStack = valStack[:depth]
		}
		rename(dt.rpo[0])

		for _, blk := range fn.Blocks {
			kept := blk.Instructions[:0]
			for _, inst := range blk.Instructions {
				if removed[inst] {
					changed++
					continue
				}
				kept = append(kept, inst)
			}
			blk.Instructions = kept
		}
	}
	return changed
}

// refineGVNIR performs dominator-scoped Global Value Numbering / CSE for pure
// scalar IR operations.
func refineGVNIR(fn *FunctionIR, dt *domTree, analysis *functionAnalysis) int {
	if fn == nil || dt == nil || len(dt.rpo) == 0 {
		return 0
	}
	type gvnKey struct {
		op   IROperation
		tok  token.Token
		arg0 ValueID
		arg1 ValueID
	}
	table := make(map[gvnKey]ValueID)
	removed := make(map[*InstructionIR]bool)
	changed := 0

	var visit func(bIdx int)
	visit = func(bIdx int) {
		var inserted []gvnKey
		blk := fn.Blocks[bIdx]
		for _, inst := range blk.Instructions {
			if inst.ID == NoValue || (analysis != nil && analysis.omittedRangeInstrsIR[inst]) {
				continue
			}
			if inst.Operation != IROpBinOp || len(inst.Args) != 2 {
				continue
			}
			if inst.Token == token.QUO || inst.Token == token.REM {
				continue
			}
			val := fn.Value(inst.ID)
			if val == nil || !isInteger(val.Type) {
				continue
			}
			a0, a1 := inst.Args[0], inst.Args[1]
			switch inst.Token {
			case token.ADD, token.MUL, token.AND, token.OR, token.XOR, token.EQL, token.NEQ:
				if a0 > a1 {
					a0, a1 = a1, a0
				}
			}
			key := gvnKey{op: inst.Operation, tok: inst.Token, arg0: a0, arg1: a1}
			if existing, ok := table[key]; ok {
				if ev := fn.Value(existing); ev != nil && types.Identical(types.Unalias(ev.Type), types.Unalias(val.Type)) {
					replaceValueUsesIR(fn, inst.ID, existing)
					removed[inst] = true
					changed++
					continue
				}
			} else {
				table[key] = inst.ID
				inserted = append(inserted, key)
			}
		}
		for _, child := range dt.children[bIdx] {
			visit(child)
		}
		for _, key := range inserted {
			delete(table, key)
		}
	}
	visit(dt.rpo[0])
	if changed > 0 {
		for _, blk := range fn.Blocks {
			kept := blk.Instructions[:0]
			for _, inst := range blk.Instructions {
				if !removed[inst] {
					kept = append(kept, inst)
				}
			}
			blk.Instructions = kept
		}
	}
	return changed
}

// refineLICMIR hoists loop-invariant pure scalar binary expressions into a
// unique dominating preheader block.
func refineLICMIR(fn *FunctionIR, dt *domTree, analysis *functionAnalysis) int {
	if fn == nil || dt == nil || len(dt.rpo) == 0 {
		return 0
	}
	changed := 0
	for _, bIdx := range dt.rpo {
		blk := fn.Blocks[bIdx]
		for _, succ := range blk.Successors {
			hIdx, ok := dt.blockIdx[succ]
			if !ok || !dt.dominates(hIdx, bIdx) {
				continue
			}
			// Natural loop body L via reverse BFS from bIdx to hIdx.
			inLoop := make(map[int]bool)
			inLoop[hIdx] = true
			if !inLoop[bIdx] {
				inLoop[bIdx] = true
				work := []int{bIdx}
				for len(work) > 0 {
					cur := work[len(work)-1]
					work = work[:len(work)-1]
					for _, p := range fn.Blocks[cur].Predecessors {
						pIdx, ok := dt.blockIdx[p]
						if ok && !inLoop[pIdx] {
							inLoop[pIdx] = true
							work = append(work, pIdx)
						}
					}
				}
			}
			// Find a unique external preheader whose sole successor is header.
			header := fn.Blocks[hIdx]
			var preheader *BlockIR
			validPreheader := true
			for _, p := range header.Predecessors {
				pIdx, ok := dt.blockIdx[p]
				if !ok || inLoop[pIdx] {
					continue
				}
				if preheader != nil {
					validPreheader = false
					break
				}
				preheader = p
			}
			if !validPreheader || preheader == nil || len(preheader.Successors) != 1 || len(preheader.Instructions) == 0 {
				continue
			}
			// Collect values defined inside the loop.
			defInLoop := make(map[ValueID]bool)
			for lIdx := range inLoop {
				for _, inst := range fn.Blocks[lIdx].Instructions {
					if inst.ID != NoValue {
						defInLoop[inst.ID] = true
					}
				}
			}
			// Hoist invariant pure scalar BinOps defined in blocks dominating the latch.
			for lIdx := range inLoop {
				if !dt.dominates(lIdx, bIdx) {
					continue
				}
				lBlk := fn.Blocks[lIdx]
				kept := lBlk.Instructions[:0]
				for _, inst := range lBlk.Instructions {
					if inst.ID != NoValue && inst.Operation == IROpBinOp && len(inst.Args) == 2 &&
						inst.Token != token.QUO && inst.Token != token.REM &&
						(analysis == nil || !analysis.omittedRangeInstrsIR[inst]) {
						if val := fn.Value(inst.ID); val != nil && isInteger(val.Type) &&
							!defInLoop[inst.Args[0]] && !defInLoop[inst.Args[1]] {
							// Insert right before preheader terminator.
							termIdx := len(preheader.Instructions) - 1
							preheader.Instructions = append(preheader.Instructions, nil)
							copy(preheader.Instructions[termIdx+1:], preheader.Instructions[termIdx:])
							preheader.Instructions[termIdx] = inst
							inst.Block = preheader
							delete(defInLoop, inst.ID)
							changed++
							continue
						}
					}
					kept = append(kept, inst)
				}
				lBlk.Instructions = kept
			}
		}
	}
	return changed
}

func replaceValueUsesIR(fn *FunctionIR, oldID, newID ValueID) {
	if fn == nil || oldID == NoValue || newID == NoValue || oldID == newID {
		return
	}
	for _, block := range fn.Blocks {
		for _, inst := range block.Instructions {
			for i, arg := range inst.Args {
				if arg == oldID {
					inst.Args[i] = newID
				}
			}
			for i := range inst.PhiEdges {
				if inst.PhiEdges[i].Value == oldID {
					inst.PhiEdges[i].Value = newID
				}
			}
			if inst.Call != nil {
				if inst.Call.Value == oldID {
					inst.Call.Value = newID
				}
				for i, arg := range inst.Call.Args {
					if arg == oldID {
						inst.Call.Args[i] = newID
					}
				}
			}
			if inst.Select != nil {
				for i := range inst.Select.States {
					if inst.Select.States[i].Chan == oldID {
						inst.Select.States[i].Chan = newID
					}
					if inst.Select.States[i].Send == oldID {
						inst.Select.States[i].Send = newID
					}
				}
			}
		}
	}
}

func rebuildValueUsersIR(fn *FunctionIR) {
	if fn == nil {
		return
	}
	for _, v := range fn.Values {
		if v != nil {
			v.Users = v.Users[:0]
		}
	}
	addUser := func(id ValueID, inst *InstructionIR) {
		if id == NoValue {
			return
		}
		v := fn.Value(id)
		if v == nil {
			return
		}
		for _, existing := range v.Users {
			if existing == inst {
				return
			}
		}
		v.Users = append(v.Users, inst)
	}
	for _, block := range fn.Blocks {
		for _, inst := range block.Instructions {
			for _, arg := range inst.Args {
				addUser(arg, inst)
			}
			for _, edge := range inst.PhiEdges {
				addUser(edge.Value, inst)
			}
			if inst.Call != nil {
				addUser(inst.Call.Value, inst)
				for _, arg := range inst.Call.Args {
					addUser(arg, inst)
				}
			}
			if inst.Select != nil {
				for _, state := range inst.Select.States {
					addUser(state.Chan, inst)
					addUser(state.Send, inst)
				}
			}
		}
	}
}

// refineScalarSROAIR promotes non-escaping single-block scalar IROpAlloc slots
// (whose only users are IROpStore and IROpUnOp(MUL) in the defining block)
// directly to SSA values.
func refineScalarSROAIR(fn *FunctionIR, analysis *functionAnalysis) int {
	changed := 0
	for _, block := range fn.Blocks {
		removed := make(map[*InstructionIR]bool)
		for _, inst := range block.Instructions {
			if inst.Operation != IROpAlloc || inst.Heap || inst.ID == NoValue {
				continue
			}
			if analysis != nil && analysis.omittedRangeInstrsIR[inst] {
				continue
			}
			val := fn.Value(inst.ID)
			if val == nil || val.Type == nil {
				continue
			}
			ptr, ok := types.Unalias(val.Type).Underlying().(*types.Pointer)
			if !ok || !isScalar(ptr.Elem()) {
				continue
			}
			// Check that all users are IROpStore (addr=inst.ID) or IROpUnOp(MUL) in the same block.
			eligible := len(val.Users) > 0
			for _, u := range val.Users {
				if u.Block != block {
					eligible = false
					break
				}
				switch u.Operation {
				case IROpStore:
					if len(u.Args) != 2 || u.Args[0] != inst.ID || u.Args[1] == inst.ID {
						eligible = false
					}
				case IROpUnOp:
					if u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != inst.ID || u.ID == NoValue {
						eligible = false
					}
					if uv := fn.Value(u.ID); uv == nil || !types.Identical(types.Unalias(uv.Type), types.Unalias(ptr.Elem())) {
						eligible = false
					}
				default:
					eligible = false
				}
				if !eligible {
					break
				}
			}
			if !eligible {
				continue
			}
			// Simulate the single block to forward stored scalar values to loads.
			var current ValueID
			canEliminate := true
			type replacement struct {
				load *InstructionIR
				src  ValueID
			}
			var reps []replacement
			var stores []*InstructionIR
			for _, cur := range block.Instructions {
				if cur.Operation == IROpStore && len(cur.Args) == 2 && cur.Args[0] == inst.ID {
					current = cur.Args[1]
					stores = append(stores, cur)
				} else if cur.Operation == IROpUnOp && cur.Token == token.MUL && len(cur.Args) == 1 && cur.Args[0] == inst.ID {
					if current == NoValue {
						// Reads zero-initialized value before first store; skip SROA for safety.
						canEliminate = false
						break
					}
					reps = append(reps, replacement{load: cur, src: current})
				}
			}
			if !canEliminate || len(reps) == 0 {
				continue
			}
			for _, rep := range reps {
				replaceValueUsesIR(fn, rep.load.ID, rep.src)
				removed[rep.load] = true
				changed++
			}
			for _, st := range stores {
				removed[st] = true
				changed++
			}
			removed[inst] = true
			changed++
		}
		if len(removed) > 0 {
			kept := block.Instructions[:0]
			for _, inst := range block.Instructions {
				if !removed[inst] {
					kept = append(kept, inst)
				}
			}
			block.Instructions = kept
		}
	}
	return changed
}

// refineAlgebraicAndPhiIR simplifies trivial IROpPhi nodes and scalar binary
// identities (x+0, x-0, x|0, x^0, x*1, x<<0, x>>0).
func refineAlgebraicAndPhiIR(fn *FunctionIR, analysis *functionAnalysis) int {
	changed := 0
	for _, block := range fn.Blocks {
		removed := make(map[*InstructionIR]bool)
		for _, inst := range block.Instructions {
			if inst.ID == NoValue {
				continue
			}
			if analysis != nil && (analysis.omittedRangeInstrsIR[inst] || len(analysis.dynamicPhiSlicesIR) > 0 && inst.Operation == IROpPhi) {
				if _, isDynPhi := analysis.dynamicPhiSlicesIR[inst]; isDynPhi {
					continue
				}
				if analysis.omittedRangeInstrsIR[inst] {
					continue
				}
			}
			val := fn.Value(inst.ID)
			if val == nil || !isScalar(val.Type) {
				continue
			}
			switch inst.Operation {
			case IROpPhi:
				if len(inst.PhiEdges) == 0 {
					continue
				}
				var unique ValueID
				trivial := true
				for _, edge := range inst.PhiEdges {
					if edge.Value == inst.ID {
						continue
					}
					if edge.Value == NoValue {
						trivial = false
						break
					}
					if unique == NoValue {
						unique = edge.Value
					} else if unique != edge.Value {
						trivial = false
						break
					}
				}
				if trivial && unique != NoValue {
					if uv := fn.Value(unique); uv != nil && types.Identical(types.Unalias(uv.Type), types.Unalias(val.Type)) {
						replaceValueUsesIR(fn, inst.ID, unique)
						removed[inst] = true
						changed++
					}
				}
			case IROpBinOp:
				if len(inst.Args) != 2 || !isInteger(val.Type) {
					continue
				}
				lhs, rhs := fn.Value(inst.Args[0]), fn.Value(inst.Args[1])
				if lhs == nil || rhs == nil {
					continue
				}
				if rep := simplifyScalarBinOpIR(inst.Token, lhs, rhs, val.Type); rep != NoValue {
					replaceValueUsesIR(fn, inst.ID, rep)
					removed[inst] = true
					changed++
				}
			}
		}
		if len(removed) > 0 {
			kept := block.Instructions[:0]
			for _, inst := range block.Instructions {
				if !removed[inst] {
					kept = append(kept, inst)
				}
			}
			block.Instructions = kept
		}
	}
	return changed
}

func simplifyScalarBinOpIR(op token.Token, lhs, rhs *ValueIR, resultType types.Type) ValueID {
	sameType := func(v *ValueIR) bool {
		return v != nil && v.Type != nil && types.Identical(types.Unalias(v.Type), types.Unalias(resultType))
	}
	if rhs.IsConst() && rhs.Const != nil && rhs.Const.Kind() == constant.Int && sameType(lhs) {
		if rv, ok := constant.Int64Val(rhs.Const); ok {
			switch op {
			case token.ADD, token.SUB, token.OR, token.XOR, token.SHL, token.SHR:
				if rv == 0 {
					return lhs.ID
				}
			case token.MUL, token.QUO:
				if rv == 1 {
					return lhs.ID
				}
			}
		}
	}
	if lhs.IsConst() && lhs.Const != nil && lhs.Const.Kind() == constant.Int && sameType(rhs) {
		if lv, ok := constant.Int64Val(lhs.Const); ok {
			switch op {
			case token.ADD, token.OR, token.XOR:
				if lv == 0 {
					return rhs.ID
				}
			case token.MUL:
				if lv == 1 {
					return rhs.ID
				}
			}
		}
	}
	return NoValue
}

// refineDeadPureIR removes pure scalar SSA instructions with zero users.
func refineDeadPureIR(fn *FunctionIR, analysis *functionAnalysis) int {
	changed := 0
	for _, block := range fn.Blocks {
		kept := block.Instructions[:0]
		for _, inst := range block.Instructions {
			if inst.ID != NoValue && (analysis == nil || !analysis.omittedRangeInstrsIR[inst]) {
				v := fn.Value(inst.ID)
				if v != nil && len(v.Users) == 0 && isScalar(v.Type) {
					switch inst.Operation {
					case IROpBinOp:
						if inst.Token != token.QUO && inst.Token != token.REM {
							changed++
							continue
						}
					case IROpUnOp:
						if inst.Token != token.MUL && inst.Token != token.ARROW {
							changed++
							continue
						}
					}
				}
			}
			kept = append(kept, inst)
		}
		block.Instructions = kept
	}
	return changed
}

// estimateFunctionStackIR conservatively estimates local stack bytes required
// by fn so subprogram inlining enforces the 384-byte combined ceiling (leaving
// 128 B headroom under Linux's 512-byte limit).
func estimateFunctionStackIR(fn *FunctionIR, sizes types.Sizes) int {
	if fn == nil || sizes == nil {
		return 0
	}
	total := 32 // callee-saved / ABI frame headroom
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if inst.Operation == IROpAlloc && inst.Type != nil {
				if ptr, ok := types.Unalias(inst.Type).Underlying().(*types.Pointer); ok {
					sz := int(sizes.Sizeof(ptr.Elem()))
					if sz > 0 {
						total += alignTo(sz, 8)
					}
				}
			}
		}
	}
	return total
}

func functionIRInsnCount(fn *FunctionIR) int {
	if fn == nil {
		return 0
	}
	n := 0
	for _, blk := range fn.Blocks {
		n += len(blk.Instructions)
	}
	return n
}

// canInlineCalleeIR decides whether callee is eligible for inlining into
// caller under size, recursion, and 384-byte combined stack budgets.
func canInlineCalleeIR(module *ModuleIR, caller, callee *FunctionIR, call *InstructionIR, callSiteCount int, recursive bool, sizes types.Sizes) bool {
	if caller == nil || callee == nil || caller == callee || recursive {
		return false
	}
	insns := functionIRInsnCount(callee)
	if insns == 0 {
		return false
	}
	// Unconditional micro-inlining (<= 32 IR ops, 0 allocs) bypasses caller
	// size caps strictly for non-ABI callees (e.g. empty !windows
	// filepathlite.postClean(out *lazybuf), (*strings.Builder).Cap).
	if (calleeNeedsMandatoryNonABIInlineIR(module, caller, callee, call, sizes) || calleeNeedsProvenanceInlineIR(module, caller, callee, call, sizes)) &&
		isMicroInlineCalleeIR(module, caller, callee, call) {
		return true
	}
	if functionIRInsnCount(caller) > maxInlineCallerOps {
		return false
	}
	if calleeNeedsMandatoryNonABIInlineIR(module, caller, callee, call, sizes) {
		if insns > maxMandatoryNonABIInlineOps {
			return false
		}
		if calleeReturnsFuncIR(callee) || module == nil || module.Entry == nil || callee.PkgPath != module.Entry.PkgPath {
			return true
		}
	}
	if calleeNeedsProvenanceInlineIR(module, caller, callee, call, sizes) {
		if insns > maxProvenanceInlineCalleeOps {
			return false
		}
		// Non-root callees that cannot cross the BPF subprogram ABI must be
		// inlined; post-inline scratchpad promotion moves large allocs off stack.
		if module == nil || module.Entry == nil || callee.PkgPath != module.Entry.PkgPath {
			return true
		}
	} else if insns > 24 && !(callSiteCount == 1 && insns <= 48) && !(isByteSliceLeafCalleeIR(callee) && insns <= 64) {
		return false
	}
	return estimateFunctionStackIR(caller, sizes)+estimateFunctionStackIR(callee, sizes) <= 384
}

// isMicroInlineCalleeIR reports whether callee is an empty function or tiny
// pure helper (<= 32 IR ops, no local allocations or side-effecting runtime
// operations) that should always inline regardless of caller size.
func isMicroInlineCalleeIR(module *ModuleIR, caller, callee *FunctionIR, call *InstructionIR) bool {
	if callee == nil || len(callee.Blocks) == 0 || callee.Recover != nil || len(callee.FreeVars) != 0 {
		return false
	}
	if hasNoInlineDirectiveIR(callee) || len(callee.BoundedRecursionIR) != 0 {
		return false
	}
	if callee.Synthetic != "" && len(callee.TypeArgs) == 0 {
		return false
	}
	if functionIRInsnCount(callee) > maxMicroInlineCalleeOps {
		return false
	}
	// Preserve root-package non-error interface helpers (TestStdlibFNV) and
	// ruraq.dev / spinlock boundaries.
	isRoot := module != nil && module.Entry != nil && callee.PkgPath == module.Entry.PkgPath
	if callee.Signature != nil {
		res := callee.Signature.Results()
		if res.Len() > 1 {
			return false
		}
		if res.Len() == 1 {
			rt := types.Unalias(res.At(0).Type())
			if isRoot && isInterfaceType(rt) && !isErrorType(rt) {
				return false
			}
			if !isInlineSafeReturnTypeIR(rt) {
				return false
			}
		}
	}
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil || !isInlineSafeParamTypeIR(pv.Type) {
			return false
		}
	}
	hasReturn := false
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case IROpAlloc, IROpMakeSlice, IROpMakeMap, IROpMakeChan, IROpMakeClosure, IROpDefer, IROpGo, IROpPanic, IROpRunDefers:
				return false
			case IROpReturn:
				hasReturn = true
			case IROpCall:
				if inst.Call == nil || inst.Call.IsInvoke || inst.Call.Builtin == "recover" {
					return false
				}
			}
		}
	}
	return hasReturn
}

// calleeReturnsFuncIR reports whether callee returns a function value
// (such as iter.Seq / iter.Seq2 producers) that cannot cross the BPF ABI.
func calleeReturnsFuncIR(callee *FunctionIR) bool {
	if callee == nil || callee.Signature == nil {
		return false
	}
	res := callee.Signature.Results()
	for i := range res.Len() {
		if _, ok := types.Unalias(res.At(i).Type()).Underlying().(*types.Signature); ok {
			return true
		}
	}
	return false
}

// calleeHasSliceStructPointerParamIR reports whether callee takes a pointer to
// a struct containing slice, string, or self-pointer fields (e.g. *strings.Builder,
// *bytes.Buffer, *lazybuf).
func calleeHasSliceStructPointerParamIR(callee *FunctionIR) bool {
	if callee == nil {
		return false
	}
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil || pv.Type == nil {
			continue
		}
		ptr, ok := types.Unalias(pv.Type).Underlying().(*types.Pointer)
		if !ok {
			continue
		}
		st, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct)
		if !ok {
			continue
		}
		for i := range st.NumFields() {
			ft := types.Unalias(st.Field(i).Type()).Underlying()
			switch ft.(type) {
			case *types.Slice, *types.Pointer:
				return true
			case *types.Basic:
				if isStringType(ft) {
					return true
				}
			}
		}
	}
	return false
}

// calleeNeedsMandatoryNonABIInlineIR identifies callees whose signature cannot
// cross the BPF subprogram ABI (func returns, non-root pointer-to-slice-struct
// receivers, slice returns, multi-word struct returns, or MakeClosure adapters).
func calleeNeedsMandatoryNonABIInlineIR(module *ModuleIR, caller, callee *FunctionIR, call *InstructionIR, sizes types.Sizes) bool {
	if caller == nil || callee == nil {
		return false
	}
	if calleeReturnsFuncIR(callee) {
		return true
	}
	nonRoot := module != nil && module.Entry != nil && callee.PkgPath != module.Entry.PkgPath
	if !nonRoot {
		return false
	}
	if calleeHasSliceStructPointerParamIR(callee) {
		return true
	}
	if calleeHasStaticFuncArgIR(caller, callee, call) {
		return true
	}
	if callee.Signature != nil {
		res := callee.Signature.Results()
		for i := range res.Len() {
			rt := res.At(i).Type()
			if _, ok := types.Unalias(rt).Underlying().(*types.Slice); ok {
				return true
			}
			if isMultiWordStructTypeIR(rt, sizes) {
				return true
			}
		}
	}
	return false
}

func calleeHasStaticFuncArgIR(caller, callee *FunctionIR, call *InstructionIR) bool {
	if caller == nil || callee == nil || call == nil || call.Call == nil || len(call.Call.Args) != len(callee.Params) {
		return false
	}
	for i, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil || pv.Type == nil {
			continue
		}
		if _, isSig := types.Unalias(pv.Type).Underlying().(*types.Signature); !isSig {
			continue
		}
		if _, _, ok := resolveStaticFuncArgIR(caller, call.Call.Args[i]); ok {
			return true
		}
	}
	return false
}

// isConstructorCalleeIR reports whether callee is a constructor returning
// a concrete pointer-to-struct or a non-error interface (such as hash.Hash)
// whose result does not escape caller via return. Inlining constructors keeps
// the allocated struct on the caller's stack and exposes its concrete type to
// interface devirtualization.
func isConstructorCalleeIR(module *ModuleIR, caller, callee *FunctionIR, call *InstructionIR) bool {
	if caller == nil || callee == nil || call == nil || callee.Signature == nil ||
		len(callee.Blocks) == 0 || callee.Recover != nil || len(callee.FreeVars) != 0 {
		return false
	}
	res := callee.Signature.Results()
	nonRoot := module != nil && module.Entry != nil && callee.PkgPath != module.Entry.PkgPath
	maxOps := 64
	if nonRoot {
		maxOps = maxProvenanceInlineCalleeOps
	}
	if res.Len() != 1 || functionIRInsnCount(callee) > maxOps {
		return false
	}
	rt := types.Unalias(res.At(0).Type())
	isNonErrorIface := isInterfaceType(rt) && !isErrorType(rt)
	if isNonErrorIface && module != nil && module.Entry != nil && callee.PkgPath == module.Entry.PkgPath {
		return false
	}
	isStructPtr := false
	if ptr, ok := rt.Underlying().(*types.Pointer); ok {
		if _, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct); ok {
			isStructPtr = true
		}
	}
	if !isNonErrorIface && !isStructPtr {
		return false
	}
	if isStructPtr && !calleeReturnsLocalBackingIR(callee) {
		return false
	}
	// Never inline a pointer constructor if the caller immediately returns the
	// pointer (preserves local-stack escape diagnostics).
	if isStructPtr && call.ID != NoValue {
		if cv := caller.Value(call.ID); cv != nil {
			for _, u := range cv.Users {
				if u != nil && u.Operation == IROpReturn {
					return false
				}
			}
		}
	}
	return true
}

func isMultiWordStructTypeIR(typ types.Type, sizes types.Sizes) bool {
	if typ == nil {
		return false
	}
	st, ok := types.Unalias(typ).Underlying().(*types.Struct)
	if !ok {
		return false
	}
	if sizes != nil && sizes.Sizeof(st) > 8 {
		return true
	}
	return st.NumFields() > 1
}

func scalarizedTypeWordsIR(typ types.Type, sizes types.Sizes) int {
	if typ == nil {
		return 1
	}
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Basic:
		if u.Info()&types.IsString != 0 {
			return 2
		}
		return 1
	case *types.Slice:
		return 3
	case *types.Pointer, *types.Signature, *types.Chan, *types.Map:
		return 1
	case *types.Interface:
		return 2
	case *types.Struct, *types.Array:
		if sizes != nil {
			if sz := sizes.Sizeof(u); sz > 0 {
				return int((sz + 7) / 8)
			}
			return 0
		}
		return 2
	default:
		return 1
	}
}

func scalarizedParamWordsIR(fn *FunctionIR, sizes types.Sizes) int {
	if fn == nil {
		return 0
	}
	words := 0
	for _, pID := range fn.Params {
		if pv := fn.Value(pID); pv != nil && pv.Type != nil {
			words += scalarizedTypeWordsIR(pv.Type, sizes)
		}
	}
	return words
}

func valueTracesToLocalPointerIR(fn *FunctionIR, id ValueID, seen map[ValueID]bool) bool {
	if fn == nil || id == NoValue || seen[id] {
		return false
	}
	seen[id] = true
	v := fn.Value(id)
	if v == nil {
		return false
	}
	if v.Kind == ValParam {
		return true
	}
	if v.Def == nil {
		return false
	}
	switch v.Def.Operation {
	case IROpAlloc:
		return true
	case IROpFieldAddr, IROpIndexAddr, IROpChangeType, IROpConvert:
		if len(v.Def.Args) > 0 {
			return valueTracesToLocalPointerIR(fn, v.Def.Args[0], seen)
		}
	case IROpPhi:
		for _, e := range v.Def.PhiEdges {
			if valueTracesToLocalPointerIR(fn, e.Value, seen) {
				return true
			}
		}
	}
	return false
}

func calleeHasLocalStructReceiverIR(module *ModuleIR, caller, callee *FunctionIR, call *InstructionIR) bool {
	if callee == nil || callee.Signature == nil || callee.Signature.Recv() == nil || len(callee.Params) == 0 {
		return false
	}
	if module != nil && module.Entry != nil && callee.PkgPath == module.Entry.PkgPath {
		return false
	}
	rp := callee.Value(callee.Params[0])
	if rp == nil || rp.Type == nil {
		return false
	}
	ptr, ok := types.Unalias(rp.Type).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	if _, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Struct); !ok {
		return false
	}
	if call == nil || call.Call == nil || len(call.Call.Args) == 0 {
		return false
	}
	return valueTracesToLocalPointerIR(caller, call.Call.Args[0], make(map[ValueID]bool))
}

func calleeNeedsProvenanceInlineIR(module *ModuleIR, caller, callee *FunctionIR, call *InstructionIR, sizes types.Sizes) bool {
	if caller == nil || callee == nil {
		return false
	}
	if calleeHasStaticFuncArgIR(caller, callee, call) {
		return true
	}
	if isConstructorCalleeIR(module, caller, callee, call) {
		return true
	}
	nonRoot := module != nil && module.Entry != nil && callee.PkgPath != module.Entry.PkgPath
	crossOrGeneric := caller.PkgPath != callee.PkgPath || len(callee.TypeArgs) > 0
	if calleeHasLocalStructReceiverIR(module, caller, callee, call) {
		return true
	}
	hasNonScalarSliceParam := false
	for _, pID := range callee.Params {
		if pv := callee.Value(pID); pv != nil && pv.Type != nil {
			if sl, ok := types.Unalias(pv.Type).Underlying().(*types.Slice); ok && !isScalar(sl.Elem()) {
				hasNonScalarSliceParam = true
				break
			}
		}
	}
	exceedsParamRegs := scalarizedParamWordsIR(callee, sizes) > 5
	if hasNonScalarSliceParam || (nonRoot && exceedsParamRegs) {
		return true
	}
	hasGlobalSliceArg := false
	if call != nil && call.Call != nil {
		for _, argID := range call.Call.Args {
			av := caller.Value(argID)
			if av != nil && av.Def != nil && av.Def.Operation == IROpUnOp && av.Def.Token == token.MUL && len(av.Def.Args) == 1 {
				if op := caller.Value(av.Def.Args[0]); op != nil && op.Kind == ValGlobal {
					if _, isSlice := types.Unalias(av.Type).Underlying().(*types.Slice); isSlice || isReadOnlyStructPointerGlobalType(av.Type) {
						hasGlobalSliceArg = true
						break
					}
				}
			}
		}
	}
	if !crossOrGeneric && !hasGlobalSliceArg {
		// Still allow same-package callees that cannot cross the BPF subprogram
		// ABI boundary: slice-returning callees in non-root packages,
		// multi-return slice-returning callees, multi-word struct returns in
		// non-root packages, and indexed/phi pointer parameters.
		needsABIInline := false
		if callee.Signature != nil {
			res := callee.Signature.Results()
			for i := range res.Len() {
				rt := res.At(i).Type()
				if _, isSlice := types.Unalias(rt).Underlying().(*types.Slice); isSlice && (nonRoot || res.Len() > 1) {
					needsABIInline = true
					break
				}
				if nonRoot && isMultiWordStructTypeIR(rt, sizes) {
					needsABIInline = true
					break
				}
			}
		}
		if !needsABIInline {
			for i, pID := range callee.Params {
				if pv := callee.Value(pID); pv != nil && pv.Type != nil {
					if _, isPtr := types.Unalias(pv.Type).Underlying().(*types.Pointer); isPtr &&
						call != nil && call.Call != nil && i < len(call.Call.Args) {
						if av := caller.Value(call.Call.Args[i]); av != nil && av.Def != nil &&
							(av.Def.Operation == IROpIndexAddr || av.Def.Operation == IROpPhi) {
							needsABIInline = true
							break
						}
					}
				}
			}
		}
		if !needsABIInline {
			return false
		}
	}
	returnsString := false
	if callee.Signature != nil {
		res := callee.Signature.Results()
		for i := range res.Len() {
			rt := res.At(i).Type()
			if _, ok := types.Unalias(rt).Underlying().(*types.Slice); ok {
				return nonRoot || crossOrGeneric || res.Len() > 1
			}
			if _, ok := types.Unalias(rt).Underlying().(*types.Pointer); ok {
				return true
			}
			if nonRoot && isMultiWordStructTypeIR(rt, sizes) {
				return true
			}
			if isStringType(rt) {
				returnsString = true
			}
		}
	}
	if callee.Signature != nil && callee.Signature.Variadic() {
		return false
	}
	if returnsString && len(callee.TypeArgs) == 0 {
		return false
	}
	if crossOrGeneric && callee.Signature != nil {
		res := callee.Signature.Results()
		if res.Len() > 1 && countCalleeOpsIR(callee) <= maxProvenanceInlineCalleeOps {
			allSafe := true
			for i := range res.Len() {
				if !isInlineSafeReturnTypeIR(res.At(i).Type()) {
					allSafe = false
					break
				}
			}
			if allSafe {
				return true
			}
		}
	}
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil || pv.Type == nil {
			continue
		}
		if _, ok := types.Unalias(pv.Type).Underlying().(*types.Slice); ok || isReadOnlyStructPointerGlobalType(pv.Type) {
			return true
		}
	}
	return false
}

const (
	maxInlineCalleeOps           = 256
	maxProvenanceInlineCalleeOps = 768
	maxMandatoryNonABIInlineOps  = 2048
	maxMicroInlineCalleeOps      = 32
	maxInlineCallerOps           = 4096
	maxInlinePasses              = 10
	maxInlinesPerCaller          = 64
)

func countCalleeOpsIR(fn *FunctionIR) int {
	if fn == nil {
		return 0
	}
	n := 0
	for _, b := range fn.Blocks {
		if b != nil {
			n += len(b.Instructions)
		}
	}
	return n
}

func checkPostInlineCallDepthIR(module *ModuleIR, maxDepth int) error {
	if module == nil || module.Entry == nil || maxDepth <= 0 {
		return nil
	}
	type edge struct {
		callee *FunctionIR
		pos    token.Pos
	}
	adj := make(map[*FunctionIR][]edge, len(module.Functions))
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpCall || inst.Call == nil {
					continue
				}
				if inst.Call.StaticCallee != nil {
					adj[fn] = append(adj[fn], edge{callee: inst.Call.StaticCallee, pos: inst.Position})
				}
				for _, tgt := range inst.Call.StaticTargets {
					if tgt != nil && tgt != inst.Call.StaticCallee {
						adj[fn] = append(adj[fn], edge{callee: tgt, pos: inst.Position})
					}
				}
			}
		}
	}
	memo := make(map[*FunctionIR][]edge, len(module.Functions))
	visiting := make(map[*FunctionIR]bool, len(module.Functions))
	var longest func(fn *FunctionIR) []edge
	longest = func(fn *FunctionIR) []edge {
		if p, ok := memo[fn]; ok {
			return p
		}
		if visiting[fn] {
			return nil
		}
		visiting[fn] = true
		var best []edge
		for _, e := range adj[fn] {
			sub := longest(e.callee)
			if len(sub)+1 > len(best) {
				cand := make([]edge, 0, len(sub)+1)
				cand = append(cand, e)
				cand = append(cand, sub...)
				best = cand
			}
		}
		delete(visiting, fn)
		memo[fn] = best
		return best
	}
	path := longest(module.Entry)
	if len(path)+1 <= maxDepth {
		return nil
	}
	caller := module.Entry
	if maxDepth >= 2 {
		caller = path[maxDepth-2].callee
	}
	tooDeep := path[maxDepth-1]
	var fset *token.FileSet
	if caller != nil && caller.Source != nil {
		fset = caller.Source.Fset
	}
	return semanticError(fset, tooDeep.pos, rejectImplementation, "static function call depth exceeds the eBPF limit")
}

// refineInlineSubprogramsIR performs deterministic module-level SSA inlining
// of small non-recursive subprograms (L4.7b), followed by refineFunctionIR so
// SROA/GVN/LICM can dissolve local allocations that previously crossed the
// call boundary.
// devirtualizeKnownInterfaceCallsIR rewrites interface method invocations whose
// receiver is a direct IROpMakeInterface of a concrete value (for example after
// inlining a constructor returning hash.Hash) into direct static calls so
// subsequent inlining passes can inline the concrete method.
func devirtualizeKnownInterfaceCallsIR(module *ModuleIR) {
	if module == nil {
		return
	}
	// 1-hop concrete allocation propagation for non-root interface helpers
	// (e.g. *bytes.Buffer / *strings.Builder passed to io.Writer helpers).
	// Never propagates into root-package helpers (preserves TestStdlibFNV).
	paramConcrete := make(map[*ValueIR]types.Type)
	paramConflict := make(map[*ValueIR]bool)
	for _, caller := range module.Functions {
		if caller == nil {
			continue
		}
		for _, blk := range caller.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpCall || inst.Call == nil ||
					inst.Call.IsInvoke || inst.Call.StaticCallee == nil {
					continue
				}
				callee := inst.Call.StaticCallee
				if module.Entry != nil && callee.PkgPath == module.Entry.PkgPath {
					continue
				}
				if len(inst.Call.Args) != len(callee.Params) {
					continue
				}
				for i, pID := range callee.Params {
					pv := callee.Value(pID)
					if pv == nil || !isInterfaceType(pv.Type) || isErrorType(pv.Type) {
						continue
					}
					argVal := caller.Value(inst.Call.Args[i])
					var concreteType types.Type
					if argVal != nil && argVal.Def != nil && argVal.Def.Operation == IROpMakeInterface && len(argVal.Def.Args) == 1 {
						if cv := caller.Value(argVal.Def.Args[0]); cv != nil && cv.Type != nil {
							concreteType = cv.Type
						}
					}
					if concreteType == nil {
						paramConflict[pv] = true
						continue
					}
					if prev, ok := paramConcrete[pv]; ok && !types.Identical(types.Unalias(prev), types.Unalias(concreteType)) {
						paramConflict[pv] = true
					} else {
						paramConcrete[pv] = concreteType
					}
				}
			}
		}
	}
	if module.InterfaceParamIR == nil {
		module.InterfaceParamIR = make(map[*ValueIR]types.Type)
	}
	for pv, ct := range paramConcrete {
		if !paramConflict[pv] {
			module.InterfaceParamIR[pv] = ct
		}
	}

	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		changed := false
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpCall || inst.Call == nil || !inst.Call.IsInvoke {
					continue
				}
				if len(inst.Call.StaticTargets) != 1 || inst.Call.StaticTargets[0] == nil {
					continue
				}
				recv := fn.Value(inst.Call.Value)
				if recv == nil || recv.Def == nil || recv.Def.Operation != IROpMakeInterface || len(recv.Def.Args) != 1 {
					continue
				}
				concreteID := recv.Def.Args[0]
				concreteVal := fn.Value(concreteID)
				if concreteVal == nil || concreteVal.Def == nil || concreteVal.Def.Operation != IROpAlloc {
					continue
				}
				target := inst.Call.StaticTargets[0]
				if len(target.Params) != len(inst.Call.Args)+1 {
					continue
				}
				inst.Call.IsInvoke = false
				inst.Call.Method = nil
				inst.Call.Value = NoValue
				inst.Call.StaticCallee = target
				inst.Call.Args = append([]ValueID{concreteID}, inst.Call.Args...)
				inst.Args = append([]ValueID(nil), inst.Call.Args...)
				changed = true
			}
		}
		if changed {
			rebuildValueUsersIR(fn)
		}
	}
}

func refineInlineSubprogramsIR(module *ModuleIR, entrySet map[*FunctionIR]bool, sizes types.Sizes) int {
	if module == nil || len(module.Functions) < 2 {
		return 0
	}
	totalInlined := 0
	inlinesPerCaller := make(map[*FunctionIR]int, len(module.Functions))

	for pass := 0; pass < maxInlinePasses; pass++ {
		devirtualizeKnownInterfaceCallsIR(module)
		if fused := fuseRangeYieldCallsIR(module, entrySet, false); fused > 0 {
			totalInlined += fused
		}
		funcIdx := make(map[*FunctionIR]int, len(module.Functions))
		for i, fn := range module.Functions {
			if fn != nil {
				funcIdx[fn] = i
			}
		}

		// Step 1: count call sites and build deterministic adjacency list.
		callSiteCount := make(map[*FunctionIR]int, len(module.Functions))
		adj := make([][]int, len(module.Functions))
		for i, fn := range module.Functions {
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
					if c := inst.Call.StaticCallee; c != nil {
						if j, ok := funcIdx[c]; ok {
							callSiteCount[c]++
							adj[i] = append(adj[i], j)
						}
					}
					for _, tgt := range inst.Call.StaticTargets {
						if j, ok := funcIdx[tgt]; ok {
							callSiteCount[tgt]++
							adj[i] = append(adj[i], j)
						}
					}
				}
			}
		}

		// 3-color DFS (0=white, 1=gray, 2=black) to mark recursive cycles.
		color := make([]uint8, len(module.Functions))
		recursive := make(map[*FunctionIR]bool, len(module.Functions))
		var stack []int
		var dfs func(u int)
		dfs = func(u int) {
			color[u] = 1
			stack = append(stack, u)
			for _, v := range adj[u] {
				if color[v] == 1 {
					for k := len(stack) - 1; k >= 0; k-- {
						recursive[module.Functions[stack[k]]] = true
						if stack[k] == v {
							break
						}
					}
				} else if color[v] == 0 {
					dfs(v)
				}
			}
			stack = stack[:len(stack)-1]
			color[u] = 2
		}
		for i := range module.Functions {
			if module.Functions[i] != nil && color[i] == 0 {
				dfs(i)
			}
		}

		passInlined := 0
		for _, caller := range module.Functions {
			if caller == nil {
				continue
			}
			leafInlines := 0
			for inlinesPerCaller[caller] < maxInlinesPerCaller && leafInlines < 128 {
				callBlk, callIdx, callee := findNextInlinableCallIR(module, caller, funcIdx, entrySet, callSiteCount, recursive, sizes)
				if callBlk == nil || callee == nil {
					break
				}
				isLeaf := isByteSliceLeafCalleeIR(callee) || isMicroInlineCalleeIR(module, caller, callee, callBlk.Instructions[callIdx])
				if !inlineCallSiteIR(module, caller, callBlk, callIdx, callee) {
					break
				}
				if isLeaf {
					leafInlines++
				} else {
					inlinesPerCaller[caller]++
				}
				passInlined++
				totalInlined++
			}
		}
		if passInlined == 0 {
			break
		}
	}
	if totalInlined > 0 {
		for _, fn := range module.Functions {
			if fn == nil {
				continue
			}
			promoteSingleFrameAllocsIR(fn)
			elideSingleAssignAggregateCopiesIR(fn)
			populateIRMemoryRefs(module, fn)
		}
		pruneUnreachableFunctionsIR(module, entrySet)
	}
	return totalInlined
}

// pruneUnreachableFunctionsIR removes non-entry functions that became
// unreachable after inlining all of their call sites, keeping module.Functions
// and module.CallEdges consistent with VerifyModuleIR.
func pruneUnreachableFunctionsIR(module *ModuleIR, entrySet map[*FunctionIR]bool) {
	if module == nil || len(module.Functions) <= 1 {
		return
	}
	reachable := make(map[*FunctionIR]bool, len(module.Functions))
	queue := make([]*FunctionIR, 0, len(module.Functions))
	mark := func(fn *FunctionIR) {
		if fn != nil && !reachable[fn] {
			reachable[fn] = true
			queue = append(queue, fn)
		}
	}
	mark(module.Entry)
	for _, fn := range module.Functions {
		if entrySet[fn] {
			mark(fn)
		}
	}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, edge := range cur.Calls {
			if edge != nil && edge.Callee != nil {
				mark(edge.Callee)
			}
		}
		for _, v := range cur.Values {
			if v != nil && v.Kind == ValFunc && v.Callee != nil && len(v.Users) > 0 {
				mark(v.Callee)
			}
		}
		for _, blk := range cur.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Call == nil {
					continue
				}
				mark(inst.Call.StaticCallee)
				for _, tgt := range inst.Call.StaticTargets {
					mark(tgt)
				}
			}
		}
	}
	keptFuncs := make([]*FunctionIR, 0, len(module.Functions))
	for _, fn := range module.Functions {
		if reachable[fn] {
			keptFuncs = append(keptFuncs, fn)
		}
	}
	if len(keptFuncs) == len(module.Functions) {
		return
	}
	module.Functions = keptFuncs
	keptEdges := make([]*CallEdgeIR, 0, len(module.CallEdges))
	for _, edge := range module.CallEdges {
		if edge != nil && reachable[edge.Caller] && (edge.Callee == nil || reachable[edge.Callee]) {
			keptEdges = append(keptEdges, edge)
		}
	}
	module.CallEdges = keptEdges
	for param := range module.FunctionParameterIR {
		if param == nil || !reachable[param.Function] {
			delete(module.FunctionParameterIR, param)
		}
	}
}

func findNextInlinableCallIR(
	module *ModuleIR,
	caller *FunctionIR,
	funcIdx map[*FunctionIR]int,
	entrySet map[*FunctionIR]bool,
	callSiteCount map[*FunctionIR]int,
	recursive map[*FunctionIR]bool,
	sizes types.Sizes,
) (*BlockIR, int, *FunctionIR) {
	if caller.Synthetic != "" && len(caller.TypeArgs) == 0 {
		return nil, -1, nil
	}
	for _, blk := range caller.Blocks {
		if blk == nil {
			continue
		}
		for idx, inst := range blk.Instructions {
			if inst == nil || inst.Operation != IROpCall || inst.Call == nil {
				continue
			}
			if inst.Call.IsInvoke || inst.Call.StaticCallee == nil {
				continue
			}
			// Only inline direct syntactic calls (not closed function-value calls).
			if inst.Call.Value != NoValue {
				if cv := caller.Value(inst.Call.Value); cv == nil || cv.Kind != ValFunc {
					continue
				}
			}
			callee := inst.Call.StaticCallee
			if _, ok := funcIdx[callee]; !ok {
				continue
			}
			if entrySet[callee] || recursive[callee] {
				continue
			}
			if !isInlineEligibleCalleeIR(module, caller, callee, inst, callSiteCount[callee], recursive[callee], sizes) {
				continue
			}
			return blk, idx, callee
		}
	}
	return nil, -1, nil
}

// matchEndianWriteCalleeIR recognizes any pure single-block leaf function
// whose body writes a 16-, 32-, or 64-bit unsigned integer into a []byte
// parameter in little- or big-endian byte order, regardless of package origin.
func matchEndianWriteCalleeIR(fn *FunctionIR) (width int, big bool, sliceArgIdx int, valArgIdx int, ok bool) {
	if !isByteSliceLeafCalleeIR(fn) {
		return 0, false, -1, -1, false
	}
	sliceArgIdx, valArgIdx = -1, -1
	for i, pID := range fn.Params {
		pv := fn.Value(pID)
		if pv == nil {
			continue
		}
		if sl, isSlice := types.Unalias(pv.Type).Underlying().(*types.Slice); isSlice && isByteType(sl.Elem()) {
			sliceArgIdx = i
		} else if isInteger(pv.Type) && !isSigned(pv.Type) {
			switch scalarWidth(pv.Type) {
			case 16, 32, 64:
				valArgIdx = i
				width = scalarWidth(pv.Type) / 8
			}
		}
	}
	if sliceArgIdx < 0 || valArgIdx < 0 || width == 0 {
		return 0, false, -1, -1, false
	}
	sliceParamID := fn.Params[sliceArgIdx]
	valParamID := fn.Params[valArgIdx]
	shifts := make(map[int64]int64, width)
	for _, inst := range fn.Blocks[0].Instructions {
		if inst == nil || inst.Operation != IROpStore || len(inst.Args) != 2 {
			continue
		}
		addr := fn.Value(inst.Args[0])
		if addr == nil || addr.Def == nil || addr.Def.Operation != IROpIndexAddr || len(addr.Def.Args) != 2 || addr.Def.Args[0] != sliceParamID {
			return 0, false, -1, -1, false
		}
		byteIdx, isConst := constantInt64ValueIR(fn.Value(addr.Def.Args[1]))
		if !isConst || byteIdx < 0 || byteIdx >= int64(width) {
			return 0, false, -1, -1, false
		}
		stored := fn.Value(inst.Args[1])
		if stored == nil || stored.Def == nil || stored.Def.Operation != IROpConvert || len(stored.Def.Args) != 1 {
			return 0, false, -1, -1, false
		}
		src := fn.Value(stored.Def.Args[0])
		if src == nil {
			return 0, false, -1, -1, false
		}
		if src.ID == valParamID {
			shifts[byteIdx] = 0
			continue
		}
		if src.Def != nil && src.Def.Operation == IROpBinOp && src.Def.Token == token.SHR &&
			len(src.Def.Args) == 2 && src.Def.Args[0] == valParamID {
			sh, shConst := constantInt64ValueIR(fn.Value(src.Def.Args[1]))
			if !shConst {
				return 0, false, -1, -1, false
			}
			shifts[byteIdx] = sh
			continue
		}
		return 0, false, -1, -1, false
	}
	if len(shifts) != width {
		return 0, false, -1, -1, false
	}
	isLE, isBE := true, true
	for i := int64(0); i < int64(width); i++ {
		sh, present := shifts[i]
		if !present {
			return 0, false, -1, -1, false
		}
		if sh != i*8 {
			isLE = false
		}
		if sh != (int64(width)-1-i)*8 {
			isBE = false
		}
	}
	if !isLE && !isBE {
		return 0, false, -1, -1, false
	}
	return width, isBE, sliceArgIdx, valArgIdx, true
}

// isPureStringHelperCalleeIR reports whether callee is a small pure function
// taking and returning strings (such as a prefix/suffix trimmer) with no
// allocations or panics. Inlining these helpers avoids returning a stack-backed
// string pointer through a caller-frame result slot, which the Linux BPF
// verifier rejects ("cannot spill pointers to stack into stack frame of the caller").
func isPureStringHelperCalleeIR(caller, callee *FunctionIR) bool {
	if callee == nil || len(callee.Blocks) == 0 || callee.Recover != nil || len(callee.FreeVars) != 0 {
		return false
	}
	if callee.Signature == nil || callee.Signature.Results().Len() == 0 {
		return false
	}
	res := callee.Signature.Results()
	if res.Len() > 1 && (caller == nil || caller.PkgPath == callee.PkgPath) {
		return false
	}
	hasStringResult := false
	for i := range res.Len() {
		rt := res.At(i).Type()
		if isStringType(rt) {
			hasStringResult = true
		} else if !isInlineSafeScalarReturnTypeIR(rt) {
			return false
		}
	}
	if !hasStringResult {
		return false
	}
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil || (!isStringType(pv.Type) && !isInlineSafeParamTypeIR(pv.Type)) {
			return false
		}
	}
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case IROpAlloc, IROpMakeSlice, IROpMakeMap, IROpMakeChan, IROpMakeClosure, IROpDefer, IROpGo, IROpPanic, IROpRunDefers:
				return false
			}
		}
	}
	return true
}

// isForwardingWrapperCalleeIR reports whether callee is a trivial single-block
// forwarding wrapper (`return target(params...)`), regardless of package
// origin. Inlining forwarding wrappers eliminates redundant BPF call frames
// (and avoids spilling stack pointers across caller frames).
func isForwardingWrapperCalleeIR(callee *FunctionIR) bool {
	if callee == nil || len(callee.Blocks) != 1 || callee.Recover != nil || len(callee.FreeVars) != 0 {
		return false
	}
	insns := callee.Blocks[0].Instructions
	if len(insns) != 2 {
		return false
	}
	call, ret := insns[0], insns[1]
	if call == nil || ret == nil || call.Operation != IROpCall || call.Call == nil ||
		call.Call.IsInvoke || call.Call.StaticCallee == nil || ret.Operation != IROpReturn {
		return false
	}
	if len(call.Call.Args) != len(callee.Params) {
		return false
	}
	for i, arg := range call.Call.Args {
		if arg != callee.Params[i] {
			return false
		}
	}
	if len(ret.Args) == 0 {
		return call.ID == NoValue
	}
	return len(ret.Args) == 1 && ret.Args[0] == call.ID
}

// isByteSliceLeafCalleeIR reports whether callee is a pure single-block leaf
// function taking at least one []byte parameter (such as an endian reader/writer
// or packet-header helper) with no calls, allocations, or control flow.
// Inlining these leaves across packages preserves packet-view bounds proofs
// without package-specific special cases.
func isByteSliceLeafCalleeIR(callee *FunctionIR) bool {
	if callee == nil || len(callee.Blocks) != 1 || callee.Recover != nil || len(callee.FreeVars) != 0 {
		return false
	}
	hasByteSliceParam := false
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil {
			return false
		}
		if sl, ok := types.Unalias(pv.Type).Underlying().(*types.Slice); ok && isByteType(sl.Elem()) {
			hasByteSliceParam = true
		}
	}
	if !hasByteSliceParam {
		return false
	}
	for _, inst := range callee.Blocks[0].Instructions {
		if inst == nil {
			continue
		}
		switch inst.Operation {
		case IROpCall, IROpAlloc, IROpMakeSlice, IROpMakeMap, IROpMakeChan, IROpMakeClosure, IROpDefer, IROpGo, IROpPanic, IROpRunDefers:
			return false
		}
	}
	return true
}

func calleeReturnsLocalBackingIR(callee *FunctionIR) bool {
	if callee == nil {
		return false
	}
	// Collect local allocations and check if any returned string or slice
	// traces back to a local alloc/makeslice inside callee.
	localAllocs := make(map[ValueID]bool)
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst != nil && (inst.Operation == IROpAlloc || inst.Operation == IROpMakeSlice) && inst.ID != NoValue {
				localAllocs[inst.ID] = true
			}
		}
	}
	if len(localAllocs) == 0 {
		return false
	}
	var tracesToLocal func(id ValueID, seen map[ValueID]bool) bool
	tracesToLocal = func(id ValueID, seen map[ValueID]bool) bool {
		if id == NoValue || seen[id] {
			return false
		}
		if localAllocs[id] {
			return true
		}
		seen[id] = true
		v := callee.Value(id)
		if v == nil || v.Def == nil {
			return false
		}
		switch v.Def.Operation {
		case IROpSlice, IROpConvert, IROpChangeType, IROpIndexAddr, IROpFieldAddr:
			if len(v.Def.Args) > 0 && tracesToLocal(v.Def.Args[0], seen) {
				return true
			}
		case IROpPhi:
			for _, edge := range v.Def.PhiEdges {
				if tracesToLocal(edge.Value, seen) {
					return true
				}
			}
		}
		return false
	}
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil || inst.Operation != IROpReturn {
				continue
			}
			for _, arg := range inst.Args {
				av := callee.Value(arg)
				if av == nil || av.Type == nil {
					continue
				}
				_, isSlice := types.Unalias(av.Type).Underlying().(*types.Slice)
				_, isPtr := types.Unalias(av.Type).Underlying().(*types.Pointer)
				if (isStringType(av.Type) || isSlice || isPtr) && tracesToLocal(arg, make(map[ValueID]bool)) {
					return true
				}
			}
		}
	}
	return false
}

// isTinyStringToScalarCalleeIR reports whether callee is a tiny pure function
// taking a string parameter and returning a scalar (such as a keyword lookup
// or predicate). Inlining avoids spilling stack-backed string pointers across
// BPF subprogram call frames.
func isTinyStringToScalarCalleeIR(callee *FunctionIR) bool {
	if callee == nil || len(callee.Blocks) == 0 || callee.Recover != nil || len(callee.FreeVars) != 0 ||
		callee.Signature == nil || callee.Signature.Results().Len() != 1 || functionIRInsnCount(callee) > 32 {
		return false
	}
	if !isInlineSafeScalarReturnTypeIR(callee.Signature.Results().At(0).Type()) {
		return false
	}
	hasString := false
	for _, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil {
			return false
		}
		if isStringType(pv.Type) {
			hasString = true
		} else if !isInlineSafeNonSliceParamTypeIR(pv.Type) {
			return false
		}
	}
	if !hasString {
		return false
	}
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case IROpAlloc, IROpMakeSlice, IROpMakeMap, IROpMakeChan, IROpMakeClosure, IROpDefer, IROpGo, IROpPanic, IROpRunDefers:
				return false
			}
		}
	}
	return true
}

func isInlineEligibleCalleeIR(module *ModuleIR, caller, callee *FunctionIR, call *InstructionIR, callSiteCount int, recursive bool, sizes types.Sizes) bool {
	if !canInlineCalleeIR(module, caller, callee, call, callSiteCount, recursive, sizes) {
		return false
	}
	mandatoryNonABI := calleeNeedsMandatoryNonABIInlineIR(module, caller, callee, call, sizes)
	returnsFunc := calleeReturnsFuncIR(callee)
	byteSliceLeaf := isByteSliceLeafCalleeIR(callee)
	forwardingWrapper := isForwardingWrapperCalleeIR(callee)
	stringHelper := isPureStringHelperCalleeIR(caller, callee) || isTinyStringToScalarCalleeIR(callee)
	provenanceInline := calleeNeedsProvenanceInlineIR(module, caller, callee, call, sizes) || mandatoryNonABI
	microInline := provenanceInline && isMicroInlineCalleeIR(module, caller, callee, call)
	if caller.PkgPath != callee.PkgPath && !microInline && !byteSliceLeaf && !forwardingWrapper && !stringHelper && !provenanceInline {
		return false
	}
	if (callee.Synthetic != "" && (!provenanceInline || len(callee.TypeArgs) == 0)) || len(callee.FreeVars) != 0 || len(callee.Blocks) == 0 || callee.Recover != nil {
		return false
	}
	if hasNoInlineDirectiveIR(callee) {
		return false
	}
	if len(callee.BoundedRecursionIR) != 0 {
		return false
	}
	if len(call.Call.Args) != len(callee.Params) {
		return false
	}
	constructorInline := isConstructorCalleeIR(module, caller, callee, call)
	if !forwardingWrapper && !stringHelper && !microInline && callee.Signature != nil {
		res := callee.Signature.Results()
		if !provenanceInline {
			if res.Len() > 1 {
				return false
			}
			if res.Len() == 1 && !isInlineSafeScalarReturnTypeIR(res.At(0).Type()) {
				return false
			}
		} else if !constructorInline {
			for i := range res.Len() {
				rt := res.At(i).Type()
				if returnsFunc {
					if _, isSig := types.Unalias(rt).Underlying().(*types.Signature); isSig {
						continue
					}
				}
				if !isInlineSafeReturnTypeIR(rt) {
					return false
				}
			}
		}
		if res.Len() > 1 && call.ID != NoValue {
			cv := caller.Value(call.ID)
			if cv == nil {
				return false
			}
			for _, u := range cv.Users {
				if u == nil || u.Operation != IROpExtract || u.FieldIdx < 0 || u.FieldIdx >= res.Len() {
					return false
				}
			}
		}
		if res.Len() == 1 && !constructorInline && calleeReturnsLocalBackingIR(callee) {
			_, returnsSlice := types.Unalias(res.At(0).Type()).Underlying().(*types.Slice)
			nonRoot := module == nil || module.Entry == nil || callee.PkgPath != module.Entry.PkgPath
			if !(provenanceInline && returnsSlice && nonRoot) {
				return false
			}
		}
	}
	resolver := memoryRegionResolver{module: module, sizes: sizes}
	for k, pID := range callee.Params {
		pv := callee.Value(pID)
		if pv == nil {
			return false
		}
		if forwardingWrapper || (stringHelper && isStringType(pv.Type)) {
			continue
		}
		if byteSliceLeaf {
			if sl, ok := types.Unalias(pv.Type).Underlying().(*types.Slice); ok && isByteType(sl.Elem()) {
				continue
			}
		}
		if !provenanceInline && !microInline {
			if !isInlineSafeNonSliceParamTypeIR(pv.Type) {
				return false
			}
		} else if _, isSig := types.Unalias(pv.Type).Underlying().(*types.Signature); isSig {
			av := caller.Value(call.Call.Args[k])
			isStaticFunc := av != nil && av.Kind == ValFunc && av.Callee != nil
			if !isStaticFunc {
				return false
			}
		} else if !isInlineSafeParamTypeIR(pv.Type) {
			return false
		}
		argID := call.Call.Args[k]
		if arg := caller.Value(argID); arg != nil && arg.IsNil() {
			if _, isSlice := types.Unalias(pv.Type).Underlying().(*types.Slice); !isSlice {
				return false
			}
		}
		// Never inline calls passing kernel-field/borrowed kernel pointers so
		// kernel field escape diagnostics remain intact.
		if _, isPtr := types.Unalias(pv.Type).Underlying().(*types.Pointer); isPtr {
			ref := resolver.referenceIR(caller, argID)
			for _, reg := range ref.Regions {
				if reg.Kind == RegionKernel || reg.kernel != nil {
					return false
				}
			}
		}
	}
	// Do not inline callees referenced by closures in caller.
	for _, blk := range caller.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst != nil && inst.Operation == IROpMakeClosure {
				for _, arg := range inst.Args {
					if v := caller.Value(arg); v != nil && v.Kind == ValFunc && v.Callee == callee {
						return false
					}
				}
			}
		}
	}
	hasReturn := false
	for _, blk := range callee.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			switch inst.Operation {
			case IROpDefer, IROpGo, IROpRunDefers, IROpMakeChan:
				return false
			case IROpMakeClosure:
				if !returnsFunc {
					return false
				}
			case IROpPanic:
				if !provenanceInline {
					return false
				}
			case IROpReturn:
				hasReturn = true
			case IROpCall:
				if inst.Call == nil || inst.Call.IsInvoke || inst.Call.Builtin == "recover" {
					return false
				}
				if inst.Call.StaticCallee == nil && inst.Call.StaticExt == nil && inst.Call.Builtin == "" {
					isFuncParam := false
					for _, pID := range callee.Params {
						if pID == inst.Call.Value {
							isFuncParam = true
							break
						}
					}
					if !isFuncParam {
						return false
					}
				}
			}
		}
	}
	return hasReturn
}

func isInlineSafeScalarReturnTypeIR(typ types.Type) bool {
	if typ == nil {
		return true
	}
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	info := basic.Info()
	return info&(types.IsBoolean|types.IsInteger) != 0
}

func isInlineSafeNonSliceParamTypeIR(typ types.Type) bool {
	return isInlineSafeNonSliceParamTypeSeenIR(typ, make(map[types.Type]bool))
}

func isInlineSafeNonSliceParamTypeSeenIR(typ types.Type, seen map[types.Type]bool) bool {
	if typ == nil {
		return false
	}
	typ = types.Unalias(typ)
	if seen[typ] {
		return true
	}
	seen[typ] = true
	defer delete(seen, typ)
	if named, ok := typ.(*types.Named); ok {
		if obj := named.Obj(); obj != nil && obj.Pkg() != nil && obj.Pkg().Path() == "ruraq.dev" {
			return false
		}
	}
	switch u := typ.Underlying().(type) {
	case *types.Basic:
		info := u.Info()
		return info&(types.IsBoolean|types.IsInteger) != 0
	case *types.Pointer:
		return isInlineSafeNonSliceParamTypeSeenIR(u.Elem(), seen)
	case *types.Array:
		return isInlineSafeNonSliceParamTypeSeenIR(u.Elem(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !isInlineSafeNonSliceParamTypeSeenIR(u.Field(i).Type(), seen) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// isInlineSafeReturnTypeIR allows void, scalars, slices, strings, errors, and
// flat aggregates while rejecting raw pointers so escape rules on returned
// pointers are never bypassed by inlining.
func isInlineSafeReturnTypeIR(typ types.Type) bool {
	return isInlineSafeReturnTypeSeenIR(typ, make(map[types.Type]bool), false)
}

func isInlineSafeReturnTypeSeenIR(typ types.Type, seen map[types.Type]bool, inStruct bool) bool {
	if typ == nil {
		return true
	}
	typ = types.Unalias(typ)
	if seen[typ] {
		return true
	}
	seen[typ] = true
	defer delete(seen, typ)
	if named, ok := typ.(*types.Named); ok {
		if obj := named.Obj(); obj != nil {
			if obj.Pkg() == nil && obj.Name() == "error" {
				return true
			}
			if obj.Pkg() != nil && obj.Pkg().Path() == "ruraq.dev" {
				return false
			}
		}
	}
	switch u := typ.Underlying().(type) {
	case *types.Basic:
		info := u.Info()
		return info&(types.IsBoolean|types.IsInteger|types.IsString) != 0 || u.Kind() == types.UnsafePointer
	case *types.Slice:
		return isInlineSafeReturnTypeSeenIR(u.Elem(), seen, inStruct)
	case *types.Pointer:
		return isInlineSafeReturnTypeSeenIR(u.Elem(), seen, inStruct)
	case *types.Array:
		if u.Len() == 0 {
			return true
		}
		return isInlineSafeReturnTypeSeenIR(u.Elem(), seen, inStruct)
	case *types.Interface:
		return inStruct && u.NumMethods() == 0
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !isInlineSafeReturnTypeSeenIR(u.Field(i).Type(), seen, true) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// isInlineSafeParamTypeIR allows scalars, strings, slices, and pointers/aggregates
// of plain user types while preserving subprogram boundaries for ruraq
// runtime/kernel/map types, floats, maps, channels, and function values.
func isInlineSafeParamTypeIR(typ types.Type) bool {
	return isInlineSafeParamTypeSeenIR(typ, make(map[types.Type]bool), false)
}

func isInlineSafeParamTypeSeenIR(typ types.Type, seen map[types.Type]bool, inStruct bool) bool {
	if typ == nil {
		return false
	}
	typ = types.Unalias(typ)
	if seen[typ] {
		return true
	}
	seen[typ] = true
	defer delete(seen, typ)
	if named, ok := typ.(*types.Named); ok {
		if obj := named.Obj(); obj != nil {
			if obj.Pkg() == nil && obj.Name() == "error" {
				return true
			}
			if obj.Pkg() != nil && obj.Pkg().Path() == "ruraq.dev" {
				return false
			}
		}
	}
	switch u := typ.Underlying().(type) {
	case *types.Basic:
		info := u.Info()
		return info&(types.IsBoolean|types.IsInteger|types.IsString) != 0 || u.Kind() == types.UnsafePointer
	case *types.Slice:
		return isInlineSafeParamTypeSeenIR(u.Elem(), seen, inStruct)
	case *types.Pointer:
		return isInlineSafeParamTypeSeenIR(u.Elem(), seen, inStruct)
	case *types.Array:
		if u.Len() == 0 {
			return true
		}
		return isInlineSafeParamTypeSeenIR(u.Elem(), seen, inStruct)
	case *types.Interface:
		return inStruct && u.NumMethods() == 0
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !isInlineSafeParamTypeSeenIR(u.Field(i).Type(), seen, true) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func inlineCallSiteIR(module *ModuleIR, caller *FunctionIR, callBlock *BlockIR, callIdx int, callee *FunctionIR) bool {
	call := callBlock.Instructions[callIdx]
	if len(caller.Values) == 0 {
		caller.Values = []*ValueIR{nil}
	}

	valMap := make([]ValueID, len(callee.Values))
	for k, pID := range callee.Params {
		if int(pID) < len(valMap) {
			valMap[pID] = call.Call.Args[k]
		}
	}
	for id := ValueID(1); int(id) < len(callee.Values); id++ {
		v := callee.Values[id]
		if v == nil || valMap[id] != NoValue || v.Kind == ValInstr || v.Kind == ValParam || v.Kind == ValFreeVar {
			continue
		}
		newID := ValueID(len(caller.Values))
		caller.Values = append(caller.Values, &ValueIR{
			ID:       newID,
			Kind:     v.Kind,
			Name:     v.Name,
			Type:     v.Type,
			Pos:      call.Position,
			Function: caller,
			Index:    v.Index,
			Const:    v.Const,
			Global:   v.Global,
			Callee:   v.Callee,
			ExtFunc:  v.ExtFunc,
			Builtin:  v.Builtin,
		})
		valMap[id] = newID
	}

	// Split callBlock into before (stays in callBlock) and after (new afterBlock).
	beforeInstrs := append([]*InstructionIR(nil), callBlock.Instructions[:callIdx]...)
	afterInstrs := append([]*InstructionIR(nil), callBlock.Instructions[callIdx+1:]...)
	afterBlock := &BlockIR{
		Function:     caller,
		Instructions: afterInstrs,
		Successors:   append([]*BlockIR(nil), callBlock.Successors...),
	}
	for _, inst := range afterBlock.Instructions {
		inst.Block = afterBlock
	}
	for _, succ := range afterBlock.Successors {
		for _, inst := range succ.Instructions {
			if inst.Operation == IROpPhi {
				for eIdx := range inst.PhiEdges {
					if inst.PhiEdges[eIdx].Pred == callBlock {
						inst.PhiEdges[eIdx].Pred = afterBlock
					}
				}
			}
		}
	}

	// Allocate cloned callee blocks and instructions (pass 1: ValueIDs).
	clonedBlocks := make([]*BlockIR, len(callee.Blocks))
	blockMap := make(map[*BlockIR]*BlockIR, len(callee.Blocks))
	for i, oldBlk := range callee.Blocks {
		nb := &BlockIR{Function: caller}
		clonedBlocks[i] = nb
		blockMap[oldBlk] = nb
	}

	instMap := make(map[*InstructionIR]*InstructionIR, functionIRInsnCount(callee))
	for i, oldBlk := range callee.Blocks {
		newBlk := clonedBlocks[i]
		newBlk.Instructions = make([]*InstructionIR, 0, len(oldBlk.Instructions))
		for _, oldInst := range oldBlk.Instructions {
			if oldInst.Operation == IROpReturn {
				continue
			}
			ci := &InstructionIR{
				Token:     oldInst.Token,
				CommaOk:   oldInst.CommaOk,
				FieldIdx:  oldInst.FieldIdx,
				Heap:      oldInst.Heap,
				ChanDir:   oldInst.ChanDir,
				IsString:  oldInst.IsString,
				Asserted:  oldInst.Asserted,
				Operation: oldInst.Operation,
				Type:      oldInst.Type,
				Position:  oldInst.Position,
				Block:     newBlk,
			}
			if oldInst.ID != NoValue {
				newID := ValueID(len(caller.Values))
				pos := oldInst.Position
				if oldVal := callee.Value(oldInst.ID); oldVal != nil && oldVal.Pos.IsValid() {
					pos = oldVal.Pos
				}
				caller.Values = append(caller.Values, &ValueIR{
					ID:       newID,
					Kind:     ValInstr,
					Type:     oldInst.Type,
					Pos:      pos,
					Function: caller,
					Def:      ci,
				})
				ci.ID = newID
				valMap[oldInst.ID] = newID
			}
			instMap[oldInst] = ci
			newBlk.Instructions = append(newBlk.Instructions, ci)
		}
	}

	mapVal := func(id ValueID) ValueID {
		if id == NoValue || int(id) >= len(valMap) {
			return NoValue
		}
		return valMap[id]
	}

	// Pass 2: remap operands, phi edges, call operands, targets, and returns.
	numResults := 0
	if callee.Signature != nil {
		numResults = callee.Signature.Results().Len()
	}
	var returns []PhiEdgeIR
	var multiReturns [][]PhiEdgeIR
	if numResults > 1 {
		multiReturns = make([][]PhiEdgeIR, numResults)
	}
	for i, oldBlk := range callee.Blocks {
		newBlk := clonedBlocks[i]
		hasReturn := false
		for _, oldInst := range oldBlk.Instructions {
			if oldInst.Operation == IROpReturn {
				hasReturn = true
				if numResults > 1 {
					for f := 0; f < numResults; f++ {
						var rv ValueID
						if f < len(oldInst.Args) {
							rv = mapVal(oldInst.Args[f])
						}
						multiReturns[f] = append(multiReturns[f], PhiEdgeIR{Pred: newBlk, Value: rv})
					}
				} else {
					retVal := NoValue
					if len(oldInst.Args) == 1 {
						retVal = mapVal(oldInst.Args[0])
					}
					returns = append(returns, PhiEdgeIR{Pred: newBlk, Value: retVal})
				}
				newBlk.Instructions = append(newBlk.Instructions, &InstructionIR{
					Operation: IROpJump,
					Position:  call.Position,
					Block:     newBlk,
					Targets:   []*BlockIR{afterBlock},
				})
				newBlk.Successors = []*BlockIR{afterBlock}
				continue
			}
			ci := instMap[oldInst]
			if len(oldInst.Args) > 0 {
				ci.Args = make([]ValueID, len(oldInst.Args))
				for k, a := range oldInst.Args {
					ci.Args[k] = mapVal(a)
				}
			}
			if len(oldInst.PhiEdges) > 0 {
				ci.PhiEdges = make([]PhiEdgeIR, len(oldInst.PhiEdges))
				for k, e := range oldInst.PhiEdges {
					ci.PhiEdges[k] = PhiEdgeIR{
						Pred:  blockMap[e.Pred],
						Value: mapVal(e.Value),
					}
				}
			}
			if oldInst.Call != nil {
				cc := *oldInst.Call
				cc.Value = mapVal(oldInst.Call.Value)
				if len(oldInst.Call.Args) > 0 {
					cc.Args = make([]ValueID, len(oldInst.Call.Args))
					for k, a := range oldInst.Call.Args {
						cc.Args[k] = mapVal(a)
					}
				}
				if cc.StaticCallee == nil && cc.StaticExt == nil && cc.Builtin == "" && !cc.IsInvoke && cc.Value != NoValue {
					if target := caller.Value(cc.Value); target != nil {
						if target.Kind == ValFunc && target.Callee != nil {
							cc.Value = NoValue
							cc.StaticCallee = target.Callee
							cc.StaticTargets = []*FunctionIR{target.Callee}
							cc.StaticResolution = callResolution{kind: callResolveOrdinaryBody}
							cc.TargetResolutions = []callResolution{{kind: callResolveOrdinaryBody}}
						} else if target.Def != nil && target.Def.Operation == IROpMakeClosure && len(target.Def.Args) > 0 {
							if fnVal := caller.Value(target.Def.Args[0]); fnVal != nil && fnVal.Kind == ValFunc && fnVal.Callee != nil {
								cc.StaticCallee = fnVal.Callee
								cc.StaticTargets = []*FunctionIR{fnVal.Callee}
								cc.StaticResolution = callResolution{kind: callResolveOrdinaryBody}
								cc.TargetResolutions = []callResolution{{kind: callResolveOrdinaryBody}}
							}
						}
					}
				}
				ci.Call = &cc
				syncCallArgsIR(ci)
			}
			if oldInst.Select != nil {
				sel := &SelectDataIR{
					Blocking: oldInst.Select.Blocking,
					States:   make([]SelectStateIR, len(oldInst.Select.States)),
				}
				for k, st := range oldInst.Select.States {
					st.Chan = mapVal(st.Chan)
					st.Send = mapVal(st.Send)
					sel.States[k] = st
				}
				ci.Select = sel
			}
			if len(oldInst.Targets) > 0 {
				ci.Targets = make([]*BlockIR, len(oldInst.Targets))
				for k, t := range oldInst.Targets {
					ci.Targets[k] = blockMap[t]
				}
			}
		}
		if !hasReturn && len(oldBlk.Successors) > 0 {
			newBlk.Successors = make([]*BlockIR, len(oldBlk.Successors))
			for k, s := range oldBlk.Successors {
				newBlk.Successors[k] = blockMap[s]
			}
		}
	}

	// Connect callBlock -> clonedBlocks[0].
	beforeInstrs = append(beforeInstrs, &InstructionIR{
		Operation: IROpJump,
		Position:  call.Position,
		Block:     callBlock,
		Targets:   []*BlockIR{clonedBlocks[0]},
	})
	callBlock.Instructions = beforeInstrs
	callBlock.Successors = []*BlockIR{clonedBlocks[0]}

	// Insert clonedBlocks and afterBlock immediately after callBlock so
	// caller.Blocks preserves RPO/dominator-before-use order for regalloc.
	insertAt := len(caller.Blocks)
	for i, blk := range caller.Blocks {
		if blk == callBlock {
			insertAt = i + 1
			break
		}
	}
	tail := append([]*BlockIR(nil), caller.Blocks[insertAt:]...)
	caller.Blocks = append(caller.Blocks[:insertAt], clonedBlocks...)
	caller.Blocks = append(caller.Blocks, afterBlock)
	caller.Blocks = append(caller.Blocks, tail...)

	// Wire return value(s) into caller.
	replaceCallUses := func(oldID, newID ValueID) {
		replaceValueUsesIR(caller, oldID, newID)
		for _, edge := range caller.Calls {
			if edge == nil {
				continue
			}
			for i, arg := range edge.Arguments {
				if arg == oldID {
					edge.Arguments[i] = newID
				}
			}
			for i, cap := range edge.Captures {
				if cap == oldID {
					edge.Captures[i] = newID
				}
			}
		}
	}
	if call.ID != NoValue {
		if numResults > 1 {
			cv := caller.Value(call.ID)
			var extracts []*InstructionIR
			if cv != nil {
				extracts = append(extracts, cv.Users...)
			}
			var phis []*InstructionIR
			removeSet := make(map[*InstructionIR]bool, len(extracts))
			for _, ext := range extracts {
				if ext == nil || ext.Operation != IROpExtract || ext.FieldIdx < 0 || ext.FieldIdx >= numResults {
					continue
				}
				removeSet[ext] = true
				edges := multiReturns[ext.FieldIdx]
				if len(edges) > 1 && edges[0].Value != NoValue {
					phiEdges := append([]PhiEdgeIR(nil), edges...)
					phiArgs := make([]ValueID, len(phiEdges))
					for k, edge := range phiEdges {
						phiArgs[k] = edge.Value
					}
					phi := &InstructionIR{
						ID:        ext.ID,
						Args:      phiArgs,
						Operation: IROpPhi,
						Type:      ext.Type,
						Position:  ext.Position,
						Block:     afterBlock,
						PhiEdges:  phiEdges,
					}
					phis = append(phis, phi)
					if ev := caller.Value(ext.ID); ev != nil {
						ev.Def = phi
					}
				} else if len(edges) == 1 && edges[0].Value != NoValue {
					replaceCallUses(ext.ID, edges[0].Value)
					if ev := caller.Value(ext.ID); ev != nil {
						ev.Kind = ValConst
						ev.Const = nil
						ev.Def = nil
						ev.Users = nil
					}
				}
			}
			if len(removeSet) > 0 {
				for _, blk := range caller.Blocks {
					if blk == nil {
						continue
					}
					kept := blk.Instructions[:0]
					for _, bi := range blk.Instructions {
						if !removeSet[bi] {
							kept = append(kept, bi)
						}
					}
					blk.Instructions = kept
				}
			}
			if len(phis) > 0 {
				afterBlock.Instructions = append(phis, afterBlock.Instructions...)
			}
			if cv != nil {
				cv.Kind = ValConst
				cv.Const = nil
				cv.Def = nil
				cv.Users = nil
			}
		} else if len(returns) > 1 && returns[0].Value != NoValue {
			phiArgs := make([]ValueID, len(returns))
			for k, edge := range returns {
				phiArgs[k] = edge.Value
			}
			phi := &InstructionIR{
				ID:        call.ID,
				Args:      phiArgs,
				Operation: IROpPhi,
				Type:      call.Type,
				Position:  call.Position,
				Block:     afterBlock,
				PhiEdges:  returns,
			}
			afterBlock.Instructions = append([]*InstructionIR{phi}, afterBlock.Instructions...)
			if v := caller.Value(call.ID); v != nil {
				v.Def = phi
			}
		} else {
			if len(returns) == 1 && returns[0].Value != NoValue {
				replaceCallUses(call.ID, returns[0].Value)
			}
			if v := caller.Value(call.ID); v != nil {
				v.Kind = ValConst
				v.Const = nil
				v.Def = nil
				v.Users = nil
			}
		}
	}

	// Update module.CallEdges and caller.Calls.
	removedEdge := (*CallEdgeIR)(nil)
	keptCallerCalls := caller.Calls[:0]
	for _, edge := range caller.Calls {
		if edge.CallSite == call {
			removedEdge = edge
			continue
		}
		keptCallerCalls = append(keptCallerCalls, edge)
	}
	caller.Calls = keptCallerCalls
	if removedEdge != nil {
		keptModEdges := module.CallEdges[:0]
		for _, edge := range module.CallEdges {
			if edge == removedEdge {
				continue
			}
			keptModEdges = append(keptModEdges, edge)
		}
		module.CallEdges = keptModEdges
	}
	copiedSites := make(map[*InstructionIR]bool, len(callee.Calls))
	for _, oldEdge := range callee.Calls {
		clonedSite, ok := instMap[oldEdge.CallSite]
		if !ok {
			continue
		}
		copiedSites[clonedSite] = true
		newEdge := &CallEdgeIR{
			Caller:     caller,
			Callee:     oldEdge.Callee,
			CallSite:   clonedSite,
			Kind:       oldEdge.Kind,
			External:   oldEdge.External,
			TargetName: oldEdge.TargetName,
			Position:   call.Position,
		}
		if newEdge.Callee == nil && clonedSite.Call != nil && clonedSite.Call.StaticCallee != nil {
			newEdge.Callee = clonedSite.Call.StaticCallee
			newEdge.External = false
			newEdge.Kind = CallDirect
			newEdge.TargetName = qualifiedFunctionIR(newEdge.Callee)
		}
		if len(oldEdge.Arguments) > 0 {
			newEdge.Arguments = make([]ValueID, len(oldEdge.Arguments))
			for k, a := range oldEdge.Arguments {
				newEdge.Arguments[k] = mapVal(a)
			}
		} else if clonedSite.Call != nil && len(clonedSite.Call.Args) > 0 {
			newEdge.Arguments = append([]ValueID(nil), clonedSite.Call.Args...)
		}
		if len(oldEdge.Captures) > 0 {
			newEdge.Captures = make([]ValueID, len(oldEdge.Captures))
			for k, c := range oldEdge.Captures {
				newEdge.Captures[k] = mapVal(c)
			}
		}
		caller.Calls = append(caller.Calls, newEdge)
		module.CallEdges = append(module.CallEdges, newEdge)
	}
	for _, oldBlk := range callee.Blocks {
		for _, oldInst := range oldBlk.Instructions {
			ci, ok := instMap[oldInst]
			if !ok || copiedSites[ci] || ci.Operation != IROpCall || ci.Call == nil || ci.Call.StaticCallee == nil {
				continue
			}
			newEdge := &CallEdgeIR{
				Caller:     caller,
				Callee:     ci.Call.StaticCallee,
				CallSite:   ci,
				Kind:       CallDirect,
				Arguments:  append([]ValueID(nil), ci.Call.Args...),
				TargetName: qualifiedFunctionIR(ci.Call.StaticCallee),
				Position:   call.Position,
			}
			caller.Calls = append(caller.Calls, newEdge)
			module.CallEdges = append(module.CallEdges, newEdge)
		}
	}

	rebuildCFGAndDomIR(caller)
	rebuildValueUsersIR(caller)
	return true
}

func hasNoInlineDirectiveIR(fn *FunctionIR) bool {
	if fn == nil {
		return false
	}
	decl, ok := fn.Syntax.(*ast.FuncDecl)
	if !ok || decl == nil || decl.Doc == nil {
		return false
	}
	for _, comment := range decl.Doc.List {
		if comment != nil && comment.Text == "//go:noinline" {
			return true
		}
	}
	return false
}

func rebuildCFGAndDomIR(fn *FunctionIR) {
	for i, blk := range fn.Blocks {
		blk.Index = i
		blk.Predecessors = blk.Predecessors[:0]
		blk.Idom = nil
		blk.Dominees = blk.Dominees[:0]
		blk.domPre = 0
		blk.domPost = 0
	}
	for _, blk := range fn.Blocks {
		for _, succ := range blk.Successors {
			succ.Predecessors = append(succ.Predecessors, blk)
		}
	}
	// Align every IROpPhi's PhiEdges and Args with the exact Predecessors order.
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if inst.Operation != IROpPhi || len(inst.PhiEdges) == 0 {
				continue
			}
			orderedEdges := make([]PhiEdgeIR, 0, len(blk.Predecessors))
			orderedArgs := make([]ValueID, 0, len(blk.Predecessors))
			for _, pred := range blk.Predecessors {
				for _, edge := range inst.PhiEdges {
					if edge.Pred == pred {
						orderedEdges = append(orderedEdges, edge)
						orderedArgs = append(orderedArgs, edge.Value)
						break
					}
				}
			}
			if len(orderedEdges) == len(blk.Predecessors) {
				inst.PhiEdges = orderedEdges
				inst.Args = orderedArgs
			}
		}
	}
	dt := buildDomTree(fn)
	for i, blk := range fn.Blocks {
		if i > 0 && dt.idom[i] >= 0 && dt.idom[i] < len(fn.Blocks) {
			blk.Idom = fn.Blocks[dt.idom[i]]
			blk.Idom.Dominees = append(blk.Idom.Dominees, blk)
		}
	}
	clock := 0
	var visit func(*BlockIR)
	visit = func(block *BlockIR) {
		clock++
		block.domPre = clock
		for _, child := range block.Dominees {
			visit(child)
		}
		clock++
		block.domPost = clock
	}
	if len(fn.Blocks) > 0 {
		visit(fn.Blocks[0])
	}
}

func syncCallArgsIR(inst *InstructionIR) {
	if inst == nil || inst.Call == nil {
		return
	}
	if inst.Call.Value != NoValue {
		args := make([]ValueID, 0, 1+len(inst.Call.Args))
		args = append(args, inst.Call.Value)
		args = append(args, inst.Call.Args...)
		inst.Args = args
		return
	}
	inst.Args = append([]ValueID(nil), inst.Call.Args...)
}

func isNonEscapingClosureIR(fn *FunctionIR, v *ValueIR, seen map[ValueID]bool) bool {
	if fn == nil || v == nil || v.ID == NoValue {
		return false
	}
	if seen[v.ID] {
		return true
	}
	seen[v.ID] = true
	for _, u := range v.Users {
		if u == nil {
			continue
		}
		switch u.Operation {
		case IROpChangeType:
			if len(u.Args) != 1 || u.Args[0] != v.ID || !isNonEscapingClosureIR(fn, fn.Value(u.ID), seen) {
				return false
			}
		case IROpCall:
			if u.Call == nil || u.Call.IsInvoke {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func resolveStaticFuncArgIR(fn *FunctionIR, id ValueID) (*FunctionIR, []ValueID, bool) {
	seen := make(map[ValueID]bool)
	for id != NoValue && !seen[id] {
		seen[id] = true
		v := fn.Value(id)
		if v == nil {
			return nil, nil, false
		}
		if v.Kind == ValFunc {
			if v.Callee != nil && len(v.Callee.Blocks) > 0 && len(v.Callee.FreeVars) == 0 &&
				v.Callee.Synthetic != "range-over-func yield" {
				return v.Callee, nil, true
			}
			return nil, nil, false
		}
		if v.Kind != ValInstr || v.Def == nil {
			return nil, nil, false
		}
		switch v.Def.Operation {
		case IROpChangeType:
			if len(v.Def.Args) != 1 {
				return nil, nil, false
			}
			id = v.Def.Args[0]
		case IROpMakeClosure:
			if len(v.Def.Args) == 0 || !isNonEscapingClosureIR(fn, v, make(map[ValueID]bool)) {
				return nil, nil, false
			}
			fv := fn.Value(v.Def.Args[0])
			if fv == nil || fv.Kind != ValFunc || fv.Callee == nil || len(fv.Callee.Blocks) == 0 ||
				fv.Callee.Synthetic == "range-over-func yield" {
				return nil, nil, false
			}
			caps := v.Def.Args[1:]
			if len(caps) != len(fv.Callee.FreeVars) {
				return nil, nil, false
			}
			return fv.Callee, append([]ValueID(nil), caps...), true
		default:
			return nil, nil, false
		}
	}
	return nil, nil, false
}

func funcParamCanSpecializeIR(fn *FunctionIR, pID ValueID) bool {
	pv := fn.Value(pID)
	if pv == nil {
		return false
	}
	seen := make(map[ValueID]bool)
	var check func(id ValueID) bool
	check = func(id ValueID) bool {
		if seen[id] {
			return true
		}
		seen[id] = true
		v := fn.Value(id)
		if v == nil {
			return false
		}
		for _, u := range v.Users {
			if u == nil {
				continue
			}
			switch u.Operation {
			case IROpChangeType:
				if len(u.Args) != 1 || u.Args[0] != id || !check(u.ID) {
					return false
				}
			case IROpCall:
				if u.Call == nil || u.Call.IsInvoke {
					return false
				}
				if u.Call.Value == id {
					continue
				}
				if u.Call.StaticCallee != nil {
					forwarded := false
					for _, a := range u.Call.Args {
						if a == id {
							forwarded = true
							break
						}
					}
					if forwarded {
						continue
					}
				}
				return false
			default:
				return false
			}
		}
		return true
	}
	return check(pID)
}

func computeRecursiveFunctionsIR(m *ModuleIR) map[*FunctionIR]bool {
	rec := make(map[*FunctionIR]bool, len(m.Functions))
	idx := make(map[*FunctionIR]int, len(m.Functions))
	for i, fn := range m.Functions {
		if fn != nil {
			idx[fn] = i
		}
	}
	adj := make([][]int, len(m.Functions))
	for i, fn := range m.Functions {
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
				if c := inst.Call.StaticCallee; c != nil {
					if j, ok := idx[c]; ok {
						adj[i] = append(adj[i], j)
					}
				}
				for _, tgt := range inst.Call.StaticTargets {
					if j, ok := idx[tgt]; ok {
						adj[i] = append(adj[i], j)
					}
				}
			}
		}
	}
	color := make([]uint8, len(m.Functions))
	var stack []int
	var dfs func(u int)
	dfs = func(u int) {
		color[u] = 1
		stack = append(stack, u)
		for _, v := range adj[u] {
			if color[v] == 1 {
				for k := len(stack) - 1; k >= 0; k-- {
					rec[m.Functions[stack[k]]] = true
					if stack[k] == v {
						break
					}
				}
			} else if color[v] == 0 {
				dfs(v)
			}
		}
		stack = stack[:len(stack)-1]
		color[u] = 2
	}
	for i := range m.Functions {
		if m.Functions[i] != nil && color[i] == 0 {
			dfs(i)
		}
	}
	return rec
}

type funcParamBindingIR struct {
	target       *FunctionIR
	closedTarget *FunctionIR
	captures     []ValueID
}

// monomorphizeFuncParamsIR specializes reachable direct calls where an argument
// has *types.Signature underlying type and resolves statically to a bare ValFunc
// or a non-escaping IROpMakeClosure, propagating bindings transitively across
// multiple hops while leaving recursive functions and range-over-func yield
// callbacks untouched.
func monomorphizeFuncParamsIR(m *ModuleIR, skipMemoryRefs bool) {
	if m == nil || len(m.Functions) == 0 {
		return
	}
	recursive := computeRecursiveFunctionsIR(m)
	closedClones := make(map[*FunctionIR]*FunctionIR)
	specCache := make(map[string]*FunctionIR)
	specializedOriginals := make(map[*FunctionIR]bool)
	origOf := make(map[*FunctionIR]*FunctionIR, len(m.Functions))
	for _, fn := range m.Functions {
		if fn != nil {
			origOf[fn] = fn
		}
	}
	const maxSpecClones = 256
	clonesCreated := 0

	queue := append([]*FunctionIR(nil), m.Functions...)
	inQueue := make(map[*FunctionIR]bool, len(queue))
	for _, fn := range queue {
		if fn != nil {
			inQueue[fn] = true
		}
	}
	enqueue := func(fn *FunctionIR) {
		if fn != nil && !inQueue[fn] {
			inQueue[fn] = true
			queue = append(queue, fn)
		}
	}

	anySpecialized := false
	for len(queue) > 0 && clonesCreated < maxSpecClones {
		caller := queue[0]
		queue = queue[1:]
		delete(inQueue, caller)
		if caller == nil || len(caller.Blocks) == 0 {
			continue
		}
		callerChanged := false
		for _, blk := range caller.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpCall || inst.Call == nil ||
					inst.Call.IsInvoke || inst.Call.StaticCallee == nil {
					continue
				}
				callee := inst.Call.StaticCallee
				if callee == nil || len(callee.Blocks) == 0 || len(callee.FreeVars) != 0 ||
					callee.Recover != nil || len(inst.Call.Args) != len(callee.Params) {
					continue
				}
				origCallee := origOf[callee]
				if recursive[callee] || (origCallee != nil && recursive[origCallee]) {
					continue
				}
				var bindings map[int]funcParamBindingIR
				for i, pID := range callee.Params {
					pv := callee.Value(pID)
					if pv == nil || pv.Type == nil {
						continue
					}
					if _, isSig := types.Unalias(pv.Type).Underlying().(*types.Signature); !isSig {
						continue
					}
					if !funcParamCanSpecializeIR(callee, pID) {
						continue
					}
					target, caps, ok := resolveStaticFuncArgIR(caller, inst.Call.Args[i])
					if !ok || target == nil {
						continue
					}
					closedTarget := target
					if len(target.FreeVars) > 0 {
						if cached, exists := closedClones[target]; exists {
							closedTarget = cached
						} else {
							if clonesCreated >= maxSpecClones {
								break
							}
							closedTarget = cloneWithoutFreeVarsIR(m, target, skipMemoryRefs)
							closedClones[target] = closedTarget
							origOf[closedTarget] = target
							specializedOriginals[target] = true
							clonesCreated++
							enqueue(closedTarget)
						}
					}
					if bindings == nil {
						bindings = make(map[int]funcParamBindingIR)
					}
					bindings[i] = funcParamBindingIR{
						target:       target,
						closedTarget: closedTarget,
						captures:     caps,
					}
				}
				if len(bindings) == 0 {
					continue
				}
				var keyBuf strings.Builder
				fmt.Fprintf(&keyBuf, "%p:", callee)
				for i := range callee.Params {
					if b, ok := bindings[i]; ok {
						fmt.Fprintf(&keyBuf, "%d=%p(%d);", i, b.closedTarget, len(b.captures))
					}
				}
				key := keyBuf.String()
				specFn, exists := specCache[key]
				if !exists {
					if clonesCreated >= maxSpecClones {
						continue
					}
					specFn = specializeCalleeFuncParamsIR(m, callee, bindings, skipMemoryRefs)
					specCache[key] = specFn
					origOf[specFn] = origCallee
					specializedOriginals[callee] = true
					clonesCreated++
					enqueue(specFn)
				}

				// Rewrite call site in caller: unbound args + appended captures.
				newArgs := make([]ValueID, 0, len(inst.Call.Args))
				for i, a := range inst.Call.Args {
					if _, bound := bindings[i]; !bound {
						newArgs = append(newArgs, a)
					}
				}
				for i := range callee.Params {
					if b, bound := bindings[i]; bound {
						newArgs = append(newArgs, b.captures...)
					}
				}
				inst.Call.Value = NoValue
				inst.Call.StaticCallee = specFn
				inst.Call.StaticTargets = []*FunctionIR{specFn}
				inst.Call.StaticResolution = callResolution{kind: callResolveOrdinaryBody}
				inst.Call.TargetResolutions = []callResolution{{kind: callResolveOrdinaryBody}}
				inst.Call.Args = newArgs
				syncCallArgsIR(inst)

				updatedEdge := false
				for _, edge := range caller.Calls {
					if edge != nil && edge.CallSite == inst {
						edge.Callee = specFn
						edge.External = false
						edge.Kind = CallDirect
						edge.TargetName = qualifiedFunctionIR(specFn)
						edge.Arguments = append([]ValueID(nil), newArgs...)
						edge.Captures = nil
						updatedEdge = true
					}
				}
				if !updatedEdge {
					edge := &CallEdgeIR{
						Caller:     caller,
						Callee:     specFn,
						CallSite:   inst,
						Kind:       CallDirect,
						Arguments:  append([]ValueID(nil), newArgs...),
						TargetName: qualifiedFunctionIR(specFn),
						Position:   inst.Position,
					}
					caller.Calls = append(caller.Calls, edge)
					m.CallEdges = append(m.CallEdges, edge)
				}
				callerChanged = true
				anySpecialized = true
			}
		}
		if callerChanged {
			rebuildValueUsersIR(caller)
			cleanupDeadClosuresIR(caller)
			if !skipMemoryRefs {
				for _, blk := range caller.Blocks {
					for _, inst := range blk.Instructions {
						if inst != nil {
							inst.Reads = nil
							inst.Writes = nil
						}
					}
				}
				populateIRMemoryRefs(m, caller)
			}
		}
	}
	if anySpecialized {
		pruneSpecializedOriginalsIR(m, specializedOriginals)
	}
}

func cloneWithoutFreeVarsIR(m *ModuleIR, orig *FunctionIR, skipMemoryRefs bool) *FunctionIR {
	nf := &FunctionIR{
		ID:         len(m.Functions),
		Name:       fmt.Sprintf("%s$closed%d", orig.Name, len(m.Functions)),
		RelName:    fmt.Sprintf("%s$closed%d", orig.RelName, len(m.Functions)),
		PkgPath:    orig.PkgPath,
		Object:     orig.Object,
		Pos:        orig.Pos,
		Parent:     orig.Parent,
		Origin:     orig,
		TypeArgs:   append([]types.Type(nil), orig.TypeArgs...),
		TypeParams: orig.TypeParams,
		Source:     orig.Source,
		Values:     []*ValueIR{nil},
	}
	// Build signature with FreeVars appended as extra parameters.
	var recv *types.Var
	var sigParams []*types.Var
	if orig.Signature != nil {
		recv = orig.Signature.Recv()
		for i := range orig.Signature.Params().Len() {
			sigParams = append(sigParams, orig.Signature.Params().At(i))
		}
	}
	for _, fvID := range orig.FreeVars {
		if fv := orig.Value(fvID); fv != nil {
			sigParams = append(sigParams, types.NewVar(fv.Pos, nil, fv.Name, fv.Type))
		}
	}
	var results *types.Tuple
	variadic := false
	if orig.Signature != nil {
		results = orig.Signature.Results()
		variadic = orig.Signature.Variadic()
	}
	nf.Signature = types.NewSignatureType(recv, nil, nil, types.NewTuple(sigParams...), results, variadic)

	valMap := make([]ValueID, len(orig.Values))
	for _, pID := range orig.Params {
		pv := orig.Value(pID)
		newID := ValueID(len(nf.Values))
		idx := len(nf.Params)
		nf.Values = append(nf.Values, &ValueIR{
			ID: newID, Kind: ValParam, Name: pv.Name, Type: pv.Type, Pos: pv.Pos,
			Function: nf, Index: idx,
		})
		nf.Params = append(nf.Params, newID)
		valMap[pID] = newID
	}
	for _, fvID := range orig.FreeVars {
		fv := orig.Value(fvID)
		newID := ValueID(len(nf.Values))
		idx := len(nf.Params)
		nf.Values = append(nf.Values, &ValueIR{
			ID: newID, Kind: ValParam, Name: fv.Name, Type: fv.Type, Pos: fv.Pos,
			Function: nf, Index: idx,
		})
		nf.Params = append(nf.Params, newID)
		valMap[fvID] = newID
	}
	cloneFunctionBodyIR(m, orig, nf, valMap, nil, nil, skipMemoryRefs)
	m.Functions = append(m.Functions, nf)
	return nf
}

func specializeCalleeFuncParamsIR(m *ModuleIR, orig *FunctionIR, bindings map[int]funcParamBindingIR, skipMemoryRefs bool) *FunctionIR {
	nf := &FunctionIR{
		ID:         len(m.Functions),
		Name:       fmt.Sprintf("%s$spec%d", orig.Name, len(m.Functions)),
		RelName:    fmt.Sprintf("%s$spec%d", orig.RelName, len(m.Functions)),
		PkgPath:    orig.PkgPath,
		Object:     orig.Object,
		Pos:        orig.Pos,
		Parent:     orig.Parent,
		Origin:     orig,
		TypeArgs:   append([]types.Type(nil), orig.TypeArgs...),
		TypeParams: orig.TypeParams,
		Source:     orig.Source,
		Values:     []*ValueIR{nil},
	}

	var recv *types.Var
	paramOffset := 0
	if orig.Signature != nil && orig.Signature.Recv() != nil {
		recv = orig.Signature.Recv()
		paramOffset = 1
	}
	var sigParams []*types.Var
	valMap := make([]ValueID, len(orig.Values))
	for i, pID := range orig.Params {
		if _, bound := bindings[i]; bound {
			continue
		}
		pv := orig.Value(pID)
		newID := ValueID(len(nf.Values))
		idx := len(nf.Params)
		nf.Values = append(nf.Values, &ValueIR{
			ID: newID, Kind: ValParam, Name: pv.Name, Type: pv.Type, Pos: pv.Pos,
			Function: nf, Index: idx,
		})
		nf.Params = append(nf.Params, newID)
		valMap[pID] = newID
		if i >= paramOffset && orig.Signature != nil && i-paramOffset < orig.Signature.Params().Len() {
			sigParams = append(sigParams, orig.Signature.Params().At(i-paramOffset))
		} else if i >= paramOffset {
			sigParams = append(sigParams, types.NewVar(pv.Pos, nil, pv.Name, pv.Type))
		}
	}

	capParamIDs := make(map[int][]ValueID, len(bindings))
	for i := range orig.Params {
		b, bound := bindings[i]
		if !bound {
			continue
		}
		for _, fvID := range b.target.FreeVars {
			fv := b.target.Value(fvID)
			newID := ValueID(len(nf.Values))
			idx := len(nf.Params)
			nf.Values = append(nf.Values, &ValueIR{
				ID: newID, Kind: ValParam, Name: fv.Name, Type: fv.Type, Pos: fv.Pos,
				Function: nf, Index: idx,
			})
			nf.Params = append(nf.Params, newID)
			capParamIDs[i] = append(capParamIDs[i], newID)
			sigParams = append(sigParams, types.NewVar(fv.Pos, nil, fv.Name, fv.Type))
		}
	}
	var results *types.Tuple
	variadic := false
	if orig.Signature != nil {
		results = orig.Signature.Results()
		variadic = orig.Signature.Variadic()
	}
	nf.Signature = types.NewSignatureType(recv, nil, nil, types.NewTuple(sigParams...), results, variadic)

	// Map bound params: ValFunc for 0-capture targets; for captured closures
	// that are forwarded to another call, synthesize a local MakeClosure at
	// nf.Blocks[0] so the worklist specializes the next hop too.
	type pendingClosure struct {
		origParamID ValueID
		target      *FunctionIR
		capIDs      []ValueID
		typ         types.Type
		pos         token.Pos
	}
	var pendingClosures []pendingClosure
	boundByOrigParam := make(map[ValueID]int, len(bindings))
	for i := range orig.Params {
		b, bound := bindings[i]
		if !bound {
			continue
		}
		pID := orig.Params[i]
		boundByOrigParam[pID] = i
		pv := orig.Value(pID)
		if len(b.target.FreeVars) == 0 {
			fnValID := ValueID(len(nf.Values))
			nf.Values = append(nf.Values, &ValueIR{
				ID: fnValID, Kind: ValFunc, Name: b.closedTarget.Name, Type: pv.Type,
				Pos: pv.Pos, Function: nf, Callee: b.closedTarget,
			})
			valMap[pID] = fnValID
		} else {
			forwarded := false
			for _, u := range pv.Users {
				if u != nil && (u.Operation != IROpCall || u.Call == nil || u.Call.Value != pID) {
					forwarded = true
					break
				}
			}
			if forwarded {
				pendingClosures = append(pendingClosures, pendingClosure{
					origParamID: pID, target: b.target, capIDs: capParamIDs[i],
					typ: pv.Type, pos: pv.Pos,
				})
			}
		}
	}

	var entryPrefix []*InstructionIR
	for _, pc := range pendingClosures {
		fnValID := ValueID(len(nf.Values))
		nf.Values = append(nf.Values, &ValueIR{
			ID: fnValID, Kind: ValFunc, Name: pc.target.Name, Type: pc.target.Signature,
			Pos: pc.pos, Function: nf, Callee: pc.target,
		})
		args := make([]ValueID, 0, 1+len(pc.capIDs))
		args = append(args, fnValID)
		args = append(args, pc.capIDs...)
		cid := ValueID(len(nf.Values))
		ci := &InstructionIR{
			ID: cid, Args: args, Operation: IROpMakeClosure, Type: pc.typ, Position: pc.pos,
		}
		nf.Values = append(nf.Values, &ValueIR{
			ID: cid, Kind: ValInstr, Type: pc.typ, Pos: pc.pos, Function: nf, Def: ci,
		})
		valMap[pc.origParamID] = cid
		entryPrefix = append(entryPrefix, ci)
	}

	cloneFunctionBodyIR(m, orig, nf, valMap, func(oldInst *InstructionIR) (funcParamBindingIR, []ValueID, bool) {
		if oldInst == nil || oldInst.Operation != IROpCall || oldInst.Call == nil ||
			oldInst.Call.IsInvoke || oldInst.Call.StaticCallee != nil || oldInst.Call.StaticExt != nil ||
			oldInst.Call.Builtin != "" || oldInst.Call.Value == NoValue {
			return funcParamBindingIR{}, nil, false
		}
		// Trace through ChangeType to find if Call.Value is a bound param.
		cur := oldInst.Call.Value
		for range 8 {
			if idx, ok := boundByOrigParam[cur]; ok {
				return bindings[idx], capParamIDs[idx], true
			}
			v := orig.Value(cur)
			if v == nil || v.Def == nil || v.Def.Operation != IROpChangeType || len(v.Def.Args) != 1 {
				break
			}
			cur = v.Def.Args[0]
		}
		return funcParamBindingIR{}, nil, false
	}, entryPrefix, skipMemoryRefs)

	m.Functions = append(m.Functions, nf)
	return nf
}

func cloneFunctionBodyIR(
	m *ModuleIR,
	orig *FunctionIR,
	nf *FunctionIR,
	valMap []ValueID,
	matchBoundIndirect func(*InstructionIR) (funcParamBindingIR, []ValueID, bool),
	entryPrefix []*InstructionIR,
	skipMemoryRefs bool,
) {
	// Copy non-instruction, non-param, non-freevar values.
	for id := ValueID(1); int(id) < len(orig.Values); id++ {
		v := orig.Values[id]
		if v == nil || valMap[id] != NoValue || v.Kind == ValInstr || v.Kind == ValParam || v.Kind == ValFreeVar {
			continue
		}
		newID := ValueID(len(nf.Values))
		nf.Values = append(nf.Values, &ValueIR{
			ID: newID, Kind: v.Kind, Name: v.Name, Type: v.Type, Pos: v.Pos,
			Function: nf, Index: v.Index, Const: v.Const, Global: v.Global,
			Callee: v.Callee, ExtFunc: v.ExtFunc, Builtin: v.Builtin,
		})
		valMap[id] = newID
	}

	nf.Blocks = make([]*BlockIR, len(orig.Blocks))
	blockMap := make(map[*BlockIR]*BlockIR, len(orig.Blocks))
	for i, ob := range orig.Blocks {
		nb := &BlockIR{Function: nf, Index: i}
		nf.Blocks[i] = nb
		blockMap[ob] = nb
	}
	if orig.Recover != nil {
		nf.Recover = blockMap[orig.Recover]
	}
	if len(entryPrefix) > 0 && len(nf.Blocks) > 0 {
		for _, pi := range entryPrefix {
			pi.Block = nf.Blocks[0]
			nf.Blocks[0].Instructions = append(nf.Blocks[0].Instructions, pi)
		}
	}

	// Pass 1: create cloned instructions and allocate their ValueIDs.
	instMap := make(map[*InstructionIR]*InstructionIR, functionIRInsnCount(orig))
	for i, ob := range orig.Blocks {
		nb := nf.Blocks[i]
		for _, oi := range ob.Instructions {
			ci := &InstructionIR{
				Token: oi.Token, CommaOk: oi.CommaOk, FieldIdx: oi.FieldIdx,
				Heap: oi.Heap, ChanDir: oi.ChanDir, IsString: oi.IsString,
				Asserted: oi.Asserted, Operation: oi.Operation, Type: oi.Type,
				Position: oi.Position, Block: nb,
			}
			if oi.ID != NoValue {
				newID := ValueID(len(nf.Values))
				pos := oi.Position
				if ov := orig.Value(oi.ID); ov != nil && ov.Pos.IsValid() {
					pos = ov.Pos
				}
				nf.Values = append(nf.Values, &ValueIR{
					ID: newID, Kind: ValInstr, Type: oi.Type, Pos: pos, Function: nf, Def: ci,
				})
				ci.ID = newID
				valMap[oi.ID] = newID
			}
			instMap[oi] = ci
			nb.Instructions = append(nb.Instructions, ci)
		}
	}

	mapVal := func(id ValueID) ValueID {
		if id == NoValue || int(id) >= len(valMap) {
			return NoValue
		}
		return valMap[id]
	}

	// Pass 2: remap operands, phi edges, calls, targets, successors.
	rewrittenIndirect := make(map[*InstructionIR]bool)
	for i, ob := range orig.Blocks {
		nb := nf.Blocks[i]
		for _, oi := range ob.Instructions {
			ci := instMap[oi]
			if matchBoundIndirect != nil {
				if b, capIDs, ok := matchBoundIndirect(oi); ok {
					rewrittenIndirect[oi] = true
					newArgs := make([]ValueID, 0, len(oi.Call.Args)+len(capIDs))
					for _, a := range oi.Call.Args {
						newArgs = append(newArgs, mapVal(a))
					}
					newArgs = append(newArgs, capIDs...)
					cc := *oi.Call
					cc.Value = NoValue
					cc.StaticCallee = b.closedTarget
					cc.StaticTargets = []*FunctionIR{b.closedTarget}
					cc.StaticResolution = callResolution{kind: callResolveOrdinaryBody}
					cc.TargetResolutions = []callResolution{{kind: callResolveOrdinaryBody}}
					cc.Args = newArgs
					ci.Call = &cc
					syncCallArgsIR(ci)
					edge := &CallEdgeIR{
						Caller:     nf,
						Callee:     b.closedTarget,
						CallSite:   ci,
						Kind:       CallDirect,
						Arguments:  append([]ValueID(nil), newArgs...),
						TargetName: qualifiedFunctionIR(b.closedTarget),
						Position:   ci.Position,
					}
					nf.Calls = append(nf.Calls, edge)
					m.CallEdges = append(m.CallEdges, edge)
					continue
				}
			}
			if len(oi.Args) > 0 {
				ci.Args = make([]ValueID, len(oi.Args))
				for k, a := range oi.Args {
					ci.Args[k] = mapVal(a)
				}
			}
			if len(oi.PhiEdges) > 0 {
				ci.PhiEdges = make([]PhiEdgeIR, len(oi.PhiEdges))
				for k, e := range oi.PhiEdges {
					ci.PhiEdges[k] = PhiEdgeIR{Pred: blockMap[e.Pred], Value: mapVal(e.Value)}
				}
			}
			if oi.Call != nil {
				cc := *oi.Call
				cc.Value = mapVal(oi.Call.Value)
				if len(oi.Call.Args) > 0 {
					cc.Args = make([]ValueID, len(oi.Call.Args))
					for k, a := range oi.Call.Args {
						cc.Args[k] = mapVal(a)
					}
				}
				ci.Call = &cc
				syncCallArgsIR(ci)
			}
			if oi.Select != nil {
				sel := &SelectDataIR{
					Blocking: oi.Select.Blocking,
					States:   make([]SelectStateIR, len(oi.Select.States)),
				}
				for k, st := range oi.Select.States {
					st.Chan = mapVal(st.Chan)
					st.Send = mapVal(st.Send)
					sel.States[k] = st
				}
				ci.Select = sel
			}
			if len(oi.Targets) > 0 {
				ci.Targets = make([]*BlockIR, len(oi.Targets))
				for k, t := range oi.Targets {
					ci.Targets[k] = blockMap[t]
				}
			}
		}
		if len(ob.Successors) > 0 {
			nb.Successors = make([]*BlockIR, len(ob.Successors))
			for k, s := range ob.Successors {
				nb.Successors[k] = blockMap[s]
			}
		}
	}

	for _, oe := range orig.Calls {
		if oe == nil || rewrittenIndirect[oe.CallSite] {
			continue
		}
		cs, ok := instMap[oe.CallSite]
		if !ok {
			continue
		}
		ne := &CallEdgeIR{
			Caller:     nf,
			Callee:     oe.Callee,
			CallSite:   cs,
			Kind:       oe.Kind,
			External:   oe.External,
			TargetName: oe.TargetName,
			Position:   oe.Position,
		}
		if len(oe.Arguments) > 0 {
			ne.Arguments = make([]ValueID, len(oe.Arguments))
			for k, a := range oe.Arguments {
				ne.Arguments[k] = mapVal(a)
			}
		}
		if len(oe.Captures) > 0 {
			ne.Captures = make([]ValueID, len(oe.Captures))
			for k, c := range oe.Captures {
				ne.Captures[k] = mapVal(c)
			}
		}
		nf.Calls = append(nf.Calls, ne)
		m.CallEdges = append(m.CallEdges, ne)
	}

	rebuildCFGAndDomIR(nf)
	rebuildValueUsersIR(nf)
	if !skipMemoryRefs {
		populateIRMemoryRefs(m, nf)
	}
}

func cleanupDeadClosuresIR(fn *FunctionIR) {
	if fn == nil {
		return
	}
	for {
		removed := false
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			kept := blk.Instructions[:0]
			for _, inst := range blk.Instructions {
				if inst != nil && (inst.Operation == IROpMakeClosure || inst.Operation == IROpChangeType) && inst.ID != NoValue {
					if v := fn.Value(inst.ID); v != nil && len(v.Users) == 0 {
						if inst.Operation == IROpMakeClosure ||
							(v.Type != nil && func() bool { _, ok := types.Unalias(v.Type).Underlying().(*types.Signature); return ok }()) {
							v.Kind = ValConst
							v.Const = nil
							v.Def = nil
							v.Users = nil
							removed = true
							continue
						}
					}
				}
				kept = append(kept, inst)
			}
			blk.Instructions = kept
		}
		if !removed {
			break
		}
		rebuildValueUsersIR(fn)
	}
}

func pruneSpecializedOriginalsIR(m *ModuleIR, originals map[*FunctionIR]bool) {
	if m == nil || len(originals) == 0 {
		return
	}
	for {
		referenced := make(map[*FunctionIR]bool, len(m.Functions))
		referenced[m.Entry] = true
		for _, fn := range m.Functions {
			if fn == nil {
				continue
			}
			for _, edge := range fn.Calls {
				if edge != nil && edge.Callee != nil && edge.Callee != fn {
					referenced[edge.Callee] = true
				}
			}
			for _, v := range fn.Values {
				if v != nil && v.Kind == ValFunc && v.Callee != nil && v.Callee != fn && len(v.Users) > 0 {
					referenced[v.Callee] = true
				}
			}
			for _, blk := range fn.Blocks {
				if blk == nil {
					continue
				}
				for _, inst := range blk.Instructions {
					if inst == nil || inst.Call == nil {
						continue
					}
					if inst.Call.StaticCallee != nil && inst.Call.StaticCallee != fn {
						referenced[inst.Call.StaticCallee] = true
					}
					for _, tgt := range inst.Call.StaticTargets {
						if tgt != nil && tgt != fn {
							referenced[tgt] = true
						}
					}
				}
			}
		}
		removed := make(map[*FunctionIR]bool)
		kept := make([]*FunctionIR, 0, len(m.Functions))
		for _, fn := range m.Functions {
			if originals[fn] && !referenced[fn] {
				removed[fn] = true
				continue
			}
			kept = append(kept, fn)
		}
		if len(removed) == 0 {
			break
		}
		m.Functions = kept
		keptEdges := make([]*CallEdgeIR, 0, len(m.CallEdges))
		for _, edge := range m.CallEdges {
			if edge != nil && !removed[edge.Caller] && !removed[edge.Callee] {
				keptEdges = append(keptEdges, edge)
			}
		}
		m.CallEdges = keptEdges
	}
	for i, fn := range m.Functions {
		if fn != nil {
			fn.ID = i
		}
	}
}

// fuseFuncReturningProducersIR inlines non-recursive functions returning a
// *types.Signature (such as iter.Seq / iter.Seq2 producers) into their callers
// and rewrites direct calls through local MakeClosure values into direct static
// calls so range-over-func iterators fuse without closure allocation.
func fuseFuncReturningProducersIR(m *ModuleIR, skipMemoryRefs bool) int {
	if m == nil || len(m.Functions) == 0 {
		return 0
	}
	recursive := computeRecursiveFunctionsIR(m)
	closedClones := make(map[*FunctionIR]*FunctionIR)
	fused := 0

	// Pass 1: inline func-returning producer functions (e.g. strings.SplitSeq,
	// strings.splitSeq, slices.All, slices.Chunk) up to 4 hops deep.
	for range 4 {
		passChanged := 0
		for _, caller := range m.Functions {
			if caller == nil || len(caller.Blocks) == 0 {
				continue
			}
			for {
				var targetBlk *BlockIR
				targetIdx := -1
				var targetCallee *FunctionIR
				for _, blk := range caller.Blocks {
					if blk == nil {
						continue
					}
					for idx, inst := range blk.Instructions {
						if inst == nil || inst.Operation != IROpCall || inst.Call == nil ||
							inst.Call.IsInvoke || inst.Call.StaticCallee == nil {
							continue
						}
						callee := inst.Call.StaticCallee
						if callee == caller || callee == m.Entry || recursive[callee] ||
							len(callee.Blocks) == 0 || len(callee.FreeVars) != 0 || callee.Recover != nil ||
							!calleeReturnsFuncIR(callee) || len(inst.Call.Args) != len(callee.Params) {
							continue
						}
						if functionIRInsnCount(callee) > maxMandatoryNonABIInlineOps {
							continue
						}
						targetBlk, targetIdx, targetCallee = blk, idx, callee
						break
					}
					if targetBlk != nil {
						break
					}
				}
				if targetBlk == nil || targetCallee == nil {
					break
				}
				if !inlineCallSiteIR(m, caller, targetBlk, targetIdx, targetCallee) {
					break
				}
				if !skipMemoryRefs {
					populateIRMemoryRefs(m, caller)
				}
				passChanged++
				fused++
			}
		}
		if passChanged == 0 {
			break
		}
	}

	// Pass 2: rewrite indirect calls through local IROpMakeClosure values
	// (`seq(yield)` where `seq = MakeClosure(splitSeq$1, s, sep, sepSave)`)
	// into direct static calls `splitSeq$1$closed(yield, s, sep, sepSave)`.
	for _, fn := range m.Functions {
		if fn == nil || len(fn.Blocks) == 0 {
			continue
		}
		changed := false
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpCall || inst.Call == nil ||
					inst.Call.IsInvoke || inst.Call.StaticCallee != nil || inst.Call.StaticExt != nil ||
					inst.Call.Builtin != "" || inst.Call.Value == NoValue {
					continue
				}
				target, caps, ok := resolveLocalClosureCallTargetIR(fn, inst.Call.Value)
				if !ok || target == nil {
					continue
				}
				// Only rewrite closure calls that take a function parameter (e.g.
				// iter.Seq yield) or originate outside the entry package so ordinary
				// root-package direct closures keep their native CallClosure ABI.
				takesFuncParam := false
				for _, pID := range target.Params {
					if pv := target.Value(pID); pv != nil && pv.Type != nil {
						if _, isSig := types.Unalias(pv.Type).Underlying().(*types.Signature); isSig {
							takesFuncParam = true
							break
						}
					}
				}
				isRootTarget := m.Entry != nil && target.PkgPath == m.Entry.PkgPath
				if isRootTarget && !takesFuncParam {
					continue
				}
				closedTarget := target
				if len(target.FreeVars) > 0 {
					if cached, exists := closedClones[target]; exists {
						closedTarget = cached
					} else {
						closedTarget = cloneWithoutFreeVarsIR(m, target, skipMemoryRefs)
						closedClones[target] = closedTarget
					}
				}
				newArgs := make([]ValueID, 0, len(inst.Call.Args)+len(caps))
				newArgs = append(newArgs, inst.Call.Args...)
				newArgs = append(newArgs, caps...)
				inst.Call.Value = NoValue
				inst.Call.StaticCallee = closedTarget
				inst.Call.StaticTargets = []*FunctionIR{closedTarget}
				inst.Call.StaticResolution = callResolution{kind: callResolveOrdinaryBody}
				inst.Call.TargetResolutions = []callResolution{{kind: callResolveOrdinaryBody}}
				inst.Call.Args = newArgs
				syncCallArgsIR(inst)

				updatedEdge := false
				for _, edge := range fn.Calls {
					if edge != nil && edge.CallSite == inst {
						edge.Callee = closedTarget
						edge.External = false
						edge.Kind = CallDirect
						edge.TargetName = qualifiedFunctionIR(closedTarget)
						edge.Arguments = append([]ValueID(nil), newArgs...)
						edge.Captures = nil
						updatedEdge = true
					}
				}
				if !updatedEdge {
					edge := &CallEdgeIR{
						Caller:     fn,
						Callee:     closedTarget,
						CallSite:   inst,
						Kind:       CallDirect,
						Arguments:  append([]ValueID(nil), newArgs...),
						TargetName: qualifiedFunctionIR(closedTarget),
						Position:   inst.Position,
					}
					fn.Calls = append(fn.Calls, edge)
					m.CallEdges = append(m.CallEdges, edge)
				}
				changed = true
				fused++
			}
		}
		if changed {
			rebuildValueUsersIR(fn)
			cleanupDeadClosuresIR(fn)
			if !skipMemoryRefs {
				for _, blk := range fn.Blocks {
					for _, inst := range blk.Instructions {
						if inst != nil {
							inst.Reads = nil
							inst.Writes = nil
						}
					}
				}
				populateIRMemoryRefs(m, fn)
			}
		}
	}
	return fused
}

func resolveLocalClosureCallTargetIR(fn *FunctionIR, id ValueID) (*FunctionIR, []ValueID, bool) {
	seen := make(map[ValueID]bool)
	for id != NoValue && !seen[id] {
		seen[id] = true
		v := fn.Value(id)
		if v == nil {
			return nil, nil, false
		}
		if v.Kind == ValFunc && v.Callee != nil && len(v.Callee.Blocks) > 0 && len(v.Callee.FreeVars) == 0 {
			return v.Callee, nil, true
		}
		if v.Kind != ValInstr || v.Def == nil {
			return nil, nil, false
		}
		switch v.Def.Operation {
		case IROpChangeType:
			if len(v.Def.Args) != 1 {
				return nil, nil, false
			}
			id = v.Def.Args[0]
		case IROpMakeClosure:
			if len(v.Def.Args) == 0 {
				return nil, nil, false
			}
			fv := fn.Value(v.Def.Args[0])
			if fv == nil || fv.Kind != ValFunc || fv.Callee == nil || len(fv.Callee.Blocks) == 0 {
				return nil, nil, false
			}
			caps := v.Def.Args[1:]
			if len(caps) != len(fv.Callee.FreeVars) {
				return nil, nil, false
			}
			return fv.Callee, append([]ValueID(nil), caps...), true
		default:
			return nil, nil, false
		}
	}
	return nil, nil, false
}

// fuseRangeYieldCallsIR monomorphizes direct calls passing a synthetic
// `range-over-func yield` closure (during post-BuildModuleIR inlining) so that
// `!yield(v)` inside push iterators becomes a direct static call to the yield
// body and can be inlined in-place into the caller.
func fuseRangeYieldCallsIR(m *ModuleIR, entrySet map[*FunctionIR]bool, skipMemoryRefs bool) int {
	if m == nil || len(m.Functions) == 0 {
		return 0
	}
	fused := fuseFuncReturningProducersIR(m, skipMemoryRefs)
	recursive := computeRecursiveFunctionsIR(m)
	closedClones := make(map[*FunctionIR]*FunctionIR)
	specCache := make(map[string]*FunctionIR)
	specializedOriginals := make(map[*FunctionIR]bool)

	for _, caller := range append([]*FunctionIR(nil), m.Functions...) {
		if caller == nil || len(caller.Blocks) == 0 {
			continue
		}
		callerChanged := false
		for _, blk := range caller.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpCall || inst.Call == nil ||
					inst.Call.IsInvoke || inst.Call.StaticCallee == nil {
					continue
				}
				callee := inst.Call.StaticCallee
				if callee == nil || len(callee.Blocks) == 0 || len(callee.FreeVars) != 0 ||
					callee.Recover != nil || len(inst.Call.Args) != len(callee.Params) ||
					recursive[callee] || entrySet[callee] {
					continue
				}
				// Preserve native FunctionParameterIR BTF callbacks and loop
				// validation for ordinary root-package range-over-func iterators
				// unless they came from a fused func-returning producer ($closed).
				if m.Entry != nil && callee.PkgPath == m.Entry.PkgPath && !strings.Contains(callee.Name, "$closed") {
					continue
				}
				var bindings map[int]funcParamBindingIR
				for i, pID := range callee.Params {
					pv := callee.Value(pID)
					if pv == nil || pv.Type == nil {
						continue
					}
					if _, isSig := types.Unalias(pv.Type).Underlying().(*types.Signature); !isSig {
						continue
					}
					if !funcParamCanSpecializeIR(callee, pID) {
						continue
					}
					target, caps, ok := resolveRangeYieldClosureArgIR(caller, inst.Call.Args[i])
					if !ok || target == nil {
						continue
					}
					closedTarget := target
					if len(target.FreeVars) > 0 {
						if cached, exists := closedClones[target]; exists {
							closedTarget = cached
						} else {
							closedTarget = cloneWithoutFreeVarsIR(m, target, skipMemoryRefs)
							closedClones[target] = closedTarget
							specializedOriginals[target] = true
						}
					}
					if bindings == nil {
						bindings = make(map[int]funcParamBindingIR)
					}
					bindings[i] = funcParamBindingIR{
						target:       target,
						closedTarget: closedTarget,
						captures:     caps,
					}
				}
				if len(bindings) == 0 {
					continue
				}
				var keyBuf strings.Builder
				fmt.Fprintf(&keyBuf, "%p:", callee)
				for i := range callee.Params {
					if b, ok := bindings[i]; ok {
						fmt.Fprintf(&keyBuf, "%d=%p(%d);", i, b.closedTarget, len(b.captures))
					}
				}
				key := keyBuf.String()
				specFn, exists := specCache[key]
				if !exists {
					specFn = specializeCalleeFuncParamsIR(m, callee, bindings, skipMemoryRefs)
					specCache[key] = specFn
					specializedOriginals[callee] = true
				}
				newArgs := make([]ValueID, 0, len(inst.Call.Args))
				for i, a := range inst.Call.Args {
					if _, bound := bindings[i]; !bound {
						newArgs = append(newArgs, a)
					}
				}
				for i := range callee.Params {
					if b, bound := bindings[i]; bound {
						newArgs = append(newArgs, b.captures...)
					}
				}
				inst.Call.Value = NoValue
				inst.Call.StaticCallee = specFn
				inst.Call.StaticTargets = []*FunctionIR{specFn}
				inst.Call.StaticResolution = callResolution{kind: callResolveOrdinaryBody}
				inst.Call.TargetResolutions = []callResolution{{kind: callResolveOrdinaryBody}}
				inst.Call.Args = newArgs
				syncCallArgsIR(inst)
				for _, edge := range caller.Calls {
					if edge != nil && edge.CallSite == inst {
						edge.Callee = specFn
						edge.External = false
						edge.Kind = CallDirect
						edge.TargetName = qualifiedFunctionIR(specFn)
						edge.Arguments = append([]ValueID(nil), newArgs...)
						edge.Captures = nil
					}
				}
				callerChanged = true
				fused++
			}
		}
		if callerChanged {
			rebuildValueUsersIR(caller)
			cleanupDeadClosuresIR(caller)
		}
	}
	if len(specializedOriginals) > 0 {
		pruneSpecializedOriginalsIR(m, specializedOriginals)
	}
	return fused
}

func resolveRangeYieldClosureArgIR(fn *FunctionIR, id ValueID) (*FunctionIR, []ValueID, bool) {
	seen := make(map[ValueID]bool)
	for id != NoValue && !seen[id] {
		seen[id] = true
		v := fn.Value(id)
		if v == nil || v.Kind != ValInstr || v.Def == nil {
			return nil, nil, false
		}
		switch v.Def.Operation {
		case IROpChangeType:
			if len(v.Def.Args) != 1 {
				return nil, nil, false
			}
			id = v.Def.Args[0]
		case IROpMakeClosure:
			if len(v.Def.Args) == 0 || !isNonEscapingClosureIR(fn, v, make(map[ValueID]bool)) {
				return nil, nil, false
			}
			fv := fn.Value(v.Def.Args[0])
			if fv == nil || fv.Kind != ValFunc || fv.Callee == nil || len(fv.Callee.Blocks) == 0 ||
				fv.Callee.Synthetic != "range-over-func yield" {
				return nil, nil, false
			}
			caps := v.Def.Args[1:]
			if len(caps) != len(fv.Callee.FreeVars) {
				return nil, nil, false
			}
			return fv.Callee, append([]ValueID(nil), caps...), true
		default:
			return nil, nil, false
		}
	}
	return nil, nil, false
}

// promoteSingleFrameAllocsIR scalarizes single-frame non-escaping scalar
// IROpAlloc slots (including previously heap-flagged range-over-func jump-state
// and return-slot allocs after yield inlining) into SSA values and IROpPhis.
func promoteSingleFrameAllocsIR(fn *FunctionIR) int {
	if fn == nil || len(fn.Blocks) == 0 {
		return 0
	}
	dt := buildDomTree(fn)
	if len(dt.rpo) == 0 {
		return 0
	}
	type candidate struct {
		alloc    *InstructionIR
		elemType types.Type
		zeroID   ValueID
		stores   []int
	}
	var cands []candidate
	for _, blk := range fn.Blocks {
		if blk == nil {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil || inst.Operation != IROpAlloc || inst.ID == NoValue {
				continue
			}
			val := fn.Value(inst.ID)
			if val == nil || val.Type == nil || len(val.Users) == 0 {
				continue
			}
			ptr, ok := types.Unalias(val.Type).Underlying().(*types.Pointer)
			if !ok {
				continue
			}
			elem := ptr.Elem()
			isInt := isInteger(elem)
			isB := isBool(elem)
			if !isInt && !isB {
				continue
			}
			eligible := true
			storeBlocks := make(map[int]bool)
			for _, u := range val.Users {
				if u == nil || u.Block == nil {
					eligible = false
					break
				}
				bIdx, ok := dt.blockIdx[u.Block]
				if !ok || dt.rpoPos[bIdx] < 0 {
					eligible = false
					break
				}
				switch u.Operation {
				case IROpStore:
					if len(u.Args) != 2 || u.Args[0] != inst.ID || u.Args[1] == inst.ID {
						eligible = false
					} else {
						storeBlocks[bIdx] = true
					}
				case IROpUnOp:
					if u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != inst.ID || u.ID == NoValue {
						eligible = false
					} else if uv := fn.Value(u.ID); uv == nil || !types.Identical(types.Unalias(uv.Type), types.Unalias(elem)) {
						eligible = false
					}
				default:
					eligible = false
				}
				if !eligible {
					break
				}
			}
			if !eligible {
				continue
			}
			var zeroConst constant.Value
			if isB {
				zeroConst = constant.MakeBool(false)
			} else {
				zeroConst = constant.MakeInt64(0)
			}
			zeroID := fn.NewConst(zeroConst, elem)
			sb := make([]int, 0, len(storeBlocks))
			for bIdx := range storeBlocks {
				sb = append(sb, bIdx)
			}
			cands = append(cands, candidate{
				alloc:    inst,
				elemType: elem,
				zeroID:   zeroID,
				stores:   sb,
			})
		}
	}
	if len(cands) == 0 {
		return 0
	}
	changed := 0
	for _, cand := range cands {
		allocID := cand.alloc.ID
		hasPhi := make(map[int]*InstructionIR)
		inWork := make(map[int]bool)
		work := append([]int(nil), cand.stores...)
		for _, b := range work {
			inWork[b] = true
		}
		for len(work) > 0 {
			b := work[len(work)-1]
			work = work[:len(work)-1]
			for _, f := range dt.df[b] {
				if hasPhi[f] != nil {
					continue
				}
				fBlk := fn.Blocks[f]
				phiID := ValueID(len(fn.Values))
				edges := make([]PhiEdgeIR, len(fBlk.Predecessors))
				args := make([]ValueID, len(fBlk.Predecessors))
				for i, p := range fBlk.Predecessors {
					edges[i] = PhiEdgeIR{Pred: p, Value: cand.zeroID}
					args[i] = cand.zeroID
				}
				phi := &InstructionIR{
					ID:        phiID,
					Args:      args,
					Operation: IROpPhi,
					Type:      cand.elemType,
					Block:     fBlk,
					PhiEdges:  edges,
				}
				fn.Values = append(fn.Values, &ValueIR{
					ID:       phiID,
					Kind:     ValInstr,
					Type:     cand.elemType,
					Function: fn,
					Def:      phi,
				})
				fBlk.Instructions = append([]*InstructionIR{phi}, fBlk.Instructions...)
				hasPhi[f] = phi
				if !inWork[f] {
					inWork[f] = true
					work = append(work, f)
				}
			}
		}

		valStack := []ValueID{cand.zeroID}
		removed := make(map[*InstructionIR]bool)
		var rename func(bIdx int)
		rename = func(bIdx int) {
			depth := len(valStack)
			blk := fn.Blocks[bIdx]
			if phi := hasPhi[bIdx]; phi != nil {
				valStack = append(valStack, phi.ID)
			}
			for _, inst := range blk.Instructions {
				if inst == cand.alloc {
					removed[inst] = true
					continue
				}
				if inst.Operation == IROpStore && len(inst.Args) == 2 && inst.Args[0] == allocID {
					valStack = append(valStack, inst.Args[1])
					removed[inst] = true
					continue
				}
				if inst.Operation == IROpUnOp && inst.Token == token.MUL && len(inst.Args) == 1 && inst.Args[0] == allocID {
					replaceValueUsesIR(fn, inst.ID, valStack[len(valStack)-1])
					removed[inst] = true
				}
			}
			curVal := valStack[len(valStack)-1]
			for _, succ := range blk.Successors {
				sIdx, ok := dt.blockIdx[succ]
				if !ok {
					continue
				}
				if phi := hasPhi[sIdx]; phi != nil {
					for i := range phi.PhiEdges {
						if phi.PhiEdges[i].Pred == blk {
							phi.PhiEdges[i].Value = curVal
							phi.Args[i] = curVal
						}
					}
				}
			}
			for _, child := range dt.children[bIdx] {
				rename(child)
			}
			valStack = valStack[:depth]
		}
		rename(dt.rpo[0])

		for _, blk := range fn.Blocks {
			kept := blk.Instructions[:0]
			for _, inst := range blk.Instructions {
				if removed[inst] {
					if inst.ID != NoValue {
						if v := fn.Value(inst.ID); v != nil {
							v.Kind = ValConst
							v.Const = nil
							v.Def = nil
							v.Users = nil
						}
					}
					changed++
					continue
				}
				kept = append(kept, inst)
			}
			blk.Instructions = kept
		}
	}
	if changed > 0 {
		rebuildValueUsersIR(fn)
	}
	return changed
}

// elideSingleAssignAggregateCopiesIR eliminates duplicate aggregate stack
// temporaries produced by inlining aggregate-returning helpers (such as Go
// 1.27's 256-byte `asciiSet [256]bool` returned from `makeASCIISet`):
//
//	src := Alloc(*T); ...; v := *src; dst := Alloc(*T); *dst = v
//
// When src dominates dst, src is never mutated after v := *src, and dst is
// written only by `*dst = v` (never read before it), dst is replaced by src.
func elideSingleAssignAggregateCopiesIR(fn *FunctionIR) int {
	if fn == nil || len(fn.Blocks) == 0 {
		return 0
	}
	changed := 0
	for _, blk := range fn.Blocks {
		if blk == nil {
			continue
		}
		for _, store := range blk.Instructions {
			if store == nil || store.Operation != IROpStore || len(store.Args) != 2 {
				continue
			}
			dstVal := fn.Value(store.Args[0])
			loadVal := fn.Value(store.Args[1])
			if dstVal == nil || dstVal.Def == nil || dstVal.Def.Operation != IROpAlloc ||
				loadVal == nil || loadVal.Def == nil || loadVal.Def.Operation != IROpUnOp ||
				loadVal.Def.Token != token.MUL || len(loadVal.Def.Args) != 1 || len(loadVal.Users) != 1 {
				continue
			}
			srcVal := fn.Value(loadVal.Def.Args[0])
			if srcVal == nil || srcVal.Def == nil || srcVal.Def.Operation != IROpAlloc || srcVal.ID == dstVal.ID {
				continue
			}
			if !types.Identical(types.Unalias(srcVal.Type), types.Unalias(dstVal.Type)) {
				continue
			}
			ptr, ok := types.Unalias(srcVal.Type).Underlying().(*types.Pointer)
			if !ok {
				continue
			}
			switch types.Unalias(ptr.Elem()).Underlying().(type) {
			case *types.Array, *types.Struct:
			default:
				continue
			}
			dstAlloc := dstVal.Def
			srcAlloc := srcVal.Def
			loadInst := loadVal.Def
			if srcAlloc.Block == nil || dstAlloc.Block == nil || !srcAlloc.Block.Dominates(dstAlloc.Block) {
				continue
			}
			// Verify dstAlloc is written only by `store` and every other use of
			// dstAlloc is a read dominated by `store.Block` (or after `store` in the same block).
			dstSafe := true
			for _, u := range dstVal.Users {
				if u == store {
					continue
				}
				if u == nil || u.Block == nil {
					dstSafe = false
					break
				}
				if u.Operation == IROpMakeClosure || u.Operation == IROpCall {
					dstSafe = false
					break
				}
				if u.Operation == IROpStore && len(u.Args) >= 1 && u.Args[0] == dstVal.ID {
					dstSafe = false
					break
				}
				if u.Block == store.Block {
					if instructionIndexInBlockIR(store.Block, u) < instructionIndexInBlockIR(store.Block, store) {
						dstSafe = false
						break
					}
				} else if !store.Block.Dominates(u.Block) {
					dstSafe = false
					break
				}
			}
			if !dstSafe {
				continue
			}
			// Verify srcAlloc is not used after `loadInst` (i.e. all other uses
			// of srcAlloc are in blocks dominated by srcAlloc and strictly before
			// `loadInst` / not dominated by `loadInst.Block`).
			srcSafe := true
			for _, u := range srcVal.Users {
				if u == loadInst {
					continue
				}
				if u == nil || u.Block == nil {
					srcSafe = false
					break
				}
				if u.Block == loadInst.Block {
					if instructionIndexInBlockIR(loadInst.Block, u) > instructionIndexInBlockIR(loadInst.Block, loadInst) {
						srcSafe = false
						break
					}
				} else if loadInst.Block.Dominates(u.Block) {
					srcSafe = false
					break
				}
			}
			if !srcSafe {
				continue
			}

			replaceValueUsesIR(fn, dstVal.ID, srcVal.ID)
			removed := map[*InstructionIR]bool{dstAlloc: true, loadInst: true, store: true}
			for _, b := range fn.Blocks {
				if b == nil {
					continue
				}
				kept := b.Instructions[:0]
				for _, bi := range b.Instructions {
					if removed[bi] {
						if bi.ID != NoValue {
							if v := fn.Value(bi.ID); v != nil {
								v.Kind = ValConst
								v.Const = nil
								v.Def = nil
								v.Users = nil
							}
						}
						continue
					}
					kept = append(kept, bi)
				}
				b.Instructions = kept
			}
			rebuildValueUsersIR(fn)
			changed++
			break
		}
	}
	return changed
}

func instructionIndexInBlockIR(blk *BlockIR, target *InstructionIR) int {
	for i, inst := range blk.Instructions {
		if inst == target {
			return i
		}
	}
	return -1
}

// isLocalAllocStructTypeIR reports whether typ is a fixed-size type eligible
// for non-escaping local IROpAlloc (scalars, pointers, fixed arrays, strings,
// slices, unique.Handle[T], [0]T, and closed-world tagged any/error fields).
func isLocalAllocStructTypeIR(typ types.Type) bool {
	return isLocalAllocStructTypeSeenIR(typ, make(map[types.Type]bool))
}

func isLocalAllocStructTypeSeenIR(typ types.Type, seen map[types.Type]bool) bool {
	if typ == nil {
		return false
	}
	typ = types.Unalias(typ)
	if seen[typ] {
		return true
	}
	seen[typ] = true
	defer delete(seen, typ)
	if isMemoryType(typ) || isStringType(typ) || isErrorType(typ) {
		return true
	}
	switch u := typ.Underlying().(type) {
	case *types.Slice:
		return isLocalAllocStructTypeSeenIR(u.Elem(), seen)
	case *types.Pointer:
		return isLocalAllocStructTypeSeenIR(u.Elem(), seen)
	case *types.Array:
		if u.Len() == 0 {
			return true
		}
		return isLocalAllocStructTypeSeenIR(u.Elem(), seen)
	case *types.Interface:
		return u.NumMethods() == 0
	case *types.Struct:
		for i := range u.NumFields() {
			if !isLocalAllocStructTypeSeenIR(u.Field(i).Type(), seen) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

// buildClosedWorldTypeTableIR assigns deterministic 1-based compile-time type
// IDs to every concrete type boxed into an interface (any/error) across module.
func buildClosedWorldTypeTableIR(module *ModuleIR) {
	if module == nil {
		return
	}
	ids := make(map[string]uint64)
	var list []types.Type
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpMakeInterface || len(inst.Args) != 1 {
					continue
				}
				src := fn.Value(inst.Args[0])
				if src == nil || src.Type == nil {
					continue
				}
				t := types.Unalias(src.Type)
				key := types.TypeString(t, nil)
				if _, exists := ids[key]; !exists {
					list = append(list, t)
					ids[key] = uint64(len(list))
				}
			}
		}
	}
	module.ClosedWorldTypeIDs = ids
	module.ClosedWorldTypes = list
}

// closedWorldTypeIDIR returns the deterministic compile-time type ID for typ.
func closedWorldTypeIDIR(module *ModuleIR, typ types.Type) (uint64, bool) {
	if module == nil || typ == nil || len(module.ClosedWorldTypeIDs) == 0 {
		return 0, false
	}
	id, ok := module.ClosedWorldTypeIDs[types.TypeString(types.Unalias(typ), nil)]
	return id, ok
}

// closedWorldInterfaceImplementersIR returns all concrete types in the module's
// closed world that implement iface.
func closedWorldInterfaceImplementersIR(module *ModuleIR, iface *types.Interface) []types.Type {
	if module == nil || iface == nil || len(module.ClosedWorldTypes) == 0 {
		return nil
	}
	var impls []types.Type
	for _, t := range module.ClosedWorldTypes {
		if types.Implements(t, iface) {
			impls = append(impls, t)
		}
	}
	return impls
}

// foldClosedWorldInterfaceOpsIR folds closed-world comma-ok TypeAsserts whose
// asserted interface has zero reachable implementers (e.g. `Unwrap() error`,
// `Unwrap() []error`, `As(any) bool`) or whose operand is a direct MakeInterface.
func foldClosedWorldInterfaceOpsIR(module *ModuleIR) int {
	if module == nil {
		return 0
	}
	buildClosedWorldTypeTableIR(module)
	total := 0
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		changed := false
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			removed := make(map[*InstructionIR]bool)
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpTypeAssert || !inst.CommaOk || len(inst.Args) != 1 || inst.ID == NoValue || inst.Asserted == nil {
					continue
				}
				asserted := types.Unalias(inst.Asserted)
				foldKnown := false
				matched := false
				var matchedVal ValueID

				src := fn.Value(inst.Args[0])
				isRootFn := module.Entry != nil && fn.PkgPath == module.Entry.PkgPath
				if src != nil && src.Def != nil && src.Def.Operation == IROpMakeInterface && len(src.Def.Args) == 1 {
					if !isRootFn || isErrorType(src.Type) || isErrorType(asserted) {
						cv := fn.Value(src.Def.Args[0])
						if cv != nil && cv.Type != nil {
							foldKnown = true
							if types.Identical(types.Unalias(cv.Type), asserted) || types.AssignableTo(cv.Type, asserted) {
								matched = true
								matchedVal = cv.ID
							}
						}
					}
				} else if iface, isIface := asserted.Underlying().(*types.Interface); isIface && iface.NumMethods() > 0 {
					if !isRootFn || isErrorType(src.Type) {
						if len(closedWorldInterfaceImplementersIR(module, iface)) == 0 {
							foldKnown = true
							matched = false
						}
					}
				}
				if !foldKnown {
					continue
				}
				tv := fn.Value(inst.ID)
				if tv == nil {
					continue
				}
				allExtracts := true
				for _, u := range tv.Users {
					if u == nil || u.Operation != IROpExtract || (u.FieldIdx != 0 && u.FieldIdx != 1) {
						allExtracts = false
						break
					}
				}
				if !allExtracts {
					continue
				}
				for _, u := range append([]*InstructionIR(nil), tv.Users...) {
					if u.FieldIdx == 1 {
						cID := fn.NewConst(constant.MakeBool(matched), u.Type)
						replaceValueUsesIR(fn, u.ID, cID)
					} else {
						if matched && matchedVal != NoValue {
							replaceValueUsesIR(fn, u.ID, matchedVal)
						} else {
							cID := fn.NewConst(nil, u.Type)
							replaceValueUsesIR(fn, u.ID, cID)
						}
					}
					removed[u] = true
				}
				removed[inst] = true
				changed = true
				total++
			}
			if len(removed) > 0 {
				for _, b := range fn.Blocks {
					if b == nil {
						continue
					}
					kept := b.Instructions[:0]
					for _, bi := range b.Instructions {
						if removed[bi] {
							if bi.ID != NoValue {
								if v := fn.Value(bi.ID); v != nil {
									v.Kind = ValConst
									v.Const = nil
									v.Def = nil
									v.Users = nil
								}
							}
							continue
						}
						kept = append(kept, bi)
					}
					b.Instructions = kept
				}
			}
		}
		if changed {
			rebuildValueUsersIR(fn)
		}
	}
	return total
}

func reflectKindForGoTypeIR(typ types.Type) int64 {
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Basic:
		switch u.Kind() {
		case types.Bool:
			return 1
		case types.Int:
			return 2
		case types.Int8:
			return 3
		case types.Int16:
			return 4
		case types.Int32:
			return 5
		case types.Int64:
			return 6
		case types.Uint:
			return 7
		case types.Uint8:
			return 8
		case types.Uint16:
			return 9
		case types.Uint32:
			return 10
		case types.Uint64:
			return 11
		case types.Uintptr:
			return 12
		case types.Float32:
			return 13
		case types.Float64:
			return 14
		case types.Complex64:
			return 15
		case types.Complex128:
			return 16
		case types.String:
			return 24
		case types.UnsafePointer:
			return 26
		}
	case *types.Array:
		return 17
	case *types.Chan:
		return 18
	case *types.Signature:
		return 19
	case *types.Interface:
		return 20
	case *types.Map:
		return 21
	case *types.Pointer:
		return 22
	case *types.Slice:
		return 23
	case *types.Struct:
		return 25
	}
	return 0
}

// foldReflectTypeForIR folds non-escaping reflect.TypeFor[T]() metadata queries
// (.Size, .Align, .FieldAlign, .Bits, .Kind, .Name, .PkgPath, .NumField,
// .Comparable) directly to IROpConst via go/types.
func foldReflectTypeForIR(module *ModuleIR, sizes types.Sizes) int {
	if module == nil || sizes == nil {
		return 0
	}
	total := 0
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		removed := make(map[*InstructionIR]bool)
		for _, blk := range fn.Blocks {
			if blk == nil {
				continue
			}
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpCall || inst.Call == nil || inst.Call.IsInvoke || inst.ID == NoValue {
					continue
				}
				var typeArg types.Type
				if sc := inst.Call.StaticCallee; sc != nil && sc.PkgPath == "reflect" &&
					(sc.Name == "TypeFor" || strings.HasPrefix(sc.Name, "TypeFor[")) {
					if len(sc.TypeArgs) == 1 {
						typeArg = sc.TypeArgs[0]
					} else if len(inst.Call.TypeArgs) == 1 {
						typeArg = inst.Call.TypeArgs[0]
					}
				} else if se := inst.Call.StaticExt; se != nil && se.PkgPath == "reflect" &&
					(se.Name == "TypeFor" || strings.HasPrefix(se.Name, "TypeFor[")) {
					if len(se.TypeArgs) == 1 {
						typeArg = se.TypeArgs[0]
					} else if len(inst.Call.TypeArgs) == 1 {
						typeArg = inst.Call.TypeArgs[0]
					}
				}
				if typeArg == nil {
					continue
				}
				tv := fn.Value(inst.ID)
				if tv == nil {
					continue
				}
				type foldedUse struct {
					user *InstructionIR
					val  constant.Value
				}
				var uses []foldedUse
				canFoldAll := true
				for _, u := range tv.Users {
					if u == nil || u.Operation != IROpCall || u.Call == nil || !u.Call.IsInvoke ||
						u.Call.Method == nil || len(u.Call.Args) != 0 || u.ID == NoValue {
						canFoldAll = false
						break
					}
					var cval constant.Value
					switch u.Call.Method.Name() {
					case "Size":
						cval = constant.MakeInt64(sizes.Sizeof(typeArg))
					case "Align", "FieldAlign":
						cval = constant.MakeInt64(sizes.Alignof(typeArg))
					case "Bits":
						basic, ok := types.Unalias(typeArg).Underlying().(*types.Basic)
						if !ok {
							canFoldAll = false
						} else {
							cval = constant.MakeInt64(sizes.Sizeof(basic) * 8)
						}
					case "Kind":
						cval = constant.MakeInt64(reflectKindForGoTypeIR(typeArg))
					case "Name":
						name := ""
						switch t := types.Unalias(typeArg).(type) {
						case *types.Named:
							if t.Obj() != nil {
								name = t.Obj().Name()
							}
						case *types.Basic:
							name = t.Name()
						}
						cval = constant.MakeString(name)
					case "PkgPath":
						pkgPath := ""
						if named, ok := types.Unalias(typeArg).(*types.Named); ok && named.Obj() != nil && named.Obj().Pkg() != nil {
							pkgPath = named.Obj().Pkg().Path()
						}
						cval = constant.MakeString(pkgPath)
					case "NumField":
						st, ok := types.Unalias(typeArg).Underlying().(*types.Struct)
						if !ok {
							canFoldAll = false
						} else {
							cval = constant.MakeInt64(int64(st.NumFields()))
						}
					case "Comparable":
						cval = constant.MakeBool(types.Comparable(typeArg))
					default:
						canFoldAll = false
					}
					if !canFoldAll {
						break
					}
					uses = append(uses, foldedUse{user: u, val: cval})
				}
				if !canFoldAll {
					continue
				}
				for _, fu := range uses {
					cID := fn.NewConst(fu.val, fu.user.Type)
					replaceValueUsesIR(fn, fu.user.ID, cID)
					removed[fu.user] = true
				}
				removed[inst] = true
				total++
			}
		}
		if len(removed) > 0 {
			for _, blk := range fn.Blocks {
				if blk == nil {
					continue
				}
				kept := blk.Instructions[:0]
				for _, inst := range blk.Instructions {
					if removed[inst] {
						if inst.ID != NoValue {
							if v := fn.Value(inst.ID); v != nil {
								v.Kind = ValConst
								v.Const = nil
								v.Def = nil
								v.Users = nil
							}
						}
						continue
					}
					kept = append(kept, inst)
				}
				blk.Instructions = kept
			}
			removeCallEdgesForSitesIR(module, fn, removed)
			rebuildValueUsersIR(fn)
		}
	}
	return total
}

func removeCallEdgesForSitesIR(module *ModuleIR, fn *FunctionIR, sites map[*InstructionIR]bool) {
	if module == nil || fn == nil || len(sites) == 0 {
		return
	}
	removedEdges := make(map[*CallEdgeIR]bool)
	keptFn := fn.Calls[:0]
	for _, edge := range fn.Calls {
		if edge != nil && sites[edge.CallSite] {
			removedEdges[edge] = true
			continue
		}
		keptFn = append(keptFn, edge)
	}
	fn.Calls = keptFn
	if len(removedEdges) > 0 {
		keptMod := module.CallEdges[:0]
		for _, edge := range module.CallEdges {
			if removedEdges[edge] {
				continue
			}
			keptMod = append(keptMod, edge)
		}
		module.CallEdges = keptMod
	}
}

// isKnownFalseBoolGlobalIR reports whether global is an immutable boolean
// global statically known to be false in eBPF (such as crypto/internal/fips140.Enabled
// or internal/runtime/sys.DITSupported).
func isKnownFalseBoolGlobalIR(g *GlobalIR, globalData *globalLayout) bool {
	if g == nil || g.Object == nil {
		return false
	}
	if !isBool(g.Object.Type()) {
		return false
	}
	if pkg := g.Object.Pkg(); pkg != nil {
		if pkg.Path() == "crypto/internal/fips140" && g.Object.Name() == "Enabled" {
			return true
		}
		if pkg.Path() == "internal/runtime/sys" && g.Object.Name() == "DITSupported" {
			return true
		}
	}
	if globalData != nil && globalData.locations != nil {
		if addr, ok := globalData.locations[g]; ok && addr.section == ".rodata" && addr.size == 1 && addr.offset >= 0 {
			for _, sec := range globalData.sections {
				if sec.Name == ".rodata" && addr.offset < int64(len(sec.Data)) && sec.Data[addr.offset] == 0 {
					return true
				}
			}
		}
	}
	return false
}

// pruneDeadBranchesIR constant-folds boolean guards and immutable false globals
// (such as fips140.Enabled and sys.DITSupported), rewrites constant IROpIf
// terminators to IROpJump, and drops unreachable blocks (and their dead panics
// and call edges) before semantic validation.
func pruneDeadBranchesIR(module *ModuleIR, entrySet map[*FunctionIR]bool, globalData *globalLayout) int {
	if module == nil {
		return 0
	}
	totalPruned := 0
	for _, fn := range module.Functions {
		if fn == nil || len(fn.Blocks) == 0 {
			continue
		}
		fnChanged := false
		for range 4 {
			folded := false
			// Fold constant boolean ops and immutable false bool global loads.
			for _, blk := range fn.Blocks {
				if blk == nil {
					continue
				}
				removed := make(map[*InstructionIR]bool)
				for _, inst := range blk.Instructions {
					if inst == nil || inst.ID == NoValue {
						continue
					}
					switch inst.Operation {
					case IROpUnOp:
						if len(inst.Args) != 1 {
							continue
						}
						op := fn.Value(inst.Args[0])
						if op == nil {
							continue
						}
						if inst.Token == token.NOT && op.IsConst() && op.Const != nil && op.Const.Kind() == constant.Bool {
							cID := fn.NewConst(constant.MakeBool(!constant.BoolVal(op.Const)), inst.Type)
							replaceValueUsesIR(fn, inst.ID, cID)
							removed[inst] = true
							folded = true
						} else if inst.Token == token.MUL && op.Kind == ValGlobal && isKnownFalseBoolGlobalIR(op.Global, globalData) {
							cID := fn.NewConst(constant.MakeBool(false), inst.Type)
							replaceValueUsesIR(fn, inst.ID, cID)
							removed[inst] = true
							folded = true
						}
					case IROpBinOp:
						if len(inst.Args) != 2 || !isBool(inst.Type) {
							continue
						}
						lhs, rhs := fn.Value(inst.Args[0]), fn.Value(inst.Args[1])
						if lhs != nil && rhs != nil && lhs.IsConst() && rhs.IsConst() && lhs.Const != nil && rhs.Const != nil {
							if lhs.Const.Kind() == rhs.Const.Kind() {
								var res bool
								ok := true
								switch inst.Token {
								case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
									res = constant.Compare(lhs.Const, inst.Token, rhs.Const)
								default:
									ok = false
								}
								if ok {
									cID := fn.NewConst(constant.MakeBool(res), inst.Type)
									replaceValueUsesIR(fn, inst.ID, cID)
									removed[inst] = true
									folded = true
								}
							}
						}
					}
				}
				if len(removed) > 0 {
					kept := blk.Instructions[:0]
					for _, inst := range blk.Instructions {
						if removed[inst] {
							if inst.ID != NoValue {
								if v := fn.Value(inst.ID); v != nil {
									v.Kind = ValConst
									v.Const = nil
									v.Def = nil
									v.Users = nil
								}
							}
							continue
						}
						kept = append(kept, inst)
					}
					blk.Instructions = kept
				}
			}

			// Rewrite constant IROpIf terminators to IROpJump.
			rewroteBranch := false
			for _, blk := range fn.Blocks {
				if blk == nil || len(blk.Instructions) == 0 {
					continue
				}
				term := blk.Instructions[len(blk.Instructions)-1]
				if term == nil || term.Operation != IROpIf || len(term.Args) != 1 || len(term.Targets) != 2 {
					continue
				}
				cond := fn.Value(term.Args[0])
				if cond == nil || !cond.IsConst() || cond.Const == nil || cond.Const.Kind() != constant.Bool {
					continue
				}
				taken := term.Targets[1]
				if constant.BoolVal(cond.Const) {
					taken = term.Targets[0]
				}
				term.Operation = IROpJump
				term.Args = nil
				term.Targets = []*BlockIR{taken}
				blk.Successors = []*BlockIR{taken}
				rewroteBranch = true
				folded = true
			}

			if rewroteBranch {
				// BFS reachable blocks from fn.Blocks[0].
				reach := make(map[*BlockIR]bool, len(fn.Blocks))
				queue := []*BlockIR{fn.Blocks[0]}
				reach[fn.Blocks[0]] = true
				for len(queue) > 0 {
					cur := queue[0]
					queue = queue[1:]
					for _, s := range cur.Successors {
						if s != nil && !reach[s] {
							reach[s] = true
							queue = append(queue, s)
						}
					}
				}
				if len(reach) < len(fn.Blocks) {
					deadSites := make(map[*InstructionIR]bool)
					keptBlocks := make([]*BlockIR, 0, len(reach))
					for _, blk := range fn.Blocks {
						if reach[blk] {
							keptBlocks = append(keptBlocks, blk)
							continue
						}
						totalPruned++
						for _, inst := range blk.Instructions {
							if inst == nil {
								continue
							}
							if isCallOperationIR(inst.Operation) {
								deadSites[inst] = true
							}
							if inst.ID != NoValue {
								if v := fn.Value(inst.ID); v != nil {
									v.Kind = ValConst
									v.Const = nil
									v.Def = nil
									v.Users = nil
								}
							}
						}
					}
					fn.Blocks = keptBlocks
					removeCallEdgesForSitesIR(module, fn, deadSites)
					// Trim phi edges from pruned predecessors.
					for _, blk := range fn.Blocks {
						for _, inst := range blk.Instructions {
							if inst == nil || inst.Operation != IROpPhi || len(inst.PhiEdges) == 0 {
								continue
							}
							keptEdges := inst.PhiEdges[:0]
							keptArgs := inst.Args[:0]
							for _, e := range inst.PhiEdges {
								if reach[e.Pred] {
									keptEdges = append(keptEdges, e)
									keptArgs = append(keptArgs, e.Value)
								}
							}
							inst.PhiEdges = keptEdges
							inst.Args = keptArgs
						}
					}
					rebuildCFGAndDomIR(fn)
				}
			}

			if folded {
				fnChanged = true
				rebuildValueUsersIR(fn)
			} else {
				break
			}
		}
		if fnChanged {
			rebuildCFGAndDomIR(fn)
			rebuildValueUsersIR(fn)
		}
	}
	if totalPruned > 0 {
		pruneUnreachableFunctionsIR(module, entrySet)
	}
	return totalPruned
}

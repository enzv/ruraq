// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import "go/token"

// ValueID identifies a value within one function. NoValue represents an
// absent value, such as an omitted slice bound or a void instruction result.
type ValueID uint32

// NoValue is the sentinel ValueID representing an absent value.
const NoValue ValueID = 0

// ValueKind classifies the origin of a function-local MIR value.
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

// Op identifies the SSA operation family consumed by compiler passes.
type Op uint8

const (
	OpUnknown Op = iota
	OpAlloc
	OpPhi
	OpCall
	OpGo
	OpDefer
	OpRunDefers
	OpStore
	OpUnOp
	OpBinOp
	OpConvert
	OpChangeType
	OpField
	OpFieldAddr
	OpIndex
	OpIndexAddr
	OpSlice
	OpMakeSlice
	OpMakeMap
	OpMakeChan
	OpMakeClosure
	OpSend
	OpSelect
	OpLookup
	OpMapUpdate
	OpRange
	OpNext
	OpIf
	OpJump
	OpReturn
	OpPanic
	OpExtract
	OpChangeInterface
	OpMakeInterface
	OpTypeAssert
	OpTypeSwitch
	OpMultiConvert
	OpSliceToArrayPointer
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

// CallResolutionKind classifies how a static call target is handled during
// discovery, analysis, and lowering.
type CallResolutionKind uint8

const (
	CallResolveOrdinaryBody CallResolutionKind = iota
	CallResolveMandatoryBoundary
	CallResolveNecessarySpecialization
	CallResolveUnavailableExternal
)

// ExactCallContract identifies a compiler-recognized external call boundary.
type ExactCallContract uint8

const (
	// ExactContractNone denotes an ordinary Go call compiled from its reachable SSA body.
	ExactContractNone ExactCallContract = iota
	// ExactContractCompilerIntrinsic binds ruraq.dev kernel helpers, kfuncs, maps, and context methods.
	ExactContractCompilerIntrinsic
	// ExactContractSemanticOp binds sync/atomic, sync.Mutex, and time.AfterFunc concurrency/memory boundaries.
	ExactContractSemanticOp
	// ExactContractMathRandV2 binds math/rand/v2 to bpf_get_prandom_u32 (kernel PRNG boundary).
	ExactContractMathRandV2
	// ExactContractTimeStdlib binds time.Now and monotonic clock ops to bpf_ktime_get_ns (kernel clock boundary).
	ExactContractTimeStdlib
	// ExactContractTaskIdentity binds os.Getpid/Getuid/Getgid and unix.Gettid to bpf_get_current_pid_tgid/uid_gid.
	ExactContractTaskIdentity
	// ExactContractSlog binds log/slog to BPF ringbuf/trace observability output.
	ExactContractSlog
	// ExactContractContextBackground binds context.Background as the static sentinel for slog.LogAttrs.
	ExactContractContextBackground
	// ExactContractUnsafe binds unsafe pointer/slice/string compiler primitives.
	ExactContractUnsafe
	// ExactContractMathFloatBits binds math.Float32bits/Float64bits unsafe bit-reinterpretation leaves.
	ExactContractMathFloatBits
	// ExactContractBoolToUint8 binds Go 1.27's compiler-intrinsicifying crypto/internal/constanttime.boolToUint8.
	ExactContractBoolToUint8
	// ExactContractFIPSIndicator binds Go 1.27's linkname FIPS service-indicator hooks.
	ExactContractFIPSIndicator
	// ExactContractWriteString binds io.WriteString for *ruraq.KernelSocket (bpf_ksock_send leaf).
	ExactContractWriteString
	// ExactContractByteAlgLeaf binds bodyless Go assembly leaves in internal/bytealg.
	ExactContractByteAlgLeaf
	// ExactContractErrorsIs binds errors.Is whose Go 1.27 body invokes internal/reflectlite reflection.
	ExactContractErrorsIs
	// ExactContractFNV binds hash/fnv constructors whose Go 1.27 bodies heap-allocate escaping hash.Hash interfaces.
	ExactContractFNV
	// ExactContractNetip binds net/netip value-type constructors/methods backed by unique.Handle and ruraq ABI types.
	ExactContractNetip
	// ExactContractRuntimeCallers binds runtime.Callers to bpf_get_stack.
	ExactContractRuntimeCallers
	// ExactContractNetUDPAddr binds net.UDPAddrFromAddrPort for net.DialUDP lowering.
	ExactContractNetUDPAddr
	// ExactContractPtraceRegsPC binds (*unix.PtraceRegs).PC to CO-RE pt_regs IP read.
	ExactContractPtraceRegsPC
)

// CallResolution records the classification and exact contract for a call target.
type CallResolution struct {
	Kind     CallResolutionKind
	Contract ExactCallContract
	Reason   string
}

// VisitsBody reports whether the compiler should traverse and lower the callee's Go body.
func (r CallResolution) VisitsBody() bool {
	return r.Kind == CallResolveOrdinaryBody
}

// IsNonRetainingContract reports whether the call contract does not retain
// pointer arguments past the call.
func (r CallResolution) IsNonRetainingContract() bool {
	switch r.Contract {
	case ExactContractMathRandV2,
		ExactContractTimeStdlib,
		ExactContractTaskIdentity,
		ExactContractSlog,
		ExactContractContextBackground,
		ExactContractMathFloatBits,
		ExactContractBoolToUint8,
		ExactContractFIPSIndicator,
		ExactContractByteAlgLeaf,
		ExactContractErrorsIs,
		ExactContractFNV,
		ExactContractNetip,
		ExactContractRuntimeCallers,
		ExactContractNetUDPAddr,
		ExactContractPtraceRegsPC:
		return true
	default:
		return false
	}
}

// ProofKind names the property established by a compiler proof pass.
type ProofKind uint8

const (
	ProofStaticCallTarget ProofKind = iota + 1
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

// ProofWitness retains the source site and reason for an established fact.
type ProofWitness struct {
	Kind            ProofKind
	Function        string
	Position        token.Pos
	Subject         string
	Reason          string
	OriginID        ValueID
	AccessMode      MemoryAccessMode
	MemoryAccess    MemoryAccess
	HasMemoryAccess bool
	Target          string
}

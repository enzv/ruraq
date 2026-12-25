// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"encoding/json"
	"go/types"
	"slices"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

const (
	bpfResLockKfunc       = "bpf_res_spin_lock_irqsave"
	bpfResUnlockKfunc     = "bpf_res_spin_unlock_irqrestore"
	bpfWQInitKfunc        = "bpf_wq_init"
	bpfWQSetCallbackKfunc = "bpf_wq_set_callback"
	bpfWQSetCallbackImpl  = "bpf_wq_set_callback_impl"
	bpfWQStartKfunc       = "bpf_wq_start"

	// BPFIterNumNewKfunc is the Linux >= 6.4 kfunc initializing a stack-allocated
	// open-coded numeric iterator.
	BPFIterNumNewKfunc = "bpf_iter_num_new"
	// BPFIterNumNextKfunc is the Linux >= 6.4 kfunc advancing a numeric iterator.
	BPFIterNumNextKfunc = "bpf_iter_num_next"
	// BPFIterNumDestroyKfunc is the Linux >= 6.4 kfunc releasing a numeric iterator.
	BPFIterNumDestroyKfunc = "bpf_iter_num_destroy"
	// BPFIterNumStructName is the kernel BTF struct name for a numeric iterator slot.
	BPFIterNumStructName = "bpf_iter_num"
)

// KfuncFlag records reviewed Linux BPF kfunc flags that BTF prototypes alone
// do not encode.
type KfuncFlag uint32

const (
	KfAcquire KfuncFlag = 1 << iota
	KfRelease
	KfRetNull
	KfSleepable
	KfRCU
)

// KfuncOwnershipEffect classifies how a kernel operation affects reference
// ownership.
type KfuncOwnershipEffect uint8

const (
	KfuncOwnershipNone KfuncOwnershipEffect = iota
	KfuncOwnershipAcquire
	KfuncOwnershipBorrow
	KfuncOwnershipRelease
	KfuncOwnershipInitSlot
	KfuncOwnershipReleaseSlot
)

// KfuncExecutionPolicy captures target execution constraints for a kernel
// operation.
type KfuncExecutionPolicy struct {
	AllowedKinds     []ebpf.ProgramType
	AllowedHooks     []string
	RequireSleepable bool
	ForbiddenHooks   []string
	ForbidInRCU      bool
}

// KernelCallKind distinguishes stable helper IDs from BTF-resolved kfunc
// symbols.
type KernelCallKind uint8

const (
	KernelCallHelper KernelCallKind = iota
	KernelCallKfunc
)

// ResourceOwnership describes how a kernel call acquires, borrows, or releases
// a kernel-managed resource.
type ResourceOwnership uint8

const (
	OwnershipNone ResourceOwnership = iota
	OwnershipAcquire
	OwnershipRelease
	OwnershipTrustedArg
)

// KernelCallFlag records behavioral constraints and side effects of a kernel call.
type KernelCallFlag uint16

const (
	CallSleepable KernelCallFlag = 1 << iota
	CallRCU
	CallDestructive
	CallNullableReturn
	CallInvalidatesPacket
	CallArenaArg
)

// MemoryEffects summarizes high-level memory side effects of a kernel call.
type MemoryEffects struct {
	WritePacket bool
}

// KernelResourceContract describes a canonical kernel-managed or local-object
// resource class shared by recognition, ownership, BTF emission, and lowering.
type KernelResourceContract struct {
	GoTypeName           string
	BTFStructName        string
	KernelManaged        bool
	StackOnly            bool
	KptrSupported        bool
	AcquireKfunc         string
	ReleaseKfunc         string
	RequiresRCUOnKptrAcq bool
	OpaqueNonAllocatable bool
	ABIVariant           string
}

// KernelOperationContract is the compiler-owned semantic catalog entry for an
// external kfunc symbol.
type KernelOperationContract struct {
	Symbol            string
	Resource          string
	Flags             KfuncFlag
	Ownership         KfuncOwnershipEffect
	MemoryEffect      string
	Execution         KfuncExecutionPolicy
	RequiresGPL       bool
	RequiresKernelBTF bool
	ParamCount        int
	ReturnsPointer    bool
	ReturnsVoid       bool
	ABIVariant        string
}

// KernelCallSpec is the shared descriptor for one BPF helper or kfunc.
type KernelCallSpec struct {
	GoReceiver string             `json:"goReceiver,omitempty"`
	GoName     string             `json:"goName"`
	Kind       KernelCallKind     `json:"kind"`
	Helper     asm.BuiltinFunc    `json:"helper,omitempty"`
	BTFSymbol  string             `json:"btfSymbol,omitempty"`
	Ownership  ResourceOwnership  `json:"ownership"`
	Resource   string             `json:"resource,omitempty"`
	ReleaseBy  string             `json:"releaseBy,omitempty"`
	Flags      KernelCallFlag     `json:"flags,omitempty"`
	Effects    MemoryEffects      `json:"-"`
	Programs   []ebpf.ProgramType `json:"programs,omitempty"`
	ResultKind types.BasicKind    `json:"resultKind,omitempty"`

	Operation KernelOperationContract `json:"-"`
}

// MarshalJSON encodes the declarative registry fields with readable enum
// names. Lowering-only implementation details are deliberately omitted.
func (spec KernelCallSpec) MarshalJSON() ([]byte, error) {
	kind := "helper"
	if spec.Kind == KernelCallKfunc {
		kind = "kfunc"
	}
	ownership := "none"
	switch spec.Ownership {
	case OwnershipAcquire:
		ownership = "acquire"
	case OwnershipRelease:
		ownership = "release"
	case OwnershipTrustedArg:
		ownership = "trusted-argument"
	}
	var flags []string
	for _, flag := range []struct {
		bit  KernelCallFlag
		name string
	}{
		{CallSleepable, "sleepable"},
		{CallRCU, "rcu"},
		{CallDestructive, "destructive"},
		{CallNullableReturn, "nullable-return"},
		{CallInvalidatesPacket, "invalidates-packet"},
		{CallArenaArg, "arena-argument"},
	} {
		if spec.Flags&flag.bit != 0 {
			flags = append(flags, flag.name)
		}
	}
	programs := make([]string, 0, len(spec.Programs))
	for _, program := range spec.Programs {
		programs = append(programs, program.String())
	}
	var helper string
	if spec.Kind == KernelCallHelper {
		helper = spec.Helper.String()
	}
	return json.Marshal(map[string]any{
		"goReceiver": spec.GoReceiver,
		"goName":     spec.GoName,
		"kind":       kind,
		"helper":     helper,
		"btfSymbol":  spec.BTFSymbol,
		"ownership":  ownership,
		"resource":   spec.Resource,
		"releaseBy":  spec.ReleaseBy,
		"flags":      flags,
		"programs":   programs,
	})
}

var kernelResourceCatalog = map[string]KernelResourceContract{
	"Task": {
		GoTypeName:           "Task",
		BTFStructName:        "task_struct",
		KernelManaged:        true,
		KptrSupported:        true,
		AcquireKfunc:         "bpf_task_acquire",
		ReleaseKfunc:         "bpf_task_release",
		RequiresRCUOnKptrAcq: false,
		OpaqueNonAllocatable: false,
		ABIVariant:           "linux-task-v1",
	},
	"KernelSocket": {
		GoTypeName:           "KernelSocket",
		BTFStructName:        "bpf_ksock",
		KernelManaged:        true,
		KptrSupported:        true,
		AcquireKfunc:         "bpf_ksock_acquire",
		ReleaseKfunc:         "bpf_ksock_release",
		RequiresRCUOnKptrAcq: true,
		OpaqueNonAllocatable: true,
		ABIVariant:           "linux-7.3-ksock-v1",
	},
	"fileDynptr": {
		GoTypeName:           "fileDynptr",
		BTFStructName:        "bpf_dynptr",
		KernelManaged:        true,
		StackOnly:            true,
		KptrSupported:        false,
		ReleaseKfunc:         "bpf_dynptr_file_discard",
		OpaqueNonAllocatable: true,
		ABIVariant:           "linux-7.3-file-dynptr-v1",
	},
	"iterNum": {
		GoTypeName:           "iterNum",
		BTFStructName:        BPFIterNumStructName,
		KernelManaged:        true,
		StackOnly:            true,
		KptrSupported:        false,
		ReleaseKfunc:         BPFIterNumDestroyKfunc,
		OpaqueNonAllocatable: true,
		ABIVariant:           "linux-6.4-iter-num-v1",
	},
}

func kernelCallFromOperation(operation KernelOperationContract) KernelCallSpec {
	spec := KernelCallSpec{
		GoName:    operation.Symbol,
		Kind:      KernelCallKfunc,
		BTFSymbol: operation.Symbol,
		Resource:  operation.Resource,
		Operation: operation,
	}
	switch operation.Ownership {
	case KfuncOwnershipAcquire:
		spec.Ownership = OwnershipAcquire
	case KfuncOwnershipRelease, KfuncOwnershipReleaseSlot:
		spec.Ownership = OwnershipRelease
	case KfuncOwnershipBorrow, KfuncOwnershipInitSlot:
		spec.Ownership = OwnershipTrustedArg
	}
	if operation.Flags&KfSleepable != 0 {
		spec.Flags |= CallSleepable
	}
	if operation.Flags&KfRCU != 0 {
		spec.Flags |= CallRCU
	}
	if operation.Flags&KfRetNull != 0 {
		spec.Flags |= CallNullableReturn
	}
	if operation.Ownership == KfuncOwnershipRelease || operation.Ownership == KfuncOwnershipReleaseSlot {
		spec.Flags |= CallDestructive
	}
	if spec.Ownership == OwnershipAcquire {
		resource, ok := kernelResourceCatalog[operation.Resource]
		if !ok {
			return spec
		}
		spec.ReleaseBy = resource.ReleaseKfunc
	}
	spec.Programs = slices.Clone(operation.Execution.AllowedKinds)
	return spec
}

func kernelHelperCall(helper asm.BuiltinFunc, name string) KernelCallSpec {
	return KernelCallSpec{GoName: name, Kind: KernelCallHelper, Helper: helper}
}

func kernelHelperCallWithEffects(helper asm.BuiltinFunc, receiver, name string, flags KernelCallFlag, effects MemoryEffects) KernelCallSpec {
	return KernelCallSpec{
		GoReceiver: receiver,
		GoName:     name,
		Kind:       KernelCallHelper,
		Helper:     helper,
		Flags:      flags,
		Effects:    effects,
	}
}

func kernelKfuncCall(symbol, resource string, ownership ResourceOwnership, releaseBy string, flags KernelCallFlag) KernelCallSpec {
	return KernelCallSpec{
		GoName:    symbol,
		Kind:      KernelCallKfunc,
		BTFSymbol: symbol,
		Ownership: ownership,
		Resource:  resource,
		ReleaseBy: releaseBy,
		Flags:     flags,
	}
}

var kernelCallTable = [...]KernelCallSpec{
	kernelCallFromOperation(KernelOperationContract{
		Symbol:            "bpf_task_acquire",
		Resource:          "Task",
		Flags:             KfAcquire | KfRetNull | KfRCU,
		Ownership:         KfuncOwnershipAcquire,
		MemoryEffect:      "read_trusted_ref",
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        1,
		ReturnsPointer:    true,
		ABIVariant:        "linux-task-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:            "bpf_task_release",
		Resource:          "Task",
		Flags:             KfRelease,
		Ownership:         KfuncOwnershipRelease,
		MemoryEffect:      "consume_owned_ref",
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        1,
		ReturnsVoid:       true,
		ABIVariant:        "linux-task-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:            "bpf_rcu_read_lock",
		MemoryEffect:      "enter_rcu_read",
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        0,
		ReturnsVoid:       true,
		ABIVariant:        "linux-rcu-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:            "bpf_rcu_read_unlock",
		MemoryEffect:      "exit_rcu_read",
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        0,
		ReturnsVoid:       true,
		ABIVariant:        "linux-rcu-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:       "bpf_ksock_create",
		Resource:     "KernelSocket",
		Flags:        KfAcquire | KfRetNull | KfSleepable,
		Ownership:    KfuncOwnershipAcquire,
		MemoryEffect: "read_opts_write_errno",
		Execution: KfuncExecutionPolicy{
			AllowedKinds:     []ebpf.ProgramType{ebpf.Syscall},
			RequireSleepable: true,
			ForbiddenHooks:   []string{"socket_sendmsg"},
			ForbidInRCU:      true,
		},
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        3,
		ReturnsPointer:    true,
		ABIVariant:        "linux-7.3-ksock-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:       "bpf_ksock_connect",
		Resource:     "KernelSocket",
		Flags:        KfSleepable,
		Ownership:    KfuncOwnershipBorrow,
		MemoryEffect: "read_addr_union",
		Execution: KfuncExecutionPolicy{
			AllowedKinds:     []ebpf.ProgramType{ebpf.Syscall},
			RequireSleepable: true,
			ForbiddenHooks:   []string{"socket_sendmsg"},
			ForbidInRCU:      true,
		},
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        3,
		ABIVariant:        "linux-7.3-ksock-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:       "bpf_ksock_acquire",
		Resource:     "KernelSocket",
		Flags:        KfAcquire | KfRetNull | KfRCU,
		Ownership:    KfuncOwnershipAcquire,
		MemoryEffect: "read_protected_ref",
		Execution: KfuncExecutionPolicy{
			AllowedKinds:   []ebpf.ProgramType{ebpf.Syscall, ebpf.LSM},
			ForbiddenHooks: []string{"socket_sendmsg"},
		},
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        1,
		ReturnsPointer:    true,
		ABIVariant:        "linux-7.3-ksock-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:       "bpf_ksock_send",
		Resource:     "KernelSocket",
		Flags:        KfSleepable,
		Ownership:    KfuncOwnershipBorrow,
		MemoryEffect: "read_payload_buffer",
		Execution: KfuncExecutionPolicy{
			AllowedKinds:     []ebpf.ProgramType{ebpf.Syscall, ebpf.LSM},
			RequireSleepable: true,
			ForbiddenHooks:   []string{"socket_sendmsg"},
			ForbidInRCU:      true,
		},
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        3,
		ABIVariant:        "linux-7.3-ksock-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:       "bpf_ksock_release",
		Resource:     "KernelSocket",
		Flags:        KfRelease,
		Ownership:    KfuncOwnershipRelease,
		MemoryEffect: "consume_owned_ref",
		Execution: KfuncExecutionPolicy{
			AllowedKinds:   []ebpf.ProgramType{ebpf.Syscall, ebpf.LSM},
			ForbiddenHooks: []string{"socket_sendmsg"},
		},
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        1,
		ReturnsVoid:       true,
		ABIVariant:        "linux-7.3-ksock-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:       "bpf_dynptr_from_file",
		Resource:     "fileDynptr",
		Flags:        KfSleepable,
		Ownership:    KfuncOwnershipInitSlot,
		MemoryEffect: "init_file_dynptr_slot",
		Execution: KfuncExecutionPolicy{
			AllowedKinds:     []ebpf.ProgramType{ebpf.LSM},
			AllowedHooks:     []string{"bprm_check_security"},
			RequireSleepable: true,
			ForbidInRCU:      true,
		},
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        3,
		ABIVariant:        "linux-7.3-file-dynptr-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:       "bpf_dynptr_file_discard",
		Resource:     "fileDynptr",
		Flags:        KfRelease,
		Ownership:    KfuncOwnershipReleaseSlot,
		MemoryEffect: "consume_file_dynptr_slot",
		Execution: KfuncExecutionPolicy{
			AllowedKinds:     []ebpf.ProgramType{ebpf.LSM},
			AllowedHooks:     []string{"bprm_check_security"},
			RequireSleepable: true,
			ForbidInRCU:      true,
		},
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        1,
		ABIVariant:        "linux-7.3-file-dynptr-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:            BPFIterNumNewKfunc,
		Resource:          "iterNum",
		Ownership:         KfuncOwnershipInitSlot,
		MemoryEffect:      "init_iter_num_slot",
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        3,
		ABIVariant:        "linux-6.4-iter-num-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:            BPFIterNumNextKfunc,
		Resource:          "iterNum",
		Flags:             KfRetNull,
		Ownership:         KfuncOwnershipBorrow,
		MemoryEffect:      "advance_iter_num_slot",
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        1,
		ReturnsPointer:    true,
		ABIVariant:        "linux-6.4-iter-num-v1",
	}),
	kernelCallFromOperation(KernelOperationContract{
		Symbol:            BPFIterNumDestroyKfunc,
		Resource:          "iterNum",
		Flags:             KfRelease,
		Ownership:         KfuncOwnershipReleaseSlot,
		MemoryEffect:      "consume_iter_num_slot",
		RequiresGPL:       true,
		RequiresKernelBTF: true,
		ParamCount:        1,
		ReturnsVoid:       true,
		ABIVariant:        "linux-6.4-iter-num-v1",
	}),
	kernelHelperCall(asm.FnTracePrintk, "FnTracePrintk"),
	kernelHelperCall(asm.FnGetCurrentPidTgid, "FnGetCurrentPidTgid"),
	kernelHelperCall(asm.FnKtimeGetNs, "FnKtimeGetNs"),
	{GoName: "CurrentCPU", Kind: KernelCallHelper, Helper: asm.FnGetSmpProcessorId, ResultKind: types.Uint32},
	kernelHelperCall(asm.FnGetCurrentUidGid, "FnGetCurrentUidGid"),
	kernelHelperCall(asm.FnGetCurrentComm, "FnGetCurrentComm"),
	kernelHelperCall(asm.FnGetPrandomU32, "FnGetPrandomU32"),
	kernelHelperCall(asm.FnProbeReadKernel, "FnProbeReadKernel"),
	kernelHelperCall(asm.FnProbeReadUser, "FnProbeReadUser"),
	kernelHelperCall(asm.FnGetStackid, "FnGetStackid"),
	kernelHelperCall(asm.FnGetCurrentTaskBtf, "FnGetCurrentTaskBtf"),
	kernelHelperCall(asm.FnTaskPtRegs, "FnTaskPtRegs"),
	kernelHelperCall(asm.FnTaskStorageGet, "FnTaskStorageGet"),
	kernelHelperCall(asm.FnTaskStorageDelete, "FnTaskStorageDelete"),
	kernelHelperCall(asm.FnMapLookupElem, "FnMapLookupElem"),
	kernelHelperCall(asm.FnMapUpdateElem, "FnMapUpdateElem"),
	kernelHelperCall(asm.FnMapDeleteElem, "FnMapDeleteElem"),
	kernelHelperCall(asm.FnMapPushElem, "FnMapPushElem"),
	kernelHelperCall(asm.FnMapPopElem, "FnMapPopElem"),
	kernelHelperCall(asm.FnMapPeekElem, "FnMapPeekElem"),
	kernelHelperCall(asm.FnSpinLock, "FnSpinLock"),
	kernelHelperCall(asm.FnSpinUnlock, "FnSpinUnlock"),
	kernelHelperCall(asm.FnTimerInit, "FnTimerInit"),
	kernelHelperCall(asm.FnTimerSetCallback, "FnTimerSetCallback"),
	kernelHelperCall(asm.FnTimerStart, "FnTimerStart"),
	kernelHelperCall(asm.FnRingbufOutput, "FnRingbufOutput"),
	kernelHelperCall(asm.FnRingbufReserve, "FnRingbufReserve"),
	kernelHelperCall(asm.FnRingbufSubmit, "FnRingbufSubmit"),
	kernelHelperCall(asm.FnRingbufDiscard, "FnRingbufDiscard"),
	kernelHelperCall(asm.FnPerfEventOutput, "FnPerfEventOutput"),
	kernelHelperCall(asm.FnTailCall, "FnTailCall"),
	kernelHelperCall(asm.FnRedirect, "FnRedirect"),
	kernelHelperCall(asm.FnGetStack, "FnGetStack"),
	kernelHelperCall(asm.FnRedirectMap, "FnRedirectMap"),
	kernelHelperCall(asm.FnSkRedirectMap, "FnSkRedirectMap"),
	kernelHelperCall(asm.FnSkRedirectHash, "FnSkRedirectHash"),
	kernelHelperCall(asm.FnMsgRedirectMap, "FnMsgRedirectMap"),
	kernelHelperCall(asm.FnMsgRedirectHash, "FnMsgRedirectHash"),
	kernelHelperCallWithEffects(asm.FnXdpAdjustHead, "XDP", "AdjustHead", CallInvalidatesPacket, MemoryEffects{WritePacket: true}),
	kernelHelperCall(asm.FnXdpGetBuffLen, "FnXdpGetBuffLen"),
	kernelHelperCallWithEffects(asm.FnXdpAdjustTail, "XDP", "AdjustTail", CallInvalidatesPacket, MemoryEffects{WritePacket: true}),
	kernelHelperCall(asm.FnKptrXchg, "FnKptrXchg"),
	kernelHelperCall(asm.FnDynptrRead, "FnDynptrRead"),
	kernelKfuncCall("bpf_obj_new_impl", "object", OwnershipAcquire, "bpf_obj_drop_impl", CallNullableReturn),
	kernelKfuncCall("bpf_obj_drop_impl", "object", OwnershipRelease, "", CallDestructive),
	kernelKfuncCall("bpf_arena_alloc_pages", "arena_allocation", OwnershipAcquire, "bpf_arena_free_pages", CallNullableReturn|CallArenaArg),
	kernelKfuncCall("bpf_arena_free_pages", "arena_allocation", OwnershipRelease, "", CallDestructive|CallArenaArg),
	kernelKfuncCall(bpfResLockKfunc, "resource_spin_lock", OwnershipAcquire, bpfResUnlockKfunc, 0),
	kernelKfuncCall(bpfResUnlockKfunc, "resource_spin_lock", OwnershipRelease, "", CallDestructive),
	kernelKfuncCall(bpfWQInitKfunc, "workqueue", OwnershipNone, "", 0),
	kernelKfuncCall(bpfWQSetCallbackKfunc, "workqueue", OwnershipNone, "", 0),
	kernelKfuncCall(bpfWQSetCallbackImpl, "workqueue", OwnershipNone, "", 0),
	kernelKfuncCall(bpfWQStartKfunc, "workqueue", OwnershipNone, "", CallSleepable),
	kernelKfuncCall("bpf_dynptr_from_xdp", "xdp_dynptr", OwnershipNone, "", 0),
	kernelKfuncCall("bpf_dynptr_from_skb", "skb_dynptr", OwnershipNone, "", 0),
}

// KernelCallSpecs returns the compiler's helper and kfunc registry. The
// returned slice is a copy independent of the internal table.
func KernelCallSpecs() []KernelCallSpec {
	return slices.Clone(kernelCallTable[:])
}

// LookupKernelCallByHelper looks up a BPF helper descriptor by its builtin ID.
func LookupKernelCallByHelper(helper asm.BuiltinFunc) (KernelCallSpec, bool) {
	for _, call := range kernelCallTable {
		if call.Kind == KernelCallHelper && call.Helper == helper {
			return call, true
		}
	}
	return KernelCallSpec{}, false
}

// LookupKernelCallByName looks up a helper or kfunc descriptor by Go name or
// BTF symbol name.
func LookupKernelCallByName(name string) (KernelCallSpec, bool) {
	if name == "" {
		return KernelCallSpec{}, false
	}
	for _, call := range kernelCallTable {
		if call.GoName == name || (call.BTFSymbol != "" && call.BTFSymbol == name) {
			return call, true
		}
	}
	return KernelCallSpec{}, false
}

// LookupKernelCallByGoName looks up a helper or kfunc descriptor by Go receiver
// and method/function name.
func LookupKernelCallByGoName(receiver, name string) (KernelCallSpec, bool) {
	for _, call := range kernelCallTable {
		if call.GoReceiver == receiver && call.GoName == name {
			return call, true
		}
	}
	return KernelCallSpec{}, false
}

// LookupKernelCallByBTF looks up a kfunc descriptor by its BTF symbol name.
func LookupKernelCallByBTF(symbol string) (KernelCallSpec, bool) {
	for _, call := range kernelCallTable {
		if call.Kind == KernelCallKfunc && call.BTFSymbol == symbol {
			return call, true
		}
	}
	return KernelCallSpec{}, false
}

// LookupKernelResourceContract returns the resource contract for goTypeName.
func LookupKernelResourceContract(goTypeName string) (KernelResourceContract, bool) {
	contract, ok := kernelResourceCatalog[goTypeName]
	return contract, ok
}

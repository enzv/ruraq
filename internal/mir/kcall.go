// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"encoding/json"
	"go/types"
	"slices"
	st "strings"

	eb "github.com/cilium/ebpf"
	ba "github.com/cilium/ebpf/asm"
)

const (
	BPFIterNumNewKfunc     = "bpf_iter_num_new"
	BPFIterNumNextKfunc    = "bpf_iter_num_next"
	BPFIterNumDestroyKfunc = "bpf_iter_num_destroy"
	BPFIterNumStructName   = "bpf_iter_num"
)

type (
	OpCategory           uint8
	OpFlags              uint16
	LifecycleKind        uint8
	ResourceKind         uint8
	ArgKind              uint8
	RetKind              uint8
	KfuncFlag            uint32
	KfuncOwnershipEffect uint8
	KernelCallKind       uint8
	ResourceOwnership    uint8
	KernelCallFlag       uint16
)

const (
	HelperCall OpCategory = iota
	KfuncCall
	CtxField
	ISAIntrinsic
	EnvZero
)

const (
	RequireGPL OpFlags = 1 << iota
	RequireSleepable
	InvalidatesPkt
	ForbidUnderLock
	Pure
	OpRetNull
	OpRCU
	OpDestructive
	OpArenaArg
	OpAllowInWQ
	OpFastcall
)

const (
	LifecycleNone LifecycleKind = iota
	LifecycleAcquire
	LifecycleBorrow
	LifecycleRelease
	LifecycleInitSlot
	LifecycleReleaseSlot
)

const (
	ResNone ResourceKind = iota
	ResTask
	ResKptr
	ResArena
	ResSpinLock
	ResDynptr
	ResIterNum
	ResWQ
	ResKsock
	ResKey
	ResConntrack
	ResCgroup
	ResCpumask
	ResIterTask
	ResIterTaskVMA
	ResIterCSS
	ResIterCSSTask
	ResIterBits
	ResCryptoCtx
	ResXfrmState
	ResPreempt
	ResTaskWork
	ResLocalIRQ
	ResIterKmemCache
	ResIterDMABuf
)

const (
	ArgNone ArgKind = iota
	ArgScalar
	ArgCtx
	ArgPtr
	ArgBuf
	ArgBufSize
	ArgMap
	ArgKey
	ArgVal
	ArgFlags
	ArgFunc
	ArgSlot
	ArgConst
	ArgTrusted
	ArgArena
	ArgStruct
)

const (
	RetVoid RetKind = iota
	RetScalar
	RetErr
	RetPtr
	RetPtrNull
	RetBool
	RetVerdict
	RetSlice
	RetStruct
)

// OpSpec is the master declarative descriptor for a helper, kfunc, context field, ISA intrinsic, or stdlib op.
type OpSpec struct {
	GoSym        string
	Category     OpCategory
	Helper       ba.BuiltinFunc
	Kfunc        string
	AllowedKinds uint64
	Flags        OpFlags
	Lifecycle    LifecycleKind
	Resource     ResourceKind
	Args         [5]ArgKind
	Ret          RetKind
}

func ProgTypeMask(pts ...eb.ProgramType) uint64 {
	var m uint64
	for _, pt := range pts {
		if uint(pt) < 64 {
			m |= 1 << uint(pt)
		}
	}
	return m
}

func (op OpSpec) AllowsProgType(pt eb.ProgramType) bool {
	return op.AllowedKinds == 0 || (uint(pt) < 64 && op.AllowedKinds&(1<<uint(pt)) != 0)
}

func findSpec[T any](s []T, pred func(T) bool) (T, bool) {
	for _, x := range s {
		if pred(x) {
			return x, true
		}
	}
	var z T
	return z, false
}

var opSpecTable = buildOpSpecTable()

func buildOpSpecTable() []OpSpec {
	return []OpSpec{
		{
			GoSym:     "(*ruraq.Task).Acquire",
			Category:  KfuncCall,
			Kfunc:     "bpf_task_acquire",
			Flags:     RequireGPL | OpRetNull | OpRCU,
			Lifecycle: LifecycleAcquire,
			Resource:  ResTask,
			Args:      [5]ArgKind{ArgTrusted},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "(*ruraq.Task).Close",
			Category:  KfuncCall,
			Kfunc:     "bpf_task_release",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleRelease,
			Resource:  ResTask,
			Args:      [5]ArgKind{ArgTrusted},
		},
		{
			GoSym:    "bpf_rcu_read_lock",
			Category: KfuncCall,
			Kfunc:    "bpf_rcu_read_lock",
			Flags:    RequireGPL,
		},
		{
			GoSym:    "bpf_rcu_read_unlock",
			Category: KfuncCall,
			Kfunc:    "bpf_rcu_read_unlock",
			Flags:    RequireGPL,
		},
		{
			GoSym:        "ruraq.ksockCreate",
			Category:     KfuncCall,
			Kfunc:        "bpf_ksock_create",
			AllowedKinds: ProgTypeMask(eb.Syscall),
			Flags:        RequireGPL | RequireSleepable | ForbidUnderLock | OpRetNull,
			Lifecycle:    LifecycleAcquire,
			Resource:     ResKsock,
			Args:         [5]ArgKind{ArgPtr, ArgScalar, ArgPtr},
			Ret:          RetPtrNull,
		},
		{
			GoSym:        "ruraq.ksockConnect",
			Category:     KfuncCall,
			Kfunc:        "bpf_ksock_connect",
			AllowedKinds: ProgTypeMask(eb.Syscall),
			Flags:        RequireGPL | RequireSleepable | ForbidUnderLock | OpAllowInWQ,
			Lifecycle:    LifecycleBorrow,
			Resource:     ResKsock,
			Args:         [5]ArgKind{ArgTrusted, ArgPtr, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:        "ruraq.ksockAcquire",
			Category:     KfuncCall,
			Kfunc:        "bpf_ksock_acquire",
			AllowedKinds: ProgTypeMask(eb.LSM, eb.Syscall),
			Flags:        RequireGPL | OpRetNull | OpRCU,
			Lifecycle:    LifecycleAcquire,
			Resource:     ResKsock,
			Args:         [5]ArgKind{ArgTrusted},
			Ret:          RetPtrNull,
		},
		{
			GoSym:        "ruraq.ksockSend",
			Category:     KfuncCall,
			Kfunc:        "bpf_ksock_send",
			AllowedKinds: ProgTypeMask(eb.LSM, eb.Syscall),
			Flags:        RequireGPL | RequireSleepable | ForbidUnderLock | OpAllowInWQ,
			Lifecycle:    LifecycleBorrow,
			Resource:     ResKsock,
			Args:         [5]ArgKind{ArgTrusted, ArgBuf, ArgBufSize},
			Ret:          RetErr,
		},
		{
			GoSym:        "(*net.UDPConn).WriteToUDPAddrPort",
			Category:     KfuncCall,
			Kfunc:        "bpf_ksock_sendto",
			AllowedKinds: ProgTypeMask(eb.LSM, eb.Syscall),
			Flags:        RequireGPL | RequireSleepable | ForbidUnderLock | OpAllowInWQ,
			Lifecycle:    LifecycleBorrow,
			Resource:     ResKsock,
			Args:         [5]ArgKind{ArgTrusted, ArgBuf, ArgBufSize, ArgPtr, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:        "ruraq.ksockRelease",
			Category:     KfuncCall,
			Kfunc:        "bpf_ksock_release",
			AllowedKinds: ProgTypeMask(eb.LSM, eb.Syscall),
			Flags:        RequireGPL | OpDestructive,
			Lifecycle:    LifecycleRelease,
			Resource:     ResKsock,
			Args:         [5]ArgKind{ArgTrusted},
		},
		{
			GoSym:        "ruraq.fileDynptrFromFile",
			Category:     KfuncCall,
			Kfunc:        "bpf_dynptr_from_file",
			AllowedKinds: ProgTypeMask(eb.LSM),
			Flags:        RequireGPL | RequireSleepable | ForbidUnderLock,
			Lifecycle:    LifecycleInitSlot,
			Resource:     ResDynptr,
			Args:         [5]ArgKind{ArgTrusted, ArgFlags, ArgSlot},
			Ret:          RetErr,
		},
		{
			GoSym:        "ruraq.fileDynptrDiscard",
			Category:     KfuncCall,
			Kfunc:        "bpf_dynptr_file_discard",
			AllowedKinds: ProgTypeMask(eb.LSM),
			Flags:        RequireGPL | ForbidUnderLock | OpDestructive,
			Lifecycle:    LifecycleReleaseSlot,
			Resource:     ResDynptr,
			Args:         [5]ArgKind{ArgSlot},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_dynptr_from_xdp",
			Category:     KfuncCall,
			Kfunc:        "bpf_dynptr_from_xdp",
			AllowedKinds: ProgTypeMask(eb.XDP),
			Lifecycle:    LifecycleInitSlot,
			Resource:     ResDynptr,
			Args:         [5]ArgKind{ArgCtx, ArgFlags, ArgSlot},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_dynptr_from_skb",
			Category:     KfuncCall,
			Kfunc:        "bpf_dynptr_from_skb",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT, eb.CGroupSKB, eb.SkSKB, eb.Netfilter, eb.Tracing, eb.StructOps),
			Lifecycle:    LifecycleInitSlot,
			Resource:     ResDynptr,
			Args:         [5]ArgKind{ArgCtx, ArgFlags, ArgSlot},
			Ret:          RetErr,
		},
		{
			GoSym:     "bpf_dynptr_slice",
			Category:  KfuncCall,
			Kfunc:     "bpf_dynptr_slice",
			Flags:     OpRetNull,
			Lifecycle: LifecycleBorrow,
			Resource:  ResDynptr,
			Args:      [5]ArgKind{ArgSlot, ArgScalar, ArgBuf, ArgBufSize},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_dynptr_slice_rdwr",
			Category:  KfuncCall,
			Kfunc:     "bpf_dynptr_slice_rdwr",
			Flags:     OpRetNull,
			Lifecycle: LifecycleBorrow,
			Resource:  ResDynptr,
			Args:      [5]ArgKind{ArgSlot, ArgScalar, ArgBuf, ArgBufSize},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_dynptr_clone",
			Category:  KfuncCall,
			Kfunc:     "bpf_dynptr_clone",
			Lifecycle: LifecycleInitSlot,
			Resource:  ResDynptr,
			Args:      [5]ArgKind{ArgSlot, ArgSlot},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_dynptr_size",
			Category:  KfuncCall,
			Kfunc:     "bpf_dynptr_size",
			Lifecycle: LifecycleBorrow,
			Resource:  ResDynptr,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetScalar,
		},
		{
			GoSym:     "bpf_dynptr_is_null",
			Category:  KfuncCall,
			Kfunc:     "bpf_dynptr_is_null",
			Lifecycle: LifecycleBorrow,
			Resource:  ResDynptr,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_dynptr_is_rdonly",
			Category:  KfuncCall,
			Kfunc:     "bpf_dynptr_is_rdonly",
			Lifecycle: LifecycleBorrow,
			Resource:  ResDynptr,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_dynptr_adjust",
			Category:  KfuncCall,
			Kfunc:     "bpf_dynptr_adjust",
			Lifecycle: LifecycleBorrow,
			Resource:  ResDynptr,
			Args:      [5]ArgKind{ArgSlot, ArgScalar, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_iter_num_new",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_num_new",
			Flags:     RequireGPL,
			Lifecycle: LifecycleInitSlot,
			Resource:  ResIterNum,
			Args:      [5]ArgKind{ArgSlot, ArgScalar, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_iter_num_next",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_num_next",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleBorrow,
			Resource:  ResIterNum,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_iter_num_destroy",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_num_destroy",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleReleaseSlot,
			Resource:  ResIterNum,
			Args:      [5]ArgKind{ArgSlot},
		},
		{
			GoSym:     "bpf_obj_new_impl",
			Category:  KfuncCall,
			Kfunc:     "bpf_obj_new_impl",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgConst, ArgPtr},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_obj_drop_impl",
			Category:  KfuncCall,
			Kfunc:     "bpf_obj_drop_impl",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleRelease,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgTrusted, ArgPtr},
		},
		{
			GoSym:     "ruraq.Arena.Alloc",
			Category:  KfuncCall,
			Kfunc:     "bpf_arena_alloc_pages",
			Flags:     RequireGPL | OpRetNull | OpArenaArg,
			Lifecycle: LifecycleAcquire,
			Resource:  ResArena,
			Args:      [5]ArgKind{ArgArena, ArgPtr, ArgScalar, ArgScalar, ArgFlags},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "ruraq.Arena.Free",
			Category:  KfuncCall,
			Kfunc:     "bpf_arena_free_pages",
			Flags:     RequireGPL | OpDestructive | OpArenaArg,
			Lifecycle: LifecycleRelease,
			Resource:  ResArena,
			Args:      [5]ArgKind{ArgArena, ArgPtr, ArgScalar},
		},
		{
			GoSym:     "bpf_res_spin_lock_irqsave",
			Category:  KfuncCall,
			Kfunc:     "bpf_res_spin_lock_irqsave",
			Flags:     RequireGPL,
			Lifecycle: LifecycleAcquire,
			Resource:  ResSpinLock,
			Args:      [5]ArgKind{ArgPtr, ArgPtr},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_res_spin_unlock_irqrestore",
			Category:  KfuncCall,
			Kfunc:     "bpf_res_spin_unlock_irqrestore",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleRelease,
			Resource:  ResSpinLock,
			Args:      [5]ArgKind{ArgPtr, ArgPtr},
		},
		{
			GoSym:     "bpf_wq_init",
			Category:  KfuncCall,
			Kfunc:     "bpf_wq_init",
			Flags:     RequireGPL,
			Lifecycle: LifecycleInitSlot,
			Resource:  ResWQ,
			Args:      [5]ArgKind{ArgPtr, ArgMap, ArgFlags},
			Ret:       RetErr,
		},
		{
			GoSym:    "bpf_wq_set_callback",
			Category: KfuncCall,
			Kfunc:    "bpf_wq_set_callback",
			Flags:    RequireGPL,
			Resource: ResWQ,
			Args:     [5]ArgKind{ArgPtr, ArgFunc, ArgFlags},
			Ret:      RetErr,
		},
		{
			GoSym:    "bpf_wq_set_callback_impl",
			Category: KfuncCall,
			Kfunc:    "bpf_wq_set_callback_impl",
			Flags:    RequireGPL,
			Resource: ResWQ,
			Args:     [5]ArgKind{ArgPtr, ArgFunc, ArgFlags, ArgPtr},
			Ret:      RetErr,
		},
		{
			GoSym:    "bpf_wq_start",
			Category: KfuncCall,
			Kfunc:    "bpf_wq_start",
			Flags:    RequireGPL | RequireSleepable,
			Resource: ResWQ,
			Args:     [5]ArgKind{ArgPtr, ArgFlags},
			Ret:      RetErr,
		},
		{
			GoSym:     "bpf_lookup_user_key",
			Category:  KfuncCall,
			Kfunc:     "bpf_lookup_user_key",
			Flags:     RequireGPL | RequireSleepable | ForbidUnderLock | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResKey,
			Args:      [5]ArgKind{ArgScalar, ArgFlags},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_lookup_system_key",
			Category:  KfuncCall,
			Kfunc:     "bpf_lookup_system_key",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResKey,
			Args:      [5]ArgKind{ArgScalar},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_key_put",
			Category:  KfuncCall,
			Kfunc:     "bpf_key_put",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleRelease,
			Resource:  ResKey,
			Args:      [5]ArgKind{ArgTrusted},
		},
		{
			GoSym:    "bpf_verify_pkcs7_signature",
			Category: KfuncCall,
			Kfunc:    "bpf_verify_pkcs7_signature",
			Flags:    RequireGPL | RequireSleepable | ForbidUnderLock,
			Args:     [5]ArgKind{ArgSlot, ArgSlot, ArgTrusted, ArgFlags},
			Ret:      RetErr,
		},
		{
			GoSym:     "bpf_tcp_raw_gen_syncookie_ipv4",
			Category:  KfuncCall,
			Kfunc:     "bpf_tcp_raw_gen_syncookie_ipv4",
			Lifecycle: LifecycleRelease,
			Args:      [5]ArgKind{ArgPtr, ArgPtr, ArgScalar, ArgScalar},
			Ret:       RetScalar,
		},
		{
			GoSym:     "bpf_tcp_raw_check_syncookie_ipv4",
			Category:  KfuncCall,
			Kfunc:     "bpf_tcp_raw_check_syncookie_ipv4",
			Lifecycle: LifecycleRelease,
			Args:      [5]ArgKind{ArgPtr, ArgPtr},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_tcp_raw_gen_syncookie_ipv6",
			Category:  KfuncCall,
			Kfunc:     "bpf_tcp_raw_gen_syncookie_ipv6",
			Lifecycle: LifecycleRelease,
			Args:      [5]ArgKind{ArgPtr, ArgPtr, ArgScalar, ArgScalar},
			Ret:       RetScalar,
		},
		{
			GoSym:     "bpf_tcp_raw_check_syncookie_ipv6",
			Category:  KfuncCall,
			Kfunc:     "bpf_tcp_raw_check_syncookie_ipv6",
			Lifecycle: LifecycleRelease,
			Args:      [5]ArgKind{ArgPtr, ArgPtr},
			Ret:       RetErr,
		},
		{
			GoSym:        "bpf_xdp_ct_lookup",
			Category:     KfuncCall,
			Kfunc:        "bpf_xdp_ct_lookup",
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        OpRetNull,
			Lifecycle:    LifecycleAcquire,
			Resource:     ResConntrack,
			Args:         [5]ArgKind{ArgCtx, ArgPtr, ArgScalar, ArgPtr, ArgScalar},
			Ret:          RetPtrNull,
		},
		{
			GoSym:        "bpf_xdp_ct_alloc",
			Category:     KfuncCall,
			Kfunc:        "bpf_xdp_ct_alloc",
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        OpRetNull,
			Lifecycle:    LifecycleAcquire,
			Resource:     ResConntrack,
			Args:         [5]ArgKind{ArgCtx, ArgPtr, ArgScalar, ArgPtr, ArgScalar},
			Ret:          RetPtrNull,
		},
		{
			GoSym:        "bpf_skb_ct_lookup",
			Category:     KfuncCall,
			Kfunc:        "bpf_skb_ct_lookup",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT),
			Flags:        OpRetNull,
			Lifecycle:    LifecycleAcquire,
			Resource:     ResConntrack,
			Args:         [5]ArgKind{ArgCtx, ArgPtr, ArgScalar, ArgPtr, ArgScalar},
			Ret:          RetPtrNull,
		},
		{
			GoSym:        "bpf_skb_ct_alloc",
			Category:     KfuncCall,
			Kfunc:        "bpf_skb_ct_alloc",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT),
			Flags:        OpRetNull,
			Lifecycle:    LifecycleAcquire,
			Resource:     ResConntrack,
			Args:         [5]ArgKind{ArgCtx, ArgPtr, ArgScalar, ArgPtr, ArgScalar},
			Ret:          RetPtrNull,
		},
		{
			GoSym:        "bpf_ct_insert_entry",
			Category:     KfuncCall,
			Kfunc:        "bpf_ct_insert_entry",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT, eb.XDP),
			Flags:        OpRetNull,
			Lifecycle:    LifecycleAcquire,
			Resource:     ResConntrack,
			Args:         [5]ArgKind{ArgTrusted},
			Ret:          RetPtrNull,
		},
		{
			GoSym:        "bpf_ct_release",
			Category:     KfuncCall,
			Kfunc:        "bpf_ct_release",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT, eb.XDP),
			Flags:        OpDestructive,
			Lifecycle:    LifecycleRelease,
			Resource:     ResConntrack,
			Args:         [5]ArgKind{ArgTrusted},
		},
		{
			GoSym:        "bpf_ct_set_timeout",
			Category:     KfuncCall,
			Kfunc:        "bpf_ct_set_timeout",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT, eb.XDP),
			Lifecycle:    LifecycleBorrow,
			Resource:     ResConntrack,
			Args:         [5]ArgKind{ArgTrusted, ArgScalar},
		},
		{
			GoSym:        "bpf_ct_change_timeout",
			Category:     KfuncCall,
			Kfunc:        "bpf_ct_change_timeout",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT, eb.XDP),
			Lifecycle:    LifecycleBorrow,
			Resource:     ResConntrack,
			Args:         [5]ArgKind{ArgTrusted, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_ct_set_status",
			Category:     KfuncCall,
			Kfunc:        "bpf_ct_set_status",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT, eb.XDP),
			Lifecycle:    LifecycleBorrow,
			Resource:     ResConntrack,
			Args:         [5]ArgKind{ArgTrusted, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_ct_change_status",
			Category:     KfuncCall,
			Kfunc:        "bpf_ct_change_status",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT, eb.XDP),
			Lifecycle:    LifecycleBorrow,
			Resource:     ResConntrack,
			Args:         [5]ArgKind{ArgTrusted, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_ct_set_nat_info",
			Category:     KfuncCall,
			Kfunc:        "bpf_ct_set_nat_info",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT, eb.XDP),
			Lifecycle:    LifecycleBorrow,
			Resource:     ResConntrack,
			Args:         [5]ArgKind{ArgTrusted, ArgPtr, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:  "FnTracePrintk",
			Helper: ba.FnTracePrintk,
			Flags:  RequireGPL,
			Args:   [5]ArgKind{ArgBuf, ArgBufSize, ArgScalar, ArgScalar, ArgScalar},
			Ret:    RetErr,
		},
		{
			GoSym:  "os.Getpid",
			Helper: ba.FnGetCurrentPidTgid,
			Ret:    RetScalar,
		},
		{
			GoSym:  "golang.org/x/sys/unix.Gettid",
			Helper: ba.FnGetCurrentPidTgid,
			Ret:    RetScalar,
		},
		{
			GoSym:  "time.Now",
			Helper: ba.FnKtimeGetNs,
			Ret:    RetScalar,
		},
		{
			GoSym:  "ruraq.CurrentCPU",
			Helper: ba.FnGetSmpProcessorId,
			Flags:  Pure | OpFastcall,
			Ret:    RetScalar,
		},
		{
			GoSym:  "os.Getuid",
			Helper: ba.FnGetCurrentUidGid,
			Ret:    RetScalar,
		},
		{
			GoSym:  "os.Getgid",
			Helper: ba.FnGetCurrentUidGid,
			Ret:    RetScalar,
		},
		{
			GoSym:  "(*ruraq.Task).Comm",
			Helper: ba.FnGetCurrentComm,
			Args:   [5]ArgKind{ArgBuf, ArgBufSize},
			Ret:    RetErr,
		},
		{
			GoSym:  "math/rand/v2.Uint32",
			Helper: ba.FnGetPrandomU32,
			Ret:    RetScalar,
		},
		{
			GoSym:  "ruraq.ProbeReadKernel",
			Helper: ba.FnProbeReadKernel,
			Flags:  RequireGPL,
			Args:   [5]ArgKind{ArgBuf, ArgBufSize, ArgPtr},
			Ret:    RetErr,
		},
		{
			GoSym:  "ruraq.ProbeReadUser",
			Helper: ba.FnProbeReadUser,
			Flags:  RequireGPL,
			Args:   [5]ArgKind{ArgBuf, ArgBufSize, ArgPtr},
			Ret:    RetErr,
		},
		{
			GoSym:  "FnGetStackid",
			Helper: ba.FnGetStackid,
			Args:   [5]ArgKind{ArgCtx, ArgMap, ArgFlags},
			Ret:    RetScalar,
		},
		{
			GoSym:  "FnGetStack",
			Helper: ba.FnGetStack,
			Args:   [5]ArgKind{ArgCtx, ArgBuf, ArgBufSize, ArgFlags},
			Ret:    RetScalar,
		},
		{
			GoSym:     "ruraq.CurrentTask",
			Helper:    ba.FnGetCurrentTaskBtf,
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResTask,
			Ret:       RetPtr,
		},
		{
			GoSym:     "(*ruraq.Task).Registers",
			Helper:    ba.FnTaskPtRegs,
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResTask,
			Args:      [5]ArgKind{ArgTrusted},
			Ret:       RetPtr,
		},
		{
			GoSym:    "FnTaskStorageGet",
			Helper:   ba.FnTaskStorageGet,
			Flags:    RequireGPL,
			Resource: ResTask,
			Args:     [5]ArgKind{ArgMap, ArgTrusted, ArgVal, ArgFlags},
			Ret:      RetPtrNull,
		},
		{
			GoSym:    "FnTaskStorageDelete",
			Helper:   ba.FnTaskStorageDelete,
			Flags:    RequireGPL,
			Resource: ResTask,
			Args:     [5]ArgKind{ArgMap, ArgTrusted},
			Ret:      RetErr,
		},
		{
			GoSym:  "FnCgrpStorageGet",
			Helper: ba.FnCgrpStorageGet,
			Flags:  RequireGPL | OpRetNull,
			Args:   [5]ArgKind{ArgMap, ArgTrusted, ArgVal, ArgFlags},
			Ret:    RetPtrNull,
		},
		{
			GoSym:  "FnCgrpStorageDelete",
			Helper: ba.FnCgrpStorageDelete,
			Flags:  RequireGPL,
			Args:   [5]ArgKind{ArgMap, ArgTrusted},
			Ret:    RetErr,
		},
		{
			GoSym:    "bpf_map_sum_elem_count",
			Category: KfuncCall,
			Kfunc:    "bpf_map_sum_elem_count",
			Args:     [5]ArgKind{ArgMap},
			Ret:      RetScalar,
		},
		{
			GoSym:  "ruraq.CurrentCgroupID",
			Helper: ba.FnGetCurrentCgroupId,
			Flags:  Pure,
			Ret:    RetScalar,
		},
		{
			GoSym:     "ruraq.CgroupFromID",
			Category:  KfuncCall,
			Kfunc:     "bpf_cgroup_from_id",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResCgroup,
			Args:      [5]ArgKind{ArgScalar},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "(*ruraq.Cgroup).Acquire",
			Category:  KfuncCall,
			Kfunc:     "bpf_cgroup_acquire",
			Flags:     RequireGPL | OpRetNull | OpRCU,
			Lifecycle: LifecycleAcquire,
			Resource:  ResCgroup,
			Args:      [5]ArgKind{ArgTrusted},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "(*ruraq.Cgroup).Close",
			Category:  KfuncCall,
			Kfunc:     "bpf_cgroup_release",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleRelease,
			Resource:  ResCgroup,
			Args:      [5]ArgKind{ArgTrusted},
		},
		{
			GoSym:     "(*ruraq.Task).UnderCgroup",
			Category:  KfuncCall,
			Kfunc:     "bpf_task_under_cgroup",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCgroup,
			Args:      [5]ArgKind{ArgTrusted, ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:        "(*ruraq.XDP).RXTimestamp",
			Category:     KfuncCall,
			Kfunc:        "bpf_xdp_metadata_rx_timestamp",
			AllowedKinds: ProgTypeMask(eb.XDP, eb.Extension),
			Args:         [5]ArgKind{ArgCtx, ArgPtr},
			Ret:          RetErr,
		},
		{
			GoSym:        "(*ruraq.XDP).RXHash",
			Category:     KfuncCall,
			Kfunc:        "bpf_xdp_metadata_rx_hash",
			AllowedKinds: ProgTypeMask(eb.XDP, eb.Extension),
			Args:         [5]ArgKind{ArgCtx, ArgPtr, ArgPtr},
			Ret:          RetErr,
		},
		{
			GoSym:        "(*ruraq.XDP).RXVLANTag",
			Category:     KfuncCall,
			Kfunc:        "bpf_xdp_metadata_rx_vlan_tag",
			AllowedKinds: ProgTypeMask(eb.XDP, eb.Extension),
			Args:         [5]ArgKind{ArgCtx, ArgPtr, ArgPtr},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_sock_destroy",
			Category:     KfuncCall,
			Kfunc:        "bpf_sock_destroy",
			AllowedKinds: ProgTypeMask(eb.Tracing, eb.SockOps, eb.CGroupSock, eb.CGroupSockAddr, eb.CGroupSockopt, eb.CGroupSKB),
			Flags:        RequireGPL | OpDestructive,
			Args:         [5]ArgKind{ArgTrusted},
			Ret:          RetErr,
		},
		{
			GoSym:     "bpf_cpumask_create",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_create",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResCpumask,
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_cpumask_acquire",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_acquire",
			Flags:     RequireGPL | OpRCU,
			Lifecycle: LifecycleAcquire,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted},
			Ret:       RetPtr,
		},
		{
			GoSym:     "bpf_cpumask_release",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_release",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleRelease,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted},
		},
		{
			GoSym:     "bpf_cpumask_kptr_get",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_kptr_get",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgPtr},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_cpumask_set_cpu",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_set_cpu",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgScalar, ArgTrusted},
		},
		{
			GoSym:     "bpf_cpumask_clear_cpu",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_clear_cpu",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgScalar, ArgTrusted},
		},
		{
			GoSym:     "bpf_cpumask_test_cpu",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_test_cpu",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgScalar, ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_cpumask_test_and_set_cpu",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_test_and_set_cpu",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgScalar, ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_cpumask_test_and_clear_cpu",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_test_and_clear_cpu",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgScalar, ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_cpumask_setall",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_setall",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted},
		},
		{
			GoSym:     "bpf_cpumask_clear",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_clear",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted},
		},
		{
			GoSym:     "bpf_cpumask_and",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_and",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted, ArgTrusted, ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_cpumask_or",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_or",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted, ArgTrusted, ArgTrusted},
		},
		{
			GoSym:     "bpf_cpumask_xor",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_xor",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted, ArgTrusted, ArgTrusted},
		},
		{
			GoSym:     "bpf_cpumask_equal",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_equal",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted, ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_cpumask_intersects",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_intersects",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted, ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_cpumask_subset",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_subset",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted, ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_cpumask_empty",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_empty",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_cpumask_full",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_full",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_cpumask_copy",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_copy",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted, ArgTrusted},
		},
		{
			GoSym:     "bpf_cpumask_any_distribute",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_any_distribute",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted},
			Ret:       RetScalar,
		},
		{
			GoSym:     "bpf_cpumask_any_and_distribute",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_any_and_distribute",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted, ArgTrusted},
			Ret:       RetScalar,
		},
		{
			GoSym:     "bpf_cpumask_first",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_first",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted},
			Ret:       RetScalar,
		},
		{
			GoSym:     "bpf_cpumask_first_zero",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_first_zero",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted},
			Ret:       RetScalar,
		},
		{
			GoSym:     "bpf_cpumask_first_and",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_first_and",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted, ArgTrusted},
			Ret:       RetScalar,
		},
		{
			GoSym:     "bpf_cpumask_weight",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_weight",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted},
			Ret:       RetScalar,
		},
		{
			GoSym:     "bpf_rbtree_add_impl",
			Category:  KfuncCall,
			Kfunc:     "bpf_rbtree_add_impl",
			Flags:     RequireGPL,
			Lifecycle: LifecycleRelease,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgPtr, ArgTrusted, ArgFunc, ArgPtr, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_rbtree_remove",
			Category:  KfuncCall,
			Kfunc:     "bpf_rbtree_remove",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgPtr, ArgTrusted},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_rbtree_first",
			Category:  KfuncCall,
			Kfunc:     "bpf_rbtree_first",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleBorrow,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgPtr},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_list_push_front_impl",
			Category:  KfuncCall,
			Kfunc:     "bpf_list_push_front_impl",
			Flags:     RequireGPL,
			Lifecycle: LifecycleRelease,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgPtr, ArgTrusted, ArgPtr, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_list_push_back_impl",
			Category:  KfuncCall,
			Kfunc:     "bpf_list_push_back_impl",
			Flags:     RequireGPL,
			Lifecycle: LifecycleRelease,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgPtr, ArgTrusted, ArgPtr, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_list_pop_front",
			Category:  KfuncCall,
			Kfunc:     "bpf_list_pop_front",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgPtr},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_list_pop_back",
			Category:  KfuncCall,
			Kfunc:     "bpf_list_pop_back",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgPtr},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_refcount_acquire_impl",
			Category:  KfuncCall,
			Kfunc:     "bpf_refcount_acquire_impl",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgTrusted, ArgPtr},
			Ret:       RetPtrNull,
		},
		{
			GoSym:  "FnPerCpuPtr",
			Helper: ba.FnPerCpuPtr,
			Flags:  Pure | OpRetNull,
			Args:   [5]ArgKind{ArgPtr, ArgScalar},
			Ret:    RetPtrNull,
		},
		{
			GoSym:  "FnThisCpuPtr",
			Helper: ba.FnThisCpuPtr,
			Flags:  Pure,
			Args:   [5]ArgKind{ArgPtr},
			Ret:    RetPtr,
		},
		{
			GoSym:    "bpf_cast_to_kern_ctx",
			Category: KfuncCall,
			Kfunc:    "bpf_cast_to_kern_ctx",
			Flags:    Pure | OpFastcall,
			Args:     [5]ArgKind{ArgCtx},
			Ret:      RetPtr,
		},
		{
			GoSym:    "bpf_rdonly_cast",
			Category: KfuncCall,
			Kfunc:    "bpf_rdonly_cast",
			Flags:    Pure | OpFastcall,
			Args:     [5]ArgKind{ArgPtr, ArgScalar},
			Ret:      RetPtr,
		},
		{
			GoSym:    "bpf_throw",
			Category: KfuncCall,
			Kfunc:    "bpf_throw",
			Args:     [5]ArgKind{ArgScalar},
		},
		{
			GoSym:     "bpf_iter_task_new",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_task_new",
			Flags:     RequireGPL | OpRCU,
			Lifecycle: LifecycleInitSlot,
			Resource:  ResIterTask,
			Args:      [5]ArgKind{ArgSlot, ArgPtr, ArgFlags},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_iter_task_next",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_task_next",
			Flags:     RequireGPL | OpRetNull | OpRCU,
			Lifecycle: LifecycleBorrow,
			Resource:  ResIterTask,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_iter_task_destroy",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_task_destroy",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleReleaseSlot,
			Resource:  ResIterTask,
			Args:      [5]ArgKind{ArgSlot},
		},
		{
			GoSym:     "bpf_iter_task_vma_new",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_task_vma_new",
			Flags:     RequireGPL,
			Lifecycle: LifecycleInitSlot,
			Resource:  ResIterTaskVMA,
			Args:      [5]ArgKind{ArgSlot, ArgTrusted, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_iter_task_vma_next",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_task_vma_next",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleBorrow,
			Resource:  ResIterTaskVMA,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_iter_task_vma_destroy",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_task_vma_destroy",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleReleaseSlot,
			Resource:  ResIterTaskVMA,
			Args:      [5]ArgKind{ArgSlot},
		},
		{
			GoSym:     "bpf_iter_css_new",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_css_new",
			Flags:     RequireGPL | OpRCU,
			Lifecycle: LifecycleInitSlot,
			Resource:  ResIterCSS,
			Args:      [5]ArgKind{ArgSlot, ArgTrusted, ArgFlags},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_iter_css_next",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_css_next",
			Flags:     RequireGPL | OpRetNull | OpRCU,
			Lifecycle: LifecycleBorrow,
			Resource:  ResIterCSS,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_iter_css_destroy",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_css_destroy",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleReleaseSlot,
			Resource:  ResIterCSS,
			Args:      [5]ArgKind{ArgSlot},
		},
		{
			GoSym:     "bpf_iter_css_task_new",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_css_task_new",
			Flags:     RequireGPL | OpRCU,
			Lifecycle: LifecycleInitSlot,
			Resource:  ResIterCSSTask,
			Args:      [5]ArgKind{ArgSlot, ArgTrusted, ArgFlags},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_iter_css_task_next",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_css_task_next",
			Flags:     RequireGPL | OpRetNull | OpRCU,
			Lifecycle: LifecycleBorrow,
			Resource:  ResIterCSSTask,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_iter_css_task_destroy",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_css_task_destroy",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleReleaseSlot,
			Resource:  ResIterCSSTask,
			Args:      [5]ArgKind{ArgSlot},
		},
		{
			GoSym:     "bpf_iter_bits_new",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_bits_new",
			Flags:     RequireGPL,
			Lifecycle: LifecycleInitSlot,
			Resource:  ResIterBits,
			Args:      [5]ArgKind{ArgSlot, ArgPtr, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_iter_bits_next",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_bits_next",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleBorrow,
			Resource:  ResIterBits,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_iter_bits_destroy",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_bits_destroy",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleReleaseSlot,
			Resource:  ResIterBits,
			Args:      [5]ArgKind{ArgSlot},
		},
		{
			GoSym:        "(*ruraq.Probe).IsReturn",
			Category:     KfuncCall,
			Kfunc:        "bpf_session_is_return",
			AllowedKinds: ProgTypeMask(eb.Kprobe),
			Flags:        RequireGPL | Pure,
			Ret:          RetBool,
		},
		{
			GoSym:        "(*ruraq.Probe).SessionCookie",
			Category:     KfuncCall,
			Kfunc:        "bpf_session_cookie",
			AllowedKinds: ProgTypeMask(eb.Kprobe),
			Flags:        RequireGPL,
			Ret:          RetPtr,
		},
		{
			GoSym:        "(*ruraq.SockAddr).SetUnixPath",
			Category:     KfuncCall,
			Kfunc:        "bpf_sock_addr_set_sun_path",
			AllowedKinds: ProgTypeMask(eb.CGroupSockAddr),
			Args:         [5]ArgKind{ArgCtx, ArgBuf, ArgBufSize},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_crypto_ctx_create",
			Category:     KfuncCall,
			Kfunc:        "bpf_crypto_ctx_create",
			AllowedKinds: ProgTypeMask(eb.Syscall),
			Flags:        RequireGPL | RequireSleepable | OpRetNull,
			Lifecycle:    LifecycleAcquire,
			Resource:     ResCryptoCtx,
			Args:         [5]ArgKind{ArgPtr, ArgScalar, ArgPtr},
			Ret:          RetPtrNull,
		},
		{
			GoSym:        "bpf_crypto_ctx_acquire",
			Category:     KfuncCall,
			Kfunc:        "bpf_crypto_ctx_acquire",
			AllowedKinds: ProgTypeMask(eb.XDP, eb.SchedCLS, eb.Syscall),
			Flags:        RequireGPL | OpRetNull,
			Lifecycle:    LifecycleAcquire,
			Resource:     ResCryptoCtx,
			Args:         [5]ArgKind{ArgTrusted},
			Ret:          RetPtrNull,
		},
		{
			GoSym:        "bpf_crypto_ctx_release",
			Category:     KfuncCall,
			Kfunc:        "bpf_crypto_ctx_release",
			AllowedKinds: ProgTypeMask(eb.XDP, eb.SchedCLS, eb.Syscall),
			Flags:        RequireGPL | OpDestructive,
			Lifecycle:    LifecycleRelease,
			Resource:     ResCryptoCtx,
			Args:         [5]ArgKind{ArgTrusted},
		},
		{
			GoSym:        "bpf_crypto_encrypt",
			Category:     KfuncCall,
			Kfunc:        "bpf_crypto_encrypt",
			AllowedKinds: ProgTypeMask(eb.XDP, eb.SchedCLS),
			Flags:        RequireGPL,
			Lifecycle:    LifecycleBorrow,
			Resource:     ResCryptoCtx,
			Args:         [5]ArgKind{ArgTrusted, ArgSlot, ArgSlot, ArgSlot},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_crypto_decrypt",
			Category:     KfuncCall,
			Kfunc:        "bpf_crypto_decrypt",
			AllowedKinds: ProgTypeMask(eb.XDP, eb.SchedCLS),
			Flags:        RequireGPL,
			Lifecycle:    LifecycleBorrow,
			Resource:     ResCryptoCtx,
			Args:         [5]ArgKind{ArgTrusted, ArgSlot, ArgSlot, ArgSlot},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_get_file_xattr",
			Category:     KfuncCall,
			Kfunc:        "bpf_get_file_xattr",
			AllowedKinds: ProgTypeMask(eb.LSM),
			Flags:        RequireGPL | RequireSleepable,
			Args:         [5]ArgKind{ArgTrusted, ArgPtr, ArgSlot},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_get_dentry_xattr",
			Category:     KfuncCall,
			Kfunc:        "bpf_get_dentry_xattr",
			AllowedKinds: ProgTypeMask(eb.LSM),
			Flags:        RequireGPL | RequireSleepable,
			Args:         [5]ArgKind{ArgTrusted, ArgPtr, ArgSlot},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_get_fsverity_digest",
			Category:     KfuncCall,
			Kfunc:        "bpf_get_fsverity_digest",
			AllowedKinds: ProgTypeMask(eb.LSM),
			Flags:        RequireGPL | RequireSleepable,
			Args:         [5]ArgKind{ArgTrusted, ArgSlot},
			Ret:          RetErr,
		},
		{
			GoSym:    "bpf_copy_from_user_str",
			Category: KfuncCall,
			Kfunc:    "bpf_copy_from_user_str",
			Flags:    RequireGPL | RequireSleepable,
			Args:     [5]ArgKind{ArgBuf, ArgBufSize, ArgPtr, ArgFlags},
			Ret:      RetErr,
		},
		{
			GoSym:        "bpf_xdp_flow_lookup",
			Category:     KfuncCall,
			Kfunc:        "bpf_xdp_flow_lookup",
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        RequireGPL | OpRetNull,
			Args:         [5]ArgKind{ArgCtx, ArgPtr, ArgPtr, ArgScalar},
			Ret:          RetPtrNull,
		},
		{
			GoSym:        "bpf_xdp_get_xfrm_state",
			Category:     KfuncCall,
			Kfunc:        "bpf_xdp_get_xfrm_state",
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        RequireGPL | OpRetNull,
			Lifecycle:    LifecycleAcquire,
			Resource:     ResXfrmState,
			Args:         [5]ArgKind{ArgPtr, ArgScalar},
			Ret:          RetPtrNull,
		},
		{
			GoSym:        "bpf_xdp_xfrm_state_release",
			Category:     KfuncCall,
			Kfunc:        "bpf_xdp_xfrm_state_release",
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        RequireGPL | OpDestructive,
			Lifecycle:    LifecycleRelease,
			Resource:     ResXfrmState,
			Args:         [5]ArgKind{ArgTrusted},
		},
		{
			GoSym:     "bpf_preempt_disable",
			Category:  KfuncCall,
			Kfunc:     "bpf_preempt_disable",
			Flags:     RequireGPL,
			Lifecycle: LifecycleAcquire,
			Resource:  ResPreempt,
		},
		{
			GoSym:     "bpf_preempt_enable",
			Category:  KfuncCall,
			Kfunc:     "bpf_preempt_enable",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleRelease,
			Resource:  ResPreempt,
		},
		{
			GoSym:    "bpf_strcmp",
			Category: KfuncCall,
			Kfunc:    "bpf_strcmp",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgPtr},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strcasecmp",
			Category: KfuncCall,
			Kfunc:    "bpf_strcasecmp",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgPtr},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strchr",
			Category: KfuncCall,
			Kfunc:    "bpf_strchr",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strchrnul",
			Category: KfuncCall,
			Kfunc:    "bpf_strchrnul",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strnchr",
			Category: KfuncCall,
			Kfunc:    "bpf_strnchr",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgScalar, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strlen",
			Category: KfuncCall,
			Kfunc:    "bpf_strlen",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strnlen",
			Category: KfuncCall,
			Kfunc:    "bpf_strnlen",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strspn",
			Category: KfuncCall,
			Kfunc:    "bpf_strspn",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgPtr},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strcspn",
			Category: KfuncCall,
			Kfunc:    "bpf_strcspn",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgPtr},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strstr",
			Category: KfuncCall,
			Kfunc:    "bpf_strstr",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgPtr},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strnstr",
			Category: KfuncCall,
			Kfunc:    "bpf_strnstr",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgPtr, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:     "bpf_dynptr_copy",
			Category:  KfuncCall,
			Kfunc:     "bpf_dynptr_copy",
			Lifecycle: LifecycleBorrow,
			Resource:  ResDynptr,
			Args:      [5]ArgKind{ArgSlot, ArgScalar, ArgSlot, ArgScalar, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_dynptr_memset",
			Category:  KfuncCall,
			Kfunc:     "bpf_dynptr_memset",
			Lifecycle: LifecycleBorrow,
			Resource:  ResDynptr,
			Args:      [5]ArgKind{ArgSlot, ArgScalar, ArgScalar, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:        "bpf_dynptr_from_skb_meta",
			Category:     KfuncCall,
			Kfunc:        "bpf_dynptr_from_skb_meta",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT),
			Lifecycle:    LifecycleInitSlot,
			Resource:     ResDynptr,
			Args:         [5]ArgKind{ArgCtx, ArgFlags, ArgSlot},
			Ret:          RetErr,
		},
		{
			GoSym:    "bpf_stream_vprintk",
			Category: KfuncCall,
			Kfunc:    "bpf_stream_vprintk",
			Flags:    RequireGPL,
			Args:     [5]ArgKind{ArgScalar, ArgFlags, ArgPtr, ArgPtr, ArgScalar},
			Ret:      RetErr,
		},
		{
			GoSym:     "bpf_task_work_schedule_signal",
			Category:  KfuncCall,
			Kfunc:     "bpf_task_work_schedule_signal",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResTaskWork,
			Args:      [5]ArgKind{ArgTrusted, ArgPtr, ArgMap, ArgFunc, ArgPtr},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_task_work_schedule_resume",
			Category:  KfuncCall,
			Kfunc:     "bpf_task_work_schedule_resume",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResTaskWork,
			Args:      [5]ArgKind{ArgTrusted, ArgPtr, ArgMap, ArgFunc, ArgPtr},
			Ret:       RetErr,
		},
		{
			GoSym:        "(*ruraq.XDP).Pull",
			Category:     KfuncCall,
			Kfunc:        "bpf_xdp_pull_data",
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        InvalidatesPkt,
			Args:         [5]ArgKind{ArgCtx, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:        "(*ruraq.XDP).Shrink",
			Category:     ISAIntrinsic,
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        InvalidatesPkt,
			Args:         [5]ArgKind{ArgCtx, ArgScalar, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:    "(ruraq.Arena).Reserve",
			Category: KfuncCall,
			Kfunc:    "bpf_arena_reserve_pages",
			Flags:    RequireGPL | OpArenaArg,
			Resource: ResArena,
			Args:     [5]ArgKind{ArgArena, ArgPtr, ArgScalar},
			Ret:      RetErr,
		},
		{
			GoSym:        "bpf_set_dentry_xattr",
			Category:     KfuncCall,
			Kfunc:        "bpf_set_dentry_xattr",
			AllowedKinds: ProgTypeMask(eb.LSM),
			Flags:        RequireGPL | RequireSleepable,
			Args:         [5]ArgKind{ArgTrusted, ArgPtr, ArgSlot, ArgFlags},
			Ret:          RetErr,
		},
		{
			GoSym:        "bpf_remove_dentry_xattr",
			Category:     KfuncCall,
			Kfunc:        "bpf_remove_dentry_xattr",
			AllowedKinds: ProgTypeMask(eb.LSM),
			Flags:        RequireGPL | RequireSleepable,
			Args:         [5]ArgKind{ArgTrusted, ArgPtr},
			Ret:          RetErr,
		},
		{
			GoSym:    "bpf_cgroup_read_xattr",
			Category: KfuncCall,
			Kfunc:    "bpf_cgroup_read_xattr",
			Flags:    RequireGPL,
			Args:     [5]ArgKind{ArgTrusted, ArgPtr, ArgSlot},
			Ret:      RetErr,
		},
		{
			GoSym:    "bpf_copy_from_user_task_str",
			Category: KfuncCall,
			Kfunc:    "bpf_copy_from_user_task_str",
			Flags:    RequireGPL | RequireSleepable,
			Args:     [5]ArgKind{ArgBuf, ArgBufSize, ArgPtr, ArgTrusted, ArgFlags},
			Ret:      RetErr,
		},
		{
			GoSym:     "ruraq.TaskFromVPID",
			Category:  KfuncCall,
			Kfunc:     "bpf_task_from_vpid",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResTask,
			Args:      [5]ArgKind{ArgScalar},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "(*ruraq.Task).Signal",
			Category:  KfuncCall,
			Kfunc:     "bpf_send_signal_task",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResTask,
			Args:      [5]ArgKind{ArgTrusted, ArgScalar, ArgFlags, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "(*ruraq.Task).SignalGroup",
			Category:  ISAIntrinsic,
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResTask,
			Args:      [5]ArgKind{ArgTrusted, ArgScalar, ArgFlags, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_local_irq_save",
			Category:  KfuncCall,
			Kfunc:     "bpf_local_irq_save",
			Flags:     RequireGPL,
			Lifecycle: LifecycleAcquire,
			Resource:  ResLocalIRQ,
			Args:      [5]ArgKind{ArgSlot},
		},
		{
			GoSym:     "bpf_local_irq_restore",
			Category:  KfuncCall,
			Kfunc:     "bpf_local_irq_restore",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleRelease,
			Resource:  ResLocalIRQ,
			Args:      [5]ArgKind{ArgSlot},
		},
		{
			GoSym:     "bpf_cpumask_populate",
			Category:  KfuncCall,
			Kfunc:     "bpf_cpumask_populate",
			Flags:     RequireGPL,
			Lifecycle: LifecycleBorrow,
			Resource:  ResCpumask,
			Args:      [5]ArgKind{ArgTrusted, ArgPtr, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_iter_kmem_cache_new",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_kmem_cache_new",
			Flags:     RequireGPL | RequireSleepable,
			Lifecycle: LifecycleInitSlot,
			Resource:  ResIterKmemCache,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_iter_kmem_cache_next",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_kmem_cache_next",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleBorrow,
			Resource:  ResIterKmemCache,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_iter_kmem_cache_destroy",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_kmem_cache_destroy",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleReleaseSlot,
			Resource:  ResIterKmemCache,
			Args:      [5]ArgKind{ArgSlot},
		},
		{
			GoSym:     "bpf_iter_dmabuf_new",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_dmabuf_new",
			Flags:     RequireGPL | RequireSleepable,
			Lifecycle: LifecycleInitSlot,
			Resource:  ResIterDMABuf,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_iter_dmabuf_next",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_dmabuf_next",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleBorrow,
			Resource:  ResIterDMABuf,
			Args:      [5]ArgKind{ArgSlot},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_iter_dmabuf_destroy",
			Category:  KfuncCall,
			Kfunc:     "bpf_iter_dmabuf_destroy",
			Flags:     RequireGPL | OpDestructive,
			Lifecycle: LifecycleReleaseSlot,
			Resource:  ResIterDMABuf,
			Args:      [5]ArgKind{ArgSlot},
		},
		{
			GoSym:    "bpf_get_root_mem_cgroup",
			Category: KfuncCall,
			Kfunc:    "bpf_get_root_mem_cgroup",
			Flags:    RequireGPL | OpRetNull,
			Ret:      RetPtrNull,
		},
		{
			GoSym:    "bpf_proactive_reclaim",
			Category: KfuncCall,
			Kfunc:    "bpf_proactive_reclaim",
			Flags:    RequireGPL | RequireSleepable,
			Args:     [5]ArgKind{ArgTrusted, ArgScalar, ArgFlags},
			Ret:      RetErr,
		},
		{
			GoSym:    "bpf_call_rcu",
			Category: KfuncCall,
			Kfunc:    "bpf_call_rcu",
			Flags:    RequireGPL,
			Args:     [5]ArgKind{ArgTrusted, ArgFunc},
			Ret:      RetErr,
		},
		{
			GoSym:    "bpf_call_rcu_tasks_trace",
			Category: KfuncCall,
			Kfunc:    "bpf_call_rcu_tasks_trace",
			Flags:    RequireGPL,
			Args:     [5]ArgKind{ArgTrusted, ArgFunc},
			Ret:      RetErr,
		},
		{
			GoSym:        "bpf_icmp_send",
			Category:     KfuncCall,
			Kfunc:        "bpf_icmp_send",
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT, eb.XDP),
			Flags:        RequireGPL,
			Args:         [5]ArgKind{ArgCtx, ArgScalar, ArgScalar, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:    "bpf_strncasecmp",
			Category: KfuncCall,
			Kfunc:    "bpf_strncasecmp",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgPtr, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strcasestr",
			Category: KfuncCall,
			Kfunc:    "bpf_strcasestr",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgPtr},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_strncasestr",
			Category: KfuncCall,
			Kfunc:    "bpf_strncasestr",
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgPtr, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bpf_stream_print_stack",
			Category: KfuncCall,
			Kfunc:    "bpf_stream_print_stack",
			Flags:    RequireGPL,
			Args:     [5]ArgKind{ArgScalar, ArgFlags},
			Ret:      RetErr,
		},
		{
			GoSym:    "bpf_timer_cancel_async",
			Category: KfuncCall,
			Kfunc:    "bpf_timer_cancel_async",
			Args:     [5]ArgKind{ArgPtr},
			Ret:      RetErr,
		},
		{
			GoSym:     "bpf_list_del",
			Category:  KfuncCall,
			Kfunc:     "bpf_list_del",
			Flags:     RequireGPL | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgTrusted},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "bpf_list_add",
			Category:  KfuncCall,
			Kfunc:     "bpf_list_add",
			Flags:     RequireGPL,
			Lifecycle: LifecycleRelease,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgTrusted, ArgTrusted, ArgPtr, ArgScalar},
			Ret:       RetErr,
		},
		{
			GoSym:     "bpf_list_is_first",
			Category:  KfuncCall,
			Kfunc:     "bpf_list_is_first",
			Flags:     RequireGPL | Pure,
			Lifecycle: LifecycleBorrow,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgPtr, ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_list_is_last",
			Category:  KfuncCall,
			Kfunc:     "bpf_list_is_last",
			Flags:     RequireGPL | Pure,
			Lifecycle: LifecycleBorrow,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgPtr, ArgTrusted},
			Ret:       RetBool,
		},
		{
			GoSym:     "bpf_list_is_empty",
			Category:  KfuncCall,
			Kfunc:     "bpf_list_is_empty",
			Flags:     RequireGPL | Pure,
			Lifecycle: LifecycleBorrow,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgPtr},
			Ret:       RetBool,
		},
		{
			GoSym:  "FnMapLookupElem",
			Helper: ba.FnMapLookupElem,
			Args:   [5]ArgKind{ArgMap, ArgKey},
			Ret:    RetPtrNull,
		},
		{
			GoSym:  "FnMapLookupPercpuElem",
			Helper: ba.FnMapLookupPercpuElem,
			Args:   [5]ArgKind{ArgMap, ArgKey, ArgScalar},
			Ret:    RetPtrNull,
		},
		{
			GoSym:  "FnMapUpdateElem",
			Helper: ba.FnMapUpdateElem,
			Args:   [5]ArgKind{ArgMap, ArgKey, ArgVal, ArgFlags},
			Ret:    RetErr,
		},
		{
			GoSym:  "FnMapDeleteElem",
			Helper: ba.FnMapDeleteElem,
			Args:   [5]ArgKind{ArgMap, ArgKey},
			Ret:    RetErr,
		},
		{
			GoSym:  "FnMapPushElem",
			Helper: ba.FnMapPushElem,
			Args:   [5]ArgKind{ArgMap, ArgVal, ArgFlags},
			Ret:    RetErr,
		},
		{
			GoSym:  "FnMapPopElem",
			Helper: ba.FnMapPopElem,
			Args:   [5]ArgKind{ArgMap, ArgVal},
			Ret:    RetErr,
		},
		{
			GoSym:  "FnMapPeekElem",
			Helper: ba.FnMapPeekElem,
			Args:   [5]ArgKind{ArgMap, ArgVal},
			Ret:    RetErr,
		},
		{
			GoSym:  "FnForEachMapElem",
			Helper: ba.FnForEachMapElem,
			Args:   [5]ArgKind{ArgMap, ArgFunc, ArgPtr, ArgFlags},
			Ret:    RetScalar,
		},
		{
			GoSym:     "(*sync.Mutex).Lock",
			Helper:    ba.FnSpinLock,
			Lifecycle: LifecycleAcquire,
			Resource:  ResSpinLock,
			Args:      [5]ArgKind{ArgPtr},
		},
		{
			GoSym:     "(*sync.Mutex).Unlock",
			Helper:    ba.FnSpinUnlock,
			Flags:     OpDestructive,
			Lifecycle: LifecycleRelease,
			Resource:  ResSpinLock,
			Args:      [5]ArgKind{ArgPtr},
		},
		{
			GoSym:     "FnTimerInit",
			Helper:    ba.FnTimerInit,
			Flags:     ForbidUnderLock,
			Lifecycle: LifecycleInitSlot,
			Args:      [5]ArgKind{ArgPtr, ArgMap, ArgFlags},
			Ret:       RetErr,
		},
		{
			GoSym:  "FnTimerSetCallback",
			Helper: ba.FnTimerSetCallback,
			Flags:  ForbidUnderLock,
			Args:   [5]ArgKind{ArgPtr, ArgFunc},
			Ret:    RetErr,
		},
		{
			GoSym:  "time.AfterFunc",
			Helper: ba.FnTimerStart,
			Flags:  ForbidUnderLock,
			Args:   [5]ArgKind{ArgPtr, ArgScalar, ArgFlags},
			Ret:    RetErr,
		},
		{
			GoSym:  "FnRingbufOutput",
			Helper: ba.FnRingbufOutput,
			Flags:  ForbidUnderLock,
			Args:   [5]ArgKind{ArgMap, ArgBuf, ArgBufSize, ArgFlags},
			Ret:    RetErr,
		},
		{
			GoSym:     "FnRingbufReserve",
			Helper:    ba.FnRingbufReserve,
			Flags:     ForbidUnderLock | OpRetNull,
			Lifecycle: LifecycleAcquire,
			Args:      [5]ArgKind{ArgMap, ArgBufSize, ArgFlags},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "FnRingbufSubmit",
			Helper:    ba.FnRingbufSubmit,
			Flags:     ForbidUnderLock | OpDestructive,
			Lifecycle: LifecycleRelease,
			Args:      [5]ArgKind{ArgPtr, ArgFlags},
		},
		{
			GoSym:     "FnRingbufDiscard",
			Helper:    ba.FnRingbufDiscard,
			Flags:     ForbidUnderLock | OpDestructive,
			Lifecycle: LifecycleRelease,
			Args:      [5]ArgKind{ArgPtr, ArgFlags},
		},
		{
			GoSym:  "FnPerfEventOutput",
			Helper: ba.FnPerfEventOutput,
			Flags:  ForbidUnderLock,
			Args:   [5]ArgKind{ArgCtx, ArgMap, ArgFlags, ArgBuf, ArgBufSize},
			Ret:    RetErr,
		},
		{
			GoSym:  "FnTailCall",
			Helper: ba.FnTailCall,
			Flags:  ForbidUnderLock,
			Args:   [5]ArgKind{ArgCtx, ArgMap, ArgScalar},
		},
		{
			GoSym:  "FnSendSignal",
			Helper: ba.FnSendSignal,
			Args:   [5]ArgKind{ArgScalar},
			Ret:    RetErr,
		},
		{
			GoSym:        "(*ruraq.XDP).Redirect",
			Helper:       ba.FnRedirect,
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT, eb.XDP),
			Args:         [5]ArgKind{ArgScalar, ArgFlags},
			Ret:          RetVerdict,
		},
		{
			GoSym:        "(*ruraq.TC).Redirect",
			Helper:       ba.FnRedirect,
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT),
			Args:         [5]ArgKind{ArgScalar, ArgFlags},
			Ret:          RetVerdict,
		},
		{
			GoSym:        "FnRedirectMap",
			Helper:       ba.FnRedirectMap,
			AllowedKinds: ProgTypeMask(eb.XDP),
			Args:         [5]ArgKind{ArgMap, ArgScalar, ArgFlags},
			Ret:          RetVerdict,
		},
		{
			GoSym:        "(*ruraq.SKSKB).Redirect",
			Helper:       ba.FnSkRedirectMap,
			AllowedKinds: ProgTypeMask(eb.SkSKB),
			Args:         [5]ArgKind{ArgCtx, ArgMap, ArgScalar, ArgFlags},
			Ret:          RetVerdict,
		},
		{
			GoSym:        "FnSkRedirectHash",
			Helper:       ba.FnSkRedirectHash,
			AllowedKinds: ProgTypeMask(eb.SkSKB),
			Args:         [5]ArgKind{ArgCtx, ArgMap, ArgKey, ArgFlags},
			Ret:          RetVerdict,
		},
		{
			GoSym:        "(*ruraq.SocketMessage).Redirect",
			Helper:       ba.FnMsgRedirectMap,
			AllowedKinds: ProgTypeMask(eb.SkMsg),
			Args:         [5]ArgKind{ArgCtx, ArgMap, ArgScalar, ArgFlags},
			Ret:          RetVerdict,
		},
		{
			GoSym:        "FnMsgRedirectHash",
			Helper:       ba.FnMsgRedirectHash,
			AllowedKinds: ProgTypeMask(eb.SkMsg),
			Args:         [5]ArgKind{ArgCtx, ArgMap, ArgKey, ArgFlags},
			Ret:          RetVerdict,
		},
		{
			GoSym:        "(*ruraq.XDP).AdjustHead",
			Helper:       ba.FnXdpAdjustHead,
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        InvalidatesPkt,
			Args:         [5]ArgKind{ArgCtx, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:        "(*ruraq.XDP).AdjustTail",
			Helper:       ba.FnXdpAdjustTail,
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        InvalidatesPkt,
			Args:         [5]ArgKind{ArgCtx, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:        "FnXdpAdjustMeta",
			Helper:       ba.FnXdpAdjustMeta,
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        InvalidatesPkt,
			Args:         [5]ArgKind{ArgCtx, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:        "FnXdpGetBuffLen",
			Helper:       ba.FnXdpGetBuffLen,
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "FnSkbStoreBytes",
			Helper:       ba.FnSkbStoreBytes,
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT, eb.LWTXmit),
			Flags:        InvalidatesPkt,
			Args:         [5]ArgKind{ArgCtx, ArgScalar, ArgBuf, ArgBufSize, ArgFlags},
			Ret:          RetErr,
		},
		{
			GoSym:        "FnSkbChangeTail",
			Helper:       ba.FnSkbChangeTail,
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT),
			Flags:        InvalidatesPkt,
			Args:         [5]ArgKind{ArgCtx, ArgScalar, ArgFlags},
			Ret:          RetErr,
		},
		{
			GoSym:     "FnKptrXchg",
			Helper:    ba.FnKptrXchg,
			Flags:     OpRetNull,
			Lifecycle: LifecycleAcquire,
			Resource:  ResKptr,
			Args:      [5]ArgKind{ArgPtr, ArgPtr},
			Ret:       RetPtrNull,
		},
		{
			GoSym:     "FnDynptrRead",
			Helper:    ba.FnDynptrRead,
			Lifecycle: LifecycleBorrow,
			Resource:  ResDynptr,
			Args:      [5]ArgKind{ArgBuf, ArgBufSize, ArgSlot, ArgScalar, ArgFlags},
			Ret:       RetErr,
		},
		{
			GoSym:  "ruraq.AttachCookie",
			Helper: ba.FnGetAttachCookie,
			Args:   [5]ArgKind{ArgCtx},
			Ret:    RetScalar,
		},
		{
			GoSym:  "ruraq.TracedFuncIP",
			Helper: ba.FnGetFuncIp,
			Args:   [5]ArgKind{ArgCtx},
			Ret:    RetScalar,
		},
		{
			GoSym:  "bpf_get_netns_cookie",
			Helper: ba.FnGetNetnsCookie,
			Args:   [5]ArgKind{ArgCtx},
			Ret:    RetScalar,
		},
		{
			GoSym:  "(*ruraq.SockOps).SockOpt",
			Helper: ba.FnGetsockopt,
			Args:   [5]ArgKind{ArgCtx, ArgScalar, ArgScalar, ArgBuf, ArgBufSize},
			Ret:    RetErr,
		},
		{
			GoSym:  "(*ruraq.SockOps).SetSockOpt",
			Helper: ba.FnSetsockopt,
			Args:   [5]ArgKind{ArgCtx, ArgScalar, ArgScalar, ArgBuf, ArgBufSize},
			Ret:    RetErr,
		},
		{
			GoSym:  "FnLoop",
			Helper: ba.FnLoop,
			Args:   [5]ArgKind{ArgScalar, ArgFlags, ArgFunc, ArgFlags},
			Ret:    RetScalar,
		},
		{
			GoSym:  "FnUserRingbufDrain",
			Helper: ba.FnUserRingbufDrain,
			Args:   [5]ArgKind{ArgMap, ArgFunc, ArgPtr, ArgFlags},
			Ret:    RetScalar,
		},
		{
			GoSym:  "FnDynptrData",
			Helper: ba.FnDynptrData,
			Args:   [5]ArgKind{ArgSlot, ArgScalar, ArgScalar},
			Ret:    RetPtrNull,
		},
		{
			GoSym:  "ruraq.TAITime",
			Helper: ba.FnKtimeGetTaiNs,
			Ret:    RetScalar,
		},
		{
			GoSym:  "FnStrtol",
			Helper: ba.FnStrtol,
			Args:   [5]ArgKind{ArgBuf, ArgBufSize, ArgFlags, ArgPtr},
			Ret:    RetScalar,
		},
		{
			GoSym:  "FnStrtoul",
			Helper: ba.FnStrtoul,
			Args:   [5]ArgKind{ArgBuf, ArgBufSize, ArgFlags, ArgPtr},
			Ret:    RetScalar,
		},
		{
			GoSym:  "FnStrncmp",
			Helper: ba.FnStrncmp,
			Args:   [5]ArgKind{ArgBuf, ArgBufSize, ArgPtr},
			Ret:    RetScalar,
		},
		{
			GoSym:  "G",
			Helper: ba.FnTraceVprintk,
			Args:   [5]ArgKind{ArgBuf, ArgBufSize, ArgPtr, ArgScalar},
			Ret:    RetErr,
		},
		{
			GoSym:  "(*ruraq.Task).ReadUser",
			Helper: ba.FnCopyFromUserTask,
			Flags:  RequireGPL | RequireSleepable | ForbidUnderLock,
			Args:   [5]ArgKind{ArgTrusted, ArgBuf, ArgBufSize, ArgPtr, ArgFlags},
			Ret:    RetErr,
		},
		{
			GoSym:  "G",
			Helper: ba.FnFindVma,
			Args:   [5]ArgKind{ArgTrusted, ArgScalar, ArgFunc, ArgPtr, ArgFlags},
			Ret:    RetErr,
		},
		{
			GoSym:  "G",
			Helper: ba.FnKallsymsLookupName,
			Args:   [5]ArgKind{ArgBuf, ArgBufSize, ArgFlags, ArgFlags},
			Ret:    RetErr,
		},
		{
			GoSym:  "G",
			Helper: ba.FnGetBranchSnapshot,
			Args:   [5]ArgKind{ArgBuf, ArgBufSize, ArgFlags},
			Ret:    RetScalar,
		},
		{
			GoSym:  "FnGetRetval",
			Helper: ba.FnGetRetval,
			Args:   [5]ArgKind{ArgCtx},
			Ret:    RetScalar,
		},
		{
			GoSym:  "FnSetRetval",
			Helper: ba.FnSetRetval,
			Args:   [5]ArgKind{ArgCtx, ArgScalar},
			Ret:    RetErr,
		},
		{
			GoSym:  "(*ruraq.Tracing).FuncArg",
			Helper: ba.FnGetFuncArg,
			Args:   [5]ArgKind{ArgCtx, ArgScalar, ArgPtr},
			Ret:    RetErr,
		},
		{
			GoSym:  "(*ruraq.Tracing).FuncRet",
			Helper: ba.FnGetFuncRet,
			Args:   [5]ArgKind{ArgCtx, ArgPtr},
			Ret:    RetErr,
		},
		{
			GoSym:  "(*ruraq.Tracing).FuncArgCount",
			Helper: ba.FnGetFuncArgCnt,
			Args:   [5]ArgKind{ArgCtx},
			Ret:    RetScalar,
		},
		{
			GoSym:  "FnSkcToUnixSock",
			Helper: ba.FnSkcToUnixSock,
			Args:   [5]ArgKind{ArgPtr},
			Ret:    RetPtrNull,
		},
		{
			GoSym:  "FnSkcToMptcpSock",
			Helper: ba.FnSkcToMptcpSock,
			Args:   [5]ArgKind{ArgPtr},
			Ret:    RetPtrNull,
		},
		{
			GoSym:  "GSL",
			Helper: ba.FnImaFileHash,
			Args:   [5]ArgKind{ArgPtr, ArgBuf, ArgBufSize},
			Ret:    RetScalar,
		},
		{
			GoSym:        "(*ruraq.XDP).Bytes",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.XDP),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetSlice,
		},
		{
			GoSym:        "(*ruraq.TC).Bytes",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetSlice,
		},
		{
			GoSym:        "(*ruraq.CgroupSKB).Bytes",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSKB),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetSlice,
		},
		{
			GoSym:        "(*ruraq.SocketFilter).Bytes",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.SocketFilter),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetSlice,
		},
		{
			GoSym:        "(*ruraq.LWT).Bytes",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.LWTIn, eb.LWTOut, eb.LWTXmit, eb.LWTSeg6Local),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetSlice,
		},
		{
			GoSym:        "(*ruraq.SKSKB).Bytes",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.SkSKB),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetSlice,
		},
		{
			GoSym:        "(*ruraq.SocketMessage).Bytes",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.SkMsg),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetSlice,
		},
		{
			GoSym:        "(*ruraq.ReusePort).Bytes",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.SkReuseport),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetSlice,
		},
		{
			GoSym:        "(*ruraq.FlowDissector).Bytes",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.Netfilter),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetSlice,
		},
		{
			GoSym:        "(*ruraq.SockOpt).Bytes",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockopt),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetSlice,
		},
		{
			GoSym:        "(*ruraq.SocketFilter).NetnsCookie",
			Helper:       ba.FnGetNetnsCookie,
			AllowedKinds: ProgTypeMask(eb.SocketFilter),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.CgroupSKB).NetnsCookie",
			Helper:       ba.FnGetNetnsCookie,
			AllowedKinds: ProgTypeMask(eb.CGroupSKB),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.TC).NetnsCookie",
			Helper:       ba.FnGetNetnsCookie,
			AllowedKinds: ProgTypeMask(eb.SchedCLS, eb.SchedACT),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.Sock).NetnsCookie",
			Helper:       ba.FnGetNetnsCookie,
			AllowedKinds: ProgTypeMask(eb.CGroupSock),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockAddr).NetnsCookie",
			Helper:       ba.FnGetNetnsCookie,
			AllowedKinds: ProgTypeMask(eb.CGroupSockAddr),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockOps).NetnsCookie",
			Helper:       ba.FnGetNetnsCookie,
			AllowedKinds: ProgTypeMask(eb.SockOps),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockOpt).NetnsCookie",
			Helper:       ba.FnGetNetnsCookie,
			AllowedKinds: ProgTypeMask(eb.CGroupSockopt),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SocketMessage).NetnsCookie",
			Helper:       ba.FnGetNetnsCookie,
			AllowedKinds: ProgTypeMask(eb.SkMsg),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SKSKB).NetnsCookie",
			Helper:       ba.FnGetNetnsCookie,
			AllowedKinds: ProgTypeMask(eb.SkSKB),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.Probe).Cookie",
			Helper:       ba.FnGetAttachCookie,
			AllowedKinds: ProgTypeMask(eb.Kprobe),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.Tracepoint).Cookie",
			Helper:       ba.FnGetAttachCookie,
			AllowedKinds: ProgTypeMask(eb.TracePoint),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.RawTracepoint).Cookie",
			Helper:       ba.FnGetAttachCookie,
			AllowedKinds: ProgTypeMask(eb.RawTracepoint, eb.RawTracepointWritable, eb.Tracing),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.PerfEvent).Cookie",
			Helper:       ba.FnGetAttachCookie,
			AllowedKinds: ProgTypeMask(eb.PerfEvent),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.Probe).FuncIP",
			Helper:       ba.FnGetFuncIp,
			AllowedKinds: ProgTypeMask(eb.Kprobe),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockOpt).SockOpt",
			Helper:       ba.FnGetsockopt,
			AllowedKinds: ProgTypeMask(eb.CGroupSockopt),
			Args:         [5]ArgKind{ArgCtx, ArgScalar, ArgScalar, ArgBuf, ArgBufSize},
			Ret:          RetErr,
		},
		{
			GoSym:        "(*ruraq.SockOpt).SetSockOpt",
			Helper:       ba.FnSetsockopt,
			AllowedKinds: ProgTypeMask(eb.CGroupSockopt),
			Args:         [5]ArgKind{ArgCtx, ArgScalar, ArgScalar, ArgBuf, ArgBufSize},
			Ret:          RetErr,
		},
		{
			GoSym:        "(*ruraq.Sock).Family",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSock),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.Sock).Type",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSock),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.Sock).Protocol",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSock),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockAddr).Family",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockAddr),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockAddr).Type",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockAddr),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockAddr).Protocol",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockAddr),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockOpt).Level",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockopt),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockOpt).Option",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockopt),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockOpt).RetVal",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockopt),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockOps).Operation",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.SockOps),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.SockOps).LocalPort",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.SockOps),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.CgroupDevice).Minor",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupDevice),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.Sysctl).Position",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSysctl),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.RetProbe).ReturnValue",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.Kprobe),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.PerfEvent).SamplePeriod",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.PerfEvent),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.LIRCMode2).Sample",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.LircMode2),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.XDP).ReadAt",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.XDP),
			Args:         [5]ArgKind{ArgCtx, ArgBuf, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:    "(*ruraq.Netfilter).ReadAt",
			Category: CtxField,
			Flags:    RequireGPL,
			Args:     [5]ArgKind{ArgCtx, ArgBuf, ArgScalar},
			Ret:      RetErr,
		},
		{
			GoSym:        "(*ruraq.BinaryParameters).ReadAt",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.LSM),
			Flags:        RequireGPL | RequireSleepable,
			Args:         [5]ArgKind{ArgTrusted, ArgBuf, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:        "(*ruraq.CgroupSKB).ReportCongestion",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSKB),
			Args:         [5]ArgKind{ArgCtx},
		},
		{
			GoSym:        "(*ruraq.FlowDissector).SetFlow",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.Netfilter),
			Args:         [5]ArgKind{ArgCtx, ArgScalar, ArgScalar, ArgStruct, ArgStruct},
		},
		{
			GoSym:        "(*ruraq.SockAddr).AddrPort",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockAddr),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetStruct,
		},
		{
			GoSym:        "(*ruraq.SockAddr).SetAddrPort",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockAddr),
			Args:         [5]ArgKind{ArgCtx, ArgStruct},
			Ret:          RetErr,
		},
		{
			GoSym:        "(*ruraq.SockAddr).BypassCap",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockAddr),
			Args:         [5]ArgKind{ArgCtx},
		},
		{
			GoSym:        "(*ruraq.SockOpt).SetBytes",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockopt),
			Args:         [5]ArgKind{ArgCtx, ArgBuf},
			Ret:          RetErr,
		},
		{
			GoSym:        "(*ruraq.SockOpt).SetRetVal",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.CGroupSockopt),
			Args:         [5]ArgKind{ArgCtx, ArgScalar},
			Ret:          RetErr,
		},
		{
			GoSym:        "(*ruraq.SocketLookup).AddrPort",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.FlowDissector),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetStruct,
		},
		{
			GoSym:        "(*ruraq.RawTracepoint).Arg",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.SkLookup),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx, ArgConst},
			Ret:          RetScalar,
		},
		{
			GoSym:        "(*ruraq.Probe).Registers",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.Kprobe),
			Flags:        Pure,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetPtr,
		},
		{
			GoSym:        "(*ruraq.TaskIter).Task",
			Category:     CtxField,
			AllowedKinds: ProgTypeMask(eb.RawTracepoint, eb.RawTracepointWritable),
			Flags:        Pure | OpRetNull,
			Args:         [5]ArgKind{ArgCtx},
			Ret:          RetPtrNull,
		},
		{
			GoSym:    "ruraq.FieldExists",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgConst},
			Ret:      RetBool,
		},
		{
			GoSym:    "ruraq.TypeMatches",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Ret:      RetBool,
		},
		{
			GoSym:    "ruraq.Arena.Alloc",
			Category: ISAIntrinsic,
			Flags:    RequireGPL | OpRetNull | OpArenaArg,
			Args:     [5]ArgKind{ArgArena},
			Ret:      RetPtrNull,
		},
		{
			GoSym:    "ruraq.CPUMap.Redirect",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgMap, ArgScalar, ArgScalar},
			Ret:      RetVerdict,
		},
		{
			GoSym:    "ruraq.XSKMap.Redirect",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgMap, ArgScalar, ArgScalar},
			Ret:      RetVerdict,
		},
		{
			GoSym:    "encoding/binary.BigEndian.Uint16",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "encoding/binary.BigEndian.Uint32",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "encoding/binary.BigEndian.Uint64",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "encoding/binary.LittleEndian.Uint16",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "encoding/binary.LittleEndian.Uint32",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "encoding/binary.LittleEndian.Uint64",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bytes.Equal",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetBool,
		},
		{
			GoSym:    "bytes.HasPrefix",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetBool,
		},
		{
			GoSym:    "bytes.HasSuffix",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetBool,
		},
		{
			GoSym:    "bytes.Contains",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetBool,
		},
		{
			GoSym:    "bytes.Compare",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bytes.Count",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bytes.IndexByte",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bytes.LastIndexByte",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "bytes.TrimRight",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetSlice,
		},
		{
			GoSym:    "strings.HasPrefix",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetBool,
		},
		{
			GoSym:    "strings.HasSuffix",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetBool,
		},
		{
			GoSym:    "strings.Contains",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetBool,
		},
		{
			GoSym:    "strings.IndexByte",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "strings.CutPrefix",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetStruct,
		},
		{
			GoSym:    "strings.CutSuffix",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetStruct,
		},
		{
			GoSym:    "internal/bytealg.Equal",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetBool,
		},
		{
			GoSym:    "internal/bytealg.Compare",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "internal/bytealg.Index",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "internal/bytealg.IndexString",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "internal/bytealg.Count",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "internal/bytealg.CountString",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "internal/bytealg.IndexByte",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "internal/bytealg.IndexByteString",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "internal/bytealg.LastIndexByte",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgBuf, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "internal/bytealg.MakeNoZero",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgScalar},
			Ret:      RetSlice,
		},
		{
			GoSym:    "math/rand/v2.Uint64",
			Category: ISAIntrinsic,
			Ret:      RetScalar,
		},
		{
			GoSym:    "math/rand/v2.Int32",
			Category: ISAIntrinsic,
			Ret:      RetScalar,
		},
		{
			GoSym:    "math/rand/v2.Int64",
			Category: ISAIntrinsic,
			Ret:      RetScalar,
		},
		{
			GoSym:    "math/rand/v2.IntN",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "math/rand/v2.UintN",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "math/rand/v2.Int32N",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "math/rand/v2.Uint32N",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "math/rand/v2.Int64N",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "math/rand/v2.Uint64N",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "time.Since",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgStruct},
			Ret:      RetScalar,
		},
		{
			GoSym:    "time.Time.Sub",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgStruct, ArgStruct},
			Ret:      RetScalar,
		},
		{
			GoSym:    "time.Time.Add",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgStruct, ArgScalar},
			Ret:      RetStruct,
		},
		{
			GoSym:    "time.Time.Before",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgStruct, ArgStruct},
			Ret:      RetBool,
		},
		{
			GoSym:    "time.Time.After",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgStruct, ArgStruct},
			Ret:      RetBool,
		},
		{
			GoSym:    "time.Time.Equal",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgStruct, ArgStruct},
			Ret:      RetBool,
		},
		{
			GoSym:    "time.Duration.Nanoseconds",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "time.Duration.Microseconds",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "time.Duration.Milliseconds",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "net/netip.MustParseAddr",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgConst},
			Ret:      RetStruct,
		},
		{
			GoSym:    "net/netip.MustParseAddrPort",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgConst},
			Ret:      RetStruct,
		},
		{
			GoSym:    "net/netip.MustParsePrefix",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgConst},
			Ret:      RetStruct,
		},
		{
			GoSym:    "net/netip.AddrFrom4",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgStruct},
			Ret:      RetStruct,
		},
		{
			GoSym:    "net/netip.AddrFrom16",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgStruct},
			Ret:      RetStruct,
		},
		{
			GoSym:    "net/netip.AddrPortFrom",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgStruct, ArgScalar},
			Ret:      RetStruct,
		},
		{
			GoSym:    "net/netip.PrefixFrom",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgStruct, ArgScalar},
			Ret:      RetStruct,
		},
		{
			GoSym:    "hash/fnv.New32a",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Ret:      RetStruct,
		},
		{
			GoSym:    "hash/fnv.New64a",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Ret:      RetStruct,
		},
		{
			GoSym:    "hash/maphash.Comparable",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgScalar, ArgVal},
			Ret:      RetScalar,
		},
		{
			GoSym:    "hash/maphash.WriteComparable",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgPtr, ArgVal},
		},
		{
			GoSym:    "hash/maphash.runtime_rand",
			Category: ISAIntrinsic,
			Ret:      RetScalar,
		},
		{
			GoSym:    "hash/maphash.runtime_memhash",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr, ArgScalar, ArgScalar},
			Ret:      RetScalar,
		},
		{
			GoSym:    "unique.Make",
			Category: ISAIntrinsic,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgVal},
			Ret:      RetStruct,
		},
		{
			GoSym:    "maps.All",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgMap},
			Ret:      RetStruct,
		},
		{
			GoSym:    "maps.Keys",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgMap},
			Ret:      RetStruct,
		},
		{
			GoSym:    "maps.Values",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgMap},
			Ret:      RetStruct,
		},
		{
			GoSym:    "log/slog.Debug",
			Category: ISAIntrinsic,
			Flags:    ForbidUnderLock,
			Args:     [5]ArgKind{ArgBuf},
		},
		{
			GoSym:    "log/slog.Info",
			Category: ISAIntrinsic,
			Flags:    ForbidUnderLock,
			Args:     [5]ArgKind{ArgBuf},
		},
		{
			GoSym:    "log/slog.Warn",
			Category: ISAIntrinsic,
			Flags:    ForbidUnderLock,
			Args:     [5]ArgKind{ArgBuf},
		},
		{
			GoSym:    "log/slog.Error",
			Category: ISAIntrinsic,
			Flags:    ForbidUnderLock,
			Args:     [5]ArgKind{ArgBuf},
		},
		{
			GoSym:    "log/slog.Log",
			Category: ISAIntrinsic,
			Flags:    ForbidUnderLock,
			Args:     [5]ArgKind{ArgCtx, ArgScalar, ArgBuf},
		},
		{
			GoSym:    "log/slog.LogAttrs",
			Category: ISAIntrinsic,
			Flags:    ForbidUnderLock,
			Args:     [5]ArgKind{ArgCtx, ArgScalar, ArgBuf},
		},
		{
			GoSym:    "crypto/internal/fips140/subtle.XORBytes",
			Category: ISAIntrinsic,
			Args:     [5]ArgKind{ArgBuf, ArgBuf, ArgBuf},
			Ret:      RetScalar,
		},
		{
			GoSym:    "context.Background",
			Category: EnvZero,
			Flags:    Pure,
			Ret:      RetStruct,
		},
		{
			GoSym:    "context.TODO",
			Category: EnvZero,
			Flags:    Pure,
			Ret:      RetStruct,
		},
		{
			GoSym:    "runtime.KeepAlive",
			Category: EnvZero,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgVal},
		},
		{
			GoSym:    "internal/abi.Escape",
			Category: EnvZero,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgVal},
			Ret:      RetScalar,
		},
		{
			GoSym:    "internal/abi.NoEscape",
			Category: EnvZero,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr},
			Ret:      RetPtr,
		},
		{
			GoSym:    "weak.runtime_registerWeakPointer",
			Category: EnvZero,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr},
			Ret:      RetPtr,
		},
		{
			GoSym:    "weak.runtime_makeStrongFromWeak",
			Category: EnvZero,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr},
			Ret:      RetPtr,
		},
		{
			GoSym:    "log/slog.New",
			Category: EnvZero,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr},
			Ret:      RetPtr,
		},
		{
			GoSym:    "runtime/secret.Enabled",
			Category: EnvZero,
			Flags:    Pure,
			Ret:      RetBool,
		},
		{
			GoSym:    "runtime/secret.Do",
			Category: EnvZero,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgFunc},
		},
		{
			GoSym:    "log/slog.SetDefault",
			Category: EnvZero,
			Flags:    Pure,
			Args:     [5]ArgKind{ArgPtr},
		},
	}
}

func OpSpecs() []OpSpec { return slices.Clone(opSpecTable) }

func LookupOpSpec(s string) (OpSpec, bool) {
	if s == "" {
		return OpSpec{}, false
	}
	if op, ok := findSpec(opSpecTable, func(o OpSpec) bool { return o.GoSym == s }); ok {
		return op, true
	}
	return findSpec(opSpecTable, func(o OpSpec) bool { return o.Kfunc == s })
}

func LookupOpByKfunc(n string) (OpSpec, bool) {
	if n == "" {
		return OpSpec{}, false
	}
	return findSpec(opSpecTable, func(o OpSpec) bool { return o.Category == KfuncCall && o.Kfunc == n })
}

func LookupOpByHelper(fn ba.BuiltinFunc) (OpSpec, bool) {
	if fn == 0 {
		return OpSpec{}, false
	}
	return findSpec(opSpecTable, func(o OpSpec) bool { return o.Category == HelperCall && o.Helper == fn })
}

const (
	KfAcquire KfuncFlag = 1 << iota
	KfRelease
	KfRetNull
	KfSleepable
	KfRCU
)

const (
	KfuncOwnershipNone KfuncOwnershipEffect = iota
	KfuncOwnershipAcquire
	KfuncOwnershipBorrow
	KfuncOwnershipRelease
	KfuncOwnershipInitSlot
	KfuncOwnershipReleaseSlot
)

const (
	KernelCallHelper KernelCallKind = iota
	KernelCallKfunc
)

const (
	OwnershipNone ResourceOwnership = iota
	OwnershipAcquire
	OwnershipRelease
	OwnershipTrustedArg
)

const (
	CallSleepable KernelCallFlag = 1 << iota
	CallRCU
	CallDestructive
	CallNullableReturn
	CallInvalidatesPacket
	CallArenaArg
)

type (
	MemoryEffects        struct{ WritePacket bool }
	KfuncExecutionPolicy struct {
		AllowedKinds     []eb.ProgramType
		AllowedHooks     []string
		RequireSleepable bool
		ForbiddenHooks   []string
		ForbidInRCU      bool
	}
	KernelResourceContract struct {
		GoTypeName, BTFStructName  string
		KernelManaged, StackOnly   bool
		KptrSupported              bool
		AcquireKfunc, ReleaseKfunc string
		RequiresRCUOnKptrAcq       bool
		OpaqueNonAllocatable       bool
		ABIVariant                 string
	}
	KernelOperationContract struct {
		Symbol, Resource               string
		Flags                          KfuncFlag
		Ownership                      KfuncOwnershipEffect
		MemoryEffect                   string
		Execution                      KfuncExecutionPolicy
		RequiresGPL, RequiresKernelBTF bool
		ParamCount                     int
		ReturnsPointer, ReturnsVoid    bool
		ABIVariant                     string
	}
	KernelCallSpec struct {
		GoReceiver string                  `json:"goReceiver,omitempty"`
		GoName     string                  `json:"goName"`
		Kind       KernelCallKind          `json:"kind"`
		Helper     ba.BuiltinFunc          `json:"helper,omitempty"`
		BTFSymbol  string                  `json:"btfSymbol,omitempty"`
		Ownership  ResourceOwnership       `json:"ownership"`
		Resource   string                  `json:"resource,omitempty"`
		ReleaseBy  string                  `json:"releaseBy,omitempty"`
		Flags      KernelCallFlag          `json:"flags,omitempty"`
		Effects    MemoryEffects           `json:"-"`
		Programs   []eb.ProgramType        `json:"programs,omitempty"`
		ResultKind types.BasicKind         `json:"resultKind,omitempty"`
		Operation  KernelOperationContract `json:"-"`
	}
)

func (s KernelCallSpec) MarshalJSON() ([]byte, error) {
	k, h := "helper", s.Helper.String()
	if s.Kind == KernelCallKfunc {
		k, h = "kfunc", ""
	}
	var fl []string
	for i, n := range [6]string{"sleepable", "rcu", "destructive", "nullable-return", "invalidates-packet", "arena-argument"} {
		if s.Flags&(1<<i) != 0 {
			fl = append(fl, n)
		}
	}
	pr := make([]string, len(s.Programs))
	for i, p := range s.Programs {
		pr[i] = p.String()
	}
	return json.Marshal(map[string]any{
		"goReceiver": s.GoReceiver, "goName": s.GoName, "kind": k, "helper": h, "btfSymbol": s.BTFSymbol,
		"ownership": [4]string{"none", "acquire", "release", "trusted-argument"}[s.Ownership],
		"resource":  s.Resource, "releaseBy": s.ReleaseBy, "flags": fl, "programs": pr,
	})
}

var kernelResourceCatalog = map[string]KernelResourceContract{
	"Task":          {"Task", "task_struct", true, false, true, "bpf_task_acquire", "bpf_task_release", false, false, "linux-task-v1"},
	"Cgroup":        {"Cgroup", "cgroup", true, false, true, "bpf_cgroup_acquire", "bpf_cgroup_release", false, false, "bpf-cgroup-v1"},
	"Cpumask":       {"Cpumask", "bpf_cpumask", true, false, true, "bpf_cpumask_acquire", "bpf_cpumask_release", false, false, "bpf-cpumask-v1"},
	"KernelSocket":  {"KernelSocket", "bpf_ksock", true, false, true, "bpf_ksock_acquire", "bpf_ksock_release", true, true, "bpf-ksock-v1"},
	"fileDynptr":    {"fileDynptr", "bpf_dynptr", true, true, false, "", "bpf_dynptr_file_discard", false, true, "bpf-file-dynptr-v1"},
	"iterNum":       {"iterNum", BPFIterNumStructName, true, true, false, "", BPFIterNumDestroyKfunc, false, true, "bpf-iter-num-v1"},
	"Key":           {"Key", "bpf_key", true, false, false, "", "bpf_key_put", false, false, "bpf-key-v1"},
	"Conntrack":     {"Conntrack", "nf_conn", true, false, false, "", "bpf_ct_release", false, false, "bpf-conntrack-v1"},
	"iterTask":      {"iterTask", "bpf_iter_task", true, true, false, "", "bpf_iter_task_destroy", false, true, "bpf-iter-task-v1"},
	"iterTaskVMA":   {"iterTaskVMA", "bpf_iter_task_vma", true, true, false, "", "bpf_iter_task_vma_destroy", false, true, "bpf-iter-task-vma-v1"},
	"iterCSS":       {"iterCSS", "bpf_iter_css", true, true, false, "", "bpf_iter_css_destroy", false, true, "bpf-iter-css-v1"},
	"iterCSSTask":   {"iterCSSTask", "bpf_iter_css_task", true, true, false, "", "bpf_iter_css_task_destroy", false, true, "bpf-iter-css-task-v1"},
	"iterBits":      {"iterBits", "bpf_iter_bits", true, true, false, "", "bpf_iter_bits_destroy", false, true, "bpf-iter-bits-v1"},
	"CryptoCtx":     {"CryptoCtx", "bpf_crypto_ctx", true, false, true, "bpf_crypto_ctx_acquire", "bpf_crypto_ctx_release", false, false, "bpf-crypto-v1"},
	"XfrmState":     {"XfrmState", "xfrm_state", true, false, false, "", "bpf_xdp_xfrm_state_release", false, false, "bpf-xfrm-v1"},
	"Preempt":       {"Preempt", "", true, false, false, "", "bpf_preempt_enable", false, false, "bpf-preempt-v1"},
	"TaskWork":      {"TaskWork", "bpf_task_work", true, true, false, "", "", false, false, "bpf-task-work-v1"},
	"LocalIRQ":      {"LocalIRQ", "", true, true, false, "", "bpf_local_irq_restore", false, false, "bpf-local-irq-v1"},
	"iterKmemCache": {"iterKmemCache", "bpf_iter_kmem_cache", true, true, false, "", "bpf_iter_kmem_cache_destroy", false, true, "bpf-iter-kmem-cache-v1"},
	"iterDMABuf":    {"iterDMABuf", "bpf_iter_dmabuf", true, true, false, "", "bpf_iter_dmabuf_destroy", false, true, "bpf-iter-dmabuf-v1"},
}

var kernelCallTable = buildKernelCallTable()

func buildKernelCallTable() []KernelCallSpec {
	sy, ls, fb := eb.Syscall, eb.LSM, []string{"socket_sendmsg"}
	execs := [5]KfuncExecutionPolicy{
		{},
		{[]eb.ProgramType{sy}, nil, true, fb, true},
		{[]eb.ProgramType{sy, ls}, nil, false, fb, false},
		{[]eb.ProgramType{sy, ls}, nil, true, fb, true},
		{[]eb.ProgramType{ls}, []string{"bprm_check_security"}, true, nil, true},
	}
	opM := map[string][2]string{}
	for it := range st.FieldsSeq("task_acquire:read_trusted_ref:0 task_release:consume_owned_ref:0 rcu_read_lock:enter_rcu_read:0 rcu_read_unlock:exit_rcu_read:0 ksock_create:read_opts_write_errno:1 ksock_connect:read_addr_union:1 ksock_acquire:read_protected_ref:2 ksock_send:read_payload_buffer:3 ksock_sendto:read_payload_and_addr:3 ksock_release:consume_owned_ref:2 dynptr_from_file:init_file_dynptr_slot:4 dynptr_file_discard:consume_file_dynptr_slot:4 iter_num_new:init_iter_num_slot:0 iter_num_next:advance_iter_num_slot:0 iter_num_destroy:consume_iter_num_slot:0") {
		p := st.Split(it, ":")
		opM["bpf_"+p[0]] = [2]string{p[1], p[2]}
	}
	resN := [25]string{"", "Task", "object", "arena_allocation", "resource_spin_lock", "fileDynptr", "iterNum", "workqueue", "KernelSocket", "Key", "Conntrack", "Cgroup", "Cpumask", "iterTask", "iterTaskVMA", "iterCSS", "iterCSSTask", "iterBits", "CryptoCtx", "XfrmState", "Preempt", "TaskWork", "LocalIRQ", "iterKmemCache", "iterDMABuf"}
	relBy := map[string]string{
		"bpf_obj_new_impl":          "bpf_obj_drop_impl",
		"bpf_arena_alloc_pages":     "bpf_arena_free_pages",
		"bpf_res_spin_lock_irqsave": "bpf_res_spin_unlock_irqrestore",
		"bpf_lookup_user_key":       "bpf_key_put",
		"bpf_lookup_system_key":     "bpf_key_put",
		"bpf_xdp_ct_lookup":         "bpf_ct_release",
		"bpf_xdp_ct_alloc":          "bpf_ct_release",
		"bpf_skb_ct_lookup":         "bpf_ct_release",
		"bpf_skb_ct_alloc":          "bpf_ct_release",
		"bpf_ct_insert_entry":       "bpf_ct_release",
		"bpf_cgroup_from_id":        "bpf_cgroup_release",
		"bpf_cgroup_acquire":        "bpf_cgroup_release",
		"bpf_cpumask_create":        "bpf_cpumask_release",
		"bpf_cpumask_acquire":       "bpf_cpumask_release",
		"bpf_cpumask_kptr_get":      "bpf_cpumask_release",
		"bpf_rbtree_remove":         "bpf_obj_drop_impl",
		"bpf_list_pop_front":        "bpf_obj_drop_impl",
		"bpf_list_pop_back":         "bpf_obj_drop_impl",
		"bpf_list_del":              "bpf_obj_drop_impl",
		"bpf_refcount_acquire_impl": "bpf_obj_drop_impl",
		"bpf_crypto_ctx_create":     "bpf_crypto_ctx_release",
		"bpf_crypto_ctx_acquire":    "bpf_crypto_ctx_release",
		"bpf_xdp_get_xfrm_state":    "bpf_xdp_xfrm_state_release",
		"bpf_preempt_disable":       "bpf_preempt_enable",
		"bpf_task_from_vpid":        "bpf_task_release",
		"bpf_local_irq_save":        "bpf_local_irq_restore",
	}
	seenH := map[ba.BuiltinFunc]bool{}
	var specs []KernelCallSpec
	for _, op := range opSpecTable {
		if op.Category == KfuncCall {
			s := KernelCallSpec{GoName: op.Kfunc, Kind: KernelCallKfunc, BTFSymbol: op.Kfunc, Resource: resN[op.Resource]}
			for i, b := range [6]OpFlags{RequireSleepable, OpRCU, OpDestructive, OpRetNull, InvalidatesPkt, OpArenaArg} {
				if op.Flags&b != 0 {
					s.Flags |= 1 << uint(i)
				}
			}
			if m, ok := opM[op.Kfunc]; ok {
				kfl := [6]KfuncFlag{0, KfAcquire, 0, KfRelease, 0, KfRelease}[op.Lifecycle]
				for i, b := range [3]OpFlags{OpRetNull, RequireSleepable, OpRCU} {
					if op.Flags&b != 0 {
						kfl |= KfRetNull << uint(i)
					}
				}
				pc, abi := 0, "linux-rcu-v1"
				for _, a := range op.Args {
					if a != ArgNone {
						pc++
					}
				}
				if r, ok := kernelResourceCatalog[s.Resource]; ok {
					abi = r.ABIVariant
				}
				ex, ko := execs[m[1][0]-'0'], KfuncOwnershipEffect(op.Lifecycle)
				s.Programs = slices.Clone(ex.AllowedKinds)
				s.Operation = KernelOperationContract{
					Symbol:            op.Kfunc,
					Resource:          s.Resource,
					Flags:             kfl,
					Ownership:         ko,
					MemoryEffect:      m[0],
					Execution:         ex,
					RequiresGPL:       true,
					RequiresKernelBTF: true,
					ParamCount:        pc,
					ReturnsPointer:    op.Ret == RetPtr || op.Ret == RetPtrNull,
					ReturnsVoid:       op.Ret == RetVoid,
					ABIVariant:        abi,
				}
				s.Ownership = [6]ResourceOwnership{0, OwnershipAcquire, OwnershipTrustedArg, OwnershipRelease, OwnershipTrustedArg, OwnershipRelease}[ko]
				if s.Ownership == OwnershipAcquire {
					s.ReleaseBy = kernelResourceCatalog[s.Resource].ReleaseKfunc
				} else if s.Ownership == OwnershipRelease {
					s.Flags |= CallDestructive
				}
			} else {
				if op.Kfunc == "bpf_dynptr_from_xdp" {
					s.Resource = "xdp_dynptr"
				} else if op.Kfunc == "bpf_dynptr_from_skb" {
					s.Resource = "skb_dynptr"
				}
				s.ReleaseBy, s.Ownership = relBy[op.Kfunc], [6]ResourceOwnership{0, OwnershipAcquire, 0, OwnershipRelease}[op.Lifecycle]
			}
			specs = append(specs, s)
		} else if op.Category == HelperCall && !seenH[op.Helper] {
			seenH[op.Helper] = true
			s := KernelCallSpec{GoName: op.Helper.String(), Kind: KernelCallHelper, Helper: op.Helper}
			switch op.Helper {
			case ba.FnGetSmpProcessorId:
				s.GoName, s.ResultKind = "CurrentCPU", types.Uint32
			case ba.FnGetCurrentCgroupId:
				s.GoName, s.ResultKind = "CurrentCgroupID", types.Uint64
			case ba.FnGetAttachCookie:
				s.GoName, s.ResultKind = "AttachCookie", types.Uint64
			case ba.FnGetFuncIp:
				s.GoName, s.ResultKind = "TracedFuncIP", types.Uintptr
			case ba.FnXdpAdjustHead:
				s.GoReceiver, s.GoName, s.Flags, s.Effects = "XDP", "AdjustHead", CallInvalidatesPacket, MemoryEffects{true}
			case ba.FnXdpAdjustTail:
				s.GoReceiver, s.GoName, s.Flags, s.Effects = "XDP", "AdjustTail", CallInvalidatesPacket, MemoryEffects{true}
			}
			specs = append(specs, s)
		}
	}
	return specs
}

func KernelCallSpecs() []KernelCallSpec { return slices.Clone(kernelCallTable) }

func LookupKernelCallByHelper(h ba.BuiltinFunc) (KernelCallSpec, bool) {
	return findSpec(kernelCallTable, func(c KernelCallSpec) bool { return c.Kind == KernelCallHelper && c.Helper == h })
}

func LookupKernelCallByName(n string) (KernelCallSpec, bool) {
	if n == "" {
		return KernelCallSpec{}, false
	}
	return findSpec(kernelCallTable, func(c KernelCallSpec) bool { return c.GoName == n || c.BTFSymbol == n })
}

func LookupKernelCallByGoName(r, n string) (KernelCallSpec, bool) {
	return findSpec(kernelCallTable, func(c KernelCallSpec) bool { return c.GoReceiver == r && c.GoName == n })
}

func LookupKernelCallByBTF(s string) (KernelCallSpec, bool) {
	return findSpec(kernelCallTable, func(c KernelCallSpec) bool { return c.Kind == KernelCallKfunc && c.BTFSymbol == s })
}

func LookupKernelResourceContract(n string) (KernelResourceContract, bool) {
	c, ok := kernelResourceCatalog[n]
	return c, ok
}

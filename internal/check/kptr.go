// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Linear ownership state machine
//
// Ownership analysis tracks acquired kernel references, borrowed references, object
// allocations, kptr slots, tasks, and sockets across every return path. Owned kernel
// handles from [ruraq.Task.Acquire], [ruraq.Arena.Alloc], and [ruraq.Arena.AllocPages]
// follow a strict per-path ownership state machine enforced before lowering.
//
// Allocation creates a nullable handle. A nil check moves the nil branch to done and
// the non-nil branch to live. Field access keeps a handle live. [ruraq.Task.Close] and
// [ruraq.Arena.Free] move it to done.
//
// Exiting a function with a handle in nullable or live state, dereferencing in
// nullable state, or releasing a handle in done state fails compilation with cannot
// be proven safe.
//
// # Opaque Kptr slots
//
// [atomic.Pointer] represents a persistent BPF referenced-kptr slot when used at
// package scope or as a top-level field in a supported map value. Package-level
// zero-initialized var Slot atomic.Pointer[T] lowers to a one-entry
// BPF_MAP_TYPE_ARRAY with a BTF kptr-tagged pointer field. Top-level
// atomic.Pointer[T] fields in supported hash or array map values share the same
// canonical slot operations:
//
//   - [atomic.Pointer.Load] obtains an independently owned reference via
//     the resource's registered acquire kfunc (entering and leaving an RCU read-side
//     critical section when required in sleepable contexts), returning nil when the
//     slot is empty or acquisition fails.
//   - [atomic.Pointer.Swap] atomically exchanges the slot via bpf_kptr_xchg,
//     consuming the new value and returning the previous owned pointer.
//   - [atomic.Pointer.Store] exchanges the reference and releases any
//     non-nil previous reference using the resource's release kfunc; passing
//     nil clears and releases the slot, and passing a local allocation
//     allocates a kernel object via bpf_obj_new.
//
// Value copies and local stack atomic.Pointer kptr variables are rejected.
//
// A package-level var Transport atomic.Pointer[net.UDPConn] lowers to a
// deterministic one-entry BPF_MAP_TYPE_ARRAY named Transport with a kptr-tagged
// struct bpf_ksock BTF member. Generated bpf2go bindings expose Transport as an
// ordinary *[ebpf.Map] handle that userspace may pin, share across objects, or close
// without exposing kernel pointer layouts.
//
//	type Entry struct{ Tag uint32 }
//	type Slot struct{ Ref atomic.Pointer[Entry] }
//
//	var slots [1]Slot
//
//	func ReplaceEntry(tag uint32) {
//		(&slots[0]).Ref.Store(&Entry{Tag: tag})
//	}
//
//	func ClearEntry() {
//		(&slots[0]).Ref.Store(nil)
//	}
//
// # Kernel sockets and opaque hook projections
//
// [net.UDPConn] created via [net.DialUDP] maps to Linux struct bpf_ksock
// (introduced in Linux 7.3) via compiler-owned //ruraq:kfunc contracts
// (bpf_ksock_create, bpf_ksock_connect, bpf_ksock_acquire, bpf_ksock_send,
// bpf_ksock_release). [net.DialUDP] requires a sleepable SYSCALL contract.
// [net.UDPConn.Write] satisfies [io.Writer] for statically resolved calls.
// [net.UDPConn.Close] releases one owned reference and works with defer.
//
// [ruraq.Socket] (struct socket), [unix.RawSockaddr] (struct sockaddr), and
// [ruraq.BinaryParameters] (struct linux_binprm) are opaque, non-allocatable hook
// argument projections for typed LSM contracts such as //ruraq:section
// lsm.s/socket_bind and //ruraq:section lsm.s/bprm_check_security.
//
// # Executable file reader
//
// In //ruraq:section lsm.s/bprm_check_security, [ruraq.BinaryParameters]
// implements [io.ReaderAt] directly for the executable struct file associated
// with bprm. The reader is non-owning, cannot escape the hook invocation, and is
// resolved statically through closed-world interface specialization across local
// aliases, homogeneous phis, and shared Go packages accepting [io.ReaderAt].
//
// Each ReadAt(p []byte, off int64) (int, error) call requires a proven live, writable,
// statically bounded destination slice, validates signed 64-bit offsets and readable
// regular-file metadata via CO-RE (linux_binprm.file, file.f_mode, file.f_inode,
// inode.i_mode, inode.i_size), allocates a dedicated 16-byte 8-byte-aligned stack
// struct bpf_dynptr slot, invokes bpf_dynptr_from_file, reads via bpf_dynptr_read
// (FnDynptrRead), and unconditionally invokes bpf_dynptr_file_discard on every path
// after initialization (including constructor errors). Pre-initialization failures (off
// < 0, nil file payload, zero-length read, unreadable or non-regular file, off >=
// i_size) return without invoking bpf_dynptr_from_file or bpf_dynptr_file_discard.
//
// Ordinary Go packages written against [io.ReaderAt] (such as executable header or
// magic inspectors) can be imported both by host Go binaries (passing *[os.File] or
// *bytes.Reader) and by //ruraq:section lsm.s/bprm_check_security programs (passing
// bprm.File()). No BPF-specific imports or build tags are required in the shared
// package. The generated BPF ELF records lsm.s/bprm_check_security with
// BPF_F_SLEEPABLE, CO-RE field relocations, and external kfunc relocations so standard
// bpf2go bindings and link.AttachLSM load and attach the program without manual
// metadata.
//
// # Borrowed tasks
//
// On task-aware hooks, ctx.Task() returns a borrowed read-only *[ruraq.Task] backed by
// task_struct BTF identity and CO-RE relocations (requiring a GPL-compatible license;
// controlled by Options.EnableCORE in the compiler API). ctx.PID() reports the process
// ID (TGID), while ctx.TID() reports
// the thread ID (PID). XDP and Netfilter contexts omit task identity methods. Mutation,
// escapes, and unsafe conversions of borrowed references are rejected.
//
// # Arena memory
//
// [ruraq.Arena] provides explicit BPF arena memory backed by Linux BPF arena kfuncs.
// [ruraq.Arena.Alloc], [ruraq.Arena.AllocPages], and [ruraq.Arena.Free] track the
// allocation's originating arena, statically bounded size, and page count so a release
// cannot target another resource. Defer Free after checking the allocation for nil.
//
// Lowering emits the Linux arena address-space cast (MOV64 with offset = 1) after the
// nil check.
//
// Implementation restriction: because some loaders strip this reserved offset when
// re-marshaling instructions, arena entries must be compiled with CompileObject and
// loaded from raw ELF bytes.
package check

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
)

type kptrMethodKind uint8

const (
	kptrMethodNone kptrMethodKind = iota
	kptrMethodAcquire
	kptrMethodStore
	kptrMethodSwap
	kptrMethodSet
	kptrMethodClear
)

type objectCallee struct {
	PkgPath    string
	Name       string
	OriginName string
	Signature  *types.Signature
	Object     *types.Func
	TypeArgs   []types.Type
}

func objectCalleeForCall(module *ModuleIR, function *FunctionIR, instruction *InstructionIR) objectCallee {
	if instruction == nil || instruction.Call == nil {
		return objectCallee{}
	}
	call := instruction.Call
	if call.StaticExt != nil {
		originName := call.StaticExt.Name
		if call.StaticExt.Origin != nil {
			originName = call.StaticExt.Origin.Name
		}
		return objectCallee{
			PkgPath: call.StaticExt.PkgPath, Name: call.StaticExt.Name, OriginName: originName,
			Signature: call.StaticExt.Signature, Object: call.StaticExt.Object,
			TypeArgs: call.StaticExt.TypeArgs,
		}
	}
	if callee := call.StaticCallee; callee != nil {
		originName := callee.Name
		if callee.Origin != nil {
			originName = callee.Origin.Name
		}
		return objectCallee{PkgPath: callee.PkgPath, Name: callee.Name, OriginName: originName, Signature: callee.Signature, Object: callee.Object, TypeArgs: callee.TypeArgs}
	}
	if call.IsInvoke && call.Method != nil {
		if receiverType := objectConcreteType(module, function, call.Value, make(map[ValueID]bool)); receiverType != nil {
			object, _, _ := types.LookupFieldOrMethod(receiverType, true, nil, call.Method.Name())
			if method, ok := object.(*types.Func); ok {
				return objectCallee{PkgPath: objectPackagePath(method), Name: method.Name(), OriginName: method.Name(), Signature: method.Signature(), Object: method}
			}
		}
		return objectCallee{Name: call.Method.Name(), OriginName: call.Method.Name(), Signature: call.Method.Signature(), Object: call.Method, PkgPath: objectPackagePath(call.Method)}
	}
	return objectCallee{}
}

func objectPackagePath(function *types.Func) string {
	if function == nil || function.Pkg() == nil {
		return ""
	}
	return function.Pkg().Path()
}

func objectConcreteType(module *ModuleIR, function *FunctionIR, id ValueID, seen map[ValueID]bool) types.Type {
	if function == nil || id == NoValue || seen[id] {
		return nil
	}
	seen[id] = true
	defer delete(seen, id)
	value := function.Value(id)
	if value == nil {
		return nil
	}
	if value.Kind == ValParam && module != nil {
		if concrete := module.InterfaceParamIR[value]; concrete != nil {
			return concrete
		}
	}
	if value.Def != nil {
		switch value.Def.Operation {
		case IROpMakeInterface, IROpChangeInterface, IROpChangeType:
			if len(value.Def.Args) != 0 {
				if concrete := function.Value(value.Def.Args[0]); concrete != nil {
					return concrete.Type
				}
			}
		case IROpCall:
			callee := objectCalleeForCall(module, function, value.Def)
			if isObjectBinaryFile(callee, callee.PkgPath) && callee.Object != nil && callee.Object.Pkg() != nil {
				if kernelFile := callee.Object.Pkg().Scope().Lookup("kernelFile"); kernelFile != nil {
					return types.NewPointer(kernelFile.Type())
				}
			}
		case IROpUnOp:
			if value.Def.Token == token.MUL && len(value.Def.Args) != 0 {
				storage := function.Value(value.Def.Args[0])
				if storage != nil && storage.Def != nil && storage.Def.Operation == IROpAlloc && !storage.Def.Heap {
					var concrete types.Type
					for _, user := range storage.Users {
						if user.Operation != IROpStore || len(user.Args) < 2 || user.Args[0] != storage.ID {
							continue
						}
						stored := function.Value(user.Args[1])
						if stored != nil && stored.IsNil() {
							continue
						}
						candidate := objectConcreteType(module, function, user.Args[1], seen)
						if candidate == nil || concrete != nil && !types.Identical(types.Unalias(concrete), types.Unalias(candidate)) {
							return nil
						}
						concrete = candidate
					}
					if concrete != nil {
						return concrete
					}
				}
			}
		case IROpPhi:
			var concrete types.Type
			for _, edge := range value.Def.PhiEdges {
				candidate := objectConcreteType(module, function, edge.Value, seen)
				if candidate == nil {
					return nil
				}
				if concrete == nil {
					concrete = candidate
				} else if !types.Identical(types.Unalias(concrete), types.Unalias(candidate)) {
					return nil
				}
			}
			if concrete != nil {
				return concrete
			}
		}
	}
	if _, ok := types.Unalias(value.Type).Underlying().(*types.Interface); ok {
		return nil
	}
	return value.Type
}

func resolveKptrMethodIR(function objectCallee, packagePath string) (kptrMethodKind, types.Type, bool) {
	if function.Name == "" || function.PkgPath != "sync/atomic" || function.Signature == nil || function.Signature.Recv() == nil {
		return kptrMethodNone, nil, false
	}
	recvPtr, ok := types.Unalias(function.Signature.Recv().Type()).Underlying().(*types.Pointer)
	if !ok {
		return kptrMethodNone, nil, false
	}
	elemType, ok := kptrElementType(recvPtr.Elem(), packagePath)
	if !ok {
		return kptrMethodNone, nil, false
	}
	params := function.Signature.Params()
	results := function.Signature.Results()
	switch objectCallTargetName(function) {
	case "Load":
		if params.Len() == 0 && results.Len() == 1 {
			return kptrMethodAcquire, elemType, true
		}
	case "Store":
		if params.Len() == 1 && results.Len() == 0 {
			return kptrMethodStore, elemType, true
		}
	case "Swap":
		if params.Len() == 1 && results.Len() == 1 {
			return kptrMethodSwap, elemType, true
		}
	}
	return kptrMethodNone, nil, false
}

type kernelSocketOpKind uint8

const (
	ksockOpNone kernelSocketOpKind = iota
	ksockOpDialUDP
	ksockOpWrite
	ksockOpRelease
)

func resolveKernelSocketOpIR(function objectCallee, packagePath string) (kernelSocketOpKind, bool) {
	if function.Name == "" || function.PkgPath != "net" || function.Signature == nil {
		return ksockOpNone, false
	}
	recv := function.Signature.Recv()
	params := function.Signature.Params()
	results := function.Signature.Results()
	if recv == nil {
		if objectCallTargetName(function) == "DialUDP" && params.Len() == 3 &&
			types.Identical(types.Unalias(params.At(0).Type()), types.Typ[types.String]) &&
			results.Len() == 2 && isKernelSocketPointerType(results.At(0).Type(), packagePath) && isErrorType(results.At(1).Type()) {
			return ksockOpDialUDP, true
		}
		return ksockOpNone, false
	}
	if !isKernelSocketPointerType(recv.Type(), packagePath) {
		return ksockOpNone, false
	}
	switch objectCallTargetName(function) {
	case "Write":
		if params.Len() == 1 && isByteSliceType(params.At(0).Type()) &&
			results.Len() == 2 && types.Identical(types.Unalias(results.At(0).Type()), types.Typ[types.Int]) &&
			isErrorType(results.At(1).Type()) {
			return ksockOpWrite, true
		}
	case "Close":
		if params.Len() == 0 && results.Len() == 1 && isErrorType(results.At(0).Type()) {
			return ksockOpRelease, true
		}
	}
	return ksockOpNone, false
}

func isDynamicObjectIntrinsicIR(function objectCallee, packagePath string) bool {
	if _, _, ok := resolveKptrMethodIR(function, packagePath); ok {
		return true
	}
	if _, ok := resolveKernelSocketOpIR(function, packagePath); ok {
		return true
	}
	return isObjectFileReaderIntrinsic(function, packagePath) ||
		isObjectFunctionIntrinsic(function, packagePath, "NewObject") ||
		isObjectFunctionIntrinsic(function, packagePath, "DropObject") ||
		taskOwnershipKfuncIR(function, packagePath) != ""
}

const (
	taskAcquireKfunc = "bpf_task_acquire"
	taskReleaseKfunc = "bpf_task_release"
)

func taskOwnershipKfuncIR(function objectCallee, packagePath string) string {
	if function.Name == "" || function.PkgPath != packagePath || function.Signature == nil ||
		function.Signature.Recv() == nil || !taskProjection.Identifies(function.Signature.Recv().Type(), packagePath) ||
		function.Signature.Params().Len() != 0 {
		return ""
	}
	res, ok := lookupKernelResourceContract("Task")
	if !ok {
		return ""
	}
	results := function.Signature.Results()
	switch {
	case objectCallTargetName(function) == "Acquire" && results.Len() == 1 && taskProjection.Identifies(results.At(0).Type(), packagePath):
		return res.AcquireKfunc
	case objectCallTargetName(function) == "Close" && results.Len() == 1 && isErrorType(results.At(0).Type()):
		return res.ReleaseKfunc
	default:
		return ""
	}
}

func isObjectFunctionIntrinsic(function objectCallee, packagePath, name string) bool {
	return objectCallTargetName(function) == name && function.PkgPath == packagePath && function.Signature != nil && function.Signature.Recv() == nil
}

func kptrElementType(typ types.Type, _ string) (types.Type, bool) {
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync/atomic" ||
		named.Obj().Name() != "Pointer" || named.TypeArgs().Len() != 1 {
		return nil, false
	}
	return named.TypeArgs().At(0), true
}

func objectCallArg(function *FunctionIR, call *InstructionIR, index int) *ValueIR {
	if function == nil || call == nil || call.Call == nil {
		return nil
	}
	args := objectCallExplicitArgs(call)
	if index < 0 || index >= len(args) {
		return nil
	}
	return function.Value(args[index])
}

func objectCallReceiver(function *FunctionIR, call *InstructionIR) *ValueIR {
	if function == nil || call == nil || call.Call == nil {
		return nil
	}
	if call.Call.IsInvoke {
		if call.Call.Value == NoValue {
			return nil
		}
		return function.Value(call.Call.Value)
	}
	callee := objectCalleeForCall(nil, function, call)
	if callee.Signature == nil || callee.Signature.Recv() == nil || len(call.Call.Args) == 0 {
		return nil
	}
	return function.Value(call.Call.Args[0])
}

// objectCallExplicitArgs removes the receiver that SSA places in Args for
// statically dispatched method calls. Interface invokes keep the receiver in
// Call.Value and contain only explicit arguments in Args.
func objectCallExplicitArgs(call *InstructionIR) []ValueID {
	if call == nil || call.Call == nil {
		return nil
	}
	if call.Call.IsInvoke {
		return call.Call.Args
	}
	callee := objectCalleeForCall(nil, nil, call)
	if callee.Signature != nil && callee.Signature.Recv() != nil && len(call.Call.Args) != 0 {
		return call.Call.Args[1:]
	}
	return call.Call.Args
}

func recordDynamicObjectCall(plan *objectOwnershipFunctionPlan, call *InstructionIR, operation dynamicObjectCall) {
	if plan == nil || call == nil {
		return
	}
	plan.CallsIR[call] = operation
}

func recordDeferredObjectRelease(plan *objectOwnershipFunctionPlan, call *InstructionIR, operation dynamicObjectCall) {
	if plan == nil || call == nil {
		return
	}
	plan.DeferredReleasesIR[call] = operation
}

func objectCallTargetName(callee objectCallee) string {
	if callee.OriginName != "" {
		return callee.OriginName
	}
	return callee.Name
}

func isObjectWriteString(callee objectCallee) bool {
	return callee.PkgPath == "io" && callee.Name == "WriteString" && callee.Signature != nil && callee.Signature.Recv() == nil
}

func isObjectReaderAt(callee objectCallee, packagePath string) bool {
	if callee.Name != "ReadAt" || callee.PkgPath != packagePath || callee.Signature == nil || callee.Signature.Recv() == nil {
		return false
	}
	receiver := callee.Signature.Recv().Type()
	if isContextType(receiver, packagePath, "fragmentReader") {
		return true
	}
	if !isKernelFilePointerType(receiver, packagePath) {
		return false
	}
	sig := callee.Signature
	if sig.Params().Len() != 2 || sig.Results().Len() != 2 {
		return false
	}
	buffer, ok := types.Unalias(sig.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buffer.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(sig.Params().At(1).Type()), types.Typ[types.Int64]) &&
		types.Identical(types.Unalias(sig.Results().At(0).Type()), types.Typ[types.Int]) && isErrorType(sig.Results().At(1).Type())
}

func isObjectBinaryFile(callee objectCallee, packagePath string) bool {
	if callee.Name != "File" || callee.PkgPath != packagePath || callee.Signature == nil || callee.Signature.Recv() == nil ||
		callee.Signature.Params().Len() != 0 || callee.Signature.Results().Len() != 1 || !isIOReaderAtType(callee.Signature.Results().At(0).Type()) {
		return false
	}
	receiver := callee.Signature.Recv().Type()
	pointer, ok := types.Unalias(receiver).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(pointer.Elem()).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == "BinaryParameters"
}

func isObjectFragmentReader(callee objectCallee, packagePath string) bool {
	if callee.Name != "Packet" || callee.PkgPath != packagePath || callee.Signature == nil || callee.Signature.Recv() == nil ||
		callee.Signature.Params().Len() != 0 || callee.Signature.Results().Len() != 1 || !isIOReaderAtType(callee.Signature.Results().At(0).Type()) {
		return false
	}
	return isContextType(callee.Signature.Recv().Type(), packagePath, "XDP")
}

func isObjectFileReaderIntrinsic(callee objectCallee, packagePath string) bool {
	return isObjectBinaryFile(callee, packagePath) || isObjectFragmentReader(callee, packagePath) || isObjectReaderAt(callee, packagePath)
}

func objectConcreteValueType(module *ModuleIR, function *FunctionIR, id ValueID) types.Type {
	if function == nil || id == NoValue {
		return nil
	}
	value := function.Value(id)
	if value == nil {
		return nil
	}
	if concrete := objectConcreteType(module, function, id, make(map[ValueID]bool)); concrete != nil {
		return concrete
	}
	return value.Type
}

// planDynamicObjectOwnership accepts only the explicit BPF allocation API. It
// proves nullable acquisition, local use, and exactly-once release before any
// lowering can emit the kernel kfunc calls.
func planDynamicObjectOwnership(module *ModuleIR, resources map[string]mapResource, packagePath string, objectOutput bool) (*dynamicObjectCompilation, error) {
	if module == nil || module.Entry == nil {
		return nil, FormatError("ruraq: dynamic object analysis requires a verified module IR")
	}
	compilation := &dynamicObjectCompilation{
		FunctionIRs: make(map[*FunctionIR]*objectOwnershipFunctionPlan),
	}
	for _, function := range module.Functions {
		var calls, defers []*InstructionIR
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Call == nil {
					continue
				}
				if instruction.Operation == IROpCall {
					if err := rejectKptrMapMutation(function, instruction, resources, packagePath); err != nil {
						return nil, err
					}
				}
				callee := objectCalleeForCall(module, function, instruction)
				if instruction.Operation == IROpCall && (isDynamicObjectIntrinsicIR(callee, packagePath) || isObjectWriteString(callee) || isObjectFileReaderIntrinsic(callee, packagePath)) {
					calls = append(calls, instruction)
				}
				if instruction.Operation == IROpDefer && isDynamicObjectIntrinsicIR(callee, packagePath) {
					defers = append(defers, instruction)
				}
			}
		}
		if len(calls) == 0 && len(defers) == 0 {
			continue
		}
		position := calls[0].Position
		if len(calls) == 0 {
			position = defers[0].Position
		}
		if !objectOutput {
			return nil, dynamicObjectSourceError(function, position, "dynamic object ownership and kernel file readers require CompileObject so local BTF type-ID relocations and kfunc references remain intact")
		}
		if function.Source == nil || function.Source.Fset == nil || function.Source.TypesSizes == nil {
			return nil, dynamicObjectSourceError(function, position, "dynamic object layout requires source metadata and target Go type sizes")
		}
		plan := &objectOwnershipFunctionPlan{
			CallsIR:            make(map[*InstructionIR]dynamicObjectCall),
			DeferredReleasesIR: make(map[*InstructionIR]dynamicObjectCall),
		}
		compilation.FunctionIRs[function] = plan

		for _, call := range calls {
			callee := objectCalleeForCall(module, function, call)
			socketOp, isSocket := resolveKernelSocketOpIR(callee, packagePath)
			kptrMethod, _, isKptr := resolveKptrMethodIR(callee, packagePath)
			switch {
			case isSocket && socketOp == ksockOpDialUDP:
				ptr, errValue := findTupleExtractsIR(call)
				resource, _ := lookupKernelResourceContract("KernelSocket")
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectDialUDP, Kfunc: resource.ReleaseKfunc, PtrExtractIR: ptr, ErrExtractIR: errValue})
				plan.Allocations = append(plan.Allocations, call)
				compilation.HasKernelSocket = true
			case isKptr && kptrMethod == kptrMethodAcquire:
				slot, err := validateKptrSlot(module, function, objectCallReceiver(function, call), resources, packagePath)
				if err != nil {
					return nil, dynamicObjectSourceError(function, call.Position, "atomic.Pointer.Load: "+err.Error())
				}
				if !slot.IsKernel || slot.Resource.AcquireKfunc == "" {
					return nil, dynamicObjectSourceError(function, call.Position, fmt.Sprintf("atomic.Pointer.Load: no independent acquisition operation for atomic.Pointer[%s]", slot.ObjectType))
				}
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectKptrAcquire, Object: slot.ObjectType, Kfunc: slot.Resource.AcquireKfunc, Slot: slot, PtrExtractIR: call})
				plan.Allocations = append(plan.Allocations, call)
				compilation.HasKernelSocket = compilation.HasKernelSocket || slot.Resource.GoTypeName == "KernelSocket"
				compilation.HasRCU = compilation.HasRCU || slot.Resource.RequiresRCUOnKptrAcq
			case taskOwnershipKfuncIR(callee, packagePath) == taskAcquireKfunc:
				if objectCallReceiver(function, call) == nil || len(objectCallExplicitArgs(call)) != 0 {
					return nil, dynamicObjectSourceError(function, call.Position, "task Acquire requires a task receiver and no explicit arguments")
				}
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectAllocate, Kfunc: taskAcquireKfunc})
				plan.Allocations = append(plan.Allocations, call)
				compilation.HasTaskOwnership = true
			case dynamicObjectIntrinsicNameIR(callee) == "NewObject":
				if len(call.Call.Args) != 0 || callee.Signature == nil || callee.Signature.Results().Len() != 1 {
					return nil, dynamicObjectSourceError(function, call.Position, "NewObject requires one type argument, no value arguments, and one pointer result")
				}
				objectType, err := dynamicObjectType(call.Type)
				if err != nil {
					return nil, dynamicObjectSourceError(function, call.Position, err.Error())
				}
				if opaqueName, opaque := isOpaqueNonAllocatableType(objectType, packagePath); opaque {
					return nil, dynamicObjectSourceError(function, call.Position, fmt.Sprintf("NewObject cannot allocate opaque kernel type %s", opaqueName))
				}
				objectBTF, err := btfDynamicObjectType(objectType, packagePath, function.Source.TypesSizes)
				if err != nil {
					return nil, dynamicObjectSourceError(function, call.Position, err.Error())
				}
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectAllocate, Object: objectType, BTF: objectBTF})
				plan.Allocations = append(plan.Allocations, call)
			}
		}

		for _, call := range calls {
			callee := objectCalleeForCall(module, function, call)
			if isObjectWriteString(callee) {
				writer := objectCallArg(function, call, 0)
				if writer == nil {
					return nil, dynamicObjectSourceError(function, call.Position, "io.WriteString requires a live owned KernelSocket")
				}
				origin := dynamicObjectOrigin(function, writer.ID, plan)
				typ := objectConcreteValueType(module, function, writer.ID)
				if !isKernelSocketPointerType(typ, packagePath) || origin == nil {
					return nil, dynamicObjectSourceError(function, call.Position, "io.WriteString requires a live owned *net.UDPConn")
				}
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectSocketWrite, Kfunc: "bpf_ksock_send", Origin: origin})
				compilation.HasKernelSocket = true
				continue
			}
			if call.Call.IsInvoke && call.Call.Method != nil && call.Call.Method.Name() == "Write" {
				origin := dynamicObjectOrigin(function, call.Call.Value, plan)
				if origin == nil {
					return nil, dynamicObjectSourceError(function, call.Position, "io.Writer.Write on KernelSocket requires a live owned socket reference")
				}
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectSocketWrite, Kfunc: "bpf_ksock_send", Origin: origin})
				compilation.HasKernelSocket = true
				continue
			}
			if call.Call.IsInvoke && call.Call.Method != nil && call.Call.Method.Name() == "ReadAt" && isObjectReaderAt(callee, packagePath) {
				kfunc := "bpf_dynptr_from_file"
				if callee.Signature != nil && callee.Signature.Recv() != nil && isContextType(callee.Signature.Recv().Type(), packagePath, "fragmentReader") {
					kfunc = "bpf_dynptr_from_xdp"
					compilation.HasFragmentReader = true
				} else {
					compilation.HasFileReader = true
				}
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectFileReadAt, Kfunc: kfunc})
				continue
			}
			if isObjectFragmentReader(callee, packagePath) {
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectFragmentReader})
				continue
			}
			if isObjectBinaryFile(callee, packagePath) {
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectBinaryFile})
				compilation.HasFileReader = true
				continue
			}
			if isObjectReaderAt(callee, packagePath) {
				kfunc := "bpf_dynptr_from_file"
				if callee.Signature.Recv() != nil && isContextType(callee.Signature.Recv().Type(), packagePath, "fragmentReader") {
					kfunc = "bpf_dynptr_from_xdp"
					compilation.HasFragmentReader = true
				} else {
					compilation.HasFileReader = true
				}
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectFileReadAt, Kfunc: kfunc})
				continue
			}

			socketOp, isSocket := resolveKernelSocketOpIR(callee, packagePath)
			kptrMethod, _, isKptr := resolveKptrMethodIR(callee, packagePath)
			if isSocket && (socketOp == ksockOpWrite || socketOp == ksockOpRelease) {
				receiver := objectCallReceiver(function, call)
				if receiver == nil {
					return nil, dynamicObjectSourceError(function, call.Position, "KernelSocket operation requires a live owned socket reference")
				}
				origin := dynamicObjectOrigin(function, receiver.ID, plan)
				if origin == nil {
					return nil, dynamicObjectSourceError(function, call.Position, "KernelSocket operation requires a live owned socket reference")
				}
				kind, kfunc := dynamicObjectSocketWrite, "bpf_ksock_send"
				if socketOp == ksockOpRelease {
					kind, kfunc = dynamicObjectSocketRelease, "bpf_ksock_release"
				}
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: kind, Kfunc: kfunc, Origin: origin})
				compilation.HasKernelSocket = true
				continue
			}
			if isKptr && (kptrMethod == kptrMethodStore || kptrMethod == kptrMethodSwap) {
				slot, err := validateKptrSlot(module, function, objectCallReceiver(function, call), resources, packagePath)
				if err != nil {
					return nil, dynamicObjectSourceError(function, call.Position, fmt.Sprintf("atomic.Pointer.%s: %v", objectCallTargetName(callee), err))
				}
				var objectBTF btf.Type
				if !slot.IsKernel {
					objectBTF, err = btfDynamicObjectType(slot.ObjectType, packagePath, function.Source.TypesSizes)
					if err != nil {
						return nil, dynamicObjectSourceError(function, call.Position, err.Error())
					}
				}
				input := objectCallArg(function, call, 0)
				inputNil := input == nil || input.IsNil()
				if kptrMethod == kptrMethodStore && inputNil {
					op := dynamicObjectCall{Kind: dynamicObjectKptrClear, Slot: slot, InputNil: true}
					if slot.IsKernel {
						op.Kfunc = slot.Resource.ReleaseKfunc
						compilation.HasKernelSocket = compilation.HasKernelSocket || slot.Resource.GoTypeName == "KernelSocket"
					} else {
						op.Object = slot.ObjectType
						op.BTF = objectBTF
					}
					recordDynamicObjectCall(plan, call, op)
					continue
				}
				var origin *InstructionIR
				if !inputNil {
					origin = dynamicObjectOrigin(function, input.ID, plan)
					if origin == nil && kptrMethod == kptrMethodStore && input.Def != nil && input.Def.Operation == IROpAlloc {
						if slot.IsKernel {
							return nil, dynamicObjectSourceError(function, call.Position, fmt.Sprintf("atomic.Pointer.Store cannot initialize opaque kernel type %s from a local allocation; use an owned reference", slot.ObjectType))
						}
						recordDynamicObjectCall(plan, call, dynamicObjectCall{
							Kind:   dynamicObjectKptrSet,
							Object: slot.ObjectType,
							BTF:    objectBTF,
							Slot:   slot,
						})
						continue
					}
					if origin == nil {
						return nil, dynamicObjectSourceError(function, call.Position, fmt.Sprintf("atomic.Pointer.%s input must be nil or a live reference owned by this invocation", objectCallTargetName(callee)))
					}
				}
				releaseKfunc := ""
				if slot.IsKernel {
					releaseKfunc = slot.Resource.ReleaseKfunc
					compilation.HasKernelSocket = compilation.HasKernelSocket || slot.Resource.GoTypeName == "KernelSocket"
				}
				op := dynamicObjectCall{Object: slot.ObjectType, BTF: objectBTF, Origin: origin, Kfunc: releaseKfunc, Slot: slot, InputNil: inputNil}
				if kptrMethod == kptrMethodStore {
					op.Kind = dynamicObjectKptrStore
				} else {
					op.Kind = dynamicObjectKptrSwap
					op.PtrExtractIR = call
					plan.Allocations = append(plan.Allocations, call)
				}
				recordDynamicObjectCall(plan, call, op)
				continue
			}
			if taskOwnershipKfuncIR(callee, packagePath) == taskReleaseKfunc {
				receiver := objectCallReceiver(function, call)
				if receiver == nil || len(objectCallExplicitArgs(call)) != 0 {
					return nil, dynamicObjectSourceError(function, call.Position, "task Close requires a task receiver and no explicit arguments")
				}
				origin := dynamicObjectOrigin(function, receiver.ID, plan)
				originInfo, _ := plan.Call(origin)
				if origin == nil || originInfo.Kfunc != taskAcquireKfunc {
					return nil, dynamicObjectSourceError(function, call.Position, "task Close requires the original owned reference returned by Acquire")
				}
				recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectRelease, Kfunc: taskReleaseKfunc, Origin: origin})
				continue
			}
			if dynamicObjectIntrinsicNameIR(callee) != "DropObject" {
				continue
			}
			argument := objectCallArg(function, call, 0)
			if argument == nil {
				return nil, dynamicObjectSourceError(function, call.Position, "DropObject requires exactly one owned object pointer")
			}
			objectType, err := dynamicObjectType(argument.Type)
			if err != nil {
				return nil, dynamicObjectSourceError(function, call.Position, err.Error())
			}
			objectBTF, err := btfDynamicObjectType(objectType, packagePath, function.Source.TypesSizes)
			if err != nil {
				return nil, dynamicObjectSourceError(function, call.Position, err.Error())
			}
			origin := dynamicObjectOrigin(function, argument.ID, plan)
			if origin == nil {
				return nil, dynamicObjectSourceError(function, call.Position, "DropObject requires the original local result of NewObject; ownership transfer through aliases or parameters is not proven")
			}
			originInfo, _ := plan.Call(origin)
			if originInfo.Kfunc == taskAcquireKfunc {
				return nil, dynamicObjectSourceError(function, call.Position, "task reference acquired by Acquire requires task Close")
			}
			if !types.Identical(types.Unalias(originInfo.Object), types.Unalias(objectType)) {
				return nil, dynamicObjectSourceError(function, call.Position, "DropObject argument type differs from its NewObject allocation type")
			}
			recordDynamicObjectCall(plan, call, dynamicObjectCall{Kind: dynamicObjectRelease, Object: objectType, BTF: objectBTF, Origin: origin})
		}

		for _, deferred := range defers {
			callee := objectCalleeForCall(module, function, deferred)
			if socketOp, ok := resolveKernelSocketOpIR(callee, packagePath); ok && socketOp == ksockOpRelease {
				receiver := objectCallReceiver(function, deferred)
				if receiver == nil {
					return nil, dynamicObjectSourceError(function, deferred.Position, "deferred KernelSocket.Close requires a live owned socket reference")
				}
				origin := dynamicObjectOrigin(function, receiver.ID, plan)
				if origin == nil {
					return nil, dynamicObjectSourceError(function, deferred.Position, "deferred KernelSocket.Close requires a live owned socket reference")
				}
				recordDeferredObjectRelease(plan, deferred, dynamicObjectCall{Kind: dynamicObjectSocketRelease, Kfunc: "bpf_ksock_release", Origin: origin})
				compilation.HasKernelSocket = true
				continue
			}
			if taskOwnershipKfuncIR(callee, packagePath) == taskReleaseKfunc {
				receiver := objectCallReceiver(function, deferred)
				if receiver == nil {
					return nil, dynamicObjectSourceError(function, deferred.Position, "deferred task Close requires the original owned reference returned by Acquire")
				}
				origin := dynamicObjectOrigin(function, receiver.ID, plan)
				originInfo, _ := plan.Call(origin)
				if origin == nil || originInfo.Kfunc != taskAcquireKfunc {
					return nil, dynamicObjectSourceError(function, deferred.Position, "deferred task Close requires the original owned reference returned by Acquire")
				}
				recordDeferredObjectRelease(plan, deferred, dynamicObjectCall{Kind: dynamicObjectRelease, Kfunc: taskReleaseKfunc, Origin: origin})
				continue
			}
			if dynamicObjectIntrinsicNameIR(callee) == "DropObject" && len(deferred.Call.Args) == 1 {
				origin := dynamicObjectOrigin(function, deferred.Call.Args[0], plan)
				if origin == nil {
					return nil, dynamicObjectSourceError(function, deferred.Position, "deferred DropObject requires a live owned object reference")
				}
				originInfo, _ := plan.Call(origin)
				recordDeferredObjectRelease(plan, deferred, dynamicObjectCall{Kind: dynamicObjectRelease, Object: originInfo.Object, BTF: originInfo.BTF, Origin: origin})
				continue
			}
			return nil, dynamicObjectSourceError(function, deferred.Position, fmt.Sprintf("deferred %s is not a supported consuming release operation", objectCallTargetName(callee)))
		}

		for _, allocation := range plan.Allocations {
			if err := validateDynamicObjectUses(function, plan, allocation); err != nil {
				return nil, err
			}
			target := "bpf_obj_new_impl / bpf_obj_drop_impl"
			if allocationInfo, _ := plan.Call(allocation); allocationInfo.Kfunc == taskAcquireKfunc {
				target = taskAcquireKfunc + " / " + taskReleaseKfunc
			}
			proof := ProofWitness{Rule: ProofOwnership, Function: qualifiedFunctionIR(function), Position: allocation.Position,
				Subject: "owned BPF object lifetime", Reason: "the nullable allocation is checked before memory access, does not escape the invocation, and every reachable exit releases a live reference exactly once",
				Origin: function.Value(allocation.ID), Target: target}
			plan.Proofs = append(plan.Proofs, proof)
			module.Proofs = append(module.Proofs, proof)
		}
		plan.MaxLive = max(plan.MaxLive, len(plan.Allocations))
	}
	if len(compilation.FunctionIRs) == 0 {
		return nil, nil
	}
	return compilation, nil
}

// rejectKptrMapMutation rejects whole-value writes before lowering can route
// Array.Update through its direct helper path.
func rejectKptrMapMutation(function *FunctionIR, call *InstructionIR, resources map[string]mapResource, packagePath string) error {
	if function == nil || call == nil || call.Call == nil || len(call.Call.Args) == 0 {
		return nil
	}
	method := mapOperationFunctionIR(call.Call)
	operation, ok := resolveMapOperationIR(method, packagePath)
	if !ok || method == nil || (operation.Op != mapOpUpdate && operation.Op != mapOpDelete) {
		return nil
	}
	global := globalIRFromValue(function, call.Call.Args[0], make(map[ValueID]bool))
	if global == nil {
		return nil
	}
	resource, ok := resources[global.Name]
	if !ok || !resource.HasKptr {
		return nil
	}
	return dynamicObjectSourceError(function, call.Position, "map "+method.Name+" is unavailable for values containing Kptr fields")
}

func dynamicObjectIntrinsicNameIR(function objectCallee) string {
	return objectCallTargetName(function)
}

func dynamicObjectType(typ types.Type) (types.Type, error) {
	if typ == nil {
		return nil, FormatError("dynamic object type is unavailable")
	}
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return nil, FormatError("dynamic object operation requires a pointer to a concrete struct type")
	}
	objectType := types.Unalias(pointer.Elem())
	named, ok := objectType.(*types.Named)
	if !ok {
		return nil, FormatError("dynamic object type must be a named struct type")
	}
	if typeContainsTypeParam(objectType, make(map[types.Type]bool)) {
		return nil, FormatError("dynamic object type must be fully instantiated")
	}
	if _, ok := named.Underlying().(*types.Struct); !ok {
		return nil, FormatError("dynamic object type %s must have struct underlying type", objectType)
	}
	return objectType, nil
}

// kptrSlotTarget describes a validated persistent Kptr[T] slot, either a
// zero-initialized package-level Kptr variable (lowered to a 1-entry Array
// map) or a top-level Kptr field inside a supported HashMap/Array lookup value.
type kptrSlotTarget struct {
	IsGlobal   bool
	MapName    string
	ObjectType types.Type
	Resource   kernelResourceContract
	IsKernel   bool
	fieldIndex int
}

func validateKptrSlot(module *ModuleIR, function *FunctionIR, slot *ValueIR, resources map[string]mapResource, packagePath string) (kptrSlotTarget, error) {
	if slot == nil {
		return kptrSlotTarget{}, FormatError("slot argument is missing")
	}
	slotPtr, ok := types.Unalias(slot.Type).Underlying().(*types.Pointer)
	if !ok {
		return kptrSlotTarget{}, FormatError("slot argument must point to a Kptr")
	}
	objectType, ok := kptrElementType(slotPtr.Elem(), packagePath)
	if !ok {
		return kptrSlotTarget{}, FormatError("slot argument must point to ruraq.Kptr[T]")
	}
	resContract, isKernel := resolveKernelResourceType(objectType, packagePath)
	if isKernel && !resContract.KptrSupported {
		return kptrSlotTarget{}, FormatError("Kptr[%s] is not supported for persistent map storage", objectType)
	}

	// Case 1: Package-level global Kptr[T] lowered to a 1-entry Array map.
	if global := objectGlobal(slot); global != nil {
		resource, ok := resources[global.Name]
		if !ok || !resource.isGlobalKptr {
			return kptrSlotTarget{}, FormatError("global %q is not a persistent Kptr resource", global.Name)
		}
		if !types.Identical(types.Unalias(resource.kptrElemType), types.Unalias(objectType)) {
			return kptrSlotTarget{}, FormatError("Kptr slot element type does not match its global declaration")
		}
		return kptrSlotTarget{
			IsGlobal:   true,
			MapName:    global.Name,
			ObjectType: objectType,
			Resource:   resContract,
			IsKernel:   isKernel,
		}, nil
	}

	// Case 2: Top-level Kptr field in a supported HashMap or Array Lookup value.
	field := slot.Def
	if field == nil || field.Operation != IROpFieldAddr || len(field.Args) == 0 {
		return kptrSlotTarget{}, FormatError("slot must be a package-level Kptr variable or the address of a top-level Kptr field in a map value")
	}
	lookupValue := function.Value(field.Args[0])
	if lookupValue == nil || lookupValue.Def == nil {
		return kptrSlotTarget{}, FormatError("slot must be a package-level Kptr variable in a map Lookup result")
	}
	lookup := lookupValue.Def
	var global *GlobalIR
	switch lookup.Operation {
	case IROpIndexAddr:
		if len(lookup.Args) > 0 {
			global = globalIRFromValue(function, lookup.Args[0], make(map[ValueID]bool))
		}
	case IROpLookup:
		if len(lookup.Args) > 0 {
			global = globalIRFromValue(function, lookup.Args[0], make(map[ValueID]bool))
		}
	case IROpExtract:
		if lookup.FieldIdx == 0 && len(lookup.Args) == 1 {
			if src := function.Value(lookup.Args[0]); src != nil && src.Def != nil && src.Def.Operation == IROpLookup && len(src.Def.Args) > 0 {
				global = globalIRFromValue(function, src.Def.Args[0], make(map[ValueID]bool))
			}
		}
	case IROpCall:
		if lookup.Call == nil {
			return kptrSlotTarget{}, FormatError("slot must be a package-level Kptr variable in a map Lookup result")
		}
		callee := objectCalleeForCall(module, function, lookup)
		if callee.PkgPath != packagePath || callee.Name != "Lookup" || callee.Signature == nil || callee.Signature.Recv() == nil || lookup.Call.Value == NoValue {
			return kptrSlotTarget{}, FormatError("slot must be a package-level Kptr variable in a map Lookup result")
		}
		receiver := objectCallReceiver(function, lookup)
		if receiver == nil {
			return kptrSlotTarget{}, FormatError("Kptr field map must be a static package-level declaration")
		}
		global = globalIRFromValue(function, receiver.ID, make(map[ValueID]bool))
	default:
		return kptrSlotTarget{}, FormatError("slot must be a package-level Kptr variable in a map Lookup result")
	}
	if global == nil {
		return kptrSlotTarget{}, FormatError("Kptr field map must be a static package-level declaration")
	}
	resource, ok := resources[global.Name]
	if !ok || !resource.HasKptr || (resource.Kind != ebpf.Hash && resource.Kind != ebpf.Array) {
		return kptrSlotTarget{}, FormatError("Kptr slot requires a HashMap or Array value with a BTF-tagged Kptr field")
	}
	mapPointer, ok := types.Unalias(lookup.Type).Underlying().(*types.Pointer)
	if !ok || !types.Identical(types.Unalias(mapPointer.Elem()), types.Unalias(resource.ValueType)) {
		return kptrSlotTarget{}, FormatError("Kptr field does not belong to the declared map value type")
	}
	structure, ok := types.Unalias(mapPointer.Elem()).Underlying().(*types.Struct)
	if !ok || field.FieldIdx < 0 || field.FieldIdx >= structure.NumFields() {
		return kptrSlotTarget{}, FormatError("Kptr field index is outside the map value layout")
	}
	fieldObjectType, ok := kptrElementType(structure.Field(field.FieldIdx).Type(), packagePath)
	if !ok || !types.Identical(types.Unalias(fieldObjectType), types.Unalias(objectType)) {
		return kptrSlotTarget{}, FormatError("selected map field is not a Kptr[T] matching the object type")
	}
	return kptrSlotTarget{
		IsGlobal:   false,
		MapName:    global.Name,
		ObjectType: objectType,
		Resource:   resContract,
		IsKernel:   isKernel,
		fieldIndex: field.FieldIdx,
	}, nil
}

func objectGlobal(value *ValueIR) *GlobalIR {
	if value == nil || value.Kind != ValGlobal {
		return nil
	}
	return value.Global
}

func btfDynamicObjectType(typ types.Type, packagePath string, sizes types.Sizes) (btf.Type, error) {
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || sizes == nil {
		return nil, FormatError("dynamic object requires a named struct and target type sizes")
	}
	if !dynamicObjectFieldsSupported(named.Underlying(), make(map[types.Type]bool)) {
		return nil, FormatError("dynamic object %s may contain only fixed scalar, array, and struct fields; pointer-bearing or runtime-sized fields are unsupported", typ)
	}
	converted, err := btfTypeForGo(named.Underlying(), packagePath, sizes)
	if err != nil {
		return nil, WrapError(fmt.Sprintf("dynamic object %s BTF layout", typ), err)
	}
	structure, ok := converted.(*btf.Struct)
	if !ok {
		return nil, FormatError("dynamic object %s did not produce a BTF struct", typ)
	}
	copy := *structure
	if copy.Size == 0 {
		return nil, FormatError("dynamic object %s must have non-zero size", typ)
	}
	identity := types.TypeString(named, func(pkg *types.Package) string {
		if pkg == nil {
			return ""
		}
		return pkg.Path()
	})
	digest := sha256.Sum256([]byte(identity))
	copy.Name = "ruraq_obj_" + hex.EncodeToString(digest[:8])
	return &copy, nil
}

func dynamicObjectFieldsSupported(typ types.Type, seen map[types.Type]bool) bool {
	typ = types.Unalias(typ)
	if seen[typ] {
		return false
	}
	seen[typ] = true
	defer delete(seen, typ)
	switch underlying := typ.Underlying().(type) {
	case *types.Basic:
		return isScalar(typ)
	case *types.Array:
		return dynamicObjectFieldsSupported(underlying.Elem(), seen)
	case *types.Struct:
		for index := range underlying.NumFields() {
			if !dynamicObjectFieldsSupported(underlying.Field(index).Type(), seen) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func findTupleExtractsIR(call *InstructionIR) (*InstructionIR, *InstructionIR) {
	if call == nil {
		return nil, nil
	}
	var pointer, errValue *InstructionIR
	for _, user := range callUsers(call) {
		if user.Operation != IROpExtract || len(user.Args) == 0 || user.Args[0] != call.ID {
			continue
		}
		if user.FieldIdx == 0 {
			pointer = user
		} else if user.FieldIdx == 1 {
			errValue = user
		}
	}
	return pointer, errValue
}

func callUsers(call *InstructionIR) []*InstructionIR {
	if call == nil || call.ID == NoValue || call.Block == nil || call.Block.Function == nil {
		return nil
	}
	value := call.Block.Function.Value(call.ID)
	if value == nil {
		return nil
	}
	return value.Users
}

func isOwnershipProducerKind(kind dynamicObjectCallKind) bool {
	switch kind {
	case dynamicObjectAllocate, dynamicObjectKptrAcquire, dynamicObjectKptrSwap, dynamicObjectDialUDP:
		return true
	default:
		return false
	}
}

func dynamicObjectOrigin(function *FunctionIR, id ValueID, plan *objectOwnershipFunctionPlan) *InstructionIR {
	return dynamicObjectOriginSeen(function, id, plan, make(map[ValueID]bool))
}

func dynamicObjectOriginSeen(function *FunctionIR, id ValueID, plan *objectOwnershipFunctionPlan, seen map[ValueID]bool) *InstructionIR {
	if function == nil || plan == nil || id == NoValue {
		return nil
	}
	if seen[id] {
		return nil
	}
	seen[id] = true
	defer delete(seen, id)
	value := function.Value(id)
	if value == nil || value.Def == nil {
		return nil
	}
	instruction := value.Def
	switch instruction.Operation {
	case IROpCall:
		operation, _ := plan.Call(instruction)
		if isOwnershipProducerKind(operation.Kind) {
			return instruction
		}
	case IROpExtract:
		if instruction.FieldIdx == 0 && len(instruction.Args) != 0 {
			return dynamicObjectOriginSeen(function, instruction.Args[0], plan, seen)
		}
	case IROpMakeInterface, IROpChangeInterface, IROpChangeType, IROpConvert:
		if len(instruction.Args) != 0 {
			return dynamicObjectOriginSeen(function, instruction.Args[0], plan, seen)
		}
	case IROpFieldAddr:
		if instruction.FieldIdx == 0 && len(instruction.Args) != 0 && isKernelSocketPointerType(instruction.Type, "") {
			return dynamicObjectOriginSeen(function, instruction.Args[0], plan, seen)
		}
	case IROpUnOp:
		if instruction.Token == token.MUL && len(instruction.Args) != 0 {
			loaded := function.Value(instruction.Args[0])
			if loaded != nil && loaded.Def != nil && loaded.Def.Operation == IROpAlloc {
				return localStoredObjectOrigin(function, loaded.ID, plan, seen)
			}
			return dynamicObjectOriginSeen(function, instruction.Args[0], plan, seen)
		}
	case IROpPhi:
		var origin *InstructionIR
		for _, edge := range instruction.PhiEdges {
			candidate := dynamicObjectOriginSeen(function, edge.Value, plan, seen)
			if candidate == nil || origin != nil && origin != candidate {
				return nil
			}
			origin = candidate
		}
		return origin
	}
	return nil
}

func localStoredObjectOrigin(function *FunctionIR, storage ValueID, plan *objectOwnershipFunctionPlan, seen map[ValueID]bool) *InstructionIR {
	value := function.Value(storage)
	if value == nil || value.Def == nil || value.Def.Operation != IROpAlloc || value.Def.Heap {
		return nil
	}
	var origin *InstructionIR
	for _, user := range value.Users {
		if user.Operation != IROpStore || len(user.Args) < 2 || user.Args[0] != storage {
			continue
		}
		stored := function.Value(user.Args[1])
		if stored != nil && stored.IsNil() {
			continue
		}
		candidate := dynamicObjectOriginSeen(function, user.Args[1], plan, seen)
		if candidate == nil || origin != nil && origin != candidate {
			return nil
		}
		origin = candidate
	}
	return origin
}

func isObjectAllocationValue(function *FunctionIR, id ValueID, allocation *InstructionIR, plan *objectOwnershipFunctionPlan) bool {
	return id != NoValue && (id == allocationTokenValue(allocation, plan) || dynamicObjectOrigin(function, id, plan) == allocation)
}

func allocationTokenValue(allocation *InstructionIR, plan *objectOwnershipFunctionPlan) ValueID {
	if plan != nil {
		if info, ok := plan.Call(allocation); ok && info.PtrExtractIR != nil {
			return info.PtrExtractIR.ID
		}
	}
	if allocation == nil {
		return NoValue
	}
	return allocation.ID
}

func instructionUsesAllocation(function *FunctionIR, instruction, allocation *InstructionIR, plan *objectOwnershipFunctionPlan) bool {
	if instruction == nil || allocation == nil {
		return false
	}
	if instruction == allocation {
		return true
	}
	for _, id := range instruction.Args {
		if dynamicObjectOrigin(function, id, plan) == allocation || id == allocationTokenValue(allocation, plan) {
			return true
		}
	}
	if instruction.Call != nil {
		if dynamicObjectOrigin(function, instruction.Call.Value, plan) == allocation || instruction.Call.Value == allocationTokenValue(allocation, plan) {
			return true
		}
		for _, id := range instruction.Call.Args {
			if dynamicObjectOrigin(function, id, plan) == allocation || id == allocationTokenValue(allocation, plan) {
				return true
			}
		}
	}
	return false
}

func dynamicObjectSourceError(function *FunctionIR, position token.Pos, message string) error {
	formatted := FormatError("%s", message)
	if function != nil && function.Source != nil && function.Source.Fset != nil {
		return wrapSourceError(function.Source.Fset, position, formatted)
	}
	return formatted
}

func dynamicObjectKfuncBTFTypes() []btf.Type {
	voidPointer := &btf.Pointer{Target: &btf.Void{}}
	uint64Type := &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}
	return []btf.Type{
		&btf.Func{
			Name: "bpf_obj_new_impl",
			Type: &btf.FuncProto{
				Return: voidPointer,
				Params: []btf.FuncParam{
					{Name: "local_type_id__k", Type: uint64Type},
					{Name: "meta__ign", Type: voidPointer},
				},
			},
			Linkage: btf.ExternFunc,
		},
		&btf.Func{
			Name: "bpf_obj_drop_impl",
			Type: &btf.FuncProto{
				Return: &btf.Void{},
				Params: []btf.FuncParam{
					{Name: "p__alloc", Type: voidPointer},
					{Name: "meta__ign", Type: voidPointer},
				},
			},
			Linkage: btf.ExternFunc,
		},
	}
}

func taskOwnershipBTFTypes() []btf.Type {
	task := &btf.Pointer{Target: taskProjection.Root}
	params := []btf.FuncParam{{Name: "p", Type: task}}
	return []btf.Type{
		&btf.Func{Name: taskAcquireKfunc, Type: &btf.FuncProto{Return: task, Params: params}, Linkage: btf.ExternFunc},
		&btf.Func{Name: taskReleaseKfunc, Type: &btf.FuncProto{Return: &btf.Void{}, Params: params}, Linkage: btf.ExternFunc},
	}
}

func ksockKfuncBTFTypes() []btf.Type {
	ksockStruct := &btf.Struct{Name: "bpf_ksock"}
	optsStruct := &btf.Struct{Name: "bpf_ksock_create_opts"}
	addrUnion := &btf.Union{Name: "bpf_ksock_addr"}
	ksockPtr := &btf.Pointer{Target: ksockStruct}
	constOptsPtr := &btf.Pointer{Target: &btf.Const{Type: optsStruct}}
	constAddrPtr := &btf.Pointer{Target: &btf.Const{Type: addrUnion}}
	constVoidPtr := &btf.Pointer{Target: &btf.Const{Type: &btf.Void{}}}
	int32Type := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	uint32Type := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	int32Ptr := &btf.Pointer{Target: int32Type}
	return []btf.Type{
		&btf.Func{
			Name: "bpf_ksock_create",
			Type: &btf.FuncProto{
				Return: ksockPtr,
				Params: []btf.FuncParam{
					{Name: "opts", Type: constOptsPtr},
					{Name: "opts__sz", Type: uint32Type},
					{Name: "err__uninit", Type: int32Ptr},
				},
			},
			Linkage: btf.ExternFunc,
		},
		&btf.Func{
			Name: "bpf_ksock_connect",
			Type: &btf.FuncProto{
				Return: int32Type,
				Params: []btf.FuncParam{
					{Name: "ks", Type: ksockPtr},
					{Name: "addr", Type: constAddrPtr},
					{Name: "addr__sz", Type: uint32Type},
				},
			},
			Linkage: btf.ExternFunc,
		},
		&btf.Func{
			Name: "bpf_ksock_acquire",
			Type: &btf.FuncProto{
				Return: ksockPtr,
				Params: []btf.FuncParam{
					{Name: "ks", Type: ksockPtr},
				},
			},
			Linkage: btf.ExternFunc,
		},
		&btf.Func{
			Name: "bpf_ksock_send",
			Type: &btf.FuncProto{
				Return: int32Type,
				Params: []btf.FuncParam{
					{Name: "ks", Type: ksockPtr},
					{Name: "data", Type: constVoidPtr},
					{Name: "data__sz", Type: uint32Type},
				},
			},
			Linkage: btf.ExternFunc,
		},
		&btf.Func{
			Name: "bpf_ksock_release",
			Type: &btf.FuncProto{
				Return: &btf.Void{},
				Params: []btf.FuncParam{
					{Name: "ks", Type: ksockPtr},
				},
			},
			Linkage: btf.ExternFunc,
		},
	}
}

func fileDynptrKfuncBTFTypes() []btf.Type {
	fileStruct := &btf.Struct{Name: "file"}
	dynptrStruct := &btf.Struct{Name: "bpf_dynptr"}
	filePtr := &btf.Pointer{Target: fileStruct}
	dynptrPtr := &btf.Pointer{Target: dynptrStruct}
	int32Type := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	uint32Type := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	return []btf.Type{
		&btf.Func{
			Name: "bpf_dynptr_from_file",
			Type: &btf.FuncProto{
				Return: int32Type,
				Params: []btf.FuncParam{
					{Name: "file", Type: filePtr},
					{Name: "flags", Type: uint32Type},
					{Name: "ptr__uninit", Type: dynptrPtr},
				},
			},
			Linkage: btf.ExternFunc,
		},
		&btf.Func{
			Name: "bpf_dynptr_file_discard",
			Type: &btf.FuncProto{
				Return: int32Type,
				Params: []btf.FuncParam{
					{Name: "dynptr", Type: dynptrPtr},
				},
			},
			Linkage: btf.ExternFunc,
		},
	}
}

func rcuKfuncBTFTypes() []btf.Type {
	emptyProto := &btf.FuncProto{Return: &btf.Void{}}
	return []btf.Type{
		&btf.Func{Name: "bpf_rcu_read_lock", Type: emptyProto, Linkage: btf.ExternFunc},
		&btf.Func{Name: "bpf_rcu_read_unlock", Type: emptyProto, Linkage: btf.ExternFunc},
	}
}

type dynamicObjectCallKind uint8

const (
	dynamicObjectAllocate dynamicObjectCallKind = iota + 1
	dynamicObjectRelease
	dynamicObjectKptrAcquire
	dynamicObjectKptrSwap
	dynamicObjectKptrStore
	dynamicObjectKptrSet
	dynamicObjectKptrClear
	dynamicObjectDialUDP
	dynamicObjectSocketWrite
	dynamicObjectSocketRelease
	dynamicObjectFragmentReader
	dynamicObjectBinaryFile
	dynamicObjectFileReadAt
)

type dynamicObjectCall struct {
	Kind         dynamicObjectCallKind
	Object       types.Type
	BTF          btf.Type
	Origin       *InstructionIR
	Kfunc        string
	Slot         kptrSlotTarget
	PtrExtractIR *InstructionIR
	ErrExtractIR *InstructionIR
	InputNil     bool
}

// objectOwnershipFunctionPlan connects each source intrinsic to its typed BTF
// object and records the control-flow proof consumed by lowering.
type objectOwnershipFunctionPlan struct {
	CallsIR            map[*InstructionIR]dynamicObjectCall
	DeferredReleasesIR map[*InstructionIR]dynamicObjectCall
	Allocations        []*InstructionIR
	Proofs             []ProofWitness
	MaxLive            int
	KsockLayout        any
	FileLayout         any
}

type dynamicObjectCompilation struct {
	FunctionIRs       map[*FunctionIR]*objectOwnershipFunctionPlan
	HasTaskOwnership  bool
	HasKernelSocket   bool
	HasFileReader     bool
	HasFragmentReader bool
	HasRCU            bool
	KsockLayout       any
	FileLayout        any
}

func (plan *objectOwnershipFunctionPlan) Call(call *InstructionIR) (dynamicObjectCall, bool) {
	if plan == nil {
		return dynamicObjectCall{}, false
	}
	operation, ok := plan.CallsIR[call]
	return operation, ok
}

func (plan *objectOwnershipFunctionPlan) DeferredRelease(call *InstructionIR) (dynamicObjectCall, bool) {
	if plan == nil {
		return dynamicObjectCall{}, false
	}
	operation, ok := plan.DeferredReleasesIR[call]
	return operation, ok
}

type objectLifeState uint8

const (
	objectLifeAbsent objectLifeState = 1 << iota
	objectLifeNil
	objectLifeOwned
	objectLifeDeferred
	objectLifeReleased
	objectLifeTransferred
)

func validateDynamicObjectUses(function *FunctionIR, plan *objectOwnershipFunctionPlan, allocation *InstructionIR) error {
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if !instructionUsesAllocation(function, instruction, allocation, plan) {
				continue
			}
			if err := validateDynamicObjectUse(function, plan, allocation, instruction); err != nil {
				return err
			}
		}
	}
	return validateDynamicObjectFlow(function, plan, allocation)
}

func validateDynamicObjectUse(function *FunctionIR, plan *objectOwnershipFunctionPlan, allocation, instruction *InstructionIR) error {
	if instruction == nil || allocation == nil {
		return nil
	}
	if instruction == allocation {
		return nil
	}
	tokenValue := allocationTokenValue(allocation, plan)
	switch instruction.Operation {
	case IROpExtract:
		if len(instruction.Args) != 0 && instruction.Args[0] == allocation.ID {
			return nil
		}
	case IROpMakeInterface:
		if len(instruction.Args) != 0 && dynamicObjectOrigin(function, instruction.Args[0], plan) == allocation &&
			supportedStaticInterfaceValueIR(function, instruction) {
			return nil
		}
	case IROpBinOp:
		if (instruction.Token == token.EQL || instruction.Token == token.NEQ) && len(instruction.Args) >= 2 &&
			((isObjectAllocationValue(function, instruction.Args[0], allocation, plan) && isNilIRValue(function, instruction.Args[1])) ||
				(isObjectAllocationValue(function, instruction.Args[1], allocation, plan) && isNilIRValue(function, instruction.Args[0]))) {
			return nil
		}
	case IROpFieldAddr, IROpIndexAddr:
		if len(instruction.Args) != 0 && (dynamicObjectOrigin(function, instruction.Args[0], plan) == allocation ||
			arenaValueHasOrigin(function, instruction.Args[0], tokenValue, make(map[ValueID]bool))) {
			return nil
		}
	case IROpStore:
		if len(instruction.Args) >= 2 && arenaValueHasOrigin(function, instruction.Args[0], tokenValue, make(map[ValueID]bool)) &&
			!arenaValueHasOrigin(function, instruction.Args[1], tokenValue, make(map[ValueID]bool)) {
			return nil
		}
		if len(instruction.Args) >= 2 && isObjectAllocationValue(function, instruction.Args[1], allocation, plan) {
			storage := function.Value(instruction.Args[0])
			if storage != nil && storage.Def != nil && storage.Def.Operation == IROpAlloc && !storage.Def.Heap {
				return nil
			}
		}
	case IROpUnOp:
		if instruction.Token == token.MUL && len(instruction.Args) != 0 &&
			(dynamicObjectOrigin(function, instruction.Args[0], plan) == allocation ||
				arenaValueHasOrigin(function, instruction.Args[0], tokenValue, make(map[ValueID]bool)) ||
				localStoredObjectOrigin(function, instruction.Args[0], plan, make(map[ValueID]bool)) == allocation) {
			return nil
		}
	case IROpCall:
		if objectCall, ok := plan.Call(instruction); ok && objectCall.Origin == allocation {
			switch objectCall.Kind {
			case dynamicObjectRelease, dynamicObjectKptrStore, dynamicObjectKptrSwap, dynamicObjectSocketWrite, dynamicObjectSocketRelease:
				return nil
			}
		}
	case IROpDefer:
		if deferred, ok := plan.DeferredRelease(instruction); ok && deferred.Origin == allocation {
			return nil
		}
	}
	return dynamicObjectSourceError(function, instruction.Position,
		"owned object pointer may only be nil-checked, accessed while live, and passed to its matching release or transfer operation; aliases, returns, stores, callbacks, and ordinary calls are not proven safe")
}

func isNilIRValue(function *FunctionIR, id ValueID) bool {
	value := function.Value(id)
	return value != nil && value.IsNil()
}

func supportedStaticInterfaceValueIR(function *FunctionIR, instruction *InstructionIR) bool {
	if function == nil || instruction == nil || instruction.Operation != IROpMakeInterface || len(instruction.Args) == 0 {
		return false
	}
	concrete := function.Value(instruction.Args[0])
	if concrete == nil || !supportedInterfaceConcreteValue(concrete.Type) {
		return false
	}
	return staticInterfaceValueUsedOnlyByCallsIR(function, instruction.ID, make(map[ValueID]bool)) ||
		staticInterfaceValueHasPlannedAssertionIR(function, instruction)
}

func staticInterfaceValueUsedOnlyByCallsIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool) bool {
	if id == NoValue || visiting[id] {
		return false
	}
	value := function.Value(id)
	if value == nil {
		return false
	}
	visiting[id] = true
	defer delete(visiting, id)
	foundCall := false
	for _, user := range value.Users {
		if user == nil {
			return false
		}
		switch user.Operation {
		case IROpCall:
			call := user.Call
			if call == nil {
				return false
			}
			if staticInterfaceArgumentToResolvedCallIR(function, id, call) {
				foundCall = true
				continue
			}
			callee := objectCalleeForCall(nil, function, user)
			if isObjectWriteString(callee) && len(call.Args) > 0 && call.Args[0] == id {
				foundCall = true
				continue
			}
			if call.IsInvoke && call.Value == id && call.Method != nil && call.Method.Name() == "Write" && isIOWriterType(value.Type) {
				foundCall = true
				continue
			}
			if call.IsInvoke && call.Value == id && call.Method != nil && call.Method.Name() == "ReadAt" && isIOReaderAtType(value.Type) {
				foundCall = true
				continue
			}
			return false
		case IROpPhi:
			containsValue := false
			for _, edge := range user.PhiEdges {
				if edge.Value == id {
					containsValue = true
					break
				}
			}
			if !containsValue || !staticInterfaceValueUsedOnlyByCallsIR(function, user.ID, visiting) {
				return false
			}
			foundCall = true
		default:
			return false
		}
	}
	return foundCall
}

// staticInterfaceArgumentToResolvedCallIR accepts a concrete interface value
// passed to a statically known function whose corresponding parameter is an
// interface. The call planner specializes that parameter from this concrete
// argument; the callee's escape summary still decides whether its storage may
// be retained.
func staticInterfaceArgumentToResolvedCallIR(function *FunctionIR, id ValueID, call *CallCommonIR) bool {
	if function == nil || id == NoValue || call == nil || call.IsInvoke || call.StaticCallee == nil {
		return false
	}
	concrete := objectConcreteType(nil, function, id, make(map[ValueID]bool))
	if concrete == nil {
		return false
	}
	parameters := call.StaticCallee.Signature
	if parameters == nil {
		return false
	}
	parameterOffset := 0
	if parameters.Recv() != nil {
		parameterOffset = 1
	}
	for argumentIndex, argument := range call.Args {
		if argument != id {
			continue
		}
		parameterIndex := argumentIndex - parameterOffset
		if parameterIndex < 0 || parameterIndex >= parameters.Params().Len() {
			return false
		}
		parameterType := parameters.Params().At(parameterIndex).Type()
		if _, ok := types.Unalias(parameterType).Underlying().(*types.Interface); ok && types.AssignableTo(concrete, parameterType) {
			return true
		}
	}
	return false
}

func isIOWriterType(typ types.Type) bool {
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "io" && named.Obj().Name() == "Writer"
}

func validateDynamicObjectFlow(function *FunctionIR, plan *objectOwnershipFunctionPlan, allocation *InstructionIR) error {
	if function == nil || len(function.Blocks) == 0 || allocation == nil {
		return nil
	}
	incoming, _ := SolveDataflow(function, Dataflow[objectLifeState]{
		Init:  func(*FunctionIR) objectLifeState { return objectLifeAbsent },
		Clone: func(s objectLifeState) objectLifeState { return s },
		Transfer: func(blk *BlockIR, state *objectLifeState) {
			*state = transferObjectLife(function, blk, *state, plan, allocation)
		},
		Edge: func(from, to *BlockIR, state *objectLifeState) bool {
			if len(from.Instructions) != 0 {
				branch := from.Instructions[len(from.Instructions)-1]
				if branch.Operation == IROpIf && len(branch.Targets) == 2 {
					trueState, falseState := splitObjectLife(function, *state, branch.Args[0], allocation, plan)
					if to == branch.Targets[0] {
						*state = trueState
					} else if to == branch.Targets[1] {
						*state = falseState
					}
				}
			}
			return *state != 0
		},
		Join: func(dst *objectLifeState, src objectLifeState) bool {
			merged := *dst | src
			if merged == *dst {
				return false
			}
			*dst = merged
			return true
		},
	})

	for _, block := range function.Blocks {
		state, reachable := incoming[block]
		if !reachable {
			continue
		}
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpDefer {
				if deferred, ok := plan.DeferredRelease(instruction); ok && deferred.Origin == allocation {
					if state != objectLifeOwned {
						message := "deferred release requires a live owned reference"
						if state&objectLifeDeferred != 0 {
							message = "deferred release registered more than once for the same reference"
						} else if state&objectLifeReleased != 0 {
							message = "cannot defer release of an already released reference"
						} else if state&objectLifeTransferred != 0 {
							message = "cannot defer release of a transferred reference"
						}
						return dynamicObjectSourceError(function, instruction.Position, message)
					}
					state = objectLifeDeferred
					continue
				}
			}
			if instruction.Operation == IROpCall {
				if callTargetName(instruction.Call) == "TailCall" && state&(objectLifeOwned|objectLifeDeferred) != 0 {
					return dynamicObjectSourceError(function, instruction.Position, "tail call cannot execute while owned or deferred references are live")
				}
				if instruction == allocation {
					if state&(objectLifeOwned|objectLifeDeferred) != 0 {
						return dynamicObjectSourceError(function, instruction.Position, "allocation may execute again while a previous object from this allocation site is still owned")
					}
					state = objectLifeNil | objectLifeOwned
					continue
				}
				if objectCall, ok := plan.Call(instruction); ok && objectCall.Origin == allocation {
					switch objectCall.Kind {
					case dynamicObjectRelease, dynamicObjectSocketRelease:
						if state != objectLifeOwned {
							message := "release requires a nil-check that proves the object is live and owned"
							if state&objectLifeDeferred != 0 {
								message = "manual release conflicts with scheduled deferred release"
							} else if state&objectLifeReleased != 0 {
								message = "release the same object more than once"
							}
							return dynamicObjectSourceError(function, instruction.Position, message)
						}
						state = objectLifeReleased
						continue
					case dynamicObjectSocketWrite:
						if state != objectLifeOwned && state != objectLifeDeferred && state != (objectLifeOwned|objectLifeDeferred) {
							return dynamicObjectSourceError(function, instruction.Position, "KernelSocket.Write requires a live owned socket reference")
						}
						continue
					case dynamicObjectKptrStore, dynamicObjectKptrSwap:
						if state != objectLifeOwned {
							if state&objectLifeDeferred != 0 {
								return dynamicObjectSourceError(function, instruction.Position, "reference was transferred on the successful path; deferred Close would consume it again")
							}
							return dynamicObjectSourceError(function, instruction.Position, "Kptr transfer requires a live owned input reference")
						}
						state = objectLifeTransferred
						continue
					}
				}
			}
			if instructionUsesAllocation(function, instruction, allocation, plan) {
				switch instruction.Operation {
				case IROpBinOp:
					if state&(objectLifeReleased|objectLifeAbsent) != 0 {
						return dynamicObjectSourceError(function, instruction.Position, "owned object nil-check occurs outside its live allocation")
					}
				case IROpFieldAddr, IROpIndexAddr, IROpUnOp:
					if instruction.Operation == IROpFieldAddr && instruction.FieldIdx == 0 && isKernelSocketPointerType(instruction.Type, "") {
						continue
					}
					if state != objectLifeOwned && state != objectLifeDeferred {
						return dynamicObjectSourceError(function, instruction.Position, "owned object dereference requires a preceding non-nil check and a live ownership reference")
					}
				}
			}
			if instruction.Operation == IROpReturn && state&objectLifeOwned != 0 {
				return dynamicObjectSourceError(function, instruction.Position, "owned object is not released on this return path")
			}
			if instruction.Operation == IROpPanic && state&(objectLifeOwned|objectLifeDeferred) != 0 {
				return dynamicObjectSourceError(function, instruction.Position, "owned object is not released on this panic path")
			}
		}
		if len(block.Successors) == 0 && state&objectLifeOwned != 0 {
			return dynamicObjectSourceError(function, allocation.Position, "owned object may reach a function exit without its matching release")
		}
	}
	return nil
}

func callTargetName(call *CallCommonIR) string {
	if call == nil {
		return ""
	}
	if call.StaticCallee != nil {
		return call.StaticCallee.Name
	}
	if call.StaticExt != nil {
		return objectCallTargetName(objectCallee{
			Name: call.StaticExt.Name, OriginName: func() string {
				if call.StaticExt.Origin != nil {
					return call.StaticExt.Origin.Name
				}
				return ""
			}(),
		})
	}
	if call.Method != nil {
		return call.Method.Name()
	}
	return call.Builtin
}

func transferObjectLife(function *FunctionIR, block *BlockIR, state objectLifeState, plan *objectOwnershipFunctionPlan, allocation *InstructionIR) objectLifeState {
	for _, instruction := range block.Instructions {
		if instruction.Operation == IROpDefer {
			if deferred, ok := plan.DeferredRelease(instruction); ok && deferred.Origin == allocation {
				state &^= objectLifeOwned
				state |= objectLifeDeferred
				continue
			}
		}
		if instruction.Operation != IROpCall {
			continue
		}
		if instruction == allocation {
			state = objectLifeNil | objectLifeOwned
			continue
		}
		if objectCall, ok := plan.Call(instruction); ok && objectCall.Origin == allocation {
			switch objectCall.Kind {
			case dynamicObjectRelease, dynamicObjectSocketRelease:
				state &^= objectLifeOwned
				state |= objectLifeReleased
			case dynamicObjectKptrStore, dynamicObjectKptrSwap:
				if state&objectLifeOwned != 0 {
					state &^= objectLifeOwned
					state |= objectLifeTransferred
				}
			}
		}
	}
	return state
}

func splitObjectLife(function *FunctionIR, state objectLifeState, condition ValueID, allocation *InstructionIR, plan *objectOwnershipFunctionPlan) (objectLifeState, objectLifeState) {
	value := function.Value(condition)
	if value == nil || value.Def == nil || value.Def.Operation != IROpBinOp ||
		(value.Def.Token != token.EQL && value.Def.Token != token.NEQ) || len(value.Def.Args) < 2 {
		return state, state
	}
	comparison := value.Def
	left, right := comparison.Args[0], comparison.Args[1]
	operator := comparison.Token
	if (isObjectAllocationValue(function, left, allocation, plan) && isNilIRValue(function, right)) ||
		(isObjectAllocationValue(function, right, allocation, plan) && isNilIRValue(function, left)) {
		nilState := state & objectLifeNil
		nonNilState := state & (objectLifeOwned | objectLifeDeferred | objectLifeReleased | objectLifeTransferred | objectLifeAbsent)
		if operator == token.EQL {
			return nilState, nonNilState
		}
		return nonNilState, nilState
	}
	allocCall, _ := plan.Call(allocation)
	if (allocCall.Kind == dynamicObjectDialUDP || allocCall.Kind == dynamicObjectKptrAcquire) && allocCall.ErrExtractIR != nil {
		if (left == allocCall.ErrExtractIR.ID && isNilIRValue(function, right)) || (right == allocCall.ErrExtractIR.ID && isNilIRValue(function, left)) {
			okState := state & (objectLifeOwned | objectLifeDeferred | objectLifeReleased | objectLifeTransferred | objectLifeAbsent)
			errState := state & objectLifeNil
			if operator == token.EQL {
				return okState, errState
			}
			return errState, okState
		}
	}
	if allocCall.Kind == dynamicObjectKptrSwap && allocCall.ErrExtractIR != nil &&
		((left == allocCall.ErrExtractIR.ID && isNilIRValue(function, right)) || (right == allocCall.ErrExtractIR.ID && isNilIRValue(function, left))) {
		errState := state & objectLifeNil
		if operator == token.EQL {
			return state, errState
		}
		return errState, state
	}
	for _, block := range function.Blocks {
		for _, candidate := range block.Instructions {
			callInfo, ok := plan.Call(candidate)
			if !ok || callInfo.Origin != allocation {
				continue
			}
			var errValue ValueID
			if callInfo.Kind == dynamicObjectKptrStore {
				errValue = candidate.ID
			} else if callInfo.Kind == dynamicObjectKptrSwap && callInfo.ErrExtractIR != nil {
				errValue = callInfo.ErrExtractIR.ID
			}
			if errValue == NoValue || !((left == errValue && isNilIRValue(function, right)) || (right == errValue && isNilIRValue(function, left))) {
				continue
			}
			transferredState := state & (objectLifeTransferred | objectLifeNil | objectLifeAbsent)
			ownedState := state & (objectLifeOwned | objectLifeDeferred | objectLifeNil | objectLifeAbsent)
			if operator == token.EQL {
				return transferredState, ownedState
			}
			return ownedState, transferredState
		}
	}
	return state, state
}

func fragmentDynptrBTF() *btf.Func {
	return &btf.Func{Name: "bpf_dynptr_from_xdp", Linkage: btf.ExternFunc, Type: &btf.FuncProto{
		Return: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
		Params: []btf.FuncParam{
			{Name: "xdp", Type: &btf.Pointer{Target: &btf.Struct{Name: "xdp_md"}}},
			{Name: "flags", Type: &btf.Int{Name: "u64", Size: 8}},
			{Name: "ptr__uninit", Type: &btf.Pointer{Target: &btf.Struct{Name: "bpf_dynptr"}}},
		}}}
}


type arenaOperationKind uint8

const (
	arenaAllocatePages arenaOperationKind = iota + 1
	arenaFree
)

type arenaOperation struct {
	Kind        arenaOperationKind
	MapName     string
	MapGlobal   *GlobalIR
	ValueType   types.Type
	Pages       uint32
	Origin      *InstructionIR
	Instruction *InstructionIR
}

type arenaFunctionPlan struct {
	Function    *FunctionIR
	Calls       map[*InstructionIR]arenaOperation
	defers      map[*InstructionIR]arenaOperation
	Defers      map[*InstructionIR]arenaOperation
	Allocations []*InstructionIR
	Proofs      []ProofWitness
}

type arenaCompilation struct {
	Functions map[*FunctionIR]*arenaFunctionPlan
}

func (plan *arenaFunctionPlan) Call(call *InstructionIR) (arenaOperation, bool) {
	if plan == nil {
		return arenaOperation{}, false
	}
	operation, ok := plan.Calls[call]
	return operation, ok
}

func isArenaResourceMethod(target any, packagePath string) bool {
	var signature *types.Signature
	var name string
	switch target := target.(type) {
	case *CallCommonIR:
		if target == nil {
			return false
		}
		name = arenaCallMethodName(target)
		signature = arenaCallSignature(target)
	case interface {
		Name() string
		Type() types.Type
	}:
		name = target.Name()
		signature, _ = target.Type().(*types.Signature)
	default:
		return false
	}
	if signature == nil || signature.Recv() == nil {
		return false
	}
	if index := strings.IndexByte(name, '['); index >= 0 {
		name = name[:index]
	}
	if name != "Alloc" && name != "AllocPages" && name != "Free" {
		return false
	}
	receiver := types.Unalias(signature.Recv().Type())
	if pointer, ok := receiver.(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	named, ok := receiver.(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == "Arena"
}

// planArenaOwnership accepts only fixed, explicitly allocated arena regions
// whose allocation and release can be paired along every reachable CFG path.
func planArenaOwnership(module *ModuleIR, resources map[string]mapResource, packagePath string, objectOutput bool) (*arenaCompilation, error) {
	if module == nil || module.Entry == nil {
		return nil, FormatError("ruraq: arena analysis requires a verified module IR")
	}
	compilation := &arenaCompilation{
		Functions: make(map[*FunctionIR]*arenaFunctionPlan),
	}
	for _, functionIR := range module.Functions {
		var calls []*InstructionIR
		var defers []*InstructionIR
		for _, block := range functionIR.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Call == nil || !isArenaResourceMethod(instruction.Call, packagePath) {
					continue
				}
				switch instruction.Operation {
				case IROpCall:
					calls = append(calls, instruction)
				case IROpDefer:
					defers = append(defers, instruction)
				}
			}
		}
		if len(calls) == 0 && len(defers) == 0 {
			continue
		}
		var firstPos token.Pos
		if len(calls) != 0 {
			firstPos = calls[0].Position
		} else {
			firstPos = defers[0].Position
		}
		if !objectOutput {
			return nil, arenaSourceError(functionIR, firstPos, "Arena allocation requires CompileObject so the BPF_MAP_TYPE_ARENA map and kfunc references remain intact")
		}
		if functionIR.Source == nil || functionIR.Source.TypesSizes == nil || functionIR.Source.Fset == nil {
			return nil, arenaSourceError(functionIR, firstPos, "arena layout requires source metadata and target Go type sizes")
		}
		functionPlan := &arenaFunctionPlan{
			Function: functionIR,
			Calls:    make(map[*InstructionIR]arenaOperation),
			defers:   make(map[*InstructionIR]arenaOperation),
			Defers:   make(map[*InstructionIR]arenaOperation),
		}
		compilation.Functions[functionIR] = functionPlan
		for _, call := range calls {
			if len(call.Call.Args) == 0 {
				return nil, arenaSourceError(functionIR, call.Position, "Arena methods require a package-level Arena declaration")
			}
			global := arenaGlobalFromValue(functionIR, call.Call.Args[0])
			if global == nil {
				return nil, arenaSourceError(functionIR, call.Position, "Arena receiver must be a static package-level declaration")
			}
			resource, ok := resources[global.Name]
			if !ok || resource.Kind != ebpf.Arena {
				return nil, arenaSourceError(functionIR, call.Position, "Arena declaration was not discovered as a BPF arena map")
			}
			methodName := arenaCallMethodName(call.Call)
			if methodName == "Alloc" || methodName == "AllocPages" {
				wantArgs, pages := 1, uint32(1)
				if methodName == "AllocPages" {
					wantArgs = 2
				}
				if len(call.Call.Args) != wantArgs || arenaCallResults(call.Call) != 1 {
					return nil, arenaSourceError(functionIR, call.Position, "Arena allocation requires a pointer result and a compile-time page count")
				}
				objectType, err := dynamicObjectType(call.Type)
				if err != nil {
					return nil, arenaSourceError(functionIR, call.Position, "Arena.AllocPages: "+err.Error())
				}
				if !dynamicObjectFieldsSupported(objectType, make(map[types.Type]bool)) {
					return nil, arenaSourceError(functionIR, call.Position, "Arena.AllocPages supports only fixed scalar, array, and struct fields")
				}
				if methodName == "AllocPages" {
					var err error
					pages, err = arenaPageCount(functionIR, call.Call.Args[1], resource.MaxEntries)
					if err != nil {
						return nil, arenaSourceError(functionIR, call.Position, err.Error())
					}
				}
				objectSize := functionIR.Source.TypesSizes.Sizeof(objectType)
				pageCapacity := uint64(pages) * 4096
				if objectSize <= 0 || uint64(objectSize) > pageCapacity {
					if methodName == "Alloc" {
						return nil, arenaSourceError(functionIR, call.Position, "Arena.Alloc element layout must fit in one 4 KiB page; use AllocPages[T](n) for larger values")
					}
					return nil, arenaSourceError(functionIR, call.Position, "Arena.AllocPages element layout must fit in its allocated pages")
				}
				operation := arenaOperation{
					Kind: arenaAllocatePages, MapName: resource.Name, MapGlobal: global,
					ValueType: objectType, Pages: pages, Instruction: call,
				}
				functionPlan.addCall(call, operation)
				functionPlan.Allocations = append(functionPlan.Allocations, call)
				continue
			}
			if methodName != "Free" || len(call.Call.Args) != 2 || arenaCallResults(call.Call) != 0 {
				return nil, arenaSourceError(functionIR, call.Position, "Arena.Free requires an owned pointer")
			}
			operation, err := planArenaFree(functionIR, functionPlan, global, resource, call.Call.Args[1], call.Position, call)
			if err != nil {
				return nil, err
			}
			functionPlan.addCall(call, operation)
		}
		for _, deferred := range defers {
			if arenaCallMethodName(deferred.Call) != "Free" || len(deferred.Call.Args) != 2 || arenaCallResults(deferred.Call) != 0 {
				return nil, arenaSourceError(functionIR, deferred.Position, "deferred Arena.Free requires an owned pointer")
			}
			global := arenaGlobalFromValue(functionIR, deferred.Call.Args[0])
			if global == nil {
				return nil, arenaSourceError(functionIR, deferred.Position, "Arena receiver must be a static package-level declaration")
			}
			resource, ok := resources[global.Name]
			if !ok || resource.Kind != ebpf.Arena {
				return nil, arenaSourceError(functionIR, deferred.Position, "Arena declaration was not discovered as a BPF arena map")
			}
			operation, err := planArenaFree(functionIR, functionPlan, global, resource, deferred.Call.Args[1], deferred.Position, deferred)
			if err != nil {
				return nil, err
			}
			functionPlan.addDefer(deferred, operation)
		}
		for _, allocation := range functionPlan.Allocations {
			if err := validateArenaLifetime(functionIR, functionPlan, allocation); err != nil {
				return nil, err
			}
			proof := ProofWitness{
				Rule: ProofOwnership, Function: arenaQualifiedFunction(functionIR),
				Position: allocation.Position, Subject: "BPF arena allocation lifetime",
				Reason: "the nullable arena pointer is checked before access, accesses remain within the typed element, and every reachable exit frees the matching page allocation exactly once",
				Origin: functionIR.Value(allocation.ID), Target: "bpf_arena_alloc_pages / bpf_arena_free_pages",
			}
			functionPlan.Proofs = append(functionPlan.Proofs, proof)
			module.Proofs = append(module.Proofs, proof)
		}
	}
	if len(compilation.Functions) == 0 {
		return nil, nil
	}
	return compilation, nil
}

func (plan *arenaFunctionPlan) addCall(instruction *InstructionIR, operation arenaOperation) {
	plan.Calls[instruction] = operation
}

func (plan *arenaFunctionPlan) addDefer(instruction *InstructionIR, operation arenaOperation) {
	plan.defers[instruction] = operation
	plan.Defers[instruction] = operation
}

func (plan *arenaFunctionPlan) deferOperation(instruction *InstructionIR) (arenaOperation, bool) {
	if plan == nil {
		return arenaOperation{}, false
	}
	operation, ok := plan.defers[instruction]
	return operation, ok
}

func planArenaFree(function *FunctionIR, plan *arenaFunctionPlan, global *GlobalIR, resource mapResource, pointer ValueID, position token.Pos, instruction *InstructionIR) (arenaOperation, error) {
	origin := arenaAllocationOrigin(function, pointer, plan)
	if origin == nil {
		return arenaOperation{}, arenaSourceError(function, position, "Arena.Free requires the original local result of Arena.Alloc or Arena.AllocPages")
	}
	allocation := plan.Calls[origin]
	pointerValue := function.Value(pointer)
	originValue := function.Value(origin.ID)
	if allocation.MapGlobal != global || pointerValue == nil || originValue == nil || !types.Identical(types.Unalias(originValue.Type), types.Unalias(pointerValue.Type)) {
		return arenaOperation{}, arenaSourceError(function, position, "Arena.Free receiver and pointer type must match the originating allocation")
	}
	return arenaOperation{
		Kind: arenaFree, MapName: resource.Name, MapGlobal: global,
		ValueType: allocation.ValueType, Pages: allocation.Pages, Origin: origin, Instruction: instruction,
	}, nil
}

func arenaPageCount(function *FunctionIR, value ValueID, maxPages uint32) (uint32, error) {
	constantValue := function.Value(value)
	if constantValue == nil || constantValue.Kind != ValConst || constantValue.Const == nil || constantValue.Const.Kind() != constant.Int {
		return 0, FormatError("arena page count must be a positive compile-time constant")
	}
	pages, ok := constant.Uint64Val(constantValue.Const)
	if !ok || pages == 0 || pages > uint64(maxPages) || pages > uint64(^uint32(0)) {
		return 0, FormatError("arena page count must be between 1 and the arena MaxPages capacity")
	}
	return uint32(pages), nil
}

func arenaAllocationOrigin(function *FunctionIR, value ValueID, plan *arenaFunctionPlan) *InstructionIR {
	if function == nil || plan == nil {
		return nil
	}
	valueIR := function.Value(value)
	if valueIR == nil || valueIR.Def == nil {
		return nil
	}
	if plan.Calls[valueIR.Def].Kind == arenaAllocatePages {
		return valueIR.Def
	}
	return nil
}

func arenaValueHasOrigin(function *FunctionIR, value ValueID, allocation ValueID, seen map[ValueID]bool) bool {
	if value == NoValue {
		return false
	}
	if value == allocation {
		return true
	}
	if seen[value] {
		return false
	}
	seen[value] = true
	valueIR := function.Value(value)
	if valueIR == nil || valueIR.Def == nil {
		return false
	}
	instruction := valueIR.Def
	switch instruction.Operation {
	case IROpFieldAddr, IROpIndexAddr, IROpConvert, IROpChangeType, IROpChangeInterface, IROpMakeInterface:
		return len(instruction.Args) != 0 && arenaValueHasOrigin(function, instruction.Args[0], allocation, seen)
	case IROpMakeClosure:
		for _, binding := range instruction.Args[1:] {
			if arenaValueHasOrigin(function, binding, allocation, seen) {
				return true
			}
		}
	case IROpPhi:
		for _, edge := range instruction.PhiEdges {
			if arenaValueHasOrigin(function, edge.Value, allocation, seen) {
				return true
			}
		}
	}
	return false
}

func arenaInstructionUsesOrigin(function *FunctionIR, instruction *InstructionIR, allocation ValueID) bool {
	for _, operand := range instruction.Args {
		if arenaValueHasOrigin(function, operand, allocation, make(map[ValueID]bool)) {
			return true
		}
	}
	return false
}

func validateArenaLifetime(function *FunctionIR, plan *arenaFunctionPlan, allocation *InstructionIR) error {
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if !arenaInstructionUsesOrigin(function, instruction, allocation.ID) {
				continue
			}
			switch instruction.Operation {
			case IROpBinOp:
				if arenaIsNilComparison(function, instruction, allocation.ID) {
					continue
				}
			case IROpFieldAddr:
				if len(instruction.Args) > 0 && arenaValueHasOrigin(function, instruction.Args[0], allocation.ID, make(map[ValueID]bool)) {
					continue
				}
			case IROpIndexAddr:
				if len(instruction.Args) > 0 && arenaValueHasOrigin(function, instruction.Args[0], allocation.ID, make(map[ValueID]bool)) {
					continue
				}
			case IROpStore:
				if len(instruction.Args) > 1 && arenaValueHasOrigin(function, instruction.Args[0], allocation.ID, make(map[ValueID]bool)) &&
					!arenaValueHasOrigin(function, instruction.Args[1], allocation.ID, make(map[ValueID]bool)) {
					continue
				}
			case IROpUnOp:
				if instruction.Token == token.MUL && len(instruction.Args) != 0 && arenaValueHasOrigin(function, instruction.Args[0], allocation.ID, make(map[ValueID]bool)) {
					continue
				}
			case IROpCall:
				if operation, ok := plan.Calls[instruction]; ok && operation.Kind == arenaFree && operation.Origin == allocation {
					continue
				}
			case IROpDefer:
				if operation, ok := plan.deferOperation(instruction); ok && operation.Origin == allocation {
					continue
				}
			}
			return arenaSourceError(function, instruction.Position, "arena pointer may only be nil-checked, accessed while live, and released with Arena.Free or defer Arena.Free; aliases, returns, stores, callbacks, and ordinary calls are not proven safe")
		}
	}
	return validateArenaFlow(function, plan, allocation)
}

func validateArenaFlow(function *FunctionIR, plan *arenaFunctionPlan, allocation *InstructionIR) error {
	if len(function.Blocks) == 0 {
		return arenaSourceError(function, allocation.Position, "arena allocation has no reachable control-flow graph")
	}
	entry := function.Blocks[0]
	incoming := map[*BlockIR]objectLifeState{entry: objectLifeAbsent}
	queued := map[*BlockIR]bool{entry: true}
	queue := []*BlockIR{entry}
	for len(queue) != 0 {
		block := queue[0]
		queue = queue[1:]
		queued[block] = false
		state := transferArenaLife(block, incoming[block], plan, allocation)
		if len(block.Instructions) != 0 {
			branch := block.Instructions[len(block.Instructions)-1]
			if branch.Operation == IROpIf && len(branch.Args) == 1 && len(branch.Targets) == 2 {
				trueState, falseState := splitArenaLife(function, state, branch.Args[0], allocation.ID)
				if mergeArenaLife(incoming, branch.Targets[0], trueState) && !queued[branch.Targets[0]] {
					queue = append(queue, branch.Targets[0])
					queued[branch.Targets[0]] = true
				}
				if mergeArenaLife(incoming, branch.Targets[1], falseState) && !queued[branch.Targets[1]] {
					queue = append(queue, branch.Targets[1])
					queued[branch.Targets[1]] = true
				}
				continue
			}
		}
		for _, successor := range block.Successors {
			if mergeArenaLife(incoming, successor, state) && !queued[successor] {
				queue = append(queue, successor)
				queued[successor] = true
			}
		}
	}
	for _, block := range function.Blocks {
		state, reachable := incoming[block]
		if !reachable {
			continue
		}
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpDefer {
				if operation, ok := plan.deferOperation(instruction); ok && operation.Origin == allocation {
					if state != objectLifeOwned {
						message := "deferred Arena.Free requires a nil-check proving the allocation is live"
						if state&objectLifeDeferred != 0 {
							message = "deferred Arena.Free may be registered more than once for the same allocation"
						} else if state&objectLifeReleased != 0 {
							message = "cannot defer Arena.Free for an already released allocation"
						}
						return arenaSourceError(function, instruction.Position, message)
					}
					state = objectLifeDeferred
					continue
				}
			}
			if instruction.Operation == IROpCall {
				if instruction == allocation {
					if state&(objectLifeOwned|objectLifeDeferred) != 0 {
						return arenaSourceError(function, instruction.Position, "Arena.AllocPages may execute again while an earlier allocation from this site is live")
					}
					state = objectLifeNil | objectLifeOwned
					continue
				}
				if operation, ok := plan.Calls[instruction]; ok && operation.Kind == arenaFree && operation.Origin == allocation {
					if state != objectLifeOwned {
						message := "Arena.Free requires a nil-check proving the allocation is live"
						if state&objectLifeDeferred != 0 {
							message = "Arena.Free conflicts with a deferred release of the same allocation"
						} else if state&objectLifeReleased != 0 {
							message = "Arena.Free may release the same allocation more than once"
						}
						return arenaSourceError(function, instruction.Position, message)
					}
					state = objectLifeReleased
					continue
				}
			}
			if arenaInstructionUsesOrigin(function, instruction, allocation.ID) {
				switch instruction.Operation {
				case IROpBinOp:
					if state&(objectLifeReleased|objectLifeAbsent) != 0 {
						return arenaSourceError(function, instruction.Position, "arena nil-check occurs outside its live allocation")
					}
				case IROpFieldAddr, IROpIndexAddr, IROpUnOp:
					if state != objectLifeOwned && state != objectLifeDeferred {
						return arenaSourceError(function, instruction.Position, "arena dereference requires a non-nil check and a live allocation")
					}
				}
			}
			if instruction.Operation == IROpReturn && state&objectLifeOwned != 0 {
				return arenaSourceError(function, instruction.Position, "arena allocation is not freed on this return path")
			}
			if instruction.Operation == IROpPanic && state&objectLifeOwned != 0 {
				return arenaSourceError(function, instruction.Position, "arena allocation is not freed on this panic path")
			}
		}
		if len(block.Successors) == 0 && state&objectLifeOwned != 0 {
			return arenaSourceError(function, allocation.Position, "arena allocation may reach a function exit without Arena.Free or defer Arena.Free")
		}
	}
	return nil
}

func transferArenaLife(block *BlockIR, state objectLifeState, plan *arenaFunctionPlan, allocation *InstructionIR) objectLifeState {
	for _, instruction := range block.Instructions {
		if instruction.Operation == IROpDefer {
			if operation, ok := plan.deferOperation(instruction); ok && operation.Origin == allocation {
				state &^= objectLifeOwned
				state |= objectLifeDeferred
				continue
			}
		}
		if instruction.Operation != IROpCall {
			continue
		}
		if instruction == allocation {
			state = objectLifeNil | objectLifeOwned
			continue
		}
		if operation, ok := plan.Calls[instruction]; ok && operation.Kind == arenaFree && operation.Origin == allocation {
			state &^= objectLifeOwned
			state |= objectLifeReleased
		}
	}
	return state
}

func splitArenaLife(function *FunctionIR, state objectLifeState, condition, allocation ValueID) (objectLifeState, objectLifeState) {
	value := function.Value(condition)
	if value == nil || value.Def == nil || value.Def.Operation != IROpBinOp ||
		(value.Def.Token != token.EQL && value.Def.Token != token.NEQ) || len(value.Def.Args) != 2 {
		return state, state
	}
	left, right := value.Def.Args[0], value.Def.Args[1]
	if !((left == allocation && arenaIsNilValue(function, right)) || (right == allocation && arenaIsNilValue(function, left))) {
		return state, state
	}
	nilState := state & objectLifeNil
	nonNilState := state & (objectLifeOwned | objectLifeDeferred | objectLifeReleased | objectLifeAbsent)
	if value.Def.Token == token.EQL {
		return nilState, nonNilState
	}
	return nonNilState, nilState
}

func mergeArenaLife(states map[*BlockIR]objectLifeState, block *BlockIR, state objectLifeState) bool {
	if state == 0 {
		return false
	}
	merged := states[block] | state
	if merged == states[block] {
		return false
	}
	states[block] = merged
	return true
}

func arenaIsNilComparison(function *FunctionIR, instruction *InstructionIR, allocation ValueID) bool {
	if instruction.Token != token.EQL && instruction.Token != token.NEQ || len(instruction.Args) != 2 {
		return false
	}
	left, right := instruction.Args[0], instruction.Args[1]
	return left == allocation && arenaIsNilValue(function, right) || right == allocation && arenaIsNilValue(function, left)
}

func arenaIsNilValue(function *FunctionIR, value ValueID) bool {
	constant := function.Value(value)
	return constant != nil && constant.Kind == ValConst && constant.Const == nil
}

func arenaGlobalFromValue(function *FunctionIR, id ValueID) *GlobalIR {
	value := function.Value(id)
	if value == nil {
		return nil
	}
	if value.Kind == ValGlobal {
		return value.Global
	}
	if value.Def == nil || len(value.Def.Args) == 0 {
		return nil
	}
	switch value.Def.Operation {
	case IROpUnOp:
		if value.Def.Token == token.MUL {
			return arenaGlobalFromValue(function, value.Def.Args[0])
		}
	case IROpChangeType, IROpConvert:
		return arenaGlobalFromValue(function, value.Def.Args[0])
	}
	return nil
}

func arenaCallMethodName(call *CallCommonIR) string {
	if call == nil {
		return ""
	}
	name := ""
	if call.StaticCallee != nil {
		name = call.StaticCallee.Name
	} else if call.StaticExt != nil {
		name = call.StaticExt.Name
	}
	if index := strings.IndexByte(name, '['); index >= 0 {
		name = name[:index]
	}
	return name
}

func arenaCallResults(call *CallCommonIR) int {
	signature := arenaCallSignature(call)
	if signature == nil {
		return -1
	}
	return signature.Results().Len()
}

func arenaCallSignature(call *CallCommonIR) *types.Signature {
	if call == nil {
		return nil
	}
	if call.StaticCallee != nil {
		return call.StaticCallee.Signature
	}
	if call.StaticExt != nil {
		return call.StaticExt.Signature
	}
	return nil
}

func arenaQualifiedFunction(function *FunctionIR) string {
	if function == nil {
		return "<unknown function>"
	}
	if function.PkgPath == "" {
		return function.Name
	}
	return function.PkgPath + "." + function.Name
}

func arenaSourceError(function *FunctionIR, position token.Pos, message string) error {
	if function != nil && function.Source != nil && function.Source.Fset != nil {
		return wrapSourceError(function.Source.Fset, position, FormatError("%s", message))
	}
	return FormatError("%s", message)
}

// arenaKfuncBTFTypes returns the BTF declarations for arena kfuncs.
func arenaKfuncBTFTypes() []btf.Type {
	voidPointer := &btf.Pointer{Target: &btf.Void{}}
	u32 := &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	i32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	u64 := &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}
	return []btf.Type{
		&btf.Func{Name: "bpf_arena_alloc_pages", Linkage: btf.ExternFunc, Type: &btf.FuncProto{
			Return: voidPointer,
			Params: []btf.FuncParam{
				{Name: "p__map", Type: voidPointer}, {Name: "addr__ign", Type: voidPointer},
				{Name: "page_cnt", Type: u32}, {Name: "node_id", Type: i32}, {Name: "flags", Type: u64},
			},
		}},
		&btf.Func{Name: "bpf_arena_free_pages", Linkage: btf.ExternFunc, Type: &btf.FuncProto{
			Return: &btf.Void{},
			Params: []btf.FuncParam{
				{Name: "p__map", Type: voidPointer}, {Name: "ptr__ign", Type: voidPointer}, {Name: "page_cnt", Type: u32},
			},
		}},
	}
}

// Exported kptr, dynamic object ownership, and arena API for root package internal.
type (
	DynamicObjectCompilation    = dynamicObjectCompilation
	ObjectOwnershipFunctionPlan = objectOwnershipFunctionPlan
	DynamicObjectCall           = dynamicObjectCall
	ObjectCallee                = objectCallee
	ArenaCompilation            = arenaCompilation
	ArenaFunctionPlan           = arenaFunctionPlan
	ArenaOperation              = arenaOperation
	ObjectLifeState             = objectLifeState
)

const (
	DynamicObjectAllocate       = dynamicObjectAllocate
	DynamicObjectRelease        = dynamicObjectRelease
	DynamicObjectKptrSet        = dynamicObjectKptrSet
	DynamicObjectKptrClear      = dynamicObjectKptrClear
	DynamicObjectKptrSwap       = dynamicObjectKptrSwap
	DynamicObjectKptrStore      = dynamicObjectKptrStore
	DynamicObjectKptrAcquire    = dynamicObjectKptrAcquire
	DynamicObjectDialUDP        = dynamicObjectDialUDP
	DynamicObjectSocketWrite    = dynamicObjectSocketWrite
	DynamicObjectSocketRelease  = dynamicObjectSocketRelease
	DynamicObjectBinaryFile     = dynamicObjectBinaryFile
	DynamicObjectFileReadAt     = dynamicObjectFileReadAt
	DynamicObjectFragmentReader = dynamicObjectFragmentReader
	KsockOpWrite                = ksockOpWrite
	TaskAcquireKfunc            = taskAcquireKfunc
	TaskReleaseKfunc            = taskReleaseKfunc
	ArenaAllocatePages          = arenaAllocatePages
	ArenaFree                   = arenaFree
	ObjectLifeNil               = objectLifeNil
	ObjectLifeOwned             = objectLifeOwned
)

func PlanDynamicObjectOwnership(module *ModuleIR, resources map[string]mapResource, packagePath string, allowLocal bool) (*dynamicObjectCompilation, error) {
	return planDynamicObjectOwnership(module, resources, packagePath, allowLocal)
}
func PlanArenaOwnership(module *ModuleIR, resources map[string]mapResource, packagePath string, allowLocal bool) (*arenaCompilation, error) {
	return planArenaOwnership(module, resources, packagePath, allowLocal)
}
func ObjectCalleeForCall(module *ModuleIR, function *FunctionIR, instruction *InstructionIR) objectCallee {
	return objectCalleeForCall(module, function, instruction)
}
func ObjectConcreteType(module *ModuleIR, function *FunctionIR, id ValueID, seen map[ValueID]bool) types.Type {
	return objectConcreteType(module, function, id, seen)
}
func ObjectConcreteValueType(module *ModuleIR, function *FunctionIR, id ValueID) types.Type {
	return objectConcreteValueType(module, function, id)
}
func IsDynamicObjectIntrinsicIR(callee objectCallee, packagePath string) bool {
	return isDynamicObjectIntrinsicIR(callee, packagePath)
}
func IsObjectFileReaderIntrinsic(callee objectCallee, packagePath string) bool {
	return isObjectFileReaderIntrinsic(callee, packagePath)
}
func IsObjectReaderAt(callee objectCallee, packagePath string) bool {
	return isObjectReaderAt(callee, packagePath)
}
func IsObjectWriteString(callee objectCallee) bool { return isObjectWriteString(callee) }
func IsArenaResourceMethod(call *CallCommonIR, packagePath string) bool {
	return isArenaResourceMethod(call, packagePath)
}
func ResolveKptrMethodIR(callee objectCallee, packagePath string) (kptrMethodKind, types.Type, bool) {
	return resolveKptrMethodIR(callee, packagePath)
}
func ResolveKernelSocketOpIR(callee objectCallee, packagePath string) (kernelSocketOpKind, bool) {
	return resolveKernelSocketOpIR(callee, packagePath)
}
func DynamicObjectKfuncBTFTypes() []btf.Type {
	return dynamicObjectKfuncBTFTypes()
}
func KsockKfuncBTFTypes() []btf.Type       { return ksockKfuncBTFTypes() }
func FileDynptrKfuncBTFTypes() []btf.Type  { return fileDynptrKfuncBTFTypes() }
func FragmentDynptrBTF() *btf.Func         { return fragmentDynptrBTF() }
func TaskOwnershipBTFTypes() []btf.Type    { return taskOwnershipBTFTypes() }
func RCUKfuncBTFTypes() []btf.Type         { return rcuKfuncBTFTypes() }
func ArenaKfuncBTFTypes() []btf.Type       { return arenaKfuncBTFTypes() }
func ArenaPageCount(function *FunctionIR, value ValueID, maxPages uint32) (uint32, error) {
	return arenaPageCount(function, value, maxPages)
}
func ArenaAllocationOrigin(function *FunctionIR, value ValueID, plan *arenaFunctionPlan) *InstructionIR {
	return arenaAllocationOrigin(function, value, plan)
}
func ArenaValueHasOrigin(function *FunctionIR, value ValueID, allocation ValueID, seen map[ValueID]bool) bool {
	return arenaValueHasOrigin(function, value, allocation, seen)
}
func SplitArenaLife(function *FunctionIR, state objectLifeState, condition, allocation ValueID) (objectLifeState, objectLifeState) {
	return splitArenaLife(function, state, condition, allocation)
}
func ArenaIsNilComparison(function *FunctionIR, instruction *InstructionIR, allocation ValueID) bool {
	return arenaIsNilComparison(function, instruction, allocation)
}

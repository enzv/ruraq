// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"fmt"
	"go/constant"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
)

func (b *backend) lowerDynamicObjectCallIR(call *InstructionIR) error {
	ownership := functionPlanOwnership(b.functionPlan)
	if call == nil || call.Call == nil || ownership == nil {
		return FormatError("dynamic BPF objects require object BTF and local type-ID relocation support")
	}
	operation, ok := ownership.Call(call)
	if !ok {
		return FormatError("dynamic object call has no ownership proof in FunctionPlan")
	}
	registers, err := currentBPF.Helper.Arguments(2)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	switch operation.Kind {
	case dynamicObjectAllocate:
		if operation.Kfunc != "" {
			if len(call.Call.Args) != 1 {
				return FormatError("allocation method lost its checked receiver")
			}
			if err := b.loadIR(call.Call.Args[0], registers[0]); err != nil {
				return err
			}
			b.emit(kfuncCall(operation.Kfunc))
			return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
		}
		if operation.BTF == nil {
			return FormatError("NewObject has no checked local BTF type")
		}
		label := b.valueLabelIR(call.ID, "object_type_id")
		b.mark(label)
		b.emit(asm.LoadImm(registers[0], 0, asm.DWord))
		b.coreRelocations = append(b.coreRelocations, coreRelocation{
			Symbol:     label,
			Accessor:   "0",
			Kind:       coreTypeIDLocal,
			TargetType: operation.BTF,
		})
		b.emit(asm.Mov.Imm(registers[1], 0), kfuncCall("bpf_obj_new_impl"))
		return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
	case dynamicObjectRelease:
		if len(call.Call.Args) != 1 {
			return FormatError("DropObject lost its checked pointer argument")
		}
		if err := b.loadIR(call.Call.Args[0], registers[0]); err != nil {
			return err
		}
		if operation.Kfunc != "" {
			b.emit(kfuncCall(operation.Kfunc))
			if operation.Kfunc == taskReleaseKfunc {
				b.emit(asm.Mov.Imm(asm.R0, 0))
				return b.storeIR(call.ID, asm.R0)
			}
			return nil
		}
		b.emit(asm.Mov.Imm(registers[1], 0), kfuncCall("bpf_obj_drop_impl"))
	case dynamicObjectDialUDP:
		return b.lowerDialUDDIR(call)
	case dynamicObjectKptrAcquire:
		return b.lowerKptrAcquireIR(call, operation)
	case dynamicObjectKptrSwap:
		return b.lowerKptrSwapOrStoreIR(call, operation, false)
	case dynamicObjectKptrStore:
		return b.lowerKptrSwapOrStoreIR(call, operation, true)
	case dynamicObjectKptrSet:
		return b.lowerKptrSetIR(call, operation)
	case dynamicObjectKptrClear:
		return b.lowerKptrClearIR(call, operation)
	case dynamicObjectSocketWrite:
		return b.lowerKernelSocketWriteIR(call, call.Call.Args[0], call.Call.Args[1])
	case dynamicObjectSocketRelease:
		return b.lowerKernelSocketReleaseIR(call)
	case dynamicObjectBinaryFile:
		return b.lowerBinaryParametersFileIR(call)
	case dynamicObjectFileReadAt:
		if operation.Kfunc == "bpf_dynptr_from_xdp" {
			return b.lowerFragmentReadIR(call)
		}
		if len(call.Call.Args) != 3 {
			return FormatError("kernelFile.ReadAt requires a receiver, destination, and offset")
		}
		return b.lowerKernelFileReadAtIR(call, call.Call.Args[0], call.Call.Args[1], call.Call.Args[2])
	default:
		return FormatError("unknown dynamic object operation %d", operation.Kind)
	}
	return nil
}

func (b *backend) zeroValueStorageIR(value ValueID) {
	if register, ok := b.registersIR[value]; ok {
		b.emit(asm.Mov.Imm(register, 0))
	}
	if offset, ok := b.slotsIR[value]; ok {
		b.emit(asm.StoreImm(asm.R10, offset, 0, asm.DWord))
	}
}

func (b *backend) correlatedErrorBranchPointerIR(errValue ValueID) (ValueID, bool) {
	if b == nil || functionPlanOwnership(b.functionPlan) == nil {
		return NoValue, false
	}
	value := b.irValue(errValue)
	if value == nil || value.Def == nil {
		return NoValue, false
	}
	call := value.Def
	if call.Operation == IROpExtract {
		if call.FieldIdx != 1 || len(call.Args) == 0 {
			return NoValue, false
		}
		tuple := b.irValue(call.Args[0])
		if tuple == nil || tuple.Def == nil {
			return NoValue, false
		}
		call = tuple.Def
	}
	if call.Call == nil {
		return NoValue, false
	}
	operation, found := functionPlanOwnership(b.functionPlan).Call(call)
	if !found {
		return NoValue, false
	}
	if operation.Kind == dynamicObjectDialUDP || operation.Kind == dynamicObjectKptrAcquire {
		if operation.PtrExtractIR != nil {
			return operation.PtrExtractIR.ID, false
		}
	}
	if operation.Kind == dynamicObjectKptrSwap && !operation.InputNil && len(call.Call.Args) >= 2 {
		return call.Call.Args[1], true
	}
	if operation.Kind == dynamicObjectKptrStore && !operation.InputNil && len(call.Call.Args) >= 2 {
		return call.Call.Args[1], true
	}
	return NoValue, false
}

func (b *backend) emitErrnoFromSignedR0(dst asm.Register, prefix string) {
	negLabel := b.newLabel(prefix + "_neg")
	doneLabel := b.newLabel(prefix + "_done")
	// Sign-extend 32-bit int32 in R0 to 64-bit.
	b.emit(
		asm.LSh.Imm(asm.R0, 32),
		asm.ArSh.Imm(asm.R0, 32),
		asm.JSLT.Imm(asm.R0, 0, negLabel),
		// Unexpected non-negative error code => syscall.EIO (5)
		asm.LoadImm(dst, int64(bpfErrorTagErrno|uint64(linuxErrnoEIO)), asm.DWord),
		asm.Ja.Label(doneLabel),
	)
	b.mark(negLabel)
	b.emit(
		asm.Neg.Imm(asm.R0, 0),
		asm.Mov.Reg32(asm.R0, asm.R0),
		asm.LoadImm(dst, int64(bpfErrorTagErrno), asm.DWord),
		asm.Or.Reg(dst, asm.R0),
	)
	b.mark(doneLabel)
}

func (b *backend) lowerKptrAcquireIR(call *InstructionIR, op dynamicObjectCall) error {
	done := b.valueLabelIR(call.ID, "kptr_acq_done")
	empty := b.valueLabelIR(call.ID, "kptr_acq_empty")
	unavail := b.valueLabelIR(call.ID, "kptr_acq_unavail")
	useRCU := op.Slot.Resource.RequiresRCUOnKptrAcq && programContractIsSleepable(b.contract)

	// Step 1: Resolve slot pointer into R0.
	if op.Slot.IsGlobal {
		b.emit(
			asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference(op.Slot.MapName),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.ksockScratch)),
			kernelHelperInstruction(asm.FnMapLookupElem),
			asm.JEq.Imm(asm.R0, 0, unavail),
		)
	} else {
		if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
			return err
		}
		b.emit(asm.JEq.Imm(asm.R0, 0, unavail))
	}

	// Step 2: Enter RCU read-side critical section when required by sleepable contract.
	if useRCU {
		b.emit(
			asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R0, asm.DWord),
			kfuncCall("bpf_rcu_read_lock"),
			asm.LoadMem(asm.R0, asm.R10, b.ksockScratch+8, asm.DWord),
		)
	}

	// Step 3: Protected read of kptr slot.
	b.emit(
		asm.LoadMem(asm.R1, asm.R0, 0, asm.DWord),
		asm.JEq.Imm(asm.R1, 0, empty),
		kfuncCall(op.Kfunc),
		asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R0, asm.DWord),
	)
	if useRCU {
		b.emit(kfuncCall("bpf_rcu_read_unlock"))
	}
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, b.ksockScratch+8, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(empty)
	if useRCU {
		b.emit(kfuncCall("bpf_rcu_read_unlock"))
	}
	b.mark(unavail)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) emitKptrRelease(kfunc string) {
	if kfunc != "" {
		b.emit(kfuncCall(kfunc))
		return
	}
	b.emit(asm.Mov.Imm(asm.R2, 0), kfuncCall("bpf_obj_drop_impl"))
}

func (b *backend) lowerKptrSwapOrStoreIR(call *InstructionIR, op dynamicObjectCall, isStore bool) error {
	unavail := b.valueLabelIR(call.ID, "kptr_xchg_unavail")
	done := b.valueLabelIR(call.ID, "kptr_xchg_done")

	// Step 1: Resolve slot address into R1.
	if op.Slot.IsGlobal {
		b.emit(
			asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference(op.Slot.MapName),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.ksockScratch)),
			kernelHelperInstruction(asm.FnMapLookupElem),
			asm.JEq.Imm(asm.R0, 0, unavail),
			asm.Mov.Reg(asm.R1, asm.R0),
		)
	} else {
		if err := b.loadIR(call.Call.Args[0], asm.R1); err != nil {
			return err
		}
		b.emit(asm.JEq.Imm(asm.R1, 0, unavail))
	}

	// Step 2: Load new reference into R2 and exchange.
	if op.InputNil {
		b.emit(asm.Mov.Imm(asm.R2, 0))
	} else {
		if err := b.loadIR(call.Call.Args[1], asm.R2); err != nil {
			return err
		}
	}
	b.emit(kernelHelperInstruction(asm.FnKptrXchg))
	// Input reference has been consumed on the success path; clear its storage
	// so verifier-visible correlated error checks know it is no longer live.
	if !op.InputNil {
		b.zeroValueStorageIR(call.Call.Args[1])
	}

	if isStore {
		b.emit(
			asm.JEq.Imm(asm.R0, 0, done),
			asm.Mov.Reg(asm.R1, asm.R0),
		)
		b.emitKptrRelease(op.Kfunc)
		b.emit(asm.Ja.Label(done))

		b.mark(unavail)
		// When the map slot lookup fails (or the verifier explores the NULL
		// branch on kernels before 6.13), release the unconsumed input kptr.
		if !op.InputNil {
			if err := b.loadIR(call.Call.Args[1], asm.R1); err != nil {
				return err
			}
			b.zeroValueStorageIR(call.Call.Args[1])
			b.emit(asm.JEq.Imm(asm.R1, 0, done))
			b.emitKptrRelease(op.Kfunc)
		}
		b.mark(done)
		return nil
	}

	// Swap returns old *T (or nil on lookup failure).
	b.emit(asm.Ja.Label(done))
	b.mark(unavail)
	if !op.InputNil {
		unavailNil := b.valueLabelIR(call.ID, "kptr_xchg_unavail_nil")
		if err := b.loadIR(call.Call.Args[1], asm.R1); err != nil {
			return err
		}
		b.zeroValueStorageIR(call.Call.Args[1])
		b.emit(asm.JEq.Imm(asm.R1, 0, unavailNil))
		b.emitKptrRelease(op.Kfunc)
		b.mark(unavailNil)
	}
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerKptrSetIR(call *InstructionIR, op dynamicObjectCall) error {
	if op.BTF == nil || b.ksockScratch == 0 {
		return FormatError("atomic.Pointer.Store(new(v)) is missing checked object metadata or scratch storage")
	}
	unavailable := b.valueLabelIR(call.ID, "kptr_set_unavailable")
	allocated := b.valueLabelIR(call.ID, "kptr_set_allocated")
	dropOld := b.valueLabelIR(call.ID, "kptr_set_drop_old")
	done := b.valueLabelIR(call.ID, "kptr_set_done")
	typeID := b.newLabel("kptr_set_type_id")
	b.emit(asm.StoreImm(asm.R10, b.ksockScratch+8, 0, asm.DWord))
	b.mark(typeID)
	b.emit(asm.LoadImm(asm.R1, 0, asm.DWord))
	b.coreRelocations = append(b.coreRelocations, coreRelocation{Symbol: typeID, Accessor: "0", Kind: coreTypeIDLocal, TargetType: op.BTF})
	b.emit(asm.Mov.Imm(asm.R2, 0), kfuncCall("bpf_obj_new_impl"), asm.JEq.Imm(asm.R0, 0, unavailable), asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R0, asm.DWord))
	// Copy initialized value from the local *T allocation into the newly allocated kernel object.
	if err := b.loadIR(call.Call.Args[1], asm.R2); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R1, asm.R10, b.ksockScratch+8, asm.DWord))
	if err := b.copyAggregateFieldsZeroPadded(op.Object, asm.R2, 0, asm.R1, 0); err != nil {
		return err
	}
	if op.Slot.IsGlobal {
		b.emit(asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Word), asm.LoadMapPtr(asm.R1, 0).WithReference(op.Slot.MapName), asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(b.ksockScratch)), kernelHelperInstruction(asm.FnMapLookupElem), asm.JEq.Imm(asm.R0, 0, unavailable), asm.Mov.Reg(asm.R1, asm.R0))
	} else {
		if err := b.loadIR(call.Call.Args[0], asm.R1); err != nil {
			return err
		}
		b.emit(asm.JEq.Imm(asm.R1, 0, unavailable))
	}
	b.emit(asm.LoadMem(asm.R2, asm.R10, b.ksockScratch+8, asm.DWord), kernelHelperInstruction(asm.FnKptrXchg), asm.JEq.Imm(asm.R0, 0, allocated))
	b.mark(dropOld)
	b.emit(asm.Mov.Reg(asm.R1, asm.R0))
	b.emitKptrRelease(op.Kfunc)
	b.mark(allocated)
	b.emit(asm.Ja.Label(done))
	b.mark(unavailable)
	b.emit(asm.LoadMem(asm.R1, asm.R10, b.ksockScratch+8, asm.DWord), asm.JEq.Imm(asm.R1, 0, done))
	b.emitKptrRelease(op.Kfunc)
	b.mark(done)
	return nil
}

func (b *backend) lowerKptrClearIR(call *InstructionIR, op dynamicObjectCall) error {
	done := b.valueLabelIR(call.ID, "kptr_clear_done")
	if op.Slot.IsGlobal {
		b.emit(asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Word), asm.LoadMapPtr(asm.R1, 0).WithReference(op.Slot.MapName), asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(b.ksockScratch)), kernelHelperInstruction(asm.FnMapLookupElem), asm.JEq.Imm(asm.R0, 0, done), asm.Mov.Reg(asm.R1, asm.R0))
	} else {
		if err := b.loadIR(call.Call.Args[0], asm.R1); err != nil {
			return err
		}
		b.emit(asm.JEq.Imm(asm.R1, 0, done))
	}
	b.emit(asm.Mov.Imm(asm.R2, 0), kernelHelperInstruction(asm.FnKptrXchg), asm.JEq.Imm(asm.R0, 0, done), asm.Mov.Reg(asm.R1, asm.R0))
	b.emitKptrRelease(op.Kfunc)
	b.mark(done)
	return nil
}

func (b *backend) lowerDialUDDIR(call *InstructionIR) error {
	ownership := functionPlanOwnership(b.functionPlan)
	if ownership == nil || ownership.KsockLayout == nil {
		return FormatError("DialUDP requires reference kernel BTF with struct bpf_ksock, bpf_ksock_create_opts, and union bpf_ksock_addr")
	}
	layout, _ := ownership.KsockLayout.(*ksockBTFLayout)
	ptrOff, errOff, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("DialUDP tuple storage was not allocated")
	}
	errOutOff, hasErrOut := b.dialErrOutSlotsIR[call]
	if !hasErrOut {
		return FormatError("DialUDP error output slot was not allocated")
	}
	optsOff := b.ksockScratch
	addrOff := b.ksockScratch

	invalidAddr := b.valueLabelIR(call.ID, "dial_invalid")
	v6Opts := b.valueLabelIR(call.ID, "dial_v6_opts")
	doCreate := b.valueLabelIR(call.ID, "dial_create")
	createFailed := b.valueLabelIR(call.ID, "dial_create_fail")
	buildV6 := b.valueLabelIR(call.ID, "dial_addr_v6")
	buildV4In6 := b.valueLabelIR(call.ID, "dial_addr_v4in6")
	doConnect := b.valueLabelIR(call.ID, "dial_connect")
	connectFail := b.valueLabelIR(call.ID, "dial_connect_fail")
	done := b.valueLabelIR(call.ID, "dial_done")

	if len(call.Call.Args) != 3 {
		return FormatError("net.DialUDP requires (network, laddr, raddr) arguments")
	}
	netVal := b.irFunction.Value(call.Call.Args[0])
	if netVal == nil || netVal.Kind != ValConst || netVal.Const == nil || netVal.Const.Kind() != constant.String {
		return FormatError("net.DialUDP network must be constant \"udp\", \"udp4\", or \"udp6\"")
	}
	netName := constant.StringVal(netVal.Const)
	if netName != "udp" && netName != "udp4" && netName != "udp6" {
		return FormatError("net.DialUDP network %q is unsupported; use \"udp\", \"udp4\", or \"udp6\"", netName)
	}
	laddrVal := b.irFunction.Value(call.Call.Args[1])
	if laddrVal != nil && !laddrVal.IsNil() {
		return FormatError("net.DialUDP laddr must be nil in eBPF")
	}
	raddrVal := b.irFunction.Value(call.Call.Args[2])
	if raddrVal == nil || raddrVal.Def == nil || raddrVal.Def.Operation != IROpCall || raddrVal.Def.Call == nil ||
		!isNetUDPAddrFromAddrPortIR(raddrVal.Def.Call.ExternalFunction()) || len(raddrVal.Def.Call.Args) != 1 {
		return FormatError("net.DialUDP raddr must be constructed via net.UDPAddrFromAddrPort(addr)")
	}
	addrPortVal := b.irFunction.Value(raddrVal.Def.Call.Args[0])

	// Validate address kind and populate bpf_ksock_create_opts.
	if err := b.loadAggregateAddress(addrPortVal, asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
		asm.JEq.Imm(asm.R0, netipKindInvalid, invalidAddr),
		asm.StoreImm(asm.R10, optsOff, 0, asm.DWord),
		asm.JEq.Imm(asm.R0, netipKindV6, v6Opts),
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsFamilyOff), linuxAFInet4, asm.Byte),
		asm.Ja.Label(doCreate),
	)
	b.mark(v6Opts)
	b.emit(asm.StoreImm(asm.R10, optsOff+int16(layout.optsFamilyOff), linuxAFInet6, asm.Byte))

	b.mark(doCreate)
	b.emit(
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsTypeOff), linuxSockDgram, asm.Byte),
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsProtocolOff), linuxIPProtoUDP, asm.Byte),
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsReservedOff), 0, asm.Byte),
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(optsOff)),
		asm.Mov.Imm(asm.R2, int32(layout.optsSize)),
		asm.Mov.Reg(asm.R3, asm.R10),
		asm.Add.Imm(asm.R3, int32(errOutOff)),
		kfuncCall("bpf_ksock_create"),
		asm.StoreMem(asm.R10, ptrOff, asm.R0, asm.DWord),
		asm.JEq.Imm(asm.R0, 0, createFailed),
	)

	// Build zeroed full union bpf_ksock_addr.
	b.zeroMemory(addrOff, int(layout.addrUnionSize))
	if err := b.loadAggregateAddress(addrPortVal, asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(asm.R2, asm.R1, netipPortOffset, asm.Half),
		asm.HostTo(asm.BE, asm.R2, asm.Half),
		asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
		asm.JEq.Imm(asm.R0, netipKindV6, buildV6),
		asm.JEq.Imm(asm.R0, netipKindV4In6, buildV4In6),
		// Plain IPv4
		asm.StoreImm(asm.R10, addrOff+int16(layout.inFamilyOff), linuxAFInet4, asm.Half),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inPortOff), asm.R2, asm.Half),
		asm.LoadMem(asm.R3, asm.R1, 0, asm.Word),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inAddrOff), asm.R3, asm.Word),
		asm.Ja.Label(doConnect),
	)
	b.mark(buildV4In6)
	b.emit(
		// IPv4-mapped IPv6 unmapped to AF_INET (last 4 bytes at offset 12)
		asm.StoreImm(asm.R10, addrOff+int16(layout.inFamilyOff), linuxAFInet4, asm.Half),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inPortOff), asm.R2, asm.Half),
		asm.LoadMem(asm.R3, asm.R1, 12, asm.Word),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inAddrOff), asm.R3, asm.Word),
		asm.Ja.Label(doConnect),
	)
	b.mark(buildV6)
	b.emit(
		asm.StoreImm(asm.R10, addrOff+int16(layout.in6FamilyOff), linuxAFInet6, asm.Half),
		asm.StoreMem(asm.R10, addrOff+int16(layout.in6PortOff), asm.R2, asm.Half),
		asm.LoadMem(asm.R3, asm.R1, 0, asm.DWord),
		asm.StoreMem(asm.R10, addrOff+int16(layout.in6AddrOff), asm.R3, asm.DWord),
		asm.LoadMem(asm.R3, asm.R1, 8, asm.DWord),
		asm.StoreMem(asm.R10, addrOff+int16(layout.in6AddrOff)+8, asm.R3, asm.DWord),
	)

	b.mark(doConnect)
	b.emit(
		asm.LoadMem(asm.R1, asm.R10, ptrOff, asm.DWord),
		asm.JEq.Imm(asm.R1, 0, createFailed),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(addrOff)),
		asm.Mov.Imm(asm.R3, int32(layout.addrUnionSize)),
		kfuncCall("bpf_ksock_connect"),
		asm.LSh.Imm(asm.R0, 32),
		asm.ArSh.Imm(asm.R0, 32),
		asm.JNE.Imm(asm.R0, 0, connectFail),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(connectFail)
	skipRel := b.valueLabelIR(call.ID, "dial_conn_skip_rel")
	b.emit(
		asm.StoreMem(asm.R10, errOutOff, asm.R0, asm.Word),
		asm.LoadMem(asm.R1, asm.R10, ptrOff, asm.DWord),
		asm.JEq.Imm(asm.R1, 0, skipRel),
		kfuncCall("bpf_ksock_release"),
	)
	b.mark(skipRel)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, errOutOff, asm.Word),
	)
	b.emitErrnoFromSignedR0(asm.R2, "dial_conn_errno")
	b.emit(
		asm.StoreMem(asm.R10, errOff, asm.R2, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(createFailed)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, errOutOff, asm.Word),
	)
	b.emitErrnoFromSignedR0(asm.R2, "dial_create_errno")
	b.emit(
		asm.StoreMem(asm.R10, errOff, asm.R2, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(invalidAddr)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadImm(asm.R0, int64(bpfErrorTagErrno|uint64(linuxErrnoEINVAL)), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R0, asm.DWord),
	)

	b.mark(done)
	return nil
}

func (b *backend) lowerKernelSocketWriteIR(call *InstructionIR, sockVal, sliceVal ValueID) error {
	ptrOff, errOff, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("kernel socket Write tuple storage was not allocated")
	}
	failEIO := b.valueLabelIR(call.ID, "ksock_write_eio")
	failMsgSize := b.valueLabelIR(call.ID, "ksock_write_emsgsize")
	sendNeg := b.valueLabelIR(call.ID, "ksock_write_neg")
	shortWrite := b.valueLabelIR(call.ID, "ksock_write_short")
	done := b.valueLabelIR(call.ID, "ksock_write_done")

	// Load slice length into R3 and check bounds.
	slice := b.irFunction.Value(sliceVal)
	if slice == nil {
		return FormatError("kernel socket Write slice is missing from module IR")
	}
	if isStringType(slice.Type) {
		if err := b.loadStringLength(slice, asm.R3); err != nil {
			return err
		}
	} else if err := b.loadSliceDescriptorIR(slice.ID, "len", asm.R3); err != nil {
		return err
	}
	b.emit(
		asm.JSLT.Imm(asm.R3, 0, failMsgSize),
		asm.JGT.Imm(asm.R3, maxStackBytes, failMsgSize),
		asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R3, asm.DWord),
	)

	// Load slice data pointer into R2; for empty/nil slice use a valid zeroed stack byte.
	if slice.IsNil() {
		b.emit(
			asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Byte),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.ksockScratch)),
			asm.Mov.Imm(asm.R3, 0),
		)
	} else {
		nonEmpty := b.valueLabelIR(call.ID, "ksock_write_nonempty")
		b.emit(
			asm.JNE.Imm(asm.R3, 0, nonEmpty),
			asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Byte),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.ksockScratch)),
		)
		doSend := b.valueLabelIR(call.ID, "ksock_write_send")
		b.emit(asm.Ja.Label(doSend))
		b.mark(nonEmpty)
		if err := b.loadIR(sliceVal, asm.R2); err != nil {
			return err
		}
		b.mark(doSend)
	}

	if err := b.loadIR(sockVal, asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.JEq.Imm(asm.R1, 0, failEIO),
		kfuncCall("bpf_ksock_send"),
		asm.LSh.Imm(asm.R0, 32),
		asm.ArSh.Imm(asm.R0, 32),
		asm.JSLT.Imm(asm.R0, 0, sendNeg),
		asm.LoadMem(asm.R2, asm.R10, b.ksockScratch+8, asm.DWord),
		asm.JGT.Reg(asm.R0, asm.R2, failEIO),
		asm.JLT.Reg(asm.R0, asm.R2, shortWrite),
		// Exact full write: (len(p), nil)
		asm.StoreMem(asm.R10, ptrOff, asm.R0, asm.DWord),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(shortWrite)
	b.emit(
		asm.StoreMem(asm.R10, ptrOff, asm.R0, asm.DWord),
		asm.LoadImm(asm.R1, int64(bpfSentinelErrShortWrite), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(sendNeg)
	b.emitErrnoFromSignedR0(asm.R1, "ksock_send_errno")
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(failMsgSize)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEMSGSIZE)), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(failEIO)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEIO)), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
	)

	b.mark(done)
	return nil
}

func (b *backend) lowerKernelSocketReleaseIR(call *InstructionIR) error {
	if len(call.Call.Args) != 1 {
		return FormatError("KernelSocket.Close requires a socket receiver")
	}
	skip := b.valueLabelIR(call.ID, "ksock_rel_nil")
	if err := b.loadIR(call.Call.Args[0], asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.JEq.Imm(asm.R1, 0, skip),
		kfuncCall("bpf_ksock_release"),
	)
	b.mark(skip)
	if call.Call.Signature() != nil && call.Call.Signature().Results().Len() == 1 && isErrorType(call.Type) {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		return b.storeIR(call.ID, asm.R0)
	}
	return nil
}

func (b *backend) emitCoreFieldLoad(dst, src asm.Register, root *btf.Struct, memberIndex int, size asm.Size) {
	label := b.newLabel("core_field")
	b.mark(label)
	b.emit(asm.LoadMem(dst, src, int16(root.Members[memberIndex].Offset.Bytes()), size))
	b.coreRelocations = append(b.coreRelocations, coreRelocation{
		Symbol:     label,
		Accessor:   fmt.Sprintf("0:%d", memberIndex),
		Kind:       coreFieldByteOffset,
		TargetType: root,
	})
}

func (b *backend) lowerBinaryParametersFileIR(call *InstructionIR) error {
	if len(call.Call.Args) != 1 {
		return FormatError("BinaryParameters.File requires a receiver")
	}
	nilLabel := b.valueLabelIR(call.ID, "bprm_file_nil")
	doneLabel := b.valueLabelIR(call.ID, "bprm_file_done")
	if err := b.loadIR(call.Call.Args[0], asm.R1); err != nil {
		return err
	}
	b.emit(asm.JEq.Imm(asm.R1, 0, nilLabel))
	b.emitCoreFieldLoad(asm.R0, asm.R1, binaryParametersProjection.Root, 0, asm.DWord)
	b.emit(asm.Ja.Label(doneLabel))
	b.mark(nilLabel)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(doneLabel)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerKernelFileReadAtIR(call *InstructionIR, fileVal, sliceVal, offVal ValueID) error {
	const (
		fmodeReadAndCanRead = 0x20001 // FMODE_READ | FMODE_CAN_READ
		sIfmtMask           = 0xf000  // S_IFMT
		sIfregVal           = 0x8000  // S_IFREG
	)

	ptrOff, errOff, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("kernelFile.ReadAt tuple storage was not allocated")
	}
	if b.fileDynptrSlot == 0 || b.fileReadScratch == 0 {
		return FormatError("kernelFile.ReadAt stack scratch was not allocated")
	}
	maxBound, bounded := boundedByteSliceLength(b.irFunction.Value(sliceVal), b.analysis)
	if !bounded || maxBound < 0 || maxBound > maxStackBytes {
		return FormatError("kernelFile.ReadAt requires a statically bounded writable byte slice within the %d-byte BPF stack limit", maxStackBytes)
	}

	scratchDst := b.fileReadScratch
	scratchBufLen := b.fileReadScratch + 8
	scratchOff := b.fileReadScratch + 16
	scratchAmount := b.fileReadScratch + 24

	zeroRead := b.valueLabelIR(call.ID, "file_readat_zero")
	failEOF := b.valueLabelIR(call.ID, "file_readat_eof")
	failEINVAL := b.valueLabelIR(call.ID, "file_readat_einval")
	failEFAULT := b.valueLabelIR(call.ID, "file_readat_efault")
	failEBADF := b.valueLabelIR(call.ID, "file_readat_ebadf")
	failEIO := b.valueLabelIR(call.ID, "file_readat_eio")
	done := b.valueLabelIR(call.ID, "file_readat_done")

	// 1. Validate signed 64-bit offset before any dereference or dynptr init.
	if err := b.loadIR(offVal, asm.R0); err != nil {
		return err
	}
	b.emit(
		asm.JSLT.Imm(asm.R0, 0, failEINVAL),
		asm.StoreMem(asm.R10, scratchOff, asm.R0, asm.DWord),
	)

	// 2. Reject nil file payload before returning (0, nil) on empty buffers.
	if err := b.loadIR(fileVal, asm.R1); err != nil {
		return err
	}
	b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))
	b.emitCoreFieldLoad(asm.R1, asm.R1, binaryParametersProjection.Root, 0, asm.DWord)
	b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))

	// 3. Validate destination slice length; zero-length reads return (0, nil).
	if err := b.loadSliceDescriptorIR(sliceVal, "len", asm.R2); err != nil {
		return err
	}
	b.emit(
		asm.JSLT.Imm(asm.R2, 0, failEINVAL),
		asm.JGT.Imm(asm.R2, int32(maxBound), failEINVAL),
		asm.JEq.Imm(asm.R2, 0, zeroRead),
		asm.StoreMem(asm.R10, scratchBufLen, asm.R2, asm.DWord),
	)

	slice := b.irFunction.Value(sliceVal)
	if maxBound > 0 && slice != nil && !slice.IsNil() {
		keepBufLen := b.valueLabelIR(call.ID, "file_readat_keep_len")
		initOK := b.valueLabelIR(call.ID, "file_readat_init_ok")
		readErr := b.valueLabelIR(call.ID, "file_readat_read_err")
		shortEOF := b.valueLabelIR(call.ID, "file_readat_short_eof")
		readFailEIO := b.valueLabelIR(call.ID, "file_readat_read_eio")
		cleanup := b.valueLabelIR(call.ID, "file_readat_cleanup")

		// 4. Save destination buffer pointer.
		if err := b.loadIR(sliceVal, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, scratchDst, asm.R0, asm.DWord))

		// 5. Reload bprm->file pointer and validate readable regular file via CO-RE.
		if err := b.loadIR(fileVal, asm.R1); err != nil {
			return err
		}
		b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))
		b.emitCoreFieldLoad(asm.R1, asm.R1, binaryParametersProjection.Root, 0, asm.DWord)
		b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))

		b.emitCoreFieldLoad(asm.R2, asm.R1, kernelFileProjection.Root, 0, asm.Word)
		b.emit(
			asm.And.Imm(asm.R2, fmodeReadAndCanRead),
			asm.JNE.Imm(asm.R2, fmodeReadAndCanRead, failEBADF),
		)

		b.emitCoreFieldLoad(asm.R3, asm.R1, kernelFileProjection.Root, 1, asm.DWord)
		b.emit(asm.JEq.Imm(asm.R3, 0, failEIO))

		b.emitCoreFieldLoad(asm.R2, asm.R3, kernelInodeProjection.Root, 0, asm.Half)
		b.emit(
			asm.And.Imm(asm.R2, sIfmtMask),
			asm.JNE.Imm(asm.R2, sIfregVal, failEINVAL),
		)

		// 6. Compute bounded read amount against signed 64-bit inode.i_size.
		b.emitCoreFieldLoad(asm.R4, asm.R3, kernelInodeProjection.Root, 1, asm.DWord)
		b.emit(
			asm.JSLT.Imm(asm.R4, 0, failEIO),
			asm.LoadMem(asm.R5, asm.R10, scratchOff, asm.DWord),
			asm.JSGE.Reg(asm.R5, asm.R4, failEOF),
			asm.Sub.Reg(asm.R4, asm.R5),
			asm.LoadMem(asm.R2, asm.R10, scratchBufLen, asm.DWord),
			asm.JGE.Reg(asm.R4, asm.R2, keepBufLen),
			asm.Mov.Reg(asm.R2, asm.R4),
		)
		b.mark(keepBufLen)
		b.emit(
			asm.JSLT.Imm(asm.R2, 1, failEOF),
			asm.JGT.Imm(asm.R2, int32(maxBound), failEINVAL),
			asm.StoreMem(asm.R10, scratchAmount, asm.R2, asm.DWord),
		)

		// 7. Initialize file dynptr on dedicated 16-byte aligned stack slot.
		// Once bpf_dynptr_from_file is called, every exit path MUST call
		// bpf_dynptr_file_discard, including constructor failure.
		b.emit(
			asm.Mov.Imm(asm.R2, 0),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(b.fileDynptrSlot)),
			kfuncCall("bpf_dynptr_from_file"),
			asm.LSh.Imm(asm.R0, 32),
			asm.ArSh.Imm(asm.R0, 32),
			asm.JEq.Imm(asm.R0, 0, initOK),
		)
		b.emitErrnoFromSignedR0(asm.R1, "file_dynptr_init_errno")
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		// 8. Perform bounded 64-bit-offset read through bpf_dynptr_read.
		b.mark(initOK)
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, scratchDst, asm.DWord),
			asm.LoadMem(asm.R2, asm.R10, scratchAmount, asm.DWord),
			asm.JSLT.Imm(asm.R2, 1, readFailEIO),
			asm.JGT.Imm(asm.R2, int32(maxBound), readFailEIO),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(b.fileDynptrSlot)),
			asm.LoadMem(asm.R4, asm.R10, scratchOff, asm.DWord),
			asm.Mov.Imm(asm.R5, 0),
			kernelHelperInstruction(asm.FnDynptrRead),
			asm.LSh.Imm(asm.R0, 32),
			asm.ArSh.Imm(asm.R0, 32),
			asm.JNE.Imm(asm.R0, 0, readErr),
			asm.LoadMem(asm.R1, asm.R10, scratchAmount, asm.DWord),
			asm.LoadMem(asm.R2, asm.R10, scratchBufLen, asm.DWord),
			asm.StoreMem(asm.R10, ptrOff, asm.R1, asm.DWord),
			asm.JLT.Reg(asm.R1, asm.R2, shortEOF),
			asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		b.mark(shortEOF)
		b.emit(
			asm.LoadImm(asm.R0, int64(bpfSentinelErrEOF), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R0, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		b.mark(readErr)
		b.emitErrnoFromSignedR0(asm.R1, "file_dynptr_read_errno")
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		b.mark(readFailEIO)
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEIO)), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		)

		// 9. Unconditionally release the file dynptr.
		b.mark(cleanup)
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(b.fileDynptrSlot)),
			kfuncCall("bpf_dynptr_file_discard"),
			asm.Ja.Label(done),
		)

		b.mark(failEOF)
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.LoadImm(asm.R1, int64(bpfSentinelErrEOF), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(done),
		)

		b.mark(failEBADF)
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEBADF)), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(done),
		)

		b.mark(failEIO)
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEIO)), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(done),
		)
	} else {
		b.emit(asm.Ja.Label(failEINVAL))
	}

	b.mark(zeroRead)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(failEINVAL)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEINVAL)), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(failEFAULT)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadImm(asm.R1, int64(bpfErrorTagErrno|uint64(linuxErrnoEFAULT)), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
	)

	b.mark(done)
	return nil
}


func isArenaAddressSpaceCast(instruction asm.Instruction) bool {
	return instruction.OpCode == asm.Mov.Reg(instruction.Dst, instruction.Dst).OpCode &&
		instruction.Dst == instruction.Src && instruction.Offset == 1 && instruction.Constant == 1
}

func (b *backend) lowerArenaCall(call *InstructionIR, resource mapResource) error {
	arena := functionPlanArena(b.functionPlan)
	if call == nil || resource.Kind != ebpf.Arena || arena == nil {
		return FormatError("arena operation has no arena-map ownership plan")
	}
	operation, ok := arena.Call(call)
	if !ok || operation.MapName != resource.Name || operation.MapGlobal == nil || operation.Instruction == nil || operation.Instruction.Call == nil {
		return FormatError("arena operation has no matching ownership proof")
	}
	instruction := operation.Instruction
	registers, err := currentBPF.Helper.Arguments(5)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(operation.MapName))
	switch operation.Kind {
	case arenaAllocatePages:
		b.emit(
			asm.Mov.Imm(registers[1], 0),
			asm.Mov.Imm(registers[2], int32(operation.Pages)),
			asm.Mov.Imm(registers[3], -1), // NUMA_NO_NODE
			asm.Mov.Imm(registers[4], 0),
			kfuncCall("bpf_arena_alloc_pages"),
		)
		if err := b.storeIR(instruction.ID, currentBPF.Helper.ResultRegister); err != nil {
			return err
		}
	case arenaFree:
		if len(instruction.Call.Args) != 2 {
			return FormatError("Arena.Free lost its checked arguments")
		}
		if err := b.loadIR(instruction.Call.Args[1], registers[1]); err != nil {
			return err
		}
		b.castArenaAllocationResultIR(instruction.Call.Args[1], registers[1])
		b.emit(asm.Mov.Imm(registers[2], int32(operation.Pages)), kfuncCall("bpf_arena_free_pages"))
	default:
		return FormatError("unknown arena operation %d", operation.Kind)
	}
	return nil
}

func (b *backend) lowerArenaDeferredCall(deferred *InstructionIR, operation arenaOperation) error {
	if deferred == nil || operation.Kind != arenaFree || operation.MapGlobal == nil || operation.Origin == nil || operation.Instruction == nil || operation.Instruction.Call == nil || len(operation.Instruction.Call.Args) != 2 {
		return FormatError("deferred Arena.Free has no matching ownership proof")
	}
	registers, err := currentBPF.Helper.Arguments(3)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(operation.MapName))
	if err := b.loadIR(operation.Instruction.Call.Args[1], registers[1]); err != nil {
		return err
	}
	b.castArenaAllocationResultIR(operation.Instruction.Call.Args[1], registers[1])
	b.emit(
		asm.Mov.Imm(registers[2], int32(operation.Pages)),
		kfuncCall("bpf_arena_free_pages"),
	)
	return nil
}

func (b *backend) castArenaAllocationResultIR(value ValueID, register asm.Register) {
	arena := functionPlanArena(b.functionPlan)
	if arena == nil {
		return
	}
	for _, allocation := range arena.Allocations {
		if value == allocation.ID {
			b.emit(arenaAddressSpaceCast(register))
			return
		}
	}
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"reflect"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/check"
	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
)

func isContextType(typ types.Type, packagePath, name string) bool {
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	marker, ok := types.Unalias(pointer.Elem()).(*types.Named)
	return ok && marker.Obj().Name() == name && marker.Obj().Pkg() != nil && marker.Obj().Pkg().Path() == packagePath
}

func isContextPointerType(typ types.Type, packagePath string) bool {
	pointer, ok := typ.Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	marker, ok := types.Unalias(pointer.Elem()).(*types.Named)
	return ok && namedContextType(marker, packagePath) && marker.Obj().Pkg().Path() == packagePath
}

type kernelOperation struct {
	helper          asm.BuiltinFunc
	receiver        *kernelProjection
	context         *btf.Struct
	result          *kernelProjection
	trusted         bool
	contextReceiver bool
}

func kernelOperationForExternal(function *ExternalFunc, packagePath string) (kernelOperation, bool) {
	if function == nil || function.Signature == nil || function.PkgPath != packagePath ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 {
		return kernelOperation{}, false
	}
	result := function.Signature.Results().At(0).Type()
	receiver := function.Signature.Recv()
	switch {
	case function.Name == "CurrentTask" && receiver == nil && taskProjection.Identifies(result, packagePath):
		return kernelOperation{helper: asm.FnGetCurrentTaskBtf, result: &taskProjection, trusted: true}, true
	case function.Name == "Registers" && receiver != nil && taskProjection.Identifies(receiver.Type(), packagePath) &&
		registersProjection.Identifies(result, packagePath):
		return kernelOperation{helper: asm.FnTaskPtRegs, receiver: &taskProjection, result: &registersProjection, trusted: true}, true
	case function.Name == "Registers" && receiver != nil &&
		(isContextType(receiver.Type(), packagePath, "Probe") || isContextType(receiver.Type(), packagePath, "RetProbe")) &&
		registersProjection.Identifies(result, packagePath):
		return kernelOperation{result: &registersProjection, trusted: true, contextReceiver: true}, true
	default:
		return kernelOperation{}, false
	}
}

func isNetfilterPacketReadAtIntrinsic(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.PkgPath != packagePath || function.Name != "ReadAt" ||
		function.Signature == nil || function.Signature.Recv() == nil ||
		!isContextType(function.Signature.Recv().Type(), packagePath, "Netfilter") ||
		function.Signature.Params().Len() != 2 || function.Signature.Results().Len() != 2 {
		return false
	}
	buf, ok := types.Unalias(function.Signature.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buf.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(function.Signature.Params().At(1).Type()), types.Typ[types.Int64]) &&
		types.Identical(types.Unalias(function.Signature.Results().At(0).Type()), types.Typ[types.Int]) &&
		isErrorType(function.Signature.Results().At(1).Type())
}

func isXDPReadAtExternal(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.PkgPath != packagePath || function.Name != "ReadAt" ||
		function.Signature == nil || function.Signature.Recv() == nil ||
		!isContextType(function.Signature.Recv().Type(), packagePath, "XDP") ||
		function.Signature.Params().Len() != 2 || function.Signature.Results().Len() != 2 {
		return false
	}
	buf, ok := types.Unalias(function.Signature.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buf.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(function.Signature.Params().At(1).Type()), types.Typ[types.Int64]) &&
		types.Identical(types.Unalias(function.Signature.Results().At(0).Type()), types.Typ[types.Int]) &&
		isErrorType(function.Signature.Results().At(1).Type())
}

func (b *backend) lowerNetfilterPacketReadAt(call *InstructionIR) error {
	if call == nil || call.Call == nil {
		return FormatError("Netfilter.ReadAt has invalid arguments")
	}
	var bufID, offID ValueID
	switch {
	case call.Call.IsInvoke && len(call.Call.Args) == 2:
		bufID, offID = call.Call.Args[0], call.Call.Args[1]
	case !call.Call.IsInvoke && len(call.Call.Args) == 3:
		if err := b.requireOriginalContext(call, "Netfilter.ReadAt"); err != nil {
			return err
		}
		bufID, offID = call.Call.Args[1], call.Call.Args[2]
	default:
		return FormatError("Netfilter.ReadAt has invalid arguments")
	}
	buf := b.irFunction.Value(bufID)
	off := b.irFunction.Value(offID)
	if buf == nil || off == nil {
		return FormatError("Netfilter.ReadAt has invalid operands")
	}
	maxLen, bounded := boundedSliceLengthIR(buf, b.analysis, make(map[*ValueIR]bool))
	if !bounded || maxLen <= 0 || maxLen > maxStackBytes {
		return FormatError("Netfilter.ReadAt requires a statically bounded non-empty byte slice")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if b.fileDynptrSlot == 0 {
		return FormatError("Netfilter.ReadAt dynptr stack slot was not allocated")
	}
	done := b.valueLabelIR(call.ID, "nf_readat_done")
	failed := b.valueLabelIR(call.ID, "nf_readat_err")
	// bpf_dynptr_from_skb(skb, 0, &dynptr)
	b.loadNetfilterSKB(asm.R1)
	b.emit(
		asm.Mov.Imm(asm.R2, 0),
		asm.Mov.Reg(asm.R3, asm.R10),
		asm.Add.Imm(asm.R3, int32(b.fileDynptrSlot)),
		kfuncCall("bpf_dynptr_from_skb"),
		asm.JNE.Imm(asm.R0, 0, failed),
	)
	if b.target != nil && b.target.HasDynptrSlice && maxLen <= 64 {
		// bpf_dynptr_slice(&dynptr, offset, buf, maxLen)
		sliceReady := b.valueLabelIR(call.ID, "nf_slice_ready")
		if err := b.loadIR(off.ID, asm.R2); err != nil {
			return err
		}
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(b.fileDynptrSlot)),
			asm.Mov.Imm(asm.R3, 0),
			asm.LoadImm(asm.R4, maxLen, asm.DWord),
			kfuncCall("bpf_dynptr_slice"),
			asm.JEq.Imm(asm.R0, 0, failed),
			asm.Mov.Reg(asm.R3, asm.R0),
		)
		if err := b.loadIR(buf.ID, asm.R1); err != nil {
			return err
		}
		b.emitCopyFixedBytes(asm.R3, asm.R1, asm.R2, maxLen)
		b.mark(sliceReady)
		b.emit(
			asm.LoadImm(asm.R0, maxLen, asm.DWord),
			asm.Mov.Imm(asm.R1, 0),
			asm.Ja.Label(done),
		)
	} else {
		// bpf_dynptr_read(dst, len, &dynptr, offset, 0)
		if err := b.loadIR(buf.ID, asm.R1); err != nil {
			return err
		}
		if err := b.loadIR(off.ID, asm.R4); err != nil {
			return err
		}
		b.emit(
			asm.LoadImm(asm.R2, maxLen, asm.DWord),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(b.fileDynptrSlot)),
			asm.Mov.Imm(asm.R5, 0),
			kernelHelperInstruction(asm.FnDynptrRead),
			asm.JNE.Imm(asm.R0, 0, failed),
			asm.LoadImm(asm.R0, maxLen, asm.DWord),
			asm.Mov.Imm(asm.R1, 0),
			asm.Ja.Label(done),
		)
	}
	b.mark(failed)
	b.emit(
		asm.Mov.Imm(asm.R0, 0),
		asm.LoadImm(asm.R1, int64(bpfSentinelErrEOF), asm.DWord),
	)
	b.mark(done)
	dataSlot, hasData := b.tuplePtrSlotsIR[call]
	errSlot, hasErr := b.tupleErrSlotsIR[call]
	if !hasData || !hasErr {
		return FormatError("Netfilter.ReadAt result tuple storage was not allocated")
	}
	b.emit(
		asm.StoreMem(asm.R10, dataSlot, asm.R0, asm.DWord),
		asm.StoreMem(asm.R10, errSlot, asm.R1, asm.DWord),
	)
	return nil
}

func isIntrinsicExternal(function *ExternalFunc, packagePath, name string) bool {
	if function == nil {
		return false
	}
	origin := function
	if function.Origin != nil {
		origin = function.Origin
	}
	return origin.Name == name && origin.PkgPath == packagePath
}

func intrinsicCallSignature(call *InstructionIR) *types.Signature {
	if call == nil || call.Call == nil {
		return nil
	}
	return call.Call.Signature()
}

func intrinsicCallArgument(call *InstructionIR, index int) *ValueIR {
	if call == nil || call.Call == nil || call.Block == nil || call.Block.Function == nil || index < 0 || index >= len(call.Call.Args) {
		return nil
	}
	return call.Block.Function.Value(call.Call.Args[index])
}

func (b *backend) storeIntrinsicCall(call *InstructionIR, register asm.Register) error {
	if b == nil || call == nil {
		return FormatError("intrinsic call is missing from module IR")
	}
	return b.storeIR(call.ID, register)
}

func (b *backend) loadIntrinsicArgument(call *InstructionIR, index int, register asm.Register) error {
	argument := intrinsicCallArgument(call, index)
	if argument == nil {
		return FormatError("intrinsic call argument %d is missing from module IR", index+1)
	}
	return b.loadIR(argument.ID, register)
}

func (b *backend) hasOriginalContextIR(call *InstructionIR) bool {
	if b == nil || b.irFunction == nil || len(b.irFunction.Params) == 0 || call == nil || call.Call == nil || len(call.Call.Args) == 0 {
		return false
	}
	argument := b.irFunction.Value(call.Call.Args[0])
	argument = unwrapEmbeddedContextArgIR(b.irFunction, argument, b.packagePath)
	return argument != nil && argument.ID == b.irFunction.Params[0]
}

func (b *backend) storeHelperErrorIR(call *InstructionIR) error {
	if call == nil {
		return FormatError("helper error result is missing from module IR")
	}
	done := b.valueLabelIR(call.ID, "errno_done")
	b.emit(asm.Mov.Imm(asm.R1, 0), asm.JEq.Imm(asm.R0, 0, done))
	b.emitErrnoFromSignedR0(asm.R1, "map_errno")
	b.mark(done)
	return b.storeIR(call.ID, asm.R1)
}

func isResourceMethodIR(function *ExternalFunc, packagePath string) bool {
	_, ok := resolveMapOperationIR(function, packagePath)
	return ok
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
		PkgPath: function.PkgPath, Name: function.Name, OriginName: originName,
		Signature: function.Signature, Object: function.Object, TypeArgs: function.TypeArgs,
	}
}

func isBinaryParametersFileExternal(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.Signature == nil || function.Signature.Recv() == nil || function.PkgPath != packagePath {
		return false
	}
	object := function.Object
	if object == nil || object.Pkg() == nil || object.Name() != "File" {
		return false
	}
	receiver, ok := types.Unalias(function.Signature.Recv().Type()).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(receiver.Elem()).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() != object.Pkg() || named.Obj().Name() != "BinaryParameters" ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 || !isIOReaderAtType(function.Signature.Results().At(0).Type()) {
		return false
	}
	return object.Pkg().Scope().Lookup("kernelFile") != nil
}

func isKernelFileReadAtExternal(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.Name != "ReadAt" || function.PkgPath != packagePath || function.Signature == nil || function.Signature.Recv() == nil ||
		!isKernelFilePointerType(function.Signature.Recv().Type(), packagePath) {
		return false
	}
	signature := function.Signature
	if signature.Params().Len() != 2 || signature.Results().Len() != 2 {
		return false
	}
	buffer, ok := types.Unalias(signature.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buffer.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(signature.Params().At(1).Type()), types.Typ[types.Int64]) &&
		types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Typ[types.Int]) && isErrorType(signature.Results().At(1).Type())
}

func gplCompatibleLicense(license string) bool {
	switch license {
	case "GPL", "GPL v2", "GPL and additional rights", "Dual BSD/GPL", "Dual MIT/GPL", "Dual MPL/GPL":
		return true
	default:
		return false
	}
}

func validateKernelHelperLicense(instructions asm.Instructions, relocations []coreRelocation, license string) error {
	if gplCompatibleLicense(license) {
		return nil
	}
	for _, relocation := range relocations {
		if relocation.TargetType == netfilterPacketProjection.Root {
			return FormatError("Netfilter kernel packet reads require a GPL-compatible BPF object license")
		}
	}
	for _, instruction := range instructions {
		// Linux's verifier requires a GPL-compatible license for every kfunc.
		if instruction.IsKfuncCall() {
			return FormatError("%s requires a GPL-compatible BPF object license", instruction.Reference())
		}
		if !instruction.IsBuiltinCall() {
			continue
		}
		helper := asm.BuiltinFunc(instruction.Constant)
		switch helper {
		case asm.FnGetCurrentTaskBtf, asm.FnTaskPtRegs, asm.FnTracePrintk, asm.FnTimerInit, asm.FnTimerSetCallback, asm.FnTimerStart,
			asm.FnProbeReadKernel, asm.FnProbeReadUser, asm.FnTaskStorageGet, asm.FnTaskStorageDelete:
			return FormatError("%s requires a GPL-compatible BPF object license", helper)
		}
	}
	return nil
}

func (b *backend) lowerKernelOperation(call *InstructionIR, operation kernelOperation) error {
	if call == nil || call.Call == nil {
		return FormatError("kernel operation call is missing from module IR")
	}
	if operation.context != nil {
		if !b.entry || b.contextSlot == 0 || len(call.Call.Args) != 1 || len(b.irFunction.Params) != 1 || call.Call.Args[0] != b.irFunction.Params[0] {
			return FormatError("borrowed kernel context field requires the original entry context")
		}
		// The local context projection contains one pointer member. The loader
		// resolves its real kernel offset before the verifier checks the load.
		member := operation.context.Members[0]
		b.emit(asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord))
		label := b.newLabel("core_context")
		b.mark(label)
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(member.Offset.Bytes()), asm.DWord))
		b.coreRelocations = append(b.coreRelocations, coreRelocation{
			Symbol: label, Accessor: "0:0", Kind: coreFieldByteOffset, TargetType: operation.context,
		})
		return b.storeIntrinsicCall(call, asm.R0)
	}
	if operation.contextReceiver && operation.helper == 0 {
		if err := b.requireOriginalContext(call, "Registers"); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R0, asm.R10, b.contextSlot, asm.DWord))
		return b.storeIntrinsicCall(call, asm.R0)
	}
	if operation.helper == asm.FnGetCurrentTaskBtf {
		if !check.TaskIdentityAdmittedForTarget(b.contract, b.target) {
			return FormatError("CurrentTask requires a task context and is not supported in %s hooks", b.contract.Name)
		}
		if b.currentTaskOnlyUsedByComm(call) {
			return nil
		}
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if operation.receiver != nil {
		if err := b.loadIntrinsicArgument(call, 0, currentBPF.Helper.ArgumentRegisters[0]); err != nil {
			return err
		}
	}
	b.emit(kernelHelperInstruction(operation.helper))
	return b.storeIntrinsicCall(call, currentBPF.Helper.ResultRegister)
}

func (b *backend) currentTaskOnlyUsedByComm(call *InstructionIR) bool {
	if call == nil || b.irFunction == nil {
		return false
	}
	value := b.irFunction.Value(call.ID)
	if value == nil || len(value.Users) == 0 {
		return false
	}
	for _, user := range value.Users {
		if user == nil || user.Operation != IROpCall || user.Call == nil ||
			!isCurrentCommIntrinsic(user.Call.ExternalFunction(), b.packagePath) ||
			len(user.Call.Args) != 1 || user.Call.Args[0] != call.ID {
			return false
		}
	}
	return true
}

func (b *backend) lowerKernelFieldExists(call *InstructionIR) error {
	if !b.coreEnabled {
		return FormatError("FieldExists requires CompileObject with CompileOptions.EnableCORE")
	}
	projection, fieldPath, err := kernelFieldExistsInfo(call, b.packagePath)
	if err != nil {
		return err
	}
	accessor, err := kernelProjectionFieldAccessor(projection, fieldPath)
	if err != nil {
		placeholder := &btf.Int{Name: "uint8", Size: 1, Encoding: btf.Unsigned}
		if strings.Contains(fieldPath, ".") {
			if err := insertKernelBTFPath(projection.Root, fieldPath, placeholder, projection.Root.Size); err != nil {
				return err
			}
		} else {
			projection.Root.Members = append(projection.Root.Members, btf.Member{
				Name: fieldPath, Type: placeholder, Offset: btf.Bits(projection.Root.Size * 8),
			})
			projection.Root.Size++
		}
		accessor, err = kernelProjectionFieldAccessor(projection, fieldPath)
		if err != nil {
			return err
		}
	}
	label := b.valueLabelIR(call.ID, "core_field_exists")
	b.emit(asm.Mov.Imm(asm.R0, 1).WithSymbol(label))
	b.coreRelocations = append(b.coreRelocations, coreRelocation{
		Symbol: label, Accessor: accessor, Kind: coreFieldExists,
		TargetType: projection.Root, ValidateTarget: true,
	})
	return b.storeIntrinsicCall(call, asm.R0)
}

func (b *backend) lowerKernelTypeMatches(call *InstructionIR) error {
	if !b.coreEnabled {
		return FormatError("TypeMatches requires CompileObject with Options.EnableCORE")
	}
	projection, err := kernelTypeMatchesInfo(call, b.packagePath)
	if err != nil {
		return err
	}
	label := b.valueLabelIR(call.ID, "core_type_matches")
	b.emit(asm.Mov.Imm(asm.R0, 1).WithSymbol(label))
	b.coreRelocations = append(b.coreRelocations, coreRelocation{
		Symbol: label, Accessor: "0", Kind: coreTypeMatches,
		TargetType: projection.Root, ValidateTarget: true,
	})
	return b.storeIntrinsicCall(call, asm.R0)
}

func isRawTracepointArg(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.Signature == nil || function.Signature.Recv() == nil {
		return false
	}
	if !isIntrinsicExternal(function, packagePath, "Arg") ||
		!isContextType(function.Signature.Recv().Type(), packagePath, "RawTracepoint") {
		return false
	}
	return function.Signature.Params().Len() == 1 &&
		types.Identical(types.Unalias(function.Signature.Params().At(0).Type()), types.Typ[types.Int]) &&
		function.Signature.Results().Len() == 1 &&
		types.Identical(types.Unalias(function.Signature.Results().At(0).Type()), types.Typ[types.Uint64])
}

type scalarHelperContract struct {
	name        string
	helper      asm.BuiltinFunc
	resultKind  types.BasicKind
	shiftRight  int32
	passContext bool
	hasReceiver bool
}

func resolveScalarHelper(function *ExternalFunc, packagePath string) (scalarHelperContract, bool) {
	if function == nil || function.Signature == nil || function.PkgPath != packagePath {
		return scalarHelperContract{}, false
	}
	if function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 {
		return scalarHelperContract{}, false
	}
	resultType := types.Unalias(function.Signature.Results().At(0).Type())
	if recv := function.Signature.Recv(); recv != nil {
		rt := recv.Type()
		switch function.Name {
		case "Cookie":
			if (isContextType(rt, packagePath, "Probe") || isContextType(rt, packagePath, "RetProbe") ||
				isContextType(rt, packagePath, "Tracepoint") || isContextType(rt, packagePath, "RawTracepoint") ||
				isContextType(rt, packagePath, "PerfEvent")) &&
				types.Identical(resultType, types.Typ[types.Uint64]) {
				return scalarHelperContract{
					name:        function.Name,
					helper:      asm.FnGetAttachCookie,
					resultKind:  types.Uint64,
					passContext: true,
					hasReceiver: true,
				}, true
			}
		case "FuncIP":
			if (isContextType(rt, packagePath, "Probe") || isContextType(rt, packagePath, "RetProbe")) &&
				types.Identical(resultType, types.Typ[types.Uintptr]) {
				return scalarHelperContract{
					name:        function.Name,
					helper:      asm.FnGetFuncIp,
					resultKind:  types.Uintptr,
					passContext: true,
					hasReceiver: true,
				}, true
			}
		case "FuncArgCount":
			if isContextType(rt, packagePath, "Tracing") &&
				types.Identical(resultType, types.Typ[types.Uint32]) {
				return scalarHelperContract{
					name:        function.Name,
					helper:      asm.FnGetFuncArgCnt,
					resultKind:  types.Uint32,
					passContext: true,
					hasReceiver: true,
				}, true
			}
		case "NetnsCookie":
			if (isContextType(rt, packagePath, "SocketFilter") || isContextType(rt, packagePath, "CgroupSKB") ||
				isContextType(rt, packagePath, "TC") ||
				isContextType(rt, packagePath, "Sock") || isContextType(rt, packagePath, "SockAddr") ||
				isContextType(rt, packagePath, "SockOps") || isContextType(rt, packagePath, "SockOpt") ||
				isContextType(rt, packagePath, "SocketMessage") || isContextType(rt, packagePath, "SKSKB")) &&
				types.Identical(resultType, types.Typ[types.Uint64]) {
				return scalarHelperContract{
					name:        function.Name,
					helper:      asm.FnGetNetnsCookie,
					resultKind:  types.Uint64,
					passContext: true,
					hasReceiver: true,
				}, true
			}
		}
		return scalarHelperContract{}, false
	}
	if function.Name == "TAITime" {
		if named, ok := resultType.(*types.Named); ok && named.Obj() != nil &&
			named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "time" && named.Obj().Name() == "Duration" {
			return scalarHelperContract{
				name:       "TAITime",
				helper:     asm.FnKtimeGetTaiNs,
				resultKind: types.Int64,
			}, true
		}
	}
	descriptor, ok := lookupKernelCallByGoName("", function.Name)
	if !ok || descriptor.Kind != kernelCallHelper || descriptor.ResultKind == types.Invalid {
		return scalarHelperContract{}, false
	}
	contract := scalarHelperContract{
		name:        descriptor.GoName,
		helper:      descriptor.Helper,
		resultKind:  descriptor.ResultKind,
		passContext: descriptor.Helper == asm.FnGetAttachCookie || descriptor.Helper == asm.FnGetFuncIp,
	}
	if !types.Identical(resultType, types.Typ[contract.resultKind]) {
		return scalarHelperContract{}, false
	}
	return contract, true
}

// resolveTaskIdentityCallIR binds standard Go task-identity calls
// (os.Getpid, os.Getuid, os.Getgid, golang.org/x/sys/unix.Gettid) to Linux
// BPF task-identity helpers. All four return int (zero-extended 32-bit ID).
func resolveTaskIdentityCallIR(function *ExternalFunc) (scalarHelperContract, bool) {
	if function == nil || function.Signature == nil || function.Signature.Recv() != nil ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 ||
		!types.Identical(types.Unalias(function.Signature.Results().At(0).Type()), types.Typ[types.Int]) {
		return scalarHelperContract{}, false
	}
	switch {
	case function.PkgPath == "os" && function.Name == "Getpid":
		return scalarHelperContract{name: "os.Getpid", helper: asm.FnGetCurrentPidTgid, resultKind: types.Int, shiftRight: 32}, true
	case function.PkgPath == "golang.org/x/sys/unix" && function.Name == "Gettid":
		return scalarHelperContract{name: "unix.Gettid", helper: asm.FnGetCurrentPidTgid, resultKind: types.Int}, true
	case function.PkgPath == "os" && function.Name == "Getuid":
		return scalarHelperContract{name: "os.Getuid", helper: asm.FnGetCurrentUidGid, resultKind: types.Int}, true
	case function.PkgPath == "os" && function.Name == "Getgid":
		return scalarHelperContract{name: "os.Getgid", helper: asm.FnGetCurrentUidGid, resultKind: types.Int, shiftRight: 32}, true
	default:
		return scalarHelperContract{}, false
	}
}

func (b *backend) lowerTaskIdentityCall(call *InstructionIR, contract scalarHelperContract) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	register := currentBPF.Helper.ResultRegister
	b.emit(kernelHelperInstruction(contract.helper))
	if contract.shiftRight != 0 {
		b.emit(asm.RSh.Imm(register, contract.shiftRight))
	}
	// Zero-extend the 32-bit kernel ID into the 64-bit Go int return value.
	b.emit(asm.Mov.Reg32(register, register))
	return b.storeIntrinsicCall(call, register)
}

func (b *backend) lowerScalarHelper(call *InstructionIR, contract scalarHelperContract) error {
	if contract.hasReceiver {
		sig := intrinsicCallSignature(call)
		if sig == nil || len(call.Call.Args) != 1 || sig.Params().Len() != 0 || sig.Results().Len() != 1 {
			return FormatError("%s has an invalid method signature", contract.name)
		}
	} else if err := validateIntrinsicCall(call, 0, 1); err != nil {
		return err
	}
	result := b.irFunction.Value(call.ID)
	if result == nil || !types.Identical(types.Unalias(result.Type).Underlying(), types.Typ[contract.resultKind]) {
		return FormatError("%s has an invalid or missing result type", contract.name)
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if contract.passContext {
		if !b.entry || b.contextSlot == 0 {
			return FormatError("%s requires the entry BPF context", contract.name)
		}
		b.emit(asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord))
	}
	reg := currentBPF.Helper.ResultRegister
	b.emit(kernelHelperInstruction(contract.helper))
	if contract.shiftRight != 0 {
		b.emit(asm.RSh.Imm(reg, contract.shiftRight))
	}
	b.normalize(reg, types.Typ[contract.resultKind])
	return b.storeIntrinsicCall(call, reg)
}

func (b *backend) usesContextScalarHelper() bool {
	if b.irFunction == nil {
		return false
	}
	for _, block := range b.irFunction.Blocks {
		for _, inst := range block.Instructions {
			if inst.Operation != IROpCall || inst.Call == nil {
				continue
			}
			ext := inst.Call.ExternalFunction()
			if c, ok := resolveScalarHelper(ext, b.packagePath); ok && c.passContext {
				return true
			}
			if _, ok := resolveSockOptHelper(ext, b.packagePath); ok {
				return true
			}
		}
	}
	return false
}

func (b *backend) helperScratchSize() int {
	size := 0
	for _, block := range b.irFunction.Blocks {
		for _, call := range block.Instructions {
			if call.Operation != IROpCall || call.Call == nil {
				continue
			}
			callee := call.Call.ExternalFunction()
			if isCurrentCommIntrinsic(callee, b.packagePath) && 16 > size {
				size = 16
			}
			if _, ok := probeReadHelper(callee, b.packagePath); ok && call.Call.Signature() != nil && call.Call.Signature().Results().Len() == 2 {
				elemType := call.Call.Signature().Results().At(0).Type()
				if elemSize := int(b.sizes.Sizeof(elemType)); elemSize > size {
					size = elemSize
				}
			}
		}
	}
	return size
}

func probeReadHelper(function *ExternalFunc, packagePath string) (asm.BuiltinFunc, bool) {
	if isCanonicalFunctionIntrinsic(function, packagePath, "ProbeReadKernel") {
		return asm.FnProbeReadKernel, true
	}
	if isCanonicalFunctionIntrinsic(function, packagePath, "ProbeReadUser") {
		return asm.FnProbeReadUser, true
	}
	return 0, false
}

// isProbeReadLayout reports whether typ is composed strictly of fixed-width
// integers, fixed arrays, or structs without booleans or pointers.
func isProbeReadLayout(typ types.Type, seen map[types.Type]bool) bool {
	typ = types.Unalias(typ)
	if seen[typ] {
		return false
	}
	if basic, ok := typ.Underlying().(*types.Basic); ok {
		switch basic.Kind() {
		case types.Int8, types.Int16, types.Int32, types.Int64,
			types.Uint8, types.Uint16, types.Uint32, types.Uint64:
			return true
		default:
			return false
		}
	}
	seen[typ] = true
	defer delete(seen, typ)
	switch underlying := typ.Underlying().(type) {
	case *types.Array:
		return isProbeReadLayout(underlying.Elem(), seen)
	case *types.Struct:
		for index := range underlying.NumFields() {
			if !isProbeReadLayout(underlying.Field(index).Type(), seen) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func (b *backend) emitHelperReadTupleResult(id ValueID, valOff, errOff int16, elemSize int, prefix string) {
	failLabel := b.valueLabelIR(id, prefix+"_fail")
	doneLabel := b.valueLabelIR(id, prefix+"_done")
	b.emit(
		asm.JNE.Imm(currentBPF.Helper.ResultRegister, 0, failLabel),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(doneLabel),
	)
	b.mark(failLabel)
	b.emitErrnoFromSignedR0(asm.R1, prefix+"_errno")
	b.emit(asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord))
	b.zeroMemory(valOff, elemSize)
	b.mark(doneLabel)
}

func (b *backend) lowerProbeRead(call *InstructionIR, helper asm.BuiltinFunc) error {
	if err := validateIntrinsicCall(call, 1, 2); err != nil {
		return err
	}
	sig := intrinsicCallSignature(call)
	if sig == nil {
		return FormatError("ProbeRead signature is missing from module IR")
	}
	elemType := sig.Results().At(0).Type()
	if !isProbeReadLayout(elemType, make(map[types.Type]bool)) {
		return FormatError("ProbeRead result type must be a fixed-layout integer or aggregate type without booleans or pointers")
	}
	if !isErrorType(sig.Results().At(1).Type()) {
		return FormatError("ProbeRead second result must be error")
	}
	elemSize := int(b.sizes.Sizeof(elemType))
	if elemSize <= 0 || elemSize > maxStackBytes {
		return FormatError("ProbeRead result size %d exceeds supported stack bounds", elemSize)
	}
	addr := intrinsicCallArgument(call, 0)
	if addr == nil || !types.Identical(types.Unalias(addr.Type), types.Typ[types.Uintptr]) {
		return FormatError("ProbeRead address must be uintptr")
	}
	valOff, errOff, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("ProbeRead tuple storage was not allocated")
	}
	registers, err := currentBPF.Helper.Arguments(3)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.zeroMemory(valOff, elemSize)
	if err := b.loadIR(addr.ID, registers[2]); err != nil {
		return err
	}
	b.emit(
		asm.Mov.Reg(registers[0], asm.R10),
		asm.Add.Imm(registers[0], int32(valOff)),
		asm.Mov.Imm(registers[1], int32(elemSize)),
		kernelHelperInstruction(helper),
	)
	b.emitHelperReadTupleResult(call.ID, valOff, errOff, elemSize, "probe")
	return nil
}

func isCommMethod(fn *ExternalFunc, path string) bool {
	if fn == nil || fn.Signature.Recv() == nil || fn.PkgPath != path {
		return false
	}
	recv := types.Unalias(fn.Signature.Recv().Type())
	if fn.Name == "Bytes" {
		return isContextType(recv, path, "Comm")
	}
	named, ok := recv.(*types.Named)
	return fn.Name == "String" && ok && named.Obj().Name() == "Comm" && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == path
}

// lowerCommView scans only the fixed task name. Bytes aliases its receiver,
// while String uses the value receiver's snapshot.
func (b *backend) lowerCommView(call *InstructionIR) error {
	done := b.valueLabelIR(call.ID, "comm_end")
	if err := b.loadIntrinsicArgument(call, 0, asm.R1); err != nil {
		return err
	}
	for i := int32(0); i < 16; i++ {
		b.emit(asm.Mov.Imm(asm.R2, i), asm.LoadMem(asm.R0, asm.R1, int16(i), asm.Byte), asm.JEq.Imm(asm.R0, 0, done))
	}
	b.emit(asm.Mov.Imm(asm.R2, 16))
	b.mark(done)
	result := b.irFunction.Value(call.ID)
	if result == nil {
		return FormatError("Comm view result is missing from module IR")
	}
	if isStringType(result.Type) {
		b.emit(asm.StoreMem(asm.R10, b.stringLengthSlotsIR[call.ID], asm.R2, asm.DWord))
	} else {
		b.emit(asm.StoreMem(asm.R10, b.sliceLengthSlotsIR[call.ID], asm.R2, asm.DWord), asm.StoreImm(asm.R10, b.sliceCapacitySlotsIR[call.ID], 16, asm.DWord))
	}
	return b.storeIntrinsicCall(call, asm.R1)
}

func isCurrentCommIntrinsic(function *ExternalFunc, packagePath string) bool {
	return function != nil && function.PkgPath == packagePath && function.Signature != nil &&
		function.Name == "Comm" && function.Signature.Recv() != nil && function.Signature.Params().Len() == 0 &&
		function.Signature.Results().Len() == 2 && taskProjection.Identifies(function.Signature.Recv().Type(), packagePath) &&
		isCommType(function.Signature.Results().At(0).Type()) && isErrorType(function.Signature.Results().At(1).Type())
}

func isCurrentTaskValue(function *FunctionIR, id ValueID, packagePath string) bool {
	if function == nil || id == NoValue {
		return false
	}
	value := function.Value(id)
	if value == nil || value.Def == nil || value.Def.Operation != IROpCall || value.Def.Call == nil {
		return false
	}
	callee := value.Def.Call.ExternalFunction()
	return callee != nil && callee.PkgPath == packagePath && callee.Name == "CurrentTask" &&
		callee.Signature != nil && callee.Signature.Recv() == nil
}

func isCommType(typ types.Type) bool {
	arr, ok := types.Unalias(typ).(*types.Array)
	if !ok || arr.Len() != 16 {
		return false
	}
	basic, ok := types.Unalias(arr.Elem()).(*types.Basic)
	return ok && basic.Kind() == types.Uint8
}

func (b *backend) lowerCurrentComm(call *InstructionIR) error {
	sig := intrinsicCallSignature(call)
	if sig == nil || sig.Recv() == nil || sig.Params().Len() != 0 ||
		len(call.Call.Args) != 1 || sig.Results().Len() != 2 {
		return FormatError("Comm has an invalid receiver or result signature")
	}
	if !isCommType(sig.Results().At(0).Type()) {
		return FormatError("Comm first result must be [16]byte")
	}
	if !isErrorType(sig.Results().At(1).Type()) {
		return FormatError("Comm second result must be error")
	}
	valOff, errOff, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("Comm tuple storage was not allocated")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.zeroMemory(valOff, 16)
	if isCurrentTaskValue(b.irFunction, call.Call.Args[0], b.packagePath) {
		registers, err := currentBPF.Helper.Arguments(2)
		if err != nil {
			return err
		}
		b.emit(
			asm.Mov.Reg(registers[0], asm.R10),
			asm.Add.Imm(registers[0], int32(valOff)),
			asm.Mov.Imm(registers[1], 16),
			kernelHelperInstruction(asm.FnGetCurrentComm),
		)
	} else {
		if !b.coreEnabled {
			return FormatError("Task.Comm on a non-current task requires CompileObject with EnableCORE")
		}
		registers, err := currentBPF.Helper.Arguments(3)
		if err != nil {
			return err
		}
		if err := b.loadIntrinsicArgument(call, 0, registers[2]); err != nil {
			return err
		}
		label := b.newLabel("core_task_comm")
		b.mark(label)
		b.emit(asm.Add.Imm(registers[2], 0))
		b.coreRelocations = append(b.coreRelocations, coreRelocation{
			Symbol: label, Accessor: "0:0", Kind: coreFieldByteOffset, TargetType: taskProjection.Root,
		})
		b.emit(
			asm.Mov.Reg(registers[0], asm.R10),
			asm.Add.Imm(registers[0], int32(valOff)),
			asm.Mov.Imm(registers[1], 16),
			kernelHelperInstruction(asm.FnProbeReadKernel),
		)
	}
	b.emitHelperReadTupleResult(call.ID, valOff, errOff, 16, "comm")
	return nil
}

func isXDPAdjustIntrinsic(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.PkgPath != packagePath || function.Signature == nil || function.Signature.Recv() == nil {
		return false
	}
	call, ok := kernelCallForExternal(function, packagePath)
	return ok && call.Kind == kernelCallHelper && call.Flags&callInvalidatesPacket != 0
}

func kernelCallForExternal(function *ExternalFunc, packagePath string) (KernelCallSpec, bool) {
	if function == nil || function.Signature == nil || function.PkgPath != packagePath {
		return KernelCallSpec{}, false
	}
	receiver := ""
	if recv := function.Signature.Recv(); recv != nil {
		typ := types.Unalias(recv.Type())
		if pointer, ok := typ.Underlying().(*types.Pointer); ok {
			typ = types.Unalias(pointer.Elem())
		}
		named, ok := typ.(*types.Named)
		if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != packagePath {
			return KernelCallSpec{}, false
		}
		receiver = named.Obj().Name()
	}
	return lookupKernelCallByGoName(receiver, function.Name)
}

func isPacketData(fn *ExternalFunc, path string) bool {
	if fn == nil || fn.Name != "Bytes" || fn.Signature.Recv() == nil || fn.PkgPath != path {
		return false
	}
	return packetRegion(fn.Signature.Recv().Type(), path) != RegionUnknown
}

func (b *backend) lowerXDPAdjust(call *InstructionIR) error {
	callee := call.Call.ExternalFunction()
	if !b.entry || b.contract.Kind != ebpf.XDP || callee == nil || callee.Signature == nil ||
		len(call.Call.Args) != 2 || callee.Signature.Params().Len() != 1 || callee.Signature.Results().Len() != 1 ||
		b.irFunction.Value(call.ID) == nil || !isErrorType(b.irFunction.Value(call.ID).Type) {
		return FormatError("XDP packet adjust requires an XDP entry context and an int32 delta")
	}
	receiver := unwrapEmbeddedContextArgIR(b.irFunction, b.irFunction.Value(call.Call.Args[0]), b.packagePath)
	if receiver == nil || len(b.irFunction.Params) != 1 || receiver.ID != b.irFunction.Params[0] || !isContextType(receiver.Type, b.packagePath, b.contract.Context) {
		return FormatError("XDP packet adjust requires the entry %s", b.contract.Context)
	}
	delta := b.irFunction.Value(call.Call.Args[1])
	if delta == nil || !types.Identical(types.Unalias(delta.Type), types.Typ[types.Int32]) {
		return FormatError("XDP packet adjust delta must be int32")
	}
	registers, err := currentBPF.Helper.Arguments(2)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	descriptor, ok := kernelCallForExternal(callee, b.packagePath)
	if !ok || descriptor.Kind != kernelCallHelper || descriptor.Flags&callInvalidatesPacket == 0 {
		return FormatError("XDP packet adjust helper is missing from the kernel-call registry")
	}
	b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord))
	if err := b.loadIR(delta.ID, registers[1]); err != nil {
		return err
	}
	b.normalize(registers[1], delta.Type)
	b.emit(kernelHelperInstruction(descriptor.Helper))
	return b.storeHelperErrorIR(call)
}

func isFileReaderIntrinsic(function *ExternalFunc, packagePath string) bool {
	return isBinaryParametersFileExternal(function, packagePath) ||
		isXDPReadAtExternal(function, packagePath) ||
		isKernelFileReadAtExternal(function, packagePath)
}

func isCompilerIntrinsic(function *ExternalFunc, packagePath string) bool {
	_, kernelOperation := kernelOperationForExternal(function, packagePath)
	_, scalarHelper := resolveScalarHelper(function, packagePath)
	_, isProbeRead := probeReadHelper(function, packagePath)
	_, isSockOptHelper := resolveSockOptHelper(function, packagePath)
	return isPacketData(function, packagePath) || isFieldExistsIntrinsic(function, packagePath) || isTypeMatchesIntrinsic(function, packagePath) || isCommMethod(function, packagePath) || scalarHelper ||
		isSyncMutex(function) ||
		isCurrentCommIntrinsic(function, packagePath) ||
		isSockAddrContextAddrPort(function, packagePath) || isSockOpsLocalPort(function, packagePath) ||
		isSockAddrSetAddrPort(function, packagePath) || isSockOptSetBytes(function, packagePath) || isSockOptSetRetVal(function, packagePath) ||
		isSockOptHelper ||
		isCgroupReportCongestion(function, packagePath) || isCgroupBypassCap(function, packagePath) ||
		isNetfilterPacketReadAtIntrinsic(function, packagePath) ||
		isProbeRead ||
		isXDPAdjustIntrinsic(function, packagePath) ||
		isDynamicObjectIntrinsicIR(objectCalleeFromExternal(function), packagePath) ||
		isFileReaderIntrinsic(function, packagePath) ||
		isResourceMethodIR(function, packagePath) ||
		isTCContextRedirect(function, packagePath) || isXDPContextRedirect(function, packagePath) || isSKContextRedirect(function, packagePath) || kernelOperation ||
		isRawTracepointArg(function, packagePath) || contextFieldReadIntrinsic(function, packagePath) ||
		isFlowWrite(function, packagePath) || isExtendedIntrinsic(function, packagePath)
}

func isFieldExistsIntrinsic(function *ExternalFunc, packagePath string) bool {
	if function == nil {
		return false
	}
	origin := function.Origin
	if origin == nil {
		origin = function
	}
	return origin.Name == "FieldExists" && origin.PkgPath == packagePath &&
		function.Signature != nil && function.Signature.Recv() == nil && function.Signature.Params().Len() == 1 &&
		function.Signature.Results().Len() == 1 && isBool(function.Signature.Results().At(0).Type()) && len(function.TypeArgs) == 1
}

func kernelFieldExistsInfo(call *InstructionIR, packagePath string) (*kernelProjection, string, error) {
	if call == nil || call.Call == nil || !isFieldExistsIntrinsic(call.Call.ExternalFunction(), packagePath) || len(call.Call.Args) != 1 {
		return nil, "", FormatError("FieldExists requires one constant field path and a KernelType type argument")
	}
	value := intrinsicCallArgument(call, 0)
	if value == nil || value.Const == nil || value.Const.Kind() != constant.String {
		return nil, "", FormatError("FieldExists field path must be a compile-time constant string")
	}
	fieldPath := constant.StringVal(value.Const)
	if !validKernelBTFPath(fieldPath, false) {
		return nil, "", FormatError("FieldExists requires a valid BTF field path")
	}
	function := call.Call.ExternalFunction()
	if function == nil || len(function.TypeArgs) != 1 {
		return nil, "", FormatError("FieldExists type argument is missing from module IR")
	}
	typ := function.TypeArgs[0]
	projection, err := kernelProjectionFromGoType(typ, packagePath, types.SizesFor("gc", "amd64"))
	if err != nil {
		return nil, "", err
	}
	return projection, fieldPath, nil
}

func isTypeMatchesIntrinsic(function *ExternalFunc, packagePath string) bool {
	if function == nil {
		return false
	}
	origin := function.Origin
	if origin == nil {
		origin = function
	}
	return origin.Name == "TypeMatches" && origin.PkgPath == packagePath &&
		function.Signature != nil && function.Signature.Recv() == nil && function.Signature.Params().Len() == 0 &&
		function.Signature.Results().Len() == 1 && isBool(function.Signature.Results().At(0).Type()) && len(function.TypeArgs) == 1
}

func kernelTypeMatchesInfo(call *InstructionIR, packagePath string) (*kernelProjection, error) {
	if call == nil || call.Call == nil || !isTypeMatchesIntrinsic(call.Call.ExternalFunction(), packagePath) || len(call.Call.Args) != 0 {
		return nil, FormatError("TypeMatches requires no arguments and one KernelType type argument")
	}
	function := call.Call.ExternalFunction()
	if function == nil || len(function.TypeArgs) != 1 {
		return nil, FormatError("TypeMatches type argument is missing from module IR")
	}
	return kernelProjectionFromGoType(function.TypeArgs[0], packagePath, types.SizesFor("gc", "amd64"))
}

func isContextMethod(function *ExternalFunc, packagePath, ctx, name string, params, results int) bool {
	return isIntrinsicExternal(function, packagePath, name) && function.Signature != nil &&
		function.Signature.Recv() != nil && isContextType(function.Signature.Recv().Type(), packagePath, ctx) &&
		(params < 0 || function.Signature.Params().Len() == params) &&
		(results < 0 || function.Signature.Results().Len() == results)
}

func isSockAddrSetAddrPort(function *ExternalFunc, packagePath string) bool {
	return isContextMethod(function, packagePath, "SockAddr", "SetAddrPort", 1, 1) &&
		isNetipAddrPortType(function.Signature.Params().At(0).Type()) &&
		isErrorType(function.Signature.Results().At(0).Type())
}

func resolveSockOptHelper(function *ExternalFunc, packagePath string) (asm.BuiltinFunc, bool) {
	if function == nil || function.PkgPath != packagePath || function.Signature == nil || function.Signature.Recv() == nil {
		return 0, false
	}
	recv := function.Signature.Recv().Type()
	if !(isContextType(recv, packagePath, "SockOps") || isContextType(recv, packagePath, "SockOpt")) {
		return 0, false
	}
	sig := function.Signature
	if sig.Params().Len() != 3 || sig.Results().Len() != 1 ||
		!types.Identical(types.Unalias(sig.Params().At(0).Type()), types.Typ[types.Int32]) ||
		!types.Identical(types.Unalias(sig.Params().At(1).Type()), types.Typ[types.Int32]) ||
		!isErrorType(sig.Results().At(0).Type()) {
		return 0, false
	}
	slice, ok := types.Unalias(sig.Params().At(2).Type()).Underlying().(*types.Slice)
	if !ok || !types.Identical(types.Unalias(slice.Elem()), types.Typ[types.Byte]) {
		return 0, false
	}
	switch function.Name {
	case "SockOpt":
		return asm.FnGetsockopt, true
	case "SetSockOpt":
		return asm.FnSetsockopt, true
	default:
		return 0, false
	}
}

func (b *backend) lowerSockOptHelper(call *InstructionIR, helper asm.BuiltinFunc) error {
	if err := b.requireOriginalContext(call, helper.String()); err != nil {
		return err
	}
	if call == nil || call.Call == nil || len(call.Call.Args) != 4 {
		return FormatError("%s has invalid arguments", helper)
	}
	buf := b.irFunction.Value(call.Call.Args[3])
	if buf == nil {
		return FormatError("%s has invalid buffer operand", helper)
	}
	bufLen, bounded := boundedSliceLengthIR(buf, b.analysis, make(map[*ValueIR]bool))
	if !bounded || bufLen <= 0 || bufLen > maxStackBytes {
		return FormatError("%s requires a statically bounded non-empty byte slice", helper)
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if err := b.loadIR(call.Call.Args[1], asm.R2); err != nil {
		return err
	}
	if err := b.loadIR(call.Call.Args[2], asm.R3); err != nil {
		return err
	}
	if err := b.loadIR(buf.ID, asm.R4); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord))
	if b.contract.Kind == ebpf.CGroupSockopt {
		// struct bpf_sockopt has __bpf_md_ptr(struct bpf_sock *, sk) at offset 0.
		b.emit(asm.LoadMem(asm.R1, asm.R1, 0, asm.DWord))
	}
	b.emit(
		asm.Mov.Imm(asm.R5, int32(bufLen)),
		kernelHelperInstruction(helper),
	)
	return b.storeHelperErrorIR(call)
}

func isSockOptSetBytes(function *ExternalFunc, packagePath string) bool {
	if !isContextMethod(function, packagePath, "SockOpt", "SetBytes", 1, 1) ||
		!isErrorType(function.Signature.Results().At(0).Type()) {
		return false
	}
	slice, ok := types.Unalias(function.Signature.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(slice.Elem()), types.Typ[types.Byte])
}

func isSockOptSetRetVal(function *ExternalFunc, packagePath string) bool {
	return isContextMethod(function, packagePath, "SockOpt", "SetRetVal", 1, 1) &&
		isInteger(function.Signature.Params().At(0).Type()) &&
		isErrorType(function.Signature.Results().At(0).Type())
}

func isSyncMutex(function *ExternalFunc) bool {
	if function == nil || function.PkgPath != "sync" || function.Signature == nil || function.Signature.Recv() == nil ||
		function.Name != "Lock" && function.Name != "Unlock" {
		return false
	}
	receiver := types.Unalias(function.Signature.Recv().Type())
	if pointer, ok := receiver.(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	return isSyncMutexType(receiver)
}

func isCgroupReportCongestion(function *ExternalFunc, packagePath string) bool {
	return isContextMethod(function, packagePath, "CgroupSKB", "ReportCongestion", 0, 0)
}

func isCgroupBypassCap(function *ExternalFunc, packagePath string) bool {
	return isContextMethod(function, packagePath, "SockAddr", "BypassCap", 0, 0)
}

func isXDPContextRedirect(function *ExternalFunc, packagePath string) bool {
	return isContextMethod(function, packagePath, "XDP", "Redirect", 1, 1) &&
		isNetInterfaceType(function.Signature.Params().At(0).Type()) &&
		isRURAQType(function.Signature.Results().At(0).Type(), packagePath, "Verdict")
}

func isSKContextRedirect(function *ExternalFunc, packagePath string) bool {
	return (isContextMethod(function, packagePath, "SKSKB", "Redirect", 2, 1) ||
		isContextMethod(function, packagePath, "SocketMessage", "Redirect", 2, 1)) &&
		isNetConnType(function.Signature.Params().At(0).Type()) &&
		isBool(function.Signature.Params().At(1).Type()) &&
		isRURAQType(function.Signature.Results().At(0).Type(), packagePath, "Verdict")
}

func isFlowWrite(function *ExternalFunc, packagePath string) bool {
	return isContextMethod(function, packagePath, "FlowDissector", "SetFlow", -1, -1)
}

func (b *backend) emitCopyWords(dst, src asm.Register, dstOff, srcOff, count int16) {
	for i := range count {
		b.emit(
			asm.LoadMem(asm.R0, src, srcOff+i*4, asm.Word),
			asm.StoreMem(dst, dstOff+i*4, asm.R0, asm.Word),
		)
	}
}

func (b *backend) emitByteSwap16(dst, tmp asm.Register) {
	b.emit(
		asm.Mov.Reg(tmp, dst),
		asm.RSh.Imm(tmp, 8),
		asm.And.Imm(tmp, 0xff),
		asm.And.Imm(dst, 0xff),
		asm.LSh.Imm(dst, 8),
		asm.Or.Reg(dst, tmp),
	)
}

func (b *backend) lowerFlowWrite(call *InstructionIR) error {
	args := call.Call.Args
	if !b.entry || b.contract.Kind != ebpf.FlowDissector || len(args) != 5 || len(b.irFunction.Params) == 0 || args[0] != b.irFunction.Params[0] {
		return FormatError("SetFlow requires the original flow dissector context")
	}
	b.emit(
		asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
		// __sk_buff.flow_keys is a verifier-tracked writable bpf_flow_keys pointer.
		asm.LoadMem(asm.R2, asm.R1, 144, asm.DWord),
	)
	// transportOffset (uint16 at +2), protocol (uint8 at +9)
	if err := b.loadIR(args[1], asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R2, 2, asm.R0, asm.Half))
	if err := b.loadIR(args[2], asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R2, 9, asm.R0, asm.Byte))
	// src netip.AddrPort: port -> bswap16 -> +12
	if err := b.loadIR(args[3], asm.R3); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R0, asm.R3, netipPortOffset, asm.Half))
	b.emitByteSwap16(asm.R0, asm.R4)
	b.emit(asm.StoreMem(asm.R2, 12, asm.R0, asm.Half))
	// dst netip.AddrPort: port -> bswap16 -> +14
	if err := b.loadIR(args[4], asm.R5); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R0, asm.R5, netipPortOffset, asm.Half))
	b.emitByteSwap16(asm.R0, asm.R4)
	b.emit(asm.StoreMem(asm.R2, 14, asm.R0, asm.Half))
	// Branch on src address family (IPv4 vs IPv6).
	v6Label := b.valueLabelIR(call.ID, "flow_v6")
	doneLabel := b.valueLabelIR(call.ID, "flow_done")
	b.emit(
		asm.LoadMem(asm.R0, asm.R3, netipKindOffset, asm.Byte),
		asm.JNE.Imm(asm.R0, netipKindV4, v6Label),
		asm.StoreImm(asm.R2, 4, linuxEtherTypeIP, asm.Half),
		asm.LoadMem(asm.R0, asm.R3, 0, asm.Word),
		asm.StoreMem(asm.R2, 16, asm.R0, asm.Word),
		asm.LoadMem(asm.R0, asm.R5, 0, asm.Word),
		asm.StoreMem(asm.R2, 20, asm.R0, asm.Word),
		asm.Ja.Label(doneLabel),
	)
	b.mark(v6Label)
	b.emit(asm.StoreImm(asm.R2, 4, linuxEtherTypeIPv6, asm.Half))
	for i := int16(0); i < 4; i++ {
		b.emit(
			asm.LoadMem(asm.R0, asm.R3, i*4, asm.Word),
			asm.StoreMem(asm.R2, 16+i*4, asm.R0, asm.Word),
			asm.LoadMem(asm.R0, asm.R5, i*4, asm.Word),
			asm.StoreMem(asm.R2, 32+i*4, asm.R0, asm.Word),
		)
	}
	b.mark(doneLabel)
	return nil
}

func isEmbeddedContextMixin(typ types.Type, packagePath string) bool {
	return isContextType(typ, packagePath, "Probe")
}

func isSockAddrContextAddrPort(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.PkgPath != packagePath || function.Signature == nil ||
		function.Signature.Recv() == nil || function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 ||
		!isNetipAddrPortType(function.Signature.Results().At(0).Type()) {
		return false
	}
	recv := function.Signature.Recv().Type()
	return function.Name == "AddrPort" && (isContextType(recv, packagePath, "SockAddr") || isContextType(recv, packagePath, "sockAddr4") || isContextType(recv, packagePath, "sockAddr6") || isContextType(recv, packagePath, "SocketLookup"))
}

func isSockOpsLocalPort(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.PkgPath != packagePath || function.Signature == nil ||
		function.Signature.Recv() == nil || function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 ||
		!types.Identical(types.Unalias(function.Signature.Results().At(0).Type()), types.Typ[types.Uint16]) {
		return false
	}
	return function.Name == "LocalPort" && isContextType(function.Signature.Recv().Type(), packagePath, "SockOps")
}

// addrPortUsage reports whether a netip.AddrPort result is used exclusively
// for its Port() or exclusively for its Addr(), allowing lowerSockAddrContextAddrPort
// to omit dead context field loads.
func addrPortUsage(fn *FunctionIR, id ValueID) (needsAddr, needsPort bool) {
	v := fn.Value(id)
	if v == nil || len(v.Users) == 0 {
		return true, true
	}
	for _, user := range v.Users {
		if user == nil || user.Operation != IROpCall || user.Call == nil || len(user.Call.Args) != 1 || user.Call.Args[0] != id {
			return true, true
		}
		op, ok := resolveNetipOperationIR(user.Call.ExternalFunction())
		if !ok {
			return true, true
		}
		switch op {
		case netipOpAddrPortPort:
			needsPort = true
		case netipOpAddrPortAddr:
			needsAddr = true
		default:
			return true, true
		}
	}
	return needsAddr, needsPort
}

func (b *backend) lowerSockAddrContextAddrPort(call *InstructionIR) error {
	if err := b.requireOriginalContext(call, "AddrPort"); err != nil {
		return FormatError("AddrPort requires the original entry context")
	}
	dst, ok := b.aggregateStorageForIR(call.ID)
	if !ok {
		return FormatError("AddrPort result storage was not allocated")
	}
	needsAddr, needsPort := addrPortUsage(b.irFunction, call.ID)
	b.zeroMemory(dst.offset, netipAddrPortSize)
	b.emit(
		asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(dst.offset)),
	)
	if b.contract.Kind == ebpf.SkLookup {
		// struct bpf_sk_lookup: family@8, local_ip4@40, local_ip6[4]@44..56, local_port@60 (host order)
		if needsAddr {
			v6Label := b.valueLabelIR(call.ID, "sklookup_v6")
			doneLabel := b.valueLabelIR(call.ID, "sklookup_done")
			b.emit(
				asm.LoadMem(asm.R0, asm.R1, 8, asm.Word),
				asm.JEq.Imm(asm.R0, linuxAFInet6, v6Label),
				asm.LoadMem(asm.R0, asm.R1, 40, asm.Word),
				asm.StoreMem(asm.R2, 0, asm.R0, asm.Word),
				asm.StoreImm(asm.R2, netipKindOffset, netipKindV4, asm.Byte),
				asm.Ja.Label(doneLabel),
			)
			b.mark(v6Label)
			b.emitCopyWords(asm.R2, asm.R1, 0, 44, 4)
			b.emit(asm.StoreImm(asm.R2, netipKindOffset, netipKindV6, asm.Byte))
			b.mark(doneLabel)
		}
		if needsPort {
			b.emit(
				asm.LoadMem(asm.R0, asm.R1, 60, asm.Word),
				asm.StoreMem(asm.R2, netipPortOffset, asm.R0, asm.Half),
			)
		}
		return nil
	}
	// struct bpf_sock_addr: user_ip4@4, user_ip6[4]@8..20, user_port@24 (network byte order in low 16 bits)
	if needsAddr {
		callee := call.Call.ExternalFunction()
		isV6 := callee != nil && callee.Signature != nil && callee.Signature.Recv() != nil &&
			(isContextType(callee.Signature.Recv().Type(), b.packagePath, "sockAddr6") ||
				isContextType(callee.Signature.Recv().Type(), b.packagePath, "SockAddr") && sockAddrContractIsIPv6(b.contract.ID))
		if isV6 {
			b.emitCopyWords(asm.R2, asm.R1, 0, 8, 4)
			b.emit(asm.StoreImm(asm.R2, netipKindOffset, netipKindV6, asm.Byte))
		} else {
			b.emit(
				asm.LoadMem(asm.R0, asm.R1, 4, asm.Word),
				asm.StoreMem(asm.R2, 0, asm.R0, asm.Word),
				asm.StoreImm(asm.R2, netipKindOffset, netipKindV4, asm.Byte),
			)
		}
	}
	if needsPort {
		b.emit(asm.LoadMem(asm.R0, asm.R1, 24, asm.Word))
		b.emitByteSwap16(asm.R0, asm.R3)
		b.emit(asm.StoreMem(asm.R2, netipPortOffset, asm.R0, asm.Half))
	}
	return nil
}

func sockAddrContractIsIPv6(id contractID) bool {
	switch id {
	case contractCgroupBind6, contractCgroupConnect6, contractCgroupGetPeerName6, contractCgroupGetSockName6,
		contractCgroupSendMsg6, contractCgroupRecvMsg6:
		return true
	default:
		return false
	}
}

func (b *backend) lowerSockAddrContextPort(call *InstructionIR) error {
	callee := call.Call.ExternalFunction()
	if callee == nil {
		return FormatError("SockAddr port method is missing from module IR")
	}
	name := callee.Name
	if err := b.requireOriginalContext(call, name); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord))
	if b.contract.Kind == ebpf.SkLookup {
		b.emit(asm.LoadMem(asm.R0, asm.R1, 60, asm.Word))
	} else if b.contract.Kind == ebpf.SockOps {
		// struct bpf_sock_ops.local_port is a host-byte-order __u32 at offset 68.
		b.emit(asm.LoadMem(asm.R0, asm.R1, 68, asm.Word))
	} else {
		b.emit(asm.LoadMem(asm.R0, asm.R1, 24, asm.Word))
		b.emitByteSwap16(asm.R0, asm.R3)
	}
	result := b.irFunction.Value(call.ID)
	if result == nil {
		return FormatError("SockAddr port result is missing from module IR")
	}
	b.normalize(asm.R0, result.Type)
	return b.storeIntrinsicCall(call, asm.R0)
}

func (b *backend) lowerSockAddrSetAddrPort(call *InstructionIR) error {
	if !b.entry || b.contextSlot == 0 || len(call.Call.Args) != 2 || !b.hasOriginalContextIR(call) {
		return FormatError("SetAddrPort requires the original entry context")
	}
	if b.contract.Context != "SockAddr" {
		return FormatError("SetAddrPort requires a cgroup sock_addr entry point")
	}
	isV6 := false
	switch b.contract.ID {
	case contractCgroupBind4, contractCgroupConnect4, contractCgroupSendMsg4, contractCgroupRecvMsg4:
	case contractCgroupBind6, contractCgroupConnect6, contractCgroupSendMsg6, contractCgroupRecvMsg6:
		isV6 = true
	default:
		return FormatError("SetAddrPort is not writable in //ruraq:section %s", b.contract.Section)
	}
	invalid := b.valueLabelIR(call.ID, "sockaddr_set_invalid")
	done := b.valueLabelIR(call.ID, "sockaddr_set_done")
	if err := b.loadAggregateAddress(b.irFunction.Value(call.Call.Args[1]), asm.R2); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R0, asm.R2, netipKindOffset, asm.Byte))
	wantKind := int32(netipKindV4)
	if isV6 {
		wantKind = netipKindV6
	}
	b.emit(asm.JNE.Imm(asm.R0, wantKind, invalid))
	b.emit(asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord))
	if isV6 {
		b.emitCopyWords(asm.R1, asm.R2, 8, 0, 4)
	} else {
		b.emit(asm.LoadMem(asm.R0, asm.R2, 0, asm.Word), asm.StoreMem(asm.R1, 4, asm.R0, asm.Word))
	}
	b.emit(asm.LoadMem(asm.R0, asm.R2, netipPortOffset, asm.Half))
	b.emitByteSwap16(asm.R0, asm.R3)
	b.emit(asm.StoreMem(asm.R1, 24, asm.R0, asm.Word), asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(done))
	b.mark(invalid)
	b.emit(asm.LoadImm(asm.R0, int64(bpfErrorTagErrno|uint64(linuxErrnoEINVAL)), asm.DWord))
	b.mark(done)
	return b.storeIntrinsicCall(call, asm.R0)
}

func (b *backend) lowerSockOptSetBytes(call *InstructionIR) error {
	if err := b.requireOriginalContext(call, "SetBytes"); err != nil {
		return err
	}
	if call == nil || call.Call == nil || len(call.Call.Args) != 2 {
		return FormatError("SockOpt.SetBytes has invalid arguments")
	}
	src := b.irFunction.Value(call.Call.Args[1])
	if src == nil {
		return FormatError("SockOpt.SetBytes has invalid slice operand")
	}
	copyLen, bounded := boundedSliceLengthIR(src, b.analysis, make(map[*ValueIR]bool))
	if !bounded || copyLen < 0 || copyLen > maxStackBytes {
		return FormatError("SockOpt.SetBytes requires a statically bounded byte slice")
	}
	invalid := b.valueLabelIR(call.ID, "sockopt_setbytes_invalid")
	done := b.valueLabelIR(call.ID, "sockopt_setbytes_done")
	if copyLen > 0 {
		// Load ctx->optval (R2) and ctx->optval_end (R3), prove optval + copyLen <= optval_end.
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.LoadMem(asm.R2, asm.R1, 8, asm.DWord),
			asm.LoadMem(asm.R3, asm.R1, 16, asm.DWord),
			asm.Mov.Reg(asm.R4, asm.R2),
			asm.Add.Imm(asm.R4, int32(copyLen)),
			asm.JGT.Reg(asm.R4, asm.R3, invalid),
		)
		if err := b.loadIR(src.ID, asm.R3); err != nil {
			return err
		}
		for off := int64(0); off < copyLen; {
			n, sz := int64(1), asm.Byte
			switch {
			case copyLen-off >= 8:
				n, sz = 8, asm.DWord
			case copyLen-off >= 4:
				n, sz = 4, asm.Word
			case copyLen-off >= 2:
				n, sz = 2, asm.Half
			}
			b.emit(asm.LoadMem(asm.R0, asm.R3, int16(off), sz), asm.StoreMem(asm.R2, int16(off), asm.R0, sz))
			off += n
		}
	}
	b.emit(
		asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
		asm.Mov.Imm(asm.R0, int32(copyLen)),
		asm.StoreMem(asm.R1, 32, asm.R0, asm.Word),
		asm.Mov.Imm(asm.R0, 0),
		asm.Ja.Label(done),
	)
	b.mark(invalid)
	b.emit(asm.LoadImm(asm.R0, int64(bpfErrorTagErrno|uint64(linuxErrnoEINVAL)), asm.DWord))
	b.mark(done)
	return b.storeIntrinsicCall(call, asm.R0)
}

func (b *backend) lowerSockOptSetRetVal(call *InstructionIR) error {
	if err := b.requireOriginalContext(call, "SetRetVal"); err != nil {
		return err
	}
	if b.contract.ID != contractCgroupGetSockOpt {
		return FormatError("SetRetVal is only valid in //ruraq:section cgroup/getsockopt")
	}
	b.emit(
		asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
	)
	if err := b.loadIntrinsicArgument(call, 1, asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R1, 36, asm.R0, asm.Word), asm.Mov.Imm(asm.R0, 0))
	return b.storeIntrinsicCall(call, asm.R0)
}

func (b *backend) requireOriginalContext(call *InstructionIR, name string) error {
	if !b.entry || !b.hasOriginalContextIR(call) {
		return FormatError("%s requires the original entry context", name)
	}
	return nil
}

func contractContextRead(contract programContract, function *ExternalFunc, packagePath string) (contextFieldRead, bool) {
	if field, ok := taggedUAPIContextField(function, packagePath); ok &&
		uapiContextMatchesProgram(contract.Context, field.Path) {
		return field, true
	}
	for _, field := range contract.ContextFields {
		if function.Name == field.Method &&
			(isContextType(function.Signature.Recv().Type(), packagePath, contract.Context) ||
				isEmbeddedContextMixin(function.Signature.Recv().Type(), packagePath)) {
			return field, true
		}
	}
	return contextFieldRead{}, false
}

func contextFieldReadIntrinsic(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.PkgPath != packagePath ||
		function.Signature == nil || function.Signature.Recv() == nil {
		return false
	}
	for _, spec := range mir.ContractSpecs() {
		if _, ok := contractContextRead(programContract{Context: spec.ContextName, ContextFields: spec.Fields}, function, packagePath); ok {
			return true
		}
	}
	return false
}

func taggedUAPIContextField(function *ExternalFunc, packagePath string) (contextFieldRead, bool) {
	if function == nil || function.Signature == nil || function.Signature.Recv() == nil ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 {
		return contextFieldRead{}, false
	}
	receiver := types.Unalias(function.Signature.Recv().Type())
	if pointer, ok := receiver.Underlying().(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	named, ok := receiver.(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != packagePath {
		return contextFieldRead{}, false
	}
	structure, ok := named.Underlying().(*types.Struct)
	if !ok {
		return contextFieldRead{}, false
	}
	fieldName := lowerFirst(function.Name)
	for index := 0; index < structure.NumFields(); index++ {
		field := structure.Field(index)
		if field.Name() != fieldName && !(function.Name == "Type" && field.Name() == "socketType") {
			continue
		}
		path, ok := reflect.StructTag(structure.Tag(index)).Lookup("btf")
		if !ok {
			return contextFieldRead{}, false
		}
		layout, ok := uapiContextFieldLayout(path)
		if !ok {
			return contextFieldRead{}, false
		}
		return contextFieldRead{Method: function.Name, Offset: layout.Offset, Size: layout.Size, Path: path}, true
	}
	return contextFieldRead{}, false
}

func lowerFirst(name string) string {
	if name == "" {
		return name
	}
	return strings.ToLower(name[:1]) + name[1:]
}

func uapiContextMatchesProgram(context, fieldPath string) bool {
	root, _, ok := strings.Cut(fieldPath, ".")
	if !ok {
		return false
	}
	want := map[string]string{
		"Sock": "bpf_sock", "SockAddr": "bpf_sock_addr", "SockOpt": "bpf_sockopt",
		"SockOps": "bpf_sock_ops", "CgroupDevice": "bpf_cgroup_dev_ctx",
		"Sysctl": "bpf_sysctl", "SocketLookup": "bpf_sk_lookup",
	}[context]
	return want != "" && root == want
}

func (b *backend) lowerContextScalar(call *InstructionIR) error {
	field, ok := contractContextRead(b.contract, call.Call.ExternalFunction(), b.packagePath)
	if !ok || !b.entry || b.contextSlot == 0 || len(call.Call.Args) != 1 || !b.hasOriginalContextIR(call) {
		return FormatError("context field access requires the original entry context")
	}
	b.emit(
		asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
		asm.LoadMem(asm.R0, asm.R1, field.Offset, field.Size),
	)
	return b.storeIntrinsicCall(call, asm.R0)
}

func isCanonicalFunctionIntrinsic(function *ExternalFunc, packagePath, name string) bool {
	if function == nil {
		return false
	}
	origin := function.Origin
	if origin == nil {
		origin = function
	}
	return origin.Name == name && origin.PkgPath == packagePath &&
		origin.Signature != nil && origin.Signature.Recv() == nil
}

func isTCContextRedirect(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.Name != "Redirect" || function.PkgPath != packagePath || function.Signature == nil {
		return false
	}
	receiver := function.Signature.Recv()
	if receiver == nil {
		return false
	}
	recv := receiver.Type()
	for _, spec := range mir.ContractSpecs() {
		if (spec.ProgType == ebpf.SchedCLS || spec.ProgType == ebpf.SchedACT) &&
			spec.ContextName != "" && isContextType(recv, packagePath, spec.ContextName) {
			return true
		}
	}
	return false
}

func (b *backend) lowerRawTracepointArg(call *InstructionIR) error {
	if !b.entry || (b.contract.Kind != ebpf.RawTracepoint && b.contract.Kind != ebpf.RawTracepointWritable) ||
		len(call.Call.Args) != 2 || len(b.irFunction.Params) == 0 || call.Call.Args[0] != b.irFunction.Params[0] {
		return FormatError("Arg requires the entry RawTracepoint")
	}
	index, ok := constantInt64IR(b.irFunction, call.Call.Args[1])
	if !ok || index < 0 || index >= 6 {
		return FormatError("RawTracepoint.Arg requires a constant index in [0, 5]")
	}
	b.emit(
		asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
		asm.LoadMem(asm.R0, asm.R1, int16(index*8), asm.DWord),
	)
	return b.storeIntrinsicCall(call, asm.R0)
}

func (b *backend) lowerRedirect(call *InstructionIR) error {
	callee := call.Call.ExternalFunction()
	if (b.contract.Kind != ebpf.SchedCLS && b.contract.Kind != ebpf.SchedACT) || !b.entry || callee == nil || callee.Signature == nil || callee.Signature.Recv() == nil ||
		callee.Signature.Params().Len() != 1 || callee.Signature.Results().Len() != 1 || len(call.Call.Args) != 2 {
		return FormatError("Redirect requires a TC entry context and one net.Interface")
	}
	receiver := unwrapEmbeddedContextArgIR(b.irFunction, b.irFunction.Value(call.Call.Args[0]), b.packagePath)
	if receiver == nil || len(b.irFunction.Params) != 1 || receiver.ID != b.irFunction.Params[0] || !isContextType(receiver.Type, b.packagePath, b.contract.Context) {
		return FormatError("Redirect requires the entry %s", b.contract.Context)
	}
	dev := b.irFunction.Value(call.Call.Args[1])
	result := b.irFunction.Value(call.ID)
	if dev == nil || result == nil || !isNetInterfaceType(dev.Type) || !isRURAQType(result.Type, b.packagePath, b.contract.VerdictType) {
		return FormatError("Redirect requires a net.Interface and the hook verdict type")
	}
	registers, err := currentBPF.Helper.Arguments(2)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if dev.Kind == ValConst {
		b.emit(asm.Mov.Imm(registers[0], 0))
	} else {
		if err := b.loadIR(dev.ID, registers[0]); err != nil {
			return err
		}
		b.normalize(registers[0], types.Typ[types.Uint32])
	}
	b.emit(asm.Mov.Imm(registers[1], 0), kernelHelperInstruction(asm.FnRedirect))
	b.abiVerdictValues[call.ID] = true
	return b.storeIntrinsicCall(call, currentBPF.Helper.ResultRegister)
}

func validateIntrinsicCall(call *InstructionIR, argumentCount, resultCount int) error {
	signature := intrinsicCallSignature(call)
	if signature == nil || len(call.Call.Args) != argumentCount || signature.Params().Len() != argumentCount {
		return FormatError("intrinsic call has an invalid argument signature")
	}
	if signature.Results().Len() != resultCount {
		return FormatError("intrinsic call has an invalid result signature")
	}
	return nil
}

func (b *backend) emitHelperSuccess(call *InstructionIR, prefix string) {
	trueLabel := b.valueLabelIR(call.ID, prefix+"_ok")
	doneLabel := b.valueLabelIR(call.ID, prefix+"_done")
	resultRegister := currentBPF.Helper.ResultRegister
	b.emit(asm.JEq.Imm(resultRegister, 0, trueLabel), asm.Mov.Imm(resultRegister, 0), asm.Ja.Label(doneLabel))
	b.mark(trueLabel)
	b.emit(asm.Mov.Imm(resultRegister, 1))
	b.mark(doneLabel)
	_ = b.storeIntrinsicCall(call, resultRegister)
}

func isDebugPrint(call *InstructionIR) bool {
	return call != nil && call.Call != nil && (call.Call.Builtin == "print" || call.Call.Builtin == "println")
}

func debugPrintCharArg(call *InstructionIR, arg *ValueIR) (*ValueIR, bool) {
	if call == nil || call.Block == nil || call.Block.Function == nil || arg == nil || arg.Def == nil {
		return nil, false
	}
	if arg.Def.Operation != IROpConvert || len(arg.Def.Args) != 1 {
		return nil, false
	}
	src := call.Block.Function.Value(arg.Def.Args[0])
	if src == nil || !isInteger(src.Type) {
		return nil, false
	}
	return src, true
}

// debugFormatWithLimit builds the helper format independently of user-supplied
// percent signs, supporting up to maxArgs integer arguments (3 for trace_printk,
// 12 for trace_vprintk when bpf_loop/vprintk helpers are available).
func debugFormatWithLimit(call *InstructionIR, maxArgs int) (string, []*ValueIR, error) {
	if call == nil || call.Call == nil || call.Block == nil || call.Block.Function == nil || (call.Call.Builtin != "print" && call.Call.Builtin != "println") {
		return "", nil, FormatError("unsupported debug print call")
	}
	newline := call.Call.Builtin == "println"
	var format strings.Builder
	var values []*ValueIR
	for i, argID := range call.Call.Args {
		arg := call.Block.Function.Value(argID)
		if arg == nil {
			return "", nil, FormatError("print argument is missing from module IR")
		}
		if newline && i > 0 {
			format.WriteByte(' ')
		}
		switch {
		case isStringType(arg.Type):
			if arg.Const == nil {
				if src, ok := debugPrintCharArg(call, arg); ok {
					if len(values) == maxArgs {
						return "", nil, FormatError("print supports at most three integer arguments")
					}
					values = append(values, src)
					format.WriteString("%c")
					continue
				}
				return "", nil, FormatError("print requires a constant string")
			}
			literal := constant.StringVal(arg.Const)
			if !utf8.ValidString(literal) || strings.IndexByte(literal, 0) >= 0 {
				return "", nil, FormatError("print requires valid UTF-8 without NUL bytes")
			}
			format.WriteString(strings.ReplaceAll(literal, "%", "%%"))
		case isInteger(arg.Type):
			if len(values) == maxArgs {
				return "", nil, FormatError("print supports at most three integer arguments")
			}
			values = append(values, arg)
			if isSigned(arg.Type) {
				format.WriteString("%lld")
			} else {
				format.WriteString("%llu")
			}
		default:
			return "", nil, FormatError("print supports only constant strings and integers")
		}
	}
	if newline {
		format.WriteByte('\n')
	}
	if format.Len() > 95 {
		return "", nil, FormatError("print format exceeds 95 bytes")
	}
	return format.String(), values, nil
}

func (b *backend) debugPrintMaxArgs() int {
	if b != nil && b.target != nil && b.target.HasBPFLoop {
		return 12
	}
	return 3
}

func (b *backend) lowerDebugPrint(call *InstructionIR) error {
	message, values, err := debugFormatWithLimit(call, b.debugPrintMaxArgs())
	if err != nil {
		return err
	}
	offset, ok := b.stringsIR[call]
	if !ok {
		return FormatError("print format was not allocated")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	for i, v := range []byte(message + "\x00") {
		b.emit(asm.StoreImm(asm.R10, offset+int16(i), int64(v), asm.Byte))
	}
	if len(values) > 3 {
		argsOff, err := b.allocateAligned(len(values)*8, 8)
		if err != nil {
			return err
		}
		for i, value := range values {
			if err := b.loadIR(value.ID, asm.R0); err != nil {
				return err
			}
			b.normalize(asm.R0, value.Type)
			b.emit(asm.StoreMem(asm.R10, argsOff+int16(i*8), asm.R0, asm.DWord))
		}
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(offset)),
			asm.Mov.Imm(asm.R2, int32(len(message)+1)),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(argsOff)),
			asm.Mov.Imm(asm.R4, int32(len(values)*8)),
			kernelHelperInstruction(asm.FnTraceVprintk),
		)
		return nil
	}
	registers, err := currentBPF.Helper.Arguments(2 + len(values))
	if err != nil {
		return err
	}
	for i, value := range values {
		if err := b.loadIR(value.ID, registers[2+i]); err != nil {
			return err
		}
		b.normalize(registers[2+i], value.Type)
	}
	b.emit(asm.Mov.Reg(registers[0], asm.R10),
		asm.Add.Imm(registers[0], int32(offset)),
		asm.Mov.Imm(registers[1], int32(len(message)+1)),
		kernelHelperInstruction(asm.FnTracePrintk))
	return nil
}

// kfuncFlag records reviewed Linux BPF kfunc flags that BTF prototypes alone
// do not encode.
type kfuncFlag uint32

const (
	kfAcquire kfuncFlag = 1 << iota
	kfRelease
	kfRetNull
	kfSleepable
	kfRCU
)

// kfuncOwnershipEffect classifies how a kernel operation affects reference
// ownership.
type kfuncOwnershipEffect uint8

const (
	kfuncOwnershipNone kfuncOwnershipEffect = iota
	kfuncOwnershipAcquire
	kfuncOwnershipBorrow
	kfuncOwnershipRelease
	kfuncOwnershipInitSlot
	kfuncOwnershipReleaseSlot
)

// kfuncExecutionPolicy captures target execution constraints for a kernel
// operation.
type kfuncExecutionPolicy struct {
	allowedKinds     []ebpf.ProgramType
	allowedHooks     []string
	requireSleepable bool
	forbiddenHooks   []string
	forbidInRCU      bool
}

// kernelCallKind distinguishes stable helper IDs from BTF-resolved kfunc
// symbols. It describes call dispatch, independently of the private subprogram
// ABI in abi.go.
type kernelCallKind uint8

const (
	kernelCallHelper kernelCallKind = iota
	kernelCallKfunc
)

type resourceOwnership uint8

const (
	ownershipNone resourceOwnership = iota
	ownershipAcquire
	ownershipRelease
	ownershipTrustedArg
)

type kernelCallFlag uint16

const (
	callSleepable kernelCallFlag = 1 << iota
	callRCU
	callDestructive
	callNullableReturn
	callInvalidatesPacket
	callArenaArg
)

// KernelCallSpec is the shared descriptor for one helper or kfunc. The
// operation field carries the existing detailed kfunc prototype contract
// until all compiler passes have migrated to the common fields.
type KernelCallSpec struct {
	GoReceiver string             `json:"goReceiver,omitempty"`
	GoName     string             `json:"goName"`
	Kind       kernelCallKind     `json:"kind"`
	Helper     asm.BuiltinFunc    `json:"helper,omitempty"`
	BTFSymbol  string             `json:"btfSymbol,omitempty"`
	Ownership  resourceOwnership  `json:"ownership"`
	Resource   string             `json:"resource,omitempty"`
	ReleaseBy  string             `json:"releaseBy,omitempty"`
	Flags      kernelCallFlag     `json:"flags,omitempty"`
	Effects    memoryEffects      `json:"-"`
	Programs   []ebpf.ProgramType `json:"programs,omitempty"`
	ResultKind types.BasicKind    `json:"resultKind,omitempty"`

	operation kernelOperationContract `json:"-"`
}

// MarshalJSON encodes the declarative registry fields with readable enum
// names by delegating to mir.KernelCallSpec.
func (spec KernelCallSpec) MarshalJSON() ([]byte, error) {
	return mir.KernelCallSpec{
		GoReceiver: spec.GoReceiver,
		GoName:     spec.GoName,
		Kind:       mir.KernelCallKind(spec.Kind),
		Helper:     spec.Helper,
		BTFSymbol:  spec.BTFSymbol,
		Ownership:  mir.ResourceOwnership(spec.Ownership),
		Resource:   spec.Resource,
		ReleaseBy:  spec.ReleaseBy,
		Flags:      mir.KernelCallFlag(spec.Flags),
		Programs:   spec.Programs,
	}.MarshalJSON()
}

// KernelCalls returns the compiler's helper and kfunc registry for generated
// documentation. The returned slice is independent of the registry.
func KernelCalls() []KernelCallSpec {
	return slices.Clone(kernelCallTable)
}

func lookupKernelCallByGoName(receiver, name string) (KernelCallSpec, bool) {
	for _, call := range kernelCallTable {
		if call.GoReceiver == receiver && call.GoName == name {
			return call, true
		}
	}
	return KernelCallSpec{}, false
}

func lookupKernelCallByHelper(helper asm.BuiltinFunc) (KernelCallSpec, bool) {
	for _, call := range kernelCallTable {
		if call.Kind == kernelCallHelper && call.Helper == helper {
			return call, true
		}
	}
	return KernelCallSpec{}, false
}

func kernelHelperInstruction(helper asm.BuiltinFunc) asm.Instruction {
	call, ok := lookupKernelCallByHelper(helper)
	if !ok {
		panic(FormatError("BPF helper %s is missing from the kernel-call registry", helper))
	}
	return call.Helper.Call()
}

func lookupKernelCallByBTF(symbol string) (KernelCallSpec, bool) {
	for _, call := range kernelCallTable {
		if call.Kind == kernelCallKfunc && call.BTFSymbol == symbol {
			return call, true
		}
	}
	return KernelCallSpec{}, false
}

// kernelResourceContract describes a canonical kernel-managed or local-object
// resource class shared by recognition, ownership, BTF emission, and lowering.
type kernelResourceContract struct {
	goTypeName           string
	btfStructName        string
	kernelManaged        bool
	stackOnly            bool
	kptrSupported        bool
	acquireKfunc         string
	releaseKfunc         string
	requiresRCUOnKptrAcq bool
	opaqueNonAllocatable bool
	abiVariant           string
}

// kernelOperationContract is the compiler-owned semantic catalog entry for an
// external kfunc symbol.
type kernelOperationContract struct {
	symbol            string
	resource          string
	flags             kfuncFlag
	ownership         kfuncOwnershipEffect
	memoryEffect      string
	execution         kfuncExecutionPolicy
	requiresGPL       bool
	requiresKernelBTF bool
	paramCount        int
	returnsPointer    bool
	returnsVoid       bool
	abiVariant        string
}

var kernelResourceCatalog = buildKernelResourceCatalog()

func buildKernelResourceCatalog() map[string]kernelResourceContract {
	out := make(map[string]kernelResourceContract, 4)
	for _, name := range [...]string{"Task", "KernelSocket", "fileDynptr", "iterNum"} {
		if r, ok := mir.LookupKernelResourceContract(name); ok {
			out[name] = kernelResourceContract{
				goTypeName:           r.GoTypeName,
				btfStructName:        r.BTFStructName,
				kernelManaged:        r.KernelManaged,
				stackOnly:            r.StackOnly,
				kptrSupported:        r.KptrSupported,
				acquireKfunc:         r.AcquireKfunc,
				releaseKfunc:         r.ReleaseKfunc,
				requiresRCUOnKptrAcq: r.RequiresRCUOnKptrAcq,
				opaqueNonAllocatable: r.OpaqueNonAllocatable,
				abiVariant:           r.ABIVariant,
			}
		}
	}
	return out
}

var kernelCallTable = buildKernelCallTable()

func buildKernelCallTable() []KernelCallSpec {
	mirSpecs := mir.KernelCallSpecs()
	out := make([]KernelCallSpec, 0, len(mirSpecs))
	for _, s := range mirSpecs {
		op := s.Operation
		out = append(out, KernelCallSpec{
			GoReceiver: s.GoReceiver,
			GoName:     s.GoName,
			Kind:       kernelCallKind(s.Kind),
			Helper:     s.Helper,
			BTFSymbol:  s.BTFSymbol,
			Ownership:  resourceOwnership(s.Ownership),
			Resource:   s.Resource,
			ReleaseBy:  s.ReleaseBy,
			Flags:      kernelCallFlag(s.Flags),
			Effects:    memoryEffects{WritePacket: s.Effects.WritePacket},
			Programs:   slices.Clone(s.Programs),
			ResultKind: s.ResultKind,
			operation: kernelOperationContract{
				symbol:       op.Symbol,
				resource:     op.Resource,
				flags:        kfuncFlag(op.Flags),
				ownership:    kfuncOwnershipEffect(op.Ownership),
				memoryEffect: op.MemoryEffect,
				execution: kfuncExecutionPolicy{
					allowedKinds:     slices.Clone(op.Execution.AllowedKinds),
					allowedHooks:     slices.Clone(op.Execution.AllowedHooks),
					requireSleepable: op.Execution.RequireSleepable,
					forbiddenHooks:   slices.Clone(op.Execution.ForbiddenHooks),
					forbidInRCU:      op.Execution.ForbidInRCU,
				},
				requiresGPL:       op.RequiresGPL,
				requiresKernelBTF: op.RequiresKernelBTF,
				paramCount:        op.ParamCount,
				returnsPointer:    op.ReturnsPointer,
				returnsVoid:       op.ReturnsVoid,
				abiVariant:        op.ABIVariant,
			},
		})
	}
	return out
}

func lookupKernelOperationContract(symbol string) (kernelOperationContract, bool) {
	call, ok := lookupKernelCallByBTF(symbol)
	return call.operation, ok
}

func lookupKernelResourceContract(goTypeName string) (kernelResourceContract, bool) {
	contract, ok := kernelResourceCatalog[goTypeName]
	return contract, ok
}

func resolveKernelResourceType(typ types.Type, packagePath string) (kernelResourceContract, bool) {
	if typ == nil {
		return kernelResourceContract{}, false
	}
	unaliased := types.Unalias(typ)
	if ptr, ok := unaliased.Underlying().(*types.Pointer); ok {
		unaliased = types.Unalias(ptr.Elem())
	}
	named, ok := unaliased.(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return kernelResourceContract{}, false
	}
	if named.Obj().Pkg().Path() == "net" && (named.Obj().Name() == "UDPConn" || named.Obj().Name() == "conn") {
		return lookupKernelResourceContract("KernelSocket")
	}
	if named.Obj().Pkg().Path() != packagePath {
		return kernelResourceContract{}, false
	}
	if named.Obj().Name() == "kernelSocket" {
		return lookupKernelResourceContract("KernelSocket")
	}
	return lookupKernelResourceContract(named.Obj().Name())
}

func isKernelFilePointerType(typ types.Type, packagePath string) bool {
	return isNamedPointerType(typ, packagePath, "BinaryParameters") || isNamedPointerType(typ, packagePath, "kernelFile")
}

func isFileDynptrPointerType(typ types.Type, packagePath string) bool {
	return isNamedPointerType(typ, packagePath, "fileDynptr")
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

func validateKernelContractCatalog() error {
	helperIDs := make(map[asm.BuiltinFunc]string)
	kfuncSymbols := make(map[string]bool)
	for _, call := range kernelCallTable {
		switch call.Kind {
		case kernelCallHelper:
			if call.Helper == 0 || call.BTFSymbol != "" {
				return FormatError("kernel helper descriptor %q must have a non-zero helper ID and no BTF symbol", call.GoName)
			}
			if previous, exists := helperIDs[call.Helper]; exists {
				return FormatError("kernel helper ID %s is duplicated by %s and %s", call.Helper, previous, call.GoName)
			}
			helperIDs[call.Helper] = call.GoName
		case kernelCallKfunc:
			if call.BTFSymbol == "" || call.Helper != 0 {
				return FormatError("kernel kfunc descriptor %q must have a BTF symbol and no helper ID", call.GoName)
			}
			if kfuncSymbols[call.BTFSymbol] {
				return FormatError("kernel kfunc symbol %q is duplicated", call.BTFSymbol)
			}
			kfuncSymbols[call.BTFSymbol] = true
			if call.operation.symbol != "" {
				if err := validateKernelOperationContract(call.BTFSymbol, call.operation); err != nil {
					return err
				}
			}
			if call.Ownership == ownershipAcquire && call.ReleaseBy != "" {
				release, exists := lookupKernelCallByBTF(call.ReleaseBy)
				if !exists || release.Ownership != ownershipRelease || release.Resource != call.Resource {
					return FormatError("kernel call %q has an invalid release target %q", call.BTFSymbol, call.ReleaseBy)
				}
			} else if call.Ownership == ownershipAcquire {
				return FormatError("kernel call %q acquires %s without a release target", call.BTFSymbol, call.Resource)
			}
			if call.Ownership == ownershipRelease && call.ReleaseBy != "" && call.ReleaseBy != call.BTFSymbol {
				return FormatError("kernel release %q has an unexpected release target %q", call.BTFSymbol, call.ReleaseBy)
			}
		default:
			return FormatError("kernel call descriptor %q has unknown dispatch kind %d", call.GoName, call.Kind)
		}
	}
	for name, res := range kernelResourceCatalog {
		if res.goTypeName != name || res.btfStructName == "" || res.abiVariant == "" {
			return FormatError("kernel resource contract %q is incomplete", name)
		}
		if res.acquireKfunc != "" {
			acq, ok := lookupKernelCallByBTF(res.acquireKfunc)
			if !ok || acq.Ownership != ownershipAcquire || acq.Resource != name || acq.ReleaseBy != res.releaseKfunc {
				return FormatError("kernel resource %q acquire kfunc %q is missing or inconsistent", name, res.acquireKfunc)
			}
		}
		if res.kernelManaged {
			rel, ok := lookupKernelCallByBTF(res.releaseKfunc)
			if !ok || rel.Ownership != ownershipRelease || rel.Resource != name {
				return FormatError("kernel resource %q release kfunc %q is missing or inconsistent", name, res.releaseKfunc)
			}
		}
	}
	return nil
}

func validateKernelOperationContract(symbol string, op kernelOperationContract) error {
	if op.symbol == "" || op.symbol != symbol {
		return FormatError("kernel operation %q has mismatched symbol identity", symbol)
	}
	if op.memoryEffect == "" {
		return FormatError("kernel operation %q is missing explicit memory effect metadata", symbol)
	}
	if op.abiVariant == "" {
		return FormatError("kernel operation %q is missing ABI variant metadata", symbol)
	}
	if !op.requiresGPL {
		return FormatError("kernel operation %q must require a GPL-compatible license", symbol)
	}
	if op.flags&kfAcquire != 0 {
		if op.ownership != kfuncOwnershipAcquire || !op.returnsPointer || op.returnsVoid {
			return FormatError("kernel operation %q has contradictory acquire contract", symbol)
		}
	}
	if op.flags&kfRelease != 0 {
		switch op.ownership {
		case kfuncOwnershipRelease:
			if !op.returnsVoid || op.returnsPointer {
				return FormatError("kernel operation %q has contradictory release contract", symbol)
			}
		case kfuncOwnershipReleaseSlot:
			if op.returnsPointer {
				return FormatError("kernel operation %q has contradictory slot release contract", symbol)
			}
		default:
			return FormatError("kernel operation %q has contradictory release contract", symbol)
		}
	}
	if op.ownership == kfuncOwnershipInitSlot && (op.returnsVoid || op.returnsPointer) {
		return FormatError("kernel operation %q has contradictory slot init contract", symbol)
	}
	if op.flags&kfSleepable != 0 {
		if !op.execution.requireSleepable || !op.execution.forbidInRCU {
			return FormatError("kernel operation %q has contradictory sleepable contract", symbol)
		}
	}
	if op.resource != "" {
		if _, ok := kernelResourceCatalog[op.resource]; !ok {
			return FormatError("kernel operation %q references unknown resource %q", symbol, op.resource)
		}
	}
	return nil
}

func programContractIsSleepable(contract programContract) bool {
	if contract.Kind == ebpf.Syscall {
		return true
	}
	return contract.Flags&bpfFlagSleepable != 0
}

func validateKfuncExecutionContract(op kernelOperationContract, prog programContract, entryName string) error {
	policy := op.execution
	if len(policy.allowedKinds) != 0 {
		allowed := false
		for _, kind := range policy.allowedKinds {
			if prog.Kind == kind {
				allowed = true
				break
			}
		}
		if !allowed {
			return diag.WrapCode(diag.CodeCapability, FormatError("%s: requires an admitted execution contract; reached from %s (%s)", op.symbol, entryName, prog.Kind))
		}
	}
	if policy.requireSleepable && !programContractIsSleepable(prog) {
		return diag.WrapCode(diag.CodeCapability, FormatError("%s: requires an admitted sleepable execution contract; reached from %s (%s)", op.symbol, entryName, prog.Section))
	}
	if len(policy.allowedHooks) != 0 {
		hookAllowed := false
		for _, allowed := range policy.allowedHooks {
			if prog.AttachTo == allowed || prog.TargetName == allowed {
				hookAllowed = true
				break
			}
		}
		if !hookAllowed {
			return diag.WrapCode(diag.CodeCapability, FormatError("%s: hook %q is not in the admitted hook set (%s)", op.symbol, prog.AttachTo, strings.Join(policy.allowedHooks, ", ")))
		}
	}
	for _, forbidden := range policy.forbiddenHooks {
		if prog.AttachTo == forbidden || prog.TargetName == forbidden {
			return diag.WrapCode(diag.CodeCapability, FormatError("%s: socket kfunc set is not permitted for LSM hook %s", op.symbol, forbidden))
		}
	}
	return nil
}

// ksockBTFLayout holds BTF-verified sizes and field offsets for Linux kernel
// socket kfuncs so lowering never relies on guessed host offsets.
type ksockBTFLayout struct {
	ksockStruct     *btf.Struct
	optsSize        uint32
	optsFamilyOff   uint32
	optsTypeOff     uint32
	optsProtocolOff uint32
	optsReservedOff uint32
	addrUnionSize   uint32
	inFamilyOff     uint32
	inPortOff       uint32
	inAddrOff       uint32
	in6FamilyOff    uint32
	in6PortOff      uint32
	in6FlowinfoOff  uint32
	in6AddrOff      uint32
	in6ScopeIDOff   uint32
}

func resolveKsockBTFLayout(spec *btf.Spec) (*ksockBTFLayout, error) {
	if spec == nil {
		return nil, FormatError("KernelSocket requires reference kernel BTF")
	}
	var ksStruct *btf.Struct
	if err := spec.TypeByName("bpf_ksock", &ksStruct); err != nil {
		return nil, FormatError("reference kernel BTF does not define struct bpf_ksock: %v", err)
	}
	var optsStruct *btf.Struct
	if err := spec.TypeByName("bpf_ksock_create_opts", &optsStruct); err != nil {
		return nil, FormatError("reference kernel BTF does not define struct bpf_ksock_create_opts: %v", err)
	}
	if optsStruct.Size != 4 {
		return nil, FormatError("reference kernel BTF struct bpf_ksock_create_opts has size %d; want 4", optsStruct.Size)
	}
	optsOffs := map[string]uint32{}
	for _, m := range optsStruct.Members {
		if m.BitfieldSize != 0 || m.Offset%8 != 0 {
			return nil, FormatError("reference kernel BTF struct bpf_ksock_create_opts.%s has unsupported bitfield layout", m.Name)
		}
		optsOffs[m.Name] = m.Offset.Bytes()
	}
	for _, req := range []string{"family", "type", "protocol", "reserved"} {
		if _, ok := optsOffs[req]; !ok {
			return nil, FormatError("reference kernel BTF struct bpf_ksock_create_opts is missing member %q", req)
		}
	}

	var addrUnion *btf.Union
	if err := spec.TypeByName("bpf_ksock_addr", &addrUnion); err != nil {
		return nil, FormatError("reference kernel BTF does not define union bpf_ksock_addr: %v", err)
	}
	if addrUnion.Size < 28 || addrUnion.Size > 128 {
		return nil, FormatError("reference kernel BTF union bpf_ksock_addr has unsupported size %d", addrUnion.Size)
	}
	var sinStruct, sin6Struct *btf.Struct
	for _, m := range addrUnion.Members {
		if m.Offset != 0 {
			return nil, FormatError("reference kernel BTF union bpf_ksock_addr.%s has non-zero offset", m.Name)
		}
		if st, ok := btf.UnderlyingType(m.Type).(*btf.Struct); ok {
			switch st.Name {
			case "sockaddr_in":
				sinStruct = st
			case "sockaddr_in6":
				sin6Struct = st
			}
		}
	}
	if sinStruct == nil || sin6Struct == nil {
		return nil, FormatError("reference kernel BTF union bpf_ksock_addr is incompatible with the supported ABI (missing sockaddr_in or sockaddr_in6)")
	}
	findOff := func(st *btf.Struct, name string) (uint32, error) {
		for _, m := range st.Members {
			if m.Name == name && m.BitfieldSize == 0 && m.Offset%8 == 0 {
				return m.Offset.Bytes(), nil
			}
		}
		return 0, FormatError("reference kernel BTF struct %s is missing member %q", st.Name, name)
	}
	layout := &ksockBTFLayout{
		ksockStruct:     ksStruct,
		optsSize:        optsStruct.Size,
		optsFamilyOff:   optsOffs["family"],
		optsTypeOff:     optsOffs["type"],
		optsProtocolOff: optsOffs["protocol"],
		optsReservedOff: optsOffs["reserved"],
		addrUnionSize:   addrUnion.Size,
	}
	for _, field := range []struct {
		st   *btf.Struct
		name string
		dst  *uint32
	}{
		{sinStruct, "sin_family", &layout.inFamilyOff},
		{sinStruct, "sin_port", &layout.inPortOff},
		{sinStruct, "sin_addr", &layout.inAddrOff},
		{sin6Struct, "sin6_family", &layout.in6FamilyOff},
		{sin6Struct, "sin6_port", &layout.in6PortOff},
		{sin6Struct, "sin6_flowinfo", &layout.in6FlowinfoOff},
		{sin6Struct, "sin6_addr", &layout.in6AddrOff},
		{sin6Struct, "sin6_scope_id", &layout.in6ScopeIDOff},
	} {
		off, err := findOff(field.st, field.name)
		if err != nil {
			return nil, err
		}
		*field.dst = off
	}
	return layout, nil
}

func validateKfuncBTFPrototype(symbol string, spec *btf.Spec) (*btf.Func, error) {
	op, ok := lookupKernelOperationContract(symbol)
	if !ok {
		return nil, FormatError("ruraq:kfunc %s: no complete trusted kernel operation contract", symbol)
	}
	if spec == nil {
		return nil, FormatError("%s requires reference kernel BTF (pass -kernel-btf or compile on a kernel with /sys/kernel/btf/vmlinux)", symbol)
	}
	var fn *btf.Func
	if err := spec.TypeByName(obj.StripFlavorSuffix(symbol), &fn); err != nil {
		return nil, diag.WrapCode(diag.CodeCapability, FormatError("%s is unavailable in reference kernel BTF", symbol))
	}
	proto, ok := fn.Type.(*btf.FuncProto)
	if !ok {
		return nil, FormatError("%s in reference kernel BTF has no function prototype", symbol)
	}
	if len(proto.Params) != op.paramCount {
		return nil, FormatError("%s in reference kernel BTF has %d parameters; expected %d", symbol, len(proto.Params), op.paramCount)
	}
	_, isVoid := btf.UnderlyingType(proto.Return).(*btf.Void)
	_, isPtr := btf.UnderlyingType(proto.Return).(*btf.Pointer)
	if op.returnsVoid && !isVoid {
		return nil, FormatError("%s in reference kernel BTF has non-void return type", symbol)
	}
	if op.returnsPointer && !isPtr {
		return nil, FormatError("%s in reference kernel BTF has non-pointer return type", symbol)
	}
	if !op.returnsVoid && !op.returnsPointer {
		retInt, isInt := btf.UnderlyingType(proto.Return).(*btf.Int)
		if !isInt || retInt.Size != 4 || retInt.Encoding != btf.Signed {
			return nil, FormatError("%s in reference kernel BTF must return signed 32-bit int", symbol)
		}
	}
	// Verify pointer target struct identity for resource-typed kfuncs.
	if op.resource != "" {
		res, _ := lookupKernelResourceContract(op.resource)
		checkStructPtr := func(t btf.Type, label string) error {
			ptr, ok := btf.UnderlyingType(t).(*btf.Pointer)
			if !ok {
				return FormatError("%s %s in reference kernel BTF must be a pointer to struct %s", symbol, label, res.btfStructName)
			}
			st, ok := btf.UnderlyingType(ptr.Target).(*btf.Struct)
			if !ok || st.Name != res.btfStructName {
				return FormatError("%s %s in reference kernel BTF must point to struct %s", symbol, label, res.btfStructName)
			}
			return nil
		}
		if op.returnsPointer {
			if symbol == bpfIterNumNextKfunc {
				ptr, ok := btf.UnderlyingType(proto.Return).(*btf.Pointer)
				if !ok {
					return nil, FormatError("%s return in reference kernel BTF must be a pointer to int", symbol)
				}
				elem, ok := btf.UnderlyingType(ptr.Target).(*btf.Int)
				if !ok || elem.Size != 4 || elem.Encoding != btf.Signed {
					return nil, FormatError("%s return in reference kernel BTF must point to signed 32-bit int", symbol)
				}
			} else if err := checkStructPtr(proto.Return, "return"); err != nil {
				return nil, err
			}
		}
		if op.ownership == kfuncOwnershipBorrow || op.ownership == kfuncOwnershipRelease || op.ownership == kfuncOwnershipReleaseSlot || (op.flags&kfRCU != 0 && op.paramCount >= 1) {
			if err := checkStructPtr(proto.Params[0].Type, "parameter 0"); err != nil {
				return nil, err
			}
		}
		if op.ownership == kfuncOwnershipInitSlot && op.paramCount == 3 {
			if symbol == bpfIterNumNewKfunc {
				if err := checkStructPtr(proto.Params[0].Type, "parameter 0"); err != nil {
					return nil, err
				}
				for idx := 1; idx <= 2; idx++ {
					argInt, ok := btf.UnderlyingType(proto.Params[idx].Type).(*btf.Int)
					if !ok || argInt.Size != 4 || argInt.Encoding != btf.Signed {
						return nil, FormatError("%s parameter %d in reference kernel BTF must be signed 32-bit int", symbol, idx)
					}
				}
			} else {
				// bpf_dynptr_from_file(struct file *, u32, struct bpf_dynptr *ptr__uninit)
				p0, ok := btf.UnderlyingType(proto.Params[0].Type).(*btf.Pointer)
				if !ok {
					return nil, FormatError("%s parameter 0 in reference kernel BTF must be a pointer to struct file", symbol)
				}
				st0, ok := btf.UnderlyingType(p0.Target).(*btf.Struct)
				if !ok || st0.Name != "file" {
					return nil, FormatError("%s parameter 0 in reference kernel BTF must point to struct file", symbol)
				}
				p1, ok := btf.UnderlyingType(proto.Params[1].Type).(*btf.Int)
				if !ok || p1.Size != 4 || p1.Encoding != btf.Unsigned {
					return nil, FormatError("%s parameter 1 in reference kernel BTF must be unsigned 32-bit flags", symbol)
				}
				if err := checkStructPtr(proto.Params[2].Type, "parameter 2"); err != nil {
					return nil, err
				}
				if !strings.HasSuffix(proto.Params[2].Name, "__uninit") {
					return nil, FormatError("%s parameter 2 in reference kernel BTF must carry __uninit annotation", symbol)
				}
			}
		}
	}
	return fn, nil
}

// fileReaderBTFLayout holds BTF-validated sizes for Linux file dynptr operations.
type fileReaderBTFLayout struct {
	dynptrSize uint32
}

// resolveFileReaderBTFLayout validates reference BTF definitions for
// linux_binprm.file, file.f_inode, file.f_mode, inode.i_mode, inode.i_size,
// and struct bpf_dynptr before lowering file reader operations.
func resolveFileReaderBTFLayout(spec *btf.Spec) (*fileReaderBTFLayout, error) {
	if spec == nil {
		return nil, FormatError("file reader requires reference kernel BTF")
	}
	var dynptrStruct *btf.Struct
	if err := spec.TypeByName("bpf_dynptr", &dynptrStruct); err != nil {
		return nil, WrapError("resolve struct bpf_dynptr in reference kernel BTF", err)
	}
	if dynptrStruct.Size != 16 {
		return nil, diag.WrapCode(diag.CodeTypeLayout, FormatError("reference kernel BTF struct bpf_dynptr has size %d, want 16", dynptrStruct.Size))
	}
	requiredRelocs := []coreRelocation{
		{Kind: coreFieldByteOffset, TargetType: binaryParametersProjection.Root, Accessor: "0:0"},
		{Kind: coreFieldByteOffset, TargetType: kernelFileProjection.Root, Accessor: "0:0"},
		{Kind: coreFieldByteOffset, TargetType: kernelFileProjection.Root, Accessor: "0:1"},
		{Kind: coreFieldByteOffset, TargetType: kernelInodeProjection.Root, Accessor: "0:0"},
		{Kind: coreFieldByteOffset, TargetType: kernelInodeProjection.Root, Accessor: "0:1"},
	}
	if err := validateKernelProjectionTypes(requiredRelocs, spec); err != nil {
		return nil, err
	}
	return &fileReaderBTFLayout{dynptrSize: dynptrStruct.Size}, nil
}

func (b *backend) emitSlotKfuncCall(slotOff int16, kfunc string) {
	b.emit(asm.Mov.Reg(asm.R1, asm.R10), asm.Add.Imm(asm.R1, int32(slotOff)), kfuncCall(kfunc))
}

func (b *backend) emitIterNumNew(slotOff int16) { b.emitSlotKfuncCall(slotOff, bpfIterNumNewKfunc) }

func (b *backend) emitIterNumNext(slotOff int16) { b.emitSlotKfuncCall(slotOff, bpfIterNumNextKfunc) }

func (b *backend) emitIterNumDestroy(slotOff int16) {
	b.emitSlotKfuncCall(slotOff, bpfIterNumDestroyKfunc)
}

// IterNumKfuncBTFTypes returns the extern BTF declarations for struct
// bpf_iter_num and the bpf_iter_num_{new,next,destroy} kfuncs.
func IterNumKfuncBTFTypes() []btf.Type {
	s32 := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	u32 := &btf.Int{Name: "__ARRAY_SIZE_TYPE__", Size: 4, Encoding: btf.Unsigned}
	u64 := &btf.Int{Name: "long long unsigned int", Size: 8, Encoding: btf.Unsigned}
	iterStruct := &btf.Struct{
		Name: bpfIterNumStructName,
		Size: 8,
		Members: []btf.Member{
			{Name: "__opaque", Type: &btf.Array{Index: u32, Type: u64, Nelems: 1}},
		},
	}
	iterPtr := &btf.Pointer{Target: iterStruct}
	return []btf.Type{
		iterStruct,
		&btf.Func{
			Name:    bpfIterNumNewKfunc,
			Linkage: btf.ExternFunc,
			Type: &btf.FuncProto{
				Return: s32,
				Params: []btf.FuncParam{
					{Name: "it", Type: iterPtr},
					{Name: "start", Type: s32},
					{Name: "end", Type: s32},
				},
			},
		},
		&btf.Func{
			Name:    bpfIterNumNextKfunc,
			Linkage: btf.ExternFunc,
			Type: &btf.FuncProto{
				Return: &btf.Pointer{Target: s32},
				Params: []btf.FuncParam{
					{Name: "it", Type: iterPtr},
				},
			},
		},
		&btf.Func{
			Name:    bpfIterNumDestroyKfunc,
			Linkage: btf.ExternFunc,
			Type: &btf.FuncProto{
				Return: &btf.Void{},
				Params: []btf.FuncParam{
					{Name: "it", Type: iterPtr},
				},
			},
		},
	}
}

// goMapCompilation describes ordinary Go maps independently from declared
// ruraq.HashMap resources. The first native representation is a per-invocation
// fixed table whose capacity comes from a proof over reachable MapUpdate
// sites and their statically bounded repetitions, never from make's optional
// capacity hint.
type goMapCompilation struct {
	persistent *persistentResourcePlan
	module     *ModuleIR

	instancesIR          map[*InstructionIR]*goMapInstance
	byOperationIR        map[*InstructionIR]*goMapInstance
	rangeSitesIR         map[*InstructionIR]*goMapInstance
	nilLookupsIR         map[*InstructionIR]bool
	nilCallsIR           map[*InstructionIR]string
	stackBytesIR         map[*FunctionIR]uint64
	directIndexUpdatesIR map[*InstructionIR]bool
}

type goMapInstance struct {
	function    *FunctionIR
	make        *InstructionIR
	mapType     *types.Map
	keyType     types.Type
	valueType   types.Type
	keyParts    []goMapKeyPart
	capacity    int
	keyOffset   int
	valueOffset int
	stride      int
	size        int
	alignment   int
	keySize     int
	valueSize   int
}

// buildGoMapCompilationIR discovers ordinary Go map identities in the sealed
// module and proves a finite upper bound on distinct insertions.
func goMapFunctionOf(instruction *InstructionIR) *FunctionIR {
	if instruction == nil || instruction.Block == nil {
		return nil
	}
	return instruction.Block.Function
}

func buildGoMapCompilationIR(module *ModuleIR, persistent *persistentResourcePlan, path string) (*goMapCompilation, error) {
	result := &goMapCompilation{
		persistent:           persistent,
		module:               module,
		instancesIR:          make(map[*InstructionIR]*goMapInstance),
		byOperationIR:        make(map[*InstructionIR]*goMapInstance),
		rangeSitesIR:         make(map[*InstructionIR]*goMapInstance),
		nilLookupsIR:         make(map[*InstructionIR]bool),
		nilCallsIR:           make(map[*InstructionIR]string),
		stackBytesIR:         make(map[*FunctionIR]uint64),
		directIndexUpdatesIR: make(map[*InstructionIR]bool),
	}
	if module == nil {
		return nil, FormatError("native Go map planning requires a compiler IR module")
	}
	blocksByFunction := make(map[*FunctionIR][]*BlockIR, len(module.Functions))
	for _, function := range module.Functions {
		if function == nil {
			continue
		}
		blocksByFunction[function] = function.Blocks
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpMakeMap {
					continue
				}
				if blockHasCycleIR(block, function.Blocks) {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map identity is created in a loop and may outlive the table storage")
				}
				mapType, ok := types.Unalias(instruction.Type).Underlying().(*types.Map)
				if !ok {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, "make expression does not have a map type")
				}
				if !supportedGoMapScalar(mapType.Elem()) {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, fmt.Sprintf("bounded native maps currently require boolean or integer values; got map[%s]%s", mapType.Key(), mapType.Elem()))
				}
				if !types.Comparable(mapType.Key()) {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, "native map key type is not comparable")
				}
				source := function.Source
				if source == nil || source.TypesSizes == nil {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, "native map key has no source type layout")
				}
				keyParts, supported := planGoMapKeyParts(mapType.Key(), source.TypesSizes)
				if !supported {
					return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, fmt.Sprintf("bounded native map keys require boolean or integer fields in a scalar, array, or struct key; got %s", mapType.Key()))
				}
				result.instancesIR[instruction] = &goMapInstance{
					function: function, make: instruction, mapType: mapType,
					keyType: mapType.Key(), valueType: mapType.Elem(), keyParts: keyParts,
				}
			}
		}
	}

	updates := make(map[*InstructionIR]int)
	updateSites := make(map[*InstructionIR][]*InstructionIR)
	for _, function := range module.Functions {
		blocks := blocksByFunction[function]
		for _, block := range blocks {
			for _, instruction := range block.Instructions {
				if instruction == nil || result.persistent != nil && persistentHandlesIR(result.persistent, instruction) {
					continue
				}
				switch instruction.Operation {
				case IROpMapUpdate:
					mapValue, keyValue := function.Value(instruction.Args[0]), function.Value(instruction.Args[1])
					if mapValue == nil || keyValue == nil {
						continue
					}
					if nativeResourceType(mapValue.Type, path) {
						continue
					}
					if mapValue.Def != nil && mapValue.Def.Operation == IROpUnOp && mapValue.Def.Token == token.MUL && len(mapValue.Def.Args) == 1 {
						if op := function.Value(mapValue.Def.Args[0]); op != nil && op.Kind == ValGlobal && op.Global != nil &&
							op.Global.Object != nil && isReadOnlyStringMapGlobalType(op.Global.Object.Type()) &&
							!rodataStringMapModifiedIR(module.Functions, op.Global) {
							continue
						}
					}
					if isNilGoMapValueIR(function, instruction.Args[0]) {
						return nil, goMapSemanticErrorIR(function, instruction.Position, rejectRuntime, "assignment to a nil Go map panics and cannot be represented without panic semantics")
					}
					instance := result.resolveIR(function, instruction.Args[0])
					if instance == nil {
						if goMapPhiMixesPackageAndLocalIdentityIR(function, instruction.Args[0], path, make(map[ValueID]bool)) {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map update combines distinct identities across phi values")
						}
						return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map update has no single local make(map) identity; map parameters, globals, and reassigned map identities are not yet supported")
					}
					repeats := 1
					if blockHasCycleIR(block, blocks) {
						source := function.Source
						var bounded bool
						if isFixedGoMapKeyIR(function, instruction.Args[1]) {
							repeats, bounded = 1, true
						} else if goMapUpdateUsesCurrentRangeKeyIR(instruction, instance, result, source) {
							repeats, bounded = 0, true
						} else {
							repeats, bounded = goMapStaticRepeatCountIR(function, block)
						}
						if !bounded {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map cardinality is unbounded because this insertion has no statically proven finite loop bound")
						}
					}
					updates[instance.make] += repeats
					updateSites[instance.make] = append(updateSites[instance.make], instruction)
					result.byOperationIR[instruction] = instance

				case IROpLookup:
					mapValue := function.Value(instruction.Args[0])
					if mapValue == nil {
						continue
					}
					if nativeResourceType(mapValue.Type, path) {
						continue
					}
					if mapValue.Def != nil && mapValue.Def.Operation == IROpUnOp && mapValue.Def.Token == token.MUL && len(mapValue.Def.Args) == 1 {
						if op := function.Value(mapValue.Def.Args[0]); op != nil && op.Kind == ValGlobal && op.Global != nil &&
							op.Global.Object != nil && isReadOnlyStringMapGlobalType(op.Global.Object.Type()) &&
							!rodataStringMapModifiedIR(module.Functions, op.Global) {
							continue
						}
					}
					if isNilGoMapValueIR(function, instruction.Args[0]) {
						mapType, ok := types.Unalias(mapValue.Type).Underlying().(*types.Map)
						if !ok || !supportedGoMapScalar(mapType.Elem()) {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectImplementation, "nil-map lookup currently supports boolean or integer element values")
						}
						result.nilLookupsIR[instruction] = true
						continue
					}
					instance := result.resolveIR(function, instruction.Args[0])
					if instance == nil {
						if goMapPhiMixesPackageAndLocalIdentityIR(function, instruction.Args[0], path, make(map[ValueID]bool)) {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map lookup combines distinct identities across phi values")
						}
						return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map lookup has no single local make(map) identity")
					}
					result.byOperationIR[instruction] = instance

				case IROpRange:
					mapValue := function.Value(instruction.Args[0])
					if mapValue == nil {
						continue
					}
					if _, isMap := types.Unalias(mapValue.Type).Underlying().(*types.Map); !isMap {
						continue
					}
					instance := result.resolveIR(function, instruction.Args[0])
					if instance == nil {
						if goMapPhiMixesPackageAndLocalIdentityIR(function, instruction.Args[0], path, make(map[ValueID]bool)) {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map range combines distinct identities across phi values")
						}
						return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, "map range has no single local make(map) identity")
					}
					result.byOperationIR[instruction] = instance
					result.rangeSitesIR[instruction] = instance

				case IROpNext:
					if len(instruction.Args) != 0 {
						iter := function.Value(instruction.Args[0])
						if iter != nil && iter.Def != nil && iter.Def.Operation == IROpRange && result.rangeSitesIR[iter.Def] != nil {
							result.byOperationIR[instruction] = result.rangeSitesIR[iter.Def]
						}
					}

				case IROpCall:
					if instruction.Call == nil || instruction.Call.Builtin == "" || len(instruction.Call.Args) == 0 {
						continue
					}
					first := function.Value(instruction.Call.Args[0])
					if first == nil {
						continue
					}
					if nativeResourceType(first.Type, path) {
						continue
					}
					if _, isMap := types.Unalias(first.Type).Underlying().(*types.Map); !isMap {
						continue
					}
					builtin := instruction.Call.Builtin
					if isNilGoMapValueIR(function, instruction.Call.Args[0]) {
						if builtin == "len" && len(instruction.Call.Args) == 1 || builtin == "delete" && len(instruction.Call.Args) == 2 || builtin == "clear" && len(instruction.Call.Args) == 1 {
							result.nilCallsIR[instruction] = builtin
						}
						continue
					}
					instance := result.resolveIR(function, instruction.Call.Args[0])
					if instance == nil {
						if goMapPhiMixesPackageAndLocalIdentityIR(function, instruction.Call.Args[0], path, make(map[ValueID]bool)) {
							return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, fmt.Sprintf("built-in %s combines distinct identities across phi values", builtin))
						}
						return nil, goMapSemanticErrorIR(function, instruction.Position, rejectProof, fmt.Sprintf("built-in %s has no single local make(map) identity", builtin))
					}
					switch builtin {
					case "len", "delete", "clear":
						result.byOperationIR[instruction] = instance
					}
				}
			}
		}
	}

	for makeMap, instance := range result.instancesIR {
		instance.capacity = updates[makeMap]
		source := instance.function.Source
		if source == nil || source.TypesSizes == nil {
			return nil, goMapSemanticErrorIR(instance.function, makeMap.Position, rejectImplementation, "native map has no source type layout")
		}
		if sites := updateSites[makeMap]; len(sites) == 1 && goMapDirectIndexUpdateIR(sites[0], source, instance.capacity) {
			result.directIndexUpdatesIR[sites[0]] = true
		}
		if err := layoutGoMap(instance, source.TypesSizes); err != nil {
			return nil, goMapSemanticErrorIR(instance.function, makeMap.Position, rejectImplementation, err.Error())
		}
		result.stackBytesIR[instance.function] += uint64(instance.size)
	}
	return result, nil
}

func goMapDirectIndexUpdateIR(update *InstructionIR, _ *SourcePackage, capacity int) bool {
	fn := goMapFunctionOf(update)
	if update == nil || fn == nil || update.Block == nil || len(update.Args) < 2 || capacity <= 0 {
		return false
	}
	keyID := update.Args[1]
	for range 4 {
		v := fn.Value(keyID)
		if v == nil || v.Def == nil || (v.Def.Operation != IROpConvert && v.Def.Operation != IROpChangeType) || len(v.Def.Args) != 1 {
			break
		}
		keyID = v.Def.Args[0]
	}
	for _, nl := range check.PlanFunctionLoopsIR(fn, nil) {
		if nl == nil || !nl.Proven || !nl.HasInduction || !nl.Ascending || !nl.HasConstStep || nl.Step != 1 {
			continue
		}
		if !nl.BodyBlocks[update.Block] || nl.IndexPhi == nil || nl.IndexPhi.ID != keyID {
			continue
		}
		start, ok := mir.ConstantInt64(fn, nl.Start)
		if !ok || start != 0 {
			continue
		}
		if nl.Plan.HasStaticMaximum && nl.Plan.MaximumIterations > 0 && nl.Plan.MaximumIterations <= capacity {
			return true
		}
	}
	return false
}

func isFixedGoMapKeyIR(function *FunctionIR, id ValueID) bool {
	value := function.Value(id)
	return value != nil && value.Kind == ValConst && value.Const != nil
}

func goMapUpdateUsesCurrentRangeKeyIR(update *InstructionIR, instance *goMapInstance, compilation *goMapCompilation, source *SourcePackage) bool {
	if update == nil || instance == nil || compilation == nil || source == nil || source.TypesInfo == nil || goMapFunctionOf(update) == nil {
		return false
	}
	syntax := goMapFunctionOf(update).Syntax
	var body *ast.BlockStmt
	switch syntax := syntax.(type) {
	case *ast.FuncDecl:
		body = syntax.Body
	case *ast.FuncLit:
		body = syntax.Body
	}
	if body == nil {
		return false
	}
	info := source.TypesInfo
	var updateMap, updateKey types.Object
	ast.Inspect(body, func(node ast.Node) bool {
		assignment, ok := node.(*ast.AssignStmt)
		if !ok || update.Position < assignment.Pos() || update.Position > assignment.End() {
			return true
		}
		for _, left := range assignment.Lhs {
			index, ok := left.(*ast.IndexExpr)
			if !ok || update.Position < index.Pos() || update.Position > index.End() {
				continue
			}
			mapName, mapOK := index.X.(*ast.Ident)
			keyName, keyOK := index.Index.(*ast.Ident)
			if mapOK && keyOK {
				updateMap, updateKey = info.Uses[mapName], info.Uses[keyName]
				return false
			}
		}
		return true
	})
	if updateMap == nil || updateKey == nil {
		return false
	}
	proved := false
	ast.Inspect(body, func(node ast.Node) bool {
		rangeStmt, ok := node.(*ast.RangeStmt)
		if !ok || update.Position < rangeStmt.Pos() || update.Position > rangeStmt.End() {
			return true
		}
		rangeMap, mapOK := rangeStmt.X.(*ast.Ident)
		rangeKey, keyOK := rangeStmt.Key.(*ast.Ident)
		if !mapOK || !keyOK || info.Uses[rangeMap] != updateMap {
			return true
		}
		rangeKeyObject := info.Defs[rangeKey]
		if rangeKeyObject == nil {
			rangeKeyObject = info.Uses[rangeKey]
		}
		if rangeKeyObject != updateKey {
			return true
		}
		for rangeValue, rangeInstance := range compilation.rangeSitesIR {
			if goMapFunctionOf(rangeValue) == goMapFunctionOf(update) && rangeValue.Position >= rangeStmt.Pos() &&
				rangeValue.Position <= rangeStmt.End() && rangeInstance == instance {
				proved = true
				return false
			}
		}
		return true
	})
	return proved
}

func supportedGoMapScalar(typ types.Type) bool {
	return isInteger(typ) || isBool(typ)
}

func isNilGoMapValueIR(function *FunctionIR, id ValueID) bool {
	return isNilGoMapValueIRMemo(function, id, make(map[ValueID]bool), make(map[ValueID]bool))
}

func isNilGoMapValueIRMemo(function *FunctionIR, id ValueID, visiting, memo map[ValueID]bool) bool {
	if function == nil || id == NoValue {
		return false
	}
	if res, ok := memo[id]; ok {
		return res
	}
	if visiting[id] {
		return false
	}
	visiting[id] = true
	res := evalNilGoMapValueIR(function, id, visiting, memo)
	delete(visiting, id)
	memo[id] = res
	return res
}

func evalNilGoMapValueIR(function *FunctionIR, id ValueID, visiting, memo map[ValueID]bool) bool {
	value := function.Value(id)
	if value == nil {
		return false
	}
	if value.Kind == ValConst {
		return value.IsNil()
	}
	instruction := value.Def
	if instruction == nil {
		return false
	}
	switch instruction.Operation {
	case IROpChangeType, IROpConvert:
		return len(instruction.Args) == 1 && isNilGoMapValueIRMemo(function, instruction.Args[0], visiting, memo)
	case IROpPhi:
		if len(instruction.Args) == 0 {
			return false
		}
		for _, edge := range instruction.Args {
			if !isNilGoMapValueIRMemo(function, edge, visiting, memo) {
				return false
			}
		}
		return true
	case IROpUnOp:
		if instruction.Token != token.MUL || len(instruction.Args) != 1 {
			return false
		}
		allocation := function.Value(instruction.Args[0])
		if allocation == nil || allocation.Def == nil || allocation.Def.Operation != IROpAlloc {
			return false
		}
		for _, block := range function.Blocks {
			for _, candidate := range block.Instructions {
				if candidate.Operation != IROpStore || len(candidate.Args) != 2 || candidate.Args[0] != allocation.ID {
					continue
				}
				if !isNilGoMapValueIRMemo(function, candidate.Args[1], visiting, memo) {
					return false
				}
			}
		}
		return true
	default:
		return false
	}
}

func layoutGoMap(instance *goMapInstance, sizes types.Sizes) error {
	if instance == nil || sizes == nil {
		return FormatError("native map has no source type layout")
	}
	keySize, valueSize := sizes.Sizeof(instance.keyType), sizes.Sizeof(instance.valueType)
	keyAlign, valueAlign := sizes.Alignof(instance.keyType), sizes.Alignof(instance.valueType)
	if keySize <= 0 || valueSize <= 0 || keyAlign <= 0 || valueAlign <= 0 || keyAlign > 8 || valueAlign > 8 {
		return FormatError("native map key or value has an unsupported size or alignment")
	}
	instance.keySize = int(keySize)
	instance.valueSize = int(valueSize)
	instance.alignment = max(1, max(int(keyAlign), int(valueAlign)))
	instance.keyOffset = alignTo(1, int(keyAlign))
	instance.valueOffset = alignTo(instance.keyOffset+instance.keySize, int(valueAlign))
	instance.stride = alignTo(instance.valueOffset+instance.valueSize, instance.alignment)
	if instance.capacity != 0 && instance.stride > maxStackBytes/instance.capacity {
		return FormatError("native map table exceeds the %d-byte stack budget", maxStackBytes)
	}
	instance.size = max(1, instance.capacity*instance.stride)
	return nil
}

func (compilation *goMapCompilation) resolveIR(function *FunctionIR, id ValueID) *goMapInstance {
	makeMap := resolveGoMapMakeIR(function, id, make(map[ValueID]bool))
	if makeMap == nil {
		return nil
	}
	return compilation.instancesIR[makeMap]
}

func resolveGoMapMakeIR(function *FunctionIR, id ValueID, seen map[ValueID]bool) *InstructionIR {
	if seen == nil {
		seen = make(map[ValueID]bool)
	}
	return resolveGoMapMakeMemoIR(function, id, seen, make(map[ValueID]*InstructionIR))
}

func resolveGoMapMakeMemoIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool, memo map[ValueID]*InstructionIR) *InstructionIR {
	if function == nil || id == NoValue {
		return nil
	}
	if res, ok := memo[id]; ok {
		return res
	}
	if visiting[id] {
		return nil
	}
	visiting[id] = true
	res := evalResolveGoMapMakeIR(function, id, visiting, memo)
	delete(visiting, id)
	memo[id] = res
	return res
}

func evalResolveGoMapMakeIR(function *FunctionIR, id ValueID, visiting map[ValueID]bool, memo map[ValueID]*InstructionIR) *InstructionIR {
	value := function.Value(id)
	if value == nil || value.Def == nil {
		return nil
	}
	instruction := value.Def
	switch instruction.Operation {
	case IROpMakeMap:
		return instruction
	case IROpPhi:
		var identity *InstructionIR
		for _, edge := range instruction.Args {
			candidate := resolveGoMapMakeMemoIR(function, edge, visiting, memo)
			if candidate == nil || identity != nil && identity != candidate {
				return nil
			}
			identity = candidate
		}
		return identity
	case IROpChangeType, IROpConvert:
		if len(instruction.Args) == 1 {
			return resolveGoMapMakeMemoIR(function, instruction.Args[0], visiting, memo)
		}
	case IROpUnOp:
		if instruction.Token != token.MUL || len(instruction.Args) != 1 {
			return nil
		}
		allocation := function.Value(instruction.Args[0])
		if allocation == nil || allocation.Def == nil || allocation.Def.Operation != IROpAlloc {
			return nil
		}
		var identity *InstructionIR
		for _, block := range function.Blocks {
			for _, candidate := range block.Instructions {
				if candidate.Operation != IROpStore || len(candidate.Args) != 2 || candidate.Args[0] != allocation.ID {
					continue
				}
				makeCandidate := resolveGoMapMakeMemoIR(function, candidate.Args[1], visiting, memo)
				if makeCandidate == nil || identity != nil && identity != makeCandidate {
					return nil
				}
				identity = makeCandidate
			}
		}
		return identity
	}
	return nil
}

// goMapPhiMixesPackageAndLocalIdentityIR distinguishes a package map selected
// alongside an invocation-local make(map) from other unsupported map values.
// The ordinary resolver intentionally returns nil for both sides of that
// choice; this check preserves that resolver's behavior while improving the
// rejection at the operation site.
func goMapPhiMixesPackageAndLocalIdentityIR(function *FunctionIR, id ValueID, path string, seen map[ValueID]bool) bool {
	if seen == nil {
		seen = make(map[ValueID]bool)
	}
	return goMapPhiMixesPackageAndLocalIdentityMemoIR(function, id, path, seen, make(map[ValueID]bool))
}

func goMapPhiMixesPackageAndLocalIdentityMemoIR(function *FunctionIR, id ValueID, path string, visiting, memo map[ValueID]bool) bool {
	if function == nil || id == NoValue {
		return false
	}
	if res, ok := memo[id]; ok {
		return res
	}
	if visiting[id] {
		return false
	}
	visiting[id] = true
	res := evalGoMapPhiMixesPackageAndLocalIdentityIR(function, id, path, visiting, memo)
	delete(visiting, id)
	memo[id] = res
	return res
}

func evalGoMapPhiMixesPackageAndLocalIdentityIR(function *FunctionIR, id ValueID, path string, visiting, memo map[ValueID]bool) bool {
	value := function.Value(id)
	if value == nil || value.Def == nil {
		return false
	}
	if value.Def.Operation == IROpPhi {
		local, packageMap := false, false
		for _, incoming := range value.Def.Args {
			if resolveGoMapMakeIR(function, incoming, make(map[ValueID]bool)) != nil {
				local = true
				continue
			}
			global := resourceGlobalFromValueIR(function, incoming, make(map[ValueID]bool))
			if global != nil && nativeResourceType(global.Type, path) {
				packageMap = true
				continue
			}
			if goMapPhiMixesPackageAndLocalIdentityMemoIR(function, incoming, path, visiting, memo) {
				return true
			}
		}
		return local && packageMap
	}
	if len(value.Def.Args) == 1 {
		return goMapPhiMixesPackageAndLocalIdentityMemoIR(function, value.Def.Args[0], path, visiting, memo)
	}
	return false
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

func goMapStaticRepeatCountIR(function *FunctionIR, block *BlockIR) (int, bool) {
	if function == nil || block == nil {
		return 0, false
	}
	repeatCount := 1
	foundLoop := false
	for _, nl := range check.PlanFunctionLoopsIR(function, nil) {
		if nl == nil || !nl.BodyBlocks[block] {
			continue
		}
		foundLoop = true
		if !nl.Proven || !nl.Plan.HasStaticMaximum {
			return 0, false
		}
		iterations := nl.Plan.MaximumIterations
		if iterations != 0 && repeatCount > math.MaxInt/iterations {
			return 0, false
		}
		repeatCount *= iterations
	}
	return repeatCount, foundLoop
}

func basicBlockReachableIR(start, target *BlockIR, blocks []*BlockIR) bool {
	allowed := make(map[*BlockIR]bool, len(blocks))
	for _, block := range blocks {
		allowed[block] = true
	}
	seen := map[*BlockIR]bool{start: true}
	worklist := []*BlockIR{start}
	for len(worklist) != 0 {
		block := worklist[0]
		worklist = worklist[1:]
		if block == target {
			return true
		}
		for _, successor := range block.Successors {
			if allowed[successor] && !seen[successor] {
				seen[successor] = true
				worklist = append(worklist, successor)
			}
		}
	}
	return false
}

func goMapSemanticErrorIR(function *FunctionIR, position token.Pos, reason rejectionReason, message string) error {
	if function != nil && function.Source != nil && function.Source.Fset != nil {
		return semanticError(function.Source.Fset, position, reason, message)
	}
	return FormatError("ruraq: %v: %s", reason, message)
}

func (compilation *goMapCompilation) instanceForIR(instruction *InstructionIR) (*goMapInstance, bool) {
	if compilation == nil || instruction == nil {
		return nil, false
	}
	// A make(map) instruction is the identity-bearing definition of its local
	// table. Operation entries are recorded for lookups, updates, and ranges,
	// but the make instruction itself lives in instancesIR. Semantic validation
	// asks for that definition when checking that the finite table plan exists.
	if instance, ok := compilation.instancesIR[instruction]; ok {
		return instance, true
	}
	if instance, ok := compilation.byOperationIR[instruction]; ok {
		return instance, true
	}
	// Range and Next instructions can appear in a different block order from
	// their source-level relationship. Resolve Next from the completed range
	// plan instead of relying on a one-pass byOperationIR insertion.
	if instruction.Operation == IROpNext && len(instruction.Args) != 0 {
		function := goMapFunctionOf(instruction)
		if function != nil {
			iterator := function.Value(instruction.Args[0])
			if iterator != nil && iterator.Def != nil && iterator.Def.Operation == IROpRange {
				instance, ok := compilation.rangeSitesIR[iterator.Def]
				return instance, ok
			}
		}
	}
	return nil, false
}

func (compilation *goMapCompilation) supportsCallIR(call *InstructionIR) bool {
	if compilation == nil || call == nil {
		return false
	}
	if _, ok := compilation.instanceForIR(call); ok {
		return true
	}
	_, ok := compilation.nilCallsIR[call]
	return ok
}

// goMapKeyPart identifies one comparable scalar leaf in a Go map key. Struct
// and array padding is deliberately absent: Go equality compares fields, not
// the bytes that happen to lie between them.
type goMapKeyPart struct {
	offset int
	size   int
	typ    types.Type
}

func planGoMapKeyParts(typ types.Type, sizes types.Sizes) ([]goMapKeyPart, bool) {
	if typ == nil || sizes == nil || sizes.Sizeof(typ) <= 0 || sizes.Sizeof(typ) > maxStackBytes {
		return nil, false
	}
	var parts []goMapKeyPart
	if !appendGoMapKeyParts(&parts, typ, 0, sizes) || len(parts) == 0 {
		return nil, false
	}
	return parts, true
}

func appendGoMapKeyParts(parts *[]goMapKeyPart, typ types.Type, base int, sizes types.Sizes) bool {
	if typ == nil || base < 0 || base > math.MaxInt16 {
		return false
	}
	switch underlying := types.Unalias(typ).Underlying().(type) {
	case *types.Basic:
		if !isBool(typ) && !isInteger(typ) && !isFloat(typ) {
			return false
		}
		size := int(sizes.Sizeof(typ))
		if size != 1 && size != 2 && size != 4 && size != 8 {
			return false
		}
		if isFloat(typ) && size != scalarWidth(typ)/8 {
			return false
		}
		*parts = append(*parts, goMapKeyPart{offset: base, size: size, typ: typ})
		return true
	case *types.Struct:
		fields := structFields(underlying)
		offsets := sizes.Offsetsof(fields)
		for index := 0; index < underlying.NumFields(); index++ {
			field := underlying.Field(index)
			if field.Name() == "_" || offsets[index] < 0 || offsets[index] > math.MaxInt16 {
				return false
			}
			if !appendGoMapKeyParts(parts, field.Type(), base+int(offsets[index]), sizes) {
				return false
			}
		}
		return true
	case *types.Array:
		elementSize := sizes.Sizeof(underlying.Elem())
		if elementSize <= 0 || underlying.Len() < 0 || underlying.Len() > int64(maxStackBytes) || underlying.Len() != 0 && elementSize > int64(maxStackBytes)/underlying.Len() {
			return false
		}
		for index := int64(0); index < underlying.Len(); index++ {
			offset := int64(base) + index*elementSize
			if offset > math.MaxInt16 || !appendGoMapKeyParts(parts, underlying.Elem(), int(offset), sizes) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

type goMapScratch struct {
	key   int16
	value int16
}

func (b *backend) allocateGoMapScratchIR(instruction *InstructionIR) (goMapScratch, error) {
	scratch := goMapScratch{}
	keyScratchSize := 8
	if instance, ok := b.goMaps.instanceForIR(instruction); ok && isAggregateType(instance.keyType) {
		keyScratchSize = max(keyScratchSize, instance.keySize)
	}
	var err error
	if instruction == nil {
		return goMapScratch{}, FormatError("native map operation is missing its IR instruction")
	}
	switch instruction.Operation {
	case IROpMakeMap:
		// A make(map) instruction owns the table storage but performs no
		// key/value operation, so its finite plan needs no scratch slots.
	case IROpMapUpdate:
		scratch.key, err = b.allocate(keyScratchSize)
		if err != nil {
			return goMapScratch{}, err
		}
		scratch.value, err = b.allocate(8)
	case IROpLookup:
		scratch.key, err = b.allocate(8)
	case IROpCall:
		if instruction.Call == nil || instruction.Call.Builtin == "" {
			return goMapScratch{}, FormatError("native map call has no built-in identity")
		}
		if instruction.Call.Builtin == "delete" {
			scratch.key, err = b.allocate(keyScratchSize)
		}
		// clear and len need no per-operation scratch values.
	default:
		return goMapScratch{}, FormatError("native map operation %v has no scratch layout", instruction.Operation)
	}
	if err != nil {
		return goMapScratch{}, err
	}
	return scratch, nil
}

func (b *backend) lowerGoMapMakeIR(makeMap *InstructionIR, storage localStorage) error {
	if _, ok := b.goMaps.instancesIR[makeMap]; !ok || storage.size == 0 {
		return FormatError("native map has no planned stack table")
	}
	// A make inside a repeated block is rejected by planning. Clear the whole
	// table here so each dynamic execution begins with Go's empty-map state.
	b.zeroMemory(storage.offset, storage.size)
	return nil
}

func (b *backend) lowerGoMapRangeIR(rangeValue *InstructionIR, offset int16) error {
	if _, planned := b.goMaps.instanceForIR(rangeValue); !planned {
		return FormatError("Go map range has no finite table plan")
	}
	b.emit(asm.StoreImm(asm.R10, offset, 0, asm.Word))
	return nil
}

func goMapNextExtracts(next *InstructionIR) [3]*InstructionIR {
	var extracts [3]*InstructionIR
	if next == nil || goMapFunctionOf(next) == nil || next.ID == NoValue {
		return extracts
	}
	value := goMapFunctionOf(next).Value(next.ID)
	if value == nil {
		return extracts
	}
	for _, user := range value.Users {
		if user.Operation == IROpExtract && user.FieldIdx >= 0 && user.FieldIdx < len(extracts) {
			extracts[user.FieldIdx] = user
		}
	}
	return extracts
}

func (b *backend) lowerGoMapNextIR(next *InstructionIR, state, scratch int16, needsScratch bool) error {
	instance, ok := b.goMaps.instanceForIR(next)
	if !ok {
		return FormatError("Go map iterator has no finite table plan")
	}
	if next == nil || goMapFunctionOf(next) == nil || len(next.Args) != 1 {
		return FormatError("Go map iterator does not originate from a range expression")
	}
	rangeValue := goMapFunctionOf(next).Value(next.Args[0])
	if rangeValue == nil || rangeValue.Def == nil || rangeValue.Def.Operation != IROpRange {
		return FormatError("Go map iterator does not originate from a range expression")
	}
	extracts := goMapNextExtracts(next)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	for _, extract := range extracts {
		if extract != nil {
			if isAggregateType(extract.Type) {
				storage, ok := b.aggregatesIR[extract.ID]
				if !ok || storage.size == 0 {
					return FormatError("native map range aggregate result has no stack storage")
				}
				b.zeroMemory(storage.offset, storage.size)
				continue
			}
			if err := b.storeIR(extract.ID, asm.R0); err != nil {
				return err
			}
		}
	}
	done := b.newLabel("go_map_range_next_done")
	for index := 0; index < instance.capacity; index++ {
		nextSlot := b.newLabel(fmt.Sprintf("go_map_range_next_%d", index))
		emptySlot := b.newLabel(fmt.Sprintf("go_map_range_empty_%d", index))
		b.emit(asm.LoadMem(asm.R2, asm.R10, state, asm.Word), asm.JNE.Imm(asm.R2, int32(index), nextSlot))
		if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R3, asm.R1, 0, asm.Byte), asm.JEq.Imm(asm.R3, 0, emptySlot))
		b.emit(asm.StoreImm(asm.R10, state, int64(index+1), asm.Word))
		if extracts[0] != nil {
			b.emit(asm.Mov.Imm(asm.R0, 1))
			if err := b.storeIR(extracts[0].ID, asm.R0); err != nil {
				return err
			}
		}
		if extracts[1] != nil {
			if isAggregateType(extracts[1].Type) {
				if needsScratch {
					b.emit(asm.StoreMem(asm.R10, scratch, asm.R1, asm.DWord))
				}
				if err := b.loadIR(extracts[1].ID, asm.R2); err != nil {
					return err
				}
				b.emit(asm.Mov.Reg(asm.R0, asm.R1), asm.Add.Imm(asm.R0, int32(instance.keyOffset)))
				if err := b.copyMemory(instance.keyType, asm.R0, asm.R2); err != nil {
					return err
				}
			} else {
				b.emit(asm.LoadMem(asm.R0, asm.R1, int16(instance.keyOffset), asmSize(instance.keySize)))
				b.normalize(asm.R0, instance.keyType)
				if err := b.storeIR(extracts[1].ID, asm.R0); err != nil {
					return err
				}
			}
		}
		if extracts[2] != nil {
			if needsScratch {
				b.emit(asm.LoadMem(asm.R1, asm.R10, scratch, asm.DWord))
			}
			b.emit(asm.LoadMem(asm.R0, asm.R1, int16(instance.valueOffset), asmSize(instance.valueSize)))
			b.normalize(asm.R0, instance.valueType)
			if err := b.storeIR(extracts[2].ID, asm.R0); err != nil {
				return err
			}
		}
		b.emit(asm.Ja.Label(done))
		b.mark(emptySlot)
		b.emit(asm.StoreImm(asm.R10, state, int64(index+1), asm.Word))
		b.mark(nextSlot)
	}
	b.emit(asm.StoreImm(asm.R10, state, int64(instance.capacity), asm.Word))
	b.mark(done)
	return nil
}

func (b *backend) lowerGoMapUpdateIR(update *InstructionIR, scratch goMapScratch) error {
	instance, ok := b.goMaps.instanceForIR(update)
	if !ok || update == nil || len(update.Args) != 3 {
		return FormatError("native map update has no finite table or scratch plan")
	}
	if err := b.storeGoMapKeyScratchIR(goMapFunctionOf(update), update.Args[1], instance, scratch.key); err != nil {
		return err
	}
	if err := b.loadIR(update.Args[2], asm.R0); err != nil {
		return err
	}
	b.normalize(asm.R0, instance.valueType)
	b.emit(asm.StoreMem(asm.R10, scratch.value, asm.R0, asm.DWord))
	if b.goMaps.directIndexUpdatesIR[update] {
		return b.lowerGoMapDirectIndexUpdate(instance, scratch)
	}

	done := b.newLabel("go_map_update_done")
	for index := 0; index < instance.capacity; index++ {
		next := b.newLabel(fmt.Sprintf("go_map_update_search_%d", index))
		if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R2, asm.R1, 0, asm.Byte), asm.JEq.Imm(asm.R2, 0, next))
		if err := b.branchOnGoMapKeyMismatch(instance, asm.R1, scratch.key, next); err != nil {
			return err
		}
		if err := b.storeGoMapValue(scratch, instance, asm.R1); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
		b.mark(next)
	}
	for index := 0; index < instance.capacity; index++ {
		next := b.newLabel(fmt.Sprintf("go_map_update_empty_%d", index))
		if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R2, asm.R1, 0, asm.Byte), asm.JNE.Imm(asm.R2, 0, next))
		if err := b.emitStoreNewGoMapEntry(instance, scratch, done); err != nil {
			return err
		}
		b.mark(next)
	}
	b.mark(done)
	return nil
}

func (b *backend) emitStoreNewGoMapEntry(instance *goMapInstance, scratch goMapScratch, done string) error {
	if err := b.storeGoMapKeyEntry(instance, scratch.key, asm.R1); err != nil {
		return err
	}
	if err := b.storeGoMapValue(scratch, instance, asm.R1); err != nil {
		return err
	}
	b.emit(asm.StoreImm(asm.R1, 0, 1, asm.Byte), asm.Ja.Label(done))
	return nil
}

func (b *backend) lowerGoMapDirectIndexUpdate(instance *goMapInstance, scratch goMapScratch) error {
	if instance == nil || instance.capacity <= 0 || instance.capacity > math.MaxInt32 {
		return FormatError("native map direct-index plan has an invalid capacity")
	}
	done := b.newLabel("go_map_direct_update_done")
	b.emit(asm.LoadMem(asm.R2, asm.R10, scratch.key, asm.DWord))
	for index := 0; index < instance.capacity; index++ {
		next := b.newLabel(fmt.Sprintf("go_map_direct_update_%d", index))
		b.emit(asm.JNE.Imm(asm.R2, int32(index), next))
		if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
			return err
		}
		if err := b.emitStoreNewGoMapEntry(instance, scratch, done); err != nil {
			return err
		}
		b.mark(next)
	}
	b.mark(done)
	return nil
}

func (b *backend) storeGoMapValue(scratch goMapScratch, instance *goMapInstance, entry asm.Register) error {
	if instance.valueOffset < 0 || instance.valueOffset > math.MaxInt16 {
		return FormatError("native map value offset exceeds the BPF memory addressing range")
	}
	b.emit(
		asm.LoadMem(asm.R3, asm.R10, scratch.value, asm.DWord),
		asm.StoreMem(entry, int16(instance.valueOffset), asm.R3, asmSize(instance.valueSize)),
	)
	return nil
}

func (b *backend) storeGoMapKeyScratchIR(function *FunctionIR, id ValueID, instance *goMapInstance, scratch int16) error {
	if instance == nil || len(instance.keyParts) == 0 {
		return FormatError("native map key has no scalar field plan")
	}
	if !isAggregateType(instance.keyType) {
		if err := b.loadIR(id, asm.R0); err != nil {
			return err
		}
		b.normalize(asm.R0, instance.keyType)
		b.emit(asm.StoreMem(asm.R10, scratch, asm.R0, asm.DWord))
		return nil
	}
	if err := b.loadIR(id, asm.R0); err != nil {
		return err
	}
	for _, part := range instance.keyParts {
		_, scratchOffset, ok := goMapKeyOffsets(instance, scratch, part)
		if !ok || part.offset < 0 || part.offset > math.MaxInt16 {
			return FormatError("native map key field exceeds the stack addressing range")
		}
		width := asmSize(part.size)
		b.emit(
			asm.LoadMem(asm.R3, asm.R0, int16(part.offset), width),
			asm.StoreMem(asm.R10, scratchOffset, asm.R3, width),
		)
	}
	return nil
}

func (b *backend) storeGoMapKeyEntry(instance *goMapInstance, scratch int16, entry asm.Register) error {
	if instance == nil || len(instance.keyParts) == 0 {
		return FormatError("native map key has no scalar field plan")
	}
	for _, part := range instance.keyParts {
		entryOffset, scratchOffset, ok := goMapKeyOffsets(instance, scratch, part)
		if !ok {
			return FormatError("native map key field exceeds the BPF memory addressing range")
		}
		width := asmSize(part.size)
		b.emit(
			asm.LoadMem(asm.R3, asm.R10, scratchOffset, width),
			asm.StoreMem(entry, entryOffset, asm.R3, width),
		)
	}
	return nil
}

func (b *backend) branchOnGoMapKeyMismatch(instance *goMapInstance, entry asm.Register, scratch int16, mismatch string) error {
	if instance == nil || len(instance.keyParts) == 0 {
		return FormatError("native map key has no scalar field plan")
	}
	for _, part := range instance.keyParts {
		entryOffset, scratchOffset, ok := goMapKeyOffsets(instance, scratch, part)
		if !ok {
			return FormatError("native map key field exceeds the BPF memory addressing range")
		}
		width := asmSize(part.size)
		b.emit(
			asm.LoadMem(asm.R3, entry, entryOffset, width),
			asm.LoadMem(asm.R4, asm.R10, scratchOffset, width),
		)
		if isFloat(part.typ) {
			if err := b.branchOnGoMapFloatKeyMismatch(asm.R3, asm.R4, scalarWidth(part.typ), mismatch); err != nil {
				return err
			}
			continue
		}
		b.emit(asm.JNE.Reg(asm.R3, asm.R4, mismatch))
	}
	return nil
}

func (b *backend) branchOnGoMapFloatKeyMismatch(left, right asm.Register, width int, mismatch string) error {
	var exponentMask, fractionMask, absoluteMask uint64
	switch width {
	case 32:
		exponentMask = 0x7f800000
		fractionMask = 0x007fffff
		absoluteMask = 0x7fffffff
	case 64:
		exponentMask = 0x7ff0000000000000
		fractionMask = 0x000fffffffffffff
		absoluteMask = 0x7fffffffffffffff
	default:
		return FormatError("native map float key has unsupported width %d", width)
	}

	leftNotNaN := b.newLabel("go_map_float_left_not_nan")
	rightNotNaN := b.newLabel("go_map_float_right_not_nan")
	compareBits := b.newLabel("go_map_float_compare_bits")
	equal := b.newLabel("go_map_float_equal")
	b.loadFloatMask(asm.R0, exponentMask, width)
	b.emit(
		asm.Mov.Reg(asm.R5, left),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Reg(asm.R5, asm.R0, leftNotNaN),
	)
	b.loadFloatMask(asm.R0, fractionMask, width)
	b.emit(
		asm.Mov.Reg(asm.R5, left),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Imm(asm.R5, 0, mismatch),
	)
	b.mark(leftNotNaN)
	b.loadFloatMask(asm.R0, exponentMask, width)
	b.emit(
		asm.Mov.Reg(asm.R5, right),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Reg(asm.R5, asm.R0, rightNotNaN),
	)
	b.loadFloatMask(asm.R0, fractionMask, width)
	b.emit(
		asm.Mov.Reg(asm.R5, right),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Imm(asm.R5, 0, mismatch),
	)
	b.mark(rightNotNaN)

	// Go considers the two zero encodings equal. Other non-NaN floating
	// values compare equal exactly when their bit patterns match.
	b.loadFloatMask(asm.R0, absoluteMask, width)
	b.emit(
		asm.Mov.Reg(asm.R5, left),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Imm(asm.R5, 0, compareBits),
		asm.Mov.Reg(asm.R5, right),
		asm.And.Reg(asm.R5, asm.R0),
		asm.JNE.Imm(asm.R5, 0, compareBits),
		asm.Ja.Label(equal),
	)
	b.mark(compareBits)
	b.emit(asm.JNE.Reg(left, right, mismatch))
	b.mark(equal)
	return nil
}

func goMapKeyOffsets(instance *goMapInstance, scratch int16, part goMapKeyPart) (entry, scratchOffset int16, ok bool) {
	entryValue := instance.keyOffset + part.offset
	scratchValue := int(scratch) + part.offset
	if entryValue < 0 || entryValue > math.MaxInt16 || scratchValue < math.MinInt16 || scratchValue > math.MaxInt16 || part.size <= 0 {
		return 0, 0, false
	}
	return int16(entryValue), int16(scratchValue), true
}

func goMapLookupResults(lookup *InstructionIR) (valueResult, okResult ValueID) {
	if lookup == nil {
		return NoValue, NoValue
	}
	valueResult = lookup.ID
	if !lookup.CommaOk || goMapFunctionOf(lookup) == nil || lookup.ID == NoValue {
		return valueResult, NoValue
	}
	value := goMapFunctionOf(lookup).Value(lookup.ID)
	if value == nil {
		return valueResult, NoValue
	}
	for _, referrer := range value.Users {
		if referrer.Operation != IROpExtract {
			continue
		}
		switch referrer.FieldIdx {
		case 0:
			valueResult = referrer.ID
		case 1:
			okResult = referrer.ID
		}
	}
	return valueResult, okResult
}

func (b *backend) zeroGoMapLookupResults(valueResult, okResult ValueID) error {
	b.emit(asm.Mov.Imm(asm.R0, 0))
	if valueResult != NoValue {
		if err := b.storeIR(valueResult, asm.R0); err != nil {
			return err
		}
	}
	if okResult != NoValue {
		return b.storeIR(okResult, asm.R0)
	}
	return nil
}

func (b *backend) scanGoMapEntries(id ValueID, instance *goMapInstance, scratchKey int16, prefix string, onMatch func() error) error {
	done := goMapValueLabelIR(b, id, prefix+"_done")
	for index := 0; index < instance.capacity; index++ {
		next := goMapValueLabelIR(b, id, fmt.Sprintf("%s_next_%d", prefix, index))
		if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R2, asm.R1, 0, asm.Byte), asm.JEq.Imm(asm.R2, 0, next))
		if err := b.branchOnGoMapKeyMismatch(instance, asm.R1, scratchKey, next); err != nil {
			return err
		}
		if err := onMatch(); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
		b.mark(next)
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerGoMapLookupIR(lookup *InstructionIR, scratch goMapScratch) error {
	valueResult, okResult := goMapLookupResults(lookup)
	if b.goMaps.nilLookupsIR[lookup] {
		return b.zeroGoMapLookupResults(valueResult, okResult)
	}
	instance, ok := b.goMaps.instanceForIR(lookup)
	if !ok || lookup == nil || len(lookup.Args) != 2 {
		return FormatError("native map lookup has no finite table or scratch plan")
	}
	if err := b.storeGoMapKeyScratchIR(goMapFunctionOf(lookup), lookup.Args[1], instance, scratch.key); err != nil {
		return err
	}
	if err := b.zeroGoMapLookupResults(valueResult, okResult); err != nil {
		return err
	}
	return b.scanGoMapEntries(lookup.ID, instance, scratch.key, "go_map_lookup", func() error {
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(instance.valueOffset), asmSize(instance.valueSize)))
		b.normalize(asm.R0, instance.valueType)
		if valueResult != NoValue {
			if err := b.storeIR(valueResult, asm.R0); err != nil {
				return err
			}
		}
		if okResult != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 1))
			return b.storeIR(okResult, asm.R0)
		}
		return nil
	})
}

func (b *backend) lowerGoMapCallIR(call *InstructionIR, builtin string, scratch goMapScratch) error {
	if nilBuiltin, ok := b.goMaps.nilCallsIR[call]; ok {
		if nilBuiltin != builtin {
			return FormatError("nil-map plan for built-in %s does not match lowering %s", nilBuiltin, builtin)
		}
		switch builtin {
		case "len":
			b.emit(asm.Mov.Imm(asm.R0, 0))
			return b.storeIR(call.ID, asm.R0)
		case "clear", "delete":
			return nil
		default:
			return FormatError("built-in %s has no nil-map lowering", builtin)
		}
	}
	instance, ok := b.goMaps.instanceForIR(call)
	if !ok || call == nil || call.Call == nil {
		return FormatError("built-in %s has no finite native map plan", builtin)
	}
	args := call.Call.Args
	if len(args) == 0 {
		return FormatError("built-in %s has no map operand", builtin)
	}
	switch builtin {
	case "clear":
		for index := 0; index < instance.capacity; index++ {
			if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
				return err
			}
			b.emit(asm.StoreImm(asm.R1, 0, 0, asm.Byte))
		}
		return nil
	case "delete":
		if len(args) != 2 {
			return FormatError("built-in delete has an invalid argument count")
		}
		if err := b.storeGoMapKeyScratchIR(goMapFunctionOf(call), args[1], instance, scratch.key); err != nil {
			return err
		}
		return b.scanGoMapEntries(call.ID, instance, scratch.key, "go_map_delete", func() error {
			b.emit(asm.StoreImm(asm.R1, 0, 0, asm.Byte))
			return nil
		})
	case "len":
		b.emit(asm.Mov.Imm(asm.R0, 0))
		for index := 0; index < instance.capacity; index++ {
			next := goMapValueLabelIR(b, call.ID, fmt.Sprintf("go_map_len_next_%d", index))
			if err := b.loadGoMapEntryBase(instance, index, asm.R1); err != nil {
				return err
			}
			b.emit(asm.LoadMem(asm.R2, asm.R1, 0, asm.Byte), asm.JEq.Imm(asm.R2, 0, next), asm.Add.Imm(asm.R0, 1))
			b.mark(next)
		}
		return b.storeIR(call.ID, asm.R0)
	default:
		return FormatError("built-in %s has no native map lowering", builtin)
	}
}

func (b *backend) loadGoMapEntryBase(instance *goMapInstance, index int, register asm.Register) error {
	storage, ok := b.goMapStorageForIR(instance)
	if !ok {
		return FormatError("native map has no stack table for its planned identity")
	}
	offset := int(storage.offset) + index*instance.stride
	b.emit(asm.Mov.Reg(register, asm.R10))
	if offset != 0 {
		b.emit(asm.Add.Imm(register, int32(offset)))
	}
	return nil
}

type goMapLowerer struct {
	compilation *goMapCompilation
}

func (l *goMapLowerer) reservedRegs(_ *FunctionIR) []asm.Register { return nil }

func (l *goMapLowerer) reserveStack(_ *backend) error { return nil }

func (l *goMapLowerer) lower(b *backend, _ *BlockIR, inst *InstructionIR) (bool, error) {
	if l.compilation != nil && persistentHandlesIR(l.compilation.persistent, inst) {
		return true, b.lowerResourceInstructionIR(inst)
	}
	return false, nil
}

func (b *backend) goMapStorageForIR(instance *goMapInstance) (localStorage, bool) {
	if b == nil || instance == nil || instance.make == nil {
		return localStorage{}, false
	}
	storage, ok := b.goMapStorageIR[instance.make]
	return storage, ok
}

func goMapValueLabelIR(b *backend, value ValueID, suffix string) string {
	return fmt.Sprintf("%s_irv%d_%s", b.functionSym, value, suffix)
}

type mapCallScratch struct {
	key   int16
	value int16
}

func (b *backend) mapScratchSizes() (int, int) {
	var keySize, valueSize int
	for _, block := range b.irFunction.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpCall || instruction.Call == nil {
				continue
			}
			op, ok := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), b.packagePath)
			if !ok || (!op.NeedsKeyScratch && !op.NeedsValueScratch) {
				continue
			}
			resource, ok := b.mapResourceForInstructionIR(instruction)
			if !ok {
				continue
			}
			if op.NeedsKeyScratch && resource.KeySize > keySize {
				keySize = resource.KeySize
			}
			if op.NeedsValueScratch {
				valueSize = max(valueSize, resource.ValueSize, resource.EventSize)
			}
		}
	}
	return keySize, valueSize
}

func (b *backend) mapResourceForInstructionIR(call *InstructionIR) (mapResource, bool) {
	if b.goMaps == nil || b.goMaps.persistent == nil {
		return mapResource{}, false
	}
	if call == nil {
		return mapResource{}, false
	}
	global := persistentGlobalForInstructionIR(b.goMaps.persistent, call)
	if global == nil {
		return mapResource{}, false
	}
	resource, ok := b.mapResources[global.Name]
	return resource, ok
}

// lowerMapCallIR lowers map method calls from the canonical MIR operands.
func (b *backend) lowerMapCallIR(call *InstructionIR, scratch mapCallScratch) error {
	if call == nil || call.Call == nil {
		return FormatError("map method call has no MIR call data")
	}
	callee := mapOperationFunctionIR(call.Call)
	op, ok := resolveMapOperationIR(callee, b.packagePath)
	if !ok {
		name := "<unknown>"
		if callee != nil {
			name = callee.Name
		}
		return FormatError("map method %q is not supported", name)
	}
	resource, ok := b.mapResourceForCallIR(call)
	if !ok {
		return FormatError("map declaration was not discovered")
	}
	if op.Op == mapOpAllocPages || op.Op == mapOpFreePages {
		return b.lowerArenaCall(call, resource)
	}
	if resource.Kind == ebpf.LPMTrie {
		return b.lowerLPMIR(call, resource, op, scratch)
	}
	args := call.Call.Args
	signature := call.Call.Signature()
	if signature == nil {
		return FormatError("map method call has no signature")
	}
	if resource.HasKptr && (op.Op == mapOpUpdate || op.Op == mapOpDelete) {
		return FormatError("map %s cannot modify Kptr fields; use Kptr.Swap to transfer ownership", callee.Name)
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	switch op.Op {
	case mapOpRedirect:
		if !b.entry || b.contract.Kind != ebpf.XDP {
			return FormatError("Redirect requires an XDP entry contract")
		}
		if len(args) != 3 || signature.Results().Len() != 1 ||
			!isRURAQType(call.Type, b.packagePath, "Verdict") || !types.Identical(call.Type, b.irValue(args[2]).Type) {
			return FormatError("Redirect requires (uint32, Verdict) -> Verdict signature")
		}
		if !validMapRedirectFallbackIR(b.irFunction, args[2]) {
			return FormatError("Redirect fallback must be one of Aborted, Drop, Pass, or Tx")
		}
		if err := b.emitXDPRedirectMap(resource, args[1], args[2]); err != nil {
			return err
		}
		b.abiVerdictValues[call.ID] = true
		return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
	case mapOpPush, mapOpPop, mapOpPeek:
		return b.lowerQueueStackOpIR(call, resource, op, scratch)
	case mapOpBloomInsert, mapOpBloomContains:
		return b.lowerBloomOpIR(call, resource, op, scratch)
	case mapOpPerfOutput:
		return b.lowerPerfEventOutputIR(call, resource, scratch)
	case mapOpStackCapture:
		return b.lowerStackCaptureIR(call, resource)
	case mapOpSockRedirectSKB, mapOpSockRedirectMsg:
		return b.lowerSockRedirectIR(call, resource, op, scratch)
	case mapOpTaskStorageLookup, mapOpTaskStorageLoadOrStore, mapOpTaskStorageDelete:
		return b.lowerTaskStorageOpIR(call, resource, op, scratch)
	case mapOpLookup, mapOpUpdate, mapOpDelete:
		return b.lowerSimpleMapCallIR(call, resource, op, scratch)
	default:
		return FormatError("map method %q is not supported", callee.Name)
	}
}

// materializeMapCallOperandIR materializes one explicit map-call argument
// directly from its MIR ValueID. The index includes the receiver, matching
// CallCommonIR.Args and the existing map operation contracts.
func (b *backend) materializeMapCallOperandIR(call *InstructionIR, index int, targetType types.Type, dstOffset int16) error {
	if call == nil || call.Call == nil || index < 0 || index >= len(call.Call.Args) {
		return FormatError("map method call has an invalid MIR operand")
	}
	return b.materializeMapOperandIR(call.Call.Args[index], targetType, dstOffset)
}

func (b *backend) materializePointerMapValueIR(value ValueID, elemType types.Type, elemSize int, dstOffset int16) error {
	b.zeroMemory(dstOffset, elemSize)
	if err := b.loadIR(value, asm.R1); err != nil {
		return err
	}
	if isScalar(elemType) {
		size := asmSize(elemSize)
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, size), asm.StoreMem(asm.R10, dstOffset, asm.R0, size))
		return nil
	}
	return b.copyCanonicalFields(elemType, asm.R1, 0, dstOffset)
}

func (b *backend) mapResourceForCallIR(call *InstructionIR) (mapResource, bool) {
	resource, ok := b.mapResourceForInstructionIR(call)
	if !ok || b.goMaps == nil || b.goMaps.persistent == nil {
		return resource, ok
	}
	if b.goMaps.persistent.InnerIR[call] != nil && resource.InnerMap != nil {
		return *resource.InnerMap, true
	}
	return resource, true
}

func mapCallArgumentsIR(call *InstructionIR, count int) (*types.Signature, []ValueID, error) {
	if call == nil || call.Call == nil {
		return nil, nil, FormatError("map method call has no MIR call data")
	}
	signature := call.Call.Signature()
	if signature == nil || len(call.Call.Args) != count {
		return nil, nil, FormatError("map method call has an invalid argument signature")
	}
	return signature, call.Call.Args, nil
}

func (b *backend) mapCallUsesEntryContextIR(call *InstructionIR, argument int, context string) bool {
	if b == nil || b.irFunction == nil || call == nil || call.Call == nil || argument < 0 || argument >= len(call.Call.Args) || len(b.irFunction.Params) == 0 {
		return false
	}
	value := b.irFunction.Value(call.Call.Args[argument])
	value = unwrapEmbeddedContextArgIR(b.irFunction, value, b.packagePath)
	return value != nil && value.ID == b.irFunction.Params[0] && isContextType(value.Type, b.packagePath, context)
}

func (b *backend) emitMapStackHelper(mapName string, stackOff int16, helper asm.BuiltinFunc, zeroFlags bool) error {
	argCount := 2
	if zeroFlags {
		argCount = 3
	}
	registers, err := currentBPF.Helper.Arguments(argCount)
	if err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(mapName), asm.Mov.Reg(registers[1], asm.R10), asm.Add.Imm(registers[1], int32(stackOff)))
	if zeroFlags {
		b.emit(asm.Mov.Imm(registers[2], 0))
	}
	b.emit(kernelHelperInstruction(helper))
	return nil
}

func (b *backend) emitXDPRedirectMap(r mapResource, key, fallback ValueID) error {
	registers, err := currentBPF.Helper.Arguments(3)
	if err != nil {
		return err
	}
	if err := b.loadIR(key, registers[1]); err != nil {
		return err
	}
	b.normalize(registers[1], types.Typ[types.Uint32])
	fallbackVal := b.irValue(fallback)
	if err := b.loadIR(fallback, registers[2]); err != nil {
		return err
	}
	b.emitVerdictABITranslation(registers[2], fallbackVal)
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(r.Name), kernelHelperInstruction(asm.FnRedirectMap))
	b.normalize(currentBPF.Helper.ResultRegister, types.Typ[types.Uint32])
	return nil
}

func (b *backend) emitSockRedirectHelper(r mapResource, key, ingress ValueID, helper asm.BuiltinFunc, scratchKey int16) error {
	registers, err := currentBPF.Helper.Arguments(4)
	if err != nil {
		return err
	}
	if r.Kind == ebpf.SockHash {
		if err := b.materializeMapOperandIR(key, r.KeyType, scratchKey); err != nil {
			return err
		}
		b.emit(asm.Mov.Reg(registers[2], asm.R10), asm.Add.Imm(registers[2], int32(scratchKey)))
	} else {
		if err := b.loadIR(key, registers[2]); err != nil {
			return err
		}
		b.normalize(registers[2], types.Typ[types.Uint32])
	}
	if err := b.loadIR(ingress, registers[3]); err != nil {
		return err
	}
	b.normalize(registers[3], types.Typ[types.Bool])
	b.emit(
		asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord),
		asm.LoadMapPtr(registers[1], 0).WithReference(r.Name),
		kernelHelperInstruction(helper),
	)
	return nil
}

func (b *backend) lowerSimpleMapCallIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	want := 2
	if op.Op == mapOpUpdate {
		want = 3
	}
	signature, _, err := mapCallArgumentsIR(call, want)
	if err != nil || signature.Results().Len() != 1 {
		return FormatError("map operation has an invalid result signature")
	}
	if op.Op == mapOpLookup {
		result, ok := types.Unalias(call.Type).Underlying().(*types.Pointer)
		if !ok || (resource.Kind != ebpf.ArrayOfMaps && resource.Kind != ebpf.HashOfMaps &&
			!types.Identical(types.Unalias(result.Elem()), types.Unalias(resource.ValueType))) {
			return FormatError("map Lookup has an invalid result type")
		}
	} else if !isBool(call.Type) {
		return FormatError("map %s has an invalid result type", mapOperationFunctionIR(call.Call).Name)
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if err := b.materializeMapCallOperandIR(call, 1, resource.KeyType, scratch.key); err != nil {
		return err
	}
	if op.Op == mapOpUpdate {
		if err := b.materializeMapCallOperandIR(call, 2, resource.ValueType, scratch.value); err != nil {
			return err
		}
		registers, err := currentBPF.Helper.Arguments(4)
		if err != nil {
			return err
		}
		b.emit(
			asm.LoadMapPtr(registers[0], 0).WithReference(resource.Name),
			asm.Mov.Reg(registers[1], asm.R10), asm.Add.Imm(registers[1], int32(scratch.key)),
			asm.Mov.Reg(registers[2], asm.R10), asm.Add.Imm(registers[2], int32(scratch.value)),
			asm.Mov.Imm(registers[3], 0), kernelHelperInstruction(asm.FnMapUpdateElem),
		)
		b.emitHelperSuccess(call, "update")
		return nil
	}
	switch op.Op {
	case mapOpLookup:
		if err := b.emitMapStackHelper(resource.Name, scratch.key, asm.FnMapLookupElem, false); err != nil {
			return err
		}
		return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
	case mapOpDelete:
		if err := b.emitMapStackHelper(resource.Name, scratch.key, asm.FnMapDeleteElem, false); err != nil {
			return err
		}
		b.emitHelperSuccess(call, "delete")
		return nil
	default:
		return FormatError("map operation is not supported")
	}
}

func (b *backend) lowerQueueStackOpIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	if op.Op == mapOpPush {
		signature, _, err := mapCallArgumentsIR(call, 2)
		if err != nil || signature.Results().Len() != 1 || !isErrorType(call.Type) {
			return FormatError("map %s has an invalid signature", op.Kind.Name)
		}
		if err := b.validateCallStorage(currentBPF.Helper); err != nil {
			return err
		}
		if err := b.materializeMapCallOperandIR(call, 1, resource.ValueType, scratch.value); err != nil {
			return err
		}
		if err := b.emitMapStackHelper(resource.Name, scratch.value, asm.FnMapPushElem, true); err != nil {
			return err
		}
		return b.storeHelperErrorIR(call)
	}
	signature, _, err := mapCallArgumentsIR(call, 1)
	if err != nil || signature.Results().Len() != 2 || !types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Unalias(resource.ValueType)) || !isBool(signature.Results().At(1).Type()) {
		return FormatError("map %s has an invalid signature", op.Kind.Name)
	}
	valueOffset, okOffset, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("map Pop/Peek value slot was not allocated")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.zeroMemory(valueOffset, resource.ValueSize)
	if err := b.emitMapStackHelper(resource.Name, valueOffset, op.Helper, false); err != nil {
		return err
	}
	failLabel, doneLabel := b.valueLabelIR(call.ID, "pop_fail"), b.valueLabelIR(call.ID, "pop_done")
	b.emit(asm.JNE.Imm(currentBPF.Helper.ResultRegister, 0, failLabel), asm.StoreImm(asm.R10, okOffset, 1, asm.DWord), asm.Ja.Label(doneLabel))
	b.mark(failLabel)
	b.emit(asm.StoreImm(asm.R10, okOffset, 0, asm.DWord))
	b.zeroMemory(valueOffset, resource.ValueSize)
	b.mark(doneLabel)
	return nil
}

func (b *backend) lowerBloomOpIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	signature, _, err := mapCallArgumentsIR(call, 2)
	if err != nil || signature.Results().Len() != 1 || (op.Op == mapOpBloomInsert && !isErrorType(call.Type)) || (op.Op == mapOpBloomContains && !isBool(call.Type)) {
		return FormatError("BloomFilter.%s has an invalid signature", mapOperationFunctionIR(call.Call).Name)
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if err := b.materializeMapCallOperandIR(call, 1, resource.ValueType, scratch.value); err != nil {
		return err
	}
	if op.Op == mapOpBloomInsert {
		if err := b.emitMapStackHelper(resource.Name, scratch.value, asm.FnMapPushElem, true); err != nil {
			return err
		}
		return b.storeHelperErrorIR(call)
	}
	if err := b.emitMapStackHelper(resource.Name, scratch.value, asm.FnMapPeekElem, false); err != nil {
		return err
	}
	b.emitHelperSuccess(call, "bloom_contains")
	return nil
}

func (b *backend) lowerPerfEventOutputIR(call *InstructionIR, resource mapResource, scratch mapCallScratch) error {
	signature, args, err := mapCallArgumentsIR(call, 3)
	if err != nil || signature.Results().Len() != 1 || !isErrorType(call.Type) || !b.entry || b.contract.Kind != ebpf.TracePoint || !b.mapCallUsesEntryContextIR(call, 1, "Tracepoint") {
		return FormatError("PerfEventArray.Output requires the entry Tracepoint and matching event storage")
	}
	event := b.irValue(args[2])
	if event == nil || !types.Identical(event.Type, resource.EventType) {
		return FormatError("PerfEventArray.Output requires matching event storage")
	}
	if err := b.materializeMapCallOperandIR(call, 2, resource.EventType, scratch.value); err != nil {
		return err
	}
	if err := b.emitPerfEventOutputCall(resource, scratch.value); err != nil {
		return err
	}
	return b.storeHelperErrorIR(call)
}

func (b *backend) lowerStackCaptureIR(call *InstructionIR, resource mapResource) error {
	signature, _, err := mapCallArgumentsIR(call, 2)
	if err != nil || signature.Results().Len() != 2 || !types.Identical(signature.Results().At(0).Type(), types.Typ[types.Uint32]) || !isErrorType(signature.Results().At(1).Type()) || !b.entry || b.contract.Kind != ebpf.TracePoint || !b.mapCallUsesEntryContextIR(call, 1, "Tracepoint") {
		return FormatError("StackTrace.Capture requires the entry Tracepoint")
	}
	idOffset, errorOffset, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("StackTrace.Capture result slots were not allocated")
	}
	registers, err := currentBPF.Helper.Arguments(3)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.Name), asm.Mov.Imm(registers[2], 0), kernelHelperInstruction(asm.FnGetStackid))
	b.normalize(currentBPF.Helper.ResultRegister, types.Typ[types.Int32])
	fail, done := b.valueLabelIR(call.ID, "stack_fail"), b.valueLabelIR(call.ID, "stack_done")
	b.emit(asm.JSLT.Imm(asm.R0, 0, fail), asm.StoreMem(asm.R10, idOffset, asm.R0, asm.Word), asm.StoreImm(asm.R10, errorOffset, 0, asm.DWord), asm.Ja.Label(done))
	b.mark(fail)
	b.emitErrnoFromSignedR0(asm.R1, "stack_errno")
	b.emit(asm.StoreImm(asm.R10, idOffset, 0, asm.Word), asm.StoreMem(asm.R10, errorOffset, asm.R1, asm.DWord))
	b.mark(done)
	return nil
}

func (b *backend) lowerSockRedirectIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	signature, args, err := mapCallArgumentsIR(call, 4)
	if err != nil || signature.Results().Len() != 1 || !isRURAQType(call.Type, b.packagePath, "SKAction") {
		return FormatError("socket map Redirect has an invalid signature")
	}
	context, programType := "SKSKB", ebpf.SkSKB
	if op.Op == mapOpSockRedirectMsg {
		context, programType = "SocketMessage", ebpf.SkMsg
	}
	if !b.entry || b.contract.Kind != programType || (programType == ebpf.SkSKB && b.contract.AttachType != ebpf.AttachSkSKBStreamVerdict) || !b.mapCallUsesEntryContextIR(call, 1, context) {
		return FormatError("socket map Redirect requires its matching entry context")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if err := b.emitSockRedirectHelper(resource, args[2], args[3], op.Helper, scratch.key); err != nil {
		return err
	}
	b.normalize(currentBPF.Helper.ResultRegister, types.Typ[types.Int32])
	return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
}

func (b *backend) lowerTaskStorageOpIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	if resource.Kind != ebpf.TaskStorage {
		return FormatError("task storage operation requires a TaskStorage declaration")
	}
	if op.Op == mapOpTaskStorageLookup || op.Op == mapOpTaskStorageDelete {
		_, args, err := mapCallArgumentsIR(call, 2)
		if err != nil {
			return err
		}
		registers, err := currentBPF.Helper.Arguments(2)
		if err != nil {
			return err
		}
		if err := b.validateCallStorage(currentBPF.Helper); err != nil {
			return err
		}
		if err := b.loadIR(args[1], registers[1]); err != nil {
			return err
		}
		b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.Name))
		if op.Op == mapOpTaskStorageDelete {
			b.emit(kernelHelperInstruction(asm.FnTaskStorageDelete))
			b.emitHelperSuccess(call, "task_storage_delete")
			return nil
		}
		b.emit(asm.Mov.Imm(asm.R3, 0), asm.Mov.Imm(asm.R4, 0), kernelHelperInstruction(asm.FnTaskStorageGet))
		return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
	}
	if op.Op != mapOpTaskStorageLoadOrStore {
		return FormatError("unsupported TaskStorage operation")
	}
	_, args, err := mapCallArgumentsIR(call, 3)
	if err != nil {
		return err
	}
	if err := b.materializeMapCallOperandIR(call, 2, resource.ValueType, scratch.value); err != nil {
		return err
	}
	registers, err := currentBPF.Helper.Arguments(4)
	if err != nil {
		return err
	}
	if err := b.loadIR(args[1], registers[1]); err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(resource.Name), asm.Mov.Reg(registers[2], asm.R10), asm.Add.Imm(registers[2], int32(scratch.value)), asm.Mov.Imm(registers[3], 1), kernelHelperInstruction(asm.FnTaskStorageGet))
	return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
}

func (b *backend) lowerLPMIR(call *InstructionIR, resource mapResource, op mapOperationContract, scratch mapCallScratch) error {
	if call == nil || call.Call == nil || len(call.Call.Args) < 2 {
		return FormatError("LPMTrie operation has an invalid call")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	switch op.Op {
	case mapOpUpdate:
		if len(call.Call.Args) != 3 || call.Call.Signature() == nil || call.Call.Signature().Results().Len() != 1 || !isErrorType(call.Type) {
			return FormatError("LPMTrie.Update has an invalid signature")
		}
		if err := b.materializeMapCallOperandIR(call, 2, resource.ValueType, scratch.value); err != nil {
			return err
		}
	case mapOpDelete:
		if len(call.Call.Args) != 2 || call.Call.Signature() == nil || call.Call.Signature().Results().Len() != 1 || !isErrorType(call.Type) {
			return FormatError("LPMTrie.Delete has an invalid signature")
		}
	default:
		if call.Call.Signature() == nil || call.Call.Signature().Results().Len() != 2 || !isBool(call.Call.Signature().Results().At(1).Type()) {
			return FormatError("LPMTrie lookup has an invalid signature")
		}
	}
	invalid, done := b.valueLabelIR(call.ID, "lpm_invalid"), b.valueLabelIR(call.ID, "lpm_done")
	if err := b.emitLPMKeyAndCall(call.ID, call.Call.Args[1], resource, scratch, op.Op == mapOpUpdate, op.Helper, invalid); err != nil {
		return err
	}
	if op.Op == mapOpUpdate || op.Op == mapOpDelete {
		b.emit(asm.Ja.Label(done))
		b.mark(invalid)
		b.emit(asm.Mov.Imm(asm.R0, -int32(linuxErrnoEINVAL)))
		b.mark(done)
		return b.storeHelperErrorIR(call)
	}
	valueOffset, okOffset, tupleOK := b.tupleSlotsForIR(call)
	if !tupleOK {
		return FormatError("LPMTrie lookup result slots were not allocated")
	}
	b.emit(asm.JEq.Imm(asm.R0, 0, invalid), asm.Mov.Reg(asm.R1, asm.R0))
	if err := b.copyCanonicalFields(resource.ValueType, asm.R1, 0, valueOffset); err != nil {
		return err
	}
	b.emit(asm.StoreImm(asm.R10, okOffset, 1, asm.DWord), asm.Ja.Label(done))
	b.mark(invalid)
	b.zeroMemory(valueOffset, resource.ValueSize)
	b.emit(asm.StoreImm(asm.R10, okOffset, 0, asm.DWord))
	b.mark(done)
	return nil
}

func (b *backend) lowerProgramArrayInvocationIR(call *InstructionIR, global *GlobalIR, index ValueID, signature *types.Signature) error {
	if call == nil || call.Call == nil || global == nil || signature == nil || b.irFunction == nil ||
		len(call.Call.Args) != 1 || signature.Params().Len() != 1 || signature.Results().Len() > 1 ||
		!b.entry || b.contract.EntryABI != nil || len(b.irFunction.Params) == 0 ||
		call.Call.Args[0] != b.irFunction.Params[0] {
		return FormatError("ProgramArray call requires the matching original entry context")
	}
	argument := b.irFunction.Value(call.Call.Args[0])
	indexValue := b.irFunction.Value(index)
	if argument == nil || indexValue == nil ||
		!types.Identical(types.Unalias(argument.Type), types.Unalias(signature.Params().At(0).Type())) ||
		!isContextType(signature.Params().At(0).Type(), b.packagePath, b.contract.Context) {
		return FormatError("ProgramArray call requires the matching original entry context")
	}
	if b.contract.Observes {
		if signature.Results().Len() != 0 {
			return FormatError("ProgramArray observation targets must not return a value")
		}
	} else if signature.Results().Len() != 1 || !b.contract.AcceptsResult(signature.Results().At(0).Type(), b.packagePath) {
		return FormatError("ProgramArray target return type does not match the entry contract")
	}
	resource, ok := b.mapResources[global.Name]
	if !ok || resource.Kind != ebpf.ProgramArray {
		return FormatError("ProgramArray call does not refer to a package-level ProgramArray")
	}
	if !isInteger(indexValue.Type) {
		return FormatError("ProgramArray index must have integer type")
	}
	if scalarWidth(indexValue.Type) > 32 || isSigned(indexValue.Type) {
		bounds := integerRange{}
		if b.analysis != nil {
			bounds = b.analysis.RangeBeforeIR(call, index)
		}
		if !bounds.IsNonNeg() || !bounds.IsUint64() {
			return FormatError("ProgramArray index must be proven within uint32 range")
		}
		if maxIdx, ok := bounds.MaxUint64(); !ok || maxIdx > uint64(^uint32(0)) {
			return FormatError("ProgramArray index must be proven within uint32 range")
		}
	}
	registers, err := currentBPF.Helper.Arguments(3)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord), asm.LoadMapPtr(registers[1], 0).WithReference(resource.Name))
	if err := b.loadIR(index, registers[2]); err != nil {
		return err
	}
	b.normalize(registers[2], indexValue.Type)
	b.emit(kernelHelperInstruction(asm.FnTailCall))
	if signature.Results().Len() == 1 {
		fallback := int32(0)
		if b.contract.Kind == ebpf.XDP {
			fallback = 2
		}
		b.emit(asm.Mov.Imm(asm.R0, fallback))
		b.normalize(asm.R0, signature.Results().At(0).Type())
		return b.storeIR(call.ID, asm.R0)
	}
	return nil
}

// validateLPMKeyLayout verifies that keyType is a struct with a host-order
// uint32 prefix length at offset 0 followed by a contiguous [4]byte (IPv4) or
// [16]byte (IPv6) address at offset 4 with no padding.
func (b *backend) lowerResourceInstructionIR(instruction *InstructionIR) error {
	p := b.goMaps.persistent
	if p == nil || instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return FormatError("persistent BPF resource instruction has no MIR plan")
	}
	if p.OmittedIR[instruction] {
		return nil
	}
	irGlobal := persistentGlobalForInstructionIR(p, instruction)
	if irGlobal == nil {
		return FormatError("persistent BPF resource instruction %d has no planned global", instruction.Operation)
	}
	r, ok := b.mapResources[irGlobal.Name]
	if !ok {
		return FormatError("missing BPF resource declaration %q", irGlobal.Name)
	}
	if r.Kind == ebpf.ProgramArray {
		switch instruction.Operation {
		case IROpIndex, IROpIndexAddr:
			// ProgramArray indices are verifier-side function targets, not
			// runtime map values. A normal lookup is invalid for this map type.
			return nil
		case IROpUnOp:
			if instruction.Token == token.MUL {
				if _, _, element := programArrayElementIR(instruction.Block.Function, instruction.ID, p.PackagePath); element {
					return nil
				}
			}
		}
	}
	if r.Kind == ebpf.TaskStorage || r.Kind == ebpf.CgroupStorage {
		return b.lowerTaskStorageResourceInstructionIR(instruction, r)
	}
	if pushPlan, isPush := p.StackPushes[instruction]; isPush {
		return b.lowerNativeStackPushIR(instruction, r, pushPlan)
	}
	if popPeekPlan, isPopPeek := p.StackPopPeeks[instruction]; isPopPeek {
		return b.lowerNativeStackPopPeekIfIR(instruction, r, popPeekPlan)
	}
	if ifInst, isElemLoad := p.StackElemLoads[instruction]; isElemLoad {
		return b.lowerNativeStackElemLoadIR(instruction, r, ifInst)
	}
	if redirPlan, isRedir := p.RedirectFusions[instruction]; isRedir {
		return b.lowerFusedRedirectIR(instruction, r, redirPlan)
	}
	if r.Kind == ebpf.LPMTrie && (instruction.Operation == IROpLookup || instruction.Operation == IROpMapUpdate ||
		(instruction.Operation == IROpCall && instruction.Call != nil && instruction.Call.Builtin == "delete")) {
		return b.lowerNativeLPMResourceIR(instruction, r)
	}
	if r.Kind == ebpf.BloomFilter && (instruction.Operation == IROpLookup || instruction.Operation == IROpMapUpdate) {
		return b.lowerNativeBloomResourceIR(instruction, r)
	}
	if r.Kind == ebpf.PerfEventArray && (instruction.Operation == IROpSend || instruction.Operation == IROpSelect) {
		return b.lowerNativePerfSendIR(instruction, r)
	}
	// A package-level map global is represented in MIR as a pointer load. It
	// has no BPF runtime representation, including when the map is an outer
	// map-of-maps. Handle it before dispatching actual outer lookups below.
	if instruction.Operation == IROpUnOp && instruction.Token == token.MUL && len(instruction.Args) != 0 {
		address := instruction.Block.Function.Value(instruction.Args[0])
		if address != nil && address.Kind == ValGlobal && isMapDescriptorIR(address.Global, p.PackagePath) {
			return nil
		}
	}
	innerIR := p.InnerIR[instruction]
	if r.InnerMap != nil && innerIR != nil && instruction.Operation == IROpUnOp && instruction.Token == token.MUL {
		if instruction.ID != NoValue {
			offset, exists := b.tuplePtrSlotsIR[innerIR]
			if !exists {
				return FormatError("inner map handle has no outer lookup storage")
			}
			b.emit(asm.LoadMem(asm.R0, asm.R10, offset, asm.DWord))
			return b.storeValueIR(instruction.ID, asm.R0)
		}
	}
	if r.InnerMap != nil {
		if innerIR == nil {
			switch instruction.Operation {
			case IROpCall, IROpLookup, IROpIndexAddr:
				return b.lowerOuterLookupIR(instruction, r)
			default:
				return FormatError("unsupported outer map-of-maps lookup")
			}
		}
		r = *r.InnerMap
	}
	fn := instruction.Block.Function
	var key, value, result, present ValueID
	var remove, indexAddress bool
	switch instruction.Operation {
	case IROpSelect:
		if instruction.Select == nil || len(instruction.Select.States) != 1 || instruction.Select.Blocking {
			return FormatError("ring buffer requires a single send case with default")
		}
		if instruction.Select.States[0].Dir != types.SendOnly && r.Kind != ebpf.Queue {
			return FormatError("cannot receive from a BPF ring buffer")
		}
		if r.Kind == ebpf.Queue {
			return b.lowerQueueSelect(instruction, r)
		}
		return b.lowerRingSend(instruction, r)
	case IROpLookup:
		if len(instruction.Args) < 2 {
			return FormatError("map lookup has incomplete MIR operands")
		}
		key = instruction.Args[1]
		if instruction.CommaOk {
			result, present = resourceExtractsIR(fn, instruction)
		} else {
			result = instruction.ID
		}
	case IROpMapUpdate:
		if len(instruction.Args) < 3 {
			return FormatError("map update has incomplete MIR operands")
		}
		key, value = instruction.Args[1], instruction.Args[2]
	case IROpCall:
		if instruction.Call == nil {
			return FormatError("persistent map call has no MIR call data")
		}
		if operation, ok := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), p.PackagePath); ok &&
			operation.Op == mapOpUpdate && (r.Kind == ebpf.Array || r.Kind == ebpf.PerCPUArray) {
			return b.lowerSimpleMapCallIR(instruction, r, operation, b.resourceScratch)
		}
		if _, ok := resolveMapOperationIR(mapOperationFunctionIR(instruction.Call), p.PackagePath); ok {
			return b.lowerMapCallIR(instruction, b.resourceScratch)
		}
		if operation, ok := check.SyncAtomicOperationObject(check.AtomicCallObject(instruction.Call)); ok && operation == atomicAdd {
			return b.lowerArrayAddIR(instruction, r)
		}
		if instruction.Call.Builtin == "len" && len(instruction.Call.Args) == 1 {
			switch r.Kind {
			case ebpf.Hash, ebpf.LRUHash, ebpf.PerCPUHash, ebpf.LRUCPUHash:
				if b.target == nil || !b.target.HasMapElemCount {
					return diag.WrapCode(diag.CodeCapability, FormatError("len(%s) is unsupported on this target (requires bpf_map_sum_elem_count)", r.Name))
				}
				if err := b.validateCallStorage(currentBPF.Helper); err != nil {
					return err
				}
				b.emit(
					asm.LoadMapPtr(asm.R1, 0).WithReference(r.Name),
					kfuncCall("bpf_map_sum_elem_count"),
				)
				return b.storeIR(instruction.ID, asm.R0)
			default:
				b.emit(asm.LoadImm(asm.R0, int64(r.MaxEntries), asm.DWord))
				return b.storeIR(instruction.ID, asm.R0)
			}
		}
		if instruction.Call.Builtin == "delete" && len(instruction.Call.Args) == 2 {
			key, remove = instruction.Call.Args[1], true
		} else {
			return FormatError("unsupported persistent map call")
		}
	case IROpUnOp:
		if instruction.Token != token.MUL || len(instruction.Args) == 0 {
			return FormatError("unsupported persistent map dereference")
		}
		address := fn.Value(instruction.Args[0])
		if address != nil && address.Kind == ValGlobal && isMapDescriptorIR(address.Global, p.PackagePath) {
			// A method call on an addressable package-level map can produce a
			// receiver dereference in MIR. The map is a compile-time resource
			// identity, so the receiver load itself has no BPF instruction.
			return nil
		}
		if address == nil || address.Def == nil || address.Def.Operation != IROpIndexAddr || len(address.Def.Args) < 2 {
			return FormatError("map value dereference has no index address")
		}
		key, result = address.Def.Args[1], instruction.ID
	case IROpIndexAddr:
		if len(instruction.Args) < 2 {
			return FormatError("map index address has incomplete MIR operands")
		}
		key, result, indexAddress = instruction.Args[1], instruction.ID, true
	case IROpStore:
		if len(instruction.Args) < 2 {
			return FormatError("map store has incomplete MIR operands")
		}
		address := fn.Value(instruction.Args[0])
		if address == nil || address.Def == nil || address.Def.Operation != IROpIndexAddr || len(address.Def.Args) < 2 {
			return FormatError("map store has no index address")
		}
		key, value = address.Def.Args[1], instruction.Args[1]
	default:
		return FormatError("unsupported BPF resource operation %d", instruction.Operation)
	}
	if r.HasKptr && !indexAddress {
		return FormatError("Kptr map values cannot be copied")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	s := b.resourceScratch
	if err := b.materializeMapOperandIR(key, r.KeyType, s.key); err != nil {
		return err
	}
	args := func() {
		if innerIR == nil {
			b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(r.Name))
		} else {
			b.emit(asm.LoadMem(asm.R1, asm.R10, b.tuplePtrSlotsIR[innerIR], asm.DWord))
		}
		b.emit(asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(s.key)))
	}
	update := func(flags int32) {
		args()
		b.emit(asm.Mov.Reg(asm.R3, asm.R10), asm.Add.Imm(asm.R3, int32(s.value)), asm.Mov.Imm(asm.R4, flags), kernelHelperInstruction(asm.FnMapUpdateElem))
	}
	if remove {
		args()
		b.emit(kernelHelperInstruction(asm.FnMapDeleteElem))
		return nil
	}
	if op := p.DeltasIR[instruction]; op != nil {
		if r.ValueSize != 4 && r.ValueSize != 8 {
			return FormatError("atomic BPF map updates require 32-bit or 64-bit integers")
		}
		size := asmSize(r.ValueSize)
		if len(op.Args) < 2 {
			return FormatError("planned atomic map update has no delta operand")
		}
		if err := b.loadValueIR(op.Args[1], asm.R0); err != nil {
			return err
		}
		if op.Token == token.SUB {
			b.emit(asm.Neg.Imm(asm.R0, 0))
		}
		b.emit(asm.StoreMem(asm.R10, s.value, asm.R0, size))
		hit, done := b.newLabel("counter_hit"), b.newLabel("counter_done")
		args()
		b.emit(kernelHelperInstruction(asm.FnMapLookupElem), asm.JNE.Imm(asm.R0, 0, hit))
		if r.Kind != ebpf.Array && r.Kind != ebpf.PerCPUArray {
			// Insert the initial delta only if absent. A competing insertion
			// requires exactly one more lookup to apply our increment.
			update(bpfMapUpdateNoExist)
			b.emit(asm.JNE.Imm(asm.R0, -int32(linuxErrnoEEXIST), done))
			args()
			b.emit(kernelHelperInstruction(asm.FnMapLookupElem))
		}
		b.emit(asm.JEq.Imm(asm.R0, 0, done))
		b.mark(hit)
		b.emit(asm.LoadMem(asm.R1, asm.R10, s.value, size))
		if spec, ok := mir.LookupMapSpec(r.Kind); ok && spec.Directive.Has(mir.MapFlagPerCPU) {
			b.emit(asm.LoadMem(asm.R2, asm.R0, 0, size), asm.Add.Reg(asm.R1, asm.R2), asm.StoreMem(asm.R0, 0, asm.R1, size))
		} else {
			b.emit(asm.StoreXAdd(asm.R0, asm.R1, size))
		}
		b.mark(done)
		return nil
	}
	if value != NoValue {
		if err := b.materializeResourceValueIR(fn, value, r, s.value); err != nil {
			return err
		}
		update(bpfMapUpdateAny)
		return nil
	}
	args()
	b.emit(kernelHelperInstruction(asm.FnMapLookupElem))
	if indexAddress {
		if b.scratchNilLabel == "" {
			b.scratchNilLabel = b.newLabel("map_array_lookup_failed")
		}
		b.emit(asm.JEq.Imm(asm.R0, 0, b.scratchNilLabel))
		return b.storeValueIR(result, asm.R0)
	}
	return b.emitMapLookupResultIR(r, result, present, b.newLabel("map_absent"), b.newLabel("map_result"), true)
}

func (b *backend) lowerTaskStorageResourceInstructionIR(instruction *InstructionIR, resource mapResource) error {
	if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return FormatError("TaskStorage operation has no MIR instruction")
	}
	function := instruction.Block.Function
	var key, value, result, present ValueID
	remove := false
	switch instruction.Operation {
	case IROpLookup:
		if len(instruction.Args) < 2 {
			return FormatError("TaskStorage lookup has incomplete MIR operands")
		}
		key = instruction.Args[1]
		if instruction.CommaOk {
			result, present = resourceExtractsIR(function, instruction)
		} else {
			result = instruction.ID
		}
	case IROpMapUpdate:
		if len(instruction.Args) < 3 {
			return FormatError("TaskStorage update has incomplete MIR operands")
		}
		key, value = instruction.Args[1], instruction.Args[2]
	case IROpCall:
		if instruction.Call == nil || instruction.Call.Builtin != "delete" || len(instruction.Call.Args) != 2 {
			return FormatError("unsupported TaskStorage call")
		}
		key, remove = instruction.Call.Args[1], true
	case IROpUnOp:
		if instruction.Token != token.MUL || len(instruction.Args) == 0 {
			return FormatError("unsupported TaskStorage dereference")
		}
		if global := resourceGlobalFromValueIR(function, instruction.Args[0], make(map[ValueID]bool)); global != nil && global.Name == resource.Name {
			// The package-level TaskStorage value is a compile-time map identity.
			return nil
		}
		return FormatError("TaskStorage dereference has no supported map identity")
	default:
		return FormatError("unsupported TaskStorage operation %d", instruction.Operation)
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	getHelper, delHelper := asm.FnTaskStorageGet, asm.FnTaskStorageDelete
	if resource.Kind == ebpf.CgroupStorage {
		getHelper, delHelper = asm.FnCgrpStorageGet, asm.FnCgrpStorageDelete
	}
	if remove {
		if err := b.loadIR(key, asm.R2); err != nil {
			return err
		}
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.Name), kernelHelperInstruction(delHelper))
		return nil
	}
	if value != NoValue {
		if err := b.materializeResourceValueIR(function, value, resource, b.resourceScratch.value); err != nil {
			return err
		}
		if err := b.loadIR(key, asm.R2); err != nil {
			return err
		}
		updateDone := b.newLabel("task_storage_update_done")
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.Name),
			asm.Mov.Reg(asm.R3, asm.R10), asm.Add.Imm(asm.R3, int32(b.resourceScratch.value)),
			asm.Mov.Imm(asm.R4, bpfLocalStorageGetCreate), kernelHelperInstruction(getHelper),
			asm.JEq.Imm(asm.R0, 0, updateDone))
		if isScalar(resource.ValueType) {
			b.emit(asm.LoadMem(asm.R1, asm.R10, b.resourceScratch.value, asmSize(resource.ValueSize)), asm.StoreMem(asm.R0, 0, asm.R1, asmSize(resource.ValueSize)))
		} else if err := b.copyCanonicalFields(resource.ValueType, asm.R10, int(b.resourceScratch.value), 0); err != nil {
			return err
		}
		b.mark(updateDone)
		return nil
	}
	if err := b.loadIR(key, asm.R2); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.Name), asm.Mov.Imm(asm.R3, 0), asm.Mov.Imm(asm.R4, 0), kernelHelperInstruction(getHelper))
	return b.emitMapLookupResultIR(resource, result, present, b.newLabel("task_storage_absent"), b.newLabel("task_storage_result"), false)
}

func (b *backend) lowerOuterLookupIR(instruction *InstructionIR, resource mapResource) error {
	if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return FormatError("outer map lookup has no MIR instruction")
	}
	var key ValueID
	switch instruction.Operation {
	case IROpCall:
		if instruction.Call == nil || len(instruction.Call.Args) < 2 {
			return FormatError("outer map lookup has incomplete call operands")
		}
		key = instruction.Call.Args[1]
	case IROpLookup, IROpIndexAddr:
		if len(instruction.Args) < 2 {
			return FormatError("outer map lookup has incomplete MIR operands")
		}
		key = instruction.Args[1]
	default:
		return FormatError("unsupported outer map lookup operation")
	}
	if err := b.materializeMapOperandIR(key, resource.KeyType, b.resourceScratch.key); err != nil {
		return err
	}
	if err := b.emitMapStackHelper(resource.Name, b.resourceScratch.key, asm.FnMapLookupElem, false); err != nil {
		return err
	}
	if offset, hasPointer := b.tuplePtrSlotsIR[instruction]; hasPointer {
		b.emit(asm.StoreMem(asm.R10, offset, asm.R0, asm.DWord))
	} else if err := b.storeValueIR(instruction.ID, asm.R0); err != nil {
		return err
	}
	_, present := resourceExtractsIR(instruction.Block.Function, instruction)
	if present == NoValue {
		return nil
	}
	miss, done := b.valueLabelIR(instruction.ID, "outer_map_absent"), b.valueLabelIR(instruction.ID, "outer_map_done")
	b.emit(asm.JEq.Imm(asm.R0, 0, miss), asm.Mov.Imm(asm.R0, 1))
	if err := b.storeValueIR(present, asm.R0); err != nil {
		return err
	}
	b.emit(asm.Ja.Label(done))
	b.mark(miss)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	if err := b.storeValueIR(present, asm.R0); err != nil {
		return err
	}
	b.mark(done)
	return nil
}

func resourceExtractsIR(function *FunctionIR, instruction *InstructionIR) (ValueID, ValueID) {
	if function == nil || instruction == nil || instruction.ID == NoValue {
		return NoValue, NoValue
	}
	result := function.Value(instruction.ID)
	if result == nil {
		return NoValue, NoValue
	}
	var value, okValue ValueID
	for _, user := range result.Users {
		if user == nil || user.Operation != IROpExtract {
			continue
		}
		switch user.FieldIdx {
		case 0:
			value = user.ID
		case 1:
			okValue = user.ID
		}
	}
	return value, okValue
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

func (b *backend) lowerArrayAddIR(call *InstructionIR, resource mapResource) error {
	if call == nil || call.Call == nil || len(call.Call.Args) != 2 || call.Block == nil || call.Block.Function == nil {
		return FormatError("atomic array Add has invalid MIR operands")
	}
	function := call.Block.Function
	address := function.Value(call.Call.Args[0])
	index := mapIndexAddressIR(function, call.Call.Args[0])
	callee := check.AtomicCallObject(call.Call)
	if address == nil || index == nil || len(index.Args) < 2 || callee == nil {
		return FormatError("atomic array Add requires indexed array storage")
	}
	storage, _, delta, err := check.AtomicStorageIR(callee, address.Type, b.sizes)
	if err != nil {
		return err
	}
	if delta != 0 || b.sizes.Sizeof(storage) != 8 || resource.ValueSize != 8 {
		return FormatError("atomic array Add requires an aligned 64-bit integer")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if err := b.materializeMapOperandIR(index.Args[1], resource.KeyType, b.resourceScratch.key); err != nil {
		return err
	}
	done := b.newLabel("array_add_done")
	b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(resource.Name), asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(b.resourceScratch.key)), kernelHelperInstruction(asm.FnMapLookupElem), asm.JEq.Imm(asm.R0, 0, done))
	if err := b.loadIR(call.Call.Args[1], asm.R1); err != nil {
		return err
	}
	if !atomicCallResultUsed(b, call) {
		b.emit(asm.StoreXAdd(asm.R0, asm.R1, asm.DWord))
	} else {
		fetch := asm.FetchAdd.Mem(asm.R0, asm.R1, asm.DWord, 0)
		fetch.Constant = int64(asm.FetchAdd >> 8)
		b.emit(asm.Mov.Reg(asm.R2, asm.R1), fetch, asm.Add.Reg(asm.R1, asm.R2), asm.Mov.Reg(asm.R0, asm.R1))
	}
	b.mark(done)
	if atomicCallResultUsed(b, call) {
		return b.storeValueIR(call.ID, asm.R0)
	}
	return nil
}

func (b *backend) lowerNativeStackPushIR(_ *InstructionIR, r mapResource, push stackPushPlan) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	s := b.resourceScratch
	if err := b.materializeMapOperandIR(push.Value, r.ValueType, s.value); err != nil {
		return err
	}
	return b.emitMapStackHelper(r.Name, s.value, asm.FnMapPushElem, true)
}

func (b *backend) lowerNativeStackPopPeekIfIR(ifInst *InstructionIR, r mapResource, plan stackPopPeekPlan) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	slot, ok := b.stackPopSlots[ifInst]
	if !ok {
		var err error
		slot, err = b.allocate(r.ValueSize)
		if err != nil {
			return err
		}
		b.stackPopSlots[ifInst] = slot
	}
	helper := asm.FnMapPeekElem
	if plan.IsPop {
		helper = asm.FnMapPopElem
	}
	if err := b.emitMapStackHelper(r.Name, slot, helper, false); err != nil {
		return err
	}
	b.emit(
		asm.JEq.Imm(currentBPF.Helper.ResultRegister, 0, b.edgeTargetIR(ifInst.Block, ifInst.Targets[0])),
		asm.Ja.Label(b.edgeTargetIR(ifInst.Block, ifInst.Targets[1])),
	)
	return nil
}

func (b *backend) lowerNativeStackElemLoadIR(elemLoad *InstructionIR, r mapResource, ifInst *InstructionIR) error {
	slot, ok := b.stackPopSlots[ifInst]
	if !ok {
		return FormatError("BPF_MAP_TYPE_STACK pop/peek slot was not allocated")
	}
	if isScalar(r.ValueType) {
		b.emit(asm.LoadMem(asm.R0, asm.R10, slot, b.scalarSize(r.ValueType)))
		b.normalize(asm.R0, r.ValueType)
		return b.storeIR(elemLoad.ID, asm.R0)
	}
	dst, ok := b.aggregateStorageForIR(elemLoad.ID)
	if !ok {
		return FormatError("BPF_MAP_TYPE_STACK aggregate element has no storage")
	}
	b.emit(
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(slot)),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(dst.offset)),
	)
	return b.copyMemory(r.ValueType, asm.R1, asm.R2)
}

func (b *backend) lowerFusedRedirectIR(ifInst *InstructionIR, r mapResource, plan redirectFusionPlan) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	if plan.IsDev {
		if !b.entry || b.contract.Kind != ebpf.XDP {
			return FormatError("XDP.Redirect requires an XDP entry contract")
		}
		if err := b.emitXDPRedirectMap(r, plan.Key, plan.Fallback); err != nil {
			return err
		}
		b.emit(asm.Return())
		return nil
	}
	wantKind, helper := ebpf.SkSKB, asm.FnSkRedirectMap
	if r.Kind == ebpf.SockHash {
		helper = asm.FnSkRedirectHash
	}
	if plan.IsMsg {
		wantKind, helper = ebpf.SkMsg, asm.FnMsgRedirectMap
		if r.Kind == ebpf.SockHash {
			helper = asm.FnMsgRedirectHash
		}
	}
	if !b.entry || b.contract.Kind != wantKind || b.contextSlot == 0 {
		return FormatError("socket Redirect requires the matching SKSKB or SocketMessage entry contract")
	}
	if err := b.emitSockRedirectHelper(r, plan.Key, plan.Ingress, helper, b.resourceScratch.key); err != nil {
		return err
	}
	if !plan.FalseDrop {
		b.emit(asm.JEq.Imm(currentBPF.Helper.ResultRegister, 0, b.edgeTargetIR(ifInst.Block, ifInst.Targets[1])))
	}
	b.emit(asm.Return())
	return nil
}

func (b *backend) lowerNativeLPMResourceIR(instruction *InstructionIR, r mapResource) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	s := b.resourceScratch
	var keyID ValueID
	var helper asm.BuiltinFunc
	isUpdate, isDelete := false, false
	switch instruction.Operation {
	case IROpLookup:
		keyID, helper = instruction.Args[1], asm.FnMapLookupElem
	case IROpMapUpdate:
		keyID, helper, isUpdate = instruction.Args[1], asm.FnMapUpdateElem, true
		if err := b.materializeMapOperandIR(instruction.Args[2], r.ValueType, s.value); err != nil {
			return err
		}
	case IROpCall:
		keyID, helper, isDelete = instruction.Call.Args[1], asm.FnMapDeleteElem, true
	default:
		return FormatError("unsupported LPMTrie operation")
	}
	invalid, done := b.valueLabelIR(instruction.ID, "lpm_invalid"), b.valueLabelIR(instruction.ID, "lpm_done")
	if err := b.emitLPMKeyAndCall(instruction.ID, keyID, r, s, isUpdate, helper, invalid); err != nil {
		return err
	}
	if isUpdate || isDelete {
		b.mark(invalid)
		b.mark(done)
		return nil
	}
	resultID, presentID := resourceExtractsIR(instruction.Block.Function, instruction)
	return b.emitMapLookupResultIR(r, resultID, presentID, invalid, done, false)
}

func (b *backend) lowerNativeBloomResourceIR(instruction *InstructionIR, r mapResource) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	s := b.resourceScratch
	if err := b.materializeMapOperandIR(instruction.Args[1], r.ValueType, s.value); err != nil {
		return err
	}
	if instruction.Operation == IROpMapUpdate {
		return b.emitMapStackHelper(r.Name, s.value, asm.FnMapPushElem, true)
	}
	if err := b.emitMapStackHelper(r.Name, s.value, asm.FnMapPeekElem, false); err != nil {
		return err
	}
	present, done := b.valueLabelIR(instruction.ID, "bloom_hit"), b.valueLabelIR(instruction.ID, "bloom_done")
	b.emit(asm.JEq.Imm(currentBPF.Helper.ResultRegister, 0, present), asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(done))
	b.mark(present)
	b.emit(asm.Mov.Imm(asm.R0, 1))
	b.mark(done)
	if instruction.CommaOk {
		if _, presentID := resourceExtractsIR(instruction.Block.Function, instruction); presentID != NoValue {
			return b.storeIR(presentID, asm.R0)
		}
	}
	return nil
}

func (b *backend) lowerNativePerfSendIR(instruction *InstructionIR, r mapResource) error {
	if !b.entry || b.contextSlot == 0 {
		return FormatError("perf event channel send requires a BPF entry context")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	var eventVal ValueID
	if instruction.Operation == IROpSend {
		if len(instruction.Args) < 2 {
			return FormatError("perf event send has incomplete operands")
		}
		eventVal = instruction.Args[1]
	} else if instruction.Operation == IROpSelect && instruction.Select != nil && len(instruction.Select.States) == 1 && !instruction.Select.Blocking && instruction.Select.States[0].Dir == types.SendOnly {
		eventVal = instruction.Select.States[0].Send
	} else {
		return FormatError("perf event channel requires a send or single non-blocking send select")
	}
	s := b.resourceScratch
	if err := b.materializeMapOperandIR(eventVal, r.EventType, s.value); err != nil {
		return err
	}
	if err := b.emitPerfEventOutputCall(r, s.value); err != nil {
		return err
	}
	if instruction.Operation == IROpSelect {
		sent := b.valueLabelIR(instruction.ID, "perf_sent")
		done := b.valueLabelIR(instruction.ID, "perf_done")
		b.emit(asm.JEq.Imm(currentBPF.Helper.ResultRegister, 0, sent))
		if err := b.setSelectResult(instruction, -1, 0); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
		b.mark(sent)
		if err := b.setSelectResult(instruction, 0, 0); err != nil {
			return err
		}
		b.mark(done)
	}
	return nil
}

// UniqueCanonicalMapName returns the deterministic ELF map name for a Tier-2
// unique.Make[T] canonical hash map (".unique.<typeID>").

func (b *backend) materializeResourceValueIR(fn *FunctionIR, value ValueID, r mapResource, dstOffset int16) error {
	if r.TimeValue {
		if err := b.loadTimeNanos(fn.Value(value), asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, dstOffset, asm.R0, asm.DWord))
		return nil
	}
	if r.PointerValue {
		return b.materializePointerMapValueIR(value, r.ValueType, r.ValueSize, dstOffset)
	}
	return b.materializeMapOperandIR(value, r.ValueType, dstOffset)
}

func (b *backend) emitMapLookupResultIR(r mapResource, result, present ValueID, miss, done string, requireAggregate bool) error {
	b.emit(asm.JEq.Imm(asm.R0, 0, miss))
	if result != NoValue {
		switch {
		case r.PointerValue:
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		case r.TimeValue:
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, asm.DWord))
			if err := b.storeTimeNanos(result, asm.R0); err != nil {
				return err
			}
		case isScalar(r.ValueType):
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, asmSize(r.ValueSize)))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		default:
			storage, ok := b.aggregateStorageForIR(result)
			if !ok {
				if requireAggregate {
					return FormatError("map lookup result has no IR aggregate storage")
				}
			} else {
				b.emit(asm.Mov.Reg(asm.R1, asm.R0))
				if err := b.copyCanonicalFields(r.ValueType, asm.R1, 0, storage.offset); err != nil {
					return err
				}
			}
		}
	}
	if present != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 1))
		if err := b.storeValueIR(present, asm.R0); err != nil {
			return err
		}
	}
	b.emit(asm.Ja.Label(done))
	b.mark(miss)
	if result != NoValue {
		switch {
		case r.PointerValue, isScalar(r.ValueType):
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeValueIR(result, asm.R0); err != nil {
				return err
			}
		case r.TimeValue:
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeTimeNanos(result, asm.R0); err != nil {
				return err
			}
		default:
			storage, ok := b.aggregateStorageForIR(result)
			if !ok {
				if requireAggregate {
					return FormatError("map lookup result has no IR aggregate storage")
				}
			} else {
				sz := storage.size
				if requireAggregate {
					sz = r.ValueSize
				}
				b.zeroMemory(storage.offset, sz)
			}
		}
	}
	if present != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		if err := b.storeValueIR(present, asm.R0); err != nil {
			return err
		}
	}
	b.mark(done)
	return nil
}

func (b *backend) emitLPMKeyAndCall(id, keyID ValueID, r mapResource, scratch mapCallScratch, isUpdate bool, helper asm.BuiltinFunc, invalid string) error {
	key := b.irValue(keyID)
	if key == nil {
		return FormatError("LPMTrie key is missing from MIR")
	}
	if err := b.loadAggregateAddress(key, asm.R1); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte), asm.JEq.Imm(asm.R0, netipKindInvalid, invalid))
	if isNetipPrefixType(key.Type) {
		b.emit(asm.LoadMem(asm.R2, asm.R1, netipPrefixOffset, asm.Byte), asm.JEq.Imm(asm.R2, 0, invalid), asm.Sub.Imm(asm.R2, 1))
	} else {
		ready := b.valueLabelIR(id, "lpm_addr_width")
		b.emit(asm.Mov.Imm(asm.R2, 32), asm.JEq.Imm(asm.R0, netipKindV4, ready), asm.Mov.Imm(asm.R2, 128))
		b.mark(ready)
	}
	if r.KeySize == 8 {
		b.emit(asm.JNE.Imm(asm.R0, netipKindV4, invalid), asm.LoadMem(asm.R3, asm.R1, 0, asm.Word), asm.StoreMem(asm.R10, scratch.key+4, asm.R3, asm.Word))
	} else {
		v6, ready := b.valueLabelIR(id, "lpm_v6"), b.valueLabelIR(id, "lpm_ready")
		b.emit(asm.JNE.Imm(asm.R0, netipKindV4, v6), asm.Add.Imm(asm.R2, 96), asm.StoreImm(asm.R10, scratch.key+4, 0, asm.Word), asm.StoreImm(asm.R10, scratch.key+8, 0, asm.Word), asm.StoreImm(asm.R10, scratch.key+12, 0, asm.Half), asm.StoreImm(asm.R10, scratch.key+14, 65535, asm.Half), asm.LoadMem(asm.R3, asm.R1, 0, asm.Word), asm.StoreMem(asm.R10, scratch.key+16, asm.R3, asm.Word), asm.Ja.Label(ready))
		b.mark(v6)
		for offset := int16(0); offset < 16; offset += 4 {
			b.emit(asm.LoadMem(asm.R3, asm.R1, offset, asm.Word), asm.StoreMem(asm.R10, scratch.key+4+offset, asm.R3, asm.Word))
		}
		b.mark(ready)
	}
	b.emit(asm.StoreMem(asm.R10, scratch.key, asm.R2, asm.Word), asm.LoadMapPtr(asm.R1, 0).WithReference(r.Name), asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(scratch.key)))
	if isUpdate {
		b.emit(asm.Mov.Reg(asm.R3, asm.R10), asm.Add.Imm(asm.R3, int32(scratch.value)), asm.Mov.Imm(asm.R4, 0))
	}
	b.emit(kernelHelperInstruction(helper))
	return nil
}

func (b *backend) emitPerfEventOutputCall(r mapResource, valueOff int16) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	registers, err := currentBPF.Helper.Arguments(5)
	if err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(registers[0], asm.R10, b.contextSlot, asm.DWord),
		asm.LoadMapPtr(registers[1], 0).WithReference(r.Name),
		asm.LoadImm(registers[2], bpfFlagCurrentCPU, asm.DWord),
		asm.Mov.Reg(registers[3], asm.R10),
		asm.Add.Imm(registers[3], int32(valueOff)),
		asm.Mov.Imm(registers[4], int32(r.EventSize)),
		kernelHelperInstruction(asm.FnPerfEventOutput),
	)
	return nil
}

type atomicOperationName = check.AtomicOperationName

const (
	atomicAdd            = check.AtomicAdd
	atomicAnd            = check.AtomicAnd
	atomicOr             = check.AtomicOr
	atomicCompareAndSwap = check.AtomicCompareAndSwap
	atomicLoad           = check.AtomicLoad
	atomicStore          = check.AtomicStore
	atomicSwap           = check.AtomicSwap
)

var atomicOpTable = check.AtomicOpTable

func syncAtomicOperationExternal(function *ExternalFunc) (atomicOperationName, bool) {
	if function == nil {
		return "", false
	}
	return check.SyncAtomicOperationObject(function.Object)
}

func (b *backend) isArenaValueIR(id ValueID) bool {
	arena := functionPlanArena(b.functionPlan)
	if arena == nil || b.irFunction == nil {
		return false
	}
	seen := make(map[ValueID]bool, 4)
	for cur := id; cur != NoValue && !seen[cur]; {
		seen[cur] = true
		for _, alloc := range arena.Allocations {
			if cur == alloc.ID {
				return true
			}
		}
		val := b.irFunction.Value(cur)
		if val == nil || val.Def == nil || len(val.Def.Args) == 0 {
			return false
		}
		switch val.Def.Operation {
		case IROpFieldAddr, IROpIndexAddr, IROpChangeType, IROpConvert:
			cur = val.Def.Args[0]
		default:
			return false
		}
	}
	return false
}

// emitArenaFetchAtomic emits an Arena address-space cast followed by a
// BPF_FETCH | BPF_{AND,OR,XOR} atomic instruction on an Arena pointer.
func (b *backend) emitArenaFetchAtomic(op asm.AtomicOp, dst, val asm.Register, width asm.Size, offset int16) error {
	if b.target == nil || !b.target.HasArenaTags {
		return FormatError("Arena fetch bitwise atomics require target support for arena type tags (Target.HasArenaTags)")
	}
	switch op {
	case asm.FetchAnd, asm.FetchOr, asm.FetchXor:
	default:
		return FormatError("unsupported Arena fetch atomic op %v", op)
	}
	b.emit(arenaAddressSpaceCast(dst), op.Mem(dst, val, width, offset))
	return nil
}

func (b *backend) lowerAtomicCall(call *InstructionIR) error {
	plan, err := check.PlanAtomicCallIR(call, b.analysis)
	arenaTarget := call != nil && call.Call != nil && len(call.Call.Args) > 0 && b.isArenaValueIR(call.Call.Args[0])
	if err != nil {
		if !arenaTarget {
			return err
		}
		callee := check.AtomicCallObject(call.Call)
		op, ok := check.SyncAtomicOperationObject(callee)
		if !ok || (op != atomicAnd && op != atomicOr) || len(call.Call.Args) < 2 {
			return err
		}
		addr := b.irFunction.Value(call.Call.Args[0])
		storageType, valueType, delta, serr := check.AtomicStorageIR(callee, addr.Type, b.sizes)
		if serr != nil {
			return serr
		}
		plan = check.AtomicCallPlan{
			Operation: op, Address: addr.ID, AddressDelta: delta,
			StorageType: storageType, ValueType: valueType,
			Arguments: []ValueID{call.Call.Args[1]}, Width: int(b.sizes.Sizeof(storageType)), Shared: true,
		}
	}
	spec, ok := atomicOpTable[plan.Operation]
	if !ok {
		return FormatError("sync/atomic.%s has no lowering", plan.Operation)
	}
	width := asm.Word
	if plan.Width == 8 {
		width = asm.DWord
	}
	if err := b.loadIR(plan.Address, asm.R1); err != nil {
		return err
	}
	if plan.AddressDelta != 0 {
		b.emit(asm.Add.Imm(asm.R1, int32(plan.AddressDelta)))
	}
	loadArg := func(index int, reg asm.Register) error {
		if index < 0 || index >= len(plan.Arguments) {
			return FormatError("sync/atomic.%s lost operand %d during lowering", plan.Operation, index+1)
		}
		if err := b.loadIR(plan.Arguments[index], reg); err != nil {
			return err
		}
		b.normalize(reg, plan.ValueType)
		return nil
	}
	storeResult := func(reg asm.Register) error {
		b.normalize(reg, plan.ValueType)
		return b.storeIR(call.ID, reg)
	}
	loadMem := func(reg asm.Register) {
		b.emit(asm.LoadMem(reg, asm.R1, 0, width))
		b.normalize(reg, plan.StorageType)
	}
	if arenaTarget && (plan.Operation == atomicAnd || plan.Operation == atomicOr) {
		if err := loadArg(0, asm.R2); err != nil {
			return err
		}
		if err := b.emitArenaFetchAtomic(spec.SharedOp, asm.R1, asm.R2, width, 0); err != nil {
			return err
		}
		return storeResult(asm.R2)
	}
	storeMem := func(reg asm.Register) {
		b.normalize(reg, plan.StorageType)
		if plan.Shared && b.target != nil && b.target.HasLoadAcqStoreRel {
			b.emit(isa.StoreRel(asm.R1, 0, reg, width))
			return
		}
		b.emit(asm.StoreMem(asm.R1, 0, reg, width))
	}
	if plan.Operation == atomicLoad {
		if plan.Shared && b.target != nil && b.target.HasLoadAcqStoreRel {
			b.emit(isa.LoadAcq(asm.R0, asm.R1, 0, width))
			b.normalize(asm.R0, plan.StorageType)
			return storeResult(asm.R0)
		}
		loadMem(asm.R0)
		return storeResult(asm.R0)
	}
	if plan.Operation == atomicStore {
		if err := loadArg(0, asm.R2); err != nil {
			return err
		}
		storeMem(asm.R2)
		return nil
	}
	if plan.Shared {
		switch plan.Operation {
		case atomicAdd:
			if err := loadArg(0, asm.R2); err != nil {
				return err
			}
			if !atomicCallResultUsed(b, call) {
				b.emit(asm.StoreXAdd(asm.R1, asm.R2, width))
				return nil
			}
			b.emit(asm.Mov.Reg(asm.R3, asm.R2), asm.FetchAdd.Mem(asm.R1, asm.R2, width, 0))
			if plan.Width == 4 {
				b.emit(asm.Add.Reg32(asm.R2, asm.R3))
			} else {
				b.emit(asm.Add.Reg(asm.R2, asm.R3))
			}
			return storeResult(asm.R2)
		case atomicAnd, atomicOr, atomicSwap:
			if err := loadArg(0, asm.R2); err != nil {
				return err
			}
			b.emit(spec.SharedOp.Mem(asm.R1, asm.R2, width, 0))
			return storeResult(asm.R2)
		case atomicCompareAndSwap:
			if err := loadArg(0, asm.R0); err != nil {
				return err
			}
			b.emit(asm.Mov.Reg(asm.R2, asm.R0))
			if err := loadArg(1, asm.R3); err != nil {
				return err
			}
			b.emit(asm.CmpXchg.Mem(asm.R1, asm.R3, width, 0))
			failed, done := b.newLabel("atomic_global_cas_failed"), b.newLabel("atomic_global_cas_done")
			b.emit(asm.JNE.Reg(asm.R0, asm.R2, failed), asm.Mov.Imm(asm.R0, 1), asm.Ja.Label(done))
			b.mark(failed)
			b.emit(asm.Mov.Imm(asm.R0, 0))
			b.mark(done)
			return b.storeIR(call.ID, asm.R0)
		}
	}
	switch plan.Operation {
	case atomicAdd, atomicAnd, atomicOr:
		loadMem(asm.R0)
		resReg := asm.R0
		if spec.ReturnsOld {
			b.emit(asm.Mov.Reg(asm.R3, asm.R0))
			resReg = asm.R3
		}
		if err := loadArg(0, asm.R2); err != nil {
			return err
		}
		if plan.Width == 4 {
			b.emit(spec.LocalALU.Reg32(asm.R0, asm.R2))
		} else {
			b.emit(spec.LocalALU.Reg(asm.R0, asm.R2))
		}
		storeMem(asm.R0)
		return storeResult(resReg)
	case atomicSwap:
		loadMem(asm.R0)
		if err := loadArg(0, asm.R2); err != nil {
			return err
		}
		storeMem(asm.R2)
		return storeResult(asm.R0)
	case atomicCompareAndSwap:
		loadMem(asm.R0)
		if err := loadArg(0, asm.R2); err != nil {
			return err
		}
		matched, done := b.newLabel("atomic_cas_match"), b.newLabel("atomic_cas_done")
		if plan.Width == 4 {
			b.emit(asm.JEq.Reg32(asm.R0, asm.R2, matched), asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(done))
		} else {
			b.emit(asm.JEq.Reg(asm.R0, asm.R2, matched), asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(done))
		}
		b.mark(matched)
		if err := loadArg(1, asm.R3); err != nil {
			return err
		}
		storeMem(asm.R3)
		b.emit(asm.Mov.Imm(asm.R0, 1))
		b.mark(done)
		return b.storeIR(call.ID, asm.R0)
	}
	return FormatError("sync/atomic.%s has no local lowering", plan.Operation)
}

func atomicCallResultUsed(b *backend, call *InstructionIR) bool {
	if b == nil || call == nil || call.ID == NoValue {
		return false
	}
	result := b.irValue(call.ID)
	return result != nil && len(result.Users) != 0
}

func isSessionCookiePtrIR(v *ValueIR) bool {
	return v != nil && v.Def != nil && v.Def.Operation == IROpCall &&
		v.Def.Call != nil && v.Def.Call.StaticExt != nil &&
		v.Def.Call.StaticExt.Name == "SessionCookie"
}

func isExtendedIntrinsic(function *ExternalFunc, packagePath string) bool {
	if function == nil || function.Signature == nil || function.PkgPath != packagePath {
		return false
	}
	sig := function.Signature
	np, nr := sig.Params().Len(), sig.Results().Len()
	if recv := sig.Recv(); recv != nil {
		rt := recv.Type()
		switch function.Name {
		case "FuncArg":
			return (isContextType(rt, packagePath, "Tracing") || isContextType(rt, packagePath, "RawTracepoint")) && np == 1 && nr == 2
		case "FuncRet":
			return isContextType(rt, packagePath, "Tracing") && np == 0 && nr == 2
		case "IsReturn", "SessionCookie":
			return (isContextType(rt, packagePath, "Probe") || isContextType(rt, packagePath, "RetProbe")) && np == 0 && nr == 1
		case "RXTimestamp":
			return isContextType(rt, packagePath, "XDP") && np == 0 && nr == 2
		case "RXHash", "RXVLANTag":
			return isContextType(rt, packagePath, "XDP") && np == 0 && nr == 3
		case "Pull":
			return isContextType(rt, packagePath, "XDP") && np == 1 && nr == 1
		case "Shrink":
			return isContextType(rt, packagePath, "XDP") && np == 2 && nr == 1
		case "MetadataBytes":
			return isContextType(rt, packagePath, "TC") && np == 0 && nr == 1
		case "SetUnixPath":
			return isContextType(rt, packagePath, "SockAddr") && np == 1 && nr == 1
		case "ReadUser":
			return isContextType(rt, packagePath, "Task") && np == 2 && nr == 1
		case "UnderCgroup", "Signal", "Schedule":
			return isContextType(rt, packagePath, "Task") && np == 1 && nr == 1
		case "Threads", "VMAs":
			return isContextType(rt, packagePath, "Task") && np == 0 && nr == 1
		case "Tasks", "Descendants":
			return isContextType(rt, packagePath, "Cgroup") && np == 0 && nr == 1
		case "Acquire", "Close":
			return isContextType(rt, packagePath, "Cgroup") && np == 0 && nr == 1
		case "Reserve":
			return isArenaReceiverType(rt, packagePath) && np == 1 && nr == 1
		}
		return false
	}
	switch function.Name {
	case "TaskFromVPID", "CgroupFromID", "Bits":
		return np == 1 && nr == 1
	case "Tasks", "KmemCaches", "DMABufs":
		return np == 0 && nr == 1
	}
	return false
}

func isArenaReceiverType(t types.Type, packagePath string) bool {
	u := types.Unalias(t)
	if ptr, ok := u.(*types.Pointer); ok {
		u = types.Unalias(ptr.Elem())
	}
	named, ok := u.(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == packagePath && named.Obj().Name() == "Arena"
}

func extendedIntrinsicSlotNeeds(fn *ExternalFunc, packagePath string) (valBytes, auxBytes, scratchBytes int, hasTuple bool) {
	if !isExtendedIntrinsic(fn, packagePath) {
		return 0, 0, 0, false
	}
	switch fn.Name {
	case "FuncArg", "FuncRet", "RXTimestamp":
		return 8, 0, 0, true
	case "RXHash", "RXVLANTag":
		return 8, 8, 0, true
	case "SetUnixPath":
		return 0, 0, 112, false
	case "Shrink":
		return 0, 0, 16, false
	case "Bits":
		return 0, 0, 64, false
	}
	return 0, 0, 0, false
}

func (b *backend) emitErrnoAsErrorResult(id ValueID, prefix string) error {
	if id == NoValue {
		return nil
	}
	okLabel := b.valueLabelIR(id, prefix+"_ok")
	doneLabel := b.valueLabelIR(id, prefix+"_done")
	b.emit(
		asm.JEq.Imm(asm.R0, 0, okLabel),
		asm.LoadImm(asm.R0, int64(bpfSentinelErrUnavailable), asm.DWord),
		asm.Ja.Label(doneLabel),
	)
	b.mark(okLabel)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(doneLabel)
	return b.storeIR(id, asm.R0)
}

func (b *backend) emitBoolFromNonZero(id ValueID, prefix string) error {
	if id == NoValue {
		return nil
	}
	zeroLabel := b.valueLabelIR(id, prefix+"_zero")
	doneLabel := b.valueLabelIR(id, prefix+"_done")
	b.emit(
		asm.JEq.Imm(asm.R0, 0, zeroLabel),
		asm.Mov.Imm(asm.R0, 1),
		asm.Ja.Label(doneLabel),
	)
	b.mark(zeroLabel)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(doneLabel)
	return b.storeIR(id, asm.R0)
}

func (b *backend) lowerExtendedIntrinsic(call *InstructionIR, fn *ExternalFunc) (bool, error) {
	if !isExtendedIntrinsic(fn, b.packagePath) {
		return false, nil
	}
	sig := fn.Signature
	hasRecv := sig.Recv() != nil
	argAt := func(i int) ValueID {
		idx := i
		if hasRecv {
			idx++
		}
		if call.Call == nil || idx >= len(call.Call.Args) {
			return NoValue
		}
		return call.Call.Args[idx]
	}
	recvID := func() ValueID {
		if !hasRecv || call.Call == nil || len(call.Call.Args) == 0 {
			return NoValue
		}
		return call.Call.Args[0]
	}

	switch fn.Name {
	case "FuncArg":
		valOff, errOff, ok := b.tupleSlotsForIR(call)
		if !ok {
			return true, FormatError("FuncArg tuple storage was not allocated")
		}
		if b.contract.Kind == ebpf.RawTracepoint || b.contract.Kind == ebpf.RawTracepointWritable {
			index, ok := constantInt64IR(b.irFunction, argAt(0))
			if !ok || index < 0 || index >= 6 {
				return true, FormatError("RawTracepoint.FuncArg requires a constant index in [0, 5]")
			}
			b.emit(
				asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
				asm.LoadMem(asm.R0, asm.R1, int16(index*8), asm.DWord),
				asm.StoreMem(asm.R10, valOff, asm.R0, asm.DWord),
				asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
			)
			return true, nil
		}
		b.zeroMemory(valOff, 8)
		if err := b.loadIR(argAt(0), asm.R2); err != nil {
			return true, err
		}
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(valOff)),
			kernelHelperInstruction(asm.FnGetFuncArg),
		)
		b.emitHelperReadTupleResult(call.ID, valOff, errOff, 8, "func_arg")
		return true, nil

	case "FuncRet":
		valOff, errOff, ok := b.tupleSlotsForIR(call)
		if !ok {
			return true, FormatError("FuncRet tuple storage was not allocated")
		}
		b.zeroMemory(valOff, 8)
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(valOff)),
			kernelHelperInstruction(asm.FnGetFuncRet),
		)
		b.emitHelperReadTupleResult(call.ID, valOff, errOff, 8, "func_ret")
		return true, nil

	case "IsReturn":
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			kfuncCall("bpf_session_is_return"),
		)
		return true, b.emitBoolFromNonZero(call.ID, "session_is_ret")

	case "SessionCookie":
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			kfuncCall("bpf_session_cookie"),
		)
		return true, b.storeIR(call.ID, asm.R0)

	case "RXTimestamp":
		valOff, errOff, ok := b.tupleSlotsForIR(call)
		if !ok {
			return true, FormatError("XDP.RXTimestamp tuple storage was not allocated")
		}
		b.zeroMemory(valOff, 8)
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(valOff)),
			kfuncCall("bpf_xdp_metadata_rx_timestamp"),
		)
		b.emitHelperReadTupleResult(call.ID, valOff, errOff, 8, "xdp_rx_ts")
		return true, nil

	case "RXHash", "RXVLANTag":
		valOff, errOff, ok := b.tupleSlotsForIR(call)
		auxOff, hasAux := b.tupleAuxSlotsIR[call]
		if !ok || !hasAux {
			return true, FormatError("XDP.%s tuple storage was not allocated", fn.Name)
		}
		kfunc := "bpf_xdp_metadata_rx_hash"
		if fn.Name == "RXVLANTag" {
			kfunc = "bpf_xdp_metadata_rx_vlan_tag"
		}
		b.zeroMemory(valOff, 8)
		b.zeroMemory(auxOff, 8)
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(valOff)),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(auxOff)),
			kfuncCall(kfunc),
		)
		okLabel := b.valueLabelIR(call.ID, "xdp_meta_ok")
		doneLabel := b.valueLabelIR(call.ID, "xdp_meta_done")
		b.emit(
			asm.JEq.Imm(asm.R0, 0, okLabel),
			asm.StoreImm(asm.R10, valOff, 0, asm.DWord),
			asm.StoreImm(asm.R10, auxOff, 0, asm.DWord),
			asm.LoadImm(asm.R1, int64(bpfSentinelErrUnavailable), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(doneLabel),
		)
		b.mark(okLabel)
		b.emit(asm.StoreImm(asm.R10, errOff, 0, asm.DWord))
		b.mark(doneLabel)
		return true, nil

	case "Pull":
		if err := b.loadIR(argAt(0), asm.R2); err != nil {
			return true, err
		}
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			kfuncCall("bpf_xdp_pull_data"),
		)
		return true, b.emitErrnoAsErrorResult(call.ID, "xdp_pull")

	case "Shrink":
		scratchOff, ok := b.extendedScratchSlotsIR[call]
		if !ok {
			return true, FormatError("XDP.Shrink scratch storage was not allocated")
		}
		if err := b.loadIR(argAt(0), asm.R2); err != nil {
			return true, err
		}
		if err := b.loadIR(argAt(1), asm.R3); err != nil {
			return true, err
		}
		errLabel := b.valueLabelIR(call.ID, "xdp_shrink_err")
		tailLabel := b.valueLabelIR(call.ID, "xdp_shrink_tail")
		okLabel := b.valueLabelIR(call.ID, "xdp_shrink_ok")
		doneLabel := b.valueLabelIR(call.ID, "xdp_shrink_done")
		b.emit(
			// Zero-extend uint32 head (R2) and tail (R3) and spill for helper calls.
			asm.Mov.Reg32(asm.R2, asm.R2),
			asm.Mov.Reg32(asm.R3, asm.R3),
			asm.StoreMem(asm.R10, scratchOff, asm.R2, asm.DWord),
			asm.StoreMem(asm.R10, scratchOff+8, asm.R3, asm.DWord),
			// Reject values that overflow signed int32 helper deltas.
			asm.JGT.Imm(asm.R2, 0x7fffffff, errLabel),
			asm.JGT.Imm(asm.R3, 0x7fffffff, errLabel),
			// Validate head + tail <= pktLen and remaining >= ETH_HLEN (14) before mutating.
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.LoadMem(asm.R4, asm.R1, 4, asm.Word), // data_end
			asm.LoadMem(asm.R5, asm.R1, 0, asm.Word), // data
			asm.JLT.Reg(asm.R4, asm.R5, errLabel),
			asm.Sub.Reg(asm.R4, asm.R5), // R4 = pktLen
			asm.Mov.Reg(asm.R5, asm.R2),
			asm.Add.Reg(asm.R5, asm.R3), // R5 = head + tail
			asm.JGT.Reg(asm.R5, asm.R4, errLabel),
			asm.Sub.Reg(asm.R4, asm.R5), // R4 = pktLen - (head + tail)
			asm.JLT.Imm(asm.R4, 14, errLabel),
			// Trim head if non-zero.
			asm.JEq.Imm(asm.R2, 0, tailLabel),
			kernelHelperInstruction(asm.FnXdpAdjustHead),
			asm.JNE.Imm(asm.R0, 0, errLabel),
		)
		b.mark(tailLabel)
		b.emit(
			asm.LoadMem(asm.R2, asm.R10, scratchOff+8, asm.DWord),
			asm.JEq.Imm(asm.R2, 0, okLabel),
			asm.Neg.Imm(asm.R2, 0),
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			kernelHelperInstruction(asm.FnXdpAdjustTail),
			asm.JEq.Imm(asm.R0, 0, okLabel),
			// Roll back head trim if tail adjustment fails.
			asm.LoadMem(asm.R2, asm.R10, scratchOff, asm.DWord),
			asm.JEq.Imm(asm.R2, 0, errLabel),
			asm.Neg.Imm(asm.R2, 0),
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			kernelHelperInstruction(asm.FnXdpAdjustHead),
		)
		b.mark(errLabel)
		b.emit(
			asm.LoadImm(asm.R0, int64(bpfSentinelErrUnavailable), asm.DWord),
			asm.Ja.Label(doneLabel),
		)
		b.mark(okLabel)
		b.emit(asm.Mov.Imm(asm.R0, 0))
		b.mark(doneLabel)
		return true, b.storeIR(call.ID, asm.R0)

	case "MetadataBytes":
		// TC __sk_buff: data is at offset 76, data_meta is at offset 140.
		emptyLabel := b.valueLabelIR(call.ID, "tc_meta_empty")
		doneLabel := b.valueLabelIR(call.ID, "tc_meta_done")
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			asm.LoadMem(asm.R0, asm.R1, 140, asm.Word), // data_meta
			asm.LoadMem(asm.R2, asm.R1, 76, asm.Word),  // data
			asm.JGE.Reg(asm.R0, asm.R2, emptyLabel),
			asm.Ja.Label(doneLabel),
		)
		b.mark(emptyLabel)
		b.emit(asm.Mov.Imm(asm.R0, 0))
		b.mark(doneLabel)
		return true, b.storeIR(call.ID, asm.R0)

	case "SetUnixPath":
		scratchOff, ok := b.extendedScratchSlotsIR[call]
		if !ok {
			return true, FormatError("SockAddr.SetUnixPath scratch storage was not allocated")
		}
		pathVal := b.irFunction.Value(argAt(0))
		if pathVal == nil || !pathVal.IsConst() || pathVal.Const.Kind() != constant.String {
			return true, FormatError("SockAddr.SetUnixPath requires a compile-time constant path")
		}
		pathStr := constant.StringVal(pathVal.Const)
		if pathStr == "" || len(pathStr) >= 108 {
			return true, FormatError("SockAddr.SetUnixPath path length %d out of bounds", len(pathStr))
		}
		pathLen := len(pathStr) + 1
		b.zeroMemory(scratchOff, 112)
		for i := 0; i < len(pathStr); i++ {
			b.emit(asm.StoreImm(asm.R10, scratchOff+int16(i), int64(pathStr[i]), asm.Byte))
		}
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, b.contextSlot, asm.DWord),
			kfuncCall("bpf_cast_to_kern_ctx"),
			asm.Mov.Reg(asm.R1, asm.R0),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(scratchOff)),
			asm.Mov.Imm(asm.R3, int32(pathLen)),
			kfuncCall("bpf_sock_addr_set_sun_path"),
		)
		return true, b.emitErrnoAsErrorResult(call.ID, "unix_path")

	case "TaskFromVPID":
		if err := b.loadIR(argAt(0), asm.R1); err != nil {
			return true, err
		}
		b.emit(kfuncCall("bpf_task_from_vpid"))
		return true, b.storeIR(call.ID, asm.R0)

	case "ReadUser":
		// bpf_copy_from_user_task(void *dst, u32 size, const void *user_ptr, struct task_struct *tsk, u64 flags)
		dst := b.irFunction.Value(argAt(0))
		maxLen, bounded := boundedSliceLengthIR(dst, b.analysis, make(map[*ValueIR]bool))
		if !bounded || maxLen <= 0 || maxLen > maxStackBytes {
			return true, FormatError("Task.ReadUser requires a statically bounded non-empty byte slice")
		}
		if err := b.loadIR(argAt(0), asm.R1); err != nil {
			return true, err
		}
		if err := b.loadIR(argAt(1), asm.R3); err != nil {
			return true, err
		}
		if err := b.loadIR(recvID(), asm.R4); err != nil {
			return true, err
		}
		b.emit(
			asm.LoadImm(asm.R2, maxLen, asm.DWord),
			asm.Mov.Imm(asm.R5, 0),
			kernelHelperInstruction(asm.FnCopyFromUserTask),
		)
		return true, b.emitErrnoAsErrorResult(call.ID, "task_read_user")

	case "UnderCgroup":
		if err := b.loadIR(recvID(), asm.R1); err != nil {
			return true, err
		}
		if err := b.loadIR(argAt(0), asm.R2); err != nil {
			return true, err
		}
		b.emit(kfuncCall("bpf_task_under_cgroup"))
		// bpf_task_under_cgroup returns 1 if under cgroup, 0 if not, <0 on error.
		yesLabel := b.valueLabelIR(call.ID, "under_cg_yes")
		doneLabel := b.valueLabelIR(call.ID, "under_cg_done")
		b.emit(
			asm.JEq.Imm(asm.R0, 1, yesLabel),
			asm.Mov.Imm(asm.R0, 0),
			asm.Ja.Label(doneLabel),
		)
		b.mark(yesLabel)
		b.emit(asm.Mov.Imm(asm.R0, 1))
		b.mark(doneLabel)
		return true, b.storeIR(call.ID, asm.R0)

	case "Signal":
		if err := b.loadIR(recvID(), asm.R1); err != nil {
			return true, err
		}
		if err := b.loadIR(argAt(0), asm.R2); err != nil {
			return true, err
		}
		b.emit(
			asm.Mov.Imm(asm.R3, 0),
			asm.Mov.Imm(asm.R4, 0),
			kfuncCall("bpf_send_signal_task"),
		)
		return true, b.emitErrnoAsErrorResult(call.ID, "task_signal")

	case "Schedule":
		// Return EOPNOTSUPP when no bpf_task_work map slot is bound yet, while
		// still validating the task receiver in R1.
		if err := b.loadIR(recvID(), asm.R1); err != nil {
			return true, err
		}
		b.emit(asm.LoadImm(asm.R0, int64(bpfSentinelErrUnavailable), asm.DWord))
		return true, b.storeIR(call.ID, asm.R0)

	case "CgroupFromID":
		if err := b.loadIR(argAt(0), asm.R1); err != nil {
			return true, err
		}
		b.emit(kfuncCall("bpf_cgroup_from_id"))
		return true, b.storeIR(call.ID, asm.R0)

	case "Acquire":
		if err := b.loadIR(recvID(), asm.R1); err != nil {
			return true, err
		}
		b.emit(kfuncCall("bpf_cgroup_acquire"))
		return true, b.storeIR(call.ID, asm.R0)

	case "Close":
		if err := b.loadIR(recvID(), asm.R1); err != nil {
			return true, err
		}
		doneLabel := b.valueLabelIR(call.ID, "cg_close_done")
		b.emit(
			asm.JEq.Imm(asm.R1, 0, doneLabel),
			kfuncCall("bpf_cgroup_release"),
		)
		b.mark(doneLabel)
		if call.ID != NoValue {
			b.emit(asm.Mov.Imm(asm.R0, 0))
			return true, b.storeIR(call.ID, asm.R0)
		}
		return true, nil

	case "Bits":
		// Snapshot the bitmask words into dedicated scratch while the caller's
		// slice backing is still live (before the range-over-func state slot).
		scratchOff, ok := b.extendedScratchSlotsIR[call]
		if !ok {
			return true, FormatError("Bits scratch storage was not allocated")
		}
		wordsID, nrWords, err := resolveBitsSliceArg(b.irFunction, argAt(0), b.analysis)
		if err != nil {
			return true, err
		}
		if nrWords > 8 {
			nrWords = 8
		}
		if err := b.loadIR(wordsID, asm.R1); err != nil {
			return true, err
		}
		for i := int64(0); i < nrWords; i++ {
			b.emit(
				asm.LoadMem(asm.R0, asm.R1, int16(i*8), asm.DWord),
				asm.StoreMem(asm.R10, scratchOff+int16(i*8), asm.R0, asm.DWord),
			)
		}
		return true, nil

	case "Tasks", "Threads", "VMAs", "Descendants", "KmemCaches", "DMABufs":
		// Producer call returns an iter.Seq descriptor consumed by lowerKernelSeqCall.
		return true, nil

	case "Reserve":
		var arenaName string
		for name, r := range b.mapResources {
			if r.Kind == ebpf.Arena {
				arenaName = name
				break
			}
		}
		if arenaName == "" {
			return true, FormatError("Arena.Reserve requires a declared package-level Arena")
		}
		if err := b.loadIR(argAt(0), asm.R3); err != nil {
			return true, err
		}
		b.emit(
			asm.LoadMapPtr(asm.R1, 0).WithReference(arenaName),
			asm.Mov.Imm(asm.R2, 0),
			kfuncCall("bpf_arena_reserve_pages"),
		)
		return true, b.emitErrnoAsErrorResult(call.ID, "arena_reserve")
	}
	return false, nil
}

func resolveBitsSliceArg(function *FunctionIR, wordsID ValueID, analysis *functionAnalysis) (ValueID, int64, error) {
	wordsVal := function.Value(wordsID)
	nrWords := int64(0)
	if wordsVal != nil && wordsVal.Def != nil && wordsVal.Def.Operation == IROpSlice && len(wordsVal.Def.Args) > 0 {
		wordsID = wordsVal.Def.Args[0]
		if baseVal := function.Value(wordsID); baseVal != nil {
			bt := types.Unalias(baseVal.Type)
			if ptr, ok := bt.(*types.Pointer); ok {
				bt = types.Unalias(ptr.Elem())
			}
			if arr, ok := bt.(*types.Array); ok {
				nrWords = arr.Len()
			}
		}
	}
	if nrWords <= 0 {
		nrElems, bounded := boundedSliceLengthIR(wordsVal, analysis, make(map[*ValueIR]bool))
		if !bounded || nrElems <= 0 {
			return NoValue, 0, FormatError("Bits requires a statically bounded []uint64 slice")
		}
		nrWords = nrElems
	}
	return wordsID, nrWords, nil
}

func functionHasKernelSeqProducerIR(function *FunctionIR, packagePath string) bool {
	if function == nil {
		return false
	}
	for _, block := range function.Blocks {
		for _, inst := range block.Instructions {
			if inst.Operation == IROpCall && inst.Call != nil {
				if _, ok := kernelSeqProducerCallIR(function, inst.Call.Value, packagePath); ok {
					return true
				}
			}
		}
	}
	return false
}

func kernelSeqProducerCallIR(function *FunctionIR, valueID ValueID, packagePath string) (*InstructionIR, bool) {
	if function == nil || valueID == NoValue {
		return nil, false
	}
	v := function.Value(valueID)
	if v == nil || v.Def == nil || v.Def.Operation != IROpCall || v.Def.Call == nil || v.Def.Call.StaticExt == nil {
		return nil, false
	}
	ext := v.Def.Call.StaticExt
	if ext.PkgPath != packagePath {
		return nil, false
	}
	switch ext.Name {
	case "Tasks", "Threads", "VMAs", "Descendants", "Bits", "KmemCaches", "DMABufs":
		return v.Def, true
	}
	return nil, false
}

func (b *backend) lowerKernelSeqCall(call *InstructionIR) (bool, error) {
	if call == nil || call.Call == nil {
		return false, nil
	}
	prod, ok := kernelSeqProducerCallIR(b.irFunction, call.Call.Value, b.packagePath)
	if !ok {
		return false, nil
	}
	iterOff, hasSlot := b.extendedScratchSlotsIR[call]
	if !hasSlot {
		return true, FormatError("kernel iterator stack slot was not allocated")
	}
	ext := prod.Call.StaticExt
	hasRecv := ext.Signature.Recv() != nil
	var newKfunc, nextKfunc, destroyKfunc string
	var needRCU bool
	switch ext.Name {
	case "Tasks":
		if hasRecv {
			newKfunc, nextKfunc, destroyKfunc, needRCU = "bpf_iter_css_task_new", "bpf_iter_css_task_next", "bpf_iter_css_task_destroy", true
		} else {
			newKfunc, nextKfunc, destroyKfunc, needRCU = "bpf_iter_task_new", "bpf_iter_task_next", "bpf_iter_task_destroy", true
		}
	case "Threads":
		newKfunc, nextKfunc, destroyKfunc, needRCU = "bpf_iter_task_new", "bpf_iter_task_next", "bpf_iter_task_destroy", true
	case "VMAs":
		newKfunc, nextKfunc, destroyKfunc = "bpf_iter_task_vma_new", "bpf_iter_task_vma_next", "bpf_iter_task_vma_destroy"
	case "Descendants":
		newKfunc, nextKfunc, destroyKfunc, needRCU = "bpf_iter_css_new", "bpf_iter_css_next", "bpf_iter_css_destroy", true
	case "Bits":
		newKfunc, nextKfunc, destroyKfunc = "bpf_iter_bits_new", "bpf_iter_bits_next", "bpf_iter_bits_destroy"
	case "KmemCaches":
		newKfunc, nextKfunc, destroyKfunc = "bpf_iter_kmem_cache_new", "bpf_iter_kmem_cache_next", "bpf_iter_kmem_cache_destroy"
	case "DMABufs":
		newKfunc, nextKfunc, destroyKfunc = "bpf_iter_dmabuf_new", "bpf_iter_dmabuf_next", "bpf_iter_dmabuf_destroy"
	default:
		return false, nil
	}

	b.zeroMemory(iterOff, 32)
	if needRCU {
		b.emit(kfuncCall("bpf_rcu_read_lock"))
	}
	doneLabel := b.valueLabelIR(call.ID, "kseq_done")
	loopLabel := b.valueLabelIR(call.ID, "kseq_loop")
	destroyLabel := b.valueLabelIR(call.ID, "kseq_destroy")

	// Prepare arguments for bpf_iter_<kind>_new(&iter, ...).
	switch ext.Name {
	case "Tasks":
		if hasRecv {
			// bpf_iter_css_task_new(it, css, flags): R2 = &cg->self (offset 0 in struct cgroup).
			if err := b.loadIR(prod.Call.Args[0], asm.R2); err != nil {
				return true, err
			}
			b.emit(
				asm.Mov.Reg(asm.R1, asm.R10),
				asm.Add.Imm(asm.R1, int32(iterOff)),
				asm.Mov.Imm(asm.R3, 0),
				kfuncCall(newKfunc),
			)
		} else {
			// bpf_iter_task_new(it, NULL, BPF_TASK_ITER_ALL_PROCS=0)
			b.emit(
				asm.Mov.Reg(asm.R1, asm.R10),
				asm.Add.Imm(asm.R1, int32(iterOff)),
				asm.Mov.Imm(asm.R2, 0),
				asm.Mov.Imm(asm.R3, 0),
				kfuncCall(newKfunc),
			)
		}
	case "Threads":
		// bpf_iter_task_new(it, task, BPF_TASK_ITER_PROC_THREADS=2)
		if err := b.loadIR(prod.Call.Args[0], asm.R2); err != nil {
			return true, err
		}
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(iterOff)),
			asm.Mov.Imm(asm.R3, 2),
			kfuncCall(newKfunc),
		)
	case "VMAs":
		// bpf_iter_task_vma_new(it, task, addr=0)
		if err := b.loadIR(prod.Call.Args[0], asm.R2); err != nil {
			return true, err
		}
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(iterOff)),
			asm.Mov.Imm(asm.R3, 0),
			kfuncCall(newKfunc),
		)
	case "Descendants":
		// bpf_iter_css_new(it, start, BPF_CGROUP_ITER_DESCENDANTS_PRE=1)
		if err := b.loadIR(prod.Call.Args[0], asm.R2); err != nil {
			return true, err
		}
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(iterOff)),
			asm.Mov.Imm(asm.R3, 1),
			kfuncCall(newKfunc),
		)
	case "Bits":
		// bpf_iter_bits_new(it, unsafe_ptr__ign, nr_words)
		scratchOff, ok := b.extendedScratchSlotsIR[prod]
		if !ok {
			return true, FormatError("Bits scratch storage was not allocated")
		}
		_, nrWords, err := resolveBitsSliceArg(b.irFunction, prod.Call.Args[0], b.analysis)
		if err != nil {
			return true, err
		}
		if nrWords > 8 {
			nrWords = 8
		}
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(iterOff)),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(scratchOff)),
			asm.Mov.Imm(asm.R3, int32(nrWords)),
			kfuncCall(newKfunc),
		)
	case "KmemCaches", "DMABufs":
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(iterOff)),
			kfuncCall(newKfunc),
		)
	}

	var yieldFn *FunctionIR
	var yieldCaptures []ValueID
	if len(call.Call.Args) == 1 {
		argVal := b.irFunction.Value(call.Call.Args[0])
		if argVal != nil {
			if argVal.Callee != nil {
				yieldFn = argVal.Callee
			} else if argVal.Def != nil && argVal.Def.Operation == IROpMakeClosure && len(argVal.Def.Args) > 0 {
				if fnVal := b.irFunction.Value(argVal.Def.Args[0]); fnVal != nil {
					yieldFn = fnVal.Callee
				}
				yieldCaptures = argVal.Def.Args[1:]
			}
		}
	}
	yieldSym := ""
	if yieldFn != nil {
		yieldSym = b.callSymbolsIR[yieldFn]
	}

	b.emit(asm.JNE.Imm(asm.R0, 0, destroyLabel))
	b.mark(loopLabel)
	b.emit(
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(iterOff)),
		kfuncCall(nextKfunc),
		asm.JEq.Imm(asm.R0, 0, destroyLabel),
	)
	if yieldSym != "" {
		elemSlot := iterOff + 32
		if ext.Name == "Bits" {
			// bpf_iter_bits_next returns int *; load the bit index into R0.
			b.emit(asm.LoadMem(asm.R0, asm.R0, 0, asm.Word))
		}
		b.emit(asm.StoreMem(asm.R10, elemSlot, asm.R0, asm.DWord))

		var calleeABI CallLayout
		if fp, hasPlan := b.functionPlans[yieldFn]; hasPlan && fp.HasABI {
			calleeABI = fp.ABI
		} else {
			freeVarTypes := make([]types.Type, 0, len(yieldFn.FreeVars))
			for _, fvID := range yieldFn.FreeVars {
				if fv := yieldFn.Value(fvID); fv != nil {
					freeVarTypes = append(freeVarTypes, fv.Type)
				}
			}
			var abiErr error
			calleeABI, abiErr = mir.PlanSubprogramABISignature(yieldFn.Signature, freeVarTypes, b.sizes, b.asyncFailureFunctionsIR[yieldFn], nil, nil)
			if abiErr != nil {
				return true, abiErr
			}
		}
		if calleeABI.Kind != FrameABI || ext.Name == "Bits" {
			argRegs := []asm.Register{asm.R2, asm.R3, asm.R4, asm.R5}
			for i, capID := range yieldCaptures {
				if i >= len(argRegs) {
					break
				}
				if err := b.loadIR(capID, argRegs[i]); err != nil {
					return true, err
				}
			}
			b.emit(asm.LoadMem(asm.R1, asm.R10, elemSlot, asm.DWord))
		} else {
			frameOff := elemSlot
			for i, capID := range yieldCaptures {
				fieldIdx := 1 + i
				if fieldIdx >= len(calleeABI.Arguments.Fields) {
					break
				}
				if err := b.loadIR(capID, asm.R2); err != nil {
					return true, err
				}
				off := frameOff + int16(calleeABI.Arguments.Fields[fieldIdx].Offset)
				b.emit(asm.StoreMem(asm.R10, off, asm.R2, asm.DWord))
			}
			b.emit(
				asm.Mov.Reg(asm.R1, asm.R10),
				asm.Add.Imm(asm.R1, int32(frameOff)),
			)
		}
		b.emit(
			asm.Call.Label(yieldSym),
			asm.JEq.Imm(asm.R0, 0, destroyLabel),
		)
	}
	b.emit(asm.Ja.Label(loopLabel))
	b.mark(destroyLabel)
	b.emit(
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(iterOff)),
		kfuncCall(destroyKfunc),
	)
	if needRCU {
		b.emit(kfuncCall("bpf_rcu_read_unlock"))
	}
	_ = doneLabel
	return true, nil
}

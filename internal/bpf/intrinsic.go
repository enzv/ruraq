// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"encoding/json"
	"go/constant"
	"go/types"
	"reflect"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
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
	return objectCallee{PkgPath: function.PkgPath, Name: function.Name, OriginName: originName,
		Signature: function.Signature, Object: function.Object, TypeArgs: function.TypeArgs}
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
		if !taskIdentityAdmittedInContract(b.contract) {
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
	name       string
	helper     asm.BuiltinFunc
	resultKind types.BasicKind
	shiftRight int32
}

func resolveScalarHelper(function *ExternalFunc, packagePath string) (scalarHelperContract, bool) {
	if function == nil || function.Signature == nil || function.Signature.Recv() != nil || function.PkgPath != packagePath {
		return scalarHelperContract{}, false
	}
	descriptor, ok := lookupKernelCallByGoName("", function.Name)
	if !ok || descriptor.Kind != kernelCallHelper || descriptor.ResultKind == types.Invalid ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 1 {
		return scalarHelperContract{}, false
	}
	contract := scalarHelperContract{name: descriptor.GoName, helper: descriptor.Helper, resultKind: descriptor.ResultKind}
	resultType := types.Unalias(function.Signature.Results().At(0).Type())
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

func taskIdentityAdmittedInContract(contract programContract) bool {
	switch contract.Kind {
	case ebpf.XDP, ebpf.SchedCLS, ebpf.SchedACT, ebpf.Netfilter, ebpf.FlowDissector,
		ebpf.SkLookup, ebpf.LircMode2, ebpf.SocketFilter, ebpf.SkSKB, ebpf.SkReuseport,
		ebpf.SockOps, ebpf.LWTIn, ebpf.LWTOut, ebpf.LWTXmit, ebpf.LWTSeg6Local:
		return false
	default:
		return true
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
	if err := validateIntrinsicCall(call, 0, 1); err != nil {
		return err
	}
	result := b.irFunction.Value(call.ID)
	if result == nil {
		return FormatError("%s result is missing from module IR", contract.name)
	}
	resultType := types.Unalias(result.Type)
	if !types.Identical(resultType, types.Typ[contract.resultKind]) {
		return FormatError("%s has an invalid result type", contract.name)
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	resultRegister := currentBPF.Helper.ResultRegister
	b.emit(kernelHelperInstruction(contract.helper))
	if contract.shiftRight != 0 {
		b.emit(asm.RSh.Imm(resultRegister, contract.shiftRight))
	}
	b.normalize(resultRegister, types.Typ[contract.resultKind])
	return b.storeIntrinsicCall(call, resultRegister)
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
	failLabel := b.valueLabelIR(call.ID, "probe_fail")
	doneLabel := b.valueLabelIR(call.ID, "probe_done")
	b.emit(
		asm.JNE.Imm(currentBPF.Helper.ResultRegister, 0, failLabel),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(doneLabel),
	)
	b.mark(failLabel)
	b.emitErrnoFromSignedR0(asm.R1, "probe_errno")
	b.emit(asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord))
	b.zeroMemory(valOff, elemSize)
	b.mark(doneLabel)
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
	failLabel := b.valueLabelIR(call.ID, "comm_fail")
	doneLabel := b.valueLabelIR(call.ID, "comm_done")
	b.emit(
		asm.JNE.Imm(currentBPF.Helper.ResultRegister, 0, failLabel),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(doneLabel),
	)
	b.mark(failLabel)
	b.emitErrnoFromSignedR0(asm.R1, "comm_errno")
	b.emit(asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord))
	b.zeroMemory(valOff, 16)
	b.mark(doneLabel)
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
	return isPacketData(function, packagePath) || isFieldExistsIntrinsic(function, packagePath) || isCommMethod(function, packagePath) || scalarHelper ||
		isSyncMutex(function) ||
		isCurrentCommIntrinsic(function, packagePath) ||
		isSockAddrContextAddrPort(function, packagePath) || isSockOpsLocalPort(function, packagePath) ||
		isSockAddrSetAddrPort(function, packagePath) || isSockOptSetBytes(function, packagePath) || isSockOptSetRetVal(function, packagePath) ||
		isCgroupReportCongestion(function, packagePath) || isCgroupBypassCap(function, packagePath) ||
		isNetfilterPacketReadAtIntrinsic(function, packagePath) ||
		isProbeRead ||
		isXDPAdjustIntrinsic(function, packagePath) ||
		isDynamicObjectIntrinsicIR(objectCalleeFromExternal(function), packagePath) ||
		isFileReaderIntrinsic(function, packagePath) ||
		isResourceMethodIR(function, packagePath) ||
		isTCContextRedirect(function, packagePath) || isXDPContextRedirect(function, packagePath) || isSKContextRedirect(function, packagePath) || kernelOperation ||
		isRawTracepointArg(function, packagePath) || contextFieldReadIntrinsic(function, packagePath) ||
		isFlowWrite(function, packagePath)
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

func isSockAddrSetAddrPort(function *ExternalFunc, packagePath string) bool {
	return function != nil && function.Name == "SetAddrPort" && function.PkgPath == packagePath &&
		function.Signature != nil && function.Signature.Recv() != nil &&
		isContextType(function.Signature.Recv().Type(), packagePath, "SockAddr") &&
		function.Signature.Params().Len() == 1 && isNetipAddrPortType(function.Signature.Params().At(0).Type()) &&
		function.Signature.Results().Len() == 1 && isErrorType(function.Signature.Results().At(0).Type())
}

func isSockOptSetBytes(function *ExternalFunc, packagePath string) bool {
	if !isIntrinsicExternal(function, packagePath, "SetBytes") || function.Signature == nil ||
		function.Signature.Recv() == nil || !isContextType(function.Signature.Recv().Type(), packagePath, "SockOpt") ||
		function.Signature.Params().Len() != 1 || function.Signature.Results().Len() != 1 ||
		!isErrorType(function.Signature.Results().At(0).Type()) {
		return false
	}
	slice, ok := types.Unalias(function.Signature.Params().At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(slice.Elem()), types.Typ[types.Byte])
}

func isSockOptSetRetVal(function *ExternalFunc, packagePath string) bool {
	return function != nil && function.Name == "SetRetVal" && function.PkgPath == packagePath &&
		function.Signature != nil && function.Signature.Recv() != nil &&
		isContextType(function.Signature.Recv().Type(), packagePath, "SockOpt") &&
		function.Signature.Params().Len() == 1 && isInteger(function.Signature.Params().At(0).Type()) &&
		function.Signature.Results().Len() == 1 && isErrorType(function.Signature.Results().At(0).Type())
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
	return isIntrinsicExternal(function, packagePath, "ReportCongestion") && function.Signature != nil &&
		function.Signature.Recv() != nil && isContextType(function.Signature.Recv().Type(), packagePath, "CgroupSKB") &&
		function.Signature.Params().Len() == 0 && function.Signature.Results().Len() == 0
}

func isCgroupBypassCap(function *ExternalFunc, packagePath string) bool {
	return isIntrinsicExternal(function, packagePath, "BypassCap") && function.Signature != nil &&
		function.Signature.Recv() != nil && isContextType(function.Signature.Recv().Type(), packagePath, "SockAddr") &&
		function.Signature.Params().Len() == 0 && function.Signature.Results().Len() == 0
}

func isXDPContextRedirect(function *ExternalFunc, packagePath string) bool {
	return isIntrinsicExternal(function, packagePath, "Redirect") && function.Signature != nil &&
		function.Signature.Recv() != nil && isContextType(function.Signature.Recv().Type(), packagePath, "XDP") &&
		function.Signature.Params().Len() == 1 && isNetInterfaceType(function.Signature.Params().At(0).Type()) &&
		function.Signature.Results().Len() == 1 && isRURAQType(function.Signature.Results().At(0).Type(), packagePath, "Verdict")
}

func isSKContextRedirect(function *ExternalFunc, packagePath string) bool {
	if !isIntrinsicExternal(function, packagePath, "Redirect") || function.Signature == nil || function.Signature.Recv() == nil {
		return false
	}
	recv := function.Signature.Recv().Type()
	if !isContextType(recv, packagePath, "SKSKB") && !isContextType(recv, packagePath, "SocketMessage") {
		return false
	}
	return function.Signature.Params().Len() == 2 &&
		isNetConnType(function.Signature.Params().At(0).Type()) &&
		isBool(function.Signature.Params().At(1).Type()) &&
		function.Signature.Results().Len() == 1 &&
		isRURAQType(function.Signature.Results().At(0).Type(), packagePath, "Verdict")
}

func isFlowWrite(function *ExternalFunc, packagePath string) bool {
	return isIntrinsicExternal(function, packagePath, "SetFlow") && function.Signature != nil &&
		function.Signature.Recv() != nil && isContextType(function.Signature.Recv().Type(), packagePath, "FlowDissector")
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
			for i := int16(0); i < 4; i++ {
				b.emit(
					asm.LoadMem(asm.R0, asm.R1, 44+i*4, asm.Word),
					asm.StoreMem(asm.R2, i*4, asm.R0, asm.Word),
				)
			}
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
			for i := int16(0); i < 4; i++ {
				b.emit(
					asm.LoadMem(asm.R0, asm.R1, 8+i*4, asm.Word),
					asm.StoreMem(asm.R2, i*4, asm.R0, asm.Word),
				)
			}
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
		for index := int16(0); index < 4; index++ {
			b.emit(
				asm.LoadMem(asm.R0, asm.R2, index*4, asm.Word),
				asm.StoreMem(asm.R1, 8+index*4, asm.R0, asm.Word),
			)
		}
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
			switch {
			case copyLen-off >= 8:
				b.emit(
					asm.LoadMem(asm.R0, asm.R3, int16(off), asm.DWord),
					asm.StoreMem(asm.R2, int16(off), asm.R0, asm.DWord),
				)
				off += 8
			case copyLen-off >= 4:
				b.emit(
					asm.LoadMem(asm.R0, asm.R3, int16(off), asm.Word),
					asm.StoreMem(asm.R2, int16(off), asm.R0, asm.Word),
				)
				off += 4
			case copyLen-off >= 2:
				b.emit(
					asm.LoadMem(asm.R0, asm.R3, int16(off), asm.Half),
					asm.StoreMem(asm.R2, int16(off), asm.R0, asm.Half),
				)
				off += 2
			default:
				b.emit(
					asm.LoadMem(asm.R0, asm.R3, int16(off), asm.Byte),
					asm.StoreMem(asm.R2, int16(off), asm.R0, asm.Byte),
				)
				off++
			}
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
	for _, contract := range programContracts() {
		if _, ok := contractContextRead(contract, function, packagePath); ok {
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
	for _, contract := range programContracts() {
		if (contract.Kind == ebpf.SchedCLS || contract.Kind == ebpf.SchedACT) &&
			contract.ContextClass == contextSKB && isContextType(recv, packagePath, contract.Context) {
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

// debugFormat builds the helper format independently of user-supplied percent
// signs. Each integer consumes one argument register after the format and size.
func debugFormat(call *InstructionIR) (string, []*ValueIR, error) {
	if call == nil || call.Call == nil || call.Block == nil || call.Block.Function == nil {
		return "", nil, FormatError("print call is missing from module IR")
	}
	newline := call.Call.Builtin == "println"
	var format strings.Builder
	var values []*ValueIR
	for i, argumentID := range call.Call.Args {
		arg := call.Block.Function.Value(argumentID)
		if arg == nil {
			return "", nil, FormatError("print argument is missing from module IR")
		}
		if newline && i > 0 {
			format.WriteByte(' ')
		}
		switch {
		case isStringType(arg.Type):
			if arg.Const == nil {
				return "", nil, FormatError("print requires a constant string")
			}
			literal := constant.StringVal(arg.Const)
			if !utf8.ValidString(literal) || strings.IndexByte(literal, 0) >= 0 {
				return "", nil, FormatError("print requires valid UTF-8 without NUL bytes")
			}
			format.WriteString(strings.ReplaceAll(literal, "%", "%%"))
		case isInteger(arg.Type):
			if len(values) == 3 {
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

func (b *backend) lowerDebugPrint(call *InstructionIR) error {
	message, values, err := debugFormat(call)
	if err != nil {
		return err
	}
	offset, ok := b.stringsIR[call]
	if !ok {
		return FormatError("print format was not allocated")
	}
	registers, err := currentBPF.Helper.Arguments(2 + len(values))
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	for i, v := range []byte(message + "\x00") {
		b.emit(asm.StoreImm(asm.R10, offset+int16(i), int64(v), asm.Byte))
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
// names. Lowering-only implementation details are deliberately omitted.
func (spec KernelCallSpec) MarshalJSON() ([]byte, error) {
	kind := "helper"
	if spec.Kind == kernelCallKfunc {
		kind = "kfunc"
	}
	ownership := "none"
	switch spec.Ownership {
	case ownershipAcquire:
		ownership = "acquire"
	case ownershipRelease:
		ownership = "release"
	case ownershipTrustedArg:
		ownership = "trusted-argument"
	}
	var flags []string
	for _, flag := range []struct {
		bit  kernelCallFlag
		name string
	}{
		{callSleepable, "sleepable"},
		{callRCU, "rcu"},
		{callDestructive, "destructive"},
		{callNullableReturn, "nullable-return"},
		{callInvalidatesPacket, "invalidates-packet"},
		{callArenaArg, "arena-argument"},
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
	if spec.Kind == kernelCallHelper {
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

// KernelCalls returns the compiler's helper and kfunc registry for generated
// documentation. The returned slice is independent of the registry.
func KernelCalls() []KernelCallSpec {
	return slices.Clone(kernelCallTable[:])
}

func kernelCallFromOperation(operation kernelOperationContract) KernelCallSpec {
	spec := KernelCallSpec{
		GoName:    operation.symbol,
		Kind:      kernelCallKfunc,
		BTFSymbol: operation.symbol,
		Resource:  operation.resource,
		operation: operation,
	}
	switch operation.ownership {
	case kfuncOwnershipAcquire:
		spec.Ownership = ownershipAcquire
	case kfuncOwnershipRelease, kfuncOwnershipReleaseSlot:
		spec.Ownership = ownershipRelease
	case kfuncOwnershipBorrow, kfuncOwnershipInitSlot:
		spec.Ownership = ownershipTrustedArg
	}
	if operation.flags&kfSleepable != 0 {
		spec.Flags |= callSleepable
	}
	if operation.flags&kfRCU != 0 {
		spec.Flags |= callRCU
	}
	if operation.flags&kfRetNull != 0 {
		spec.Flags |= callNullableReturn
	}
	if operation.ownership == kfuncOwnershipRelease || operation.ownership == kfuncOwnershipReleaseSlot {
		spec.Flags |= callDestructive
	}
	if spec.Ownership == ownershipAcquire {
		resource, ok := kernelResourceCatalog[operation.resource]
		if !ok {
			return spec
		}
		spec.ReleaseBy = resource.releaseKfunc
	}
	spec.Programs = slices.Clone(operation.execution.allowedKinds)
	return spec
}

func kernelHelperCall(helper asm.BuiltinFunc, name string) KernelCallSpec {
	return KernelCallSpec{GoName: name, Kind: kernelCallHelper, Helper: helper}
}

func kernelHelperCallWithEffects(helper asm.BuiltinFunc, receiver, name string, flags kernelCallFlag, effects memoryEffects) KernelCallSpec {
	return KernelCallSpec{
		GoReceiver: receiver,
		GoName:     name,
		Kind:       kernelCallHelper,
		Helper:     helper,
		Flags:      flags,
		Effects:    effects,
	}
}

func kernelKfuncCall(symbol, resource string, ownership resourceOwnership, releaseBy string, flags kernelCallFlag) KernelCallSpec {
	return KernelCallSpec{
		GoName:    symbol,
		Kind:      kernelCallKfunc,
		BTFSymbol: symbol,
		Ownership: ownership,
		Resource:  resource,
		ReleaseBy: releaseBy,
		Flags:     flags,
	}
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

var kernelResourceCatalog = map[string]kernelResourceContract{
	"Task": {
		goTypeName:           "Task",
		btfStructName:        "task_struct",
		kernelManaged:        true,
		kptrSupported:        true,
		acquireKfunc:         "bpf_task_acquire",
		releaseKfunc:         "bpf_task_release",
		requiresRCUOnKptrAcq: false,
		opaqueNonAllocatable: false,
		abiVariant:           "linux-task-v1",
	},
	"KernelSocket": {
		goTypeName:           "KernelSocket",
		btfStructName:        "bpf_ksock",
		kernelManaged:        true,
		kptrSupported:        true,
		acquireKfunc:         "bpf_ksock_acquire",
		releaseKfunc:         "bpf_ksock_release",
		requiresRCUOnKptrAcq: true,
		opaqueNonAllocatable: true,
		abiVariant:           "linux-7.3-ksock-v1",
	},
	"fileDynptr": {
		goTypeName:           "fileDynptr",
		btfStructName:        "bpf_dynptr",
		kernelManaged:        true,
		stackOnly:            true,
		kptrSupported:        false,
		releaseKfunc:         "bpf_dynptr_file_discard",
		opaqueNonAllocatable: true,
		abiVariant:           "linux-7.3-file-dynptr-v1",
	},
	"iterNum": {
		goTypeName:           "iterNum",
		btfStructName:        bpfIterNumStructName,
		kernelManaged:        true,
		stackOnly:            true,
		kptrSupported:        false,
		releaseKfunc:         bpfIterNumDestroyKfunc,
		opaqueNonAllocatable: true,
		abiVariant:           "linux-6.4-iter-num-v1",
	},
}

var kernelCallTable = [...]KernelCallSpec{
	kernelCallFromOperation(kernelOperationContract{
		symbol:            "bpf_task_acquire",
		resource:          "Task",
		flags:             kfAcquire | kfRetNull | kfRCU,
		ownership:         kfuncOwnershipAcquire,
		memoryEffect:      "read_trusted_ref",
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        1,
		returnsPointer:    true,
		abiVariant:        "linux-task-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:            "bpf_task_release",
		resource:          "Task",
		flags:             kfRelease,
		ownership:         kfuncOwnershipRelease,
		memoryEffect:      "consume_owned_ref",
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        1,
		returnsVoid:       true,
		abiVariant:        "linux-task-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:            "bpf_rcu_read_lock",
		memoryEffect:      "enter_rcu_read",
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        0,
		returnsVoid:       true,
		abiVariant:        "linux-rcu-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:            "bpf_rcu_read_unlock",
		memoryEffect:      "exit_rcu_read",
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        0,
		returnsVoid:       true,
		abiVariant:        "linux-rcu-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:       "bpf_ksock_create",
		resource:     "KernelSocket",
		flags:        kfAcquire | kfRetNull | kfSleepable,
		ownership:    kfuncOwnershipAcquire,
		memoryEffect: "read_opts_write_errno",
		execution: kfuncExecutionPolicy{
			allowedKinds:     []ebpf.ProgramType{ebpf.Syscall},
			requireSleepable: true,
			forbiddenHooks:   []string{"socket_sendmsg"},
			forbidInRCU:      true,
		},
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        3,
		returnsPointer:    true,
		abiVariant:        "linux-7.3-ksock-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:       "bpf_ksock_connect",
		resource:     "KernelSocket",
		flags:        kfSleepable,
		ownership:    kfuncOwnershipBorrow,
		memoryEffect: "read_addr_union",
		execution: kfuncExecutionPolicy{
			allowedKinds:     []ebpf.ProgramType{ebpf.Syscall},
			requireSleepable: true,
			forbiddenHooks:   []string{"socket_sendmsg"},
			forbidInRCU:      true,
		},
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        3,
		abiVariant:        "linux-7.3-ksock-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:       "bpf_ksock_acquire",
		resource:     "KernelSocket",
		flags:        kfAcquire | kfRetNull | kfRCU,
		ownership:    kfuncOwnershipAcquire,
		memoryEffect: "read_protected_ref",
		execution: kfuncExecutionPolicy{
			allowedKinds:   []ebpf.ProgramType{ebpf.Syscall, ebpf.LSM},
			forbiddenHooks: []string{"socket_sendmsg"},
		},
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        1,
		returnsPointer:    true,
		abiVariant:        "linux-7.3-ksock-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:       "bpf_ksock_send",
		resource:     "KernelSocket",
		flags:        kfSleepable,
		ownership:    kfuncOwnershipBorrow,
		memoryEffect: "read_payload_buffer",
		execution: kfuncExecutionPolicy{
			allowedKinds:     []ebpf.ProgramType{ebpf.Syscall, ebpf.LSM},
			requireSleepable: true,
			forbiddenHooks:   []string{"socket_sendmsg"},
			forbidInRCU:      true,
		},
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        3,
		abiVariant:        "linux-7.3-ksock-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:       "bpf_ksock_release",
		resource:     "KernelSocket",
		flags:        kfRelease,
		ownership:    kfuncOwnershipRelease,
		memoryEffect: "consume_owned_ref",
		execution: kfuncExecutionPolicy{
			allowedKinds:   []ebpf.ProgramType{ebpf.Syscall, ebpf.LSM},
			forbiddenHooks: []string{"socket_sendmsg"},
		},
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        1,
		returnsVoid:       true,
		abiVariant:        "linux-7.3-ksock-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:       "bpf_dynptr_from_file",
		resource:     "fileDynptr",
		flags:        kfSleepable,
		ownership:    kfuncOwnershipInitSlot,
		memoryEffect: "init_file_dynptr_slot",
		execution: kfuncExecutionPolicy{
			allowedKinds:     []ebpf.ProgramType{ebpf.LSM},
			allowedHooks:     []string{"bprm_check_security"},
			requireSleepable: true,
			forbidInRCU:      true,
		},
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        3,
		abiVariant:        "linux-7.3-file-dynptr-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:       "bpf_dynptr_file_discard",
		resource:     "fileDynptr",
		flags:        kfRelease,
		ownership:    kfuncOwnershipReleaseSlot,
		memoryEffect: "consume_file_dynptr_slot",
		execution: kfuncExecutionPolicy{
			allowedKinds:     []ebpf.ProgramType{ebpf.LSM},
			allowedHooks:     []string{"bprm_check_security"},
			requireSleepable: true,
			forbidInRCU:      true,
		},
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        1,
		abiVariant:        "linux-7.3-file-dynptr-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:            bpfIterNumNewKfunc,
		resource:          "iterNum",
		ownership:         kfuncOwnershipInitSlot,
		memoryEffect:      "init_iter_num_slot",
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        3,
		abiVariant:        "linux-6.4-iter-num-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:            bpfIterNumNextKfunc,
		resource:          "iterNum",
		flags:             kfRetNull,
		ownership:         kfuncOwnershipBorrow,
		memoryEffect:      "advance_iter_num_slot",
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        1,
		returnsPointer:    true,
		abiVariant:        "linux-6.4-iter-num-v1",
	}),
	kernelCallFromOperation(kernelOperationContract{
		symbol:            bpfIterNumDestroyKfunc,
		resource:          "iterNum",
		flags:             kfRelease,
		ownership:         kfuncOwnershipReleaseSlot,
		memoryEffect:      "consume_iter_num_slot",
		requiresGPL:       true,
		requiresKernelBTF: true,
		paramCount:        1,
		returnsVoid:       true,
		abiVariant:        "linux-6.4-iter-num-v1",
	}),
	kernelHelperCall(asm.FnTracePrintk, "FnTracePrintk"),
	kernelHelperCall(asm.FnGetCurrentPidTgid, "FnGetCurrentPidTgid"),
	kernelHelperCall(asm.FnKtimeGetNs, "FnKtimeGetNs"),
	{GoName: "CurrentCPU", Kind: kernelCallHelper, Helper: asm.FnGetSmpProcessorId, ResultKind: types.Uint32},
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
	kernelHelperCallWithEffects(asm.FnXdpAdjustHead, "XDP", "AdjustHead", callInvalidatesPacket, memoryEffects{WritePacket: true}),
	kernelHelperCall(asm.FnXdpGetBuffLen, "FnXdpGetBuffLen"),
	kernelHelperCallWithEffects(asm.FnXdpAdjustTail, "XDP", "AdjustTail", callInvalidatesPacket, memoryEffects{WritePacket: true}),
	kernelHelperCall(asm.FnKptrXchg, "FnKptrXchg"),
	kernelHelperCall(asm.FnDynptrRead, "FnDynptrRead"),
	kernelKfuncCall("bpf_obj_new_impl", "object", ownershipAcquire, "bpf_obj_drop_impl", callNullableReturn),
	kernelKfuncCall("bpf_obj_drop_impl", "object", ownershipRelease, "", callDestructive),
	kernelKfuncCall("bpf_arena_alloc_pages", "arena_allocation", ownershipAcquire, "bpf_arena_free_pages", callNullableReturn|callArenaArg),
	kernelKfuncCall("bpf_arena_free_pages", "arena_allocation", ownershipRelease, "", callDestructive|callArenaArg),
	kernelKfuncCall(bpfResLockKfunc, "resource_spin_lock", ownershipAcquire, bpfResUnlockKfunc, 0),
	kernelKfuncCall(bpfResUnlockKfunc, "resource_spin_lock", ownershipRelease, "", callDestructive),
	kernelKfuncCall(bpfWQInitKfunc, "workqueue", ownershipNone, "", 0),
	kernelKfuncCall(bpfWQSetCallbackKfunc, "workqueue", ownershipNone, "", 0),
	kernelKfuncCall(bpfWQSetCallbackImpl, "workqueue", ownershipNone, "", 0),
	kernelKfuncCall(bpfWQStartKfunc, "workqueue", ownershipNone, "", callSleepable),
	kernelKfuncCall("bpf_dynptr_from_xdp", "xdp_dynptr", ownershipNone, "", 0),
	kernelKfuncCall("bpf_dynptr_from_skb", "skb_dynptr", ownershipNone, "", 0),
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
			return FormatError("%s: requires an admitted execution contract; reached from %s (%s)", op.symbol, entryName, prog.Kind)
		}
	}
	if policy.requireSleepable && !programContractIsSleepable(prog) {
		return FormatError("%s: requires an admitted sleepable execution contract; reached from %s (%s)", op.symbol, entryName, prog.Section)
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
			return FormatError("%s: hook %q is not in the admitted hook set (%s)", op.symbol, prog.AttachTo, strings.Join(policy.allowedHooks, ", "))
		}
	}
	for _, forbidden := range policy.forbiddenHooks {
		if prog.AttachTo == forbidden || prog.TargetName == forbidden {
			return FormatError("%s: socket kfunc set is not permitted for LSM hook %s", op.symbol, forbidden)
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
	inFamily, err := findOff(sinStruct, "sin_family")
	if err != nil {
		return nil, err
	}
	inPort, err := findOff(sinStruct, "sin_port")
	if err != nil {
		return nil, err
	}
	inAddr, err := findOff(sinStruct, "sin_addr")
	if err != nil {
		return nil, err
	}
	in6Family, err := findOff(sin6Struct, "sin6_family")
	if err != nil {
		return nil, err
	}
	in6Port, err := findOff(sin6Struct, "sin6_port")
	if err != nil {
		return nil, err
	}
	in6Flow, err := findOff(sin6Struct, "sin6_flowinfo")
	if err != nil {
		return nil, err
	}
	in6Addr, err := findOff(sin6Struct, "sin6_addr")
	if err != nil {
		return nil, err
	}
	in6Scope, err := findOff(sin6Struct, "sin6_scope_id")
	if err != nil {
		return nil, err
	}
	return &ksockBTFLayout{
		ksockStruct:     ksStruct,
		optsSize:        optsStruct.Size,
		optsFamilyOff:   optsOffs["family"],
		optsTypeOff:     optsOffs["type"],
		optsProtocolOff: optsOffs["protocol"],
		optsReservedOff: optsOffs["reserved"],
		addrUnionSize:   addrUnion.Size,
		inFamilyOff:     inFamily,
		inPortOff:       inPort,
		inAddrOff:       inAddr,
		in6FamilyOff:    in6Family,
		in6PortOff:      in6Port,
		in6FlowinfoOff:  in6Flow,
		in6AddrOff:      in6Addr,
		in6ScopeIDOff:   in6Scope,
	}, nil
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
	if err := spec.TypeByName(symbol, &fn); err != nil {
		return nil, FormatError("%s is unavailable in reference kernel BTF", symbol)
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
		return nil, FormatError("reference kernel BTF struct bpf_dynptr has size %d, want 16", dynptrStruct.Size)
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

// emitIterNumNew emits bpf_iter_num_new(&slot, start, end) with start in R2
// and end in R3 already loaded by the caller.
func (b *backend) emitIterNumNew(slotOff int16) {
	b.emit(
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(slotOff)),
		kfuncCall(bpfIterNumNewKfunc),
	)
}

// emitIterNumNext emits bpf_iter_num_next(&slot), returning a nullable *int in R0.
func (b *backend) emitIterNumNext(slotOff int16) {
	b.emit(
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(slotOff)),
		kfuncCall(bpfIterNumNextKfunc),
	)
}

// emitIterNumDestroy emits bpf_iter_num_destroy(&slot).
func (b *backend) emitIterNumDestroy(slotOff int16) {
	b.emit(
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(slotOff)),
		kfuncCall(bpfIterNumDestroyKfunc),
	)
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

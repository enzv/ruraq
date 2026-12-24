// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Atomic operations
//
// Atomic lowering preserves the Go operation's width and ordering constraints while
// emitting the corresponding BPF atomic instruction.
//
// Package-level [atomic.Int32], [atomic.Uint32], [atomic.Int64], [atomic.Uint64], and
// [atomic.Bool] values lower to .bss or .data storage. Their supported Load,
// Store, Add, Swap, CompareAndSwap, And, and Or methods use native BPF
// atomic instructions where required. Invocation-local atomic values remain supported
// when their addresses and alignment are proven.
//
// # Spin locks in map values
//
// [sync.Mutex] fields lower to bpf_spin_lock only in [ruraq.HashMap] and addressable
// [ruraq.Array] elements on program types that permit the helper. A map value can contain
// at most one mutex. Check a map lookup before locking its value, lock one mutex at a
// time, and release it on every return path. A deferred Unlock is supported. Ordinary
// Go tests use the real [sync.Mutex] implementation.
//
// Implementation restriction: Linux restricts spin-lock fields to hash and array maps;
// [ruraq.TaskStorage] values, per-CPU maps, LRU maps, queues, stacks, and ring buffers
// do not support them. TracePoint, Kprobe, and PerfEvent programs cannot use the
// helper, and helper, kfunc, map, or channel calls are rejected while holding a spin
// lock.
package internal

import (
	"go/types"
	"math"

	"github.com/cilium/ebpf/asm"
)

// atomicOperationName identifies the operation requested from sync/atomic.
// It is deliberately independent of any BPF instruction sequence.
type atomicOperationName string

const (
	atomicAdd            atomicOperationName = "Add"
	atomicAnd            atomicOperationName = "And"
	atomicOr             atomicOperationName = "Or"
	atomicCompareAndSwap atomicOperationName = "CompareAndSwap"
	atomicLoad           atomicOperationName = "Load"
	atomicStore          atomicOperationName = "Store"
	atomicSwap           atomicOperationName = "Swap"
)

var atomicFunctionTypes = map[string]struct{}{
	"Int32":   {},
	"Int64":   {},
	"Uint32":  {},
	"Uint64":  {},
	"Uintptr": {},
	"Pointer": {},
}

// atomicCallPlan describes one sync/atomic call whose storage is proven to be
// an aligned, invocation-local stack location. In this domain the location
// cannot be observed by another goroutine, so ordinary BPF loads and stores
// preserve the call's result and mutation without claiming shared-memory
// synchronization semantics.
type atomicCallPlan struct {
	operation    atomicOperationName
	address      ValueID
	addressDelta int64
	storageType  types.Type
	valueType    types.Type
	arguments    []ValueID
	width        int
	shared       bool
}

func planAtomicCallIR(call *InstructionIR, analysis *functionAnalysis) (atomicCallPlan, error) {
	if call == nil || call.Call == nil || analysis == nil || analysis.IrFunction == nil {
		return atomicCallPlan{}, FormatError("atomic operation has no call-site analysis")
	}
	callee := atomicCallObject(call.Call)
	operation, ok := syncAtomicOperationObject(callee)
	if !ok {
		return atomicCallPlan{}, FormatError("call is not a recognized sync/atomic operation")
	}
	arguments := call.Call.Args
	if len(arguments) == 0 {
		return atomicCallPlan{}, FormatError("sync/atomic.%s has no storage operand", operation)
	}

	address := analysis.IrFunction.Value(arguments[0])
	if address == nil {
		return atomicCallPlan{}, FormatError("sync/atomic.%s storage operand is missing from IR", operation)
	}
	storageType, valueType, addressDelta, err := atomicStorageIR(callee, address.Type, analysis.Sizes)
	if err != nil {
		return atomicCallPlan{}, err
	}
	width := int(analysis.Sizes.Sizeof(storageType))
	if width != 4 && width != 8 {
		return atomicCallPlan{}, FormatError("sync/atomic.%s supports only 32-bit and 64-bit scalar storage in the local subset", operation)
	}
	if !isInteger(storageType) && !(isBool(valueType) && types.Identical(storageType, types.Typ[types.Uint32])) {
		return atomicCallPlan{}, FormatError("sync/atomic.%s requires integer storage or atomic.Bool local storage (storage %s, value %s)", operation, storageType, valueType)
	}
	if addressDelta < 0 || addressDelta > math.MaxInt16 || addressDelta+int64(width) > math.MaxInt16 {
		return atomicCallPlan{}, FormatError("sync/atomic.%s storage offset is outside the BPF stack addressing range", operation)
	}
	shared := analysis.HasGlobalPointerIR(address, call, addressDelta+int64(width))
	if !shared && !analysis.HasStackPointerIR(address, call, addressDelta+int64(width)) {
		return atomicCallPlan{}, FormatError("sync/atomic.%s requires a proven stack or package-global storage location", operation)
	}
	pointer, ok := analysis.PointerAtIR(address, call)
	if !ok || !atomicAddressAligned(pointer, storageType, analysis.Sizes) {
		return atomicCallPlan{}, FormatError("sync/atomic.%s requires a fixed, correctly aligned storage address", operation)
	}
	if shared {
		if !isTypedSyncAtomicMethodObject(callee) {
			return atomicCallPlan{}, FormatError("sync/atomic.%s shared package storage requires a sync/atomic typed value", operation)
		}
		location, found := analysis.Globals.Address(pointer.Global)
		if !found || location.Section == ".rodata" {
			return atomicCallPlan{}, FormatError("sync/atomic.%s requires writable package-global storage", operation)
		}
	}
	signature, ok := callee.Type().(*types.Signature)
	if !ok {
		return atomicCallPlan{}, FormatError("sync/atomic.%s has no checked function signature", operation)
	}
	if err := validateAtomicArgumentsIR(operation, analysis.IrFunction, arguments, valueType, signature.Results()); err != nil {
		return atomicCallPlan{}, err
	}
	return atomicCallPlan{
		operation: operation, address: address.ID, addressDelta: addressDelta,
		storageType: storageType, valueType: valueType,
		arguments: append([]ValueID(nil), arguments[1:]...), width: width, shared: shared,
	}, nil
}

func atomicCallObject(call *CallCommonIR) *types.Func {
	if call == nil {
		return nil
	}
	if call.StaticExt != nil {
		return call.StaticExt.Object
	}
	if call.StaticCallee != nil {
		return call.StaticCallee.Object
	}
	return nil
}

func syncAtomicOperationObject(object *types.Func) (atomicOperationName, bool) {
	if object == nil || object.Pkg() == nil || object.Pkg().Path() != "sync/atomic" {
		return "", false
	}
	signature, ok := object.Type().(*types.Signature)
	if !ok {
		return "", false
	}
	if receiver := signature.Recv(); receiver != nil {
		typ := types.Unalias(receiver.Type())
		if pointer, ok := typ.(*types.Pointer); ok {
			typ = types.Unalias(pointer.Elem())
		}
		named, ok := typ.(*types.Named)
		if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync/atomic" {
			return "", false
		}
		if named.Obj().Name() == "Pointer" {
			return "", false
		}
		return atomicOperationByName(object.Name())
	}
	for _, operation := range [...]atomicOperationName{atomicCompareAndSwap, atomicAdd, atomicAnd, atomicOr, atomicLoad, atomicStore, atomicSwap} {
		name := object.Name()
		if len(name) < len(operation) || name[:len(operation)] != string(operation) {
			continue
		}
		if _, ok := atomicFunctionTypes[name[len(operation):]]; ok {
			return operation, true
		}
	}
	return "", false
}

func isTypedSyncAtomicMethodObject(callee *types.Func) bool {
	if callee == nil {
		return false
	}
	signature, ok := callee.Type().(*types.Signature)
	if !ok || signature.Recv() == nil {
		return false
	}
	receiver := types.Unalias(signature.Recv().Type())
	if pointer, ok := receiver.(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	named, ok := receiver.(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync/atomic" {
		return false
	}
	switch named.Obj().Name() {
	case "Int32", "Int64", "Uint32", "Uint64", "Bool":
		return true
	default:
		return false
	}
}

func atomicAddressAligned(pointer pointerFactIR, storageType types.Type, sizes types.Sizes) bool {
	if storageType == nil || sizes == nil || pointer.Offset.Min == nil || pointer.Offset.Max == nil ||
		pointer.Offset.Min.Cmp(pointer.Offset.Max) != 0 {
		return false
	}
	required := sizes.Alignof(storageType)
	return required > 0 && pointer.Alignment >= int(required)
}

func atomicStorageIR(callee *types.Func, addressType types.Type, sizes types.Sizes) (storageType, valueType types.Type, delta int64, err error) {
	if callee == nil || addressType == nil || sizes == nil {
		return nil, nil, 0, FormatError("sync/atomic operation has no typed storage")
	}
	pointer, ok := types.Unalias(addressType).Underlying().(*types.Pointer)
	if !ok {
		return nil, nil, 0, FormatError("sync/atomic.%s requires a pointer to scalar storage", callee.Name())
	}
	element := types.Unalias(pointer.Elem())
	named, ok := element.(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync/atomic" {
		return element, element, 0, nil
	}
	if named.Obj().Name() != "Bool" && named.Obj().Name() != "Int32" && named.Obj().Name() != "Int64" &&
		named.Obj().Name() != "Uint32" && named.Obj().Name() != "Uint64" && named.Obj().Name() != "Uintptr" {
		return nil, nil, 0, FormatError("sync/atomic.%s receiver %s is outside the scalar local subset", callee.Name(), named.Obj().Name())
	}
	structure, ok := named.Underlying().(*types.Struct)
	if !ok {
		return nil, nil, 0, FormatError("sync/atomic.%s receiver has no scalar representation", callee.Name())
	}
	fields := structFields(structure)
	for index, field := range fields {
		if field.Name() != "v" {
			continue
		}
		storageType = types.Unalias(field.Type())
		delta = sizes.Offsetsof(fields)[index]
		if named.Obj().Name() == "Bool" {
			valueType = types.Typ[types.Bool]
		} else {
			valueType = storageType
		}
		return storageType, valueType, delta, nil
	}
	return nil, nil, 0, FormatError("sync/atomic.%s receiver has no recognized value field", callee.Name())
}

func validateAtomicArgumentsIR(operation atomicOperationName, function *FunctionIR, arguments []ValueID, valueType types.Type, results *types.Tuple) error {
	var wantArguments int
	switch operation {
	case atomicLoad:
		wantArguments = 0
	case atomicAdd, atomicAnd, atomicOr, atomicStore, atomicSwap:
		wantArguments = 1
	case atomicCompareAndSwap:
		wantArguments = 2
	default:
		return FormatError("sync/atomic.%s has no local scalar lowering", operation)
	}
	if len(arguments)-1 != wantArguments {
		return FormatError("sync/atomic.%s has %d value operands; local lowering requires %d", operation, len(arguments)-1, wantArguments)
	}
	for index, argumentID := range arguments[1:] {
		argument := function.Value(argumentID)
		if argument == nil || !types.AssignableTo(argument.Type, valueType) {
			var actual types.Type
			if argument != nil {
				actual = argument.Type
			}
			return FormatError("sync/atomic.%s operand %d has type %s; want %s", operation, index+1, actual, valueType)
		}
	}
	if operation == atomicStore {
		if results != nil && results.Len() != 0 {
			return FormatError("sync/atomic.Store must not return a value")
		}
		return nil
	}
	if results == nil {
		return FormatError("sync/atomic.%s has no result signature", operation)
	}
	if results.Len() != 1 {
		return FormatError("sync/atomic.%s must return exactly one value", operation)
	}
	resultType := results.At(0).Type()
	switch operation {
	case atomicLoad, atomicAdd, atomicAnd, atomicOr, atomicSwap:
		if !types.Identical(types.Unalias(resultType), types.Unalias(valueType)) {
			return FormatError("sync/atomic.%s result type %s does not match storage type %s", operation, resultType, valueType)
		}
	case atomicCompareAndSwap:
		if !isBool(resultType) {
			return FormatError("sync/atomic.CompareAndSwap result must be bool")
		}
	}
	return nil
}

func atomicOperationByName(name string) (atomicOperationName, bool) {
	switch atomicOperationName(name) {
	case atomicAdd, atomicAnd, atomicOr, atomicCompareAndSwap, atomicLoad, atomicStore, atomicSwap:
		return atomicOperationName(name), true
	default:
		return "", false
	}
}

func (b *backend) lowerAtomicCall(call *InstructionIR) error {
	plan, err := planAtomicCallIR(call, b.analysis)
	if err != nil {
		return err
	}
	if plan.shared {
		return b.lowerSharedAtomicCall(call, plan)
	}
	width := asm.Word
	if plan.width == 8 {
		width = asm.DWord
	}
	if err := b.loadIR(plan.address, asm.R1); err != nil {
		return err
	}
	if plan.addressDelta != 0 {
		b.emit(asm.Add.Imm(asm.R1, int32(plan.addressDelta)))
	}
	load := func(register asm.Register) {
		b.emit(asm.LoadMem(register, asm.R1, 0, width))
		b.normalize(register, plan.storageType)
	}
	store := func(register asm.Register) {
		b.normalize(register, plan.storageType)
		b.emit(asm.StoreMem(asm.R1, 0, register, width))
	}
	loadArgument := func(index int, register asm.Register) error {
		if index < 0 || index >= len(plan.arguments) {
			return FormatError("sync/atomic.%s lost operand %d during lowering", plan.operation, index+1)
		}
		if err := b.loadIR(plan.arguments[index], register); err != nil {
			return err
		}
		b.normalize(register, plan.valueType)
		return nil
	}
	switch plan.operation {
	case atomicLoad:
		load(asm.R0)
		b.normalize(asm.R0, plan.valueType)
		return b.storeIR(call.ID, asm.R0)
	case atomicStore:
		if err := loadArgument(0, asm.R2); err != nil {
			return err
		}
		store(asm.R2)
	case atomicAdd:
		load(asm.R0)
		if err := loadArgument(0, asm.R2); err != nil {
			return err
		}
		if plan.width == 4 {
			b.emit(asm.Add.Reg32(asm.R0, asm.R2))
		} else {
			b.emit(asm.Add.Reg(asm.R0, asm.R2))
		}
		store(asm.R0)
		b.normalize(asm.R0, plan.valueType)
		return b.storeIR(call.ID, asm.R0)
	case atomicAnd, atomicOr:
		load(asm.R0)
		b.emit(asm.Mov.Reg(asm.R3, asm.R0))
		if err := loadArgument(0, asm.R2); err != nil {
			return err
		}
		switch {
		case plan.operation == atomicAnd && plan.width == 4:
			b.emit(asm.And.Reg32(asm.R0, asm.R2))
		case plan.operation == atomicAnd:
			b.emit(asm.And.Reg(asm.R0, asm.R2))
		case plan.width == 4:
			b.emit(asm.Or.Reg32(asm.R0, asm.R2))
		default:
			b.emit(asm.Or.Reg(asm.R0, asm.R2))
		}
		store(asm.R0)
		b.normalize(asm.R3, plan.valueType)
		return b.storeIR(call.ID, asm.R3)
	case atomicSwap:
		load(asm.R0)
		if err := loadArgument(0, asm.R2); err != nil {
			return err
		}
		store(asm.R2)
		b.normalize(asm.R0, plan.valueType)
		return b.storeIR(call.ID, asm.R0)
	case atomicCompareAndSwap:
		load(asm.R0)
		if err := loadArgument(0, asm.R2); err != nil {
			return err
		}
		matched := b.newLabel("atomic_cas_match")
		done := b.newLabel("atomic_cas_done")
		if plan.width == 4 {
			b.emit(asm.JEq.Reg32(asm.R0, asm.R2, matched), asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(done))
		} else {
			b.emit(asm.JEq.Reg(asm.R0, asm.R2, matched), asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(done))
		}
		b.mark(matched)
		if err := loadArgument(1, asm.R3); err != nil {
			return err
		}
		store(asm.R3)
		b.emit(asm.Mov.Imm(asm.R0, 1))
		b.mark(done)
		return b.storeIR(call.ID, asm.R0)
	default:
		return FormatError("sync/atomic.%s has no local lowering", plan.operation)
	}
	return nil
}

func (b *backend) lowerSharedAtomicCall(call *InstructionIR, plan atomicCallPlan) error {
	width := asm.Word
	if plan.width == 8 {
		width = asm.DWord
	}
	if err := b.loadIR(plan.address, asm.R1); err != nil {
		return err
	}
	if plan.addressDelta != 0 {
		b.emit(asm.Add.Imm(asm.R1, int32(plan.addressDelta)))
	}
	loadArgument := func(index int, register asm.Register) error {
		if index < 0 || index >= len(plan.arguments) {
			return FormatError("sync/atomic.%s lost operand %d during lowering", plan.operation, index+1)
		}
		if err := b.loadIR(plan.arguments[index], register); err != nil {
			return err
		}
		b.normalize(register, plan.valueType)
		return nil
	}
	storeResult := func(register asm.Register) error {
		b.normalize(register, plan.valueType)
		return b.storeIR(call.ID, register)
	}
	load := func() {
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, width))
		b.normalize(asm.R0, plan.storageType)
	}
	switch plan.operation {
	case atomicLoad:
		load()
		return storeResult(asm.R0)
	case atomicStore:
		if err := loadArgument(0, asm.R2); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R2, width))
	case atomicAdd:
		if err := loadArgument(0, asm.R2); err != nil {
			return err
		}
		if !atomicCallResultUsed(b, call) {
			b.emit(asm.StoreXAdd(asm.R1, asm.R2, width))
			return nil
		}
		b.emit(asm.Mov.Reg(asm.R3, asm.R2), asm.FetchAdd.Mem(asm.R1, asm.R2, width, 0))
		if plan.width == 4 {
			b.emit(asm.Add.Reg32(asm.R2, asm.R3))
		} else {
			b.emit(asm.Add.Reg(asm.R2, asm.R3))
		}
		return storeResult(asm.R2)
	case atomicAnd, atomicOr:
		if err := loadArgument(0, asm.R2); err != nil {
			return err
		}
		operation := asm.FetchAnd
		if plan.operation == atomicOr {
			operation = asm.FetchOr
		}
		b.emit(operation.Mem(asm.R1, asm.R2, width, 0))
		return storeResult(asm.R2)
	case atomicSwap:
		if err := loadArgument(0, asm.R2); err != nil {
			return err
		}
		b.emit(asm.Xchg.Mem(asm.R1, asm.R2, width, 0))
		return storeResult(asm.R2)
	case atomicCompareAndSwap:
		if err := loadArgument(0, asm.R0); err != nil {
			return err
		}
		b.emit(asm.Mov.Reg(asm.R2, asm.R0))
		if err := loadArgument(1, asm.R3); err != nil {
			return err
		}
		b.emit(asm.CmpXchg.Mem(asm.R1, asm.R3, width, 0))
		failed := b.newLabel("atomic_global_cas_failed")
		done := b.newLabel("atomic_global_cas_done")
		b.emit(asm.JNE.Reg(asm.R0, asm.R2, failed), asm.Mov.Imm(asm.R0, 1), asm.Ja.Label(done))
		b.mark(failed)
		b.emit(asm.Mov.Imm(asm.R0, 0))
		b.mark(done)
		return b.storeIR(call.ID, asm.R0)
	default:
		return FormatError("sync/atomic.%s has no package-global lowering", plan.operation)
	}
	return nil
}

func atomicCallResultUsed(backend *backend, call *InstructionIR) bool {
	if backend == nil || call == nil || call.ID == NoValue {
		return false
	}
	result := backend.irValue(call.ID)
	return result != nil && len(result.Users) != 0
}

func syncAtomicOperationExternal(function *ExternalFunc) (atomicOperationName, bool) {
	if function == nil {
		return "", false
	}
	return syncAtomicOperationObject(function.Object)
}


// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Standard library lowering
//
// The standard library frontend recognizes selected functions by their resolved package
// and object identity. Each lowering is bounded by fixed layout and verifier
// constraints, and is chosen only when its behavior matches the Go contract for the
// values used by the BPF program.
//
// # Built-in functions
//
//	// min and max: fixed-width integers, bounded strings, or float32 / float64 of one width
//	m := min(a, b)
//
//	// copy and clear: local fixed-backed slices of pointer-free elements
//	copied := copy(dst[:], src[:])
//	clear(dst[:])
//
//	// new(T) vs new(x): non-escaping local storage
//	pZero := new(PacketMeta) // zeroed on every execution, including in loops
//	pCopy := new(meta)       // evaluates meta once and copies without aliasing
//
//	// unsafe queries: compile-time Go source type layout
//	sz := unsafe.Sizeof(PacketMeta{})
//	al := unsafe.Alignof(PacketMeta{})
//	off := unsafe.Offsetof(PacketMeta{}.Proto)
//
// The compiler keeps non-escaping locals on the BPF stack when the frame fits. It can
// promote larger locals to a hidden per-CPU scratch map. A promoted pointer cannot
// escape its function or be used across concurrent re-entry.
//
// Floating-point min and max propagate NaN, prefer -0 for min and +0 for
// max, and preserve the first argument on equal nonzero values. copy([]byte, string)
// and clear on maps are rejected. An unsafe.Alignof operand with a
// compile-time-known type size is not evaluated at run time.
//
// # Structured logging with log/slog
//
// Reachable calls to [slog.Debug], [slog.Info], [slog.Warn], [slog.Error], and
// [slog.LogAttrs] use a compiler-generated ring buffer. Messages, attribute keys,
// source locations, and group
// names are stored in the generated userspace schema; kernel records carry only
// fixed-size dynamic values. Supported attributes include booleans, integer scalars,
// durations, [netip.Addr], [netip.AddrPort], [ruraq.Comm], [syscall.Errno], bounded
// strings, and nested [slog.Group] values. Messages and keys must be compile-time
// constants. Dynamic strings and each record are statically bounded; records over 4096
// bytes are rejected. Raw byte slices and arbitrary structs are not encodable.
//
//	//ruraq:section cgroup/connect4
//	func GuardConnect(c *ruraq.SockAddr) bool {
//		slog.Info("blocked connect", "dst", c.AddrPort(), "pid", c.PID())
//		return false
//	}
//
// The minimum log level is stored in the .rodata variable ruraq_slog_level and
// defaults to [slog.LevelInfo] (zero). Override it before loading through the
// standard cilium/ebpf CollectionSpec.Variables API (spec.Variables["ruraq_slog_level"].Set).
// A level guard skips disabled sites; the verifier is free to simplify constant
// branches, but the BPF ABI does not promise dead-code elimination. Generated
// LogReader.All and Copy decode records into standard [slog.Record] values. Copy
// honors [slog.Handler.Enabled] and uses short reader deadlines to observe context
// cancellation without starting a goroutine. Call Dropped to read the cumulative
// ring-buffer-full counter and Close to release the reader.
//
// Programs without reachable log/slog calls emit no logging maps or reader bindings.
// Native go test calls the real standard-library logger.
package internal

import (
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"math/big"
	"net/netip"
	"path/filepath"
	"sort"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

type binaryEndianOperation struct {
	width int
	big   bool
	write bool
}

func isEncodingBinaryFunction(function *ExternalFunc) bool {
	return isExternalPackageFunction(function, "encoding/binary")
}

func resolveBinaryEndianOperation(function *ExternalFunc) (binaryEndianOperation, bool) {
	return resolveBinaryEndianOperationIR(function)
}

func resolveBinaryEndianOperationIR(function *ExternalFunc) (binaryEndianOperation, bool) {
	if !isExternalPackageFunction(function, "encoding/binary") {
		return binaryEndianOperation{}, false
	}
	object := function.Object
	if object == nil {
		return binaryEndianOperation{}, false
	}
	signature, ok := object.Type().(*types.Signature)
	if !ok || signature.Recv() == nil {
		return binaryEndianOperation{}, false
	}
	receiver, ok := types.Unalias(signature.Recv().Type()).(*types.Named)
	if !ok || receiver.Obj().Pkg() == nil || receiver.Obj().Pkg().Path() != "encoding/binary" {
		return binaryEndianOperation{}, false
	}
	underlying, ok := receiver.Underlying().(*types.Struct)
	if !ok || underlying.NumFields() != 0 {
		return binaryEndianOperation{}, false
	}
	operation := binaryEndianOperation{big: receiver.Obj().Name() == "bigEndian"}
	if receiver.Obj().Name() != "littleEndian" && receiver.Obj().Name() != "bigEndian" {
		return binaryEndianOperation{}, false
	}
	name := object.Name()
	if len(name) > 3 && name[:3] == "Put" {
		operation.write = true
		name = name[3:]
	}
	switch name {
	case "Uint16":
		operation.width = 2
	case "Uint32":
		operation.width = 4
	case "Uint64":
		operation.width = 8
	default:
		return binaryEndianOperation{}, false
	}
	wantParams, wantResults := 1, 1
	if operation.write {
		wantParams, wantResults = 2, 0
	}
	if signature.Params().Len() != wantParams || signature.Results().Len() != wantResults || !isByteSliceType(signature.Params().At(0).Type()) {
		return binaryEndianOperation{}, false
	}
	valueType := types.Typ[types.Uint16]
	resultType := valueType
	switch operation.width {
	case 4:
		valueType, resultType = types.Typ[types.Uint32], types.Typ[types.Uint32]
	case 8:
		valueType, resultType = types.Typ[types.Uint64], types.Typ[types.Uint64]
	}
	if operation.write {
		if !types.Identical(types.Unalias(signature.Params().At(1).Type()), valueType) {
			return binaryEndianOperation{}, false
		}
	} else if !types.Identical(types.Unalias(signature.Results().At(0).Type()), resultType) {
		return binaryEndianOperation{}, false
	}
	return operation, true
}

func externalFunctionFromIR(function *FunctionIR) *ExternalFunc {
	if function == nil {
		return nil
	}
	return &ExternalFunc{
		PkgPath: function.PkgPath, Name: function.Name, RelName: function.RelName,
		Signature: function.Signature, Object: function.Object,
		TypeArgs: append([]types.Type(nil), function.TypeArgs...), TypeParams: function.TypeParams,
		Synthetic: function.Synthetic,
	}
}

func isExternalPackageFunction(function *ExternalFunc, packagePath string) bool {
	return function != nil && function.Object != nil && function.Object.Pkg() != nil &&
		function.PkgPath == packagePath && function.Object.Pkg().Path() == packagePath
}

func callArgumentValue(call *InstructionIR, index int) *ValueIR {
	if call == nil || call.Call == nil || call.Block == nil || call.Block.Function == nil || index < 0 || index >= len(call.Call.Args) {
		return nil
	}
	return call.Block.Function.Value(call.Call.Args[index])
}

func validateBinaryEndianCall(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil || call.Block == nil || call.Block.Function == nil {
		return FormatError("encoding/binary call has no static declaration")
	}
	function := call.Call.ExternalFunction()
	if function == nil {
		return FormatError("encoding/binary call has no static declaration")
	}
	operation, ok := resolveBinaryEndianOperation(function)
	if !ok {
		return FormatError("encoding/binary.%s is outside the supported fixed-width endian subset", function.Name)
	}
	wantArgs := 2
	if operation.write {
		wantArgs = 3
	}
	if len(call.Call.Args) != wantArgs {
		return FormatError("encoding/binary.%s has %d arguments; want %d", function.Name, len(call.Call.Args), wantArgs)
	}
	signature := function.Signature
	if signature == nil || signature.Recv() == nil {
		return FormatError("encoding/binary.%s has no checked receiver signature", function.Name)
	}
	argument := func(index int) *ValueIR { return call.Block.Function.Value(call.Call.Args[index]) }
	receiver, buffer := argument(0), argument(1)
	if receiver == nil || buffer == nil || !types.AssignableTo(receiver.Type, signature.Recv().Type()) ||
		!isByteSliceType(buffer.Type) || !types.AssignableTo(buffer.Type, signature.Params().At(0).Type()) {
		return FormatError("encoding/binary.%s has an invalid receiver or byte slice", function.Name)
	}
	if operation.write {
		value := argument(2)
		if value == nil || !types.AssignableTo(value.Type, signature.Params().At(1).Type()) {
			return FormatError("encoding/binary.%s value is not assignable to %s", function.Name, signature.Params().At(1).Type())
		}
	} else if !types.Identical(types.Unalias(call.Type), types.Unalias(signature.Results().At(0).Type())) {
		return FormatError("encoding/binary.%s result type does not match its declaration", function.Name)
	}
	if analysis != nil {
		if view, packet := analysis.packetViewForIR(buffer.ID); packet {
			if !analysis.packetValueCoversIR(buffer.ID, call, int64(operation.width)) || operation.write && view.region == regionPacketRO {
				return FormatError("invalid packet access")
			}
			return nil
		}
	}
	length, bounded := boundedByteSliceLength(buffer, analysis)
	if !bounded || length < int64(operation.width) || !byteSliceBackingIsProven(buffer, analysis) {
		return FormatError("encoding/binary.%s requires a fixed, live byte slice with at least %d bytes", function.Name, operation.width)
	}
	if operation.write && !hasAddressPointerIR(analysis, buffer, call, int64(operation.width)) {
		return FormatError("encoding/binary.%s requires writable, in-bounds byte storage", function.Name)
	}
	return nil
}

func hasAddressPointerIR(analysis *functionAnalysis, value *ValueIR, instruction *InstructionIR, accessSize int64) bool {
	return analysis != nil && analysis.hasAddressPointerIR(value, instruction, accessSize)
}

func (b *backend) lowerBinaryEndianCallIR(call *InstructionIR, expected binaryEndianOperation) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil || b.irFunction == nil {
		return FormatError("encoding/binary call is missing from module IR")
	}
	operation, ok := resolveBinaryEndianOperation(call.Call.ExternalFunction())
	if !ok || operation != expected {
		return FormatError("encoding/binary call does not match its planned operation")
	}
	if err := validateBinaryEndianCall(call, b.analysis); err != nil {
		return err
	}
	buffer := b.irFunction.Value(call.Call.Args[1])
	if buffer == nil {
		return FormatError("encoding/binary call has an invalid buffer")
	}
	if _, packet := b.analysis.packetViewForIR(buffer.ID); packet {
		size := asmSize(operation.width)
		order := asm.LE
		if operation.big {
			order = asm.BE
		}
		if err := b.loadIR(buffer.ID, asm.R2); err != nil {
			return err
		}
		if operation.write {
			if err := b.loadIR(call.Call.Args[2], asm.R0); err != nil {
				return err
			}
			b.emit(asm.HostTo(order, asm.R0, size), asm.StoreMem(asm.R2, 0, asm.R0, size))
			return nil
		}
		b.emit(asm.LoadMem(asm.R0, asm.R2, 0, size), asm.HostTo(order, asm.R0, size))
		return b.storeIR(call.ID, asm.R0)
	}
	if err := b.loadIR(buffer.ID, asm.R1); err != nil {
		return err
	}
	if operation.write {
		value := b.irFunction.Value(call.Call.Args[2])
		if value == nil {
			return FormatError("encoding/binary call has an invalid value")
		}
		if err := b.loadIR(value.ID, asm.R2); err != nil {
			return err
		}
		b.normalize(asm.R2, value.Type)
		for index := 0; index < operation.width; index++ {
			shift := index * 8
			if operation.big {
				shift = (operation.width - index - 1) * 8
			}
			b.emit(asm.Mov.Reg(asm.R0, asm.R2))
			if shift != 0 {
				b.emit(asm.RSh.Imm(asm.R0, int32(shift)))
			}
			b.emit(asm.And.Imm(asm.R0, 0xff), asm.StoreMem(asm.R1, int16(index), asm.R0, asm.Byte))
		}
		return nil
	}
	b.emit(asm.Mov.Imm(asm.R2, 0))
	for index := 0; index < operation.width; index++ {
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(index), asm.Byte))
		shift := index * 8
		if operation.big {
			shift = (operation.width - index - 1) * 8
		}
		if shift != 0 {
			b.emit(asm.LSh.Imm(asm.R0, int32(shift)))
		}
		b.emit(asm.Or.Reg(asm.R2, asm.R0))
	}
	b.normalize(asm.R2, call.Type)
	return b.storeIR(call.ID, asm.R2)
}

type byteSliceOperation uint8

const (
	byteSliceEqual byteSliceOperation = iota + 1
	byteSliceCompare
	byteSliceIndexByte
	byteSliceLastIndexByte
	byteSlicePrefix
	byteSliceSuffix
	byteSliceContains
	byteSliceTrim
	byteSliceCutPrefix
	byteSliceCutSuffix
)

func isBytesFunction(function *ExternalFunc) bool {
	return isBytesFunctionIR(function)
}

func isStringsFunction(function *ExternalFunc) bool {
	return isStringsFunctionIR(function)
}

func isBytesFunctionIR(function *ExternalFunc) bool {
	return isExternalPackageFunction(function, "bytes")
}

func isStringsFunctionIR(function *ExternalFunc) bool {
	return isExternalPackageFunction(function, "strings")
}

func resolveStringSequenceOperation(function *ExternalFunc) (byteSliceOperation, bool) {
	return resolveStringSequenceOperationIR(function)
}

func resolveStringSequenceOperationIR(function *ExternalFunc) (byteSliceOperation, bool) {
	if !isExternalPackageFunction(function, "strings") {
		return 0, false
	}
	object := function.Object
	if object == nil {
		return 0, false
	}
	signature, ok := object.Type().(*types.Signature)
	if !ok || signature.Recv() != nil || signature.Params().Len() != 2 ||
		!isStringType(signature.Params().At(0).Type()) {
		return 0, false
	}
	switch object.Name() {
	case "CutPrefix", "CutSuffix":
		if signature.Results().Len() != 2 || !isStringType(signature.Params().At(1).Type()) ||
			!isStringType(signature.Results().At(0).Type()) || !isBool(signature.Results().At(1).Type()) {
			return 0, false
		}
		if object.Name() == "CutPrefix" {
			return byteSliceCutPrefix, true
		}
		return byteSliceCutSuffix, true
	}
	if signature.Results().Len() != 1 {
		return 0, false
	}
	switch object.Name() {
	case "HasPrefix":
		return byteSlicePrefix, isStringType(signature.Params().At(1).Type()) && isBool(signature.Results().At(0).Type())
	case "HasSuffix":
		return byteSliceSuffix, isStringType(signature.Params().At(1).Type()) && isBool(signature.Results().At(0).Type())
	case "Contains":
		return byteSliceContains, isStringType(signature.Params().At(1).Type()) && isBool(signature.Results().At(0).Type())
	case "IndexByte":
		return byteSliceIndexByte, isByteType(signature.Params().At(1).Type()) && isInteger(signature.Results().At(0).Type())
	default:
		return 0, false
	}
}

func validateStringSequenceCall(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil || call.Block == nil || call.Block.Function == nil {
		return FormatError("strings call is missing from module IR")
	}
	function := call.Call.ExternalFunction()
	operation, ok := resolveStringSequenceOperation(function)
	if !ok {
		return FormatError("strings call has no supported static declaration")
	}
	if len(call.Call.Args) != 2 {
		return FormatError("strings.%s has %d arguments; want 2", function.Name, len(call.Call.Args))
	}
	for index, id := range call.Call.Args {
		argument := call.Block.Function.Value(id)
		if argument == nil {
			return FormatError("strings call has an invalid IR operand")
		}
		if index == 1 && operation == byteSliceIndexByte {
			if !isByteType(argument.Type) {
				return FormatError("strings.IndexByte character has type %s; want byte", argument.Type)
			}
			continue
		}
		if !isStringType(argument.Type) {
			return FormatError("strings.%s argument %d has type %s; want string", function.Name, index+1, argument.Type)
		}
		maximum, bounded := boundedStringLengthIR(argument, analysis, make(map[*ValueIR]bool))
		if !bounded || maximum < 0 || maximum > maxStackBytes {
			return FormatError("strings.%s argument %d has no fixed, live string bound", function.Name, index+1)
		}
	}
	signature := call.Call.Signature()
	if signature == nil {
		return FormatError("strings call has no checked signature")
	}
	if operation == byteSliceCutPrefix || operation == byteSliceCutSuffix {
		results := signature.Results()
		if results.Len() != 2 || !isStringType(results.At(0).Type()) || !isBool(results.At(1).Type()) {
			return FormatError("strings.%s must return (string, bool)", function.Name)
		}
	} else if operation == byteSliceIndexByte {
		if !isInteger(call.Type) {
			return FormatError("strings.IndexByte result has type %s; want int", call.Type)
		}
	} else if !isBool(call.Type) {
		return FormatError("strings.%s result has type %s; want bool", function.Name, call.Type)
	}
	return nil
}

func validateStringSequenceCallIR(call *InstructionIR, analysis *functionAnalysis) error {
	return validateStringSequenceCall(call, analysis)
}

func (b *backend) lowerStdlibStringSequenceCallIR(call *InstructionIR, expected byteSliceOperation) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil || len(call.Call.Args) != 2 || b.irFunction == nil {
		return FormatError("strings call is missing from module IR")
	}
	operation, ok := resolveStringSequenceOperation(call.Call.ExternalFunction())
	if !ok || operation != expected {
		return FormatError("strings call does not match its planned operation")
	}
	if err := validateStringSequenceCall(call, b.analysis); err != nil {
		return err
	}
	left := b.irFunction.Value(call.Call.Args[0])
	right := b.irFunction.Value(call.Call.Args[1])
	if left == nil || right == nil {
		return FormatError("strings call has an invalid IR operand")
	}
	maximum, _ := boundedStringLengthIR(left, b.analysis, make(map[*ValueIR]bool))
	needleMaximum := int64(0)
	if operation != byteSliceIndexByte {
		needleMaximum, _ = boundedStringLengthIR(right, b.analysis, make(map[*ValueIR]bool))
	}
	if operation == byteSliceCutPrefix || operation == byteSliceCutSuffix {
		return b.lowerSequenceCut(call, operation, maximum, needleMaximum)
	}
	if operation == byteSliceIndexByte {
		return b.lowerByteSearch(call, maximum, false)
	}
	return b.lowerByteMatch(call, operation, maximum, needleMaximum)
}

func (b *backend) loadByteSequenceLength(value *ValueIR, register asm.Register) error {
	if value == nil {
		return FormatError("byte sequence is missing from module IR")
	}
	if isStringType(value.Type) {
		return b.loadStringLength(value, register)
	}
	// Fixed-backed slices such as array[1:] have an exact length in the MIR
	// and need no separately allocated runtime descriptor.
	if b.irFunction != nil {
		if layout, ok := staticSliceLayoutOfIR(b.irFunction, value, make(map[ValueID]bool)); ok {
			b.emit(asm.LoadImm(register, layout.length, asm.DWord))
			return nil
		}
	}
	return b.loadSliceLengthIR(value, register)
}

func resolveByteSliceOperation(function *ExternalFunc) (byteSliceOperation, bool) {
	return resolveByteSliceOperationIR(function)
}

func resolveByteSliceOperationIR(function *ExternalFunc) (byteSliceOperation, bool) {
	if !isExternalPackageFunction(function, "bytes") {
		return 0, false
	}
	object := function.Object
	if object == nil {
		return 0, false
	}
	signature, ok := object.Type().(*types.Signature)
	if !ok || signature.Recv() != nil || signature.Params().Len() != 2 {
		return 0, false
	}
	if object.Name() == "CutPrefix" || object.Name() == "CutSuffix" {
		if signature.Results().Len() != 2 || !isByteSliceType(signature.Params().At(0).Type()) ||
			!isByteSliceType(signature.Params().At(1).Type()) || !isByteSliceType(signature.Results().At(0).Type()) ||
			!isBool(signature.Results().At(1).Type()) {
			return 0, false
		}
		if object.Name() == "CutPrefix" {
			return byteSliceCutPrefix, true
		}
		return byteSliceCutSuffix, true
	}
	if signature.Results().Len() != 1 {
		return 0, false
	}
	switch object.Name() {
	case "HasPrefix":
		return byteSlicePrefix, true
	case "HasSuffix":
		return byteSliceSuffix, true
	case "Contains":
		return byteSliceContains, true
	case "TrimRight":
		return byteSliceTrim, true
	case "IndexByte":
		return byteSliceIndexByte, true
	case "LastIndexByte":
		return byteSliceLastIndexByte, true
	}
	for index := range 2 {
		if !isByteSliceType(signature.Params().At(index).Type()) {
			return 0, false
		}
	}
	switch object.Name() {
	case "Equal":
		if types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Typ[types.Bool]) {
			return byteSliceEqual, true
		}
	case "Compare":
		if types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Typ[types.Int]) {
			return byteSliceCompare, true
		}
	}
	return 0, false
}

func isByteSliceType(typ types.Type) bool {
	slice, ok := types.Unalias(typ).Underlying().(*types.Slice)
	return ok && isByteType(slice.Elem())
}

func validateByteSliceCall(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil {
		return FormatError("bytes call has no static declaration")
	}
	function := call.Call.ExternalFunction()
	if function == nil {
		return FormatError("bytes call has no static declaration")
	}
	operation, ok := resolveByteSliceOperation(function)
	if !ok {
		return FormatError("bytes.%s is outside the supported slice comparison subset", function.Name)
	}
	if len(call.Call.Args) != 2 {
		return FormatError("bytes.%s has %d arguments; want 2", function.Name, len(call.Call.Args))
	}
	if call.Block == nil || call.Block.Function == nil {
		return FormatError("bytes call has no owning function in module IR")
	}
	for index, id := range call.Call.Args {
		argument := call.Block.Function.Value(id)
		if argument == nil {
			return FormatError("bytes call has an invalid IR operand")
		}
		if index == 1 && operation == byteSliceTrim {
			if _, ok := asciiCutset(argument); !ok {
				return FormatError("bytes.TrimRight requires a constant ASCII cutset")
			}
			continue
		}
		if index == 1 && (operation == byteSliceIndexByte || operation == byteSliceLastIndexByte) {
			continue
		}
		parameter := function.Signature.Params().At(index).Type()
		if !isByteSliceType(argument.Type) || !types.AssignableTo(argument.Type, parameter) {
			return FormatError("bytes.%s argument %d is not assignable to []byte", function.Name, index+1)
		}
		if _, bounded := boundedByteSliceLength(argument, analysis); !bounded {
			return FormatError("bytes.%s argument %d has no statically bounded length", function.Name, index+1)
		}
		if !byteSliceBackingIsProven(argument, analysis) {
			return FormatError("bytes.%s argument %d has no fixed, live backing proof", function.Name, index+1)
		}
	}
	if operation == byteSliceEqual && !types.Identical(types.Unalias(call.Type), types.Typ[types.Bool]) {
		return FormatError("bytes.Equal result is not bool")
	}
	if operation == byteSliceCompare && !types.Identical(types.Unalias(call.Type), types.Typ[types.Int]) {
		return FormatError("bytes.Compare result is not int")
	}
	if operation == byteSliceCutPrefix || operation == byteSliceCutSuffix {
		results := function.Signature.Results()
		if results.Len() != 2 || !isByteSliceType(results.At(0).Type()) || !isBool(results.At(1).Type()) {
			return FormatError("bytes.%s must return ([]byte, bool)", function.Name)
		}
	}
	if operation == byteSliceTrim {
		recordTrimRightBoundsIR(call, analysis)
	}
	return nil
}

func recordTrimRightBoundsIR(call *InstructionIR, analysis *functionAnalysis) {
	if call == nil || analysis == nil || call.Call == nil || call.Block == nil || call.Block.Function == nil ||
		len(call.Call.Args) != 2 || call.ID == NoValue {
		return
	}
	input := call.Block.Function.Value(call.Call.Args[0])
	layout, ok := staticSliceLayoutOfIR(call.Block.Function, input, make(map[ValueID]bool))
	if !ok || layout.backing == NoValue || layout.offset < 0 || layout.capacity < 0 || layout.offset > math.MaxInt64-layout.capacity {
		return
	}
	zero := exactRange(new(big.Int))
	analysis.dynamicSliceBoundsIR[call] = dynamicSliceProofIR{
		backing: layout.backing, element: layout.element, low: zero,
		length:   integerRange{min: new(big.Int), max: big.NewInt(layout.length)},
		capacity: exactRange(big.NewInt(layout.capacity)), capacityUpper: layout.capacity,
		startOffset: exactRange(big.NewInt(layout.offset)),
		backingEnd:  exactRange(big.NewInt(layout.offset + layout.capacity)),
	}
}

func boundedByteSliceLength(value *ValueIR, analysis *functionAnalysis) (int64, bool) {
	return boundedByteSliceLengthIR(value, analysis, make(map[*ValueIR]bool))
}

func (b *backend) lowerStdlibByteSliceCallIR(instruction *InstructionIR, expected byteSliceOperation) error {
	if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil || len(instruction.Call.Args) != 2 || b.irFunction == nil {
		return FormatError("bytes call is missing from module IR")
	}
	operation, ok := resolveByteSliceOperationIR(instruction.Call.ExternalFunction())
	if !ok || operation != expected {
		return FormatError("bytes call does not match its planned operation")
	}
	if err := validateByteSliceCall(instruction, b.analysis); err != nil {
		return err
	}
	left := b.irFunction.Value(instruction.Call.Args[0])
	if left == nil {
		return FormatError("bytes call has an invalid IR operand")
	}
	leftMaximum, _ := boundedByteSliceLengthIR(left, b.analysis, make(map[*ValueIR]bool))
	if operation == byteSliceCutPrefix || operation == byteSliceCutSuffix {
		right := b.irFunction.Value(instruction.Call.Args[1])
		rightMaximum, _ := boundedByteSliceLengthIR(right, b.analysis, make(map[*ValueIR]bool))
		return b.lowerSequenceCut(instruction, operation, leftMaximum, rightMaximum)
	}
	if operation == byteSliceTrim {
		return b.lowerTrimRight(instruction, leftMaximum)
	}
	if operation == byteSliceIndexByte || operation == byteSliceLastIndexByte {
		if leftMaximum < 0 || leftMaximum > maxStackBytes {
			return FormatError("byte search exceeds the bounded byte limit")
		}
		return b.lowerByteSearch(instruction, leftMaximum, operation == byteSliceLastIndexByte)
	}
	right := b.irFunction.Value(instruction.Call.Args[1])
	if right == nil {
		return FormatError("bytes call has an invalid IR operand")
	}
	rightMaximum, _ := boundedByteSliceLengthIR(right, b.analysis, make(map[*ValueIR]bool))
	if leftMaximum < 0 || rightMaximum < 0 || max(leftMaximum, rightMaximum) > maxStackBytes {
		return FormatError("bytes.%s comparison exceeds the bounded byte limit", instruction.Call.ExternalFunction().Name)
	}
	if operation == byteSlicePrefix || operation == byteSliceSuffix || operation == byteSliceContains {
		return b.lowerByteMatch(instruction, operation, leftMaximum, rightMaximum)
	}
	if operation == byteSliceEqual {
		return b.lowerByteSliceEqual(instruction, max(leftMaximum, rightMaximum))
	}
	return b.lowerByteSliceCompare(instruction, max(leftMaximum, rightMaximum))
}

func boundedByteSliceLengthIR(value *ValueIR, analysis *functionAnalysis, seen map[*ValueIR]bool) (int64, bool) {
	if value == nil {
		return 0, false
	}
	if value.IsNil() {
		if _, ok := types.Unalias(value.Type).Underlying().(*types.Slice); ok {
			return 0, true
		}
	}
	if value.Kind == ValInstr && value.Def != nil && value.Def.Operation == IROpConvert && len(value.Def.Args) == 1 {
		source := value.Function.Value(value.Def.Args[0])
		if source != nil && isStringType(source.Type) && isByteSliceType(value.Type) {
			return boundedStringLengthIR(source, analysis, make(map[*ValueIR]bool))
		}
	}
	// bytes.TrimRight returns a view of its first argument. Its runtime length
	// may shrink, but is never larger than the input's proven upper bound.
	if value.Kind == ValInstr && value.Def != nil && value.Def.Operation == IROpCall &&
		value.Def.Call != nil && len(value.Def.Call.Args) == 2 {
		operation, supported := resolveByteSliceOperationIR(value.Def.Call.ExternalFunction())
		if supported && operation == byteSliceTrim {
			return boundedByteSliceLengthIR(value.Function.Value(value.Def.Call.Args[0]), analysis, seen)
		}
	}
	// A slice phi may select among different fixed-length views of the same
	// backing array. The semantic pass records the merged MIR proof; use its
	// maximum length for verifier-bounded stdlib loops.
	if value.Kind == ValInstr && value.Def != nil && value.Def.Operation == IROpPhi && analysis != nil {
		if seen[value] {
			return 0, false
		}
		seen[value] = true
		defer delete(seen, value)
		if proof, ok := analysis.dynamicPhiSlicesIR[value.Def]; ok && proof.length.max != nil &&
			proof.length.max.IsInt64() && proof.length.max.Sign() >= 0 {
			return proof.length.max.Int64(), true
		}
		if value.Function != nil {
			maximum := int64(0)
			for _, edge := range value.Def.PhiEdges {
				length, ok := boundedByteSliceLengthIR(value.Function.Value(edge.Value), analysis, seen)
				if !ok {
					return 0, false
				}
				maximum = max(maximum, length)
			}
			if len(value.Def.PhiEdges) != 0 {
				return maximum, true
			}
		}
	}
	return boundedSliceLengthIR(value, analysis, seen)
}

func (b *backend) lowerByteSearch(call *InstructionIR, maximum int64, reverse bool) error {
	sequence, needle := callArgumentValue(call, 0), callArgumentValue(call, 1)
	if sequence == nil || needle == nil || b.irFunction == nil {
		return FormatError("byte search has invalid IR operands")
	}
	done := b.valueLabelIR(call.ID, "byte_search_done")
	if err := b.loadByteSequenceLength(sequence, asm.R2); err != nil {
		return err
	}
	if err := b.loadIR(needle.ID, asm.R3); err != nil {
		return err
	}
	if maximum > 0 {
		if err := b.loadIR(sequence.ID, asm.R4); err != nil {
			return err
		}
	}
	for i := int64(0); i < maximum; i++ {
		index := i
		if reverse {
			index = maximum - 1 - i
		}
		next := b.valueLabelIR(call.ID, fmt.Sprintf("byte_search_next_%d", index))
		b.emit(asm.JLE.Imm(asm.R2, int32(index), next),
			asm.LoadMem(asm.R1, asm.R4, int16(index), asm.Byte),
			asm.Mov.Imm(asm.R0, int32(index)), asm.JEq.Reg(asm.R1, asm.R3, done))
		b.mark(next)
	}
	b.emit(asm.Mov.Imm(asm.R0, -1))
	b.mark(done)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerByteSliceEqual(call *InstructionIR, maximum int64) error {
	left, right := callArgumentValue(call, 0), callArgumentValue(call, 1)
	if left == nil || right == nil {
		return FormatError("bytes.Equal has invalid IR operands")
	}
	unequal := b.valueLabelIR(call.ID, "bytes_equal_false")
	done := b.valueLabelIR(call.ID, "bytes_equal_done")
	if err := b.loadByteSequenceLength(left, asm.R2); err != nil {
		return err
	}
	if err := b.loadByteSequenceLength(right, asm.R3); err != nil {
		return err
	}
	b.emit(asm.JNE.Reg(asm.R2, asm.R3, unequal))
	for index := int64(0); index < maximum; index++ {
		next := b.valueLabelIR(call.ID, fmt.Sprintf("bytes_equal_next_%d", index))
		b.emit(asm.JLE.Imm(asm.R2, int32(index), next))
		if err := b.loadIR(left.ID, asm.R4); err != nil {
			return err
		}
		if err := b.loadIR(right.ID, asm.R5); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R4, int16(index), asm.Byte),
			asm.LoadMem(asm.R1, asm.R5, int16(index), asm.Byte),
			asm.JNE.Reg(asm.R0, asm.R1, unequal),
		)
		b.mark(next)
	}
	b.emit(asm.Mov.Imm(asm.R0, 1), asm.Ja.Label(done))
	b.mark(unequal)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerByteSliceCompare(call *InstructionIR, maximum int64) error {
	left, right := callArgumentValue(call, 0), callArgumentValue(call, 1)
	if left == nil || right == nil {
		return FormatError("bytes.Compare has invalid IR operands")
	}
	less := b.valueLabelIR(call.ID, "bytes_compare_less")
	greater := b.valueLabelIR(call.ID, "bytes_compare_greater")
	equal := b.valueLabelIR(call.ID, "bytes_compare_equal")
	done := b.valueLabelIR(call.ID, "bytes_compare_done")
	for index := int64(0); index < maximum; index++ {
		leftEnded := b.valueLabelIR(call.ID, fmt.Sprintf("bytes_left_ended_%d", index))
		rightEnded := b.valueLabelIR(call.ID, fmt.Sprintf("bytes_right_ended_%d", index))
		next := b.valueLabelIR(call.ID, fmt.Sprintf("bytes_compare_next_%d", index))
		if err := b.loadByteSequenceLength(left, asm.R2); err != nil {
			return err
		}
		b.emit(asm.JLE.Imm(asm.R2, int32(index), leftEnded))
		if err := b.loadByteSequenceLength(right, asm.R3); err != nil {
			return err
		}
		b.emit(asm.JLE.Imm(asm.R3, int32(index), rightEnded))
		if err := b.loadIR(left.ID, asm.R4); err != nil {
			return err
		}
		if err := b.loadIR(right.ID, asm.R5); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R4, int16(index), asm.Byte),
			asm.LoadMem(asm.R1, asm.R5, int16(index), asm.Byte),
			asm.JLT.Reg(asm.R0, asm.R1, less),
			asm.JGT.Reg(asm.R0, asm.R1, greater),
			asm.Ja.Label(next),
		)
		b.mark(leftEnded)
		if err := b.loadByteSequenceLength(right, asm.R3); err != nil {
			return err
		}
		b.emit(asm.JGT.Imm(asm.R3, int32(index), less), asm.Ja.Label(next))
		b.mark(rightEnded)
		b.emit(asm.Ja.Label(greater))
		b.mark(next)
	}
	if err := b.loadByteSequenceLength(left, asm.R2); err != nil {
		return err
	}
	if err := b.loadByteSequenceLength(right, asm.R3); err != nil {
		return err
	}
	b.emit(asm.JLT.Reg(asm.R2, asm.R3, less), asm.JGT.Reg(asm.R2, asm.R3, greater), asm.Ja.Label(equal))
	for _, result := range []struct {
		label string
		value int32
	}{{less, -1}, {greater, 1}, {equal, 0}} {
		b.mark(result.label)
		b.emit(asm.Mov.Imm(asm.R0, result.value), asm.Ja.Label(done))
	}
	b.mark(done)
	b.normalize(asm.R0, call.Type)
	return b.storeIR(call.ID, asm.R0)
}

type stdlibBitOperation uint8

const (
	stdlibLeadingZeros stdlibBitOperation = iota + 1
	stdlibTrailingZeros
	stdlibBitLength
	stdlibOnesCount
	stdlibRotateLeft
	stdlibReverse
	stdlibReverseBytes
)

type stdlibOperation struct {
	operation stdlibBitOperation
	width     int
}

func isMathBitsFunction(function *ExternalFunc) bool {
	return isMathBitsFunctionIR(function)
}

func isMathBitsFunctionIR(function *ExternalFunc) bool {
	return isExternalPackageFunction(function, "math/bits")
}

func isMathRandV2Uint32(function *ExternalFunc) bool {
	operation, ok := resolveMathRandV2Operation(function)
	return ok && operation.name == "Uint32"
}

type mathRandV2Operation struct {
	name    string
	width   int
	bounded bool
	signed  bool
}

func resolveMathRandV2Operation(function *ExternalFunc) (mathRandV2Operation, bool) {
	return resolveMathRandV2OperationIR(function)
}

func resolveMathRandV2OperationIR(function *ExternalFunc) (mathRandV2Operation, bool) {
	if function == nil || function.Signature == nil || function.Signature.Recv() != nil {
		return mathRandV2Operation{}, false
	}
	object := function.Object
	if object == nil || object.Pkg() == nil || object.Pkg().Path() != "math/rand/v2" || function.PkgPath != "math/rand/v2" {
		return mathRandV2Operation{}, false
	}
	operation := mathRandV2Operation{name: object.Name()}
	switch operation.name {
	case "Uint32":
		operation.width = 32
	case "Uint64":
		operation.width = 64
	case "IntN", "UintN":
		operation.width, operation.bounded, operation.signed = 64, true, operation.name == "IntN"
	case "Int32N", "Uint32N":
		operation.width, operation.bounded, operation.signed = 32, true, operation.name == "Int32N"
	case "Int64N", "Uint64N":
		operation.width, operation.bounded, operation.signed = 64, true, operation.name == "Int64N"
	default:
		return mathRandV2Operation{}, false
	}
	wantParams := 0
	if operation.bounded {
		wantParams = 1
	}
	if function.Signature.Params().Len() != wantParams || function.Signature.Results().Len() != 1 {
		return mathRandV2Operation{}, false
	}
	want := types.Typ[types.Uint32]
	if operation.width == 64 {
		want = types.Typ[types.Uint64]
	}
	if operation.signed {
		want = types.Typ[types.Int32]
		if operation.width == 64 {
			want = types.Typ[types.Int]
			if operation.name == "Int64N" {
				want = types.Typ[types.Int64]
			}
		}
	} else if operation.name == "UintN" {
		want = types.Typ[types.Uint]
	}
	if !types.Identical(types.Unalias(function.Signature.Results().At(0).Type()), want) {
		return mathRandV2Operation{}, false
	}
	if operation.bounded && !types.Identical(types.Unalias(function.Signature.Params().At(0).Type()), want) {
		return mathRandV2Operation{}, false
	}
	return operation, true
}

func validateMathRandV2Call(call *InstructionIR, analysis *functionAnalysis) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil || call.Block == nil || call.Block.Function == nil {
		return FormatError("math/rand/v2 call is missing from module IR")
	}
	operation, ok := resolveMathRandV2Operation(call.Call.ExternalFunction())
	if !ok {
		return FormatError("math/rand/v2 call is outside the supported random subset")
	}
	wantArgs := 0
	if operation.bounded {
		wantArgs = 1
	}
	signature := call.Call.Signature()
	if signature == nil || len(call.Call.Args) != wantArgs || !types.Identical(types.Unalias(call.Type), types.Unalias(signature.Results().At(0).Type())) {
		return FormatError("math/rand/v2.%s has an invalid signature", operation.name)
	}
	if operation.bounded {
		argument := callArgumentValue(call, 0)
		bounds := integerRange{}
		if analysis != nil && argument != nil {
			bounds = analysis.rangeBeforeIR(call, argument.ID)
		}
		if bounds.min == nil || bounds.min.Sign() <= 0 {
			return FormatError("math/rand/v2.%s bound must be statically proven positive", operation.name)
		}
	}
	return nil
}

type timeStdlibOperation uint8

const (
	timeStdlibNow timeStdlibOperation = iota + 1
	timeStdlibSince
	timeStdlibSub
	timeStdlibAdd
	timeStdlibBefore
	timeStdlibAfter
	timeStdlibEqual
	timeStdlibNanoseconds
	timeStdlibMicroseconds
	timeStdlibMilliseconds
	timeStdlibSeconds
)

func isTimeTimeType(typ types.Type) bool {
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "time" && named.Obj().Name() == "Time"
}

func isTimeDurationType(typ types.Type) bool {
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "time" && named.Obj().Name() == "Duration"
}

func resolveTimeStdlibOperation(function *ExternalFunc) (timeStdlibOperation, bool) {
	return resolveTimeStdlibOperationIR(function)
}

func resolveTimeStdlibOperationIR(function *ExternalFunc) (timeStdlibOperation, bool) {
	if !isExternalPackageFunction(function, "time") || function.Signature == nil {
		return 0, false
	}
	object := function.Object
	if object == nil {
		return 0, false
	}
	signature := function.Signature
	if signature.Recv() == nil {
		switch object.Name() {
		case "Now":
			if signature.Params().Len() == 0 && signature.Results().Len() == 1 && isTimeTimeType(signature.Results().At(0).Type()) {
				return timeStdlibNow, true
			}
		case "Since":
			if signature.Params().Len() == 1 && signature.Results().Len() == 1 && isTimeTimeType(signature.Params().At(0).Type()) && isTimeDurationType(signature.Results().At(0).Type()) {
				return timeStdlibSince, true
			}
		}
		return 0, false
	}
	receiver := signature.Recv().Type()
	if isTimeTimeType(receiver) {
		if signature.Params().Len() != 1 || signature.Results().Len() != 1 {
			return 0, false
		}
		parameter := signature.Params().At(0).Type()
		result := signature.Results().At(0).Type()
		switch object.Name() {
		case "Sub":
			if isTimeTimeType(parameter) && isTimeDurationType(result) {
				return timeStdlibSub, true
			}
		case "Add":
			if isTimeDurationType(parameter) && isTimeTimeType(result) {
				return timeStdlibAdd, true
			}
		case "Before", "After", "Equal":
			if isTimeTimeType(parameter) && types.Identical(types.Unalias(result), types.Typ[types.Bool]) {
				switch object.Name() {
				case "Before":
					return timeStdlibBefore, true
				case "After":
					return timeStdlibAfter, true
				default:
					return timeStdlibEqual, true
				}
			}
		}
	}
	if isTimeDurationType(receiver) && signature.Params().Len() == 0 && signature.Results().Len() == 1 {
		result := types.Unalias(signature.Results().At(0).Type())
		basic, ok := result.Underlying().(*types.Basic)
		if object.Name() == "Seconds" && ok && basic.Kind() == types.Float64 {
			return timeStdlibSeconds, true
		}
		if !ok || basic.Kind() != types.Int64 {
			return 0, false
		}
		switch object.Name() {
		case "Nanoseconds":
			return timeStdlibNanoseconds, true
		case "Microseconds":
			return timeStdlibMicroseconds, true
		case "Milliseconds":
			return timeStdlibMilliseconds, true
		}
	}
	return 0, false
}

func validateTimeStdlibCall(call *InstructionIR, operation timeStdlibOperation) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil || call.Call.Signature() == nil {
		return FormatError("time call has no static declaration")
	}
	function := call.Call.ExternalFunction()
	signature := call.Call.Signature()
	want := signature.Params().Len()
	if signature.Recv() != nil {
		want++
	}
	if len(call.Call.Args) != want {
		return FormatError("time.%s has %d arguments; want %d", function.Name, len(call.Call.Args), want)
	}
	if operation == timeStdlibNow && !isTimeTimeType(call.Type) ||
		(operation == timeStdlibSince || operation == timeStdlibSub || operation == timeStdlibNanoseconds || operation == timeStdlibMicroseconds || operation == timeStdlibMilliseconds) && !isTimeDurationType(call.Type) ||
		operation == timeStdlibAdd && !isTimeTimeType(call.Type) ||
		(operation == timeStdlibBefore || operation == timeStdlibAfter || operation == timeStdlibEqual) && !types.Identical(types.Unalias(call.Type), types.Typ[types.Bool]) {
		return FormatError("time.%s has an unsupported result type", function.Name)
	}
	return nil
}

func (b *backend) lowerTimeStdlibCall(call *InstructionIR, operation timeStdlibOperation) error {
	if call == nil || call.Call == nil || b.irFunction == nil {
		return FormatError("time call is missing from module IR")
	}
	callee := call.Call.ExternalFunction()
	if callee == nil || callee.Signature == nil {
		return FormatError("time call has no statically resolved signature")
	}
	args := call.Call.Args
	if operation == timeStdlibNow {
		if len(args) != 0 {
			return FormatError("time.Now has invalid arguments")
		}
		b.emit(kernelHelperInstruction(asm.FnKtimeGetNs))
		return b.storeTimeNanos(call.ID, asm.R0)
	}
	if operation == timeStdlibSince {
		value := callArgumentValue(call, 0)
		if len(args) != 1 || value == nil || !isTimeTimeType(value.Type) {
			return FormatError("time.Since requires one time.Time argument")
		}
		b.emit(kernelHelperInstruction(asm.FnKtimeGetNs))
		if err := b.loadTimeNanos(value, asm.R1); err != nil {
			return err
		}
		b.emit(asm.Sub.Reg(asm.R0, asm.R1))
		b.normalize(asm.R0, call.Type)
		return b.storeIR(call.ID, asm.R0)
	}
	if len(args) == 0 {
		return FormatError("time method has no receiver")
	}
	first := callArgumentValue(call, 0)
	if first == nil {
		return FormatError("time call has an invalid receiver")
	}
	if operation == timeStdlibSub || operation == timeStdlibAdd || operation == timeStdlibBefore || operation == timeStdlibAfter || operation == timeStdlibEqual {
		second := callArgumentValue(call, 1)
		if len(args) != 2 || second == nil {
			return FormatError("time.Time.%s requires two values", callee.Name)
		}
		if err := b.loadTimeNanos(first, asm.R0); err != nil {
			return err
		}
		if operation == timeStdlibAdd {
			if err := b.loadIR(second.ID, asm.R1); err != nil {
				return err
			}
			b.emit(asm.Add.Reg(asm.R0, asm.R1))
			return b.storeTimeNanos(call.ID, asm.R0)
		}
		if err := b.loadTimeNanos(second, asm.R1); err != nil {
			return err
		}
		switch operation {
		case timeStdlibSub:
			b.emit(asm.Sub.Reg(asm.R0, asm.R1))
		case timeStdlibBefore, timeStdlibAfter, timeStdlibEqual:
			return b.emitTimeBoolean(call, operation)
		}
		b.normalize(asm.R0, call.Type)
		return b.storeIR(call.ID, asm.R0)
	}
	if len(args) != 1 {
		return FormatError("time.Duration.%s requires one receiver", callee.Name)
	}
	if err := b.loadIR(first.ID, asm.R0); err != nil {
		return err
	}
	switch operation {
	case timeStdlibNanoseconds:
	case timeStdlibMicroseconds:
		b.emit(asm.Div.Imm(asm.R0, 1000))
	case timeStdlibMilliseconds:
		b.emit(asm.Div.Imm(asm.R0, 1000000))
	case timeStdlibSeconds:
		return FormatError("time.Duration.Seconds requires floating-point lowering")
	default:
		return FormatError("unsupported time operation")
	}
	b.normalize(asm.R0, call.Type)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) loadTimeNanos(value *ValueIR, register asm.Register) error {
	if value == nil || !isTimeTimeType(value.Type) {
		return FormatError("time value must have type time.Time")
	}
	if err := b.loadIR(value.ID, register); err != nil {
		return err
	}
	if _, aggregate := b.aggregateStorageForIR(value.ID); aggregate {
		b.emit(asm.LoadMem(register, register, 0, asm.DWord))
	}
	return nil
}

func (b *backend) storeTimeNanos(id ValueID, register asm.Register) error {
	value := b.irValue(id)
	if value == nil {
		return FormatError("time.Time result has no IR value")
	}
	if storage, ok := b.aggregateStorageForIR(id); ok {
		if storage.size < 8 {
			return FormatError("time.Time result has no eight-byte scalar storage")
		}
		b.zeroMemory(storage.offset, storage.size)
		b.emit(asm.StoreMem(asm.R10, storage.offset, register, asm.DWord))
		return nil
	}
	return b.storeIR(id, register)
}

func (b *backend) emitTimeBoolean(call *InstructionIR, operation timeStdlibOperation) error {
	trueLabel := b.valueLabelIR(call.ID, "time_true")
	doneLabel := b.valueLabelIR(call.ID, "time_done")
	var branch asm.Instruction
	switch operation {
	case timeStdlibBefore:
		branch = asm.JLT.Reg(asm.R0, asm.R1, trueLabel)
	case timeStdlibAfter:
		branch = asm.JGT.Reg(asm.R0, asm.R1, trueLabel)
	case timeStdlibEqual:
		branch = asm.JEq.Reg(asm.R0, asm.R1, trueLabel)
	}
	b.emit(branch, asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(doneLabel))
	b.mark(trueLabel)
	b.emit(asm.Mov.Imm(asm.R0, 1))
	b.mark(doneLabel)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerMathRandV2Call(call *InstructionIR) error {
	if err := validateMathRandV2Call(call, b.analysis); err != nil {
		return err
	}
	operation, _ := resolveMathRandV2Operation(call.Call.ExternalFunction())
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	if operation.width == 64 {
		if b.randomScratchSlot == 0 {
			return FormatError("64-bit random operation has no stack scratch slot")
		}
		b.emit(kernelHelperInstruction(asm.FnGetPrandomU32), asm.StoreMem(asm.R10, b.randomScratchSlot, asm.R0, asm.Word), kernelHelperInstruction(asm.FnGetPrandomU32), asm.LSh.Imm(asm.R0, 32), asm.LoadMem(asm.R1, asm.R10, b.randomScratchSlot, asm.Word), asm.Or.Reg(asm.R0, asm.R1))
	} else {
		b.emit(kernelHelperInstruction(asm.FnGetPrandomU32))
	}
	if operation.bounded {
		argument := callArgumentValue(call, 0)
		if argument == nil {
			return FormatError("random call has an invalid bound")
		}
		if err := b.loadIR(argument.ID, asm.R1); err != nil {
			return err
		}
		b.normalize(asm.R1, argument.Type)
		if operation.width == 32 {
			b.emit(asm.Mod.Reg32(asm.R0, asm.R1))
		} else {
			b.emit(asm.Mod.Reg(asm.R0, asm.R1))
		}
	}
	b.normalize(asm.R0, call.Type)
	return b.storeIR(call.ID, asm.R0)
}

// resolveStdlibOperation uses the declaration object and its checked
// signature. Import aliases and source spelling do not affect resolution.
func resolveStdlibOperation(function *ExternalFunc) (stdlibOperation, bool) {
	return resolveStdlibOperationIR(function)
}

func resolveStdlibOperationIR(function *ExternalFunc) (stdlibOperation, bool) {
	if function == nil {
		return stdlibOperation{}, false
	}
	object := function.Object
	if object == nil || object.Pkg() == nil || object.Pkg().Path() != "math/bits" || function.PkgPath != "math/bits" {
		return stdlibOperation{}, false
	}
	signature, ok := function.Signature, true
	if signature == nil {
		signature, ok = object.Type().(*types.Signature)
	}
	if !ok || signature.Recv() != nil {
		return stdlibOperation{}, false
	}
	name := object.Name()
	operation := stdlibBitOperation(0)
	for _, candidate := range []struct {
		prefix    string
		operation stdlibBitOperation
	}{
		{"LeadingZeros", stdlibLeadingZeros},
		{"TrailingZeros", stdlibTrailingZeros},
		{"OnesCount", stdlibOnesCount},
		{"ReverseBytes", stdlibReverseBytes},
		{"RotateLeft", stdlibRotateLeft},
		{"Reverse", stdlibReverse},
		{"Len", stdlibBitLength},
	} {
		if strings.HasPrefix(name, candidate.prefix) {
			operation = candidate.operation
			name = strings.TrimPrefix(name, candidate.prefix)
			break
		}
	}
	if operation == 0 {
		return stdlibOperation{}, false
	}
	width := 64
	switch name {
	case "8":
		width = 8
	case "16":
		width = 16
	case "32":
		width = 32
	case "64":
		width = 64
	case "":
		// The unsuffixed functions operate on uint, which is 64 bits in the
		// compiler's currently supported BPF source ABI.
	default:
		return stdlibOperation{}, false
	}
	argumentCount := 1
	if operation == stdlibRotateLeft {
		argumentCount = 2
	}
	if signature.Params().Len() != argumentCount || signature.Results().Len() != 1 {
		return stdlibOperation{}, false
	}
	input := types.Unalias(signature.Params().At(0).Type()).Underlying()
	basic, ok := input.(*types.Basic)
	if !ok || !isUnsignedBasicKind(basic.Kind()) || scalarWidth(signature.Params().At(0).Type()) != width {
		return stdlibOperation{}, false
	}
	if operation == stdlibRotateLeft {
		if !types.Identical(types.Unalias(signature.Params().At(1).Type()), types.Typ[types.Int]) ||
			!types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Unalias(signature.Params().At(0).Type())) {
			return stdlibOperation{}, false
		}
	} else if operation == stdlibLeadingZeros || operation == stdlibTrailingZeros || operation == stdlibBitLength || operation == stdlibOnesCount {
		if !types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Typ[types.Int]) {
			return stdlibOperation{}, false
		}
	} else if !types.Identical(types.Unalias(signature.Results().At(0).Type()), types.Unalias(signature.Params().At(0).Type())) {
		return stdlibOperation{}, false
	}
	return stdlibOperation{operation: operation, width: width}, true
}

func isUnsignedBasicKind(kind types.BasicKind) bool {
	switch kind {
	case types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64:
		return true
	default:
		return false
	}
}

func validateStdlibCall(call *InstructionIR) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil {
		return FormatError("standard-library call is missing from module IR")
	}
	operation, ok := resolveStdlibOperation(call.Call.ExternalFunction())
	if !ok {
		return FormatError("standard-library call has no supported declaration")
	}
	want := 1
	if operation.operation == stdlibRotateLeft {
		want = 2
	}
	if len(call.Call.Args) != want {
		return FormatError("math/bits call has %d arguments; want %d", len(call.Call.Args), want)
	}
	input := callArgumentValue(call, 0)
	if input == nil || !types.AssignableTo(input.Type, call.Call.Signature().Params().At(0).Type()) {
		return FormatError("math/bits input is not assignable to its declared parameter")
	}
	if operation.operation == stdlibRotateLeft {
		count := callArgumentValue(call, 1)
		if count == nil || !types.AssignableTo(count.Type, types.Typ[types.Int]) {
			return FormatError("math/bits rotate count is not assignable to int")
		}
	}
	return nil
}

func (b *backend) lowerStdlibCall(call *InstructionIR, operation stdlibOperation) error {
	if err := validateStdlibCall(call); err != nil {
		return err
	}
	inputType := call.Call.Signature().Params().At(0).Type()
	if err := b.loadIR(call.Call.Args[0], asm.R0); err != nil {
		return err
	}
	b.normalize(asm.R0, inputType)
	switch operation.operation {
	case stdlibLeadingZeros, stdlibTrailingZeros, stdlibBitLength:
		b.lowerStdlibBitScan(operation)
	case stdlibOnesCount:
		b.lowerStdlibPopCount(operation.width)
	case stdlibRotateLeft:
		if err := b.lowerStdlibRotateLeft(call, operation.width, inputType); err != nil {
			return err
		}
	case stdlibReverse:
		b.lowerStdlibReverse(operation.width)
	case stdlibReverseBytes:
		if operation.width != 8 {
			size := map[int]asm.Size{16: asm.Half, 32: asm.Word, 64: asm.DWord}[operation.width]
			b.emit(asm.HostTo(asm.BE, asm.R0, size), asm.Mov.Reg(asm.R1, asm.R0))
		} else {
			b.emit(asm.Mov.Reg(asm.R1, asm.R0))
		}
	default:
		return FormatError("math/bits operation %s has no BPF lowering", call.Call.ExternalFunction().Name)
	}
	b.normalize(asm.R1, call.Type)
	return b.storeIR(call.ID, asm.R1)
}

func (b *backend) lowerStdlibBitScan(operation stdlibOperation) {
	b.emit(asm.Mov.Imm(asm.R1, 0))
	done := b.newLabel("stdlib_bits_scan_done")
	for index := 0; index < operation.width; index++ {
		bit := index
		if operation.operation == stdlibLeadingZeros || operation.operation == stdlibBitLength {
			bit = operation.width - 1 - index
		}
		b.emit(
			asm.Mov.Reg(asm.R2, asm.R0),
			asm.RSh.Imm(asm.R2, int32(bit)),
			asm.And.Imm(asm.R2, 1),
			asm.JNE.Imm(asm.R2, 0, done),
		)
		b.emit(asm.Add.Imm(asm.R1, 1))
	}
	b.mark(done)
	if operation.operation == stdlibBitLength {
		b.emit(asm.Mov.Imm(asm.R2, int32(operation.width)), asm.Sub.Reg(asm.R2, asm.R1), asm.Mov.Reg(asm.R1, asm.R2))
	}
}

func (b *backend) lowerStdlibPopCount(width int) {
	b.emit(asm.Mov.Imm(asm.R1, 0))
	for bit := 0; bit < width; bit++ {
		b.emit(
			asm.Mov.Reg(asm.R2, asm.R0),
			asm.RSh.Imm(asm.R2, int32(bit)),
			asm.And.Imm(asm.R2, 1),
			asm.Add.Reg(asm.R1, asm.R2),
		)
	}
}

func (b *backend) lowerStdlibRotateLeft(call *InstructionIR, width int, inputType types.Type) error {
	if err := b.loadIR(call.Call.Args[1], asm.R2); err != nil {
		return err
	}
	b.emit(
		asm.Mov.Reg(asm.R3, asm.R2),
		asm.And.Imm(asm.R2, int32(width-1)),
		asm.Neg.Imm(asm.R3, 0),
		asm.And.Imm(asm.R3, int32(width-1)),
		asm.Mov.Reg(asm.R4, asm.R0),
		asm.LSh.Reg(asm.R4, asm.R2),
		asm.RSh.Reg(asm.R0, asm.R3),
	)
	b.normalize(asm.R4, inputType)
	b.emit(asm.Or.Reg(asm.R0, asm.R4), asm.Mov.Reg(asm.R1, asm.R0))
	b.normalize(asm.R1, call.Type)
	return nil
}

func (b *backend) lowerStdlibReverse(width int) {
	b.emit(asm.Mov.Imm(asm.R1, 0))
	for bit := 0; bit < width; bit++ {
		b.emit(
			asm.Mov.Reg(asm.R2, asm.R0),
			asm.RSh.Imm(asm.R2, int32(bit)),
			asm.And.Imm(asm.R2, 1),
			asm.LSh.Imm(asm.R2, int32(width-1-bit)),
			asm.Or.Reg(asm.R1, asm.R2),
		)
	}
}

// Closed Go error representation:
//
//	0                     => nil error interface
//	(1<<32) | uint32(e)   => syscall.Errno(e) (note: Errno(0) is 1<<32 != 0)
//	(2<<32) | sentinelID  => compiler-known sentinel error
const (
	bpfErrorTagNil      uint64 = 0
	bpfErrorTagErrno    uint64 = 1 << 32
	bpfErrorTagSentinel uint64 = 2 << 32

	bpfSentinelErrEmpty       uint64 = bpfErrorTagSentinel | 1
	bpfSentinelErrUnavailable uint64 = bpfErrorTagSentinel | 2
	bpfSentinelErrShortWrite  uint64 = bpfErrorTagSentinel | 3
	bpfSentinelErrEOF         uint64 = bpfErrorTagSentinel | 4
)

func isErrorType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	errObj := types.Universe.Lookup("error")
	if errObj == nil {
		return false
	}
	return types.Identical(types.Unalias(typ), errObj.Type())
}

func isSyscallErrnoType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "syscall" && named.Obj().Name() == "Errno"
}

func sentinelErrorCode(global *GlobalIR, ruraqPackagePath string) (uint64, bool) {
	return sentinelErrorCodeIR(global, ruraqPackagePath)
}

func sentinelErrorCodeIR(global *GlobalIR, ruraqPackagePath string) (uint64, bool) {
	if global == nil || global.Object == nil || global.Object.Pkg() == nil {
		return 0, false
	}
	obj := global.Object
	pkgPath := global.PkgPath
	if pkgPath == "" {
		pkgPath = obj.Pkg().Path()
	}
	switch {
	case pkgPath == ruraqPackagePath && obj.Name() == "ErrEmpty":
		return bpfSentinelErrEmpty, true
	case pkgPath == ruraqPackagePath && obj.Name() == "ErrUnavailable":
		return bpfSentinelErrUnavailable, true
	case pkgPath == "io" && obj.Name() == "ErrShortWrite":
		return bpfSentinelErrShortWrite, true
	case pkgPath == "io" && obj.Name() == "EOF":
		return bpfSentinelErrEOF, true
	default:
		return 0, false
	}
}

func isErrorsFunction(function *ExternalFunc) bool {
	return isExternalPackageFunction(function, "errors")
}

func isErrorsIsFunction(function *ExternalFunc) bool {
	return isErrorsIsFunctionIR(function)
}

func isErrorsIsFunctionIR(function *ExternalFunc) bool {
	if !isExternalPackageFunction(function, "errors") {
		return false
	}
	object := function.Object
	if object.Name() != "Is" {
		return false
	}
	sig := function.Signature
	if sig == nil {
		var ok bool
		sig, ok = object.Type().(*types.Signature)
		if !ok {
			return false
		}
	}
	return sig.Recv() == nil && sig.Params().Len() == 2 && sig.Results().Len() == 1 &&
		isErrorType(sig.Params().At(0).Type()) && isErrorType(sig.Params().At(1).Type()) &&
		isBool(sig.Results().At(0).Type())
}

func validateErrorsIsCall(call *InstructionIR) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil || !isErrorsIsFunction(call.Call.ExternalFunction()) || len(call.Call.Args) != 2 {
		return FormatError("errors.Is requires two error arguments")
	}
	first, second := callArgumentValue(call, 0), callArgumentValue(call, 1)
	if first == nil || second == nil || !isErrorType(first.Type) || !isErrorType(second.Type) {
		return FormatError("errors.Is arguments must have error type")
	}
	return nil
}

func (b *backend) lowerErrorsIsCall(call *InstructionIR) error {
	if err := validateErrorsIsCall(call); err != nil {
		return err
	}
	if err := b.loadIR(call.Call.Args[0], asm.R1); err != nil {
		return err
	}
	if err := b.loadIR(call.Call.Args[1], asm.R2); err != nil {
		return err
	}
	eqLabel := b.valueLabelIR(call.ID, "errors_is_eq")
	doneLabel := b.valueLabelIR(call.ID, "errors_is_done")
	b.emit(
		asm.JEq.Reg(asm.R1, asm.R2, eqLabel),
		asm.Mov.Imm(asm.R0, 0),
		asm.Ja.Label(doneLabel),
	)
	b.mark(eqLabel)
	b.emit(asm.Mov.Imm(asm.R0, 1))
	b.mark(doneLabel)
	return b.storeIR(call.ID, asm.R0)
}

// Private bounded BPF layout for net/netip.Addr and net/netip.AddrPort:
//
//	Addr (20 bytes):
//	  [0..15]  address bytes (IPv4 stored in [0..3], [4..15] zeroed; IPv6/v4in6 in [0..15])
//	  [16]     kind: 0=invalid, 1=v4, 2=v6, 3=v4in6
//	  [17..19] zero padding
//	AddrPort (24 bytes):
//	  [0..19]  Addr
//	  [20..21] uint16 port (host byte order)
//	  [22..23] zero padding
const (
	netipAddrSize     = 20
	netipAddrPortSize = 24
	netipKindOffset   = 16
	netipPortOffset   = 20

	netipKindInvalid = 0
	netipKindV4      = 1
	netipKindV6      = 2
	netipKindV4In6   = 3
)

func isNetipAddrType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net/netip" && named.Obj().Name() == "Addr"
}

func isNetipAddrPortType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net/netip" && named.Obj().Name() == "AddrPort"
}

func isNetipType(typ types.Type) bool {
	return isNetipAddrType(typ) || isNetipAddrPortType(typ) || isNetipPrefixType(typ)
}

func isNetipFunction(function *ExternalFunc) bool {
	return isNetipFunctionIR(function)
}

func isNetipFunctionIR(function *ExternalFunc) bool {
	return isExternalPackageFunction(function, "net/netip")
}

type netipOp uint8

const (
	netipOpAddrFrom4 netipOp = iota + 1
	netipOpAddrFrom16
	netipOpAddrPortFrom
	netipOpAddrIsValid
	netipOpAddrIs4
	netipOpAddrIs6
	netipOpAddrIs4In6
	netipOpAddrUnmap
	netipOpAddrAs4
	netipOpAddrAs16
	netipOpAddrPortAddr
	netipOpAddrPortPort
	netipOpAddrPortIsValid
	netipOpParse
	netipOpPrefixFrom
	netipOpContains
	netipOpMasked
	netipOpBits
	netipOpPrefixValid
)

func resolveNetipOperation(function *ExternalFunc) (netipOp, bool) {
	return resolveNetipOperationIR(function)
}

func resolveNetipOperationIR(function *ExternalFunc) (netipOp, bool) {
	if !isExternalPackageFunction(function, "net/netip") {
		return 0, false
	}
	obj := function.Object
	sig := function.Signature
	if obj == nil || sig == nil {
		return 0, false
	}
	recv := sig.Recv()
	if recv == nil {
		switch obj.Name() {
		case "MustParseAddr", "MustParseAddrPort", "MustParsePrefix":
			return netipOpParse, true
		case "PrefixFrom":
			return netipOpPrefixFrom, true
		case "AddrFrom4":
			return netipOpAddrFrom4, sig.Params().Len() == 1 && sig.Results().Len() == 1
		case "AddrFrom16":
			return netipOpAddrFrom16, sig.Params().Len() == 1 && sig.Results().Len() == 1
		case "AddrPortFrom":
			return netipOpAddrPortFrom, sig.Params().Len() == 2 && sig.Results().Len() == 1
		}
		return 0, false
	}
	if isNetipPrefixType(recv.Type()) {
		switch obj.Name() {
		case "Addr":
			return netipOpAddrPortAddr, true
		case "Bits":
			return netipOpBits, true
		case "IsValid":
			return netipOpPrefixValid, true
		case "Contains":
			return netipOpContains, true
		case "Masked":
			return netipOpMasked, true
		}
	}
	if isNetipAddrType(recv.Type()) {
		switch obj.Name() {
		case "IsValid":
			return netipOpAddrIsValid, sig.Params().Len() == 0 && sig.Results().Len() == 1
		case "Is4":
			return netipOpAddrIs4, sig.Params().Len() == 0 && sig.Results().Len() == 1
		case "Is6":
			return netipOpAddrIs6, sig.Params().Len() == 0 && sig.Results().Len() == 1
		case "Is4In6":
			return netipOpAddrIs4In6, sig.Params().Len() == 0 && sig.Results().Len() == 1
		case "Unmap":
			return netipOpAddrUnmap, sig.Params().Len() == 0 && sig.Results().Len() == 1
		case "As4":
			return netipOpAddrAs4, sig.Params().Len() == 0 && sig.Results().Len() == 1
		case "As16":
			return netipOpAddrAs16, sig.Params().Len() == 0 && sig.Results().Len() == 1
		}
		return 0, false
	}
	if isNetipAddrPortType(recv.Type()) {
		switch obj.Name() {
		case "Addr":
			return netipOpAddrPortAddr, sig.Params().Len() == 0 && sig.Results().Len() == 1
		case "Port":
			return netipOpAddrPortPort, sig.Params().Len() == 0 && sig.Results().Len() == 1
		case "IsValid":
			return netipOpAddrPortIsValid, sig.Params().Len() == 0 && sig.Results().Len() == 1
		}
		return 0, false
	}
	return 0, false
}

func validateNetipCall(call *InstructionIR) error {
	if call == nil || call.Operation != IROpCall || call.Call == nil {
		return FormatError("net/netip call has no static declaration")
	}
	function := call.Call.ExternalFunction()
	op, ok := resolveNetipOperation(function)
	if !ok {
		return FormatError("net/netip.%s is outside the supported address subset", function.Name)
	}
	if op == netipOpParse {
		_, err := parseNetipConstantIR(call)
		return err
	}
	if op == netipOpAddrAs4 {
		if len(call.Call.Args) == 0 || !netipValueProvenIPv4(callArgumentValue(call, 0)) {
			return FormatError("netip.Addr.As4 requires a statically proven IPv4 address")
		}
	}
	return nil
}

func netipValueProvenIPv4(value *ValueIR) bool {
	if value == nil || value.Kind != ValInstr || value.Def == nil || value.Def.Operation != IROpCall || value.Def.Call == nil {
		return false
	}
	call := value.Def
	op, ok := resolveNetipOperation(call.Call.ExternalFunction())
	if !ok {
		return false
	}
	if op == netipOpParse {
		parsed, err := parseNetipConstantIR(call)
		if err != nil {
			return false
		}
		switch address := parsed.(type) {
		case netip.Addr:
			return address.Is4()
		case netip.AddrPort:
			return address.Addr().Is4()
		case netip.Prefix:
			return address.Addr().Is4()
		}
		return false
	}
	if op == netipOpAddrPortAddr || op == netipOpAddrPortFrom || op == netipOpPrefixFrom {
		return len(call.Call.Args) != 0 && netipValueProvenIPv4(value.Function.Value(call.Call.Args[0]))
	}
	return op == netipOpAddrFrom4 || (op == netipOpAddrUnmap && len(call.Call.Args) == 1 && netipValueProvenIPv4(value.Function.Value(call.Call.Args[0])))
}

func (b *backend) lowerNetipCall(call *InstructionIR, op netipOp) error {
	if err := validateNetipCall(call); err != nil {
		return err
	}
	switch op {
	case netipOpParse:
		v, err := parseNetipConstantIR(call)
		if err != nil {
			return err
		}
		return b.emitNetipConstant(call, v)
	case netipOpPrefixFrom, netipOpBits, netipOpPrefixValid, netipOpContains, netipOpMasked:
		return b.lowerPrefix(call, op)
	case netipOpAddrFrom4:
		dst, ok := b.aggregateStorageForIR(call.ID)
		if !ok {
			return FormatError("netip.AddrFrom4 result has no aggregate storage")
		}
		b.zeroMemory(dst.offset, dst.size)
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, 0, asm.Word),
			asm.StoreMem(asm.R10, dst.offset, asm.R0, asm.Word),
			asm.StoreImm(asm.R10, dst.offset+netipKindOffset, netipKindV4, asm.Byte),
		)
		return nil

	case netipOpAddrFrom16:
		dst, ok := b.aggregateStorageForIR(call.ID)
		if !ok {
			return FormatError("netip.AddrFrom16 result has no aggregate storage")
		}
		b.zeroMemory(dst.offset, dst.size)
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord),
			asm.StoreMem(asm.R10, dst.offset, asm.R0, asm.DWord),
			asm.LoadMem(asm.R2, asm.R1, 8, asm.DWord),
			asm.StoreMem(asm.R10, dst.offset+8, asm.R2, asm.DWord),
		)
		// Check for IPv4-mapped IPv6 prefix ::ffff:0:0/96:
		// bytes [0..7] == 0, bytes [8..9] == 0, bytes [10..11] == 0xff 0xff.
		plainV6 := b.valueLabelIR(call.ID, "netip_v6")
		done := b.valueLabelIR(call.ID, "netip_v16_done")
		b.emit(
			asm.JNE.Imm(asm.R0, 0, plainV6),
			asm.LoadMem(asm.R3, asm.R1, 8, asm.Half),
			asm.JNE.Imm(asm.R3, 0, plainV6),
			asm.LoadMem(asm.R3, asm.R1, 10, asm.Half),
			asm.JNE.Imm(asm.R3, 0xffff, plainV6),
			asm.StoreImm(asm.R10, dst.offset+netipKindOffset, netipKindV4In6, asm.Byte),
			asm.Ja.Label(done),
		)
		b.mark(plainV6)
		b.emit(asm.StoreImm(asm.R10, dst.offset+netipKindOffset, netipKindV6, asm.Byte))
		b.mark(done)
		return nil

	case netipOpAddrPortFrom:
		dst, ok := b.aggregateStorageForIR(call.ID)
		if !ok {
			return FormatError("netip.AddrPortFrom result has no aggregate storage")
		}
		b.zeroMemory(dst.offset, dst.size)
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord),
			asm.StoreMem(asm.R10, dst.offset, asm.R0, asm.DWord),
			asm.LoadMem(asm.R0, asm.R1, 8, asm.DWord),
			asm.StoreMem(asm.R10, dst.offset+8, asm.R0, asm.DWord),
			asm.LoadMem(asm.R0, asm.R1, 16, asm.Word),
			asm.StoreMem(asm.R10, dst.offset+16, asm.R0, asm.Word),
		)
		if err := b.loadIR(call.Call.Args[1], asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, dst.offset+netipPortOffset, asm.R0, asm.Half))
		return nil

	case netipOpAddrIsValid, netipOpAddrPortIsValid:
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		zero := b.valueLabelIR(call.ID, "netip_invalid")
		done := b.valueLabelIR(call.ID, "netip_valid_done")
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
			asm.JEq.Imm(asm.R0, netipKindInvalid, zero),
			asm.Mov.Imm(asm.R0, 1),
			asm.Ja.Label(done),
		)
		b.mark(zero)
		b.emit(asm.Mov.Imm(asm.R0, 0))
		b.mark(done)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
		return nil

	case netipOpAddrIs4:
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		yes := b.valueLabelIR(call.ID, "netip_is4")
		done := b.valueLabelIR(call.ID, "netip_is4_done")
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
			asm.JEq.Imm(asm.R0, netipKindV4, yes),
			asm.Mov.Imm(asm.R0, 0),
			asm.Ja.Label(done),
		)
		b.mark(yes)
		b.emit(asm.Mov.Imm(asm.R0, 1))
		b.mark(done)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
		return nil

	case netipOpAddrIs6:
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		yes := b.valueLabelIR(call.ID, "netip_is6")
		done := b.valueLabelIR(call.ID, "netip_is6_done")
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
			asm.JEq.Imm(asm.R0, netipKindV6, yes),
			asm.JEq.Imm(asm.R0, netipKindV4In6, yes),
			asm.Mov.Imm(asm.R0, 0),
			asm.Ja.Label(done),
		)
		b.mark(yes)
		b.emit(asm.Mov.Imm(asm.R0, 1))
		b.mark(done)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
		return nil

	case netipOpAddrIs4In6:
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		yes := b.valueLabelIR(call.ID, "netip_is4in6")
		done := b.valueLabelIR(call.ID, "netip_is4in6_done")
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
			asm.JEq.Imm(asm.R0, netipKindV4In6, yes),
			asm.Mov.Imm(asm.R0, 0),
			asm.Ja.Label(done),
		)
		b.mark(yes)
		b.emit(asm.Mov.Imm(asm.R0, 1))
		b.mark(done)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
		return nil

	case netipOpAddrUnmap:
		dst, ok := b.aggregateStorageForIR(call.ID)
		if !ok {
			return FormatError("netip.Addr.Unmap result has no aggregate storage")
		}
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		keep := b.valueLabelIR(call.ID, "netip_unmap_keep")
		done := b.valueLabelIR(call.ID, "netip_unmap_done")
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
			asm.JNE.Imm(asm.R0, netipKindV4In6, keep),
		)
		// Unmap v4in6 -> v4: copy [12..15] to [0..3], zero [4..15], kind=v4.
		b.zeroMemory(dst.offset, dst.size)
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, 12, asm.Word),
			asm.StoreMem(asm.R10, dst.offset, asm.R0, asm.Word),
			asm.StoreImm(asm.R10, dst.offset+netipKindOffset, netipKindV4, asm.Byte),
			asm.Ja.Label(done),
		)
		b.mark(keep)
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord),
			asm.StoreMem(asm.R10, dst.offset, asm.R0, asm.DWord),
			asm.LoadMem(asm.R0, asm.R1, 8, asm.DWord),
			asm.StoreMem(asm.R10, dst.offset+8, asm.R0, asm.DWord),
			asm.LoadMem(asm.R0, asm.R1, 16, asm.Word),
			asm.StoreMem(asm.R10, dst.offset+16, asm.R0, asm.Word),
		)
		b.mark(done)
		return nil

	case netipOpAddrAs4:
		dst, ok := b.aggregateStorageForIR(call.ID)
		if !ok {
			return FormatError("netip.Addr.As4 result has no aggregate storage")
		}
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, 0, asm.Word),
			asm.StoreMem(asm.R10, dst.offset, asm.R0, asm.Word),
		)
		return nil

	case netipOpAddrAs16:
		dst, ok := b.aggregateStorageForIR(call.ID)
		if !ok {
			return FormatError("netip.Addr.As16 result has no aggregate storage")
		}
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		isV4 := b.valueLabelIR(call.ID, "netip_as16_v4")
		done := b.valueLabelIR(call.ID, "netip_as16_done")
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
			asm.JEq.Imm(asm.R0, netipKindV4, isV4),
			asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord),
			asm.StoreMem(asm.R10, dst.offset, asm.R0, asm.DWord),
			asm.LoadMem(asm.R0, asm.R1, 8, asm.DWord),
			asm.StoreMem(asm.R10, dst.offset+8, asm.R0, asm.DWord),
			asm.Ja.Label(done),
		)
		b.mark(isV4)
		b.zeroMemory(dst.offset, 16)
		b.emit(
			asm.StoreImm(asm.R10, dst.offset+10, 0xffff, asm.Half),
			asm.LoadMem(asm.R0, asm.R1, 0, asm.Word),
			asm.StoreMem(asm.R10, dst.offset+12, asm.R0, asm.Word),
		)
		b.mark(done)
		return nil

	case netipOpAddrPortAddr:
		dst, ok := b.aggregateStorageForIR(call.ID)
		if !ok {
			return FormatError("netip.AddrPort.Addr result has no aggregate storage")
		}
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord),
			asm.StoreMem(asm.R10, dst.offset, asm.R0, asm.DWord),
			asm.LoadMem(asm.R0, asm.R1, 8, asm.DWord),
			asm.StoreMem(asm.R10, dst.offset+8, asm.R0, asm.DWord),
			asm.LoadMem(asm.R0, asm.R1, 16, asm.Word),
			asm.StoreMem(asm.R10, dst.offset+16, asm.R0, asm.Word),
		)
		return nil

	case netipOpAddrPortPort:
		if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
			return err
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, netipPortOffset, asm.Half))
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
		return nil

	default:
		return FormatError("net/netip operation %d has no BPF lowering", op)
	}
}

func (b *backend) loadAggregateAddress(value *ValueIR, dst asm.Register) error {
	if value == nil {
		return FormatError("aggregate address has no IR value")
	}
	if agg, ok := b.aggregateStorageForIR(value.ID); ok {
		b.emit(asm.Mov.Reg(dst, asm.R10), asm.Add.Imm(dst, int32(agg.offset)))
		return nil
	}
	if value.Def != nil && value.Def.Operation == IROpAlloc {
		if local, ok := b.localsIR[value.ID]; ok {
			b.emit(asm.Mov.Reg(dst, asm.R10), asm.Add.Imm(dst, int32(local.offset)))
			return nil
		}
	}
	if value.Kind == ValConst {
		// Zero-value aggregate (e.g. netip.Addr{} or [4]byte{}).
		if b.zeroAggregateScratch == 0 {
			return FormatError("zero aggregate scratch storage was not allocated")
		}
		b.zeroMemory(b.zeroAggregateScratch, int(b.sizes.Sizeof(value.Type)))
		b.emit(asm.Mov.Reg(dst, asm.R10), asm.Add.Imm(dst, int32(b.zeroAggregateScratch)))
		return nil
	}
	return b.loadIR(value.ID, dst)
}

func (b *backend) loadCallAggregateAddress(call *InstructionIR, index int, dst asm.Register) error {
	value := callArgumentValue(call, index)
	if value == nil {
		return FormatError("aggregate argument %d is missing from module IR", index)
	}
	return b.loadAggregateAddress(value, dst)
}

// Store bits+1 so the zero value has Bits() == -1.
const netipPrefixOffset = 20

func isNetipPrefixType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "net/netip" && named.Obj().Name() == "Prefix"
}

func netipInitializer(global *GlobalIR, module *ModuleIR) (any, error) {
	if global != nil && module != nil {
		// Package initializer functions aren't necessarily reachable from the BPF
		// entry and may be absent from ModuleIR. Resolve a typed constant
		// MustParse expression from the package's existing go/types initializer
		// metadata instead of depending on emitted init code.
		for _, function := range module.Functions {
			if function == nil || function.Source == nil || function.Source.TypesInfo == nil {
				continue
			}
			source := function.Source
			for _, initializer := range source.TypesInfo.InitOrder {
				if len(initializer.Lhs) != 1 || initializer.Lhs[0] != global.Object || initializer.Rhs == nil {
					continue
				}
				value, recognized, err := parseNetipInitializerExpr(source, initializer.Rhs)
				if recognized || err != nil {
					return value, err
				}
			}
		}
		for _, function := range module.Functions {
			if function == nil || function.PkgPath != global.PkgPath || !isPackageInitializerIR(function.Name) {
				continue
			}
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if instruction.Operation != IROpStore || len(instruction.Args) != 2 {
						continue
					}
					address := function.Value(instruction.Args[0])
					if !irAddressTargetsGlobal(address, global, make(map[ValueID]bool)) {
						continue
					}
					if parsed, ok, err := netipInitializerValueIR(function.Value(instruction.Args[1]), make(map[ValueID]bool)); ok || err != nil {
						return parsed, err
					}
				}
			}
		}
	}
	return nil, FormatError("netip global requires a constant MustParse initializer")
}

func parseNetipInitializerExpr(source *sourcePackage, expression ast.Expr) (any, bool, error) {
	for {
		parenthesized, ok := expression.(*ast.ParenExpr)
		if !ok {
			break
		}
		expression = parenthesized.X
	}
	call, ok := expression.(*ast.CallExpr)
	if !ok || source == nil || source.TypesInfo == nil {
		return nil, false, nil
	}
	selector, ok := call.Fun.(*ast.SelectorExpr)
	if !ok {
		return nil, false, nil
	}
	function, ok := source.TypesInfo.Uses[selector.Sel].(*types.Func)
	if !ok || function.Pkg() == nil || function.Pkg().Path() != "net/netip" {
		return nil, false, nil
	}
	switch function.Name() {
	case "MustParseAddr", "MustParseAddrPort", "MustParsePrefix":
	default:
		return nil, false, nil
	}
	if len(call.Args) != 1 {
		return nil, true, FormatError("netip.%s requires one constant string", function.Name())
	}
	argument := source.TypesInfo.Types[call.Args[0]]
	if argument.Value == nil || argument.Value.Kind() != constant.String {
		return nil, true, FormatError("netip.%s requires a constant string", function.Name())
	}
	literal := constant.StringVal(argument.Value)
	var value any
	var err error
	switch function.Name() {
	case "MustParseAddr":
		value, err = netip.ParseAddr(literal)
	case "MustParseAddrPort":
		value, err = netip.ParseAddrPort(literal)
	case "MustParsePrefix":
		value, err = netip.ParsePrefix(literal)
	}
	if err != nil {
		return nil, true, FormatError("netip.%s rejected constant %q: %s", function.Name(), literal, err)
	}
	return value, true, nil
}

func isPackageInitializerIR(name string) bool {
	return name == "init" || strings.HasPrefix(name, "init#") || strings.HasPrefix(name, "init$")
}

func irAddressTargetsGlobal(value *ValueIR, global *GlobalIR, seen map[ValueID]bool) bool {
	if value == nil || global == nil || value.Function == nil || seen[value.ID] {
		return false
	}
	seen[value.ID] = true
	defer delete(seen, value.ID)
	if value.Kind == ValGlobal && value.Global != nil {
		if value.Global == global {
			return true
		}
		return value.Global.Object != nil && global.Object != nil && value.Global.Object == global.Object
	}
	if value.Def == nil || len(value.Def.Args) == 0 {
		return false
	}
	switch value.Def.Operation {
	case IROpConvert, IROpChangeType, IROpFieldAddr, IROpIndexAddr:
		return irAddressTargetsGlobal(value.Function.Value(value.Def.Args[0]), global, seen)
	default:
		return false
	}
}

func netipInitializerValueIR(value *ValueIR, seen map[ValueID]bool) (any, bool, error) {
	if value == nil || value.Function == nil || seen[value.ID] {
		return nil, false, nil
	}
	seen[value.ID] = true
	defer delete(seen, value.ID)
	if value.Def == nil {
		return nil, false, nil
	}
	if value.Def.Operation == IROpCall && value.Def.Call != nil {
		if operation, supported := resolveNetipOperationIR(value.Def.Call.ExternalFunction()); supported && operation == netipOpParse {
			parsed, err := parseNetipConstantIR(value.Def)
			return parsed, true, err
		}
	}
	if value.Def.Operation == IROpConvert || value.Def.Operation == IROpChangeType {
		if len(value.Def.Args) == 1 {
			return netipInitializerValueIR(value.Function.Value(value.Def.Args[0]), seen)
		}
	}
	if value.Def.Operation == IROpPhi && len(value.Def.PhiEdges) != 0 {
		var parsed any
		for index, edge := range value.Def.PhiEdges {
			candidate, ok, err := netipInitializerValueIR(value.Function.Value(edge.Value), seen)
			if err != nil || !ok {
				return nil, ok, err
			}
			if index != 0 && !netipValuesEqual(parsed, candidate) {
				return nil, false, nil
			}
			parsed = candidate
		}
		return parsed, true, nil
	}
	return nil, false, nil
}

func netipValuesEqual(left, right any) bool {
	switch left := left.(type) {
	case netip.Addr:
		right, ok := right.(netip.Addr)
		return ok && left == right
	case netip.AddrPort:
		right, ok := right.(netip.AddrPort)
		return ok && left == right
	case netip.Prefix:
		right, ok := right.(netip.Prefix)
		return ok && left == right
	default:
		return false
	}
}

func parseNetipConstantIR(instruction *InstructionIR) (any, error) {
	if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
		instruction.Block == nil || instruction.Block.Function == nil {
		return nil, FormatError("netip parse call is missing from module IR")
	}
	call := instruction.Call
	operation, ok := resolveNetipOperationIR(call.ExternalFunction())
	if !ok || operation != netipOpParse {
		return nil, FormatError("netip call is not a supported constant parser")
	}
	if len(call.Args) != 1 {
		return nil, FormatError("netip.%s requires one constant string", call.ExternalFunction().Name)
	}
	literal, ok := slogConstantStringIR(instruction.Block.Function.Value(call.Args[0]))
	if !ok {
		return nil, FormatError("netip.%s requires a constant string", call.ExternalFunction().Name)
	}
	switch call.ExternalFunction().Name {
	case "MustParseAddr":
		return netip.ParseAddr(literal)
	case "MustParseAddrPort":
		return netip.ParseAddrPort(literal)
	case "MustParsePrefix":
		return netip.ParsePrefix(literal)
	default:
		return nil, FormatError("unsupported netip.%s", call.ExternalFunction().Name)
	}
}

func (b *backend) emitNetipConstant(result *InstructionIR, value any) error {
	if result == nil {
		return FormatError("netip constant has no IR result")
	}
	var addr netip.Addr
	var extra int32
	switch v := value.(type) {
	case netip.Addr:
		addr = v
	case netip.AddrPort:
		addr = v.Addr()
		extra = int32(v.Port())
	case netip.Prefix:
		addr = v.Addr()
		extra = int32(v.Bits() + 1)
	default:
		return FormatError("unknown netip initializer")
	}
	if addr.Zone() != "" {
		return FormatError("scoped IPv6 addresses are unsupported")
	}
	dst, ok := b.aggregateStorageForIR(result.ID)
	if !ok {
		return FormatError("netip constant result has no aggregate storage")
	}
	b.zeroMemory(dst.offset, dst.size)
	kind := int64(netipKindV6)
	if addr.Is4() {
		kind = netipKindV4
	} else if addr.Is4In6() {
		kind = netipKindV4In6
	}
	for i, v := range addr.AsSlice() {
		if v != 0 {
			b.emit(asm.StoreImm(asm.R10, dst.offset+int16(i), int64(v), asm.Byte))
		}
	}
	b.emit(asm.StoreImm(asm.R10, dst.offset+netipKindOffset, kind, asm.Byte))
	if extra != 0 {
		b.emit(asm.StoreImm(asm.R10, dst.offset+netipPrefixOffset, int64(extra), asm.Half))
	}
	return nil
}

func (b *backend) lowerPrefix(call *InstructionIR, op netipOp) error {
	dst, hasStorage := b.aggregateStorageForIR(call.ID)
	if !hasStorage {
		switch op {
		case netipOpBits, netipOpPrefixValid, netipOpContains:
			// Scalar operations only read their prefix operands. Some dispatch
			// paths do not allocate aggregate storage for their scalar result.
			dst = localStorage{}
		default:
			return FormatError("netip prefix result has no aggregate storage")
		}
	}
	if op == netipOpContains {
		if err := b.loadCallAggregateAddress(call, 1, asm.R2); err != nil {
			return err
		}
	}
	if err := b.loadCallAggregateAddress(call, 0, asm.R1); err != nil {
		return err
	}
	done := b.valueLabelIR(call.ID, "prefix_done")
	switch op {
	case netipOpPrefixFrom:
		b.zeroMemory(dst.offset, dst.size)
		for _, off := range []int16{0, 8, 16} {
			size := asm.DWord
			if off == 16 {
				size = asm.Byte
			}
			b.emit(asm.LoadMem(asm.R0, asm.R1, off, size), asm.StoreMem(asm.R10, dst.offset+off, asm.R0, size))
		}
		if err := b.loadIR(call.Call.Args[1], asm.R3); err != nil {
			return err
		}
		valid := b.valueLabelIR(call.ID, "bits_valid")
		b.emit(asm.JEq.Imm(asm.R0, 0, done), asm.JGT.Imm(asm.R3, 128, done), asm.JNE.Imm(asm.R0, netipKindV4, valid), asm.JGT.Imm(asm.R3, 32, done))
		b.mark(valid)
		b.emit(asm.Add.Imm(asm.R3, 1), asm.StoreMem(asm.R10, dst.offset+netipPrefixOffset, asm.R3, asm.Byte))
		b.mark(done)
		return nil
	case netipOpBits, netipOpPrefixValid:
		b.emit(asm.LoadMem(asm.R0, asm.R1, netipPrefixOffset, asm.Byte))
		if op == netipOpBits {
			b.emit(asm.Sub.Imm(asm.R0, 1))
		} else {
			b.emit(asm.JEq.Imm(asm.R0, 0, done), asm.Mov.Imm(asm.R0, 1))
			b.mark(done)
		}
		return b.storeIR(call.ID, asm.R0)
	}
	fail := b.valueLabelIR(call.ID, "prefix_invalid")
	if op == netipOpMasked {
		b.zeroMemory(dst.offset, dst.size)
	}
	b.emit(asm.LoadMem(asm.R3, asm.R1, netipPrefixOffset, asm.Byte), asm.JEq.Imm(asm.R3, 0, fail),
		asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte))
	if op == netipOpMasked {
		b.emit(asm.StoreMem(asm.R10, dst.offset+netipPrefixOffset, asm.R3, asm.Byte))
		keep := b.valueLabelIR(call.ID, "prefix_kind")
		b.emit(asm.JNE.Imm(asm.R0, netipKindV4In6, keep), asm.JGE.Imm(asm.R3, 97, keep), asm.Mov.Imm(asm.R0, netipKindV6))
		b.mark(keep)
		b.emit(asm.StoreMem(asm.R10, dst.offset+netipKindOffset, asm.R0, asm.Byte))
	} else {
		// IPv4-mapped addresses belong to the IPv6 family until Unmap.
		b.emit(asm.LoadMem(asm.R4, asm.R2, netipKindOffset, asm.Byte), asm.JEq.Imm(asm.R4, 0, fail),
			asm.And.Imm(asm.R0, 2), asm.And.Imm(asm.R4, 2), asm.JNE.Reg(asm.R0, asm.R4, fail))
	}
	b.emit(asm.Sub.Imm(asm.R3, 1))
	// Compare or mask in network order. Each iteration consumes one byte.
	success := b.valueLabelIR(call.ID, "prefix_success")
	for off := int16(0); off < 16; off++ {
		full := b.newLabel("full_byte")
		b.emit(asm.JEq.Imm(asm.R3, 0, success), asm.LoadMem(asm.R0, asm.R1, off, asm.Byte))
		if op == netipOpContains {
			b.emit(asm.LoadMem(asm.R4, asm.R2, off, asm.Byte), asm.Xor.Reg(asm.R0, asm.R4))
		}
		b.emit(asm.JGE.Imm(asm.R3, 8, full), asm.Mov.Imm(asm.R5, 0xff00), asm.RSh.Reg(asm.R5, asm.R3), asm.And.Reg(asm.R0, asm.R5), asm.Mov.Imm(asm.R3, 8))
		b.mark(full)
		if op == netipOpContains {
			b.emit(asm.JNE.Imm(asm.R0, 0, fail))
		} else {
			b.emit(asm.StoreMem(asm.R10, dst.offset+off, asm.R0, asm.Byte))
		}
		b.emit(asm.Sub.Imm(asm.R3, 8))
	}
	b.mark(success)
	if op == netipOpContains {
		b.emit(asm.Mov.Imm(asm.R0, 1), asm.Ja.Label(done))
		b.mark(fail)
		b.emit(asm.Mov.Imm(asm.R0, 0))
		b.mark(done)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
	} else {
		b.emit(asm.Ja.Label(fail))
		b.mark(fail)
	}
	return nil
}

func isTrimRight(call *InstructionIR) bool {
	if call == nil || call.Operation != IROpCall || call.Call == nil {
		return false
	}
	op, ok := resolveByteSliceOperation(call.Call.ExternalFunction())
	return ok && op == byteSliceTrim
}

func asciiCutset(value *ValueIR) (string, bool) {
	if value == nil || value.Kind != ValConst || value.Const == nil || value.Const.Kind() != constant.String {
		return "", false
	}
	s := constant.StringVal(value.Const)
	for _, r := range s {
		if r > 127 {
			return "", false
		}
	}
	return s, true
}

func (b *backend) lowerTrimRight(call *InstructionIR, n int64) error {
	if call == nil || call.Call == nil || n < 0 || n > maxStackBytes {
		return FormatError("bytes.TrimRight exceeds the bounded byte limit")
	}
	src, cutset := callArgumentValue(call, 0), callArgumentValue(call, 1)
	cut, ok := asciiCutset(cutset)
	if src == nil || !ok {
		return FormatError("bytes.TrimRight requires a constant ASCII cutset")
	}
	capacityOffset, ok := b.sliceCapacitySlotsIR[call.ID]
	if !ok {
		return FormatError("bytes.TrimRight result has no capacity descriptor")
	}
	lengthOffset, ok := b.sliceLengthSlotsIR[call.ID]
	if !ok {
		return FormatError("bytes.TrimRight result has no length descriptor")
	}
	if err := b.loadSliceDescriptorIR(src.ID, "len", asm.R2); err != nil {
		return err
	}
	if err := b.loadIR(src.ID, asm.R4); err != nil {
		return err
	}
	if err := b.loadSliceDescriptorIR(src.ID, "cap", asm.R3); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, capacityOffset, asm.R3, asm.DWord))
	done := b.valueLabelIR(call.ID, "trim_done")
	for i := n - 1; i >= 0 && len(cut) > 0; i-- {
		skip, trim := b.valueLabelIR(call.ID, fmt.Sprintf("trim_skip_%d", i)), b.valueLabelIR(call.ID, fmt.Sprintf("trim_byte_%d", i))
		b.emit(asm.JLE.Imm(asm.R2, int32(i), skip), asm.LoadMem(asm.R0, asm.R4, int16(i), asm.Byte))
		for _, r := range cut {
			b.emit(asm.JEq.Imm(asm.R0, r, trim))
		}
		b.emit(asm.Ja.Label(done))
		b.mark(trim)
		b.emit(asm.Mov.Imm(asm.R2, int32(i)))
		b.mark(skip)
	}
	b.mark(done)
	b.emit(asm.StoreMem(asm.R10, lengthOffset, asm.R2, asm.DWord))
	return b.storeIR(call.ID, asm.R4)
}

// Constant offsets keep stack loads verifiable even for a dynamic suffix.
func (b *backend) lowerByteMatch(call *InstructionIR, op byteSliceOperation, n, m int64) error {
	a, c := callArgumentValue(call, 0), callArgumentValue(call, 1)
	if a == nil || c == nil {
		return FormatError("byte comparison has invalid IR operands")
	}
	if err := b.loadByteSequenceLength(a, asm.R3); err != nil {
		return err
	}
	if err := b.loadByteSequenceLength(c, asm.R4); err != nil {
		return err
	}
	yes := b.valueLabelIR(call.ID, "match")
	no := b.valueLabelIR(call.ID, "mismatch")
	done := b.valueLabelIR(call.ID, "matched")
	b.emit(asm.JEq.Imm(asm.R4, 0, yes), asm.JGT.Reg(asm.R4, asm.R3, no), asm.Sub.Reg(asm.R3, asm.R4))
	if n > 0 && m > 0 {
		if err := b.loadIR(a.ID, asm.R1); err != nil {
			return err
		}
		if err := b.loadIR(c.ID, asm.R2); err != nil {
			return err
		}
		last := n - 1
		if op == byteSlicePrefix {
			last = 0
		}
		for i := int64(0); i <= last; i++ {
			next := b.valueLabelIR(call.ID, fmt.Sprintf("next_candidate_%d", i))
			if op == byteSliceSuffix {
				b.emit(asm.JNE.Imm(asm.R3, int32(i), next))
			} else if i != 0 {
				b.emit(asm.JLT.Imm(asm.R3, int32(i), no))
			}
			for j := int64(0); j < min(n-i, m); j++ {
				if j != 0 {
					b.emit(asm.JEq.Imm(asm.R4, int32(j), yes))
				}
				b.emit(asm.LoadMem(asm.R0, asm.R1, int16(i+j), asm.Byte), asm.LoadMem(asm.R5, asm.R2, int16(j), asm.Byte), asm.JNE.Reg(asm.R0, asm.R5, next))
			}
			b.emit(asm.Ja.Label(yes))
			b.mark(next)
		}
	}
	b.mark(no)
	b.emit(asm.Mov.Imm(asm.R0, 0), asm.Ja.Label(done))
	b.mark(yes)
	b.emit(asm.Mov.Imm(asm.R0, 1))
	b.mark(done)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerSequenceCut(call *InstructionIR, operation byteSliceOperation, maximum, needleMaximum int64) error {
	if call == nil || call.Call == nil || operation != byteSliceCutPrefix && operation != byteSliceCutSuffix || maximum < 0 || needleMaximum < 0 ||
		max(maximum, needleMaximum) > maxStackBytes {
		return FormatError("bytes/string cut operation requires statically bounded input strings or slices")
	}
	dataOffset, hasData := b.tuplePtrSlotsIR[call]
	foundOffset, hasFound := b.tupleErrSlotsIR[call]
	if !hasData || !hasFound {
		return FormatError("%s.%s result descriptor was not allocated", call.Call.ExternalFunction().PkgPath, call.Call.ExternalFunction().Name)
	}
	source, needle := callArgumentValue(call, 0), callArgumentValue(call, 1)
	if source == nil || needle == nil {
		return FormatError("cut operation has invalid IR operands")
	}
	isString := isStringType(source.Type)
	if err := b.loadIR(source.ID, asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, dataOffset, asm.R0, asm.DWord))
	if err := b.loadByteSequenceLength(source, asm.R0); err != nil {
		return err
	}
	b.emit(asm.StoreMem(asm.R10, dataOffset+8, asm.R0, asm.DWord), asm.StoreImm(asm.R10, foundOffset, 0, asm.DWord))
	if !isString {
		capacityOffset, ok := b.sliceCapacitySlotsIR[source.ID]
		if !ok {
			return FormatError("cut operation source has no capacity descriptor")
		}
		b.emit(asm.LoadMem(asm.R0, asm.R10, capacityOffset, asm.DWord), asm.StoreMem(asm.R10, dataOffset+16, asm.R0, asm.DWord))
	}
	if err := b.loadByteSequenceLength(source, asm.R3); err != nil {
		return err
	}
	if err := b.loadByteSequenceLength(needle, asm.R4); err != nil {
		return err
	}
	done := b.valueLabelIR(call.ID, "sequence_cut_done")
	b.emit(asm.JLT.Reg(asm.R3, asm.R4, done))
	if needleMaximum != 0 {
		if err := b.loadIR(source.ID, asm.R1); err != nil {
			return err
		}
		if err := b.loadIR(needle.ID, asm.R2); err != nil {
			return err
		}
		for index := int64(0); index < needleMaximum; index++ {
			next := b.valueLabelIR(call.ID, fmt.Sprintf("sequence_cut_next_byte_%d", index))
			b.emit(asm.JLE.Imm(asm.R4, int32(index), next))
			if operation == byteSliceCutSuffix {
				b.emit(asm.Mov.Reg(asm.R5, asm.R3), asm.Sub.Reg(asm.R5, asm.R4), asm.Add.Imm(asm.R5, int32(index)), asm.Add.Reg(asm.R5, asm.R1), asm.LoadMem(asm.R0, asm.R5, 0, asm.Byte))
			} else {
				b.emit(asm.LoadMem(asm.R0, asm.R1, int16(index), asm.Byte))
			}
			b.emit(asm.LoadMem(asm.R5, asm.R2, int16(index), asm.Byte), asm.JNE.Reg(asm.R0, asm.R5, done))
			b.mark(next)
		}
	}
	b.emit(asm.StoreImm(asm.R10, foundOffset, 1, asm.DWord))
	if operation == byteSliceCutPrefix {
		b.emit(asm.LoadMem(asm.R0, asm.R10, dataOffset, asm.DWord), asm.Add.Reg(asm.R0, asm.R4), asm.StoreMem(asm.R10, dataOffset, asm.R0, asm.DWord))
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, dataOffset+8, asm.DWord), asm.Sub.Reg(asm.R0, asm.R4), asm.StoreMem(asm.R10, dataOffset+8, asm.R0, asm.DWord))
	if !isString && operation == byteSliceCutPrefix {
		b.emit(asm.LoadMem(asm.R0, asm.R10, dataOffset+16, asm.DWord), asm.Sub.Reg(asm.R0, asm.R4), asm.StoreMem(asm.R10, dataOffset+16, asm.R0, asm.DWord))
	}
	b.mark(done)
	return nil
}

func sequenceOp(fn *ExternalFunc) string {
	if fn == nil || fn.Object == nil || fn.Object.Pkg() == nil {
		return ""
	}
	obj := fn.Object
	switch obj.Pkg().Path() {
	case "slices":
		switch obj.Name() {
		case "Equal", "Contains", "Index":
			return obj.Name()
		}
	case "cmp":
		if obj.Name() == "Or" {
			return "Or"
		}
	}
	return ""
}

func sequenceOpIR(fn *ExternalFunc) string { return sequenceOp(fn) }

func sequenceBounds(call *InstructionIR, op string, a *functionAnalysis) (int64, types.Type, error) {
	if call == nil || call.Call == nil || call.Block == nil || call.Block.Function == nil || a == nil {
		return 0, nil, FormatError("slice operation is missing its IR analysis")
	}
	var elem types.Type
	var limit int64
	for i, id := range call.Call.Args {
		if i > 0 && op != "Equal" {
			break
		}
		arg := call.Block.Function.Value(id)
		if arg == nil {
			return 0, nil, FormatError("slice operation has an invalid IR operand")
		}
		sliceType, ok := types.Unalias(arg.Type).Underlying().(*types.Slice)
		if !ok || !isInteger(sliceType.Elem()) && !isBool(sliceType.Elem()) {
			return 0, nil, FormatError("bounded slice operation requires integer or boolean elements")
		}
		elem = sliceType.Elem()
		n, ok := boundedSliceLengthIR(arg, a, make(map[*ValueIR]bool))
		if arg.IsNil() {
			n, ok = 0, true
		}
		if !ok || n < 0 || a.sizes.Sizeof(elem) <= 0 || n > maxStackBytes/a.sizes.Sizeof(elem) {
			return 0, nil, FormatError("slice operation requires a statically bounded slice")
		}
		if i == 0 {
			limit = n
		} else {
			limit = min(limit, n)
		}
	}
	return limit, elem, nil
}

func (b *backend) lowerSequence(call *InstructionIR, op string) error {
	n, elem, err := sequenceBounds(call, op, b.analysis)
	if err != nil {
		return err
	}
	if call == nil || call.Call == nil || call.Block == nil || call.Block.Function == nil {
		return FormatError("slice operation is missing from module IR")
	}
	args := call.Call.Args
	left := call.Block.Function.Value(args[0])
	if left == nil {
		return FormatError("slice operation has an invalid first operand")
	}
	size := int(b.sizes.Sizeof(elem))
	end, done := b.valueLabelIR(call.ID, "seq_exhausted"), b.valueLabelIR(call.ID, "seq_done")
	if err := b.loadProvenSliceLengthIR(left, asm.R3); err != nil {
		return err
	}
	var right *ValueIR
	if op == "Equal" || op == "Contains" || op == "Index" {
		right = call.Block.Function.Value(args[1])
	}
	if op == "Equal" {
		if err := b.loadProvenSliceLengthIR(right, asm.R4); err != nil {
			return err
		}
		b.emit(asm.Mov.Imm(asm.R0, 0), asm.JNE.Reg(asm.R3, asm.R4, done))
	}
	if n > 0 {
		if err := b.loadIR(left.ID, asm.R1); err != nil {
			return err
		}
		if op != "Or" {
			if right == nil {
				return FormatError("slice operation has no comparison operand")
			}
			if err := b.loadIR(right.ID, asm.R2); err != nil {
				return err
			}
		}
	}
	for i := int64(0); i < n; i++ {
		off := int16(i * int64(size))
		b.emit(asm.JLE.Imm(asm.R3, int32(i), end), asm.LoadMem(asm.R4, asm.R1, off, asmSize(size)))
		b.normalize(asm.R4, elem)
		switch op {
		case "Equal":
			b.emit(asm.LoadMem(asm.R5, asm.R2, off, asmSize(size)))
			b.normalize(asm.R5, elem)
			b.emit(asm.Mov.Imm(asm.R0, 0), asm.JNE.Reg(asm.R4, asm.R5, done))
		case "Or":
			b.emit(asm.Mov.Reg(asm.R0, asm.R4), asm.JNE.Imm(asm.R0, 0, done))
		case "Contains", "Index":
			found := int32(1)
			if op == "Index" {
				found = int32(i)
			}
			b.emit(asm.Mov.Imm(asm.R0, found), asm.JEq.Reg(asm.R4, asm.R2, done))
		}
	}
	fallback := int32(0)
	if op == "Index" {
		fallback = -1
	} else if op == "Equal" {
		fallback = 1
	}
	b.mark(end)
	b.emit(asm.Mov.Imm(asm.R0, fallback))
	b.mark(done)
	return b.storeIR(call.ID, asm.R0)
}

func fnvWidth(fn *ExternalFunc) int {
	if !isExternalPackageFunction(fn, "hash/fnv") {
		return 0
	}
	switch fn.Name {
	case "New32a":
		return 32
	case "New64a":
		return 64
	}
	return 0
}

func fnvWidthIR(fn *ExternalFunc) int { return fnvWidth(fn) }

func fnvReceiver(call *InstructionIR) *InstructionIR {
	if call == nil || call.Call == nil || !call.Call.IsInvoke || call.Block == nil || call.Block.Function == nil {
		return nil
	}
	receiver := call.Block.Function.Value(call.Call.Value)
	if receiver == nil || receiver.Def == nil || receiver.Def.Operation != IROpCall || receiver.Def.Call == nil {
		return nil
	}
	if fnvWidth(receiver.Def.Call.ExternalFunction()) == 0 {
		return nil
	}
	return receiver.Def
}

func validateHasher(ctor *InstructionIR, a *functionAnalysis) error {
	if ctor == nil || ctor.Call == nil || ctor.Block == nil || ctor.Block.Function == nil {
		return FormatError("FNV constructor is missing from module IR")
	}
	width := fnvWidth(ctor.Call.ExternalFunction())
	result := ctor.Block.Function.Value(ctor.ID)
	if result == nil {
		return FormatError("FNV constructor has no result value")
	}
	for _, use := range result.Users {
		if use == nil || use.Operation != IROpCall || use.Call == nil || fnvReceiver(use) != ctor {
			return FormatError("FNV hasher cannot escape its creating function")
		}
		switch {
		case use.Call.Method != nil && use.Call.Method.Name() == "Write":
			if len(use.Call.Args) != 1 {
				return FormatError("FNV Write has invalid arguments")
			}
			arg := use.Block.Function.Value(use.Call.Args[0])
			n, ok := boundedByteSliceLength(arg, a)
			if !ok || n > maxStackBytes || !byteSliceBackingIsProven(arg, a) {
				return FormatError("FNV Write requires a bounded live byte slice")
			}
		case use.Call.Method != nil && use.Call.Method.Name() == fmt.Sprintf("Sum%d", width):
		default:
			return FormatError("FNV supports only Write and the matching integer sum")
		}
	}
	return nil
}

// Each constructor has a private scalar state slot. Write consumes bytes
// in order, including across multiple calls, and never retains its input.
func (b *backend) lowerHasher(call *InstructionIR) error {
	if call == nil || call.Call == nil || call.Block == nil || call.Block.Function == nil {
		return FormatError("FNV call is missing from module IR")
	}
	ctor := fnvReceiver(call)
	if ctor == nil {
		basis := int64(2166136261)
		if fnvWidth(call.Call.ExternalFunction()) == 64 {
			basis = -3750763034362895579
		}
		slot, ok := b.slotsIR[call.ID]
		if !ok {
			return FormatError("FNV constructor has no state slot")
		}
		b.emit(asm.LoadImm(asm.R0, basis, asm.DWord), asm.StoreMem(asm.R10, slot, asm.R0, asm.DWord))
		return nil
	}
	slot, ok := b.slotsIR[ctor.ID]
	if !ok {
		return FormatError("FNV constructor has no state slot")
	}
	if call.Call.Method == nil {
		return FormatError("FNV method call has no method declaration")
	}
	if call.Call.Method.Name() != "Write" {
		b.emit(asm.LoadMem(asm.R0, asm.R10, slot, asm.DWord))
		return b.storeIR(call.ID, asm.R0)
	}
	if len(call.Call.Args) != 1 {
		return FormatError("FNV Write has invalid arguments")
	}
	data := call.Block.Function.Value(call.Call.Args[0])
	n, bounded := boundedByteSliceLength(data, b.analysis)
	if !bounded || n < 0 || n > maxStackBytes {
		return FormatError("FNV Write requires a bounded live byte slice")
	}
	if err := b.loadProvenSliceLengthIR(data, asm.R2); err != nil {
		return err
	}
	if n > 0 {
		if err := b.loadIR(data.ID, asm.R1); err != nil {
			return err
		}
	}
	wide := fnvWidth(ctor.Call.ExternalFunction()) == 64
	if wide {
		b.emit(asm.LoadImm(asm.R4, 1099511628211, asm.DWord))
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, slot, asm.DWord))
	end := b.valueLabelIR(call.ID, "fnv_end")
	for i := int64(0); i < n; i++ {
		b.emit(asm.JLE.Imm(asm.R2, int32(i), end), asm.LoadMem(asm.R3, asm.R1, int16(i), asm.Byte), asm.Xor.Reg(asm.R0, asm.R3))
		if wide {
			b.emit(asm.Mul.Reg(asm.R0, asm.R4))
		} else {
			b.emit(asm.Mul.Imm(asm.R0, 16777619))
		}
	}
	b.mark(end)
	ptrOffset, ptrOK := b.tuplePtrSlotsIR[call]
	errOffset, errOK := b.tupleErrSlotsIR[call]
	if !ptrOK || !errOK {
		return FormatError("FNV Write result descriptor was not allocated")
	}
	b.emit(asm.StoreMem(asm.R10, slot, asm.R0, asm.DWord), asm.StoreMem(asm.R10, ptrOffset, asm.R2, asm.DWord), asm.StoreImm(asm.R10, errOffset, 0, asm.DWord))
	return nil
}

func (b *backend) loadProvenSliceLengthIR(value *ValueIR, register asm.Register) error {
	if value == nil {
		return FormatError("slice value is invalid")
	}
	if value.IsNil() {
		b.emit(asm.Mov.Imm(register, 0))
		return nil
	}
	if value.Function != nil {
		if layout, ok := staticSliceLayoutOfIR(value.Function, value, make(map[ValueID]bool)); ok {
			if layout.length < 0 || layout.length > math.MaxInt32 {
				return FormatError("proven slice length is outside the supported range")
			}
			b.emit(asm.Mov.Imm(register, int32(layout.length)))
			return nil
		}
	}
	if proof, ok := dynamicSliceProofForValueIR(value, b.analysis); ok &&
		proof.length.min != nil && proof.length.max != nil &&
		proof.length.min.Cmp(proof.length.max) == 0 && proof.length.min.IsInt64() {
		length := proof.length.min.Int64()
		if length < 0 || length > math.MaxInt32 {
			return FormatError("proven slice length is outside the supported range")
		}
		b.emit(asm.Mov.Imm(register, int32(length)))
		return nil
	}
	return b.loadSliceLengthIR(value, register)
}

func isWriteString(fn *ExternalFunc) bool {
	return isExternalPackageFunction(fn, "io") && fn.Name == "WriteString" && fn.Signature != nil && fn.Signature.Recv() == nil
}

func isWriteStringIR(fn *ExternalFunc) bool { return isWriteString(fn) }

type slogFieldValue struct {
	field    SlogField
	valueID  ValueID
	function *FunctionIR
	width    int
}

type slogCallSite struct {
	site       SlogSite
	fields     []slogFieldValue
	consumedIR map[*InstructionIR]bool
}

type slogCompilation struct {
	calls         map[*InstructionIR]*slogCallSite
	consumed      map[*FunctionIR]map[*InstructionIR]bool
	dataSections  []objectDataSection
	levelOffset   uint32
	droppedOffset uint32
}

func (compilation *slogCompilation) hasFunction(function *FunctionIR) bool {
	if compilation == nil || function == nil {
		return false
	}
	for call := range compilation.calls {
		if call != nil && call.Block != nil && call.Block.Function == function {
			return true
		}
	}
	return false
}

func (compilation *slogCompilation) site(call *InstructionIR) *slogCallSite {
	if compilation == nil {
		return nil
	}
	return compilation.calls[call]
}

func (compilation *slogCompilation) sites() []SlogSite {
	if compilation == nil {
		return nil
	}
	sites := make([]SlogSite, 0, len(compilation.calls))
	for _, call := range compilation.calls {
		sites = append(sites, call.site)
	}
	sort.Slice(sites, func(i, j int) bool { return sites[i].ID < sites[j].ID })
	return sites
}

func (compilation *slogCompilation) stringLiteralOmissions() map[*FunctionIR]map[*InstructionIR]bool {
	if compilation == nil {
		return nil
	}
	omitted := make(map[*FunctionIR]map[*InstructionIR]bool, len(compilation.consumed))
	for function, instructions := range compilation.consumed {
		copy := make(map[*InstructionIR]bool, len(instructions)+1)
		for instruction := range instructions {
			copy[instruction] = true
		}
		omitted[function] = copy
	}
	for call := range compilation.calls {
		if call == nil || call.Block == nil || call.Block.Function == nil {
			continue
		}
		function := call.Block.Function
		if omitted[function] == nil {
			omitted[function] = make(map[*InstructionIR]bool)
		}
		omitted[function][call] = true
	}
	return omitted
}

func (compilation *slogCompilation) addResources(resources map[string]mapResource, specs map[string]*ebpf.MapSpec, sources sourcePackageMap) error {
	if compilation == nil || len(compilation.calls) == 0 {
		return nil
	}
	const ringName = ".ruraq.slog"
	if _, exists := specs[ringName]; exists {
		return FormatError("slog transport map name %q conflicts with a declared map", ringName)
	}
	const ringBytes = 256 << 10
	resources[ringName] = mapResource{name: ringName, kind: ebpf.RingBuf, maxEntries: ringBytes, compilerManaged: true}
	specs[ringName] = &ebpf.MapSpec{Name: ringName, Type: ebpf.RingBuf, MaxEntries: ringBytes}
	var root *sourcePackage
	for _, source := range sources {
		if source.root {
			root = source
			break
		}
	}
	if root == nil || root.TypesSizes == nil {
		return FormatError("slog global variable layout is unavailable")
	}
	levelType, err := btfTypeForGo(types.Typ[types.Int32], root.PkgPath, root.TypesSizes)
	if err != nil {
		return FormatError("slog level BTF type: %v", err)
	}
	droppedType, err := btfTypeForGo(types.Typ[types.Uint64], root.PkgPath, root.TypesSizes)
	if err != nil {
		return FormatError("slog drop counter BTF type: %v", err)
	}
	compilation.dataSections = []objectDataSection{
		{
			name: ".rodata.slog", data: make([]byte, 4), size: 4, align: 4,
			variables: []objectDataVariable{{name: "ruraq_slog_level", offset: 0, size: 4, typeName: "int32", typ: levelType}},
		},
		{
			name: ".bss", size: 8, align: 8, writable: true, noBits: true,
			variables: []objectDataVariable{{name: "ruraq_slog_dropped", offset: 0, size: 8, typeName: "uint64", typ: droppedType}},
		},
	}
	return nil
}

func (compilation *slogCompilation) mergeDataSections(sections []objectDataSection) ([]objectDataSection, error) {
	if compilation == nil || len(compilation.dataSections) == 0 {
		return sections, nil
	}
	merged := append([]objectDataSection(nil), sections...)
	for _, synthetic := range compilation.dataSections {
		if synthetic.name == ".rodata.slog" {
			if compilation.levelOffset != 0 {
				return nil, FormatError("log/slog level variable has an invalid section offset")
			}
			merged = append(merged, synthetic)
			continue
		}
		index := -1
		for candidate := range merged {
			if merged[candidate].name == synthetic.name {
				index = candidate
				break
			}
		}
		if index < 0 {
			merged = append(merged, synthetic)
			continue
		}
		section := &merged[index]
		if section.noBits != synthetic.noBits || section.noBits && len(section.data) != 0 {
			return nil, FormatError("log/slog cannot share incompatible %s data section", synthetic.name)
		}
		align := max(uint64(1), synthetic.align)
		offset := alignDataSize(sectionSize(*section), align)
		if offset > uint64(^uint32(0)) || sectionSize(synthetic) > uint64(^uint32(0))-offset {
			return nil, FormatError("log/slog %s variables exceed the data section size limit", synthetic.name)
		}
		if !section.noBits {
			section.data = append(section.data, make([]byte, int(offset)-len(section.data))...)
			section.data = append(section.data, synthetic.data...)
		}
		section.size = offset + sectionSize(synthetic)
		section.align = max(section.align, align)
		section.writable = section.writable || synthetic.writable
		for _, variable := range synthetic.variables {
			variable.offset += uint32(offset)
			section.variables = append(section.variables, variable)
			switch variable.name {
			case "ruraq_slog_level":
				compilation.levelOffset = variable.offset
			case "ruraq_slog_dropped":
				compilation.droppedOffset = variable.offset
			}
		}
	}
	for _, section := range merged {
		for _, variable := range section.variables {
			switch variable.name {
			case "ruraq_slog_level":
				compilation.levelOffset = variable.offset
			case "ruraq_slog_dropped":
				compilation.droppedOffset = variable.offset
			}
		}
	}
	return merged, nil
}

func alignDataSize(size, alignment uint64) uint64 {
	if alignment <= 1 {
		return size
	}
	return (size + alignment - 1) &^ (alignment - 1)
}

type slogOperation struct {
	level    int32
	logAttrs bool
}

func resolveSlogOperation(function *ExternalFunc) (slogOperation, bool) {
	if !isExternalPackageFunction(function, "log/slog") || function.Signature == nil || function.Signature.Recv() != nil {
		return slogOperation{}, false
	}
	switch function.Name {
	case "Debug":
		return slogOperation{level: -4}, true
	case "Info":
		return slogOperation{level: 0}, true
	case "Warn":
		return slogOperation{level: 4}, true
	case "Error":
		return slogOperation{level: 8}, true
	case "LogAttrs":
		return slogOperation{logAttrs: true}, true
	default:
		return slogOperation{}, false
	}
}

func resolveSlogOperationIR(function *ExternalFunc) (slogOperation, bool) {
	return resolveSlogOperation(function)
}

func slogSourceError(function *FunctionIR, position token.Pos, err error) error {
	if function != nil && function.Source != nil && function.Source.Fset != nil {
		return wrapSourceError(function.Source.Fset, position, err)
	}
	return err
}

// preflightSlogCalls reports contracts that must be rejected before ordinary
// call-graph validation tries to compile context or logger construction code.
func preflightSlogCalls(entry *FunctionIR, _ sourcePackageMap) error {
	if entry == nil {
		return nil
	}
	queue := []*FunctionIR{entry}
	seen := make(map[*FunctionIR]bool)
	for len(queue) != 0 {
		function := queue[0]
		queue = queue[1:]
		if function == nil || seen[function] {
			continue
		}
		seen[function] = true
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				call := instruction.Call
				callee := call.ExternalFunction()
				if callee != nil && callee.PkgPath == "log/slog" {
					switch callee.Name {
					case "New", "SetDefault":
						return slogSourceError(function, instruction.Position, FormatError("log/slog.%s requires Go runtime semantics", callee.Name))
					case "LogAttrs":
						if len(call.Args) != 0 && !slogContextIsBackgroundIR(function.Value(call.Args[0])) {
							return slogSourceError(function, instruction.Position, FormatError("slog.LogAttrs context must be nil or context.Background() in eBPF"))
						}
					}
					continue
				}
				if callee != nil && (callee.PkgPath == "fmt" || callee.PkgPath == "log") &&
					(callee.Name == "Print" || callee.Name == "Println" || callee.Name == "Printf") {
					return slogSourceError(function, instruction.Position, FormatError("%s.%s requires Go runtime semantics; use log/slog or println", callee.PkgPath, callee.Name))
				}
				if call.StaticCallee != nil {
					queue = append(queue, call.StaticCallee)
				}
			}
		}
	}
	return nil
}

func isSlogFunction(function *ExternalFunc) bool {
	if !isExternalPackageFunction(function, "log/slog") || function.Signature == nil || function.Signature.Recv() != nil {
		return false
	}
	switch function.Name {
	case "Debug", "Info", "Warn", "Error", "LogAttrs", "Bool", "Int", "Int64", "Uint64", "String", "Duration", "Any", "Group":
		return true
	default:
		return false
	}
}
func isSlogFunctionIR(function *ExternalFunc) bool { return isSlogFunction(function) }

func isSlogAttrConstructor(function *ExternalFunc) bool {
	if !isExternalPackageFunction(function, "log/slog") || function.Signature == nil || function.Signature.Recv() != nil {
		return false
	}
	switch function.Name {
	case "Bool", "Int", "Int64", "Uint64", "String", "Duration", "Any", "Group":
		return true
	default:
		return false
	}
}
func isSlogAttrConstructorIR(function *ExternalFunc) bool { return isSlogAttrConstructor(function) }

func planSlogSites(functions []*FunctionIR, analyses map[*FunctionIR]*functionAnalysis, _ sourcePackageMap) (*slogCompilation, error) {
	compilation := &slogCompilation{calls: make(map[*InstructionIR]*slogCallSite), consumed: make(map[*FunctionIR]map[*InstructionIR]bool)}
	ids := make(map[uint16]string)
	for _, function := range functions {
		if function == nil {
			continue
		}
		analysis := analyses[function]
		if analysis == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				callee := instruction.Call.ExternalFunction()
				if callee != nil && callee.PkgPath == "log/slog" && (callee.Name == "New" || callee.Name == "SetDefault") {
					return nil, slogSourceError(function, instruction.Position, FormatError("log/slog.%s requires Go runtime semantics", callee.Name))
				}
				if callee != nil && (callee.PkgPath == "fmt" || callee.PkgPath == "log") &&
					(callee.Name == "Print" || callee.Name == "Println" || callee.Name == "Printf") {
					return nil, slogSourceError(function, instruction.Position, FormatError("%s.%s requires Go runtime semantics; use log/slog or println", callee.PkgPath, callee.Name))
				}
				operation, supported := resolveSlogOperation(callee)
				if !supported {
					continue
				}
				source := function.Source
				if source == nil || source.Fset == nil {
					return nil, FormatError("slog source location is unavailable for %s.%s", function.PkgPath, function.Name)
				}
				callSite, err := planSlogCallIR(instruction, operation, analysis)
				if err != nil {
					return nil, slogSourceError(function, instruction.Position, err)
				}
				position := source.Fset.Position(instruction.Position)
				file := position.Filename
				if relative, err := filepath.Rel(source.Dir, file); err == nil && relative != ".." && !strings.HasPrefix(relative, ".."+string(filepath.Separator)) {
					file = relative
				} else {
					file = filepath.Base(file)
				}
				idInput := fmt.Sprintf("%s:%s:%d:%d", function.PkgPath, filepath.ToSlash(file), position.Line, position.Column)
				digest := sha256.Sum256([]byte(idInput))
				id := binary.LittleEndian.Uint16(digest[:2])
				if id == 0 {
					id = 1
				}
				if previous, exists := ids[id]; exists && previous != idInput {
					return nil, slogSourceError(function, instruction.Position, FormatError("slog schema ID collision with %s", previous))
				}
				ids[id] = idInput
				callSite.site.ID, callSite.site.File, callSite.site.Line = id, filepath.ToSlash(file), position.Line
				compilation.calls[instruction] = callSite
				if compilation.consumed[function] == nil {
					compilation.consumed[function] = make(map[*InstructionIR]bool)
				}
				for consumed := range callSite.consumedIR {
					compilation.consumed[function][consumed] = true
				}
			}
		}
	}
	if len(compilation.calls) == 0 {
		return nil, nil
	}
	return compilation, nil
}

func planSlogCallIR(instruction *InstructionIR, operation slogOperation, analysis *functionAnalysis) (*slogCallSite, error) {
	if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil ||
		instruction.Block == nil || instruction.Block.Function == nil {
		return nil, FormatError("log/slog call is missing from module IR")
	}
	function := instruction.Block.Function
	call := instruction.Call
	args := call.Args
	consumed := make(map[*InstructionIR]bool)
	messageIndex, attrsIndex := 0, 1
	level := operation.level
	if operation.logAttrs {
		if len(args) < 3 {
			return nil, FormatError("slog.LogAttrs requires context, level, and message arguments")
		}
		if !slogContextIsBackgroundIR(function.Value(args[0])) {
			return nil, FormatError("slog.LogAttrs context must be nil or context.Background() in eBPF")
		}
		if value := function.Value(args[0]); value != nil && value.Def != nil && value.Def.Operation == IROpCall {
			consumed[value.Def] = true
		}
		constantLevel, ok := slogConstantIntIR(function.Value(args[1]))
		if !ok || constantLevel < -2147483648 || constantLevel > 2147483647 {
			return nil, FormatError("slog.LogAttrs level must be a compile-time int32 constant")
		}
		level = int32(constantLevel)
		messageIndex, attrsIndex = 2, 3
	}
	if len(args) <= messageIndex {
		return nil, FormatError("slog call has no message argument")
	}
	message, ok := slogConstantStringIR(function.Value(args[messageIndex]))
	if !ok {
		return nil, FormatError("log/slog message must be a compile-time string constant")
	}
	var elements []ValueID
	if attrsIndex < len(args) {
		var valid bool
		elements, valid = staticSlogVariadicIR(function.Value(args[attrsIndex]), function, consumed)
		if !valid {
			return nil, FormatError("log/slog attributes must be a static variadic call-site literal")
		}
	}
	fields, err := parseSlogAttributesIR(elements, nil, function, analysis, consumed)
	if err != nil {
		return nil, err
	}
	site := &slogCallSite{
		site:       SlogSite{Level: level, Message: message},
		consumedIR: consumed,
	}
	var offset int
	for _, field := range fields {
		alignment := min(max(field.width, 1), 8)
		offset = alignTo(offset, alignment)
		field.field.Offset = uint16(16 + offset)
		site.site.Fields = append(site.site.Fields, field.field)
		site.fields = append(site.fields, field)
		offset += field.width
	}
	recordSize := alignTo(16+offset, 8)
	if recordSize > 4096 {
		return nil, FormatError("slog record is %d bytes; maximum is 4096 bytes", recordSize)
	}
	site.site.RecordSize = uint16(recordSize)
	return site, nil
}

func slogContextIsBackgroundIR(value *ValueIR) bool {
	value = slogUnboxIR(value, nil)
	if value == nil {
		return false
	}
	if value.IsNil() {
		return true
	}
	if value.Def == nil || value.Def.Operation != IROpCall || value.Def.Call == nil {
		return false
	}
	callee := value.Def.Call.ExternalFunction()
	return isExternalPackageFunction(callee, "context") && callee.Name == "Background" && len(value.Def.Call.Args) == 0
}

func slogConstantStringIR(value *ValueIR) (string, bool) {
	value = slogUnboxIR(value, nil)
	if value == nil || value.Kind != ValConst || value.Const == nil || value.Const.Kind() != constant.String {
		return "", false
	}
	return constant.StringVal(value.Const), true
}

func slogConstantIntIR(value *ValueIR) (int64, bool) {
	for value != nil && value.Def != nil && len(value.Def.Args) == 1 {
		switch value.Def.Operation {
		case IROpConvert, IROpChangeType:
			value = value.Function.Value(value.Def.Args[0])
		default:
			return constantInt64ValueIR(value)
		}
	}
	return constantInt64ValueIR(value)
}

func slogUnboxIR(value *ValueIR, consumed map[*InstructionIR]bool) *ValueIR {
	for value != nil && value.Def != nil && len(value.Def.Args) == 1 {
		switch value.Def.Operation {
		case IROpMakeInterface:
			if consumed != nil {
				consumed[value.Def] = true
			}
			value = value.Function.Value(value.Def.Args[0])
		case IROpChangeInterface, IROpChangeType, IROpConvert:
			value = value.Function.Value(value.Def.Args[0])
		default:
			return value
		}
	}
	return value
}

func staticSlogVariadicIR(value *ValueIR, function *FunctionIR, consumed map[*InstructionIR]bool) ([]ValueID, bool) {
	if function == nil {
		return nil, false
	}
	value = slogUnboxIR(value, consumed)
	if value == nil {
		return nil, false
	}
	if value.IsNil() {
		return nil, true
	}
	if value.Def == nil || value.Def.Operation != IROpSlice || len(value.Def.Args) != 4 {
		return nil, false
	}
	slice := value.Def
	base := slogSliceBackingIR(function.Value(slice.Args[0]))
	if base == nil || base.Def == nil || base.Def.Operation != IROpAlloc {
		return nil, false
	}
	pointer, ok := types.Unalias(base.Type).Underlying().(*types.Pointer)
	if !ok {
		return nil, false
	}
	array, ok := types.Unalias(pointer.Elem()).Underlying().(*types.Array)
	if !ok {
		return nil, false
	}
	low, high := int64(0), array.Len()
	if slice.Args[1] != NoValue {
		var valid bool
		low, valid = slogConstantIntIR(function.Value(slice.Args[1]))
		if !valid {
			return nil, false
		}
	}
	if slice.Args[2] != NoValue {
		var valid bool
		high, valid = slogConstantIntIR(function.Value(slice.Args[2]))
		if !valid {
			return nil, false
		}
	}
	length := high - low
	if low < 0 || length < 0 || length > 256 || high > array.Len() {
		return nil, false
	}
	values := make([]ValueID, length)
	seen := make([]bool, length)
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpStore || len(instruction.Args) != 2 {
				continue
			}
			address := function.Value(instruction.Args[0])
			if address == nil || address.Def == nil || address.Def.Operation != IROpIndexAddr || len(address.Def.Args) != 2 {
				continue
			}
			if slogSliceBackingIR(function.Value(address.Def.Args[0])) != base {
				continue
			}
			position, valid := slogConstantIntIR(function.Value(address.Def.Args[1]))
			if !valid || position < low || position >= high {
				return nil, false
			}
			index := int(position - low)
			if seen[index] {
				return nil, false
			}
			stored := slogUnboxIR(function.Value(instruction.Args[1]), consumed)
			if stored == nil {
				return nil, false
			}
			values[index] = stored.ID
			seen[index] = true
			consumed[address.Def] = true
			consumed[instruction] = true
		}
	}
	for _, initialized := range seen {
		if !initialized {
			return nil, false
		}
	}
	consumed[slice] = true
	consumed[base.Def] = true
	return values, true
}

func slogSliceBackingIR(value *ValueIR) *ValueIR {
	for value != nil && value.Def != nil {
		switch value.Def.Operation {
		case IROpSlice:
			if len(value.Def.Args) != 4 {
				return value
			}
			value = value.Function.Value(value.Def.Args[0])
		case IROpChangeType, IROpConvert:
			if len(value.Def.Args) != 1 {
				return value
			}
			value = value.Function.Value(value.Def.Args[0])
		default:
			return value
		}
	}
	return value
}

func parseSlogAttributesIR(elements []ValueID, groups []string, function *FunctionIR, analysis *functionAnalysis, consumed map[*InstructionIR]bool) ([]slogFieldValue, error) {
	var fields []slogFieldValue
	for index := 0; index < len(elements); {
		value := slogUnboxIR(function.Value(elements[index]), consumed)
		if value != nil && value.Def != nil && value.Def.Operation == IROpCall && value.Def.Call != nil &&
			isSlogAttrConstructorIR(value.Def.Call.ExternalFunction()) {
			attribute, err := parseSlogConstructorIR(value.Def, groups, function, analysis, consumed)
			if err != nil {
				return nil, err
			}
			fields = append(fields, attribute...)
			index++
			continue
		}
		if index+1 >= len(elements) {
			return nil, FormatError("log/slog key-value arguments must be balanced")
		}
		key, ok := slogConstantStringIR(function.Value(elements[index]))
		if !ok {
			return nil, FormatError("log/slog attribute keys must be compile-time string constants")
		}
		field, err := makeSlogFieldIR(key, groups, slogUnboxIR(function.Value(elements[index+1]), consumed), analysis)
		if err != nil {
			return nil, err
		}
		fields = append(fields, field)
		index += 2
	}
	return fields, nil
}

func parseSlogConstructorIR(instruction *InstructionIR, groups []string, function *FunctionIR, analysis *functionAnalysis, consumed map[*InstructionIR]bool) ([]slogFieldValue, error) {
	if instruction == nil || instruction.Operation != IROpCall || instruction.Call == nil {
		return nil, FormatError("log/slog attribute constructor is missing from module IR")
	}
	callee := instruction.Call.ExternalFunction()
	args := instruction.Call.Args
	if !isSlogAttrConstructorIR(callee) || len(args) < 2 {
		return nil, FormatError("log/slog attribute constructor has invalid arguments")
	}
	key, ok := slogConstantStringIR(function.Value(args[0]))
	if !ok {
		return nil, FormatError("log/slog attribute keys must be compile-time string constants")
	}
	consumed[instruction] = true
	if callee.Name == "Group" {
		children, valid := staticSlogVariadicIR(function.Value(args[len(args)-1]), function, consumed)
		if !valid {
			return nil, FormatError("slog.Group attributes must be a static variadic call-site literal")
		}
		path := append(append([]string(nil), groups...), key)
		return parseSlogAttributesIR(children, path, function, analysis, consumed)
	}
	if len(args) != 2 {
		return nil, FormatError("log/slog.%s requires a key and value", callee.Name)
	}
	field, err := makeSlogFieldIR(key, groups, slogUnboxIR(function.Value(args[1]), consumed), analysis)
	if err != nil {
		return nil, err
	}
	return []slogFieldValue{field}, nil
}

func makeSlogFieldIR(key string, groups []string, value *ValueIR, analysis *functionAnalysis) (slogFieldValue, error) {
	if value == nil {
		return slogFieldValue{}, FormatError("log/slog attribute %q has no concrete value", key)
	}
	typ := types.Unalias(value.Type)
	field := SlogField{Key: key, GroupPath: append([]string(nil), groups...)}
	width := 0
	switch {
	case isBool(typ):
		field.Kind, width = "bool", 1
	case isTimeDurationType(typ):
		field.Kind, width = "duration", 8
	case isSyscallErrnoType(typ):
		field.Kind, width = "errno", 4
	case isCommType(typ):
		field.Kind, width = "comm", 16
	case isNetipAddrType(typ):
		field.Kind, width = "addr", 17
	case isNetipAddrPortType(typ):
		field.Kind, width = "addrport", 20
	case isStringType(typ):
		maximum, bounded := boundedStringLengthIR(value, analysis, make(map[*ValueIR]bool))
		if !bounded || maximum < 0 || maximum > 2048 {
			return slogFieldValue{}, FormatError("log/slog string attribute %q has no fixed bound of at most 2048 bytes", key)
		}
		field.Kind, field.Size, width = "string", uint16(maximum), 2+int(maximum)
	case isInteger(typ):
		size := scalarWidth(typ) / 8
		if size != 1 && size != 2 && size != 4 && size != 8 {
			return slogFieldValue{}, FormatError("log/slog integer attribute %q has unsupported width %d", key, size*8)
		}
		if isSigned(typ) {
			field.Kind = "int64"
		} else {
			field.Kind = "uint64"
		}
		width = size
	default:
		return slogFieldValue{}, FormatError("log/slog attribute %q has unsupported type %s", key, typ)
	}
	if field.Size == 0 {
		field.Size = uint16(width)
	}
	return slogFieldValue{field: field, valueID: value.ID, function: value.Function, width: width}, nil
}

func (b *backend) lowerSlogCall(call *InstructionIR, site *slogCallSite) error {
	if call == nil || site == nil || site.site.RecordSize < 16 || site.site.RecordSize > 4096 {
		return FormatError("log/slog call has no valid static record schema")
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	skip := b.valueLabelIR(call.ID, "slog_disabled")
	full := b.valueLabelIR(call.ID, "slog_full")
	done := b.valueLabelIR(call.ID, "slog_done")
	b.emit(
		asm.Instruction{OpCode: asm.LoadImmOp(asm.DWord), Dst: asm.R1, Src: asm.PseudoMapValue, Constant: int64(b.slog.levelOffset)}.WithReference(".rodata.slog"),
		asm.LoadMem(asm.R1, asm.R1, 0, asm.Word),
		asm.LSh.Imm(asm.R1, 32),
		asm.ArSh.Imm(asm.R1, 32),
		asm.JSGT.Imm(asm.R1, site.site.Level, skip),
		asm.LoadMapPtr(asm.R1, 0).WithReference(".ruraq.slog"),
		asm.Mov.Imm(asm.R2, int32(site.site.RecordSize)),
		asm.Mov.Imm(asm.R3, 0),
		kernelHelperInstruction(asm.FnRingbufReserve),
		asm.JEq.Imm(asm.R0, 0, full),
		asm.Mov.Reg(asm.R8, asm.R0),
	)
	// Clear the fixed-size payload so padding and clipped string tails never
	// expose bytes from an older ring-buffer record.
	zeroLoop := b.valueLabelIR(call.ID, "slog_zero_loop")
	b.emit(asm.Mov.Reg(asm.R1, asm.R8), asm.Mov.Imm(asm.R2, int32(site.site.RecordSize/8)))
	b.mark(zeroLoop)
	b.emit(asm.StoreImm(asm.R1, 0, 0, asm.DWord), asm.Add.Imm(asm.R1, 8), asm.Sub.Imm(asm.R2, 1), asm.JGT.Imm(asm.R2, 0, zeroLoop))
	b.emit(
		kernelHelperInstruction(asm.FnKtimeGetNs),
		asm.StoreMem(asm.R8, 0, asm.R0, asm.DWord),
		asm.StoreImm(asm.R8, 8, int64(site.site.ID), asm.Half),
		asm.StoreImm(asm.R8, 10, 0, asm.Half),
		kernelHelperInstruction(asm.FnGetSmpProcessorId),
		asm.StoreMem(asm.R8, 12, asm.R0, asm.Word),
	)
	for _, field := range site.fields {
		if field.function == nil {
			return FormatError("log/slog field %q has no owning IR function", field.field.Key)
		}
		value := field.function.Value(field.valueID)
		if value == nil {
			return FormatError("log/slog field %q has no IR value", field.field.Key)
		}
		offset := int16(field.field.Offset)
		switch field.field.Kind {
		case "string":
			maximum := int64(field.field.Size)
			lengthReady := b.valueLabelIR(call.ID, fmt.Sprintf("slog_string_len_%d", offset))
			if err := b.loadStringLength(value, asm.R1); err != nil {
				return err
			}
			b.emit(asm.JLE.Imm(asm.R1, int32(maximum), lengthReady), asm.StoreImm(asm.R8, 10, 1, asm.Half))
			b.mark(lengthReady)
			if err := b.loadStringLength(value, asm.R2); err != nil {
				return err
			}
			within := b.valueLabelIR(call.ID, fmt.Sprintf("slog_string_bound_%d", offset))
			b.emit(asm.JLE.Imm(asm.R2, int32(maximum), within), asm.Mov.Imm(asm.R2, int32(maximum)))
			b.mark(within)
			b.emit(asm.StoreMem(asm.R8, offset, asm.R2, asm.Half))
			if maximum > 0 {
				if err := b.loadIR(value.ID, asm.R1); err != nil {
					return err
				}
				for index := int64(0); index < maximum; index++ {
					next := b.valueLabelIR(call.ID, fmt.Sprintf("slog_string_next_%d_%d", offset, index))
					b.emit(asm.JLE.Imm(asm.R2, int32(index), next), asm.LoadMem(asm.R0, asm.R1, int16(index), asm.Byte), asm.StoreMem(asm.R8, offset+2+int16(index), asm.R0, asm.Byte))
					b.mark(next)
				}
			}
		case "comm":
			if err := b.storeSlogAggregateBytes(value, asm.R8, offset, 16); err != nil {
				return err
			}
		case "addr", "addrport":
			if err := b.storeSlogAddress(value, asm.R8, offset, field.field.Kind == "addrport"); err != nil {
				return err
			}
		default:
			if err := b.loadIR(value.ID, asm.R0); err != nil {
				return err
			}
			b.normalize(asm.R0, value.Type)
			b.emit(asm.StoreMem(asm.R8, offset, asm.R0, asmSize(field.width)))
		}
	}
	b.emit(asm.Mov.Reg(asm.R1, asm.R8), asm.Mov.Imm(asm.R2, 0), kernelHelperInstruction(asm.FnRingbufSubmit), asm.Ja.Label(done))
	b.mark(full)
	b.emit(
		asm.Instruction{OpCode: asm.LoadImmOp(asm.DWord), Dst: asm.R1, Src: asm.PseudoMapValue, Constant: int64(b.slog.droppedOffset)}.WithReference(".bss"),
		asm.Mov.Imm(asm.R2, 1),
		asm.StoreXAdd(asm.R1, asm.R2, asm.DWord),
		asm.Ja.Label(done),
	)
	b.mark(skip)
	b.emit(asm.Ja.Label(done))
	b.mark(done)
	return nil
}

func (b *backend) storeSlogAggregateBytes(value *ValueIR, destination asm.Register, offset int16, size int) error {
	if err := b.loadAggregateAddress(value, asm.R1); err != nil {
		return err
	}
	for index := 0; index < size; index++ {
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(index), asm.Byte), asm.StoreMem(destination, offset+int16(index), asm.R0, asm.Byte))
	}
	return nil
}

func (b *backend) storeSlogAddress(value *ValueIR, destination asm.Register, offset int16, withPort bool) error {
	if err := b.loadAggregateAddress(value, asm.R1); err != nil {
		return err
	}
	for index := 0; index < 16; index++ {
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(index), asm.Byte), asm.StoreMem(destination, offset+int16(index), asm.R0, asm.Byte))
	}
	b.emit(asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte))
	isV4 := b.newLabel("slog_addr_v4")
	familyDone := b.newLabel("slog_addr_family_done")
	b.emit(asm.JEq.Imm(asm.R0, netipKindV4, isV4), asm.StoreImm(destination, offset+16, 6, asm.Byte), asm.Ja.Label(familyDone))
	b.mark(isV4)
	b.emit(asm.StoreImm(destination, offset+16, 4, asm.Byte))
	b.mark(familyDone)
	if withPort {
		b.emit(asm.LoadMem(asm.R0, asm.R1, netipPortOffset, asm.Half), asm.StoreMem(destination, offset+18, asm.R0, asm.Half))
	}
	return nil
}

type stdlibLowerer struct {
	slog *slogCompilation
}

func (l *stdlibLowerer) reservedRegs(fn *FunctionIR) []asm.Register {
	if l.slog != nil && l.slog.hasFunction(fn) {
		return []asm.Register{asm.R8}
	}
	return nil
}

func (l *stdlibLowerer) reserveStack(_ *backend) error { return nil }

func (l *stdlibLowerer) lower(_ *backend, _ *BlockIR, _ *InstructionIR) (bool, error) {
	return false, nil
}

type stdlibPackageHandler func(b *backend, callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error)

var stdlibPackageHandlers = map[string]stdlibPackageHandler{
	"encoding/binary": func(b *backend, callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error) {
		operation, ok := resolveBinaryEndianOperationIR(calleeExt)
		if !ok {
			return true, FormatError("encoding/binary.%s is outside the supported fixed-width endian subset", calleeExt.Name)
		}
		return true, b.lowerBinaryEndianCallIR(callIR, operation)
	},
	"bytes": func(b *backend, callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error) {
		operation, ok := resolveByteSliceOperationIR(calleeExt)
		if !ok {
			return true, FormatError("bytes.%s is outside the supported slice comparison subset", calleeExt.Name)
		}
		if operation == byteSliceCutPrefix || operation == byteSliceCutSuffix {
			if err := b.initializeExactCutSliceDescriptorsIR(callIR); err != nil {
				return true, err
			}
		}
		return true, b.lowerStdlibByteSliceCallIR(callIR, operation)
	},
	"strings": func(b *backend, callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error) {
		operation, ok := resolveStringSequenceOperationIR(calleeExt)
		if !ok {
			return true, FormatError("strings.%s is outside the supported bounded string subset", calleeExt.Name)
		}
		return true, b.lowerStdlibStringSequenceCallIR(callIR, operation)
	},
	"math/rand/v2": func(b *backend, callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error) {
		if _, ok := resolveMathRandV2OperationIR(calleeExt); ok {
			return true, b.lowerMathRandV2Call(callIR)
		}
		return false, nil
	},
	"time": func(b *backend, callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error) {
		if operation, ok := resolveTimeStdlibOperationIR(calleeExt); ok {
			if err := validateTimeStdlibCall(callIR, operation); err != nil {
				return true, err
			}
			return true, b.lowerTimeStdlibCall(callIR, operation)
		}
		return false, nil
	},
	"math/bits": func(b *backend, callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error) {
		if isMathBitsFunctionIR(calleeExt) {
			operation, ok := resolveStdlibOperationIR(calleeExt)
			if !ok {
				return true, FormatError("math/bits.%s is outside the supported computational subset", calleeExt.Name)
			}
			return true, b.lowerStdlibCall(callIR, operation)
		}
		return false, nil
	},
	"net/netip": func(b *backend, callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error) {
		if operation, ok := resolveNetipOperationIR(calleeExt); ok {
			return true, b.lowerNetipCall(callIR, operation)
		}
		return false, nil
	},
	"slices": func(b *backend, callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error) {
		if operation := sequenceOpIR(calleeExt); operation != "" {
			return true, b.lowerSequence(callIR, operation)
		}
		return false, nil
	},
	"cmp": func(b *backend, callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error) {
		if operation := sequenceOpIR(calleeExt); operation != "" {
			return true, b.lowerSequence(callIR, operation)
		}
		return false, nil
	},
	"errors": func(b *backend, callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error) {
		if isErrorsIsFunctionIR(calleeExt) {
			return true, b.lowerErrorsIsCall(callIR)
		}
		return false, nil
	},
}

func (b *backend) lowerStdlibPackageCall(callIR *InstructionIR, calleeExt *ExternalFunc) (bool, error) {
	handler, ok := stdlibPackageHandlers[calleeExt.PkgPath]
	if !ok {
		return false, nil
	}
	return handler(b, callIR, calleeExt)
}

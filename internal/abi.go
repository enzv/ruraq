// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Subprogram calling convention and ABI
//
// Entry functions follow the selected Linux BPF program ABI and return one result in
// R0. User-defined functions follow the private ruraq subprogram ABI, which maps source
// parameters and results to registers and caller-owned stack buffers separately from
// kernel helper and kfunc dispatch.
//
// A scalar result uses R0. Scalar parameters use R1 through R5, with at most five
// register slots in total.
//
// Aggregate results and multi-value tuples use an indirect result. R1 points to
// caller-owned stack storage, and R2 through R5 carry up to four explicit register
// slots. The callee writes fields at Go ABI offsets in the result storage.
//
// A slice parameter consumes three register slots for its data pointer, length, and
// capacity. Receivers, explicit parameters, closure captures, hidden result pointers,
// and asynchronous failure flags share the same five-slot budget. Calls that exceed it
// are rejected.
//
// Indirect results may contain booleans, integers, float32, float64, and fixed
// arrays or structs composed recursively of those types. Strings, pointers, slices,
// maps, interfaces, and channels are not valid tuple members. Emitted BTF function
// prototypes match the indirect result ABI.
package internal

import (
	"errors"
	"fmt"
	"go/token"
	"go/types"
	"math"
	"os"
	"slices"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
)

const trampolineSlotSize = 8

const defaultHostKernelBTFPath = "/sys/kernel/btf/vmlinux"

// hostKernelBTFPath is the default kernel BTF source when no explicit
// -kernel-btf or CompileOptions.KernelBTF is supplied. Tests may override it.
var hostKernelBTFPath = defaultHostKernelBTFPath

type kernelBTFLoader struct {
	explicit *btf.Spec
	path     string
	loaded   bool
	spec     *btf.Spec
	err      error
}

func (l *kernelBTFLoader) load() (*btf.Spec, error) {
	if l != nil && l.explicit != nil {
		return l.explicit, nil
	}
	if l != nil && l.loaded {
		return l.spec, l.err
	}
	path := hostKernelBTFPath
	if l != nil && l.path != "" {
		path = l.path
	}
	spec, err := btf.LoadSpec(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			err = FormatError("ruraq: default kernel BTF %s is unavailable (%v); pass -kernel-btf <path> or set CompileOptions.KernelBTF", path, err)
		} else {
			err = WrapError(fmt.Sprintf("ruraq: load kernel BTF %s", path), err)
		}
	}
	if l != nil {
		l.loaded = true
		l.spec = spec
		l.err = err
	}
	return spec, err
}

func (contract *programContract) ensureKernelBTF() (*btf.Spec, error) {
	if contract.kernelBTF != nil {
		return contract.kernelBTF, nil
	}
	spec, err := contract.btfLoader.load()
	if err != nil {
		return nil, err
	}
	contract.kernelBTF = spec
	return spec, nil
}

func (contract *programContract) resolveEntryABI() error {
	if contract.contextBTF != "" {
		return contract.resolveBTFContextABI()
	}
	if !contract.trampoline && contract.kind != ebpf.Extension {
		return nil
	}
	if _, err := contract.ensureKernelBTF(); err != nil {
		return err
	}
	if contract.kind == ebpf.StructOps {
		return contract.resolveStructOpsABI()
	}
	target := contract.attachTo
	var proto *btf.FuncProto
	if contract.id == contractBTFTracepoint {
		btfName := "btf_trace_" + target
		typ, err := contract.kernelBTF.AnyTypeByName(btfName)
		if err != nil {
			return WrapError("ruraq: resolve BTF "+contract.name+" target "+btfName, err)
		}
		ptr, ok := btf.UnderlyingType(typ).(*btf.Pointer)
		if !ok {
			return FormatError("ruraq: BTF tracepoint %q (%s) is not a function pointer", target, btfName)
		}
		fp, ok := btf.UnderlyingType(ptr.Target).(*btf.FuncProto)
		if !ok {
			return FormatError("ruraq: BTF tracepoint %q (%s) has no function prototype", target, btfName)
		}
		// Strip the leading synthetic `void *__data` parameter.
		trimmed := *fp
		if len(trimmed.Params) > 0 {
			trimmed.Params = trimmed.Params[1:]
		}
		proto = &trimmed
	} else {
		if contract.kind == ebpf.LSM {
			target = "bpf_lsm_" + target
		}
		var function *btf.Func
		if err := contract.kernelBTF.TypeByName(target, &function); err != nil {
			return WrapError("ruraq: resolve BTF "+contract.name+" target "+target, err)
		}
		var ok bool
		proto, ok = btf.UnderlyingType(function.Type).(*btf.FuncProto)
		if !ok {
			return FormatError("ruraq: %s target %q has no BTF function prototype", contract.name, target)
		}
		if contract.kind == ebpf.Extension {
			if function.Linkage != btf.GlobalFunc {
				return FormatError("ruraq: replacement target %q must be a global BPF function", contract.attachTo)
			}
			if trampolineBasicKind(proto.Return) != contract.result {
				return FormatError("ruraq: replacement target %q must return %s", contract.attachTo, types.Typ[contract.result])
			}
			if len(proto.Params) > len(currentBPF.Subprogram.ArgumentRegisters) {
				return FormatError("ruraq: replacement target %q exceeds the BPF register argument limit", contract.attachTo)
			}
		}
	}
	contract.btfProto = proto
	arguments := make([]btf.Type, 0, len(proto.Params)+1)
	for _, parameter := range proto.Params {
		arguments = append(arguments, parameter.Type)
	}
	if contract.attachType == ebpf.AttachLSMMac {
		if trampolineBasicKind(proto.Return) != types.Int32 {
			return FormatError("ruraq: LSM hook %q must return int32", contract.attachTo)
		}
		// The MAC trampoline adds the previous decision after the hook
		// arguments. A hook's reference BTF excludes this synthetic slot.
		arguments = append(arguments, proto.Return)
	} else if contract.attachType == ebpf.AttachTraceFExit {
		if _, void := btf.UnderlyingType(proto.Return).(*btf.Void); !void {
			arguments = append(arguments, proto.Return)
		}
	}
	if len(arguments) > math.MaxInt16/trampolineSlotSize+1 {
		return FormatError("ruraq: %s target %q exceeds the BPF argument offset range", contract.name, target)
	}
	contract.entryABI = make([]types.BasicKind, len(arguments))
	for index, argument := range arguments {
		contract.entryABI[index] = trampolineBasicKind(argument)
	}
	return nil
}

func (contract *programContract) resolveStructOpsABI() error {
	typeName, memberName, ok := strings.Cut(contract.attachTo, ":")
	if !ok || typeName == "" || memberName == "" {
		return FormatError("ruraq: struct_ops target must identify an operations type and callback member")
	}
	var operations *btf.Struct
	if err := contract.kernelBTF.TypeByName(typeName, &operations); err != nil {
		return WrapError("ruraq: resolve struct_ops type "+typeName, err)
	}
	index := slices.IndexFunc(operations.Members, func(member btf.Member) bool {
		return member.Name == memberName
	})
	if index < 0 {
		return FormatError("ruraq: struct_ops target %q has no callback %q", typeName, memberName)
	}
	member := operations.Members[index]
	const pointerSize = 8
	if member.BitfieldSize != 0 || member.Offset%(pointerSize*8) != 0 ||
		operations.Size < pointerSize || member.Offset.Bytes() > operations.Size-pointerSize {
		return FormatError("ruraq: struct_ops callback %q lies outside an aligned pointer slot", contract.attachTo)
	}
	pointer, ok := btf.As[*btf.Pointer](member.Type)
	if !ok {
		return FormatError("ruraq: struct_ops member %q must be a function pointer", contract.attachTo)
	}
	proto, ok := btf.As[*btf.FuncProto](pointer.Target)
	if !ok {
		return FormatError("ruraq: struct_ops callback %q has no function prototype", contract.attachTo)
	}
	if _, void := btf.UnderlyingType(proto.Return).(*btf.Void); void {
		contract.allowVoidReturn = true
	} else if trampolineBasicKind(proto.Return) != contract.result {
		return FormatError("ruraq: struct_ops callback %q must return %s", contract.attachTo, types.Typ[contract.result])
	}
	contract.btfProto = proto
	contract.entryABI = make([]types.BasicKind, len(proto.Params))
	for i, param := range proto.Params {
		contract.entryABI[i] = trampolineBasicKind(param.Type)
	}
	// The loader matches this member by name against the target operations
	// struct. Its offset in the compact ELF value is independent of that layout.
	contract.structOps = &btf.Struct{Name: typeName, Size: pointerSize, Members: []btf.Member{
		{Name: memberName, Type: pointer},
	}}
	return nil
}

func (contract *programContract) resolveBTFContextABI() error {
	if _, err := contract.ensureKernelBTF(); err != nil {
		return err
	}
	typ, err := contract.kernelBTF.AnyTypeByName(contract.contextBTF)
	if err != nil {
		return WrapError("ruraq: resolve BTF context "+contract.contextBTF, err)
	}
	context, ok := btf.UnderlyingType(typ).(*btf.Struct)
	if !ok {
		return FormatError("ruraq: BTF context %s must denote a struct", contract.contextBTF)
	}
	reads := slices.Clone(contract.contextFields)
	for index, read := range reads {
		if read.member == "" {
			continue
		}
		indexOfMember := slices.IndexFunc(context.Members, func(member btf.Member) bool {
			return member.Name == read.member
		})
		if indexOfMember < 0 {
			return FormatError("ruraq: BTF context %s has no %s member", contract.contextBTF, read.member)
		}
		member := context.Members[indexOfMember]
		integer, ok := btf.UnderlyingType(member.Type).(*btf.Int)
		width := uint32(read.size.Sizeof())
		if !ok || integer.Encoding != btf.Unsigned || integer.Size != width || member.BitfieldSize != 0 {
			return FormatError("ruraq: BTF context %s.%s requires an unsigned %d-byte scalar", contract.contextBTF, read.member, width)
		}
		offset := member.Offset.Bytes()
		if member.Offset%btf.Bits(width*8) != 0 || offset > math.MaxInt16 ||
			offset > context.Size || width > context.Size-offset {
			return FormatError("ruraq: BTF context %s.%s offset %d bits is outside the aligned BPF load range", contract.contextBTF, read.member, member.Offset)
		}
		reads[index].offset = int16(offset)
	}
	contract.contextFields = reads
	return nil
}

func trampolineBasicKind(typ btf.Type) types.BasicKind {
	integer, ok := btf.UnderlyingType(typ).(*btf.Int)
	if !ok {
		return types.Invalid
	}
	var kinds [4]types.BasicKind
	switch integer.Encoding {
	case btf.Signed:
		kinds = [4]types.BasicKind{types.Int8, types.Int16, types.Int32, types.Int64}
	case btf.Unsigned:
		kinds = [4]types.BasicKind{types.Uint8, types.Uint16, types.Uint32, types.Uint64}
	case btf.Bool:
		if integer.Size == 1 {
			return types.Bool
		}
	}
	switch integer.Size {
	case 1:
		return kinds[0]
	case 2:
		return kinds[1]
	case 4:
		return kinds[2]
	case 8:
		return kinds[3]
	default:
		return types.Invalid
	}
}

func isBTFStructPointerNamed(typ btf.Type, structName string) bool {
	ptr, ok := btf.UnderlyingType(typ).(*btf.Pointer)
	if !ok {
		return false
	}
	st, ok := btf.UnderlyingType(ptr.Target).(*btf.Struct)
	return ok && st.Name == structName
}

func fixedWidthBasicKind(typ types.Type) types.BasicKind {
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return types.Invalid
	}
	switch basic.Kind() {
	case types.Bool, types.Int8, types.Int16, types.Int32, types.Int64,
		types.Uint8, types.Uint16, types.Uint32, types.Uint64:
		return basic.Kind()
	default:
		return types.Invalid
	}
}

func (contract *programContract) bindEntrySignature(signature *types.Signature, sourcePackagePath string) (*entryABIPlan, error) {
	if contract.entryABI == nil {
		return nil, nil
	}
	plan := &entryABIPlan{
		external:      contract.abi,
		priorVerdict:  -1,
		variadicIndex: -1,
		slotCount:     len(contract.entryABI),
		slotKinds:     slices.Clone(contract.entryABI),
	}

	if contract.observes() && signature.Results().Len() != 0 {
		return nil, FormatError("%s entry must have no return value", contract.section)
	}
	switch signature.Results().Len() {
	case 0:
		if !contract.allowVoidReturn {
			return nil, FormatError("%s entry must return %s", contract.name, contract.entryResult())
		}
		plan.result = returnPlan{voidObserver: true, kind: types.Int32}
	case 1:
		if !contract.acceptsResult(signature.Results().At(0).Type(), sourcePackagePath) {
			return nil, FormatError("%s entry must return %s", contract.name, contract.entryResult())
		}
		plan.result = returnPlan{kind: contract.result}
	default:
		return nil, FormatError("%s entry must return %s", contract.name, types.Typ[contract.result])
	}

	paramOffset := 0
	if signature.Params().Len() > 0 && isContextType(signature.Params().At(0).Type(), sourcePackagePath, "Tracing") {
		if contract.kind == ebpf.Extension || contract.kind == ebpf.StructOps {
			return nil, FormatError("%s entry does not accept *ruraq.Tracing", contract.name)
		}
		plan.hasContext = true
		contract.preserveContext = true
		plan.params = append(plan.params, entryParameter{
			sourceIndex: 0,
			slotIndex:   -1,
			role:        paramRoleContext,
			location:    locationContextR1,
			typ:         signature.Params().At(0).Type(),
		})
		paramOffset = 1
	}

	sourceArgCount := signature.Params().Len() - paramOffset
	btfArgCount := len(contract.entryABI)
	rawBTFParams := make([]btf.Type, 0, btfArgCount)
	if contract.btfProto != nil {
		for _, p := range contract.btfProto.Params {
			rawBTFParams = append(rawBTFParams, p.Type)
		}
		if contract.attachType == ebpf.AttachLSMMac {
			rawBTFParams = append(rawBTFParams, contract.btfProto.Return)
		} else if contract.attachType == ebpf.AttachTraceFExit {
			if _, void := btf.UnderlyingType(contract.btfProto.Return).(*btf.Void); !void {
				rawBTFParams = append(rawBTFParams, contract.btfProto.Return)
			}
		}
	}

	allowsPrefix := contract.id == contractFentry || contract.id == contractSleepableFentry ||
		contract.id == contractBTFTracepoint || contract.id == contractFexit || contract.id == contractSleepableFexit
	allowsVariadic := contract.id == contractFentry || contract.id == contractSleepableFentry ||
		contract.id == contractBTFTracepoint

	if signature.Variadic() {
		if !allowsVariadic {
			return nil, FormatError("%s entry does not support variadic parameters", contract.name)
		}
		fixedCount := sourceArgCount - 1
		if fixedCount > btfArgCount {
			return nil, FormatError("%s entry for %q has %d fixed arguments, reference has %d", contract.name, contract.attachTo, fixedCount, btfArgCount)
		}
		for i := 0; i < fixedCount; i++ {
			param, err := bindTrampolineParam(contract, paramOffset+i, i, signature.Params().At(paramOffset+i).Type(), rawBTFParams, sourcePackagePath)
			if err != nil {
				return nil, err
			}
			plan.params = append(plan.params, param)
		}
		variadicIdx := paramOffset + fixedCount
		sliceType, ok := signature.Params().At(variadicIdx).Type().(*types.Slice)
		if !ok {
			return nil, FormatError("variadic parameter must be a slice")
		}
		elemKind := fixedWidthBasicKind(sliceType.Elem())
		if elemKind == types.Invalid {
			return nil, FormatError("%s variadic element type %s is not a supported fixed-width scalar", contract.name, sliceType.Elem())
		}
		remaining := btfArgCount - fixedCount
		for slot := fixedCount; slot < btfArgCount; slot++ {
			want := contract.entryABI[slot]
			if want == types.Invalid || want != elemKind {
				return nil, FormatError("%s variadic parameter expects homogeneous %s tail; slot %d does not match", contract.name, sliceType.Elem(), slot)
			}
		}
		plan.variadicIndex = variadicIdx
		plan.params = append(plan.params, entryParameter{
			sourceIndex:   variadicIdx,
			slotIndex:     fixedCount,
			role:          paramRoleVariadic,
			location:      locationTrampolineSlot,
			typ:           sliceType,
			basicKind:     elemKind,
			variadicCount: remaining,
		})
		contract.abiPlan = plan
		return plan, nil
	}

	if allowsPrefix {
		if sourceArgCount > btfArgCount {
			return nil, FormatError("%s entry for %q accepts at most %d BTF arguments; got %d", contract.name, contract.attachTo, btfArgCount, sourceArgCount)
		}
	} else if sourceArgCount != btfArgCount {
		return nil, FormatError("%s entry for %q requires %d BTF arguments", contract.name, contract.attachTo, btfArgCount)
	}

	for i := 0; i < sourceArgCount; i++ {
		param, err := bindTrampolineParam(contract, paramOffset+i, i, signature.Params().At(paramOffset+i).Type(), rawBTFParams, sourcePackagePath)
		if err != nil {
			return nil, err
		}
		if contract.attachType == ebpf.AttachLSMMac && i == btfArgCount-1 {
			param.role = paramRolePriorVerdict
			plan.priorVerdict = paramOffset + i
		} else if contract.attachType == ebpf.AttachTraceFExit && contract.btfProto != nil && i == len(contract.btfProto.Params) {
			param.role = paramRoleTargetResult
		}
		plan.params = append(plan.params, param)
	}

	contract.abiPlan = plan
	return plan, nil
}

func bindTrampolineParam(contract *programContract, sourceIndex, slotIndex int, got types.Type, rawBTFParams []btf.Type, sourcePackagePath string) (entryParameter, error) {
	loc := locationTrampolineSlot
	if contract.kind == ebpf.Extension {
		loc = locationDirectRegister
	}
	var refType btf.Type
	if slotIndex < len(rawBTFParams) {
		refType = rawBTFParams[slotIndex]
	}
	// Check curated canonical kernel pointers (*ruraq.Task, *ruraq.Socket,
	// *unix.RawSockaddr, *ruraq.BinaryParameters).
	for _, proj := range [...]struct {
		pkgPath    string
		goName     string
		structName string
	}{
		{sourcePackagePath, "Task", "task_struct"},
		{sourcePackagePath, "Socket", "socket"},
		{"golang.org/x/sys/unix", "RawSockaddr", "sockaddr"},
		{sourcePackagePath, "BinaryParameters", "linux_binprm"},
	} {
		if isNamedPointerType(got, proj.pkgPath, proj.goName) {
			if refType == nil || !isBTFStructPointerNamed(refType, proj.structName) {
				return entryParameter{}, FormatError("%s entry for %q argument %d is *%s, but reference BTF is not struct %s *", contract.name, contract.attachTo, slotIndex+1, proj.goName, proj.structName)
			}
			return entryParameter{
				sourceIndex:   sourceIndex,
				slotIndex:     slotIndex,
				role:          paramRoleArgument,
				location:      loc,
				typ:           got,
				reference:     refType,
				kernelPointer: proj.goName,
				nullable:      true,
			}, nil
		}
	}
	if rootName, projectionType := kernelTypeRootName(got, sourcePackagePath); projectionType {
		if refType == nil || !isBTFStructPointerNamed(refType, rootName) {
			return entryParameter{}, FormatError("%s entry for %q argument %d is a KernelType projection of %s, but reference BTF does not supply struct %s *", contract.name, contract.attachTo, slotIndex+1, rootName, rootName)
		}
		sizes := types.SizesFor("gc", "amd64")
		projection, err := kernelProjectionFromGoType(got, sourcePackagePath, sizes)
		if err != nil {
			return entryParameter{}, err
		}
		if err := resolveKernelProjectionFromReference(projection, refType); err != nil {
			return entryParameter{}, err
		}
		return entryParameter{
			sourceIndex:   sourceIndex,
			slotIndex:     slotIndex,
			role:          paramRoleArgument,
			location:      loc,
			typ:           got,
			reference:     refType,
			kernelPointer: projection.GoName,
			projection:    projection,
			nullable:      true,
		}, nil
	}
	want := contract.entryABI[slotIndex]
	if want == types.Invalid {
		return entryParameter{}, FormatError("ruraq: %s target %q slot %d requires an unsupported BTF argument type", contract.name, contract.attachTo, slotIndex)
	}
	gotKind := fixedWidthBasicKind(got)
	if gotKind != want {
		return entryParameter{}, FormatError("%s entry for %q argument %d has type %s, want %s", contract.name, contract.attachTo, slotIndex+1, got, types.Typ[want])
	}
	return entryParameter{
		sourceIndex: sourceIndex,
		slotIndex:   slotIndex,
		role:        paramRoleArgument,
		location:    loc,
		typ:         got,
		basicKind:   want,
		reference:   refType,
	}, nil
}

// ABIKind describes the private calling convention used for a BPF
// subprogram. RegABI keeps small calls in BPF argument registers. FrameABI
// passes a typed argument frame in R1 and, when needed, a typed result frame
// in R2.
type ABIKind uint8

const (
	RegABI ABIKind = iota
	FrameABI
)

type ABIField struct {
	Name       string
	SourceType types.Type
	Storage    types.Type
	Offset     int64
	Size       int64
	Alignment  int64
	Slice      *sliceFrameLayout
	String     *stringFrameLayout
	Function   *functionValueFrameLayout
}

type sliceFrameLayout struct {
	DataOffset int64
	LenOffset  int64
	CapOffset  int64
}

type stringFrameLayout struct {
	DataOffset int64
	LenOffset  int64
}

type functionValueFrameLayout struct {
	TargetIR      *FunctionIR
	TagOffset     int64
	CaptureFields []ABIField
}

type ABIFrame struct {
	Type      *types.Struct
	Fields    []ABIField
	Size      int
	Alignment int
}

// CallLayout is the compiler-owned representation of one function's BPF
// calling convention. Argument order is receiver, source parameters,
// closure captures, then compiler-only admission state.
type CallLayout struct {
	Kind              ABIKind
	Arguments         ABIFrame
	Results           ABIFrame
	HasResults        bool
	HasAsyncFailure   bool
	AsyncFailureIndex int
	SourceArgCount    int
	CaptureCount      int
}

type callFrameKey struct {
	site   *InstructionIR
	callee *FunctionIR
}

type callFrameStorage struct {
	layout    CallLayout
	arguments localStorage
	results   localStorage
}

func planSubprogramABIWithFunctionParameterIR(function *FunctionIR, sizes types.Sizes, asyncFailure bool, functionParameters map[*ValueIR]FunctionParameterPlanIR, resolvedInterfaces map[*ValueIR]types.Type) (CallLayout, error) {
	if function == nil || sizes == nil {
		return CallLayout{}, FormatError("subprogram ABI requires a typed IR function and target sizes")
	}
	signature := function.Signature
	if signature == nil {
		return CallLayout{}, FormatError("subprogram ABI requires a typed IR function and target sizes")
	}
	callbackParameters := make(map[int]FunctionParameterPlanIR, len(functionParameters))
	functionParameterIndexes := make(map[int]bool, len(functionParameters)+len(resolvedInterfaces))
	for parameter, plan := range functionParameters {
		if parameter == nil || parameter.Function != function || plan.Parameter != parameter || plan.Target == nil ||
			plan.Index < 0 || plan.Index >= len(function.Params) || function.Value(function.Params[plan.Index]) != parameter {
			return CallLayout{}, FormatError("function parameter IR ABI plan is incomplete")
		}
		if len(plan.FreeVars) != len(plan.Target.FreeVars) {
			return CallLayout{}, FormatError("function parameter IR ABI plan has an incomplete callback capture layout")
		}
		callbackParameters[plan.Index] = plan
		functionParameterIndexes[plan.Index] = true
	}
	for index, id := range function.Params {
		parameter := function.Value(id)
		if parameter != nil && resolvedInterfaces[parameter] != nil {
			functionParameterIndexes[index] = true
		}
	}
	freeVarTypes := make([]types.Type, 0, len(function.FreeVars))
	for _, id := range function.FreeVars {
		freevar := function.Value(id)
		if freevar == nil || freevar.Type == nil {
			return CallLayout{}, FormatError("closure capture in %s has no type", function.Name)
		}
		freeVarTypes = append(freeVarTypes, freevar.Type)
	}
	return planSubprogramABISignatureIR(
		signature,
		freeVarTypes,
		sizes,
		asyncFailure,
		callbackParameters,
		functionParameterIndexes,
		isBoundMethodThunkIR(function),
	)
}

func planSubprogramABISignatureIR(signature *types.Signature, freeVarTypes []types.Type, sizes types.Sizes, asyncFailure bool, callbackParameters map[int]FunctionParameterPlanIR, functionParameterIndexes map[int]bool, forceFrame ...bool) (CallLayout, error) {
	if signature == nil || sizes == nil {
		return CallLayout{}, FormatError("subprogram ABI requires a typed function signature and target sizes")
	}
	if err := validateSubprogramSignatureWithFunctionParameters(currentBPF.Subprogram, signature, functionParameterIndexes); err != nil {
		return CallLayout{}, err
	}
	argumentTypes := make([]types.Type, 0, signatureArgumentCount(signature)+len(freeVarTypes)+1)
	if receiver := signature.Recv(); receiver != nil {
		argumentTypes = append(argumentTypes, receiver.Type())
	}
	for index := range signature.Params().Len() {
		argumentTypes = append(argumentTypes, signature.Params().At(index).Type())
	}
	argumentTypes = append(argumentTypes, freeVarTypes...)
	registerCount := signatureArgumentRegisterCount(signature) + len(freeVarTypes)
	if asyncFailure {
		registerCount++
	}
	if subprogramUsesIndirectResult(signature) {
		registerCount++
	}
	forceFrameABI := len(forceFrame) != 0 && forceFrame[0]
	useFrame := forceFrameABI || signature.Variadic() || registerCount > len(currentBPF.Subprogram.ArgumentRegisters) ||
		signatureHasPointerParameter(signature) || signatureHasStringValue(signature) || len(functionParameterIndexes) != 0
	layout := CallLayout{
		Kind:              RegABI,
		HasResults:        signature.Results().Len() != 0,
		HasAsyncFailure:   asyncFailure,
		AsyncFailureIndex: len(argumentTypes),
		SourceArgCount:    signatureArgumentCount(signature),
		CaptureCount:      len(freeVarTypes),
	}
	if !useFrame {
		if asyncFailure {
			layout.AsyncFailureIndex = registerCount - 1
		}
		return layout, nil
	}
	layout.Kind = FrameABI
	if asyncFailure {
		argumentTypes = append(argumentTypes, types.NewPointer(types.Typ[types.Uint32]))
	}
	var err error
	layout.Arguments, err = makeABIFrameIR("arg", argumentTypes, sizes, callbackParameters)
	if err != nil {
		return CallLayout{}, WrapError("argument frame", err)
	}
	if layout.HasResults {
		resultTypes := make([]types.Type, signature.Results().Len())
		for index := range signature.Results().Len() {
			resultTypes[index] = signature.Results().At(index).Type()
		}
		layout.Results, err = makeABIFrameIR("result", resultTypes, sizes, nil)
		if err != nil {
			return CallLayout{}, WrapError("result frame", err)
		}
	}
	return layout, nil
}

func makeABIFrameIR(prefix string, sourceTypes []types.Type, sizes types.Sizes, functionParameters map[int]FunctionParameterPlanIR) (ABIFrame, error) {
	fields := make([]*types.Var, len(sourceTypes))
	storageTypes := make([]types.Type, len(sourceTypes))
	functionLayouts := make(map[int]*functionValueFrameLayout)
	for index, sourceType := range sourceTypes {
		if sourceType == nil {
			return ABIFrame{}, FormatError("field %d has no source type", index)
		}
		storageType := abiStorageType(sourceType)
		if callback, ok := functionParameters[index]; ok {
			var layout *functionValueFrameLayout
			var err error
			storageType, layout, err = functionValueStorageIR(callback, sizes)
			if err != nil {
				return ABIFrame{}, WrapError(fmt.Sprintf("field %d callback descriptor", index+1), err)
			}
			functionLayouts[index] = layout
		}
		if storageType == nil {
			return ABIFrame{}, FormatError("field %d of type %s has no frame representation", index+1, sourceType)
		}
		storageTypes[index] = storageType
		fields[index] = types.NewField(token.NoPos, nil, fmt.Sprintf("%s%d", prefix, index), storageType, false)
	}
	return makeABIFrameLayout(sourceTypes, storageTypes, fields, functionLayouts, sizes)
}

func makeABIFrameLayout(sourceTypes, storageTypes []types.Type, fields []*types.Var, functionLayouts map[int]*functionValueFrameLayout, sizes types.Sizes) (ABIFrame, error) {
	structure := types.NewStruct(fields, nil)
	size := sizes.Sizeof(structure)
	alignment := sizes.Alignof(structure)
	if size < 0 || size > maxStackBytes || alignment <= 0 || alignment > 8 {
		return ABIFrame{}, FormatError("frame has unsupported size %d or alignment %d", size, alignment)
	}
	offsets := sizes.Offsetsof(fields)
	frame := ABIFrame{
		Type:      structure,
		Fields:    make([]ABIField, len(fields)),
		Size:      int(size),
		Alignment: int(alignment),
	}
	for index, sourceType := range sourceTypes {
		offset := offsets[index]
		fieldSize := sizes.Sizeof(storageTypes[index])
		fieldAlignment := sizes.Alignof(storageTypes[index])
		if offset < 0 || fieldSize < 0 || fieldAlignment <= 0 || fieldAlignment > 8 || offset > size || fieldSize > size-offset {
			return ABIFrame{}, FormatError("field %d is outside the frame layout", index+1)
		}
		frame.Fields[index] = ABIField{
			Name:       fields[index].Name(),
			SourceType: sourceType,
			Storage:    storageTypes[index],
			Offset:     offset,
			Size:       fieldSize,
			Alignment:  fieldAlignment,
			Function:   functionLayouts[index],
		}
		if supportedSliceParameterType(sourceType) {
			sliceStruct, ok := types.Unalias(storageTypes[index]).Underlying().(*types.Struct)
			if !ok {
				return ABIFrame{}, FormatError("slice descriptor field %d is not a struct", index+1)
			}
			sliceFields := structFields(sliceStruct)
			sliceOffsets := sizes.Offsetsof(sliceFields)
			if len(sliceOffsets) != 3 {
				return ABIFrame{}, FormatError("slice descriptor field %d has an invalid layout", index+1)
			}
			frame.Fields[index].Slice = &sliceFrameLayout{
				DataOffset: sliceOffsets[0],
				LenOffset:  sliceOffsets[1],
				CapOffset:  sliceOffsets[2],
			}
		}
		if isStringType(sourceType) {
			stringStruct, ok := types.Unalias(storageTypes[index]).Underlying().(*types.Struct)
			if !ok {
				return ABIFrame{}, FormatError("string descriptor field %d is not a struct", index+1)
			}
			stringFields := structFields(stringStruct)
			stringOffsets := sizes.Offsetsof(stringFields)
			if len(stringOffsets) != 2 {
				return ABIFrame{}, FormatError("string descriptor field %d has an invalid layout", index+1)
			}
			frame.Fields[index].String = &stringFrameLayout{
				DataOffset: stringOffsets[0],
				LenOffset:  stringOffsets[1],
			}
		}
	}
	return frame, nil
}

func functionValueStorageIR(plan FunctionParameterPlanIR, sizes types.Sizes) (types.Type, *functionValueFrameLayout, error) {
	if plan.Target == nil || len(plan.FreeVars) != len(plan.Target.FreeVars) || sizes == nil {
		return nil, nil, FormatError("callback target or capture layout is incomplete")
	}
	fields := make([]*types.Var, 1, len(plan.FreeVars)+1)
	fields[0] = types.NewField(token.NoPos, nil, "target", types.Typ[types.Uint32], false)
	for index, freevar := range plan.FreeVars {
		if freevar == nil || freevar.Type == nil {
			return nil, nil, FormatError("capture %d has no type", index+1)
		}
		fields = append(fields, types.NewField(token.NoPos, nil, fmt.Sprintf("capture%d", index), freevar.Type, false))
	}
	structure := types.NewStruct(fields, nil)
	offsets := sizes.Offsetsof(fields)
	if len(offsets) != len(fields) {
		return nil, nil, FormatError("capture descriptor has an invalid target layout")
	}
	layout := &functionValueFrameLayout{TargetIR: plan.Target, TagOffset: offsets[0], CaptureFields: make([]ABIField, len(plan.FreeVars))}
	for index, freevar := range plan.FreeVars {
		field := fields[index+1]
		layout.CaptureFields[index] = ABIField{
			Name:       field.Name(),
			SourceType: freevar.Type,
			Storage:    freevar.Type,
			Offset:     offsets[index+1],
			Size:       sizes.Sizeof(freevar.Type),
			Alignment:  sizes.Alignof(freevar.Type),
		}
	}
	return structure, layout, nil
}

func isInterfaceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, ok := types.Unalias(typ).Underlying().(*types.Interface)
	return ok
}

func abiStorageType(sourceType types.Type) types.Type {
	if mapParameterType(sourceType) || isChannelType(sourceType) || isErrorType(sourceType) || isInterfaceType(sourceType) {
		// Channel, closed-domain error, and statically resolved interface values
		// are carried as a 64-bit compiler-owned identity or payload pointer.
		return types.Typ[types.Uint64]
	}
	if supportedSliceParameterType(sourceType) {
		slice, ok := types.Unalias(sourceType).Underlying().(*types.Slice)
		if !ok {
			return sourceType
		}
		fields := []*types.Var{
			types.NewField(token.NoPos, nil, "data", types.NewPointer(slice.Elem()), false),
			types.NewField(token.NoPos, nil, "len", types.Typ[types.Int], false),
			types.NewField(token.NoPos, nil, "cap", types.Typ[types.Int], false),
		}
		return types.NewStruct(fields, nil)
	}
	if isStringType(sourceType) {
		fields := []*types.Var{
			types.NewField(token.NoPos, nil, "data", types.NewPointer(types.Typ[types.Byte]), false),
			types.NewField(token.NoPos, nil, "len", types.Typ[types.Int], false),
		}
		return types.NewStruct(fields, nil)
	}
	return sourceType
}

func signatureHasStringValue(signature *types.Signature) bool {
	if signature == nil {
		return false
	}
	if receiver := signature.Recv(); receiver != nil && isStringType(receiver.Type()) {
		return true
	}
	for index := range signature.Params().Len() {
		if isStringType(signature.Params().At(index).Type()) {
			return true
		}
	}
	for index := range signature.Results().Len() {
		if isStringType(signature.Results().At(index).Type()) {
			return true
		}
	}
	return false
}

func (b *backend) allocateCallFramesIR(site *InstructionIR, targets []*FunctionIR) error {
	var sharedResults *localStorage
	for _, target := range targets {
		if target == nil || b.callSymbolsIR[target] == "" {
			continue
		}
		callSitePlan, ok := b.plannedCallSiteIR(site, target)
		if !ok {
			return FormatError("callee ABI is missing from the pre-codegen resource plan")
		}
		layout := callSitePlan.Layout
		if layout.Kind != FrameABI {
			continue
		}
		if layout.Arguments.Size <= 0 {
			return FormatError("frame ABI call has an empty argument frame")
		}
		argumentOffset, err := b.allocateAligned(layout.Arguments.Size, layout.Arguments.Alignment)
		if err != nil {
			return err
		}
		storage := callFrameStorage{layout: layout, arguments: localStorage{offset: argumentOffset, size: layout.Arguments.Size}}
		if layout.HasResults {
			if sharedResults != nil {
				if sharedResults.size != layout.Results.Size {
					return FormatError("closed call targets have incompatible result frame sizes")
				}
				storage.results = *sharedResults
			} else {
				resultOffset, err := b.allocateAligned(layout.Results.Size, layout.Results.Alignment)
				if err != nil {
					return err
				}
				storage.results = localStorage{offset: resultOffset, size: layout.Results.Size}
				sharedResults = &storage.results
			}
		}
		b.callFrames[callFrameKey{site: site, callee: target}] = storage
	}
	return nil
}

func (b *backend) plannedCallSiteIR(site *InstructionIR, callee *FunctionIR) (CallSiteIRPlan, bool) {
	if b == nil || site == nil || callee == nil {
		return CallSiteIRPlan{}, false
	}
	for _, callSite := range b.functionPlan.CallSites {
		if callSite.IR.Site == site && callSite.IR.Callee == callee {
			return callSite.IR, true
		}
	}
	return CallSiteIRPlan{}, false
}

func equalValueIDs(left, right []ValueID) bool {
	if len(left) != len(right) {
		return false
	}
	for index := range left {
		if left[index] != right[index] {
			return false
		}
	}
	return true
}

func (b *backend) plannedCallValuesIR(site *InstructionIR, callee *FunctionIR, arguments, captures []ValueID) ([]ValueID, []ValueID, error) {
	plan, ok := b.plannedCallSiteIR(site, callee)
	if !ok {
		if callee != nil {
			if _, sourceModuleCall := b.callSymbolsIR[callee]; sourceModuleCall {
				return nil, nil, FormatError("call to %s has no pre-codegen CallSitePlan", callee.Name)
			}
		}
		return arguments, captures, nil
	}
	if !equalValueIDs(arguments, plan.Arguments) || !equalValueIDs(captures, plan.Captures) {
		return nil, nil, FormatError("call arguments or closure captures differ from the pre-codegen CallSitePlan for %s", callee.Name)
	}
	return plan.Arguments, plan.Captures, nil
}

func (b *backend) callFrameIR(site *InstructionIR, callee *FunctionIR) (callFrameStorage, bool) {
	frame, ok := b.callFrames[callFrameKey{site: site, callee: callee}]
	return frame, ok
}

func (b *backend) hasFrameCallIR(call *InstructionIR) bool {
	if call == nil {
		return false
	}
	for key, frame := range b.callFrames {
		if key.site == call && frame.layout.Kind == FrameABI {
			return true
		}
	}
	return false
}

func (b *backend) callFrameForResultsIR(call *InstructionIR) (callFrameStorage, bool) {
	if call == nil {
		return callFrameStorage{}, false
	}
	for key, frame := range b.callFrames {
		if key.site == call && frame.layout.Kind == FrameABI {
			return frame, true
		}
	}
	return callFrameStorage{}, false
}

func (b *backend) emitFrameAddress(register asm.Register, storage localStorage, fieldOffset int64) error {
	if fieldOffset < 0 || fieldOffset > math.MaxInt16 {
		return FormatError("ABI frame field offset exceeds the BPF stack addressing range")
	}
	b.emit(asm.Mov.Reg(register, asm.R10))
	offset := int32(storage.offset) + int32(fieldOffset)
	if offset < math.MinInt16 || offset > math.MaxInt16 {
		return FormatError("ABI frame address exceeds the BPF stack addressing range")
	}
	if offset != 0 {
		b.emit(asm.Add.Imm(register, offset))
	}
	return nil
}

func (b *backend) marshalFrameValueIR(valueID ValueID, sourceType types.Type, field ABIField, frame localStorage) error {
	valueIR := b.irFunction.Value(valueID)
	if valueIR == nil || sourceType == nil {
		return FormatError("ABI argument has no value or source type")
	}
	if field.Function != nil {
		functionIR, captures, ok := resolveStaticFunctionArgumentIR(b.irFunction, valueID)
		if !ok || functionIR != field.Function.TargetIR || len(captures) != len(field.Function.CaptureFields) {
			return FormatError("callback argument does not match its planned target and capture layout")
		}
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.Function.TagOffset); err != nil {
			return err
		}
		b.emit(asm.StoreImm(asm.R1, 0, 1, asm.Word))
		for index, captureID := range captures {
			captureField := field.Function.CaptureFields[index]
			captureField.Offset += field.Offset
			if b.irFunction.Value(captureID) == nil {
				return FormatError("callback capture %d has no IR value", index+1)
			}
			if err := b.marshalFrameValueIR(captureID, captureField.SourceType, captureField, frame); err != nil {
				return WrapError(fmt.Sprintf("callback capture %d", index+1), err)
			}
		}
		return nil
	}
	if supportedSliceParameterType(sourceType) {
		if field.Slice == nil {
			return FormatError("slice argument has no descriptor layout")
		}
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.Slice.DataOffset); err != nil {
			return err
		}
		if err := b.loadIR(valueID, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.Slice.LenOffset); err != nil {
			return err
		}
		if err := b.loadSliceDescriptorIR(valueID, "len", asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.Slice.CapOffset); err != nil {
			return err
		}
		if err := b.loadSliceDescriptorIR(valueID, "cap", asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
		return nil
	}
	if isStringType(sourceType) {
		if field.String == nil {
			return FormatError("string argument has no descriptor layout")
		}
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.String.DataOffset); err != nil {
			return err
		}
		if err := b.loadIR(valueID, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset+field.String.LenOffset); err != nil {
			return err
		}
		if err := b.loadStringLength(valueIR, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
		return nil
	}
	if isAggregateType(sourceType) {
		if field.Offset > math.MaxInt16 {
			return FormatError("aggregate argument exceeds the BPF stack addressing range")
		}
		if err := b.emitFrameAddress(asm.R1, frame, field.Offset); err != nil {
			return err
		}
		if valueIR.IsNil() {
			return b.zeroMemoryAt(asm.R1, 0, int(b.sizes.Sizeof(sourceType)), int(b.sizes.Alignof(sourceType)))
		}
		if err := b.loadIR(valueID, asm.R0); err != nil {
			return err
		}
		return b.copyMemory(sourceType, asm.R0, asm.R1)
	}
	if !isScalar(sourceType) && !mapParameterType(sourceType) && !isChannelType(sourceType) && !isPointerType(sourceType) && !isErrorType(sourceType) && !isInterfaceType(sourceType) {
		return FormatError("argument type %s has no frame lowering", sourceType)
	}
	if err := b.loadIR(valueID, asm.R0); err != nil {
		return err
	}
	if isScalar(sourceType) {
		b.normalize(asm.R0, sourceType)
	}
	if err := b.emitFrameAddress(asm.R1, frame, field.Offset); err != nil {
		return err
	}
	width := asm.DWord
	if isScalar(sourceType) {
		width = b.scalarSize(sourceType)
	}
	b.emit(asm.StoreMem(asm.R1, 0, asm.R0, width))
	return nil
}

func resolveStaticFunctionArgumentIR(function *FunctionIR, valueID ValueID) (*FunctionIR, []ValueID, bool) {
	value := function.Value(valueID)
	if value == nil {
		return nil, nil, false
	}
	if value.Kind == ValFunc {
		target := value.Callee
		if target == nil || target.Signature == nil || len(target.FreeVars) != 0 {
			return nil, nil, false
		}
		return target, nil, true
	}
	if value.Kind != ValInstr || value.Def == nil {
		return nil, nil, false
	}
	switch value.Def.Operation {
	case IROpChangeType:
		if len(value.Def.Args) != 1 {
			return nil, nil, false
		}
		return resolveStaticFunctionArgumentIR(function, value.Def.Args[0])
	case IROpMakeClosure:
		if len(value.Def.Args) == 0 {
			return nil, nil, false
		}
		callee := function.Value(value.Def.Args[0])
		if callee == nil || callee.Kind != ValFunc || callee.Callee == nil || callee.Callee.Signature == nil {
			return nil, nil, false
		}
		captures := append([]ValueID(nil), value.Def.Args[1:]...)
		if len(captures) != len(callee.Callee.FreeVars) {
			return nil, nil, false
		}
		return callee.Callee, captures, true
	default:
		return nil, nil, false
	}
}

func (b *backend) loadFrameParameterIR(parameter *ValueIR, field ABIField, framePointerOffset int16) error {
	if parameter == nil || parameter.Kind != ValParam {
		return FormatError("frame parameter has no IR parameter value")
	}
	if field.Function != nil {
		if callback, ok := b.functionPlan.FunctionParameters[parameter]; !ok || callback.Target != field.Function.TargetIR {
			return FormatError("callback parameter does not match its planned frame descriptor")
		}
		return nil
	}
	if field.Offset > math.MaxInt16 {
		return FormatError("parameter frame offset exceeds the BPF stack addressing range")
	}
	b.emit(asm.LoadMem(asm.R1, asm.R10, framePointerOffset, asm.DWord))
	if field.Offset != 0 {
		b.emit(asm.Add.Imm(asm.R1, int32(field.Offset)))
	}
	typ := parameter.Type
	if supportedSliceParameterType(typ) {
		if field.Slice == nil {
			return FormatError("slice parameter has no descriptor layout")
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, int16(field.Slice.DataOffset), asm.DWord))
		if err := b.storeIR(parameter.ID, asm.R0); err != nil {
			return err
		}
		lengthOffset, hasLength := b.sliceLengthSlotsIR[parameter.ID]
		capacityOffset, hasCapacity := b.sliceCapacitySlotsIR[parameter.ID]
		if !hasLength || !hasCapacity {
			return FormatError("slice parameter has no local descriptor storage")
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, int16(field.Slice.LenOffset), asm.DWord),
			asm.StoreMem(asm.R10, lengthOffset, asm.R0, asm.DWord),
			asm.LoadMem(asm.R0, asm.R1, int16(field.Slice.CapOffset), asm.DWord),
			asm.StoreMem(asm.R10, capacityOffset, asm.R0, asm.DWord),
		)
		return nil
	}
	if isStringType(typ) {
		if field.String == nil {
			return FormatError("string parameter has no descriptor layout")
		}
		lengthOffset, hasLength := b.stringLengthSlotsIR[parameter.ID]
		if !hasLength {
			return FormatError("string parameter has no local length descriptor")
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, int16(field.String.DataOffset), asm.DWord),
		)
		if err := b.storeIR(parameter.ID, asm.R0); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, int16(field.String.LenOffset), asm.DWord),
			asm.StoreMem(asm.R10, lengthOffset, asm.R0, asm.DWord),
		)
		return nil
	}
	if isAggregateType(typ) {
		if err := b.loadIR(parameter.ID, asm.R2); err != nil {
			return WrapError("load aggregate parameter backing", err)
		}
		return b.copyMemory(typ, asm.R1, asm.R2)
	}
	if !isScalar(typ) && !mapParameterType(typ) && !isChannelType(typ) && !isPointerType(typ) && !isErrorType(typ) && !isInterfaceType(typ) {
		return FormatError("parameter type %s has no frame lowering", typ)
	}
	width := asm.DWord
	if isScalar(typ) {
		width = b.scalarSize(typ)
	}
	b.emit(asm.LoadMem(asm.R0, asm.R1, 0, width))
	if isScalar(typ) {
		b.normalize(asm.R0, typ)
	}
	return b.storeIR(parameter.ID, asm.R0)
}

func closureCaptureNeedsNullGuardIR(function *FunctionIR, freevar *ValueIR) bool {
	if function == nil || freevar == nil || freevar.Type == nil || isBoundMethodThunkIR(function) && isScalar(freevar.Type) {
		return false
	}
	pointer, ok := types.Unalias(freevar.Type).Underlying().(*types.Pointer)
	return ok && isMemoryType(pointer.Elem())
}

func isBoundMethodThunkIR(function *FunctionIR) bool {
	if function == nil || function.Signature == nil ||
		!strings.HasPrefix(function.Synthetic, "bound method wrapper for func ") ||
		function.Signature.Recv() != nil || len(function.TypeArgs) != 0 ||
		len(function.FreeVars) != 1 || len(function.Blocks) != 1 {
		return false
	}
	freevar := function.Value(function.FreeVars[0])
	if freevar == nil || freevar.Type == nil {
		return false
	}
	receiverType := types.Unalias(freevar.Type)
	if pointer, ok := receiverType.Underlying().(*types.Pointer); ok {
		if !isMemoryType(pointer.Elem()) {
			return false
		}
	} else if !isScalar(receiverType) {
		return false
	}
	block := function.Blocks[0]
	if block == nil || len(block.Instructions) != 2 {
		return false
	}
	call := block.Instructions[0]
	if call == nil || call.Operation != IROpCall || call.Call == nil || call.Call.IsInvoke ||
		len(call.Call.Args) != len(function.Params)+1 || call.Call.Args[0] != freevar.ID {
		return false
	}
	callee := call.Call.StaticCallee
	if callee == nil || callee.Signature == nil || callee.Signature.Recv() == nil ||
		callee.Signature.TypeParams() != nil || len(callee.TypeArgs) != 0 || len(callee.FreeVars) != 0 ||
		function.Signature.Params().Len() != callee.Signature.Params().Len() ||
		function.Signature.Results().Len() != callee.Signature.Results().Len() ||
		!types.AssignableTo(freevar.Type, callee.Signature.Recv().Type()) || function.PkgPath != callee.PkgPath {
		return false
	}
	for index, parameterID := range function.Params {
		parameter := function.Value(parameterID)
		if parameter == nil || call.Call.Args[index+1] != parameterID ||
			!types.AssignableTo(parameter.Type, callee.Signature.Params().At(index).Type()) ||
			!types.Identical(
				types.Unalias(function.Signature.Params().At(index).Type()),
				types.Unalias(callee.Signature.Params().At(index).Type()),
			) {
			return false
		}
	}
	for index := 0; index < function.Signature.Results().Len(); index++ {
		if !types.Identical(
			types.Unalias(function.Signature.Results().At(index).Type()),
			types.Unalias(callee.Signature.Results().At(index).Type()),
		) {
			return false
		}
	}
	returned := block.Instructions[1]
	if returned == nil || returned.Operation != IROpReturn {
		return false
	}
	if len(returned.Args) == 0 {
		return function.Signature.Results().Len() == 0
	}
	return len(returned.Args) == 1 && returned.Args[0] == call.ID
}

func (b *backend) lowerFrameABIPrologue(nilCaptureLabel string) error {
	if b.functionABI.Kind != FrameABI || b.argumentFramePointer == 0 {
		return FormatError("frame ABI prologue has no argument frame")
	}
	b.emit(asm.StoreMem(asm.R10, b.argumentFramePointer, asm.R1, asm.DWord))
	if b.functionABI.HasResults {
		if b.resultFramePointer == 0 {
			return FormatError("frame ABI result pointer has no local storage")
		}
		b.emit(asm.StoreMem(asm.R10, b.resultFramePointer, asm.R2, asm.DWord))
	}
	if b.irFunction == nil {
		return FormatError("frame ABI prologue has no function IR")
	}
	if len(b.irFunction.Params) != b.functionABI.SourceArgCount {
		return FormatError("function has %d IR parameters for %d ABI arguments", len(b.irFunction.Params), b.functionABI.SourceArgCount)
	}
	for index, parameterID := range b.irFunction.Params {
		parameter := b.irFunction.Value(parameterID)
		if index >= len(b.functionABI.Arguments.Fields) {
			return FormatError("parameter %d has no argument frame field", index+1)
		}
		if err := b.loadFrameParameterIR(parameter, b.functionABI.Arguments.Fields[index], b.argumentFramePointer); err != nil {
			name := fmt.Sprintf("%d", index)
			if parameter != nil && parameter.Name != "" {
				name = parameter.Name
			}
			return WrapError(fmt.Sprintf("load parameter %s", name), err)
		}
	}
	for index, freevarID := range b.irFunction.FreeVars {
		freevar := b.irFunction.Value(freevarID)
		if freevar == nil || freevar.Type == nil {
			return FormatError("closure capture %d has no backend value", index+1)
		}
		fieldIndex := b.functionABI.SourceArgCount + index
		if fieldIndex >= len(b.functionABI.Arguments.Fields) {
			return FormatError("closure capture %d has no argument frame field", index+1)
		}
		field := b.functionABI.Arguments.Fields[fieldIndex]
		if field.Offset > math.MaxInt16 {
			return FormatError("closure capture exceeds the BPF stack addressing range")
		}
		b.emit(asm.LoadMem(asm.R1, asm.R10, b.argumentFramePointer, asm.DWord))
		if field.Offset != 0 {
			b.emit(asm.Add.Imm(asm.R1, int32(field.Offset)))
		}
		if isAggregateType(freevar.Type) {
			if err := b.loadIR(freevar.ID, asm.R2); err != nil {
				return WrapError("load aggregate closure capture backing", err)
			}
			if err := b.copyMemory(freevar.Type, asm.R1, asm.R2); err != nil {
				return err
			}
			continue
		}
		width := asm.DWord
		if isScalar(freevar.Type) {
			width = b.scalarSize(freevar.Type)
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, width))
		if isScalar(freevar.Type) {
			b.normalize(asm.R0, freevar.Type)
		}
		if nilCaptureLabel != "" && closureCaptureNeedsNullGuardIR(b.irFunction, freevar) {
			b.emit(asm.JEq.Imm(asm.R0, 0, nilCaptureLabel))
		}
		if err := b.storeIR(freevar.ID, asm.R0); err != nil {
			return err
		}
	}
	if b.functionABI.HasAsyncFailure {
		fieldIndex := b.functionABI.AsyncFailureIndex
		if fieldIndex >= len(b.functionABI.Arguments.Fields) {
			return FormatError("async failure pointer has no argument frame field")
		}
		field := b.functionABI.Arguments.Fields[fieldIndex]
		b.emit(asm.LoadMem(asm.R1, asm.R10, b.argumentFramePointer, asm.DWord))
		if field.Offset != 0 {
			b.emit(asm.Add.Imm(asm.R1, int32(field.Offset)))
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord), asm.StoreMem(asm.R10, b.asyncFailurePointer, asm.R0, asm.DWord))
	}
	return nil
}

func (b *backend) lowerFrameResults(results []ValueID) error {
	if !b.functionABI.HasResults || b.resultFramePointer == 0 || len(results) != len(b.functionABI.Results.Fields) {
		return FormatError("function results do not match its ABI result frame")
	}
	for index, valueID := range results {
		value := b.irFunction.Value(valueID)
		if value == nil {
			return FormatError("function result %d has no IR value", index+1)
		}
		field := b.functionABI.Results.Fields[index]
		if field.Offset > math.MaxInt16 {
			return FormatError("result frame field exceeds the BPF stack addressing range")
		}
		b.emit(asm.LoadMem(asm.R1, asm.R10, b.resultFramePointer, asm.DWord))
		if field.Offset != 0 {
			b.emit(asm.Add.Imm(asm.R1, int32(field.Offset)))
		}
		if isAggregateType(field.SourceType) {
			if value.IsNil() {
				if err := b.zeroMemoryAt(asm.R1, 0, int(b.sizes.Sizeof(field.SourceType)), int(b.sizes.Alignof(field.SourceType))); err != nil {
					return WrapError(fmt.Sprintf("zero result %d", index+1), err)
				}
				continue
			}
			if err := b.loadIR(valueID, asm.R0); err != nil {
				return err
			}
			if err := b.copyMemory(field.SourceType, asm.R0, asm.R1); err != nil {
				return WrapError(fmt.Sprintf("write result %d", index+1), err)
			}
			continue
		}
		if isStringType(field.SourceType) {
			if field.String == nil {
				return FormatError("string result %d has no descriptor layout", index+1)
			}
			if err := b.loadIR(valueID, asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R1, int16(field.String.DataOffset), asm.R0, asm.DWord))
			if err := b.loadStringLength(value, asm.R0); err != nil {
				return WrapError(fmt.Sprintf("load string result %d length", index+1), err)
			}
			b.emit(asm.StoreMem(asm.R1, int16(field.String.LenOffset), asm.R0, asm.DWord))
			continue
		}
		if !isScalar(field.SourceType) && !isChannelType(field.SourceType) && !isErrorType(field.SourceType) {
			return FormatError("result type %s has no frame lowering", field.SourceType)
		}
		if err := b.loadIR(valueID, asm.R0); err != nil {
			return err
		}
		width := asm.DWord
		if isScalar(field.SourceType) {
			b.normalize(asm.R0, field.SourceType)
			width = b.scalarSize(field.SourceType)
		}
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, width))
	}
	return nil
}

func (b *backend) lowerFrameCall(site *InstructionIR, callee *FunctionIR, arguments []ValueID, captures []ValueID, resultCall ValueID, resultOverride map[int]types.Type) error {
	frame, ok := b.callFrameIR(site, callee)
	if !ok || frame.layout.Kind != FrameABI {
		return FormatError("call has no planned frame ABI")
	}
	argumentIDs, captureIDs, err := b.plannedCallValuesIR(site, callee, arguments, captures)
	if err != nil {
		return err
	}
	if len(argumentIDs) != frame.layout.SourceArgCount || len(captureIDs) != frame.layout.CaptureCount {
		return FormatError("call has %d arguments and %d captures for ABI frame with %d arguments and %d captures", len(arguments), len(captures), frame.layout.SourceArgCount, frame.layout.CaptureCount)
	}
	if err := b.validateCallStorage(currentBPF.Subprogram); err != nil {
		return err
	}
	for index, valueID := range argumentIDs {
		typ := signatureArgumentType(callee.Signature, index)
		if override, exists := resultOverride[index]; exists {
			typ = override
		}
		if typ == nil || index >= len(frame.layout.Arguments.Fields) {
			return FormatError("call argument %d has no frame field", index+1)
		}
		if err := b.marshalFrameValueIR(valueID, typ, frame.layout.Arguments.Fields[index], frame.arguments); err != nil {
			return WrapError(fmt.Sprintf("marshal argument %d", index+1), err)
		}
	}
	for index, captureID := range captureIDs {
		fieldIndex := frame.layout.SourceArgCount + index
		if fieldIndex >= len(frame.layout.Arguments.Fields) {
			return FormatError("closure capture %d has no frame field", index+1)
		}
		field := frame.layout.Arguments.Fields[fieldIndex]
		if err := b.marshalFrameValueIR(captureID, field.SourceType, field, frame.arguments); err != nil {
			return WrapError(fmt.Sprintf("marshal closure capture %d", index+1), err)
		}
	}
	if frame.layout.HasAsyncFailure {
		field := frame.layout.Arguments.Fields[frame.layout.AsyncFailureIndex]
		if err := b.emitFrameAddress(asm.R1, frame.arguments, field.Offset); err != nil {
			return err
		}
		b.loadAsyncFailurePointer(asm.R0)
		b.emit(asm.StoreMem(asm.R1, 0, asm.R0, asm.DWord))
	}
	if err := b.emitFrameAddress(asm.R1, frame.arguments, 0); err != nil {
		return err
	}
	if frame.layout.HasResults {
		if err := b.emitFrameAddress(asm.R2, frame.results, 0); err != nil {
			return err
		}
	}
	calleeSymbol := b.callSymbolsIR[callee]
	if calleeSymbol == "" {
		return FormatError("frame ABI callee has no backend symbol identity")
	}
	if err := b.emitSubprogramCall(calleeSymbol); err != nil {
		return err
	}
	if resultCall != NoValue && callee.Signature.Results().Len() == 1 && !isAggregateType(callee.Signature.Results().At(0).Type()) {
		field := frame.layout.Results.Fields[0]
		resultType := callee.Signature.Results().At(0).Type()
		if isStringType(resultType) {
			if field.String == nil {
				return FormatError("string result has no descriptor layout")
			}
			if err := b.emitFrameAddress(asm.R1, frame.results, field.Offset+field.String.DataOffset); err != nil {
				return err
			}
			b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord))
			if err := b.storeIR(resultCall, asm.R0); err != nil {
				return err
			}
			if err := b.emitFrameAddress(asm.R1, frame.results, field.Offset+field.String.LenOffset); err != nil {
				return err
			}
			b.emit(asm.LoadMem(asm.R0, asm.R1, 0, asm.DWord))
			if b.irFunction.Value(resultCall) == nil {
				return FormatError("string call result has no IR value for length lowering")
			}
			lengthOffset, ok := b.stringLengthSlotsIR[resultCall]
			if !ok {
				return FormatError("string call result has no local length descriptor")
			}
			b.emit(asm.StoreMem(asm.R10, lengthOffset, asm.R0, asm.DWord))
			return nil
		}
		if err := b.emitFrameAddress(asm.R1, frame.results, field.Offset); err != nil {
			return err
		}
		width := asm.DWord
		if isScalar(resultType) {
			width = b.scalarSize(resultType)
		}
		b.emit(asm.LoadMem(asm.R0, asm.R1, 0, width))
		if isScalar(resultType) {
			b.normalize(asm.R0, resultType)
		}
		if err := b.storeIR(resultCall, asm.R0); err != nil {
			return err
		}
	}
	return nil
}

func validateSubprogramSignatureWithFunctionParameters(c callConvention, signature *types.Signature, functionParameters map[int]bool) error {
	if signature == nil || typeContainsTypeParam(signature, make(map[types.Type]bool)) {
		return FormatError("called functions must be non-generic")
	}
	if err := validateKernelProjectionSignature(signature, "ruraq.dev"); err != nil {
		return err
	}
	if receiver := signature.Recv(); receiver != nil && !isScalar(receiver.Type()) && !isAggregateType(receiver.Type()) && !supportedSliceParameterType(receiver.Type()) && !isChannelType(receiver.Type()) && !isStringType(receiver.Type()) {
		if !supportedStackPointerParameter(receiver.Type()) {
			return FormatError("method receiver must be a supported value or pointer-to-local type")
		}
	}
	parameterIndex := 0
	if signature.Recv() != nil {
		parameterIndex = 1
	}
	for index := range signature.Params().Len() {
		parameterType := signature.Params().At(index).Type()
		if isErrorType(parameterType) || mapParameterType(parameterType) {
			parameterIndex++
			continue
		}
		if _, isInterface := types.Unalias(parameterType).Underlying().(*types.Interface); isInterface {
			if functionParameters[parameterIndex] {
				parameterIndex++
				continue
			}
			return FormatError("interface-valued subprogram parameters require call-site specialization over a closed concrete type set")
		}
		if _, isFunction := types.Unalias(parameterType).Underlying().(*types.Signature); isFunction && functionParameters[parameterIndex] {
			parameterIndex++
			continue
		}
		if !isScalar(parameterType) && !isAggregateType(parameterType) && !supportedSliceParameterType(parameterType) && !isChannelType(parameterType) && !isStringType(parameterType) && !supportedStackPointerParameter(parameterType) {
			if _, isPointer := types.Unalias(parameterType).Underlying().(*types.Pointer); isPointer {
				return FormatError("pointer argument must reference proven non-nil local stack storage")
			}
			return FormatError("called function parameters must be supported scalars, fixed aggregates, scalar slices, bounded strings, or statically resolved channels; local pointers require proven non-nil stack storage")
		}
		parameterIndex++
	}
	if signature.Results().Len() == 1 {
		result := signature.Results().At(0).Type()
		if !isScalar(result) && !isAggregateType(result) && !isChannelType(result) && !isStringType(result) && !isErrorType(result) {
			if isSliceType(result) {
				return FormatError("called functions may not return slices because packet-backed slices cannot escape")
			}
			return FormatError("called functions may return one supported scalar, fixed aggregate, bounded string, or statically resolved channel")
		}
	}
	if signature.Results().Len() > 1 {
		for index := range signature.Results().Len() {
			result := signature.Results().At(index).Type()
			if !isScalar(result) && !isAggregateType(result) && !isStringType(result) && !isErrorType(result) {
				return FormatError("multiple return values must be supported scalars, fixed aggregates, or bounded strings")
			}
		}
	}
	return nil
}

func supportedStackPointerParameter(typ types.Type) bool {
	if typ == nil {
		return false
	}
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	return ok && (isMemoryType(pointer.Elem()) || isLocalAllocStructTypeIR(pointer.Elem()))
}

func signatureHasPointerParameter(signature *types.Signature) bool {
	if signature == nil {
		return false
	}
	for index := range signature.Params().Len() {
		if supportedStackPointerParameter(signature.Params().At(index).Type()) {
			return true
		}
	}
	return false
}

func subprogramUsesIndirectResult(signature *types.Signature) bool {
	if signature == nil {
		return false
	}
	return signature.Results().Len() > 1 ||
		signature.Results().Len() == 1 && isAggregateType(signature.Results().At(0).Type())
}

func subprogramIndirectResultType(signature *types.Signature) (types.Type, bool) {
	if !subprogramUsesIndirectResult(signature) {
		return nil, false
	}
	results := signature.Results()
	if results.Len() == 1 {
		return results.At(0).Type(), true
	}
	fields := make([]*types.Var, results.Len())
	for index := range results.Len() {
		fields[index] = types.NewField(token.NoPos, nil, fmt.Sprintf("result%d", index), results.At(index).Type(), false)
	}
	return types.NewStruct(fields, nil), true
}

type subprogramResultLayout struct {
	typ       types.Type
	offsets   []int64
	size      int
	alignment int
}

func layoutSubprogramResults(signature *types.Signature, sizes types.Sizes) (subprogramResultLayout, error) {
	if !subprogramUsesIndirectResult(signature) || sizes == nil {
		return subprogramResultLayout{}, FormatError("function has no indirect result layout")
	}
	typ, ok := subprogramIndirectResultType(signature)
	if !ok {
		return subprogramResultLayout{}, FormatError("function has no indirect result type")
	}
	layout := subprogramResultLayout{
		typ:       typ,
		size:      int(sizes.Sizeof(typ)),
		alignment: int(sizes.Alignof(typ)),
		offsets:   make([]int64, signature.Results().Len()),
	}
	if signature.Results().Len() > 1 {
		fields := make([]*types.Var, signature.Results().Len())
		for index := range fields {
			fields[index] = types.NewField(token.NoPos, nil, fmt.Sprintf("result%d", index), signature.Results().At(index).Type(), false)
		}
		layout.offsets = sizes.Offsetsof(fields)
	}
	if layout.size < 0 || layout.alignment <= 0 || layout.alignment > 8 {
		return subprogramResultLayout{}, FormatError("indirect result has an unsupported size or alignment")
	}
	for index, offset := range layout.offsets {
		resultSize := sizes.Sizeof(signature.Results().At(index).Type())
		if offset < 0 || offset > int64(layout.size) || resultSize < 0 || resultSize > int64(layout.size)-offset {
			return subprogramResultLayout{}, FormatError("indirect result field %d exceeds its result layout", index)
		}
	}
	return layout, nil
}

func supportedSliceParameterType(typ types.Type) bool {
	sliceType, ok := types.Unalias(typ).Underlying().(*types.Slice)
	return ok && isScalar(sliceType.Elem())
}

func argumentRegisterCount(typ types.Type) int {
	if supportedSliceParameterType(typ) {
		return 3
	}
	return 1
}

func signatureArgumentRegisterCount(signature *types.Signature) int {
	if signature == nil {
		return 0
	}
	count := 0
	if receiver := signature.Recv(); receiver != nil {
		count += argumentRegisterCount(receiver.Type())
	}
	for index := range signature.Params().Len() {
		count += argumentRegisterCount(signature.Params().At(index).Type())
	}
	return count
}

func signatureArgumentRegisterOffset(signature *types.Signature, index int) (int, error) {
	if index < 0 || index >= signatureArgumentCount(signature) {
		return 0, FormatError("argument %d has no matching parameter", index+1)
	}
	offset := 0
	for current := 0; current < index; current++ {
		typ := signatureArgumentType(signature, current)
		if typ == nil {
			return 0, FormatError("argument %d has no matching parameter", current+1)
		}
		offset += argumentRegisterCount(typ)
	}
	return offset, nil
}

func validateCall(c callConvention, signature *types.Signature, argumentCount int) error {
	return validateCallWithFunctionParameters(c, signature, argumentCount, nil)
}

func validateCallWithFunctionParameters(c callConvention, signature *types.Signature, argumentCount int, functionParameters map[int]bool) error {
	if err := validateSubprogramSignatureWithFunctionParameters(c, signature, functionParameters); err != nil {
		return err
	}
	if argumentCount != signatureArgumentCount(signature) {
		return FormatError("call has %d arguments for a signature with %d parameters", argumentCount, signatureArgumentCount(signature))
	}
	return nil
}

func signatureArgumentCount(signature *types.Signature) int {
	if signature == nil {
		return 0
	}
	count := signature.Params().Len()
	if signature.Recv() != nil {
		count++
	}
	return count
}

func signatureArgumentType(signature *types.Signature, index int) types.Type {
	if receiver := signature.Recv(); receiver != nil {
		if index == 0 {
			return receiver.Type()
		}
		index--
	}
	if index < 0 || index >= signature.Params().Len() {
		return nil
	}
	return signature.Params().At(index).Type()
}


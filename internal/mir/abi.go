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
package mir

import (
	"errors"
	"fmt"
	"go/token"
	"go/types"
	"os"
	"strings"

	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/obj"
)

// TrampolineSlotSize is the 8-byte slot stride of Linux BPF trampoline contexts.
const TrampolineSlotSize = 8

// DefaultHostKernelBTFPath is the default Linux kernel BTF path on the host.
const DefaultHostKernelBTFPath = "/sys/kernel/btf/vmlinux"

// HostKernelBTFPath is the default kernel BTF source when no explicit
// -kernel-btf or CompileOptions.KernelBTF is supplied. Tests may override it.
var HostKernelBTFPath = DefaultHostKernelBTFPath

// KernelBTFLoader lazily loads and caches a kernel BTF specification.
type KernelBTFLoader struct {
	Explicit *btf.Spec
	Path     string
	loaded   bool
	spec     *btf.Spec
	err      error
}

// Load returns the explicit BTF spec or loads it from Path / HostKernelBTFPath.
func (l *KernelBTFLoader) Load() (*btf.Spec, error) {
	if l != nil && l.Explicit != nil {
		return l.Explicit, nil
	}
	if l != nil && l.loaded {
		return l.spec, l.err
	}
	path := HostKernelBTFPath
	if l != nil && l.Path != "" {
		path = l.Path
	}
	spec, err := btf.LoadSpec(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			err = diag.Errorf("ruraq: default kernel BTF %s is unavailable (%v); pass -kernel-btf <path> or set CompileOptions.KernelBTF", path, err)
		} else {
			err = diag.Wrap(fmt.Sprintf("ruraq: load kernel BTF %s", path), err)
		}
	}
	if l != nil {
		l.loaded = true
		l.spec = spec
		l.err = err
	}
	return spec, err
}

// TrampolineBasicKind maps a BTF scalar type to the corresponding Go fixed-width BasicKind.
func TrampolineBasicKind(typ btf.Type) types.BasicKind {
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

// IsBTFStructPointerNamed reports whether typ is a BTF pointer to struct <structName>.
func IsBTFStructPointerNamed(typ btf.Type, structName string) bool {
	ptr, ok := btf.UnderlyingType(typ).(*btf.Pointer)
	if !ok {
		return false
	}
	st, ok := btf.UnderlyingType(ptr.Target).(*btf.Struct)
	return ok && st.Name == structName
}

// FixedWidthBasicKind returns the fixed-width Go scalar BasicKind of typ, or types.Invalid.
func FixedWidthBasicKind(typ types.Type) types.BasicKind {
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

// ABIKind describes the private calling convention used for a BPF
// subprogram. RegABI keeps small calls in BPF argument registers. FrameABI
// passes a typed argument frame in R1 and, when needed, a typed result frame
// in R2.
type ABIKind uint8

const (
	RegABI ABIKind = iota
	FrameABI
)

// ABIField describes one marshaled field in an ABI argument or result frame.
type ABIField struct {
	Name       string
	SourceType types.Type
	Storage    types.Type
	Offset     int64
	Size       int64
	Alignment  int64
	Slice      *SliceFrameLayout
	String     *StringFrameLayout
	Function   *FunctionValueFrameLayout
}

// SliceFrameLayout holds byte offsets within a slice descriptor frame field.
type SliceFrameLayout struct {
	DataOffset int64
	LenOffset  int64
	CapOffset  int64
}

// StringFrameLayout holds byte offsets within a string descriptor frame field.
type StringFrameLayout struct {
	DataOffset int64
	LenOffset  int64
}

// FunctionValueFrameLayout holds target and capture offsets for a callback field.
type FunctionValueFrameLayout struct {
	TargetIR      *Func
	TagOffset     int64
	CaptureFields []ABIField
}

// ABIFrame describes the struct type, fields, size, and alignment of a frame.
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

// PlanSubprogramABI computes the CallLayout for function given target sizes,
// async failure flag, and statically resolved callback/interface parameters.
func PlanSubprogramABI(function *Func, sizes types.Sizes, asyncFailure bool, functionParameters map[*Value]FunctionParameterPlan, resolvedInterfaces map[*Value]types.Type) (CallLayout, error) {
	if function == nil || sizes == nil {
		return CallLayout{}, diag.Errorf("subprogram ABI requires a typed IR function and target sizes")
	}
	signature := function.Signature
	if signature == nil {
		return CallLayout{}, diag.Errorf("subprogram ABI requires a typed IR function and target sizes")
	}
	callbackParameters := make(map[int]FunctionParameterPlan, len(functionParameters))
	functionParameterIndexes := make(map[int]bool, len(functionParameters)+len(resolvedInterfaces))
	for parameter, plan := range functionParameters {
		if parameter == nil || parameter.Function != function || plan.Parameter != parameter || plan.Target == nil ||
			plan.Index < 0 || plan.Index >= len(function.Params) || function.Value(function.Params[plan.Index]) != parameter {
			return CallLayout{}, diag.Errorf("function parameter IR ABI plan is incomplete")
		}
		if len(plan.FreeVars) != len(plan.Target.FreeVars) {
			return CallLayout{}, diag.Errorf("function parameter IR ABI plan has an incomplete callback capture layout")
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
			return CallLayout{}, diag.Errorf("closure capture in %s has no type", function.Name)
		}
		freeVarTypes = append(freeVarTypes, freevar.Type)
	}
	return PlanSubprogramABISignature(
		signature,
		freeVarTypes,
		sizes,
		asyncFailure,
		callbackParameters,
		functionParameterIndexes,
		IsBoundMethodThunk(function),
	)
}

// PlanSubprogramABISignature computes the CallLayout for a Go signature and free variables.
func PlanSubprogramABISignature(signature *types.Signature, freeVarTypes []types.Type, sizes types.Sizes, asyncFailure bool, callbackParameters map[int]FunctionParameterPlan, functionParameterIndexes map[int]bool, forceFrame ...bool) (CallLayout, error) {
	if signature == nil || sizes == nil {
		return CallLayout{}, diag.Errorf("subprogram ABI requires a typed function signature and target sizes")
	}
	if err := ValidateSubprogramSignature(isa.Current.Subprogram, signature, functionParameterIndexes); err != nil {
		return CallLayout{}, err
	}
	argumentTypes := make([]types.Type, 0, SignatureArgumentCount(signature)+len(freeVarTypes)+1)
	if receiver := signature.Recv(); receiver != nil {
		argumentTypes = append(argumentTypes, receiver.Type())
	}
	for index := range signature.Params().Len() {
		argumentTypes = append(argumentTypes, signature.Params().At(index).Type())
	}
	argumentTypes = append(argumentTypes, freeVarTypes...)
	registerCount := SignatureArgumentRegisterCount(signature) + len(freeVarTypes)
	if asyncFailure {
		registerCount++
	}
	if SubprogramUsesIndirectResult(signature) {
		registerCount++
	}
	forceFrameABI := len(forceFrame) != 0 && forceFrame[0]
	useFrame := forceFrameABI || signature.Variadic() || registerCount > len(isa.Current.Subprogram.ArgumentRegisters) ||
		SignatureHasPointerParameter(signature) || SignatureHasStringValue(signature) || len(functionParameterIndexes) != 0
	layout := CallLayout{
		Kind:              RegABI,
		HasResults:        signature.Results().Len() != 0,
		HasAsyncFailure:   asyncFailure,
		AsyncFailureIndex: len(argumentTypes),
		SourceArgCount:    SignatureArgumentCount(signature),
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
	layout.Arguments, err = MakeABIFrame("arg", argumentTypes, sizes, callbackParameters)
	if err != nil {
		return CallLayout{}, diag.Wrap("argument frame", err)
	}
	if layout.HasResults {
		resultTypes := make([]types.Type, signature.Results().Len())
		for index := range signature.Results().Len() {
			resultTypes[index] = signature.Results().At(index).Type()
		}
		layout.Results, err = MakeABIFrame("result", resultTypes, sizes, nil)
		if err != nil {
			return CallLayout{}, diag.Wrap("result frame", err)
		}
	}
	return layout, nil
}

// MakeABIFrame lays out a sequence of source types into a typed ABIFrame.
func MakeABIFrame(prefix string, sourceTypes []types.Type, sizes types.Sizes, functionParameters map[int]FunctionParameterPlan) (ABIFrame, error) {
	fields := make([]*types.Var, len(sourceTypes))
	storageTypes := make([]types.Type, len(sourceTypes))
	functionLayouts := make(map[int]*FunctionValueFrameLayout)
	for index, sourceType := range sourceTypes {
		if sourceType == nil {
			return ABIFrame{}, diag.Errorf("field %d has no source type", index)
		}
		storageType := ABIStorageType(sourceType)
		if callback, ok := functionParameters[index]; ok {
			var layout *FunctionValueFrameLayout
			var err error
			storageType, layout, err = FunctionValueStorage(callback, sizes)
			if err != nil {
				return ABIFrame{}, diag.Wrap(fmt.Sprintf("field %d callback descriptor", index+1), err)
			}
			functionLayouts[index] = layout
		}
		if storageType == nil {
			return ABIFrame{}, diag.Errorf("field %d of type %s has no frame representation", index+1, sourceType)
		}
		storageTypes[index] = storageType
		fields[index] = types.NewField(token.NoPos, nil, fmt.Sprintf("%s%d", prefix, index), storageType, false)
	}
	return MakeABIFrameLayout(sourceTypes, storageTypes, fields, functionLayouts, sizes)
}

// MakeABIFrameLayout computes field offsets, size, alignment, and descriptors for an ABIFrame.
func MakeABIFrameLayout(sourceTypes, storageTypes []types.Type, fields []*types.Var, functionLayouts map[int]*FunctionValueFrameLayout, sizes types.Sizes) (ABIFrame, error) {
	structure := types.NewStruct(fields, nil)
	size := sizes.Sizeof(structure)
	alignment := sizes.Alignof(structure)
	if size < 0 || size > isa.MaxStackBytes || alignment <= 0 || alignment > 8 {
		return ABIFrame{}, diag.Errorf("frame has unsupported size %d or alignment %d", size, alignment)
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
			return ABIFrame{}, diag.Errorf("field %d is outside the frame layout", index+1)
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
		if SupportedSliceParameterType(sourceType) {
			sliceStruct, ok := types.Unalias(storageTypes[index]).Underlying().(*types.Struct)
			if !ok {
				return ABIFrame{}, diag.Errorf("slice descriptor field %d is not a struct", index+1)
			}
			sliceFields := StructFields(sliceStruct)
			sliceOffsets := sizes.Offsetsof(sliceFields)
			if len(sliceOffsets) != 3 {
				return ABIFrame{}, diag.Errorf("slice descriptor field %d has an invalid layout", index+1)
			}
			frame.Fields[index].Slice = &SliceFrameLayout{
				DataOffset: sliceOffsets[0],
				LenOffset:  sliceOffsets[1],
				CapOffset:  sliceOffsets[2],
			}
		}
		if IsStringType(sourceType) {
			stringStruct, ok := types.Unalias(storageTypes[index]).Underlying().(*types.Struct)
			if !ok {
				return ABIFrame{}, diag.Errorf("string descriptor field %d is not a struct", index+1)
			}
			stringFields := StructFields(stringStruct)
			stringOffsets := sizes.Offsetsof(stringFields)
			if len(stringOffsets) != 2 {
				return ABIFrame{}, diag.Errorf("string descriptor field %d has an invalid layout", index+1)
			}
			frame.Fields[index].String = &StringFrameLayout{
				DataOffset: stringOffsets[0],
				LenOffset:  stringOffsets[1],
			}
		}
	}
	return frame, nil
}

// FunctionValueStorage constructs the struct storage type and layout for a callback parameter.
func FunctionValueStorage(plan FunctionParameterPlan, sizes types.Sizes) (types.Type, *FunctionValueFrameLayout, error) {
	if plan.Target == nil || len(plan.FreeVars) != len(plan.Target.FreeVars) || sizes == nil {
		return nil, nil, diag.Errorf("callback target or capture layout is incomplete")
	}
	fields := make([]*types.Var, 1, len(plan.FreeVars)+1)
	fields[0] = types.NewField(token.NoPos, nil, "target", types.Typ[types.Uint32], false)
	for index, freevar := range plan.FreeVars {
		if freevar == nil || freevar.Type == nil {
			return nil, nil, diag.Errorf("capture %d has no type", index+1)
		}
		fields = append(fields, types.NewField(token.NoPos, nil, fmt.Sprintf("capture%d", index), freevar.Type, false))
	}
	structure := types.NewStruct(fields, nil)
	offsets := sizes.Offsetsof(fields)
	if len(offsets) != len(fields) {
		return nil, nil, diag.Errorf("capture descriptor has an invalid target layout")
	}
	layout := &FunctionValueFrameLayout{TargetIR: plan.Target, TagOffset: offsets[0], CaptureFields: make([]ABIField, len(plan.FreeVars))}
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

// ABIStorageType returns the frame storage representation for sourceType.
func ABIStorageType(sourceType types.Type) types.Type {
	if IsMapParameterType(sourceType) || IsChannelType(sourceType) || IsErrorType(sourceType) || IsInterfaceType(sourceType) {
		// Channel, closed-domain error, and statically resolved interface values
		// are carried as a 64-bit compiler-owned identity or payload pointer.
		return types.Typ[types.Uint64]
	}
	if SupportedSliceParameterType(sourceType) {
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
	if IsStringType(sourceType) {
		fields := []*types.Var{
			types.NewField(token.NoPos, nil, "data", types.NewPointer(types.Typ[types.Byte]), false),
			types.NewField(token.NoPos, nil, "len", types.Typ[types.Int], false),
		}
		return types.NewStruct(fields, nil)
	}
	return sourceType
}

// SignatureHasStringValue reports whether signature accepts or returns a string.
func SignatureHasStringValue(signature *types.Signature) bool {
	if signature == nil {
		return false
	}
	if receiver := signature.Recv(); receiver != nil && IsStringType(receiver.Type()) {
		return true
	}
	for index := range signature.Params().Len() {
		if IsStringType(signature.Params().At(index).Type()) {
			return true
		}
	}
	for index := range signature.Results().Len() {
		if IsStringType(signature.Results().At(index).Type()) {
			return true
		}
	}
	return false
}

// ResolveStaticFunctionArgument resolves a function or closure argument value to its static target and captures.
func ResolveStaticFunctionArgument(function *Func, valueID ValueID) (*Func, []ValueID, bool) {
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
	case OpChangeType:
		if len(value.Def.Args) != 1 {
			return nil, nil, false
		}
		return ResolveStaticFunctionArgument(function, value.Def.Args[0])
	case OpMakeClosure:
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

// ClosureCaptureNeedsNullGuard reports whether loading freevar requires a nil check.
func ClosureCaptureNeedsNullGuard(function *Func, freevar *Value) bool {
	if function == nil || freevar == nil || freevar.Type == nil || IsBoundMethodThunk(function) && IsScalar(freevar.Type) {
		return false
	}
	pointer, ok := types.Unalias(freevar.Type).Underlying().(*types.Pointer)
	return ok && IsMemoryType(pointer.Elem())
}

// IsBoundMethodThunk reports whether function is a compiler-synthesized bound method wrapper.
func IsBoundMethodThunk(function *Func) bool {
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
		if !IsMemoryType(pointer.Elem()) {
			return false
		}
	} else if !IsScalar(receiverType) {
		return false
	}
	block := function.Blocks[0]
	if block == nil || len(block.Instructions) != 2 {
		return false
	}
	call := block.Instructions[0]
	if call == nil || call.Operation != OpCall || call.Call == nil || call.Call.IsInvoke ||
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
	for index := range function.Signature.Results().Len() {
		if !types.Identical(
			types.Unalias(function.Signature.Results().At(index).Type()),
			types.Unalias(callee.Signature.Results().At(index).Type()),
		) {
			return false
		}
	}
	returned := block.Instructions[1]
	if returned == nil || returned.Operation != OpReturn {
		return false
	}
	if len(returned.Args) == 0 {
		return function.Signature.Results().Len() == 0
	}
	return len(returned.Args) == 1 && returned.Args[0] == call.ID
}

// ValidateKernelProjectionSignature rejects KernelType projection types passed or returned by value.
func ValidateKernelProjectionSignature(signature *types.Signature, packagePath string) error {
	if signature == nil {
		return nil
	}
	if receiver := signature.Recv(); receiver != nil && isKernelProjectionValueType(receiver.Type(), packagePath) {
		return diag.Errorf("KernelType projection receiver %s must be a pointer", receiver.Type())
	}
	for index := range signature.Params().Len() {
		parameter := signature.Params().At(index)
		if isKernelProjectionValueType(parameter.Type(), packagePath) {
			return diag.Errorf("KernelType projection parameter %s must be a pointer", parameter.Type())
		}
	}
	for index := range signature.Results().Len() {
		result := signature.Results().At(index)
		if isKernelProjectionValueType(result.Type(), packagePath) {
			return diag.Errorf("KernelType projection result %s cannot be returned by value", result.Type())
		}
	}
	return nil
}

func isKernelProjectionValueType(typ types.Type, packagePath string) bool {
	if typ == nil {
		return false
	}
	if _, ok := types.Unalias(typ).Underlying().(*types.Pointer); ok {
		return false
	}
	_, ok := obj.KernelTypeRootName(types.NewPointer(typ), packagePath)
	return ok
}

// ValidateSubprogramSignature validates that a subprogram signature is representable in the BPF ABI.
func ValidateSubprogramSignature(_ isa.CallConvention, signature *types.Signature, functionParameters map[int]bool) error {
	if signature == nil || TypeContainsTypeParam(signature, make(map[types.Type]bool)) {
		return diag.Errorf("called functions must be non-generic")
	}
	if err := ValidateKernelProjectionSignature(signature, "ruraq.dev"); err != nil {
		return err
	}
	if receiver := signature.Recv(); receiver != nil && !IsScalar(receiver.Type()) && !IsAggregateType(receiver.Type()) && !SupportedSliceParameterType(receiver.Type()) && !IsChannelType(receiver.Type()) && !IsStringType(receiver.Type()) {
		if !SupportedStackPointerParameter(receiver.Type()) {
			return diag.Errorf("method receiver must be a supported value or pointer-to-local type")
		}
	}
	parameterIndex := 0
	if signature.Recv() != nil {
		parameterIndex = 1
	}
	for index := range signature.Params().Len() {
		parameterType := signature.Params().At(index).Type()
		if IsErrorType(parameterType) || IsMapParameterType(parameterType) {
			parameterIndex++
			continue
		}
		if _, isInterface := types.Unalias(parameterType).Underlying().(*types.Interface); isInterface {
			if functionParameters[parameterIndex] {
				parameterIndex++
				continue
			}
			return diag.Errorf("interface-valued subprogram parameters require call-site specialization over a closed concrete type set")
		}
		if _, isFunction := types.Unalias(parameterType).Underlying().(*types.Signature); isFunction && functionParameters[parameterIndex] {
			parameterIndex++
			continue
		}
		if !IsScalar(parameterType) && !IsAggregateType(parameterType) && !SupportedSliceParameterType(parameterType) && !IsChannelType(parameterType) && !IsStringType(parameterType) && !SupportedStackPointerParameter(parameterType) {
			if _, isPointer := types.Unalias(parameterType).Underlying().(*types.Pointer); isPointer {
				return diag.Errorf("pointer argument must reference proven non-nil local stack storage")
			}
			return diag.Errorf("called function parameters must be supported scalars, fixed aggregates, scalar slices, bounded strings, or statically resolved channels; local pointers require proven non-nil stack storage")
		}
		parameterIndex++
	}
	if signature.Results().Len() == 1 {
		result := signature.Results().At(0).Type()
		if !IsScalar(result) && !IsAggregateType(result) && !IsChannelType(result) && !IsStringType(result) && !IsErrorType(result) {
			if IsSliceType(result) {
				return diag.Errorf("called functions may not return slices because packet-backed slices cannot escape")
			}
			return diag.Errorf("called functions may return one supported scalar, fixed aggregate, bounded string, or statically resolved channel")
		}
	}
	if signature.Results().Len() > 1 {
		for index := range signature.Results().Len() {
			result := signature.Results().At(index).Type()
			if !IsScalar(result) && !IsAggregateType(result) && !IsStringType(result) && !IsErrorType(result) {
				return diag.Errorf("multiple return values must be supported scalars, fixed aggregates, or bounded strings")
			}
		}
	}
	return nil
}

// SupportedStackPointerParameter reports whether typ is a pointer to a supported local value type.
func SupportedStackPointerParameter(typ types.Type) bool {
	if typ == nil {
		return false
	}
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	return ok && (IsMemoryType(pointer.Elem()) || IsLocalAllocStructType(pointer.Elem()))
}

// SignatureHasPointerParameter reports whether signature has any stack-pointer parameter.
func SignatureHasPointerParameter(signature *types.Signature) bool {
	if signature == nil {
		return false
	}
	for index := range signature.Params().Len() {
		if SupportedStackPointerParameter(signature.Params().At(index).Type()) {
			return true
		}
	}
	return false
}

// SubprogramUsesIndirectResult reports whether signature returns via an indirect result pointer.
func SubprogramUsesIndirectResult(signature *types.Signature) bool {
	if signature == nil {
		return false
	}
	return signature.Results().Len() > 1 ||
		signature.Results().Len() == 1 && IsAggregateType(signature.Results().At(0).Type())
}

// SubprogramIndirectResultType returns the indirect result type for signature, if any.
func SubprogramIndirectResultType(signature *types.Signature) (types.Type, bool) {
	if !SubprogramUsesIndirectResult(signature) {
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

// SubprogramResultLayout holds the layout of an indirect subprogram return buffer.
type SubprogramResultLayout struct {
	Type      types.Type
	Offsets   []int64
	Size      int
	Alignment int
}

// LayoutSubprogramResults computes the indirect result buffer layout for signature.
func LayoutSubprogramResults(signature *types.Signature, sizes types.Sizes) (SubprogramResultLayout, error) {
	if !SubprogramUsesIndirectResult(signature) || sizes == nil {
		return SubprogramResultLayout{}, diag.Errorf("function has no indirect result layout")
	}
	typ, ok := SubprogramIndirectResultType(signature)
	if !ok {
		return SubprogramResultLayout{}, diag.Errorf("function has no indirect result type")
	}
	layout := SubprogramResultLayout{
		Type:      typ,
		Size:      int(sizes.Sizeof(typ)),
		Alignment: int(sizes.Alignof(typ)),
		Offsets:   make([]int64, signature.Results().Len()),
	}
	if signature.Results().Len() > 1 {
		fields := make([]*types.Var, signature.Results().Len())
		for index := range fields {
			fields[index] = types.NewField(token.NoPos, nil, fmt.Sprintf("result%d", index), signature.Results().At(index).Type(), false)
		}
		layout.Offsets = sizes.Offsetsof(fields)
	}
	if layout.Size < 0 || layout.Alignment <= 0 || layout.Alignment > 8 {
		return SubprogramResultLayout{}, diag.Errorf("indirect result has an unsupported size or alignment")
	}
	for index, offset := range layout.Offsets {
		resultSize := sizes.Sizeof(signature.Results().At(index).Type())
		if offset < 0 || offset > int64(layout.Size) || resultSize < 0 || resultSize > int64(layout.Size)-offset {
			return SubprogramResultLayout{}, diag.Errorf("indirect result field %d exceeds its result layout", index)
		}
	}
	return layout, nil
}

// SupportedSliceParameterType reports whether typ is a slice of scalars.
func SupportedSliceParameterType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	sliceType, ok := types.Unalias(typ).Underlying().(*types.Slice)
	return ok && IsScalar(sliceType.Elem())
}

// ArgumentRegisterCount returns how many BPF registers typ occupies in RegABI.
func ArgumentRegisterCount(typ types.Type) int {
	if SupportedSliceParameterType(typ) {
		return 3
	}
	return 1
}

// SignatureArgumentRegisterCount returns total BPF registers needed by signature's arguments.
func SignatureArgumentRegisterCount(signature *types.Signature) int {
	if signature == nil {
		return 0
	}
	count := 0
	if receiver := signature.Recv(); receiver != nil {
		count += ArgumentRegisterCount(receiver.Type())
	}
	for index := range signature.Params().Len() {
		count += ArgumentRegisterCount(signature.Params().At(index).Type())
	}
	return count
}

// SignatureArgumentRegisterOffset returns the starting register slot for argument index.
func SignatureArgumentRegisterOffset(signature *types.Signature, index int) (int, error) {
	if index < 0 || index >= SignatureArgumentCount(signature) {
		return 0, diag.Errorf("argument %d has no matching parameter", index+1)
	}
	offset := 0
	for current := range index {
		typ := SignatureArgumentType(signature, current)
		if typ == nil {
			return 0, diag.Errorf("argument %d has no matching parameter", current+1)
		}
		offset += ArgumentRegisterCount(typ)
	}
	return offset, nil
}

// ValidateCall checks that signature is valid and accepts argumentCount arguments.
func ValidateCall(c isa.CallConvention, signature *types.Signature, argumentCount int) error {
	return ValidateCallWithFunctionParameters(c, signature, argumentCount, nil)
}

// ValidateCallWithFunctionParameters checks signature validity and argument count with resolved callback/interface parameters.
func ValidateCallWithFunctionParameters(c isa.CallConvention, signature *types.Signature, argumentCount int, functionParameters map[int]bool) error {
	if err := ValidateSubprogramSignature(c, signature, functionParameters); err != nil {
		return err
	}
	if argumentCount != SignatureArgumentCount(signature) {
		return diag.Errorf("call has %d arguments for a signature with %d parameters", argumentCount, SignatureArgumentCount(signature))
	}
	return nil
}

// SignatureArgumentCount returns the total number of arguments (including receiver) in signature.
func SignatureArgumentCount(signature *types.Signature) int {
	if signature == nil {
		return 0
	}
	count := signature.Params().Len()
	if signature.Recv() != nil {
		count++
	}
	return count
}

// SignatureArgumentType returns the type of the index-th argument (receiver at 0, if present).
func SignatureArgumentType(signature *types.Signature, index int) types.Type {
	if signature == nil {
		return nil
	}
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

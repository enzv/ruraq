// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"go/token"
	"go/types"
	"math/bits"
	"sort"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/features"
	"golang.org/x/sys/unix"
)

// bpfTarget is the private target model currently implemented by the
// compiler. It describes the encoding, call ABIs, and instruction forms the
// backend knows how to emit. It deliberately makes no kernel-version claim.
type bpfTarget struct {
	byteOrder    binary.ByteOrder
	entry        callConvention
	helper       callConvention
	subprogram   callConvention
	instructions instructionForms
}

// isaProfile describes optional eBPF ISA extensions enabled for a target
// kernel. Its zero value corresponds to the conservative Linux 5.15 subset.
type isaProfile struct {
	HasAtomicBitwise bool // Linux 5.12+: atomic OR/AND/XOR
	HasMOVSX         bool // Linux 6.6+ (ISA v4): sign-extending MOV
	HasBSWAP         bool // Linux 6.6+ (ISA v4): unconditional byte swap
	HasSignedDivMod  bool // Linux 6.6+ (ISA v4): SDIV/SMOD
	HasGOTOL         bool // Linux 6.6+ (ISA v4): 32-bit unconditional jump
}

func isaProfileForKernel(major, minor int) isaProfile {
	p := isaProfile{
		HasAtomicBitwise: major > 5 || (major == 5 && minor >= 12),
	}
	if major > 6 || (major == 6 && minor >= 6) {
		p.HasMOVSX = true
		p.HasBSWAP = true
		p.HasSignedDivMod = true
		p.HasGOTOL = true
	}
	return p
}

type callConvention struct {
	argumentRegisters  []asm.Register
	resultRegister     asm.Register
	clobberedRegisters []asm.Register
}

func (c callConvention) argumentRegister(index int) (asm.Register, error) {
	if index < 0 || index >= len(c.argumentRegisters) {
		return 0, FormatError("argument %d exceeds the convention limit of %d", index+1, len(c.argumentRegisters))
	}
	return c.argumentRegisters[index], nil
}

func (c callConvention) arguments(count int) ([]asm.Register, error) {
	if count < 0 || count > len(c.argumentRegisters) {
		return nil, FormatError("call has %d arguments; convention supports at most %d", count, len(c.argumentRegisters))
	}
	return c.argumentRegisters[:count], nil
}

func (c callConvention) validateEffects() error {
	if !containsRegister(c.clobberedRegisters, c.resultRegister) {
		return FormatError("call convention does not account for its result register clobber")
	}
	for _, register := range c.argumentRegisters {
		if !containsRegister(c.clobberedRegisters, register) {
			return FormatError("call convention does not account for argument register %s clobber", register)
		}
	}
	return nil
}

func (c callConvention) validateSubprogramSignatureWithFunctionParameters(signature *types.Signature, functionParameters map[int]bool) error {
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

func (c callConvention) validateCall(signature *types.Signature, argumentCount int) error {
	return c.validateCallWithFunctionParameters(signature, argumentCount, nil)
}

func (c callConvention) validateCallWithFunctionParameters(signature *types.Signature, argumentCount int, functionParameters map[int]bool) error {
	if err := c.validateSubprogramSignatureWithFunctionParameters(signature, functionParameters); err != nil {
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

type instructionForms struct {
	aluOperations      []asm.ALUOp
	jumpOperations     []asm.JumpOp
	memorySizes        []asm.Size
	atomicOperations   []asm.AtomicOp
	helperFunctions    []asm.BuiltinFunc
	wideImmediateLoads bool
	functionReferences bool
	mapPointerLoads    bool
	helperCalls        bool
	subprogramCalls    bool
	exit               bool
}

func (f instructionForms) validate(instruction asm.Instruction) error {
	opcode := instruction.OpCode
	class := opcode.Class()
	source := opcode.Source()

	switch class {
	case asm.ALUClass, asm.ALU64Class:
		if !containsALUOp(f.aluOperations, opcode.ALUOp()) {
			return FormatError("unsupported ALU instruction form %s", opcode)
		}
		if opcode.ALUOp() == asm.Swap {
			if opcode.Endianness() != asm.LE && opcode.Endianness() != asm.BE {
				return FormatError("unsupported endian conversion %s", opcode.Endianness())
			}
			if instruction.Constant != 16 && instruction.Constant != 32 && instruction.Constant != 64 {
				return FormatError("unsupported endian conversion width %d", instruction.Constant)
			}
			return nil
		}
		if !isALUSource(source) {
			return FormatError("unsupported ALU instruction source %s", source)
		}
		return nil
	case asm.JumpClass, asm.Jump32Class:
		jump := opcode.JumpOp()
		switch jump {
		case asm.Call:
			if opcode.Class() != asm.JumpClass {
				return FormatError("call uses unsupported instruction class %s", class)
			}
			if instruction.Reference() != "" {
				if !f.subprogramCalls {
					return FormatError("subprogram calls are not supported")
				}
			} else {
				if !f.helperCalls {
					return FormatError("helper calls are not supported")
				}
				if !containsBuiltin(f.helperFunctions, asm.BuiltinFunc(instruction.Constant)) {
					return FormatError("helper %d is not supported by the current BPF target", instruction.Constant)
				}
			}
			return nil
		case asm.Exit:
			if !f.exit || class != asm.JumpClass {
				return FormatError("program exit instruction is not supported")
			}
			return nil
		case asm.Ja:
			if class != asm.JumpClass {
				return FormatError("unconditional jump uses unsupported instruction class %s", class)
			}
			return nil
		default:
			if containsJumpOp(f.jumpOperations, jump) && isALUSource(source) {
				return nil
			}
			return FormatError("unsupported branch instruction form %s", opcode)
		}
	case asm.LdClass:
		if opcode.Mode() != asm.ImmMode || opcode.Size() != asm.DWord {
			return FormatError("unsupported immediate load form %s", opcode)
		}
		if instruction.IsLoadFromMap() {
			if !f.mapPointerLoads {
				return FormatError("map pointer loads are not supported")
			}
			return nil
		}
		if f.functionReferences && instruction.IsFunctionReference() && instruction.Src == asm.PseudoFunc {
			return nil
		}
		if !f.wideImmediateLoads || !instruction.IsConstantLoad(asm.DWord) {
			return FormatError("wide immediate loads are not supported")
		}
		return nil
	case asm.StXClass:
		if opcode.Mode() == asm.AtomicMode {
			if (opcode.Size() != asm.Word && opcode.Size() != asm.DWord) || !containsAtomicOp(f.atomicOperations, opcode.AtomicOp()) || !containsSize(f.memorySizes, opcode.Size()) {
				return FormatError("unsupported atomic instruction form %s", opcode)
			}
			return nil
		}
		if opcode.Mode() != asm.MemMode || !containsSize(f.memorySizes, opcode.Size()) {
			return FormatError("unsupported memory instruction form %s", opcode)
		}
		return nil
	case asm.LdXClass, asm.StClass:
		if opcode.Mode() != asm.MemMode || !containsSize(f.memorySizes, opcode.Size()) {
			return FormatError("unsupported memory instruction form %s", opcode)
		}
		return nil
	default:
		return FormatError("unsupported instruction class %s", class)
	}
}

func containsAtomicOp(operations []asm.AtomicOp, operation asm.AtomicOp) bool {
	for _, candidate := range operations {
		if candidate == operation {
			return true
		}
	}
	return false
}

func isALUSource(source asm.Source) bool {
	return source == asm.ImmSource || source == asm.RegSource
}

func containsALUOp(operations []asm.ALUOp, operation asm.ALUOp) bool {
	for _, candidate := range operations {
		if candidate == operation {
			return true
		}
	}
	return false
}

func containsJumpOp(operations []asm.JumpOp, operation asm.JumpOp) bool {
	for _, candidate := range operations {
		if candidate == operation {
			return true
		}
	}
	return false
}

func containsSize(sizes []asm.Size, size asm.Size) bool {
	for _, candidate := range sizes {
		if candidate == size {
			return true
		}
	}
	return false
}

func containsRegister(registers []asm.Register, register asm.Register) bool {
	for _, candidate := range registers {
		if candidate == register {
			return true
		}
	}
	return false
}

func containsBuiltin(functions []asm.BuiltinFunc, function asm.BuiltinFunc) bool {
	for _, candidate := range functions {
		if candidate == function {
			return true
		}
	}
	return false
}

var currentBPF = bpfTarget{
	byteOrder: binary.LittleEndian,
	entry: callConvention{
		argumentRegisters: []asm.Register{asm.R1},
		resultRegister:    asm.R0,
	},
	helper: callConvention{
		argumentRegisters: []asm.Register{asm.R1, asm.R2, asm.R3, asm.R4, asm.R5},
		resultRegister:    asm.R0,
		clobberedRegisters: []asm.Register{
			asm.R0, asm.R1, asm.R2, asm.R3, asm.R4, asm.R5,
		},
	},
	subprogram: callConvention{
		argumentRegisters: []asm.Register{asm.R1, asm.R2, asm.R3, asm.R4, asm.R5},
		resultRegister:    asm.R0,
		clobberedRegisters: []asm.Register{
			asm.R0, asm.R1, asm.R2, asm.R3, asm.R4, asm.R5,
		},
	},
	instructions: instructionForms{
		aluOperations: []asm.ALUOp{
			asm.Add, asm.Sub, asm.Mul, asm.Div, asm.Mod, asm.Neg, asm.Or, asm.And,
			asm.LSh, asm.RSh, asm.ArSh, asm.Xor, asm.Mov, asm.Swap,
		},
		jumpOperations: []asm.JumpOp{
			asm.JEq, asm.JNE, asm.JLT, asm.JLE, asm.JGT, asm.JGE,
			asm.JSLT, asm.JSLE, asm.JSGT, asm.JSGE,
		},
		memorySizes: []asm.Size{asm.Byte, asm.Half, asm.Word, asm.DWord},
		atomicOperations: []asm.AtomicOp{
			asm.CmpXchg, asm.AddAtomic, asm.FetchAdd,
			asm.AndAtomic, asm.FetchAnd, asm.OrAtomic, asm.FetchOr, asm.Xchg,
		},
		helperFunctions:    registeredKernelHelpers(),
		wideImmediateLoads: true,
		functionReferences: true,
		mapPointerLoads:    true,
		helperCalls:        true,
		subprogramCalls:    true,
		exit:               true,
	},
}

// ExecutionCapability identifies the attachment and load flags of an ELF program.
// An explicit attach type of zero denotes BPF_CGROUP_INET_INGRESS. A nil attach
// type denotes an absent attach type.
type ExecutionCapability struct {
	AttachType *ebpf.AttachType `json:"attachType,omitempty"`
	AttachTo   string           `json:"attachTo,omitempty"`
	Flags      uint32           `json:"flags"`
}

// CapabilityRequirement describes one capability needed by emitted bytecode.
type CapabilityRequirement struct {
	Kind   string `json:"kind"`
	Name   string `json:"name"`
	Reason string `json:"reason"`
}

// CapabilityError identifies a required kernel capability that is missing.
type CapabilityError struct {
	Requirement CapabilityRequirement
	Detail      string
}

func (err *CapabilityError) Error() string {
	if err == nil {
		return "ruraq: target capability error"
	}
	return fmt.Sprintf("ruraq: target does not satisfy %s %q: %s", err.Requirement.Kind, err.Requirement.Name, err.Detail)
}

// VerifyResult reports the outcome of VerifyObject against either the running
// kernel ("kernel") or an explicit reference *btf.Spec ("btf").
type VerifyResult struct {
	Entry        string
	ProgramType  string
	Mode         string
	Requirements []CapabilityRequirement
}

// VerifyObject verifies one ELF entry against the running kernel (kernelBTF == nil)
// or validates its BTF and kfunc requirements offline against an explicit *btf.Spec.
func VerifyObject(object []byte, entry string, kernelBTF *btf.Spec) (*VerifyResult, error) {
	if len(object) == 0 {
		return nil, FormatError("ruraq: verify requires a non-empty ELF object")
	}
	if strings.TrimSpace(entry) == "" {
		return nil, FormatError("ruraq: verify requires an entry name")
	}

	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		return nil, WrapError("ruraq: verify parse ELF", err)
	}
	program := spec.Programs[entry]
	if program == nil {
		return nil, FormatError("ruraq: verify entry %q is absent from the ELF", entry)
	}
	if program.Type == ebpf.UnspecifiedProgram {
		return nil, FormatError("ruraq: verify entry %q has no BPF program type", entry)
	}

	reqs := RequirementsForProgram(program, spec.Maps)

	if kernelBTF != nil {
		if err := validateRequirementsAgainstBTF(program, reqs, kernelBTF); err != nil {
			return nil, err
		}
		return &VerifyResult{
			Entry:        entry,
			ProgramType:  ProgramTypeName(program.Type),
			Mode:         "btf",
			Requirements: reqs,
		}, nil
	}

	if err := probeHostFeatures(program, spec.Maps); err != nil {
		return nil, err
	}
	probeSpec := isolateSingleProgramSpec(spec, entry)
	coll, err := ebpf.NewCollectionWithOptions(probeSpec, ebpf.CollectionOptions{})
	if err != nil {
		return nil, WrapError("ruraq: verify load program", err)
	}
	coll.Close()

	return &VerifyResult{
		Entry:        entry,
		ProgramType:  ProgramTypeName(program.Type),
		Mode:         "kernel",
		Requirements: reqs,
	}, nil
}

func probeHostFeatures(program *ebpf.ProgramSpec, maps map[string]*ebpf.MapSpec) error {
	if err := features.HaveProgramType(program.Type); err != nil {
		if errors.Is(err, unix.EPERM) {
			return err
		}
		return WrapError("ruraq: host kernel lacks program type "+ProgramTypeName(program.Type), err)
	}
	for _, m := range maps {
		if m == nil {
			continue
		}
		if err := features.HaveMapType(m.Type); err != nil {
			if errors.Is(err, unix.EPERM) {
				return err
			}
			return WrapError("ruraq: host kernel lacks map type "+m.Type.String(), err)
		}
	}
	seen := make(map[asm.BuiltinFunc]struct{})
	for _, inst := range program.Instructions {
		if !inst.IsBuiltinCall() {
			continue
		}
		fn := asm.BuiltinFunc(inst.Constant)
		if _, ok := seen[fn]; ok {
			continue
		}
		seen[fn] = struct{}{}
		if err := features.HaveProgramHelper(program.Type, fn); err != nil {
			if errors.Is(err, unix.EPERM) {
				return err
			}
			return WrapError("ruraq: host kernel lacks helper "+fn.String()+" for "+ProgramTypeName(program.Type), err)
		}
	}
	return nil
}

func validateRequirementsAgainstBTF(program *ebpf.ProgramSpec, reqs []CapabilityRequirement, kernelBTF *btf.Spec) error {
	for _, req := range reqs {
		switch req.Kind {
		case "btf":
			if req.Name == "vmlinux" {
				continue
			}
			if _, err := kernelBTF.AnyTypeByName(req.Name); err != nil {
				return &CapabilityError{
					Requirement: req,
					Detail:      fmt.Sprintf("BTF type %q not found in reference kernel BTF: %v", req.Name, err),
				}
			}
		case "kfunc":
			var fn *btf.Func
			if err := kernelBTF.TypeByName(req.Name, &fn); err != nil {
				return &CapabilityError{
					Requirement: req,
					Detail:      fmt.Sprintf("kfunc %q not found in reference kernel BTF: %v", req.Name, err),
				}
			}
		}
	}
	if root := structOpsAttachmentRoot(program); root != "" {
		var st *btf.Struct
		if err := kernelBTF.TypeByName(root, &st); err != nil {
			return &CapabilityError{
				Requirement: CapabilityRequirement{Kind: "btf", Name: root, Reason: "struct_ops target type"},
				Detail:      fmt.Sprintf("struct_ops type %q not found in reference kernel BTF: %v", root, err),
			}
		}
	}
	return nil
}

func isolateSingleProgramSpec(spec *ebpf.CollectionSpec, entry string) *ebpf.CollectionSpec {
	isolated := spec.Copy()
	for name := range isolated.Programs {
		if name != entry {
			delete(isolated.Programs, name)
		}
	}
	for _, m := range isolated.Maps {
		if m != nil {
			m.Pinning = ebpf.PinNone
		}
	}
	return isolated
}

// RequirementsForProgram extracts helper, kfunc, and map requirements from
// the exact program specification and collection map set.
func RequirementsForProgram(program *ebpf.ProgramSpec, maps map[string]*ebpf.MapSpec) []CapabilityRequirement {
	if program == nil {
		return nil
	}
	requirements := make(map[string]CapabilityRequirement)
	if root := structOpsAttachmentRoot(program); root != "" {
		requirements["btf:"+root] = CapabilityRequirement{Kind: "btf", Name: root, Reason: "emitted operations callback requires its registered target type"}
	}
	for _, instruction := range program.Instructions {
		if btf.CORERelocationMetadata(&instruction) != nil {
			requirements["btf:vmlinux"] = CapabilityRequirement{Kind: "btf", Name: "vmlinux", Reason: "CO-RE relocation in emitted instructions"}
		}
		if instruction.IsBuiltinCall() {
			name := asm.BuiltinFunc(instruction.Constant).String()
			requirements["helper:"+name] = CapabilityRequirement{Kind: "helper", Name: name, Reason: "BPF helper call in emitted instructions"}
		}
		if instruction.IsKfuncCall() && instruction.Reference() != "" {
			name := instruction.Reference()
			requirements["kfunc:"+name] = CapabilityRequirement{Kind: "kfunc", Name: name, Reason: "BPF kfunc call in emitted instructions"}
		}
	}
	for _, requirement := range requirements {
		if requirement.Kind == "kfunc" && (strings.HasPrefix(requirement.Name, "bpf_wq_") || requirement.Name == "bpf_wq_start") {
			requirements["callback:workqueue"] = CapabilityRequirement{Kind: "callback", Name: "workqueue", Reason: "emitted BPF workqueue callback operation"}
			requirements["btf:bpf_wq"] = CapabilityRequirement{Kind: "btf", Name: "bpf_wq", Reason: "workqueue value requires target BTF type metadata"}
		}
		if requirement.Kind == "kfunc" && strings.Contains(requirement.Name, "spin_lock") {
			requirements["lock:bpf_spin_lock"] = CapabilityRequirement{Kind: "lock", Name: "bpf_spin_lock", Reason: "emitted BPF spin-lock operation"}
			requirements["btf:bpf_spin_lock"] = CapabilityRequirement{Kind: "btf", Name: "bpf_spin_lock", Reason: "lock field requires target BTF type metadata"}
		}
		if requirement.Kind == "helper" && (strings.Contains(requirement.Name, "SpinLock") || strings.Contains(requirement.Name, "spin_lock")) {
			requirements["lock:bpf_spin_lock"] = CapabilityRequirement{Kind: "lock", Name: "bpf_spin_lock", Reason: "emitted BPF spin-lock helper operation"}
		}
	}
	for _, spec := range maps {
		if spec == nil {
			continue
		}
		mapType := spec.Type.String()
		requirements["map:"+mapType] = CapabilityRequirement{Kind: "map", Name: mapType, Reason: "map referenced by the compiled collection"}
	}
	result := make([]CapabilityRequirement, 0, len(requirements))
	for _, requirement := range requirements {
		result = append(result, requirement)
	}
	sort.Slice(result, func(i, j int) bool {
		if result[i].Kind != result[j].Kind {
			return result[i].Kind < result[j].Kind
		}
		return result[i].Name < result[j].Name
	})
	return result
}

func structOpsAttachmentRoot(program *ebpf.ProgramSpec) string {
	if program.Type != ebpf.StructOps {
		return ""
	}
	root, member, _ := strings.Cut(program.AttachTo, ":")
	if member == "" {
		return ""
	}
	return root
}

// insnEffect is the single declarative specification of a BPF instruction's
// register, memory, and control-flow effects (K2 §7). Validation, CFG liveness,
// verifier attribute propagation, bytecode optimization, EPSO slicing, and the
// pure-Go BPF interpreter all derive from this table.
type insnEffect struct {
	readsDst            bool
	readsSrc            bool
	writesDst           bool
	writesSrc           bool
	writesR0            bool
	readsR0             bool
	memSize             uint8
	is32Bit             bool
	isMemoryLoad        bool
	isMemoryStore       bool
	isAtomic            bool
	isBranch            bool
	isJump              bool
	isCall              bool
	isExit              bool
	clobbersCallerSaved bool
}

func (f instructionForms) effect(inst asm.Instruction) insnEffect {
	op := inst.OpCode
	class := op.Class()
	source := op.Source()

	switch class {
	case asm.ALUClass, asm.ALU64Class:
		alu := op.ALUOp()
		eff := insnEffect{
			writesDst: true,
			is32Bit:   class == asm.ALUClass,
		}
		if alu != asm.Mov {
			eff.readsDst = true
		}
		if alu != asm.Neg && alu != asm.Swap && source == asm.RegSource {
			eff.readsSrc = true
		}
		return eff
	case asm.LdClass:
		return insnEffect{writesDst: true}
	case asm.LdXClass:
		return insnEffect{
			readsSrc:     true,
			writesDst:    true,
			isMemoryLoad: true,
			memSize:      uint8(op.Size().Sizeof()),
		}
	case asm.StClass:
		return insnEffect{
			readsDst:      true,
			isMemoryStore: true,
			memSize:       uint8(op.Size().Sizeof()),
		}
	case asm.StXClass:
		eff := insnEffect{
			readsDst:      true,
			readsSrc:      true,
			isMemoryStore: true,
			memSize:       uint8(op.Size().Sizeof()),
		}
		if op.Mode() == asm.AtomicMode {
			eff.isAtomic = true
			eff.isMemoryLoad = true
			atomicOp := op.AtomicOp()
			switch atomicOp {
			case asm.FetchAdd, asm.FetchAnd, asm.FetchOr, asm.Xchg:
				eff.writesSrc = true
			case asm.CmpXchg:
				eff.readsR0 = true
				eff.writesR0 = true
			}
		}
		return eff
	case asm.JumpClass, asm.Jump32Class:
		jump := op.JumpOp()
		switch jump {
		case asm.Exit:
			return insnEffect{isExit: true, readsR0: true}
		case asm.Call:
			return insnEffect{
				isCall:              true,
				writesR0:            true,
				clobbersCallerSaved: true,
			}
		case asm.Ja:
			return insnEffect{isJump: true}
		default:
			return insnEffect{
				isBranch: true,
				is32Bit:  class == asm.Jump32Class,
				readsDst: true,
				readsSrc: source == asm.RegSource,
			}
		}
	default:
		return insnEffect{}
	}
}

// regMaskBit returns the bitmask position for a BPF register R0..R10.
func regMaskBit(r asm.Register) uint16 {
	if r <= asm.R10 {
		return uint16(1) << uint(r)
	}
	return 0
}

// insnReadMask returns the bitmask of registers read by inst.
func insnReadMask(inst asm.Instruction) uint16 {
	eff := currentBPF.instructions.effect(inst)
	var mask uint16
	if eff.readsDst {
		mask |= regMaskBit(inst.Dst)
	}
	if eff.readsSrc {
		mask |= regMaskBit(inst.Src)
	}
	if eff.readsR0 {
		mask |= regMaskBit(asm.R0)
	}
	if eff.isCall {
		// Calls may consume R1..R5.
		mask |= regMaskBit(asm.R1) | regMaskBit(asm.R2) | regMaskBit(asm.R3) | regMaskBit(asm.R4) | regMaskBit(asm.R5)
	}
	return mask
}

// insnWriteMask returns the bitmask of registers written (or clobbered) by inst.
func insnWriteMask(inst asm.Instruction) uint16 {
	eff := currentBPF.instructions.effect(inst)
	var mask uint16
	if eff.writesDst {
		mask |= regMaskBit(inst.Dst)
	}
	if eff.writesSrc {
		mask |= regMaskBit(inst.Src)
	}
	if eff.writesR0 {
		mask |= regMaskBit(asm.R0)
	}
	if eff.clobbersCallerSaved {
		mask |= regMaskBit(asm.R0) | regMaskBit(asm.R1) | regMaskBit(asm.R2) | regMaskBit(asm.R3) | regMaskBit(asm.R4) | regMaskBit(asm.R5)
	}
	return mask
}

const bpfVMMemBase uint64 = 0x100000

// bpfVMState holds the machine state for the pure-Go BPF interpreter derived
// from currentBPF.instructions. Stack lives at [0, MaxStackBytes] with R10 =
// MaxStackBytes; optional Mem lives at [bpfVMMemBase, bpfVMMemBase+len(Mem)).
type bpfVMState struct {
	Regs  [11]uint64
	Stack [MaxStackBytes]byte
	Mem   []byte
	Steps int
}

func (s *bpfVMState) resolveAddr(base uint64, off int16, size int) ([]byte, error) {
	addr := int64(base) + int64(off)
	if addr >= 0 && addr+int64(size) <= MaxStackBytes {
		return s.Stack[addr : addr+int64(size)], nil
	}
	if len(s.Mem) > 0 && addr >= int64(bpfVMMemBase) && addr+int64(size) <= int64(bpfVMMemBase)+int64(len(s.Mem)) {
		rel := addr - int64(bpfVMMemBase)
		return s.Mem[rel : rel+int64(size)], nil
	}
	return nil, FormatError("bpf vm: out-of-bounds memory access at %#x (size %d)", uint64(addr), size)
}

func bpfVMReadLE(buf []byte) uint64 {
	switch len(buf) {
	case 1:
		return uint64(buf[0])
	case 2:
		return uint64(binary.LittleEndian.Uint16(buf))
	case 4:
		return uint64(binary.LittleEndian.Uint32(buf))
	case 8:
		return binary.LittleEndian.Uint64(buf)
	default:
		return 0
	}
}

func bpfVMWriteLE(buf []byte, v uint64) {
	switch len(buf) {
	case 1:
		buf[0] = byte(v)
	case 2:
		binary.LittleEndian.PutUint16(buf, uint16(v))
	case 4:
		binary.LittleEndian.PutUint32(buf, uint32(v))
	case 8:
		binary.LittleEndian.PutUint64(buf, v)
	}
}

// interpretBPF executes a sequence of BPF instructions in pure Go against
// state, bounded by maxSteps. It is used to test bytecode rewrites and EPSO
// rules without kernel round-trips.
func interpretBPF(insns asm.Instructions, state *bpfVMState, maxSteps int) error {
	if state == nil {
		return FormatError("bpf vm: nil state")
	}
	if maxSteps <= 0 {
		maxSteps = 10000
	}
	labels := make(map[string]int, len(insns))
	for i, inst := range insns {
		if sym := inst.Symbol(); sym != "" {
			labels[sym] = i
		}
	}
	pc := 0
	for pc >= 0 && pc < len(insns) {
		if state.Steps >= maxSteps {
			return FormatError("bpf vm: exceeded step limit %d", maxSteps)
		}
		state.Steps++
		inst := insns[pc]
		op := inst.OpCode
		class := op.Class()

		switch class {
		case asm.ALUClass, asm.ALU64Class:
			if inst.Dst > asm.R9 {
				return FormatError("bpf vm: illegal write to register %s at pc %d", inst.Dst, pc)
			}
			is32 := class == asm.ALUClass
			alu := op.ALUOp()
			dst := state.Regs[inst.Dst]
			var src uint64
			if op.Source() == asm.RegSource {
				if inst.Src > asm.R10 {
					return FormatError("bpf vm: illegal source register %s at pc %d", inst.Src, pc)
				}
				src = state.Regs[inst.Src]
			} else {
				src = uint64(int64(int32(inst.Constant)))
			}
			var res uint64
			if is32 {
				d32, s32 := uint32(dst), uint32(src)
				switch alu {
				case asm.Add:
					res = uint64(d32 + s32)
				case asm.Sub:
					res = uint64(d32 - s32)
				case asm.Mul:
					res = uint64(d32 * s32)
				case asm.Div:
					if s32 != 0 {
						res = uint64(d32 / s32)
					}
				case asm.Mod:
					if s32 != 0 {
						res = uint64(d32 % s32)
					}
				case asm.Neg:
					res = uint64(uint32(-int32(d32)))
				case asm.Or:
					res = uint64(d32 | s32)
				case asm.And:
					res = uint64(d32 & s32)
				case asm.LSh:
					res = uint64(d32 << (s32 & 31))
				case asm.RSh:
					res = uint64(d32 >> (s32 & 31))
				case asm.ArSh:
					res = uint64(uint32(int32(d32) >> (s32 & 31)))
				case asm.Xor:
					res = uint64(d32 ^ s32)
				case asm.Mov:
					res = uint64(s32)
				case asm.Swap:
					switch inst.Constant {
					case 16:
						if op.Endianness() == asm.BE {
							res = uint64(bits.ReverseBytes16(uint16(dst)))
						} else {
							res = uint64(uint16(dst))
						}
					case 32:
						if op.Endianness() == asm.BE {
							res = uint64(bits.ReverseBytes32(uint32(dst)))
						} else {
							res = uint64(uint32(dst))
						}
					case 64:
						if op.Endianness() == asm.BE {
							res = bits.ReverseBytes64(dst)
						} else {
							res = dst
						}
					default:
						return FormatError("bpf vm: unsupported swap width %d", inst.Constant)
					}
				default:
					return FormatError("bpf vm: unsupported ALU32 op %v", alu)
				}
			} else {
				switch alu {
				case asm.Add:
					res = dst + src
				case asm.Sub:
					res = dst - src
				case asm.Mul:
					res = dst * src
				case asm.Div:
					if src != 0 {
						res = dst / src
					}
				case asm.Mod:
					if src != 0 {
						res = dst % src
					}
				case asm.Neg:
					res = uint64(-int64(dst))
				case asm.Or:
					res = dst | src
				case asm.And:
					res = dst & src
				case asm.LSh:
					res = dst << (src & 63)
				case asm.RSh:
					res = dst >> (src & 63)
				case asm.ArSh:
					res = uint64(int64(dst) >> (src & 63))
				case asm.Xor:
					res = dst ^ src
				case asm.Mov:
					res = src
				default:
					return FormatError("bpf vm: unsupported ALU64 op %v", alu)
				}
			}
			state.Regs[inst.Dst] = res
			pc++

		case asm.LdClass:
			if inst.Dst > asm.R9 {
				return FormatError("bpf vm: illegal write to register %s at pc %d", inst.Dst, pc)
			}
			state.Regs[inst.Dst] = uint64(inst.Constant)
			pc++

		case asm.LdXClass:
			if inst.Dst > asm.R9 || inst.Src > asm.R10 {
				return FormatError("bpf vm: illegal load registers at pc %d", pc)
			}
			buf, err := state.resolveAddr(state.Regs[inst.Src], inst.Offset, op.Size().Sizeof())
			if err != nil {
				return err
			}
			state.Regs[inst.Dst] = bpfVMReadLE(buf)
			pc++

		case asm.StClass:
			if inst.Dst > asm.R10 {
				return FormatError("bpf vm: illegal store base register at pc %d", pc)
			}
			buf, err := state.resolveAddr(state.Regs[inst.Dst], inst.Offset, op.Size().Sizeof())
			if err != nil {
				return err
			}
			bpfVMWriteLE(buf, uint64(int64(int32(inst.Constant))))
			pc++

		case asm.StXClass:
			if inst.Dst > asm.R10 || inst.Src > asm.R10 {
				return FormatError("bpf vm: illegal store registers at pc %d", pc)
			}
			sz := op.Size().Sizeof()
			buf, err := state.resolveAddr(state.Regs[inst.Dst], inst.Offset, sz)
			if err != nil {
				return err
			}
			if op.Mode() == asm.AtomicMode {
				old := bpfVMReadLE(buf)
				srcVal := state.Regs[inst.Src]
				if sz == 4 {
					old = uint64(uint32(old))
					srcVal = uint64(uint32(srcVal))
				}
				var next uint64
				switch op.AtomicOp() {
				case asm.AddAtomic:
					next = old + srcVal
				case asm.FetchAdd:
					next = old + srcVal
					state.Regs[inst.Src] = old
				case asm.AndAtomic:
					next = old & srcVal
				case asm.FetchAnd:
					next = old & srcVal
					state.Regs[inst.Src] = old
				case asm.OrAtomic:
					next = old | srcVal
				case asm.FetchOr:
					next = old | srcVal
					state.Regs[inst.Src] = old
				case asm.Xchg:
					next = srcVal
					state.Regs[inst.Src] = old
				case asm.CmpXchg:
					cmp := state.Regs[asm.R0]
					if sz == 4 {
						cmp = uint64(uint32(cmp))
					}
					if old == cmp {
						next = srcVal
					} else {
						next = old
					}
					state.Regs[asm.R0] = old
				default:
					return FormatError("bpf vm: unsupported atomic op %v", op.AtomicOp())
				}
				bpfVMWriteLE(buf, next)
			} else {
				bpfVMWriteLE(buf, state.Regs[inst.Src])
			}
			pc++

		case asm.JumpClass, asm.Jump32Class:
			jump := op.JumpOp()
			if jump == asm.Exit {
				return nil
			}
			if jump == asm.Call {
				return FormatError("bpf vm: cannot interpret external call at pc %d", pc)
			}
			target := pc + 1 + int(inst.Offset)
			if ref := inst.Reference(); ref != "" {
				idx, ok := labels[ref]
				if !ok {
					return FormatError("bpf vm: unresolved jump target %q at pc %d", ref, pc)
				}
				target = idx
			}
			if jump == asm.Ja {
				pc = target
				continue
			}
			dst := state.Regs[inst.Dst]
			var src uint64
			if op.Source() == asm.RegSource {
				src = state.Regs[inst.Src]
			} else {
				src = uint64(int64(int32(inst.Constant)))
			}
			if class == asm.Jump32Class {
				dst = uint64(uint32(dst))
				src = uint64(uint32(src))
			}
			taken := false
			switch jump {
			case asm.JEq:
				taken = dst == src
			case asm.JNE:
				taken = dst != src
			case asm.JGT:
				taken = dst > src
			case asm.JGE:
				taken = dst >= src
			case asm.JLT:
				taken = dst < src
			case asm.JLE:
				taken = dst <= src
			case asm.JSGT:
				if class == asm.Jump32Class {
					taken = int32(dst) > int32(src)
				} else {
					taken = int64(dst) > int64(src)
				}
			case asm.JSGE:
				if class == asm.Jump32Class {
					taken = int32(dst) >= int32(src)
				} else {
					taken = int64(dst) >= int64(src)
				}
			case asm.JSLT:
				if class == asm.Jump32Class {
					taken = int32(dst) < int32(src)
				} else {
					taken = int64(dst) < int64(src)
				}
			case asm.JSLE:
				if class == asm.Jump32Class {
					taken = int32(dst) <= int32(src)
				} else {
					taken = int64(dst) <= int64(src)
				}
			default:
				return FormatError("bpf vm: unsupported jump op %v", jump)
			}
			if taken {
				pc = target
			} else {
				pc++
			}
		default:
			return FormatError("bpf vm: unsupported instruction class %v at pc %d", class, pc)
		}
	}
	return nil
}

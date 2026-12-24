// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package isa defines the eBPF target ISA model, instruction effects,
// pure-Go BPF interpreter, capability requirements, and abstract bytecode
// verifier.
package isa

import (
	"encoding/binary"
	"math/bits"

	"github.com/cilium/ebpf/asm"
	"ruraq.dev/internal/diag"
)

// MaxStackBytes is the Linux BPF stack limit per function frame.
const MaxStackBytes = 512

// Target describes the encoding, call ABIs, and instruction forms the backend
// knows how to emit. It deliberately makes no kernel-version claim.
type Target struct {
	ByteOrder    binary.ByteOrder
	Entry        CallConvention
	Helper       CallConvention
	Subprogram   CallConvention
	Instructions InstructionForms
}

// Profile describes optional eBPF ISA extensions enabled for a target kernel.
// Its zero value corresponds to the conservative Linux 5.15 subset.
type Profile struct {
	HasAtomicBitwise bool // Linux 5.12+: atomic OR/AND/XOR
	HasMOVSX         bool // Linux 6.6+ (ISA v4): sign-extending MOV
	HasBSWAP         bool // Linux 6.6+ (ISA v4): unconditional byte swap
	HasSignedDivMod  bool // Linux 6.6+ (ISA v4): SDIV/SMOD
	HasGOTOL         bool // Linux 6.6+ (ISA v4): 32-bit unconditional jump
}

// ForKernel returns the ISA extension profile supported by Linux major.minor.
func ForKernel(major, minor int) Profile {
	p := Profile{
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

// CallConvention describes the argument, result, and caller-clobbered
// registers for a BPF call boundary.
type CallConvention struct {
	ArgumentRegisters  []asm.Register
	ResultRegister     asm.Register
	ClobberedRegisters []asm.Register
}

// ArgumentRegister returns the register assigned to the zero-based argument index.
func (c CallConvention) ArgumentRegister(index int) (asm.Register, error) {
	if index < 0 || index >= len(c.ArgumentRegisters) {
		return 0, diag.Errorf("argument %d exceeds the convention limit of %d", index+1, len(c.ArgumentRegisters))
	}
	return c.ArgumentRegisters[index], nil
}

// Arguments returns the slice of argument registers for a call with count arguments.
func (c CallConvention) Arguments(count int) ([]asm.Register, error) {
	if count < 0 || count > len(c.ArgumentRegisters) {
		return nil, diag.Errorf("call has %d arguments; convention supports at most %d", count, len(c.ArgumentRegisters))
	}
	return c.ArgumentRegisters[:count], nil
}

// ValidateEffects checks that the clobbered register set accounts for the
// result register and all argument registers.
func (c CallConvention) ValidateEffects() error {
	if !containsRegister(c.ClobberedRegisters, c.ResultRegister) {
		return diag.Errorf("call convention does not account for its result register clobber")
	}
	for _, register := range c.ArgumentRegisters {
		if !containsRegister(c.ClobberedRegisters, register) {
			return diag.Errorf("call convention does not account for argument register %s clobber", register)
		}
	}
	return nil
}

// InstructionForms enumerates the eBPF instruction forms accepted by a Target.
type InstructionForms struct {
	ALUOperations      []asm.ALUOp
	JumpOperations     []asm.JumpOp
	MemorySizes        []asm.Size
	AtomicOperations   []asm.AtomicOp
	HelperFunctions    []asm.BuiltinFunc
	WideImmediateLoads bool
	FunctionReferences bool
	MapPointerLoads    bool
	HelperCalls        bool
	SubprogramCalls    bool
	Exit               bool
}

// Validate reports whether instruction uses a form supported by f.
func (f InstructionForms) Validate(instruction asm.Instruction) error {
	opcode := instruction.OpCode
	class := opcode.Class()
	source := opcode.Source()

	switch class {
	case asm.ALUClass, asm.ALU64Class:
		if !containsALUOp(f.ALUOperations, opcode.ALUOp()) {
			return diag.Errorf("unsupported ALU instruction form %s", opcode)
		}
		if opcode.ALUOp() == asm.Swap {
			if opcode.Endianness() != asm.LE && opcode.Endianness() != asm.BE {
				return diag.Errorf("unsupported endian conversion %s", opcode.Endianness())
			}
			if instruction.Constant != 16 && instruction.Constant != 32 && instruction.Constant != 64 {
				return diag.Errorf("unsupported endian conversion width %d", instruction.Constant)
			}
			return nil
		}
		if !isALUSource(source) {
			return diag.Errorf("unsupported ALU instruction source %s", source)
		}
		return nil
	case asm.JumpClass, asm.Jump32Class:
		jump := opcode.JumpOp()
		switch jump {
		case asm.Call:
			if opcode.Class() != asm.JumpClass {
				return diag.Errorf("call uses unsupported instruction class %s", class)
			}
			if instruction.Reference() != "" {
				if !f.SubprogramCalls {
					return diag.Errorf("subprogram calls are not supported")
				}
			} else {
				if !f.HelperCalls {
					return diag.Errorf("helper calls are not supported")
				}
				if !containsBuiltin(f.HelperFunctions, asm.BuiltinFunc(instruction.Constant)) {
					return diag.Errorf("helper %d is not supported by the current BPF target", instruction.Constant)
				}
			}
			return nil
		case asm.Exit:
			if !f.Exit || class != asm.JumpClass {
				return diag.Errorf("program exit instruction is not supported")
			}
			return nil
		case asm.Ja:
			if class != asm.JumpClass {
				return diag.Errorf("unconditional jump uses unsupported instruction class %s", class)
			}
			return nil
		default:
			if containsJumpOp(f.JumpOperations, jump) && isALUSource(source) {
				return nil
			}
			return diag.Errorf("unsupported branch instruction form %s", opcode)
		}
	case asm.LdClass:
		if opcode.Mode() != asm.ImmMode || opcode.Size() != asm.DWord {
			return diag.Errorf("unsupported immediate load form %s", opcode)
		}
		if instruction.IsLoadFromMap() {
			if !f.MapPointerLoads {
				return diag.Errorf("map pointer loads are not supported")
			}
			return nil
		}
		if f.FunctionReferences && instruction.IsFunctionReference() && instruction.Src == asm.PseudoFunc {
			return nil
		}
		if !f.WideImmediateLoads || !instruction.IsConstantLoad(asm.DWord) {
			return diag.Errorf("wide immediate loads are not supported")
		}
		return nil
	case asm.StXClass:
		if opcode.Mode() == asm.AtomicMode {
			if (opcode.Size() != asm.Word && opcode.Size() != asm.DWord) || !containsAtomicOp(f.AtomicOperations, opcode.AtomicOp()) || !containsSize(f.MemorySizes, opcode.Size()) {
				return diag.Errorf("unsupported atomic instruction form %s", opcode)
			}
			return nil
		}
		if opcode.Mode() != asm.MemMode || !containsSize(f.MemorySizes, opcode.Size()) {
			return diag.Errorf("unsupported memory instruction form %s", opcode)
		}
		return nil
	case asm.LdXClass, asm.StClass:
		if opcode.Mode() != asm.MemMode || !containsSize(f.MemorySizes, opcode.Size()) {
			return diag.Errorf("unsupported memory instruction form %s", opcode)
		}
		return nil
	default:
		return diag.Errorf("unsupported instruction class %s", class)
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

// Current is the default eBPF target implemented by the compiler.
var Current = Target{
	ByteOrder: binary.LittleEndian,
	Entry: CallConvention{
		ArgumentRegisters: []asm.Register{asm.R1},
		ResultRegister:    asm.R0,
	},
	Helper: CallConvention{
		ArgumentRegisters: []asm.Register{asm.R1, asm.R2, asm.R3, asm.R4, asm.R5},
		ResultRegister:    asm.R0,
		ClobberedRegisters: []asm.Register{
			asm.R0, asm.R1, asm.R2, asm.R3, asm.R4, asm.R5,
		},
	},
	Subprogram: CallConvention{
		ArgumentRegisters: []asm.Register{asm.R1, asm.R2, asm.R3, asm.R4, asm.R5},
		ResultRegister:    asm.R0,
		ClobberedRegisters: []asm.Register{
			asm.R0, asm.R1, asm.R2, asm.R3, asm.R4, asm.R5,
		},
	},
	Instructions: InstructionForms{
		ALUOperations: []asm.ALUOp{
			asm.Add, asm.Sub, asm.Mul, asm.Div, asm.Mod, asm.Neg, asm.Or, asm.And,
			asm.LSh, asm.RSh, asm.ArSh, asm.Xor, asm.Mov, asm.Swap,
		},
		JumpOperations: []asm.JumpOp{
			asm.JEq, asm.JNE, asm.JLT, asm.JLE, asm.JGT, asm.JGE,
			asm.JSLT, asm.JSLE, asm.JSGT, asm.JSGE,
		},
		MemorySizes: []asm.Size{asm.Byte, asm.Half, asm.Word, asm.DWord},
		AtomicOperations: []asm.AtomicOp{
			asm.CmpXchg, asm.AddAtomic, asm.FetchAdd,
			asm.AndAtomic, asm.FetchAnd, asm.OrAtomic, asm.FetchOr, asm.Xchg,
		},
		HelperFunctions: []asm.BuiltinFunc{
			asm.FnTracePrintk,
			asm.FnGetCurrentPidTgid,
			asm.FnKtimeGetNs,
			asm.FnGetSmpProcessorId,
			asm.FnGetCurrentUidGid,
			asm.FnGetCurrentComm,
			asm.FnGetPrandomU32,
			asm.FnProbeReadKernel,
			asm.FnProbeReadUser,
			asm.FnGetStackid,
			asm.FnGetCurrentTaskBtf,
			asm.FnTaskPtRegs,
			asm.FnTaskStorageGet,
			asm.FnTaskStorageDelete,
			asm.FnMapLookupElem,
			asm.FnMapUpdateElem,
			asm.FnMapDeleteElem,
			asm.FnMapPushElem,
			asm.FnMapPopElem,
			asm.FnMapPeekElem,
			asm.FnSpinLock,
			asm.FnSpinUnlock,
			asm.FnTimerInit,
			asm.FnTimerSetCallback,
			asm.FnTimerStart,
			asm.FnRingbufOutput,
			asm.FnRingbufReserve,
			asm.FnRingbufSubmit,
			asm.FnRingbufDiscard,
			asm.FnPerfEventOutput,
			asm.FnTailCall,
			asm.FnRedirect,
			asm.FnGetStack,
			asm.FnRedirectMap,
			asm.FnSkRedirectMap,
			asm.FnSkRedirectHash,
			asm.FnMsgRedirectMap,
			asm.FnMsgRedirectHash,
			asm.FnXdpAdjustHead,
			asm.FnXdpGetBuffLen,
			asm.FnXdpAdjustTail,
			asm.FnKptrXchg,
			asm.FnDynptrRead,
			asm.FnSkbLoadBytes,
		},
		WideImmediateLoads: true,
		FunctionReferences: true,
		MapPointerLoads:    true,
		HelperCalls:        true,
		SubprogramCalls:    true,
		Exit:               true,
	},
}

// InsnEffect is the single declarative specification of a BPF instruction's
// register, memory, and control-flow effects (K2 §7). Validation, CFG liveness,
// verifier attribute propagation, bytecode optimization, EPSO slicing, and the
// pure-Go BPF interpreter all derive from this table.
type InsnEffect struct {
	ReadsDst            bool
	ReadsSrc            bool
	WritesDst           bool
	WritesSrc           bool
	WritesR0            bool
	ReadsR0             bool
	MemSize             uint8
	Is32Bit             bool
	IsMemoryLoad        bool
	IsMemoryStore       bool
	IsAtomic            bool
	IsBranch            bool
	IsJump              bool
	IsCall              bool
	IsExit              bool
	ClobbersCallerSaved bool
}

// Effect returns the register, memory, and control-flow effects of inst.
func (f InstructionForms) Effect(inst asm.Instruction) InsnEffect {
	op := inst.OpCode
	class := op.Class()
	source := op.Source()

	switch class {
	case asm.ALUClass, asm.ALU64Class:
		alu := op.ALUOp()
		eff := InsnEffect{
			WritesDst: true,
			Is32Bit:   class == asm.ALUClass,
		}
		if alu != asm.Mov {
			eff.ReadsDst = true
		}
		if alu != asm.Neg && alu != asm.Swap && source == asm.RegSource {
			eff.ReadsSrc = true
		}
		return eff
	case asm.LdClass:
		return InsnEffect{WritesDst: true}
	case asm.LdXClass:
		return InsnEffect{
			ReadsSrc:     true,
			WritesDst:    true,
			IsMemoryLoad: true,
			MemSize:      uint8(op.Size().Sizeof()),
		}
	case asm.StClass:
		return InsnEffect{
			ReadsDst:      true,
			IsMemoryStore: true,
			MemSize:       uint8(op.Size().Sizeof()),
		}
	case asm.StXClass:
		eff := InsnEffect{
			ReadsDst:      true,
			ReadsSrc:      true,
			IsMemoryStore: true,
			MemSize:       uint8(op.Size().Sizeof()),
		}
		if op.Mode() == asm.AtomicMode {
			eff.IsAtomic = true
			eff.IsMemoryLoad = true
			atomicOp := op.AtomicOp()
			switch atomicOp {
			case asm.FetchAdd, asm.FetchAnd, asm.FetchOr, asm.Xchg:
				eff.WritesSrc = true
			case asm.CmpXchg:
				eff.ReadsR0 = true
				eff.WritesR0 = true
			}
		}
		return eff
	case asm.JumpClass, asm.Jump32Class:
		jump := op.JumpOp()
		switch jump {
		case asm.Exit:
			return InsnEffect{IsExit: true, ReadsR0: true}
		case asm.Call:
			return InsnEffect{
				IsCall:              true,
				WritesR0:            true,
				ClobbersCallerSaved: true,
			}
		case asm.Ja:
			return InsnEffect{IsJump: true}
		default:
			return InsnEffect{
				IsBranch: true,
				Is32Bit:  class == asm.Jump32Class,
				ReadsDst: true,
				ReadsSrc: source == asm.RegSource,
			}
		}
	default:
		return InsnEffect{}
	}
}

// RegMaskBit returns the bitmask position for a BPF register R0..R10.
func RegMaskBit(r asm.Register) uint16 {
	if r <= asm.R10 {
		return uint16(1) << uint(r)
	}
	return 0
}

// InsnReadMask returns the bitmask of registers read by inst.
func InsnReadMask(inst asm.Instruction) uint16 {
	eff := Current.Instructions.Effect(inst)
	var mask uint16
	if eff.ReadsDst {
		mask |= RegMaskBit(inst.Dst)
	}
	if eff.ReadsSrc {
		mask |= RegMaskBit(inst.Src)
	}
	if eff.ReadsR0 {
		mask |= RegMaskBit(asm.R0)
	}
	if eff.IsCall {
		// Calls may consume R1..R5.
		mask |= RegMaskBit(asm.R1) | RegMaskBit(asm.R2) | RegMaskBit(asm.R3) | RegMaskBit(asm.R4) | RegMaskBit(asm.R5)
	}
	return mask
}

// InsnWriteMask returns the bitmask of registers written (or clobbered) by inst.
func InsnWriteMask(inst asm.Instruction) uint16 {
	eff := Current.Instructions.Effect(inst)
	var mask uint16
	if eff.WritesDst {
		mask |= RegMaskBit(inst.Dst)
	}
	if eff.WritesSrc {
		mask |= RegMaskBit(inst.Src)
	}
	if eff.WritesR0 {
		mask |= RegMaskBit(asm.R0)
	}
	if eff.ClobbersCallerSaved {
		mask |= RegMaskBit(asm.R0) | RegMaskBit(asm.R1) | RegMaskBit(asm.R2) | RegMaskBit(asm.R3) | RegMaskBit(asm.R4) | RegMaskBit(asm.R5)
	}
	return mask
}

// VMMemBase is the base address of the optional flat memory region in VMState.
const VMMemBase uint64 = 0x100000

// VMState holds the machine state for the pure-Go BPF interpreter derived
// from Current.Instructions. Stack lives at [0, MaxStackBytes] with R10 =
// MaxStackBytes; optional Mem lives at [VMMemBase, VMMemBase+len(Mem)).
type VMState struct {
	Regs  [11]uint64
	Stack [MaxStackBytes]byte
	Mem   []byte
	Steps int
}

// ResolveAddr maps a (base, off, size) memory access into s.Stack or s.Mem.
func (s *VMState) ResolveAddr(base uint64, off int16, size int) ([]byte, error) {
	addr := int64(base) + int64(off)
	if addr >= 0 && addr+int64(size) <= MaxStackBytes {
		return s.Stack[addr : addr+int64(size)], nil
	}
	if len(s.Mem) > 0 && addr >= int64(VMMemBase) && addr+int64(size) <= int64(VMMemBase)+int64(len(s.Mem)) {
		rel := addr - int64(VMMemBase)
		return s.Mem[rel : rel+int64(size)], nil
	}
	return nil, diag.Errorf("bpf vm: out-of-bounds memory access at %#x (size %d)", uint64(addr), size)
}

// ReadLE decodes a 1-, 2-, 4-, or 8-byte little-endian unsigned integer from buf.
func ReadLE(buf []byte) uint64 {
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

// WriteLE encodes v as a 1-, 2-, 4-, or 8-byte little-endian integer into buf.
func WriteLE(buf []byte, v uint64) {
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

// Interpret executes a sequence of BPF instructions in pure Go against
// state, bounded by maxSteps. It is used to test bytecode rewrites and EPSO
// rules without kernel round-trips.
func Interpret(insns asm.Instructions, state *VMState, maxSteps int) error {
	if state == nil {
		return diag.Errorf("bpf vm: nil state")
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
			return diag.Errorf("bpf vm: exceeded step limit %d", maxSteps)
		}
		state.Steps++
		inst := insns[pc]
		op := inst.OpCode
		class := op.Class()

		switch class {
		case asm.ALUClass, asm.ALU64Class:
			if inst.Dst > asm.R9 {
				return diag.Errorf("bpf vm: illegal write to register %s at pc %d", inst.Dst, pc)
			}
			is32 := class == asm.ALUClass
			alu := op.ALUOp()
			dst := state.Regs[inst.Dst]
			var src uint64
			if op.Source() == asm.RegSource {
				if inst.Src > asm.R10 {
					return diag.Errorf("bpf vm: illegal source register %s at pc %d", inst.Src, pc)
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
						return diag.Errorf("bpf vm: unsupported swap width %d", inst.Constant)
					}
				default:
					return diag.Errorf("bpf vm: unsupported ALU32 op %v", alu)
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
					return diag.Errorf("bpf vm: unsupported ALU64 op %v", alu)
				}
			}
			state.Regs[inst.Dst] = res
			pc++

		case asm.LdClass:
			if inst.Dst > asm.R9 {
				return diag.Errorf("bpf vm: illegal write to register %s at pc %d", inst.Dst, pc)
			}
			state.Regs[inst.Dst] = uint64(inst.Constant)
			pc++

		case asm.LdXClass:
			if inst.Dst > asm.R9 || inst.Src > asm.R10 {
				return diag.Errorf("bpf vm: illegal load registers at pc %d", pc)
			}
			buf, err := state.ResolveAddr(state.Regs[inst.Src], inst.Offset, op.Size().Sizeof())
			if err != nil {
				return err
			}
			state.Regs[inst.Dst] = ReadLE(buf)
			pc++

		case asm.StClass:
			if inst.Dst > asm.R10 {
				return diag.Errorf("bpf vm: illegal store base register at pc %d", pc)
			}
			buf, err := state.ResolveAddr(state.Regs[inst.Dst], inst.Offset, op.Size().Sizeof())
			if err != nil {
				return err
			}
			WriteLE(buf, uint64(int64(int32(inst.Constant))))
			pc++

		case asm.StXClass:
			if inst.Dst > asm.R10 || inst.Src > asm.R10 {
				return diag.Errorf("bpf vm: illegal store registers at pc %d", pc)
			}
			sz := op.Size().Sizeof()
			buf, err := state.ResolveAddr(state.Regs[inst.Dst], inst.Offset, sz)
			if err != nil {
				return err
			}
			if op.Mode() == asm.AtomicMode {
				old := ReadLE(buf)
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
					return diag.Errorf("bpf vm: unsupported atomic op %v", op.AtomicOp())
				}
				WriteLE(buf, next)
			} else {
				WriteLE(buf, state.Regs[inst.Src])
			}
			pc++

		case asm.JumpClass, asm.Jump32Class:
			jump := op.JumpOp()
			if jump == asm.Exit {
				return nil
			}
			if jump == asm.Call {
				return diag.Errorf("bpf vm: cannot interpret external call at pc %d", pc)
			}
			target := pc + 1 + int(inst.Offset)
			if ref := inst.Reference(); ref != "" {
				idx, ok := labels[ref]
				if !ok {
					return diag.Errorf("bpf vm: unresolved jump target %q at pc %d", ref, pc)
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
				return diag.Errorf("bpf vm: unsupported jump op %v", jump)
			}
			if taken {
				pc = target
			} else {
				pc++
			}
		default:
			return diag.Errorf("bpf vm: unsupported instruction class %v at pc %d", class, pc)
		}
	}
	return nil
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package isa

import (
	"math"
	"math/bits"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"ruraq.dev/internal/diag"
)

// VerifierPointerClass records the BPF verifier class associated with a
// pointer proof. Scalar values never acquire pointer provenance through integer
// conversions.
type VerifierPointerClass uint8

const (
	VerifierScalar VerifierPointerClass = iota
	VerifierStackPointer
	VerifierMapValuePointer
	VerifierContextPointer
	VerifierUnknownPointer
	VerifierPacketPointer
	VerifierPacketEndPointer
	VerifierBTFPointer
	VerifierArenaPointer
)

// StackByteState tracks initialization and provenance of a single BPF stack byte.
type StackByteState uint8

const (
	StackByteUninit StackByteState = iota
	StackByteZero
	StackByteScalar
	StackBytePtr
)

// KnownBits encodes bit-level knowledge (tnum duality) for a 64-bit scalar.
// Invariant: KnownZero & KnownOne == 0. The zero value means all bits unknown.
type KnownBits struct {
	KnownZero uint64
	KnownOne  uint64
}

// KnownBitsConst returns exact KnownBits for the constant value v.
func KnownBitsConst(v uint64) KnownBits {
	return KnownBits{KnownZero: ^v, KnownOne: v}
}

// IsUpper32Zero reports whether bits 32..63 are proven zero.
func (k KnownBits) IsUpper32Zero() bool {
	return (k.KnownZero >> 32) == 0xffffffff
}

// Join returns the meet of k and other.
func (k KnownBits) Join(other KnownBits) KnownBits {
	return KnownBits{
		KnownZero: k.KnownZero & other.KnownZero,
		KnownOne:  k.KnownOne & other.KnownOne,
	}
}

// ZeroExtend zeroes all bits at or above width.
func (k KnownBits) ZeroExtend(width uint) KnownBits {
	if width >= 64 {
		return k
	}
	highMask := ^uint64(0) << width
	return KnownBits{
		KnownZero: (k.KnownZero &^ highMask) | highMask,
		KnownOne:  k.KnownOne &^ highMask,
	}
}

// And returns the abstract bitwise AND of k and other.
func (k KnownBits) And(other KnownBits) KnownBits {
	return KnownBits{
		KnownZero: k.KnownZero | other.KnownZero,
		KnownOne:  k.KnownOne & other.KnownOne,
	}
}

// Or returns the abstract bitwise OR of k and other.
func (k KnownBits) Or(other KnownBits) KnownBits {
	return KnownBits{
		KnownZero: k.KnownZero & other.KnownZero,
		KnownOne:  k.KnownOne | other.KnownOne,
	}
}

// Xor returns the abstract bitwise XOR of k and other.
func (k KnownBits) Xor(other KnownBits) KnownBits {
	return KnownBits{
		KnownZero: (k.KnownZero & other.KnownZero) | (k.KnownOne & other.KnownOne),
		KnownOne:  (k.KnownZero & other.KnownOne) | (k.KnownOne & other.KnownZero),
	}
}

// LSh returns the abstract left shift of k by shift bits.
func (k KnownBits) LSh(shift uint) KnownBits {
	if shift >= 64 {
		return KnownBitsConst(0)
	}
	lowZeros := (uint64(1) << shift) - 1
	return KnownBits{
		KnownZero: (k.KnownZero << shift) | lowZeros,
		KnownOne:  k.KnownOne << shift,
	}
}

// RSh returns the abstract logical right shift of k by shift bits.
func (k KnownBits) RSh(shift uint) KnownBits {
	if shift >= 64 {
		return KnownBitsConst(0)
	}
	highZeros := ^uint64(0) << (64 - shift)
	return KnownBits{
		KnownZero: (k.KnownZero >> shift) | highZeros,
		KnownOne:  k.KnownOne >> shift,
	}
}

// StackLiveMask represents byte-level liveness of the 512-byte BPF stack frame
// with zero heap allocation. The zero value means no stack byte is live.
type StackLiveMask [MaxStackBytes / 64]uint64

func stackByteIndex(off int16) (int, bool) {
	idx := int(MaxStackBytes) + int(off)
	if idx < 0 || idx >= MaxStackBytes {
		return 0, false
	}
	return idx, true
}

// SetRange marks [off, off+size) as live.
func (m *StackLiveMask) SetRange(off int16, size int) {
	start, ok := stackByteIndex(off)
	if !ok || size <= 0 {
		return
	}
	end := min(start+size, MaxStackBytes)
	for i := start; i < end; i++ {
		m[i/64] |= 1 << uint(i%64)
	}
}

// ClearRange marks [off, off+size) as dead.
func (m *StackLiveMask) ClearRange(off int16, size int) {
	start, ok := stackByteIndex(off)
	if !ok || size <= 0 {
		return
	}
	end := min(start+size, MaxStackBytes)
	for i := start; i < end; i++ {
		m[i/64] &^= 1 << uint(i%64)
	}
}

// AnyInRange reports whether any byte in [off, off+size) is live.
func (m *StackLiveMask) AnyInRange(off int16, size int) bool {
	start, ok := stackByteIndex(off)
	if !ok || size <= 0 {
		return true
	}
	end := min(start+size, MaxStackBytes)
	for i := start; i < end; i++ {
		if m[i/64]&(1<<uint(i%64)) != 0 {
			return true
		}
	}
	return false
}

// OrWith unions other into m and reports whether m changed.
func (m *StackLiveMask) OrWith(other StackLiveMask) bool {
	var changed bool
	for i := range m {
		next := m[i] | other[i]
		if next != m[i] {
			m[i] = next
			changed = true
		}
	}
	return changed
}

// SetAll marks every stack byte as live.
func (m *StackLiveMask) SetAll() {
	for i := range m {
		m[i] = ^uint64(0)
	}
}

// FiniteValueSet stores up to 4 possible constant values for a scalar register
// at a CFG point (K2 §C.2). Zero value (Count == 0) or Overflow means unknown.
type FiniteValueSet struct {
	Vals     [4]uint64
	Count    uint8
	Overflow bool
}

// FiniteValueSetConst returns a singleton FiniteValueSet containing v.
func FiniteValueSetConst(v uint64) FiniteValueSet {
	return FiniteValueSet{Vals: [4]uint64{v}, Count: 1}
}

// Join merges two FiniteValueSets, overflowing if more than 4 distinct values exist.
func (s FiniteValueSet) Join(other FiniteValueSet) FiniteValueSet {
	if s.Overflow || other.Overflow || s.Count == 0 || other.Count == 0 {
		return FiniteValueSet{Overflow: true}
	}
	out := s
	for i := uint8(0); i < other.Count; i++ {
		v := other.Vals[i]
		found := false
		for j := uint8(0); j < out.Count; j++ {
			if out.Vals[j] == v {
				found = true
				break
			}
		}
		if found {
			continue
		}
		if int(out.Count) == len(out.Vals) {
			return FiniteValueSet{Overflow: true}
		}
		out.Vals[out.Count] = v
		out.Count++
	}
	return out
}

// RegAttr carries verifier-level provenance, alignment, known-bits,
// finite value set, and scalar range metadata for a single BPF register at a
// program point. Zero value denotes an uninitialized register.
type RegAttr struct {
	Initialized bool
	Class       VerifierPointerClass
	MapID       uint32
	OffsetKnown bool
	Offset      int32
	Align       uint8
	ConstKnown  bool
	ConstVal    uint64
	VSet        FiniteValueSet
	Bits        KnownBits
	MinU, MaxU  uint64
	MinS, MaxS  int64
}

// ScalarRegAttr returns an initialized unknown scalar register attribute.
func ScalarRegAttr() RegAttr {
	return RegAttr{
		Initialized: true,
		Class:       VerifierScalar,
		VSet:        FiniteValueSet{Overflow: true},
		MinU:        0,
		MaxU:        ^uint64(0),
		MinS:        -1 << 63,
		MaxS:        1<<63 - 1,
	}
}

// ConstScalarRegAttr returns an initialized constant scalar register attribute.
func ConstScalarRegAttr(v uint64) RegAttr {
	return RegAttr{
		Initialized: true,
		Class:       VerifierScalar,
		ConstKnown:  true,
		ConstVal:    v,
		VSet:        FiniteValueSetConst(v),
		Bits:        KnownBitsConst(v),
		MinU:        v,
		MaxU:        v,
		MinS:        int64(v),
		MaxS:        int64(v),
	}
}

// PointerRegAttr returns an initialized pointer register attribute.
func PointerRegAttr(class VerifierPointerClass, offset int32, offsetKnown bool, align uint8) RegAttr {
	if align == 0 {
		align = 1
	}
	return RegAttr{
		Initialized: true,
		Class:       class,
		OffsetKnown: offsetKnown,
		Offset:      offset,
		Align:       align,
	}
}

// IsPointer reports whether a holds a known pointer class.
func (a RegAttr) IsPointer() bool {
	if !a.Initialized {
		return false
	}
	switch a.Class {
	case VerifierStackPointer, VerifierMapValuePointer, VerifierContextPointer,
		VerifierPacketPointer, VerifierPacketEndPointer, VerifierBTFPointer, VerifierArenaPointer:
		return true
	default:
		return false
	}
}

// JoinRegAttr joins two register attributes at a CFG merge point.
func JoinRegAttr(a, b RegAttr) RegAttr {
	if !a.Initialized {
		return b
	}
	if !b.Initialized {
		return a
	}
	if a == b {
		return a
	}
	if a.Class != b.Class {
		return RegAttr{
			Initialized: true,
			Class:       VerifierUnknownPointer,
			Align:       1,
		}
	}
	if a.Class == VerifierScalar {
		out := RegAttr{
			Initialized: true,
			Class:       VerifierScalar,
			VSet:        a.VSet.Join(b.VSet),
			Bits:        a.Bits.Join(b.Bits),
			MinU:        min(a.MinU, b.MinU),
			MaxU:        max(a.MaxU, b.MaxU),
			MinS:        min(a.MinS, b.MinS),
			MaxS:        max(a.MaxS, b.MaxS),
		}
		if a.ConstKnown && b.ConstKnown && a.ConstVal == b.ConstVal {
			out.ConstKnown = true
			out.ConstVal = a.ConstVal
		}
		return out
	}
	out := RegAttr{
		Initialized: true,
		Class:       a.Class,
		Align:       uint8(gcd(int(a.Align), int(b.Align))),
	}
	if out.Align == 0 {
		out.Align = 1
	}
	if a.MapID == b.MapID {
		out.MapID = a.MapID
	}
	if a.OffsetKnown && b.OffsetKnown && a.Offset == b.Offset {
		out.OffsetKnown = true
		out.Offset = a.Offset
	}
	return out
}

// InsnAttr transports per-instruction verifier attributes (register provenance,
// stack byte initialization, live-out register bitmask, and packet bounds)
// across lowering, verification, bytecode optimization, and superoptimization.
type InsnAttr struct {
	Regs                 [11]RegAttr
	Stack                [MaxStackBytes]StackByteState
	LiveOutRegs          uint16
	NeedHigh32           uint16
	LiveOutStack         StackLiveMask
	PacketValidatedBytes int32
}

// VerifyEmitted runs abstract verification over an entry program instruction stream.
func VerifyEmitted(insns asm.Instructions, frameUsed int16) error {
	_, err := AnalyzeAndVerify(insns, frameUsed, true)
	return err
}

// InitialVerifyRegs returns the initial register attributes for an entry
// program or subprogram using the default XDP contract.
func InitialVerifyRegs(entry bool) [11]RegAttr {
	return InitialVerifyRegsForContract(entry, ebpf.XDP)
}

// InitialVerifyRegsForContract returns the initial register attributes for an
// entry program or subprogram under the given BPF program type.
func InitialVerifyRegsForContract(entry bool, kind ebpf.ProgramType) [11]RegAttr {
	var regs [11]RegAttr
	regs[asm.R10] = PointerRegAttr(VerifierStackPointer, 0, true, 8)
	if entry && kind != ebpf.Extension {
		regs[asm.R1] = PointerRegAttr(VerifierContextPointer, 0, true, 8)
	} else {
		// Subprograms and freplace extensions receive caller-provided arguments
		// in R1..R5; subprograms also preserve callee-saved R6..R9.
		for r := asm.R1; r <= asm.R9; r++ {
			regs[r] = RegAttr{Initialized: true, Class: VerifierUnknownPointer, Align: 1}
		}
	}
	return regs
}

// AnalyzeAndVerify runs a K2 §6 declarative fixed-point verifier and backward
// register/stack liveness pass over insns, producing per-instruction attributes.
func AnalyzeAndVerify(insns asm.Instructions, frameUsed int16, entry bool) ([]InsnAttr, error) {
	return AnalyzeAndVerifyWithInit(insns, frameUsed, InitialVerifyRegs(entry))
}

// AnalyzeAndVerifyWithInit runs AnalyzeAndVerify starting from initRegs at PC 0.
func AnalyzeAndVerifyWithInit(insns asm.Instructions, frameUsed int16, initRegs [11]RegAttr) ([]InsnAttr, error) {
	if frameUsed > MaxStackBytes {
		return nil, diag.Errorf("pre-emit: stack frame %d exceeds %d bytes", frameUsed, MaxStackBytes)
	}
	n := len(insns)
	if n == 0 {
		return nil, nil
	}

	symbols := make(map[string]int, n/4+1)
	for i, inst := range insns {
		if sym := inst.Symbol(); sym != "" {
			symbols[sym] = i
		}
	}

	// Build CFG successors and validate jump targets.
	succs := make([][2]int, n)
	succCount := make([]uint8, n)
	for i, inst := range insns {
		eff := Current.Instructions.Effect(inst)
		if eff.IsExit {
			continue
		}
		if eff.IsJump || eff.IsBranch {
			target := i + 1 + int(inst.Offset)
			if ref := inst.Reference(); ref != "" {
				idx, ok := symbols[ref]
				if !ok {
					return nil, diag.Errorf("pre-emit: insn %d jumps to undefined label %q", i, ref)
				}
				target = idx
			}
			if target < 0 || target >= n {
				return nil, diag.Errorf("pre-emit: insn %d jumps out of range to %d", i, target)
			}
			succs[i][succCount[i]] = target
			succCount[i]++
			if eff.IsBranch && i+1 < n {
				succs[i][succCount[i]] = i + 1
				succCount[i]++
			}
			continue
		}
		if i+1 < n {
			succs[i][0] = i + 1
			succCount[i] = 1
		}
	}

	// Phase 1 (check_cfg): syntactic reachability from PC 0.
	cfgReachable := make([]bool, n)
	cfgQueue := make([]int, 0, n)
	cfgReachable[0] = true
	cfgQueue = append(cfgQueue, 0)
	for len(cfgQueue) > 0 {
		pc := cfgQueue[0]
		cfgQueue = cfgQueue[1:]
		for s := uint8(0); s < succCount[pc]; s++ {
			target := succs[pc][s]
			if !cfgReachable[target] {
				cfgReachable[target] = true
				cfgQueue = append(cfgQueue, target)
			}
		}
	}
	for i := range n {
		if !cfgReachable[i] {
			return nil, diag.Errorf("pre-emit: unreachable insn %d (%v)", i, insns[i])
		}
	}

	// Phase 2 (do_check): forward fixed-point abstract interpretation (K2 §6).
	attrs := make([]InsnAttr, n)
	visited := make([]bool, n)
	visitCount := make([]uint8, n)
	inQueue := make([]bool, n)
	queue := make([]int, 0, n)

	attrs[0].Regs = initRegs
	visited[0] = true
	inQueue[0] = true
	queue = append(queue, 0)

	for len(queue) > 0 {
		pc := queue[0]
		queue = queue[1:]
		inQueue[pc] = false

		state := attrs[pc]
		inst := insns[pc]
		nextState, err := stepVerifyInsn(pc, inst, state)
		if err != nil {
			return nil, err
		}

		// When a conditional branch has statically constant operands (e.g. a
		// zero-initialized defer guard), propagate only along the feasible edge.
		eff := Current.Instructions.Effect(inst)
		branchKnown, branchTaken := false, false
		if eff.IsBranch && succCount[pc] == 2 {
			branchKnown, branchTaken = EvalConstBranch(inst, state)
		}

		for s := uint8(0); s < succCount[pc]; s++ {
			if branchKnown {
				if branchTaken && s != 0 {
					continue
				}
				if !branchTaken && s == 0 {
					continue
				}
			}
			target := succs[pc][s]
			edgeValidated := nextState.PacketValidatedBytes
			if eff.IsBranch && succCount[pc] == 2 {
				edgeValidated = narrowPacketBounds(inst, state, s == 0)
			}
			if !visited[target] {
				attrs[target].Regs = nextState.Regs
				attrs[target].Stack = nextState.Stack
				attrs[target].PacketValidatedBytes = edgeValidated
				visited[target] = true
				visitCount[target] = 1
				if !inQueue[target] {
					inQueue[target] = true
					queue = append(queue, target)
				}
				continue
			}
			changed := false
			widen := visitCount[target] >= 3
			for r := range 11 {
				joined := JoinRegAttr(attrs[target].Regs[r], nextState.Regs[r])
				if widen && joined.Initialized && joined.Class == VerifierScalar && joined != attrs[target].Regs[r] {
					joined = ScalarRegAttr()
				}
				if joined != attrs[target].Regs[r] {
					attrs[target].Regs[r] = joined
					changed = true
				}
			}
			for b := range MaxStackBytes {
				joined := joinStackByte(attrs[target].Stack[b], nextState.Stack[b])
				if joined != attrs[target].Stack[b] {
					attrs[target].Stack[b] = joined
					changed = true
				}
			}
			if edgeValidated < attrs[target].PacketValidatedBytes {
				attrs[target].PacketValidatedBytes = edgeValidated
				changed = true
			}
			if changed {
				if visitCount[target] < 255 {
					visitCount[target]++
				}
				if !inQueue[target] {
					inQueue[target] = true
					queue = append(queue, target)
				}
			}
		}
	}

	// Post-convergence stack initialization check over feasible CFG states.
	for pc, inst := range insns {
		if !visited[pc] {
			continue
		}
		eff := Current.Instructions.Effect(inst)
		if inst.OpCode.Class() == asm.LdXClass {
			srcAttr := attrs[pc].Regs[inst.Src]
			if srcAttr.Class == VerifierStackPointer && srcAttr.OffsetKnown {
				sz := int(eff.MemSize)
				off := srcAttr.Offset + int32(inst.Offset)
				base := MaxStackBytes + int(off)
				for i := 0; i < sz; i++ {
					if attrs[pc].Stack[base+i] == StackByteUninit {
						return nil, diag.Errorf("pre-emit: insn %d (%v) reads uninitialized stack byte at offset %d", pc, inst, int(off)+i)
					}
				}
			}
		}
	}

	// Backward register liveness to populate LiveOutRegs on every instruction.
	// Subprograms must preserve callee-saved R6..R9 across Exit.
	subprogramExitMask := uint16(0)
	if initRegs[asm.R6].Initialized {
		subprogramExitMask = RegMaskBit(asm.R6) | RegMaskBit(asm.R7) | RegMaskBit(asm.R8) | RegMaskBit(asm.R9)
	}
	liveIn := make([]uint16, n)
	liveOut := make([]uint16, n)
	for changed := true; changed; {
		changed = false
		for i := n - 1; i >= 0; i-- {
			var out uint16
			for s := uint8(0); s < succCount[i]; s++ {
				out |= liveIn[succs[i][s]]
			}
			rm := InsnReadMask(insns[i])
			if subprogramExitMask != 0 && Current.Instructions.Effect(insns[i]).IsExit {
				rm |= subprogramExitMask
			}
			in := rm | (out &^ InsnWriteMask(insns[i]))
			if out != liveOut[i] || in != liveIn[i] {
				liveOut[i] = out
				liveIn[i] = in
				changed = true
			}
		}
	}
	for i := range n {
		attrs[i].LiveOutRegs = liveOut[i]
	}

	// Backward 32-bit demand analysis (NeedHigh32): bit r is set if any
	// downstream consumer may observe bits 32..63 of register r.
	needHighIn := make([]uint16, n)
	needHighOut := make([]uint16, n)
	for changed := true; changed; {
		changed = false
		for i := n - 1; i >= 0; i-- {
			var out uint16
			for s := uint8(0); s < succCount[i]; s++ {
				out |= needHighIn[succs[i][s]]
			}
			inst := insns[i]
			op := inst.OpCode
			class := op.Class()
			eff := Current.Instructions.Effect(inst)
			var readsHigh uint16
			switch class {
			case asm.ALUClass:
				// ALU32 only consumes low 32 bits of its operands.
			case asm.Jump32Class:
				// Jump32 only compares low 32 bits.
			case asm.StXClass:
				readsHigh |= RegMaskBit(inst.Dst)
				if op.Size() == asm.DWord || eff.IsAtomic {
					readsHigh |= RegMaskBit(inst.Src)
				}
			default:
				readsHigh = InsnReadMask(inst)
			}
			if subprogramExitMask != 0 && eff.IsExit {
				readsHigh |= subprogramExitMask
			}
			in := readsHigh | (out &^ InsnWriteMask(inst))
			if out != needHighOut[i] || in != needHighIn[i] {
				needHighOut[i] = out
				needHighIn[i] = in
				changed = true
			}
		}
	}
	for i := range n {
		attrs[i].NeedHigh32 = needHighOut[i]
	}

	// Backward byte-level stack liveness (StackLiveMask) over the CFG.
	stackLiveIn := make([]StackLiveMask, n)
	stackLiveOut := make([]StackLiveMask, n)
	for changed := true; changed; {
		changed = false
		for i := n - 1; i >= 0; i-- {
			var out StackLiveMask
			for s := uint8(0); s < succCount[i]; s++ {
				out.OrWith(stackLiveIn[succs[i][s]])
			}
			in := out
			inst := insns[i]
			eff := Current.Instructions.Effect(inst)
			switch {
			case eff.IsExit:
				in = StackLiveMask{}
			case eff.IsCall:
				if !visited[i] {
					in.SetAll()
				} else if inst.IsBuiltinCall() {
					kind := ClassifyHelperEffect(asm.BuiltinFunc(inst.Constant))
					if kind != HelperPure {
						for r := asm.R1; r <= asm.R5; r++ {
							arg := attrs[i].Regs[r]
							if arg.Initialized && (arg.Class == VerifierStackPointer || arg.Class == VerifierUnknownPointer) {
								in.SetAll()
								break
							}
						}
					}
				} else {
					for r := asm.R1; r <= asm.R5; r++ {
						arg := attrs[i].Regs[r]
						if arg.Initialized && (arg.Class == VerifierStackPointer || arg.Class == VerifierUnknownPointer) {
							in.SetAll()
							break
						}
					}
				}
			case eff.IsMemoryStore && !eff.IsAtomic:
				dstAttr := attrs[i].Regs[inst.Dst]
				if inst.Dst == asm.R10 {
					in.ClearRange(inst.Offset, int(eff.MemSize))
				} else if dstAttr.Class == VerifierStackPointer && dstAttr.OffsetKnown {
					off := dstAttr.Offset + int32(inst.Offset)
					if off >= -MaxStackBytes && off < 0 {
						in.ClearRange(int16(off), int(eff.MemSize))
					}
				}
			case eff.IsMemoryLoad:
				srcReg := inst.Src
				if eff.IsAtomic {
					srcReg = inst.Dst
				}
				srcAttr := attrs[i].Regs[srcReg]
				if srcReg == asm.R10 {
					in.SetRange(inst.Offset, int(eff.MemSize))
				} else if srcAttr.Class == VerifierStackPointer {
					if srcAttr.OffsetKnown {
						off := srcAttr.Offset + int32(inst.Offset)
						if off >= -MaxStackBytes && off < 0 {
							in.SetRange(int16(off), int(eff.MemSize))
						} else {
							in.SetAll()
						}
					} else {
						in.SetAll()
					}
				} else if srcAttr.Class == VerifierUnknownPointer {
					in.SetAll()
				}
			}
			if out != stackLiveOut[i] || in != stackLiveIn[i] {
				stackLiveOut[i] = out
				stackLiveIn[i] = in
				changed = true
			}
		}
	}
	for i := range n {
		attrs[i].LiveOutStack = stackLiveOut[i]
	}
	return attrs, nil
}

func stepVerifyInsn(pc int, inst asm.Instruction, state InsnAttr) (InsnAttr, error) {
	op := inst.OpCode
	class := op.Class()
	eff := Current.Instructions.Effect(inst)

	if eff.WritesDst && inst.Dst == asm.R10 {
		return state, diag.Errorf("pre-emit: insn %d (%v) writes read-only frame pointer R10", pc, inst)
	}
	if eff.ReadsDst && inst.Dst <= asm.R10 && !state.Regs[inst.Dst].Initialized {
		return state, diag.Errorf("pre-emit: insn %d (%v) reads uninitialized register %s", pc, inst, inst.Dst)
	}
	if eff.ReadsSrc && inst.Src <= asm.R10 && !state.Regs[inst.Src].Initialized {
		return state, diag.Errorf("pre-emit: insn %d (%v) reads uninitialized register %s", pc, inst, inst.Src)
	}

	switch class {
	case asm.ALUClass, asm.ALU64Class:
		alu := op.ALUOp()
		is32 := class == asm.ALUClass
		if alu == asm.Mov {
			if op.Source() == asm.ImmSource {
				if is32 {
					state.Regs[inst.Dst] = ConstScalarRegAttr(uint64(uint32(inst.Constant)))
				} else {
					state.Regs[inst.Dst] = ConstScalarRegAttr(uint64(int64(int32(inst.Constant))))
				}
				return state, nil
			}
			srcAttr := state.Regs[inst.Src]
			if is32 {
				if srcAttr.IsPointer() {
					return state, diag.Errorf("pre-emit: insn %d (%v) performs 32-bit ALU on pointer %s", pc, inst, inst.Src)
				}
				if srcAttr.ConstKnown {
					state.Regs[inst.Dst] = ConstScalarRegAttr(uint64(uint32(srcAttr.ConstVal)))
				} else {
					r := ScalarRegAttr()
					r.Bits = srcAttr.Bits.ZeroExtend(32)
					r.MinU = 0
					r.MaxU = math.MaxUint32
					r.MinS = 0
					r.MaxS = math.MaxUint32
					state.Regs[inst.Dst] = r
				}
				return state, nil
			}
			state.Regs[inst.Dst] = srcAttr
			return state, nil
		}

		dstAttr := state.Regs[inst.Dst]
		if dstAttr.Class == VerifierUnknownPointer && !is32 && (alu == asm.Add || alu == asm.Sub) {
			if alu == asm.Sub && op.Source() == asm.RegSource && (state.Regs[inst.Src].IsPointer() || state.Regs[inst.Src].Class == VerifierUnknownPointer) {
				state.Regs[inst.Dst] = ScalarRegAttr()
			} else {
				state.Regs[inst.Dst] = RegAttr{Initialized: true, Class: VerifierUnknownPointer, Align: 1}
			}
			return state, nil
		}
		if dstAttr.IsPointer() {
			if is32 {
				return state, diag.Errorf("pre-emit: insn %d (%v) performs 32-bit ALU on pointer %s", pc, inst, inst.Dst)
			}
			switch alu {
			case asm.Add, asm.Sub:
				if alu == asm.Sub && op.Source() == asm.RegSource && state.Regs[inst.Src].IsPointer() {
					state.Regs[inst.Dst] = ScalarRegAttr()
					return state, nil
				}
				deltaKnown := false
				var delta int64
				if op.Source() == asm.ImmSource {
					deltaKnown = true
					delta = int64(int32(inst.Constant))
				} else if state.Regs[inst.Src].ConstKnown {
					deltaKnown = true
					delta = int64(state.Regs[inst.Src].ConstVal)
				}
				if alu == asm.Sub {
					delta = -delta
				}
				if deltaKnown && dstAttr.OffsetKnown {
					nextOff := int64(dstAttr.Offset) + delta
					if nextOff >= math.MinInt32 && nextOff <= math.MaxInt32 {
						dstAttr.Offset = int32(nextOff)
						dstAttr.Align = AlignAfterAdd(dstAttr.Align, delta)
					} else {
						dstAttr.OffsetKnown = false
						dstAttr.Align = 1
					}
				} else {
					dstAttr.OffsetKnown = false
					dstAttr.Align = 1
				}
				state.Regs[inst.Dst] = dstAttr
				return state, nil
			default:
				return state, diag.Errorf("pre-emit: insn %d (%v) performs disallowed pointer arithmetic %s on %s", pc, inst, alu, inst.Dst)
			}
		}

		// Scalar ALU propagation.
		var srcConst bool
		var srcVal uint64
		if op.Source() == asm.ImmSource {
			srcConst = true
			srcVal = uint64(int64(int32(inst.Constant)))
		} else if eff.ReadsSrc && state.Regs[inst.Src].ConstKnown {
			srcConst = true
			srcVal = state.Regs[inst.Src].ConstVal
		}
		if dstAttr.ConstKnown && (srcConst || alu == asm.Neg || alu == asm.Swap) {
			if folded, ok := FoldScalarALU(alu, is32, op.Endianness(), dstAttr.ConstVal, srcVal, inst.Constant); ok {
				state.Regs[inst.Dst] = ConstScalarRegAttr(folded)
				return state, nil
			}
		}
		res := ScalarRegAttr()
		var srcBits KnownBits
		if srcConst {
			srcBits = KnownBitsConst(srcVal)
		} else if eff.ReadsSrc {
			srcBits = state.Regs[inst.Src].Bits
		}
		if is32 {
			res.MaxU = math.MaxUint32
			res.MinS = 0
			res.MaxS = math.MaxUint32
			switch alu {
			case asm.And:
				res.Bits = dstAttr.Bits.And(srcBits).ZeroExtend(32)
			case asm.Or:
				res.Bits = dstAttr.Bits.Or(srcBits).ZeroExtend(32)
			case asm.Xor:
				res.Bits = dstAttr.Bits.Xor(srcBits).ZeroExtend(32)
			default:
				res.Bits = KnownBits{}.ZeroExtend(32)
			}
		} else {
			switch alu {
			case asm.And:
				res.Bits = dstAttr.Bits.And(srcBits)
				if srcConst {
					res.MaxU = srcVal
					if srcVal <= math.MaxInt64 {
						res.MinS = 0
						res.MaxS = int64(srcVal)
					}
				}
			case asm.Or:
				res.Bits = dstAttr.Bits.Or(srcBits)
			case asm.Xor:
				res.Bits = dstAttr.Bits.Xor(srcBits)
			case asm.LSh:
				if srcConst && srcVal < 64 {
					res.Bits = dstAttr.Bits.LSh(uint(srcVal))
				}
			case asm.RSh:
				if srcConst && srcVal < 64 {
					res.Bits = dstAttr.Bits.RSh(uint(srcVal))
					if srcVal > 0 {
						res.MaxU = ^uint64(0) >> srcVal
						res.MinS = 0
						res.MaxS = int64(res.MaxU)
					}
				}
			}
		}
		state.Regs[inst.Dst] = res
		return state, nil

	case asm.LdClass:
		if inst.IsLoadFromMap() || inst.Src == asm.PseudoMapValue {
			state.Regs[inst.Dst] = PointerRegAttr(VerifierMapValuePointer, 0, true, 8)
		} else if inst.IsFunctionReference() && inst.Src == asm.PseudoFunc {
			state.Regs[inst.Dst] = PointerRegAttr(VerifierUnknownPointer, 0, true, 8)
		} else {
			state.Regs[inst.Dst] = ConstScalarRegAttr(uint64(inst.Constant))
		}
		return state, nil

	case asm.LdXClass:
		sz := int32(eff.MemSize)
		srcAttr := state.Regs[inst.Src]
		if srcAttr.Class == VerifierStackPointer && srcAttr.OffsetKnown {
			off := srcAttr.Offset + int32(inst.Offset)
			if off < -MaxStackBytes || off+sz > 0 {
				return state, diag.Errorf("pre-emit: insn %d (%v) accesses out-of-range stack offset %d", pc, inst, off)
			}
			if sz > 1 && off%sz != 0 {
				return state, diag.Errorf("pre-emit: insn %d (%v) misaligned stack load off %d size %d", pc, inst, off, sz)
			}
			base := MaxStackBytes + int(off)
			isPtr := sz == 8
			allZero := true
			for i := 0; i < int(sz); i++ {
				if state.Stack[base+i] != StackBytePtr {
					isPtr = false
				}
				if state.Stack[base+i] != StackByteZero {
					allZero = false
				}
			}
			if allZero {
				state.Regs[inst.Dst] = ConstScalarRegAttr(0)
			} else if isPtr {
				state.Regs[inst.Dst] = RegAttr{Initialized: true, Class: VerifierUnknownPointer, Align: 1}
			} else {
				res := ScalarRegAttr()
				if sz < 8 {
					res.Bits = KnownBits{}.ZeroExtend(uint(sz * 8))
					res.MaxU = (uint64(1) << uint(sz*8)) - 1
					res.MinS = 0
					res.MaxS = int64(res.MaxU)
				}
				state.Regs[inst.Dst] = res
			}
			return state, nil
		}
		if srcAttr.Class == VerifierContextPointer && srcAttr.OffsetKnown && sz > 1 {
			off := srcAttr.Offset + int32(inst.Offset)
			if off%sz != 0 {
				return state, diag.Errorf("pre-emit: insn %d (%v) misaligned context load off %d size %d", pc, inst, off, sz)
			}
		}
		// Loading from memory can yield a scalar or pointer (e.g. pkt.data or spilled pointer).
		if sz == 8 {
			state.Regs[inst.Dst] = RegAttr{Initialized: true, Class: VerifierUnknownPointer, Align: 1}
		} else {
			res := ScalarRegAttr()
			if sz == 1 {
				res.Bits = KnownBits{}.ZeroExtend(8)
				res.MaxU, res.MinS, res.MaxS = math.MaxUint8, 0, math.MaxUint8
			} else if sz == 2 {
				res.Bits = KnownBits{}.ZeroExtend(16)
				res.MaxU, res.MinS, res.MaxS = math.MaxUint16, 0, math.MaxUint16
			} else if sz == 4 {
				res.Bits = KnownBits{}.ZeroExtend(32)
				res.MaxU, res.MinS, res.MaxS = math.MaxUint32, 0, math.MaxUint32
			}
			state.Regs[inst.Dst] = res
		}
		return state, nil

	case asm.StClass, asm.StXClass:
		sz := int32(eff.MemSize)
		dstAttr := state.Regs[inst.Dst]
		if class == asm.StClass && dstAttr.Class == VerifierContextPointer {
			return state, diag.Errorf("pre-emit: insn %d (%v) uses StoreImm on context pointer %s", pc, inst, inst.Dst)
		}
		if dstAttr.Class == VerifierContextPointer && dstAttr.OffsetKnown && sz > 1 {
			off := dstAttr.Offset + int32(inst.Offset)
			if off%sz != 0 {
				return state, diag.Errorf("pre-emit: insn %d (%v) misaligned context store off %d size %d", pc, inst, off, sz)
			}
		}
		if dstAttr.Class == VerifierStackPointer && dstAttr.OffsetKnown {
			off := dstAttr.Offset + int32(inst.Offset)
			if off < -MaxStackBytes || off+sz > 0 {
				return state, diag.Errorf("pre-emit: insn %d (%v) accesses out-of-range stack offset %d", pc, inst, off)
			}
			if sz > 1 && off%sz != 0 {
				return state, diag.Errorf("pre-emit: insn %d (%v) misaligned stack store off %d size %d", pc, inst, off, sz)
			}
			base := MaxStackBytes + int(off)
			byteState := StackByteScalar
			if class == asm.StClass && inst.Constant == 0 {
				byteState = StackByteZero
			} else if class == asm.StXClass {
				srcAttr := state.Regs[inst.Src]
				if srcAttr.ConstKnown && srcAttr.ConstVal == 0 {
					byteState = StackByteZero
				} else if srcAttr.IsPointer() || srcAttr.Class == VerifierUnknownPointer {
					byteState = StackBytePtr
				}
			}
			for i := 0; i < int(sz); i++ {
				state.Stack[base+i] = byteState
			}
		}
		if eff.WritesSrc {
			state.Regs[inst.Src] = ScalarRegAttr()
		}
		if eff.WritesR0 {
			state.Regs[asm.R0] = ScalarRegAttr()
		}
		return state, nil

	case asm.JumpClass, asm.Jump32Class:
		if eff.IsCall {
			// Helpers and subprograms may initialize stack buffers passed via R1..R5.
			for r := asm.R1; r <= asm.R5; r++ {
				arg := state.Regs[r]
				if arg.Initialized && (arg.Class == VerifierStackPointer || arg.Class == VerifierUnknownPointer) {
					start := 0
					if arg.Class == VerifierStackPointer && arg.OffsetKnown {
						pos := MaxStackBytes + int(arg.Offset)
						if pos >= 0 && pos < MaxStackBytes {
							start = pos
						}
					}
					for i := start; i < MaxStackBytes; i++ {
						if state.Stack[i] == StackByteUninit || state.Stack[i] == StackByteZero {
							state.Stack[i] = StackByteScalar
						}
					}
				}
			}
			for r := asm.R1; r <= asm.R5; r++ {
				state.Regs[r] = RegAttr{}
			}
			if inst.IsBuiltinCall() {
				fn := asm.BuiltinFunc(inst.Constant)
				if HelperInvalidatesPacketPointers(fn) {
					state.PacketValidatedBytes = 0
				}
				switch fn {
				case asm.FnMapLookupElem, asm.FnRingbufReserve, asm.FnMapLookupPercpuElem:
					state.Regs[asm.R0] = PointerRegAttr(VerifierMapValuePointer, 0, true, 8)
				default:
					state.Regs[asm.R0] = ScalarRegAttr()
				}
			} else {
				state.Regs[asm.R0] = RegAttr{Initialized: true, Class: VerifierUnknownPointer, Align: 1}
			}
			return state, nil
		}
		if eff.IsExit && !state.Regs[asm.R0].Initialized {
			return state, diag.Errorf("pre-emit: insn %d (%v) exits with uninitialized R0", pc, inst)
		}
		return state, nil
	}
	return state, nil
}

// narrowPacketBounds returns the validated packet prefix length (bytes where
// data + K <= data_end holds) when traversing the taken or fallthrough edge of
// a conditional packet bounds check.
func narrowPacketBounds(inst asm.Instruction, state InsnAttr, taken bool) int32 {
	if inst.OpCode.Class() != asm.JumpClass || inst.OpCode.Source() != asm.RegSource {
		return state.PacketValidatedBytes
	}
	dst := state.Regs[inst.Dst]
	src := state.Regs[inst.Src]
	op := inst.OpCode.JumpOp()

	var pktOffset int64
	var validated bool
	switch {
	case dst.Class == VerifierPacketPointer && dst.OffsetKnown && src.Class == VerifierPacketEndPointer:
		// data + K > data_end: fallthrough (!taken) proves data + K <= data_end.
		// data + K <= data_end: taken proves data + K <= data_end.
		if (op == asm.JGT && !taken) || (op == asm.JLE && taken) {
			pktOffset = int64(dst.Offset)
			validated = true
		}
	case dst.Class == VerifierPacketEndPointer && src.Class == VerifierPacketPointer && src.OffsetKnown:
		// data_end < data + K: fallthrough (!taken) proves data + K <= data_end.
		// data_end >= data + K: taken proves data + K <= data_end.
		if (op == asm.JLT && !taken) || (op == asm.JGE && taken) {
			pktOffset = int64(src.Offset)
			validated = true
		}
	}
	if !validated || pktOffset <= 0 || pktOffset > math.MaxInt32 {
		return state.PacketValidatedBytes
	}
	if int32(pktOffset) > state.PacketValidatedBytes {
		return int32(pktOffset)
	}
	return state.PacketValidatedBytes
}

// EvalPacketBoundsBranch reports whether inst is a packet bounds check
// (data + M vs data_end) already dominated by state.PacketValidatedBytes.
func EvalPacketBoundsBranch(inst asm.Instruction, state InsnAttr) (known bool, taken bool) {
	if state.PacketValidatedBytes <= 0 || inst.OpCode.Class() != asm.JumpClass || inst.OpCode.Source() != asm.RegSource {
		return false, false
	}
	dst := state.Regs[inst.Dst]
	src := state.Regs[inst.Src]
	op := inst.OpCode.JumpOp()
	switch {
	case dst.Class == VerifierPacketPointer && dst.OffsetKnown && dst.Offset > 0 &&
		int64(dst.Offset) <= int64(state.PacketValidatedBytes) && src.Class == VerifierPacketEndPointer:
		switch op {
		case asm.JGT:
			return true, false
		case asm.JLE:
			return true, true
		}
	case dst.Class == VerifierPacketEndPointer && src.Class == VerifierPacketPointer &&
		src.OffsetKnown && src.Offset > 0 && int64(src.Offset) <= int64(state.PacketValidatedBytes):
		switch op {
		case asm.JLT:
			return true, false
		case asm.JGE:
			return true, true
		}
	}
	return false, false
}

func EvalConstBranch(inst asm.Instruction, state InsnAttr) (known bool, taken bool) {
	if known, taken := EvalPacketBoundsBranch(inst, state); known {
		return true, taken
	}
	dstAttr := state.Regs[inst.Dst]
	var src uint64
	if inst.OpCode.Source() == asm.RegSource {
		srcAttr := state.Regs[inst.Src]
		if !srcAttr.ConstKnown {
			return false, false
		}
		src = srcAttr.ConstVal
	} else {
		src = uint64(int64(int32(inst.Constant)))
	}
	is32 := inst.OpCode.Class() == asm.Jump32Class
	if is32 {
		src = uint64(uint32(src))
	}
	evalOne := func(dst uint64) (bool, bool) {
		if is32 {
			dst = uint64(uint32(dst))
		}
		switch inst.OpCode.JumpOp() {
		case asm.JEq:
			return true, dst == src
		case asm.JNE:
			return true, dst != src
		case asm.JGT:
			return true, dst > src
		case asm.JGE:
			return true, dst >= src
		case asm.JLT:
			return true, dst < src
		case asm.JLE:
			return true, dst <= src
		case asm.JSGT:
			if is32 {
				return true, int32(dst) > int32(src)
			}
			return true, int64(dst) > int64(src)
		case asm.JSGE:
			if is32 {
				return true, int32(dst) >= int32(src)
			}
			return true, int64(dst) >= int64(src)
		case asm.JSLT:
			if is32 {
				return true, int32(dst) < int32(src)
			}
			return true, int64(dst) < int64(src)
		case asm.JSLE:
			if is32 {
				return true, int32(dst) <= int32(src)
			}
			return true, int64(dst) <= int64(src)
		default:
			return false, false
		}
	}
	if dstAttr.ConstKnown {
		return evalOne(dstAttr.ConstVal)
	}
	// K2 §C.2: evaluate over FiniteValueSet when all possible constants agree.
	if dstAttr.VSet.Count > 0 && !dstAttr.VSet.Overflow {
		ok0, res0 := evalOne(dstAttr.VSet.Vals[0])
		if !ok0 {
			return false, false
		}
		for i := uint8(1); i < dstAttr.VSet.Count; i++ {
			okI, resI := evalOne(dstAttr.VSet.Vals[i])
			if !okI || resI != res0 {
				return false, false
			}
		}
		return true, res0
	}
	return false, false
}

// FoldScalarALU constant-folds a scalar BPF ALU instruction.
func FoldScalarALU(alu asm.ALUOp, is32 bool, endian asm.Endianness, dst, src uint64, imm int64) (uint64, bool) {
	if is32 {
		d32, s32 := uint32(dst), uint32(src)
		switch alu {
		case asm.Add:
			return uint64(d32 + s32), true
		case asm.Sub:
			return uint64(d32 - s32), true
		case asm.Mul:
			return uint64(d32 * s32), true
		case asm.Div:
			if s32 == 0 {
				return 0, true
			}
			return uint64(d32 / s32), true
		case asm.Mod:
			if s32 == 0 {
				return 0, true
			}
			return uint64(d32 % s32), true
		case asm.Neg:
			return uint64(uint32(-int32(d32))), true
		case asm.Or:
			return uint64(d32 | s32), true
		case asm.And:
			return uint64(d32 & s32), true
		case asm.LSh:
			return uint64(d32 << (s32 & 31)), true
		case asm.RSh:
			return uint64(d32 >> (s32 & 31)), true
		case asm.ArSh:
			return uint64(uint32(int32(d32) >> (s32 & 31))), true
		case asm.Xor:
			return uint64(d32 ^ s32), true
		case asm.Swap:
			switch imm {
			case 16:
				return uint64(uint16(d32>>8) | uint16(d32<<8)), true
			case 32:
				return uint64((d32 >> 24) | ((d32 >> 8) & 0xff00) | ((d32 << 8) & 0xff0000) | (d32 << 24)), true
			default:
				return 0, false
			}
		default:
			return 0, false
		}
	}
	switch alu {
	case asm.Add:
		return dst + src, true
	case asm.Sub:
		return dst - src, true
	case asm.Mul:
		return dst * src, true
	case asm.Div:
		if src == 0 {
			return 0, true
		}
		return dst / src, true
	case asm.Mod:
		if src == 0 {
			return 0, true
		}
		return dst % src, true
	case asm.Neg:
		return uint64(-int64(dst)), true
	case asm.Or:
		return dst | src, true
	case asm.And:
		return dst & src, true
	case asm.LSh:
		return dst << (src & 63), true
	case asm.RSh:
		return dst >> (src & 63), true
	case asm.ArSh:
		return uint64(int64(dst) >> (src & 63)), true
	case asm.Xor:
		return dst ^ src, true
	case asm.Swap:
		switch imm {
		case 16:
			v := uint16(dst)
			return uint64(v>>8 | v<<8), true
		case 32:
			v := uint32(dst)
			return uint64(v>>24 | (v>>8)&0xff00 | (v<<8)&0xff0000 | v<<24), true
		case 64:
			return dst>>56 | (dst>>40)&0xff00 | (dst>>24)&0xff0000 | (dst>>8)&0xff000000 |
				(dst<<8)&0xff00000000 | (dst<<24)&0xff0000000000 | (dst<<40)&0xff000000000000 | dst<<56, true
		default:
			return 0, false
		}
	default:
		return 0, false
	}
}

func AlignAfterAdd(baseAlign uint8, delta int64) uint8 {
	if baseAlign <= 1 {
		return 1
	}
	if delta == 0 {
		return baseAlign
	}
	tz := bits.TrailingZeros64(uint64(delta))
	var deltaAlign uint8
	if tz >= 3 {
		deltaAlign = 8
	} else {
		deltaAlign = uint8(1 << uint(tz))
	}
	return min(baseAlign, deltaAlign)
}

func joinStackByte(a, b StackByteState) StackByteState {
	if a == b {
		return a
	}
	if a == StackByteUninit {
		return b
	}
	if b == StackByteUninit {
		return a
	}
	if a == StackBytePtr || b == StackBytePtr {
		return StackBytePtr
	}
	return StackByteScalar
}

func gcd(a, b int) int {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

type HelperEffectKind uint8

const (
	HelperOpaque HelperEffectKind = iota
	HelperPure
	HelperReadOnly
	HelperMapLookup
	HelperMapUpdate
	HelperMapDelete
)

func ClassifyHelperEffect(fn asm.BuiltinFunc) HelperEffectKind {
	switch fn {
	case asm.FnGetSmpProcessorId, asm.FnGetCurrentPidTgid, asm.FnGetCurrentUidGid,
		asm.FnGetCurrentTask, asm.FnGetCurrentTaskBtf:
		return HelperPure
	case asm.FnKtimeGetNs, asm.FnKtimeGetBootNs, asm.FnGetPrandomU32:
		return HelperReadOnly
	case asm.FnMapLookupElem:
		return HelperMapLookup
	case asm.FnMapUpdateElem:
		return HelperMapUpdate
	case asm.FnMapDeleteElem:
		return HelperMapDelete
	default:
		return HelperOpaque
	}
}

func HelperInvalidatesPacketPointers(fn asm.BuiltinFunc) bool {
	switch fn {
	case asm.FnXdpAdjustHead, asm.FnXdpAdjustTail, asm.FnXdpAdjustMeta,
		asm.FnSkbPullData, asm.FnSkbChangeHead, asm.FnSkbChangeTail,
		asm.FnSkbAdjustRoom, asm.FnSkbStoreBytes:
		return true
	default:
		return false
	}
}

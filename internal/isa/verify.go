// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package isa

import (
	"math"
	"math/bits"
	"sync"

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

// packedStackState stores 2-bit StackByteState entries for all MaxStackBytes
// (512) stack bytes in 16 uint64 words (128 bytes total):
// 00=Uninit, 01=Zero, 10=Scalar, 11=Ptr.
type packedStackState [MaxStackBytes / 32]uint64

const (
	packedStackLowMask  uint64 = 0x5555555555555555
	packedStackHighMask uint64 = 0xaaaaaaaaaaaaaaaa
)

func (s *packedStackState) get(idx int) StackByteState {
	shift := uint((idx & 31) * 2)
	return StackByteState((s[idx>>5] >> shift) & 3)
}

func (s *packedStackState) set(idx int, st StackByteState) {
	w := idx >> 5
	shift := uint((idx & 31) * 2)
	s[w] = (s[w] &^ (uint64(3) << shift)) | (uint64(st&3) << shift)
}

func (s *packedStackState) setRange(start, sz int, st StackByteState) {
	end := min(start+sz, MaxStackBytes)
	for i := max(start, 0); i < end; i++ {
		s.set(i, st)
	}
}

// joinWith joins other into s byte-wise using the stack byte lattice
// (Uninit < Zero < Scalar < Ptr, i.e., per-lane 2-bit max) and reports
// whether s changed.
func (s *packedStackState) joinWith(other *packedStackState) bool {
	var changed bool
	for i := range s {
		a, b := s[i], other[i]
		if a == b {
			continue
		}
		a1, b1 := a>>1, b>>1
		r0 := ((a & packedStackLowMask) & (a1 | ^b1)) | ((b & packedStackLowMask) & (b1 | ^a1))
		next := ((a | b) & packedStackHighMask) | r0
		if next != a {
			s[i] = next
			changed = true
		}
	}
	return changed
}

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
// live-out register bitmask, and packet bounds) across lowering, verification,
// bytecode optimization, and superoptimization.
type InsnAttr struct {
	Regs                 [11]RegAttr
	LiveOutRegs          uint16
	NeedHigh32           uint16
	LiveOutStack         StackLiveMask
	PacketValidatedBytes int32
}

type verifierWorkspace struct {
	succs        [][2]int
	succCount    []uint8
	cfgReachable []bool
	cfgQueue     []int
	stacks       []packedStackState
	iterSlots    []uint64
	visited      []bool
	visitCount   []uint8
	inQueue      []bool
	queue        []int
	liveIn       []uint16
	liveOut      []uint16
	needHighIn   []uint16
	needHighOut  []uint16
	stackLiveIn  []StackLiveMask
	stackLiveOut []StackLiveMask
}

var verifierWorkspacePool = sync.Pool{
	New: func() any {
		return new(verifierWorkspace)
	},
}

func (ws *verifierWorkspace) prepare(n int) {
	ws.succs = resetSlice(ws.succs, n)
	ws.succCount = resetSlice(ws.succCount, n)
	ws.cfgReachable = resetSlice(ws.cfgReachable, n)
	ws.cfgQueue = growSlice(ws.cfgQueue, n)
	ws.stacks = resetSlice(ws.stacks, n)
	ws.iterSlots = resetSlice(ws.iterSlots, n)
	ws.visited = resetSlice(ws.visited, n)
	ws.visitCount = resetSlice(ws.visitCount, n)
	ws.inQueue = resetSlice(ws.inQueue, n)
	ws.queue = growSlice(ws.queue, n)
	ws.liveIn = resetSlice(ws.liveIn, n)
	ws.liveOut = resetSlice(ws.liveOut, n)
	ws.needHighIn = resetSlice(ws.needHighIn, n)
	ws.needHighOut = resetSlice(ws.needHighOut, n)
	ws.stackLiveIn = resetSlice(ws.stackLiveIn, n)
	ws.stackLiveOut = resetSlice(ws.stackLiveOut, n)
}

func resetSlice[T any](s []T, n int) []T {
	if cap(s) < n {
		return make([]T, n)
	}
	s = s[:n]
	clear(s)
	return s
}

func growSlice[T any](s []T, n int) []T {
	if cap(s) < n {
		return make([]T, n)
	}
	return s[:n]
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

	symCount := 0
	for i := range insns {
		if insns[i].Symbol() != "" {
			symCount++
		}
	}
	var symbols map[string]int
	if symCount > 0 {
		symbols = make(map[string]int, symCount)
		for i := range insns {
			if sym := insns[i].Symbol(); sym != "" {
				symbols[sym] = i
			}
		}
	}

	ws, ok := verifierWorkspacePool.Get().(*verifierWorkspace)
	if !ok {
		ws = new(verifierWorkspace)
	}
	ws.prepare(n)
	defer verifierWorkspacePool.Put(ws)

	// Build CFG successors and validate jump targets.
	succs := ws.succs
	succCount := ws.succCount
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
	cfgReachable := ws.cfgReachable
	cfgQueue := ws.cfgQueue
	cfgReachable[0] = true
	cfgHead, cfgTail := 0, 1
	cfgQueue[0] = 0
	for cfgHead < cfgTail {
		pc := cfgQueue[cfgHead]
		cfgHead++
		for s := uint8(0); s < succCount[pc]; s++ {
			target := succs[pc][s]
			if !cfgReachable[target] {
				cfgReachable[target] = true
				cfgQueue[cfgTail] = target
				cfgTail++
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
	stacks := ws.stacks
	iterSlots := ws.iterSlots
	visited := ws.visited
	visitCount := ws.visitCount
	inQueue := ws.inQueue
	queue := ws.queue

	qHead, qTail, qCount := 0, 0, 0
	enqueue := func(pc int) {
		if !inQueue[pc] {
			inQueue[pc] = true
			queue[qTail] = pc
			qTail++
			if qTail == n {
				qTail = 0
			}
			qCount++
		}
	}

	attrs[0].Regs = initRegs
	visited[0] = true
	enqueue(0)

	for qCount > 0 {
		pc := queue[qHead]
		qHead++
		if qHead == n {
			qHead = 0
		}
		qCount--
		inQueue[pc] = false

		nextRegs := attrs[pc].Regs
		nextStack := stacks[pc]
		nextPktBytes := attrs[pc].PacketValidatedBytes
		nextIterSlots := iterSlots[pc]
		inst := insns[pc]
		if err := stepVerifyInsn(pc, inst, &nextRegs, &nextStack, &nextPktBytes, &nextIterSlots); err != nil {
			return nil, err
		}

		// When a conditional branch has statically constant operands (e.g. a
		// zero-initialized defer guard), propagate only along the feasible edge.
		eff := Current.Instructions.Effect(inst)
		branchKnown, branchTaken := false, false
		if eff.IsBranch && succCount[pc] == 2 {
			branchKnown, branchTaken = evalConstBranch(inst, &attrs[pc].Regs, attrs[pc].PacketValidatedBytes)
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
			edgeValidated := nextPktBytes
			if eff.IsBranch && succCount[pc] == 2 {
				edgeValidated = narrowPacketBounds(inst, &attrs[pc].Regs, attrs[pc].PacketValidatedBytes, s == 0)
			}
			if !visited[target] {
				attrs[target].Regs = nextRegs
				stacks[target] = nextStack
				iterSlots[target] = nextIterSlots
				attrs[target].PacketValidatedBytes = edgeValidated
				visited[target] = true
				visitCount[target] = 1
				enqueue(target)
				continue
			}
			if iterSlots[target] != nextIterSlots {
				return nil, diag.Errorf("pre-emit: mismatched bpf_iter_num state across CFG join at insn %d (have %#x, incoming %#x)", target, iterSlots[target], nextIterSlots)
			}
			changed := false
			widen := visitCount[target] >= 3
			for r := range 11 {
				joined := JoinRegAttr(attrs[target].Regs[r], nextRegs[r])
				if widen && joined.Initialized && joined.Class == VerifierScalar && joined != attrs[target].Regs[r] {
					joined = ScalarRegAttr()
				}
				if joined != attrs[target].Regs[r] {
					attrs[target].Regs[r] = joined
					changed = true
				}
			}
			if stacks[target].joinWith(&nextStack) {
				changed = true
			}
			if edgeValidated < attrs[target].PacketValidatedBytes {
				attrs[target].PacketValidatedBytes = edgeValidated
				changed = true
			}
			if changed {
				if visitCount[target] < 255 {
					visitCount[target]++
				}
				enqueue(target)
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
					if stacks[pc].get(base+i) == StackByteUninit {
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
	liveIn := ws.liveIn
	liveOut := ws.liveOut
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
	needHighIn := ws.needHighIn
	needHighOut := ws.needHighOut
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
	stackLiveIn := ws.stackLiveIn
	stackLiveOut := ws.stackLiveOut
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

func iterNumSlotBit(off int32) (uint64, bool) {
	if off < -MaxStackBytes || off > -8 || off%8 != 0 {
		return 0, false
	}
	return uint64(1) << uint((-off-8)/8), true
}

func iterNumOverlapMask(off, sz int32) uint64 {
	if sz <= 0 || off < -MaxStackBytes || off+sz > 0 {
		return 0
	}
	hiSlot := (-off - 1) / 8
	loSlot := (-off - sz) / 8
	var mask uint64
	for s := loSlot; s <= hiSlot; s++ {
		mask |= uint64(1) << uint(s)
	}
	return mask
}

func stepVerifyInsn(pc int, inst asm.Instruction, regs *[11]RegAttr, stack *packedStackState, pktBytes *int32, iterSlots *uint64) error {
	op := inst.OpCode
	class := op.Class()
	eff := Current.Instructions.Effect(inst)

	if eff.WritesDst && inst.Dst == asm.R10 {
		return diag.Errorf("pre-emit: insn %d (%v) writes read-only frame pointer R10", pc, inst)
	}
	if eff.ReadsDst && inst.Dst <= asm.R10 && !regs[inst.Dst].Initialized {
		return diag.Errorf("pre-emit: insn %d (%v) reads uninitialized register %s", pc, inst, inst.Dst)
	}
	if eff.ReadsSrc && inst.Src <= asm.R10 && !regs[inst.Src].Initialized {
		return diag.Errorf("pre-emit: insn %d (%v) reads uninitialized register %s", pc, inst, inst.Src)
	}

	switch class {
	case asm.ALUClass, asm.ALU64Class:
		alu := op.ALUOp()
		is32 := class == asm.ALUClass
		if alu == asm.Mov {
			if op.Source() == asm.ImmSource {
				if is32 {
					regs[inst.Dst] = ConstScalarRegAttr(uint64(uint32(inst.Constant)))
				} else {
					regs[inst.Dst] = ConstScalarRegAttr(uint64(int64(int32(inst.Constant))))
				}
				return nil
			}
			srcAttr := regs[inst.Src]
			if is32 {
				if srcAttr.IsPointer() {
					return diag.Errorf("pre-emit: insn %d (%v) performs 32-bit ALU on pointer %s", pc, inst, inst.Src)
				}
				if srcAttr.ConstKnown {
					regs[inst.Dst] = ConstScalarRegAttr(uint64(uint32(srcAttr.ConstVal)))
				} else {
					r := ScalarRegAttr()
					r.Bits = srcAttr.Bits.ZeroExtend(32)
					r.MinU = 0
					r.MaxU = math.MaxUint32
					r.MinS = 0
					r.MaxS = math.MaxUint32
					regs[inst.Dst] = r
				}
				return nil
			}
			regs[inst.Dst] = srcAttr
			return nil
		}

		dstAttr := regs[inst.Dst]
		if dstAttr.Class == VerifierUnknownPointer && !is32 && (alu == asm.Add || alu == asm.Sub) {
			if alu == asm.Sub && op.Source() == asm.RegSource && (regs[inst.Src].IsPointer() || regs[inst.Src].Class == VerifierUnknownPointer) {
				regs[inst.Dst] = ScalarRegAttr()
			} else {
				regs[inst.Dst] = RegAttr{Initialized: true, Class: VerifierUnknownPointer, Align: 1}
			}
			return nil
		}
		if dstAttr.IsPointer() {
			if is32 {
				return diag.Errorf("pre-emit: insn %d (%v) performs 32-bit ALU on pointer %s", pc, inst, inst.Dst)
			}
			switch alu {
			case asm.Add, asm.Sub:
				if alu == asm.Sub && op.Source() == asm.RegSource && regs[inst.Src].IsPointer() {
					regs[inst.Dst] = ScalarRegAttr()
					return nil
				}
				deltaKnown := false
				var delta int64
				if op.Source() == asm.ImmSource {
					deltaKnown = true
					delta = int64(int32(inst.Constant))
				} else if regs[inst.Src].ConstKnown {
					deltaKnown = true
					delta = int64(regs[inst.Src].ConstVal)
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
				regs[inst.Dst] = dstAttr
				return nil
			default:
				return diag.Errorf("pre-emit: insn %d (%v) performs disallowed pointer arithmetic %s on %s", pc, inst, alu, inst.Dst)
			}
		}

		// Scalar ALU propagation.
		var srcConst bool
		var srcVal uint64
		if op.Source() == asm.ImmSource {
			srcConst = true
			srcVal = uint64(int64(int32(inst.Constant)))
		} else if eff.ReadsSrc && regs[inst.Src].ConstKnown {
			srcConst = true
			srcVal = regs[inst.Src].ConstVal
		}
		if dstAttr.ConstKnown && (srcConst || alu == asm.Neg || alu == asm.Swap) {
			if folded, ok := FoldScalarALU(alu, is32, op.Endianness(), dstAttr.ConstVal, srcVal, inst.Constant); ok {
				regs[inst.Dst] = ConstScalarRegAttr(folded)
				return nil
			}
		}
		res := ScalarRegAttr()
		var srcBits KnownBits
		if srcConst {
			srcBits = KnownBitsConst(srcVal)
		} else if eff.ReadsSrc {
			srcBits = regs[inst.Src].Bits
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
		regs[inst.Dst] = res
		return nil

	case asm.LdClass:
		if inst.IsLoadFromMap() || inst.Src == asm.PseudoMapValue {
			regs[inst.Dst] = PointerRegAttr(VerifierMapValuePointer, 0, true, 8)
		} else if inst.IsFunctionReference() && inst.Src == asm.PseudoFunc {
			regs[inst.Dst] = PointerRegAttr(VerifierUnknownPointer, 0, true, 8)
		} else {
			regs[inst.Dst] = ConstScalarRegAttr(uint64(inst.Constant))
		}
		return nil

	case asm.LdXClass:
		sz := int32(eff.MemSize)
		srcAttr := regs[inst.Src]
		if srcAttr.Class == VerifierStackPointer && srcAttr.OffsetKnown {
			off := srcAttr.Offset + int32(inst.Offset)
			if off < -MaxStackBytes || off+sz > 0 {
				return diag.Errorf("pre-emit: insn %d (%v) accesses out-of-range stack offset %d", pc, inst, off)
			}
			if sz > 1 && off%sz != 0 {
				return diag.Errorf("pre-emit: insn %d (%v) misaligned stack load off %d size %d", pc, inst, off, sz)
			}
			if *iterSlots != 0 && (*iterSlots&iterNumOverlapMask(off, sz)) != 0 {
				return diag.Errorf("pre-emit: insn %d (%v) accesses active bpf_iter_num slot at stack offset %d", pc, inst, off)
			}
			base := MaxStackBytes + int(off)
			isPtr := sz == 8
			allZero := true
			for i := 0; i < int(sz); i++ {
				st := stack.get(base + i)
				if st != StackBytePtr {
					isPtr = false
				}
				if st != StackByteZero {
					allZero = false
				}
			}
			if allZero {
				regs[inst.Dst] = ConstScalarRegAttr(0)
			} else if isPtr {
				regs[inst.Dst] = RegAttr{Initialized: true, Class: VerifierUnknownPointer, Align: 1}
			} else {
				res := ScalarRegAttr()
				if sz < 8 {
					res.Bits = KnownBits{}.ZeroExtend(uint(sz * 8))
					res.MaxU = (uint64(1) << uint(sz*8)) - 1
					res.MinS = 0
					res.MaxS = int64(res.MaxU)
				}
				regs[inst.Dst] = res
			}
			return nil
		}
		if srcAttr.Class == VerifierContextPointer && srcAttr.OffsetKnown && sz > 1 {
			off := srcAttr.Offset + int32(inst.Offset)
			if off%sz != 0 {
				return diag.Errorf("pre-emit: insn %d (%v) misaligned context load off %d size %d", pc, inst, off, sz)
			}
		}
		// Loading from memory can yield a scalar or pointer (e.g. pkt.data or spilled pointer).
		if sz == 8 {
			regs[inst.Dst] = RegAttr{Initialized: true, Class: VerifierUnknownPointer, Align: 1}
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
			regs[inst.Dst] = res
		}
		return nil

	case asm.StClass, asm.StXClass:
		sz := int32(eff.MemSize)
		dstAttr := regs[inst.Dst]
		if class == asm.StClass && dstAttr.Class == VerifierContextPointer {
			return diag.Errorf("pre-emit: insn %d (%v) uses StoreImm on context pointer %s", pc, inst, inst.Dst)
		}
		if dstAttr.Class == VerifierContextPointer && dstAttr.OffsetKnown && sz > 1 {
			off := dstAttr.Offset + int32(inst.Offset)
			if off%sz != 0 {
				return diag.Errorf("pre-emit: insn %d (%v) misaligned context store off %d size %d", pc, inst, off, sz)
			}
		}
		if dstAttr.Class == VerifierStackPointer && dstAttr.OffsetKnown {
			off := dstAttr.Offset + int32(inst.Offset)
			if off < -MaxStackBytes || off+sz > 0 {
				return diag.Errorf("pre-emit: insn %d (%v) accesses out-of-range stack offset %d", pc, inst, off)
			}
			if sz > 1 && off%sz != 0 {
				return diag.Errorf("pre-emit: insn %d (%v) misaligned stack store off %d size %d", pc, inst, off, sz)
			}
			if *iterSlots != 0 && (*iterSlots&iterNumOverlapMask(off, sz)) != 0 {
				return diag.Errorf("pre-emit: insn %d (%v) overwrites active bpf_iter_num slot at stack offset %d", pc, inst, off)
			}
			base := MaxStackBytes + int(off)
			byteState := StackByteScalar
			if class == asm.StClass && inst.Constant == 0 {
				byteState = StackByteZero
			} else if class == asm.StXClass {
				srcAttr := regs[inst.Src]
				if srcAttr.ConstKnown && srcAttr.ConstVal == 0 {
					byteState = StackByteZero
				} else if srcAttr.IsPointer() || srcAttr.Class == VerifierUnknownPointer {
					byteState = StackBytePtr
				}
			}
			stack.setRange(base, int(sz), byteState)
		}
		if eff.WritesSrc {
			regs[inst.Src] = ScalarRegAttr()
		}
		if eff.WritesR0 {
			regs[asm.R0] = ScalarRegAttr()
		}
		return nil

	case asm.JumpClass, asm.Jump32Class:
		if eff.IsCall {
			if inst.IsKfuncCall() {
				switch inst.Reference() {
				case "bpf_iter_num_new":
					arg1 := regs[asm.R1]
					if !arg1.Initialized || arg1.Class != VerifierStackPointer || !arg1.OffsetKnown {
						return diag.Errorf("pre-emit: insn %d (%v) passes non-stack pointer to bpf_iter_num_new", pc, inst)
					}
					bit, ok := iterNumSlotBit(arg1.Offset)
					if !ok {
						return diag.Errorf("pre-emit: insn %d (%v) passes invalid or unaligned bpf_iter_num stack slot %d", pc, inst, arg1.Offset)
					}
					if !regs[asm.R2].Initialized || !regs[asm.R3].Initialized {
						return diag.Errorf("pre-emit: insn %d (%v) calls bpf_iter_num_new with uninitialized start or end register", pc, inst)
					}
					if (*iterSlots & bit) != 0 {
						return diag.Errorf("pre-emit: insn %d (%v) re-initializes active bpf_iter_num slot at stack offset %d", pc, inst, arg1.Offset)
					}
					*iterSlots |= bit
					stack.setRange(MaxStackBytes+int(arg1.Offset), 8, StackByteScalar)
					for r := asm.R1; r <= asm.R5; r++ {
						regs[r] = RegAttr{}
					}
					regs[asm.R0] = ScalarRegAttr()
					return nil
				case "bpf_iter_num_next":
					arg1 := regs[asm.R1]
					if !arg1.Initialized || arg1.Class != VerifierStackPointer || !arg1.OffsetKnown {
						return diag.Errorf("pre-emit: insn %d (%v) passes non-stack pointer to bpf_iter_num_next", pc, inst)
					}
					bit, ok := iterNumSlotBit(arg1.Offset)
					if !ok {
						return diag.Errorf("pre-emit: insn %d (%v) passes invalid or unaligned bpf_iter_num stack slot %d", pc, inst, arg1.Offset)
					}
					if (*iterSlots & bit) == 0 {
						return diag.Errorf("pre-emit: insn %d (%v) advances uninitialized bpf_iter_num slot at stack offset %d", pc, inst, arg1.Offset)
					}
					for r := asm.R1; r <= asm.R5; r++ {
						regs[r] = RegAttr{}
					}
					regs[asm.R0] = PointerRegAttr(VerifierBTFPointer, 0, true, 4)
					return nil
				case "bpf_iter_num_destroy":
					arg1 := regs[asm.R1]
					if !arg1.Initialized || arg1.Class != VerifierStackPointer || !arg1.OffsetKnown {
						return diag.Errorf("pre-emit: insn %d (%v) passes non-stack pointer to bpf_iter_num_destroy", pc, inst)
					}
					bit, ok := iterNumSlotBit(arg1.Offset)
					if !ok {
						return diag.Errorf("pre-emit: insn %d (%v) passes invalid or unaligned bpf_iter_num stack slot %d", pc, inst, arg1.Offset)
					}
					if (*iterSlots & bit) == 0 {
						return diag.Errorf("pre-emit: insn %d (%v) destroys uninitialized bpf_iter_num slot at stack offset %d", pc, inst, arg1.Offset)
					}
					*iterSlots &^= bit
					stack.setRange(MaxStackBytes+int(arg1.Offset), 8, StackByteScalar)
					for r := asm.R0; r <= asm.R5; r++ {
						regs[r] = RegAttr{}
					}
					return nil
				}
			}
			// Helpers and subprograms may initialize stack buffers passed via R1..R5.
			for r := asm.R1; r <= asm.R5; r++ {
				arg := regs[r]
				if arg.Initialized && (arg.Class == VerifierStackPointer || arg.Class == VerifierUnknownPointer) {
					start := 0
					if arg.Class == VerifierStackPointer && arg.OffsetKnown {
						pos := MaxStackBytes + int(arg.Offset)
						if pos >= 0 && pos < MaxStackBytes {
							start = pos
						}
					}
					for i := start; i < MaxStackBytes; i++ {
						st := stack.get(i)
						if st == StackByteUninit || st == StackByteZero {
							stack.set(i, StackByteScalar)
						}
					}
				}
			}
			for r := asm.R1; r <= asm.R5; r++ {
				regs[r] = RegAttr{}
			}
			if inst.IsBuiltinCall() {
				fn := asm.BuiltinFunc(inst.Constant)
				if HelperInvalidatesPacketPointers(fn) {
					*pktBytes = 0
				}
				switch fn {
				case asm.FnMapLookupElem, asm.FnRingbufReserve, asm.FnMapLookupPercpuElem:
					regs[asm.R0] = PointerRegAttr(VerifierMapValuePointer, 0, true, 8)
				default:
					regs[asm.R0] = ScalarRegAttr()
				}
			} else {
				regs[asm.R0] = RegAttr{Initialized: true, Class: VerifierUnknownPointer, Align: 1}
			}
			return nil
		}
		if eff.IsExit {
			if *iterSlots != 0 {
				return diag.Errorf("pre-emit: insn %d (%v) exits with unreleased bpf_iter_num slot", pc, inst)
			}
			if !regs[asm.R0].Initialized {
				return diag.Errorf("pre-emit: insn %d (%v) exits with uninitialized R0", pc, inst)
			}
		}
		return nil
	}
	return nil
}

// narrowPacketBounds returns the validated packet prefix length (bytes where
// data + K <= data_end holds) when traversing the taken or fallthrough edge of
// a conditional packet bounds check.
func narrowPacketBounds(inst asm.Instruction, regs *[11]RegAttr, pktBytes int32, taken bool) int32 {
	if inst.OpCode.Class() != asm.JumpClass || inst.OpCode.Source() != asm.RegSource {
		return pktBytes
	}
	dst := regs[inst.Dst]
	src := regs[inst.Src]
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
		return pktBytes
	}
	if int32(pktOffset) > pktBytes {
		return int32(pktOffset)
	}
	return pktBytes
}

// EvalPacketBoundsBranch reports whether inst is a packet bounds check
// (data + M vs data_end) already dominated by state.PacketValidatedBytes.
func EvalPacketBoundsBranch(inst asm.Instruction, state InsnAttr) (known bool, taken bool) {
	return evalPacketBoundsBranch(inst, &state.Regs, state.PacketValidatedBytes)
}

func evalPacketBoundsBranch(inst asm.Instruction, regs *[11]RegAttr, pktBytes int32) (known bool, taken bool) {
	if pktBytes <= 0 || inst.OpCode.Class() != asm.JumpClass || inst.OpCode.Source() != asm.RegSource {
		return false, false
	}
	dst := regs[inst.Dst]
	src := regs[inst.Src]
	op := inst.OpCode.JumpOp()
	switch {
	case dst.Class == VerifierPacketPointer && dst.OffsetKnown && dst.Offset > 0 &&
		int64(dst.Offset) <= int64(pktBytes) && src.Class == VerifierPacketEndPointer:
		switch op {
		case asm.JGT:
			return true, false
		case asm.JLE:
			return true, true
		}
	case dst.Class == VerifierPacketEndPointer && src.Class == VerifierPacketPointer &&
		src.OffsetKnown && src.Offset > 0 && int64(src.Offset) <= int64(pktBytes):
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
	return evalConstBranch(inst, &state.Regs, state.PacketValidatedBytes)
}

func evalConstBranch(inst asm.Instruction, regs *[11]RegAttr, pktBytes int32) (known bool, taken bool) {
	if known, taken := evalPacketBoundsBranch(inst, regs, pktBytes); known {
		return true, taken
	}
	dstAttr := regs[inst.Dst]
	var src uint64
	if inst.OpCode.Source() == asm.RegSource {
		srcAttr := regs[inst.Src]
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

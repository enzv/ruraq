// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package isa

import (
	"math/bits"
	"slices"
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

var (
	verToPtr = [...]PtrClass{
		VerifierScalar:           PtrScalar,
		VerifierStackPointer:     PtrStack,
		VerifierMapValuePointer:  PtrMapVal,
		VerifierContextPointer:   PtrCtx,
		VerifierUnknownPointer:   PtrUnknown,
		VerifierPacketPointer:    PtrPkt,
		VerifierPacketEndPointer: PtrPktEnd,
		VerifierBTFPointer:       PtrBTF,
		VerifierArenaPointer:     PtrArena,
	}
	ptrToVer = [...]VerifierPointerClass{
		PtrUninit:  VerifierScalar,
		PtrScalar:  VerifierScalar,
		PtrStack:   VerifierStackPointer,
		PtrMapVal:  VerifierMapValuePointer,
		PtrCtx:     VerifierContextPointer,
		PtrPkt:     VerifierPacketPointer,
		PtrPktEnd:  VerifierPacketEndPointer,
		PtrBTF:     VerifierBTFPointer,
		PtrArena:   VerifierArenaPointer,
		PtrUnknown: VerifierUnknownPointer,
	}
)

func isKnownPtrClass(c PtrClass) bool {
	return c >= PtrStack && c <= PtrArena
}

// StackByteState tracks initialization and provenance of a single BPF stack byte.
type StackByteState uint8

const (
	StackByteUninit StackByteState = iota
	StackByteZero
	StackByteScalar
	StackBytePtr
)

// packedStackState stores 2-bit StackByteState entries for up to
// MaxExtendedStackBytes (2048) stack bytes in 64 uint64 words:
// 00=Uninit, 01=Zero, 10=Scalar, 11=Ptr.
type packedStackState [MaxExtendedStackBytes / 32]uint64

const (
	packedStackLowMask  uint64 = 0x5555555555555555
	packedStackHighMask uint64 = 0xaaaaaaaaaaaaaaaa
)

func (s *packedStackState) get(idx int) StackByteState {
	return StackByteState((s[idx>>5] >> uint((idx&31)*2)) & 3)
}

func (s *packedStackState) set(idx int, st StackByteState) {
	w, sh := idx>>5, uint((idx&31)*2)
	s[w] = (s[w] &^ (uint64(3) << sh)) | (uint64(st&3) << sh)
}

func (s *packedStackState) setRange(start, sz int, st StackByteState) {
	end := min(start+sz, MaxExtendedStackBytes)
	for i := max(start, 0); i < end; i++ {
		s.set(i, st)
	}
}

// joinWith joins other into s byte-wise using the stack byte lattice
// (Uninit < Zero < Scalar < Ptr, i.e., per-lane 2-bit max) and reports
// whether s changed.
func (s *packedStackState) joinWith(other *packedStackState) bool {
	return s.joinWithLimit(other, len(s))
}

func (s *packedStackState) joinWithLimit(other *packedStackState, words int) bool {
	var changed bool
	for i := range min(words, len(s)) {
		a, b := s[i], other[i]
		if a == b {
			continue
		}
		a1, b1 := a>>1, b>>1
		r0 := ((a & packedStackLowMask) & (a1 | ^b1)) | ((b & packedStackLowMask) & (b1 | ^a1))
		if next := ((a | b) & packedStackHighMask) | r0; next != a {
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

func (k KnownBits) tnum() Tnum { return Tnum{Val: k.KnownOne, Mask: ^(k.KnownOne | k.KnownZero)} }

func kbFromTnum(t Tnum) KnownBits {
	return KnownBits{KnownZero: ^(t.Val | t.Mask), KnownOne: t.Val}
}

// KnownBitsConst returns exact KnownBits for the constant value v.
func KnownBitsConst(v uint64) KnownBits { return KnownBits{KnownZero: ^v, KnownOne: v} }

// IsUpper32Zero reports whether bits 32..63 are proven zero.
func (k KnownBits) IsUpper32Zero() bool { return (k.KnownZero >> 32) == 0xffffffff }

// Join returns the meet of k and other.
func (k KnownBits) Join(other KnownBits) KnownBits { return kbFromTnum(k.tnum().Union(other.tnum())) }

// ZeroExtend zeroes all bits at or above width.
func (k KnownBits) ZeroExtend(width uint) KnownBits {
	if width >= 64 {
		return k
	}
	hi := ^uint64(0) << width
	return KnownBits{KnownZero: (k.KnownZero &^ hi) | hi, KnownOne: k.KnownOne &^ hi}
}

// And returns the abstract bitwise AND of k and other.
func (k KnownBits) And(other KnownBits) KnownBits { return kbFromTnum(k.tnum().And(other.tnum())) }

// Or returns the abstract bitwise OR of k and other.
func (k KnownBits) Or(other KnownBits) KnownBits { return kbFromTnum(k.tnum().Or(other.tnum())) }

// Xor returns the abstract bitwise XOR of k and other.
func (k KnownBits) Xor(other KnownBits) KnownBits { return kbFromTnum(k.tnum().Xor(other.tnum())) }

// LSh returns the abstract left shift of k by shift bits.
func (k KnownBits) LSh(shift uint) KnownBits {
	if shift >= 64 {
		return KnownBitsConst(0)
	}
	return kbFromTnum(k.tnum().Lsh(uint8(shift)))
}

// RSh returns the abstract logical right shift of k by shift bits.
func (k KnownBits) RSh(shift uint) KnownBits {
	if shift >= 64 {
		return KnownBitsConst(0)
	}
	return kbFromTnum(k.tnum().Rsh(uint8(shift)))
}

// StackLiveMask represents byte-level liveness of up to a 2048-byte BPF stack
// frame with zero heap allocation. The zero value means no stack byte is live.
type StackLiveMask [MaxExtendedStackBytes / 64]uint64

func stackByteIndex(off int16) (int, bool) {
	idx := MaxExtendedStackBytes + int(off)
	return idx, idx >= 0 && idx < MaxExtendedStackBytes
}

// SetRange marks [off, off+size) as live.
func (m *StackLiveMask) SetRange(off int16, size int) {
	if start, ok := stackByteIndex(off); ok && size > 0 {
		for i := start; i < min(start+size, MaxExtendedStackBytes); i++ {
			m[i/64] |= 1 << uint(i%64)
		}
	}
}

// ClearRange marks [off, off+size) as dead.
func (m *StackLiveMask) ClearRange(off int16, size int) {
	if start, ok := stackByteIndex(off); ok && size > 0 {
		for i := start; i < min(start+size, MaxExtendedStackBytes); i++ {
			m[i/64] &^= 1 << uint(i%64)
		}
	}
}

// AnyInRange reports whether any byte in [off, off+size) is live.
func (m *StackLiveMask) AnyInRange(off int16, size int) bool {
	start, ok := stackByteIndex(off)
	if !ok || size <= 0 {
		return true
	}
	for i := start; i < min(start+size, MaxExtendedStackBytes); i++ {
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
		if next := m[i] | other[i]; next != m[i] {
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
// at a CFG point. Zero value (Count == 0) or Overflow means unknown.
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
	for _, v := range other.Vals[:other.Count] {
		if slices.Contains(out.Vals[:out.Count], v) {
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
func ScalarRegAttr() RegAttr { return valToReg(ValUnknownScalar()) }

// ConstScalarRegAttr returns an initialized constant scalar register attribute.
func ConstScalarRegAttr(v uint64) RegAttr { return valToReg(ValConst(v)) }

// PointerRegAttr returns an initialized pointer register attribute.
func PointerRegAttr(class VerifierPointerClass, offset int32, offsetKnown bool, align uint8) RegAttr {
	return RegAttr{
		Initialized: true,
		Class:       class,
		OffsetKnown: offsetKnown,
		Offset:      offset,
		Align:       max(align, 1),
	}
}

// IsPointer reports whether a holds a known pointer class.
func (a RegAttr) IsPointer() bool {
	return a.Initialized && isKnownPtrClass(verToPtr[a.Class])
}

func regToVal(a RegAttr) Val {
	if !a.Initialized {
		return Val{}
	}
	if a.Class == VerifierScalar {
		if a.ConstKnown {
			return ValConst(a.ConstVal)
		}
		v := Val{
			Class: PtrScalar, UMin: a.MinU, UMax: a.MaxU, SMin: a.MinS, SMax: a.MaxS,
			Bits: a.Bits.tnum(), VCount: 0xff,
		}
		if a.VSet.Count > 0 && a.VSet.Count <= 4 && !a.VSet.Overflow {
			v.VSet, v.VCount = a.VSet.Vals, a.VSet.Count
		}
		return v
	}
	var flags ValFlags
	if a.OffsetKnown {
		flags |= FlagOffsetKnown
	}
	v := ValPtr(verToPtr[a.Class], a.MapID, a.Offset, flags)
	v.Align = max(a.Align, 1)
	return v
}

func valToReg(v Val) RegAttr {
	if v.Class == PtrUninit {
		return RegAttr{}
	}
	if v.Class == PtrScalar {
		if c, ok := v.IsConst(); ok {
			return RegAttr{
				Initialized: true, Class: VerifierScalar,
				ConstKnown: true, ConstVal: c,
				VSet: FiniteValueSetConst(c), Bits: KnownBitsConst(c),
				MinU: c, MaxU: c, MinS: int64(c), MaxS: int64(c),
			}
		}
		vs := FiniteValueSet{Overflow: true}
		if v.VCount > 0 && v.VCount <= 4 {
			vs = FiniteValueSet{Vals: v.VSet, Count: v.VCount}
		}
		return RegAttr{
			Initialized: true, Class: VerifierScalar,
			VSet: vs, Bits: kbFromTnum(v.Bits),
			MinU: v.UMin, MaxU: v.UMax, MinS: v.SMin, MaxS: v.SMax,
		}
	}
	return RegAttr{
		Initialized: true, Class: ptrToVer[v.Class],
		MapID: v.ID, OffsetKnown: v.Flags&FlagOffsetKnown != 0,
		Offset: v.Off, Align: max(v.Align, 1),
	}
}

// JoinRegAttr joins two register attributes at a CFG merge point.
func JoinRegAttr(a, b RegAttr) RegAttr {
	joined, _ := regToVal(a).Join(regToVal(b), false)
	return valToReg(joined)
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

type iterSlotMask [MaxExtendedStackBytes / 8 / 64]uint64

func (m iterSlotMask) isEmpty() bool { return m == (iterSlotMask{}) }

func (m iterSlotMask) has(slot int) bool { return m[slot>>6]&(uint64(1)<<uint(slot&63)) != 0 }

func (m *iterSlotMask) set(slot int) { m[slot>>6] |= uint64(1) << uint(slot&63) }

func (m *iterSlotMask) clear(slot int) { m[slot>>6] &^= uint64(1) << uint(slot&63) }

func (m iterSlotMask) overlaps(other iterSlotMask) bool {
	for i := range m {
		if m[i]&other[i] != 0 {
			return true
		}
	}
	return false
}

type verifierWorkspace struct {
	succs        [][2]int
	succCount    []uint8
	cfgReachable []bool
	cfgQueue     []int
	vals         [][11]Val
	stacks       []packedStackState
	iterSlots    []iterSlotMask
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
	New: func() any { return new(verifierWorkspace) },
}

func (ws *verifierWorkspace) prepare(n int) {
	ws.succs = resetSlice(ws.succs, n)
	ws.succCount = resetSlice(ws.succCount, n)
	ws.cfgReachable = resetSlice(ws.cfgReachable, n)
	ws.cfgQueue = growSlice(ws.cfgQueue, n)
	ws.vals = resetSlice(ws.vals, n)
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

// VerifyOptions configures target-dependent verifier limits and ABI rules.
// Zero values fall back to portable defaults (MaxStackBytes=512, HasRegPairRet16=false).
type VerifyOptions struct {
	MaxStackBytes   int16
	HasRegPairRet16 bool
}

// VerifyOptionsForTarget derives VerifyOptions from target.
func VerifyOptionsForTarget(target Target) VerifyOptions {
	maxStack := target.MaxStackBytes
	if maxStack <= 0 {
		maxStack = MaxStackBytes
	}
	return VerifyOptions{
		MaxStackBytes:   maxStack,
		HasRegPairRet16: target.HasRegPairRet16,
	}
}

// VerifyEmitted runs abstract verification over an entry program instruction stream.
func VerifyEmitted(insns asm.Instructions, frameUsed int16) error {
	_, err := AnalyzeAndVerify(insns, frameUsed, true)
	return err
}

// VerifyEmittedForTarget runs abstract verification over an entry program under
// target's capabilities. Entry programs return a single scalar in R0, so
// HasRegPairRet16 is cleared for the entry exit check.
func VerifyEmittedForTarget(insns asm.Instructions, frameUsed int16, target Target) error {
	opts := VerifyOptionsForTarget(target)
	opts.HasRegPairRet16 = false
	_, err := AnalyzeAndVerifyWithOptions(insns, frameUsed, InitialVerifyRegs(true), opts)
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
		for r := asm.R1; r <= asm.R9; r++ {
			regs[r] = RegAttr{Initialized: true, Class: VerifierUnknownPointer, Align: 1}
		}
	}
	return regs
}

// AnalyzeAndVerify runs a declarative fixed-point verifier and backward
// register/stack liveness pass over insns, producing per-instruction attributes.
func AnalyzeAndVerify(insns asm.Instructions, frameUsed int16, entry bool) ([]InsnAttr, error) {
	return AnalyzeAndVerifyWithInit(insns, frameUsed, InitialVerifyRegs(entry))
}

// AnalyzeAndVerifyWithInit runs AnalyzeAndVerify starting from initRegs at PC 0.
func AnalyzeAndVerifyWithInit(insns asm.Instructions, frameUsed int16, initRegs [11]RegAttr) ([]InsnAttr, error) {
	return AnalyzeAndVerifyWithOptions(insns, frameUsed, initRegs, VerifyOptionsForTarget(Current))
}

// AnalyzeAndVerifyWithOptions runs AnalyzeAndVerifyWithInit under target opts.
func AnalyzeAndVerifyWithOptions(insns asm.Instructions, frameUsed int16, initRegs [11]RegAttr, opts VerifyOptions) ([]InsnAttr, error) {
	maxStack := int(opts.MaxStackBytes)
	if maxStack <= 0 {
		maxStack = MaxStackBytes
	}
	if maxStack > MaxExtendedStackBytes {
		return nil, diag.Errorf("pre-emit: configured max stack %d exceeds %d bytes", maxStack, MaxExtendedStackBytes)
	}
	if int(frameUsed) > maxStack {
		return nil, diag.Errorf("pre-emit: stack frame %d exceeds %d bytes", frameUsed, maxStack)
	}
	n := len(insns)
	if n == 0 {
		return nil, nil
	}

	var symbols map[string]int
	for i := range insns {
		if sym := insns[i].Symbol(); sym != "" {
			if symbols == nil {
				symbols = make(map[string]int)
			}
			symbols[sym] = i
		}
	}

	ws, ok := verifierWorkspacePool.Get().(*verifierWorkspace)
	if !ok {
		ws = new(verifierWorkspace)
	}
	ws.prepare(n)
	defer verifierWorkspacePool.Put(ws)

	rawPos := make([]int, n)
	rawIdx := make(map[int]int, n)
	for i, w := 0, 0; i < n; i++ {
		rawPos[i] = w
		rawIdx[w] = i
		w += int(insns[i].Width())
	}

	// Build CFG successors and validate jump targets.
	succs, succCount := ws.succs, ws.succCount
	for i, inst := range insns {
		eff := Current.Instructions.Effect(inst)
		if eff.IsExit {
			continue
		}
		if eff.IsJump || eff.IsBranch {
			off := int(inst.Offset)
			if inst.OpCode.Class() == asm.Jump32Class && inst.OpCode.JumpOp() == asm.Ja {
				off = int(int32(inst.Constant))
			}
			target := i + 1 + off
			if ref := inst.Reference(); ref != "" {
				idx, found := symbols[ref]
				if !found {
					return nil, diag.Errorf("pre-emit: insn %d jumps to undefined label %q", i, ref)
				}
				target = idx
			} else if idx, ok := rawIdx[rawPos[i]+int(inst.Width())+off]; ok {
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

	// Syntactic reachability from PC 0.
	cfgReachable, cfgQueue := ws.cfgReachable, ws.cfgQueue
	cfgReachable[0] = true
	cfgQueue[0] = 0
	for head, tail := 0, 1; head < tail; head++ {
		pc := cfgQueue[head]
		for s := range succCount[pc] {
			if target := succs[pc][s]; !cfgReachable[target] {
				cfgReachable[target] = true
				cfgQueue[tail] = target
				tail++
			}
		}
	}
	for i, inst := range insns {
		if !cfgReachable[i] {
			return nil, diag.Errorf("pre-emit: unreachable insn %d (%v)", i, inst)
		}
	}

	// Forward fixed-point abstract interpretation on isa.Val.
	attrs := make([]InsnAttr, n)
	vals := ws.vals
	stacks, iterSlots := ws.stacks, ws.iterSlots
	visited, visitCount := ws.visited, ws.visitCount
	inQueue, queue := ws.inQueue, ws.queue

	qHead, qTail, qCount := 0, 0, 0
	enqueue := func(pc int) {
		if !inQueue[pc] {
			inQueue[pc] = true
			queue[qTail] = pc
			if qTail++; qTail == n {
				qTail = 0
			}
			qCount++
		}
	}

	for r := range 11 {
		vals[0][r] = regToVal(initRegs[r])
	}
	visited[0] = true
	enqueue(0)

	for qCount > 0 {
		pc := queue[qHead]
		if qHead++; qHead == n {
			qHead = 0
		}
		qCount--
		inQueue[pc] = false

		nextRegs := vals[pc]
		nextStack := stacks[pc]
		nextPkt := attrs[pc].PacketValidatedBytes
		nextIter := iterSlots[pc]
		inst := insns[pc]
		if err := stepVerifyInsn(pc, inst, &nextRegs, &nextStack, &nextPkt, &nextIter, maxStack, opts.HasRegPairRet16); err != nil {
			return nil, err
		}

		eff := Current.Instructions.Effect(inst)
		isCond := eff.IsBranch && succCount[pc] == 2
		pktKnown, pktTaken := false, false
		if isCond {
			pktKnown, pktTaken = evalPacketBoundsBranchVals(inst, &vals[pc], attrs[pc].PacketValidatedBytes)
		}

		for s := range succCount[pc] {
			taken := s == 0
			if pktKnown && taken != pktTaken {
				continue
			}
			edgeRegs := nextRegs
			edgePkt := nextPkt
			if isCond {
				rhs := ValConst(uint64(int64(int32(inst.Constant))))
				if inst.OpCode.Source() == asm.RegSource {
					rhs = edgeRegs[inst.Src]
				}
				nl, nr, feasible := RefineBranch(inst.OpCode.JumpOp(), inst.OpCode.Class() == asm.Jump32Class, taken, edgeRegs[inst.Dst], rhs)
				if !feasible {
					continue
				}
				edgeRegs[inst.Dst] = nl
				if inst.OpCode.Source() == asm.RegSource {
					edgeRegs[inst.Src] = nr
				}
				edgePkt = narrowPacketBoundsVals(inst, &vals[pc], attrs[pc].PacketValidatedBytes, taken)
			}

			target := succs[pc][s]
			if !visited[target] {
				vals[target] = edgeRegs
				stacks[target] = nextStack
				iterSlots[target] = nextIter
				attrs[target].PacketValidatedBytes = edgePkt
				visited[target] = true
				visitCount[target] = 1
				enqueue(target)
				continue
			}
			if iterSlots[target] != nextIter {
				return nil, diag.Errorf("pre-emit: mismatched bpf_iter_num state across CFG join at insn %d (have %#x, incoming %#x)", target, iterSlots[target], nextIter)
			}
			changed := false
			widen := visitCount[target] >= 3
			for r := range 11 {
				if joined, ch := vals[target][r].Join(edgeRegs[r], widen); ch {
					vals[target][r] = joined
					changed = true
				}
			}
			if stacks[target].joinWithLimit(&nextStack, (maxStack+31)/32) {
				changed = true
			}
			if edgePkt < attrs[target].PacketValidatedBytes {
				attrs[target].PacketValidatedBytes = edgePkt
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

	// Materialize RegAttr snapshots and verify stack reads over feasible states.
	for pc, inst := range insns {
		if !visited[pc] {
			continue
		}
		for r := range 11 {
			attrs[pc].Regs[r] = valToReg(vals[pc][r])
		}
		if inst.OpCode.Class() == asm.LdXClass {
			src := vals[pc][inst.Src]
			if src.Class == PtrStack && src.Flags&FlagOffsetKnown != 0 {
				sz := int(Current.Instructions.Effect(inst).MemSize)
				off := src.Off + int32(inst.Offset)
				base := maxStack + int(off)
				for i := range sz {
					if stacks[pc].get(base+i) == StackByteUninit {
						return nil, diag.Errorf("pre-emit: insn %d (%v) reads uninitialized stack byte at offset %d", pc, inst, int(off)+i)
					}
				}
			}
		}
	}

	// Backward register liveness, 32-bit high-half demand, and stack liveness.
	exitMask := uint16(0)
	if initRegs[asm.R6].Initialized {
		exitMask = RegMaskBit(asm.R6) | RegMaskBit(asm.R7) | RegMaskBit(asm.R8) | RegMaskBit(asm.R9)
	}
	if opts.HasRegPairRet16 {
		exitMask |= RegMaskBit(asm.R2)
	}
	liveIn, liveOut := ws.liveIn, ws.liveOut
	needIn, needOut := ws.needHighIn, ws.needHighOut
	for changed := true; changed; {
		changed = false
		for i := n - 1; i >= 0; i-- {
			var out, hOut uint16
			for s := range succCount[i] {
				t := succs[i][s]
				out |= liveIn[t]
				hOut |= needIn[t]
			}
			inst := insns[i]
			eff := Current.Instructions.Effect(inst)
			rm := InsnReadMask(inst)
			var readsHigh uint16
			switch inst.OpCode.Class() {
			case asm.ALUClass, asm.Jump32Class:
			case asm.StXClass:
				readsHigh = RegMaskBit(inst.Dst)
				if inst.OpCode.Size() == asm.DWord || eff.IsAtomic {
					readsHigh |= RegMaskBit(inst.Src)
				}
			default:
				readsHigh = rm
			}
			if exitMask != 0 && eff.IsExit {
				rm |= exitMask
				readsHigh |= exitMask
			}
			wm := InsnWriteMask(inst)
			in := rm | (out &^ wm)
			hIn := readsHigh | (hOut &^ wm)
			if out != liveOut[i] || in != liveIn[i] || hOut != needOut[i] || hIn != needIn[i] {
				liveOut[i], liveIn[i] = out, in
				needOut[i], needIn[i] = hOut, hIn
				changed = true
			}
		}
	}
	for i := range n {
		attrs[i].LiveOutRegs = liveOut[i]
		attrs[i].NeedHigh32 = needOut[i]
	}

	stackLiveIn, stackLiveOut := ws.stackLiveIn, ws.stackLiveOut
	for changed := true; changed; {
		changed = false
		for i := n - 1; i >= 0; i-- {
			var out StackLiveMask
			for s := range succCount[i] {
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
				} else if !inst.IsBuiltinCall() || ClassifyHelperEffect(asm.BuiltinFunc(inst.Constant)) != HelperPure {
					for r := asm.R1; r <= asm.R5; r++ {
						if c := vals[i][r].Class; c == PtrStack || c == PtrUnknown {
							in.SetAll()
							break
						}
					}
				}
			case eff.IsMemoryStore && !eff.IsAtomic:
				dst := vals[i][inst.Dst]
				if inst.Dst == asm.R10 {
					in.ClearRange(inst.Offset, int(eff.MemSize))
				} else if dst.Class == PtrStack && dst.Flags&FlagOffsetKnown != 0 {
					if off := dst.Off + int32(inst.Offset); off >= -int32(maxStack) && off < 0 {
						in.ClearRange(int16(off), int(eff.MemSize))
					}
				}
			case eff.IsMemoryLoad:
				srcReg := inst.Src
				if eff.IsAtomic {
					srcReg = inst.Dst
				}
				src := vals[i][srcReg]
				if srcReg == asm.R10 {
					in.SetRange(inst.Offset, int(eff.MemSize))
				} else if src.Class == PtrStack {
					if off := src.Off + int32(inst.Offset); src.Flags&FlagOffsetKnown != 0 && off >= -int32(maxStack) && off < 0 {
						in.SetRange(int16(off), int(eff.MemSize))
					} else {
						in.SetAll()
					}
				} else if src.Class == PtrUnknown {
					in.SetAll()
				}
			}
			if out != stackLiveOut[i] || in != stackLiveIn[i] {
				stackLiveOut[i], stackLiveIn[i] = out, in
				changed = true
			}
		}
	}
	for i := range n {
		attrs[i].LiveOutStack = stackLiveOut[i]
	}
	return attrs, nil
}

func iterNumSlotIndex(off int32, maxStack int) (int, bool) {
	if off < -int32(maxStack) || off > -8 || off%8 != 0 {
		return 0, false
	}
	return int((-off - 8) / 8), true
}

func iterNumOverlapMask(off, sz int32, maxStack int) iterSlotMask {
	var mask iterSlotMask
	if sz <= 0 || off < -int32(maxStack) || off+sz > 0 {
		return mask
	}
	for s := (-off - sz) / 8; s <= (-off-1)/8; s++ {
		mask.set(int(s))
	}
	return mask
}

func checkIterNumArg(pc int, inst asm.Instruction, arg Val, op string, maxStack int) (int, error) {
	if arg.Class != PtrStack || arg.Flags&FlagOffsetKnown == 0 {
		return 0, diag.Errorf("pre-emit: insn %d (%v) passes non-stack pointer to %s", pc, inst, op)
	}
	slot, ok := iterNumSlotIndex(arg.Off, maxStack)
	if !ok {
		return 0, diag.Errorf("pre-emit: insn %d (%v) passes invalid or unaligned bpf_iter_num stack slot %d", pc, inst, arg.Off)
	}
	return slot, nil
}

func checkStackAccess(pc int, inst asm.Instruction, off, sz int32, iterSlots iterSlotMask, maxStack int, write bool) error {
	if off < -int32(maxStack) || off+sz > 0 {
		return diag.Errorf("pre-emit: insn %d (%v) accesses out-of-range stack offset %d", pc, inst, off)
	}
	if sz > 1 && off%sz != 0 {
		op := "load"
		if write {
			op = "store"
		}
		return diag.Errorf("pre-emit: insn %d (%v) misaligned stack %s off %d size %d", pc, inst, op, off, sz)
	}
	if !iterSlots.isEmpty() && iterSlots.overlaps(iterNumOverlapMask(off, sz, maxStack)) {
		op := "accesses"
		if write {
			op = "overwrites"
		}
		return diag.Errorf("pre-emit: insn %d (%v) %s active bpf_iter_num slot at stack offset %d", pc, inst, op, off)
	}
	return nil
}

const (
	dynptrDerivedIDBit  uint32 = 1 << 31
	nonOwningGraphIDBit uint32 = 1 << 30
)

func invalidateNonOwningGraphRefs(regs *[11]Val) {
	for r := asm.R0; r <= asm.R9; r++ {
		if regs[r].Class == PtrBTF && regs[r].ID&nonOwningGraphIDBit != 0 {
			regs[r] = Val{}
		}
	}
}

func kfuncTrustedNonNullArgMask(name string) uint8 {
	switch name {
	case "bpf_task_acquire", "bpf_task_release",
		"bpf_cgroup_acquire", "bpf_cgroup_release",
		"bpf_sock_destroy",
		"bpf_cpumask_acquire", "bpf_cpumask_release",
		"bpf_cpumask_setall", "bpf_cpumask_clear",
		"bpf_cpumask_empty", "bpf_cpumask_full",
		"bpf_cpumask_any_distribute", "bpf_cpumask_first",
		"bpf_cpumask_first_zero", "bpf_cpumask_weight",
		"bpf_refcount_acquire_impl":
		return 1 << 0 // R1
	case "bpf_task_under_cgroup",
		"bpf_cpumask_equal", "bpf_cpumask_intersects",
		"bpf_cpumask_subset", "bpf_cpumask_copy",
		"bpf_cpumask_any_and_distribute", "bpf_cpumask_first_and":
		return (1 << 0) | (1 << 1) // R1, R2
	case "bpf_cpumask_set_cpu", "bpf_cpumask_clear_cpu",
		"bpf_cpumask_test_cpu", "bpf_cpumask_test_and_set_cpu",
		"bpf_cpumask_test_and_clear_cpu",
		"bpf_rbtree_add_impl", "bpf_rbtree_remove",
		"bpf_list_push_front_impl", "bpf_list_push_back_impl":
		return 1 << 1 // R2
	case "bpf_cpumask_and", "bpf_cpumask_or", "bpf_cpumask_xor":
		return (1 << 0) | (1 << 1) | (1 << 2) // R1, R2, R3
	default:
		return 0
	}
}

func invalidateDynptrSlices(regs *[11]Val, startByte, size int) {
	endByte := startByte + size
	for r := asm.R0; r <= asm.R9; r++ {
		if regs[r].Class != PtrBTF || regs[r].ID&dynptrDerivedIDBit == 0 {
			continue
		}
		slotStart := int(regs[r].ID &^ dynptrDerivedIDBit)
		slotEnd := slotStart + 16
		if startByte < slotEnd && endByte > slotStart {
			regs[r] = Val{}
		}
	}
}

func stepVerifyInsn(pc int, inst asm.Instruction, regs *[11]Val, stack *packedStackState, pktBytes *int32, iterSlots *iterSlotMask, maxStack int, hasRegPairRet16 bool) error {
	op := inst.OpCode
	class := op.Class()
	eff := Current.Instructions.Effect(inst)

	if eff.WritesDst && inst.Dst == asm.R10 {
		return diag.Errorf("pre-emit: insn %d (%v) writes read-only frame pointer R10", pc, inst)
	}
	if eff.ReadsDst && inst.Dst <= asm.R10 && regs[inst.Dst].Class == PtrUninit {
		return diag.Errorf("pre-emit: insn %d (%v) reads uninitialized register %s", pc, inst, inst.Dst)
	}
	if eff.ReadsSrc && inst.Src <= asm.R10 && regs[inst.Src].Class == PtrUninit {
		return diag.Errorf("pre-emit: insn %d (%v) reads uninitialized register %s", pc, inst, inst.Src)
	}

	switch class {
	case asm.ALUClass, asm.ALU64Class:
		alu, is32 := op.ALUOp(), class == asm.ALUClass
		var rhs Val
		if op.Source() == asm.ImmSource {
			if alu == asm.Swap {
				rhs = ValConst(uint64(inst.Constant))
			} else if is32 && alu == asm.Mov {
				rhs = ValConst(uint64(uint32(inst.Constant)))
			} else {
				rhs = ValConst(uint64(int64(int32(inst.Constant))))
			}
		} else if eff.ReadsSrc {
			rhs = regs[inst.Src]
		}
		isMovLike := alu == asm.Mov || alu == asm.MovSX8 || alu == asm.MovSX16 || alu == asm.MovSX32
		if is32 {
			if isMovLike && op.Source() == asm.RegSource && isKnownPtrClass(rhs.Class) {
				return diag.Errorf("pre-emit: insn %d (%v) performs 32-bit ALU on pointer %s", pc, inst, inst.Src)
			}
			if !isMovLike && isKnownPtrClass(regs[inst.Dst].Class) {
				return diag.Errorf("pre-emit: insn %d (%v) performs 32-bit ALU on pointer %s", pc, inst, inst.Dst)
			}
		}
		if (alu == asm.MovSX8 || alu == asm.MovSX16 || alu == asm.MovSX32) && op.Source() == asm.RegSource {
			if isKnownPtrClass(rhs.Class) {
				return diag.Errorf("pre-emit: insn %d (%v) performs sign-extending move on pointer %s", pc, inst, inst.Src)
			}
			if rhs.Class == PtrUnknown {
				if is32 {
					regs[inst.Dst] = ValRange(0, u32, 0, int64(u32))
				} else {
					regs[inst.Dst] = ValUnknownScalar()
				}
				return nil
			}
		}
		dst := regs[inst.Dst]
		if !isMovLike && (dst.Class == PtrUnknown || op.Source() == asm.RegSource && rhs.Class == PtrUnknown) {
			if !is32 && (alu == asm.Add || alu == asm.Sub) {
				if alu == asm.Sub && op.Source() == asm.RegSource && rhs.Class >= PtrStack {
					regs[inst.Dst] = ValUnknownScalar()
				} else if dst.Class == PtrUnknown || alu == asm.Add {
					v := ValPtr(PtrUnknown, 0, 0, 0)
					v.Align = 1
					regs[inst.Dst] = v
				} else {
					regs[inst.Dst] = ValUnknownScalar()
				}
				return nil
			}
			if is32 {
				regs[inst.Dst] = ValRange(0, u32, 0, int64(u32))
			} else {
				regs[inst.Dst] = ValUnknownScalar()
			}
			return nil
		}
		if !isMovLike && isKnownPtrClass(dst.Class) {
			if alu != asm.Add && alu != asm.Sub {
				return diag.Errorf("pre-emit: insn %d (%v) performs disallowed pointer arithmetic %s on %s", pc, inst, alu, inst.Dst)
			}
			if alu == asm.Sub && op.Source() == asm.RegSource && isKnownPtrClass(rhs.Class) {
				regs[inst.Dst] = ValUnknownScalar()
				return nil
			}
			res, err := dst.ALU(alu, rhs, false)
			if err != nil {
				return diag.Errorf("pre-emit: insn %d (%v) performs disallowed pointer arithmetic %s on %s", pc, inst, alu, inst.Dst)
			}
			if res.Flags&FlagOffsetKnown != 0 {
				res.Align = AlignAfterAdd(dst.Align, int64(res.Off)-int64(dst.Off))
			} else {
				res.Align = 1
			}
			regs[inst.Dst] = res
			return nil
		}
		if (alu == asm.Div || alu == asm.Mod || alu == asm.SDiv || alu == asm.SMod) && rhs.Class == PtrScalar && rhs.UMin == 0 {
			if c, ok := rhs.IsConst(); ok && c == 0 {
				regs[inst.Dst] = ValConst(0)
			} else if is32 {
				regs[inst.Dst] = ValRange(0, u32, 0, int64(u32))
			} else {
				regs[inst.Dst] = ValUnknownScalar()
			}
			return nil
		}
		res, err := dst.ALU(alu, rhs, is32)
		if err != nil {
			return diag.Errorf("pre-emit: insn %d (%v) disallowed ALU %s: %v", pc, inst, alu, err)
		}
		regs[inst.Dst] = res
		return nil

	case asm.LdClass:
		if inst.IsLoadFromMap() || inst.Src == asm.PseudoMapValue {
			v := ValPtr(PtrMapVal, 0, 0, FlagOffsetKnown)
			v.Align = 8
			regs[inst.Dst] = v
		} else if inst.IsFunctionReference() && inst.Src == asm.PseudoFunc {
			v := ValPtr(PtrUnknown, 0, 0, FlagOffsetKnown)
			v.Align = 8
			regs[inst.Dst] = v
		} else {
			regs[inst.Dst] = ValConst(uint64(inst.Constant))
		}
		return nil

	case asm.LdXClass:
		sz := int32(eff.MemSize)
		src := regs[inst.Src]
		if src.Class == PtrStack && src.Flags&FlagOffsetKnown != 0 {
			off := src.Off + int32(inst.Offset)
			if err := checkStackAccess(pc, inst, off, sz, *iterSlots, maxStack, false); err != nil {
				return err
			}
			base := maxStack + int(off)
			isPtr, allZero := sz == 8, true
			for i := range int(sz) {
				st := stack.get(base + i)
				isPtr = isPtr && st == StackBytePtr
				allZero = allZero && st == StackByteZero
			}
			if allZero {
				regs[inst.Dst] = ValConst(0)
			} else if isPtr {
				v := ValPtr(PtrUnknown, 0, 0, 0)
				v.Align = 1
				regs[inst.Dst] = v
			} else if sz < 8 {
				if op.Mode() == asm.MemSXMode {
					half := int64(1) << uint(sz*8-1)
					regs[inst.Dst] = ValRange(0, maxUint64, -half, half-1)
				} else {
					lim := (uint64(1) << uint(sz*8)) - 1
					regs[inst.Dst] = ValRange(0, lim, 0, int64(lim))
				}
			} else {
				regs[inst.Dst] = ValUnknownScalar()
			}
			return nil
		}
		if src.Class == PtrCtx && src.Flags&FlagOffsetKnown != 0 && sz > 1 {
			if off := src.Off + int32(inst.Offset); off%sz != 0 {
				return diag.Errorf("pre-emit: insn %d (%v) misaligned context load off %d size %d", pc, inst, off, sz)
			}
		}
		if src.Class == PtrCtx && op.Mode() == asm.MemSXMode && sz == 4 && src.Flags&FlagOffsetKnown != 0 {
			if off := src.Off + int32(inst.Offset); off <= 8 {
				return diag.Errorf("pre-emit: insn %d (%v) sign-extending load of packet pointer field at ctx offset %d is disallowed", pc, inst, off)
			}
		}
		if src.Class == PtrCtx && sz < 4 && src.Flags&FlagOffsetKnown != 0 {
			if off := src.Off + int32(inst.Offset); off >= 0 && off < 8 {
				return diag.Errorf("pre-emit: insn %d (%v) narrow %d-byte load of pointer context field at offset %d is disallowed", pc, inst, sz, off)
			}
		}
		if sz == 8 {
			v := ValPtr(PtrUnknown, 0, 0, 0)
			v.Align = 1
			regs[inst.Dst] = v
		} else if op.Mode() == asm.MemSXMode {
			half := int64(1) << uint(sz*8-1)
			regs[inst.Dst] = ValRange(0, maxUint64, -half, half-1)
		} else {
			lim := (uint64(1) << uint(sz*8)) - 1
			regs[inst.Dst] = ValRange(0, lim, 0, int64(lim))
		}
		return nil

	case asm.StClass, asm.StXClass:
		sz := int32(eff.MemSize)
		if IsLoadAcq(inst) {
			src := regs[inst.Src]
			if src.Class == PtrStack && src.Flags&FlagOffsetKnown != 0 {
				off := src.Off + int32(inst.Offset)
				if err := checkStackAccess(pc, inst, off, sz, *iterSlots, maxStack, false); err != nil {
					return err
				}
			}
			if sz < 8 {
				lim := (uint64(1) << uint(sz*8)) - 1
				regs[inst.Dst] = ValRange(0, lim, 0, int64(lim))
			} else {
				regs[inst.Dst] = ValUnknownScalar()
			}
			return nil
		}
		dst := regs[inst.Dst]
		if class == asm.StClass && dst.Class == PtrCtx {
			return diag.Errorf("pre-emit: insn %d (%v) uses StoreImm on context pointer %s", pc, inst, inst.Dst)
		}
		if dst.Class == PtrCtx && dst.Flags&FlagOffsetKnown != 0 && sz > 1 {
			if off := dst.Off + int32(inst.Offset); off%sz != 0 {
				return diag.Errorf("pre-emit: insn %d (%v) misaligned context store off %d size %d", pc, inst, off, sz)
			}
		}
		if dst.Class == PtrStack && dst.Flags&FlagOffsetKnown != 0 {
			off := dst.Off + int32(inst.Offset)
			if err := checkStackAccess(pc, inst, off, sz, *iterSlots, maxStack, true); err != nil {
				return err
			}
			byteState := StackByteScalar
			if class == asm.StClass && inst.Constant == 0 {
				byteState = StackByteZero
			} else if class == asm.StXClass {
				src := regs[inst.Src]
				if c, ok := src.IsConst(); ok && c == 0 {
					byteState = StackByteZero
				} else if src.Class >= PtrStack {
					byteState = StackBytePtr
				}
			}
			stack.setRange(maxStack+int(off), int(sz), byteState)
			invalidateDynptrSlices(regs, maxStack+int(off), int(sz))
		}
		if eff.WritesSrc {
			regs[inst.Src] = ValUnknownScalar()
		}
		if eff.WritesR0 {
			regs[asm.R0] = ValUnknownScalar()
		}
		return nil

	case asm.JumpClass, asm.Jump32Class:
		if op.JumpOp() == asm.JCOND {
			return nil
		}
		if eff.IsCall {
			if inst.IsKfuncCall() {
				ref := inst.Reference()
				if mask := kfuncTrustedNonNullArgMask(ref); mask != 0 {
					for argIdx := range uint8(5) {
						if mask&(1<<argIdx) == 0 {
							continue
						}
						reg := asm.R1 + asm.Register(argIdx)
						if c, ok := regs[reg].IsConst(); ok && c == 0 {
							return diag.Errorf("pre-emit: insn %d (%v) passes nil to non-nullable trusted kfunc %s arg %s", pc, inst, ref, reg)
						}
					}
				}
				switch ref {
				case "bpf_refcount_acquire_impl":
					if arg := regs[asm.R1]; arg.Flags&FlagOffsetKnown != 0 && arg.Off != 0 {
						return diag.Errorf("pre-emit: insn %d (%v) passes non-zero offset %d to bpf_refcount_acquire_impl", pc, inst, arg.Off)
					}
					for r := asm.R1; r <= asm.R5; r++ {
						regs[r] = Val{}
					}
					v := ValPtr(PtrBTF, 0, 0, FlagOffsetKnown)
					v.Align = 8
					regs[asm.R0] = v
					return nil
				case "bpf_rbtree_first":
					for r := asm.R1; r <= asm.R5; r++ {
						regs[r] = Val{}
					}
					v := ValPtr(PtrBTF, nonOwningGraphIDBit|1, 0, FlagOffsetKnown)
					v.Align = 8
					regs[asm.R0] = v
					return nil
				case "bpf_iter_num_new":
					slot, err := checkIterNumArg(pc, inst, regs[asm.R1], ref, maxStack)
					if err != nil {
						return err
					}
					if regs[asm.R2].Class == PtrUninit || regs[asm.R3].Class == PtrUninit {
						return diag.Errorf("pre-emit: insn %d (%v) calls bpf_iter_num_new with uninitialized start or end register", pc, inst)
					}
					if iterSlots.has(slot) {
						return diag.Errorf("pre-emit: insn %d (%v) re-initializes active bpf_iter_num slot at stack offset %d", pc, inst, regs[asm.R1].Off)
					}
					iterSlots.set(slot)
					stack.setRange(maxStack+int(regs[asm.R1].Off), 8, StackByteScalar)
					for r := asm.R1; r <= asm.R5; r++ {
						regs[r] = Val{}
					}
					regs[asm.R0] = ValUnknownScalar()
					return nil
				case "bpf_iter_num_next":
					slot, err := checkIterNumArg(pc, inst, regs[asm.R1], ref, maxStack)
					if err != nil {
						return err
					}
					if !iterSlots.has(slot) {
						return diag.Errorf("pre-emit: insn %d (%v) advances uninitialized bpf_iter_num slot at stack offset %d", pc, inst, regs[asm.R1].Off)
					}
					for r := asm.R1; r <= asm.R5; r++ {
						regs[r] = Val{}
					}
					v := ValPtr(PtrBTF, 0, 0, FlagOffsetKnown)
					v.Align = 4
					regs[asm.R0] = v
					return nil
				case "bpf_dynptr_slice", "bpf_dynptr_slice_rdwr":
					var derivedID uint32
					if arg := regs[asm.R1]; arg.Class == PtrStack && arg.Flags&FlagOffsetKnown != 0 {
						if pos := maxStack + int(arg.Off); pos >= 0 && pos < maxStack {
							derivedID = dynptrDerivedIDBit | uint32(pos)
						}
					}
					for r := asm.R1; r <= asm.R5; r++ {
						regs[r] = Val{}
					}
					v := ValPtr(PtrBTF, derivedID, 0, FlagOffsetKnown)
					v.Align = 1
					regs[asm.R0] = v
					return nil
				case "bpf_dynptr_file_discard":
					if arg := regs[asm.R1]; arg.Class == PtrStack && arg.Flags&FlagOffsetKnown != 0 {
						if pos := maxStack + int(arg.Off); pos >= 0 && pos < maxStack {
							invalidateDynptrSlices(regs, pos, 16)
						}
					}
					for r := asm.R1; r <= asm.R5; r++ {
						regs[r] = Val{}
					}
					regs[asm.R0] = ValUnknownScalar()
					return nil
				case "bpf_dynptr_from_xdp", "bpf_dynptr_from_skb", "bpf_dynptr_from_file":
					if arg := regs[asm.R3]; arg.Class == PtrStack && arg.Flags&FlagOffsetKnown != 0 {
						if pos := maxStack + int(arg.Off); pos >= 0 && pos < maxStack {
							invalidateDynptrSlices(regs, pos, 16)
							stack.setRange(pos, min(16, maxStack-pos), StackByteScalar)
						}
					}
					for r := asm.R1; r <= asm.R5; r++ {
						regs[r] = Val{}
					}
					regs[asm.R0] = ValUnknownScalar()
					return nil
				case "bpf_iter_num_destroy":
					slot, err := checkIterNumArg(pc, inst, regs[asm.R1], ref, maxStack)
					if err != nil {
						return err
					}
					if !iterSlots.has(slot) {
						return diag.Errorf("pre-emit: insn %d (%v) destroys uninitialized bpf_iter_num slot at stack offset %d", pc, inst, regs[asm.R1].Off)
					}
					iterSlots.clear(slot)
					stack.setRange(maxStack+int(regs[asm.R1].Off), 8, StackByteScalar)
					for r := asm.R0; r <= asm.R5; r++ {
						regs[r] = Val{}
					}
					return nil
				}
			}
			for r := asm.R1; r <= asm.R5; r++ {
				if arg := regs[r]; arg.Class == PtrStack || arg.Class == PtrUnknown {
					start := 0
					if arg.Class == PtrStack && arg.Flags&FlagOffsetKnown != 0 {
						if pos := maxStack + int(arg.Off); pos >= 0 && pos < maxStack {
							start = pos
						}
					}
					for i := start; i < maxStack; i++ {
						if st := stack.get(i); st == StackByteUninit || st == StackByteZero {
							stack.set(i, StackByteScalar)
						}
					}
				}
			}
			for r := asm.R1; r <= asm.R5; r++ {
				regs[r] = Val{}
			}
			if inst.IsBuiltinCall() {
				fn := asm.BuiltinFunc(inst.Constant)
				if HelperInvalidatesPacketPointers(fn) || fn == asm.FnTailCall {
					*pktBytes = 0
				}
				switch fn {
				case asm.FnMapLookupElem, asm.FnRingbufReserve, asm.FnMapLookupPercpuElem:
					v := ValPtr(PtrMapVal, 0, 0, FlagOffsetKnown)
					v.Align = 8
					regs[asm.R0] = v
				case asm.FnGetSmpProcessorId:
					regs[asm.R0] = ValRange(0, 1023, 0, 1023)
				case asm.FnSpinUnlock:
					invalidateNonOwningGraphRefs(regs)
					regs[asm.R0] = ValUnknownScalar()
				default:
					regs[asm.R0] = ValUnknownScalar()
				}
			} else {
				// Ordinary subprogram calls and kfuncs may invalidate packet pointers
				// (e.g. via bpf_xdp_adjust_head / bpf_skb_pull_data).
				*pktBytes = 0
				v := ValPtr(PtrUnknown, 0, 0, 0)
				v.Align = 1
				regs[asm.R0] = v
				if hasRegPairRet16 {
					regs[asm.R2] = v
				}
			}
			return nil
		}
		if eff.IsExit {
			if !iterSlots.isEmpty() {
				return diag.Errorf("pre-emit: insn %d (%v) exits with unreleased bpf_iter_num slot", pc, inst)
			}
			if regs[asm.R0].Class == PtrUninit {
				return diag.Errorf("pre-emit: insn %d (%v) exits with uninitialized R0", pc, inst)
			}
			if hasRegPairRet16 && regs[asm.R2].Class == PtrUninit {
				return diag.Errorf("pre-emit: insn %d (%v) exits with uninitialized R2 for 16-byte return pair", pc, inst)
			}
		}
	}
	return nil
}

func packetBoundCheck(inst asm.Instruction, regs *[11]Val) (pktOff int32, takenProves, ok bool) {
	if inst.OpCode.Class() != asm.JumpClass || inst.OpCode.Source() != asm.RegSource {
		return 0, false, false
	}
	dst, src, op := regs[inst.Dst], regs[inst.Src], inst.OpCode.JumpOp()
	switch {
	case dst.Class == PtrPkt && dst.Flags&FlagOffsetKnown != 0 && dst.Off > 0 && src.Class == PtrPktEnd:
		if op == asm.JGT || op == asm.JLE {
			return dst.Off, op == asm.JLE, true
		}
	case dst.Class == PtrPktEnd && src.Class == PtrPkt && src.Flags&FlagOffsetKnown != 0 && src.Off > 0:
		if op == asm.JLT || op == asm.JGE {
			return src.Off, op == asm.JGE, true
		}
	}
	return 0, false, false
}

func narrowPacketBoundsVals(inst asm.Instruction, regs *[11]Val, pktBytes int32, taken bool) int32 {
	if off, takenProves, ok := packetBoundCheck(inst, regs); ok && taken == takenProves && off > pktBytes {
		return off
	}
	return pktBytes
}

// EvalPacketBoundsBranch reports whether inst is a packet bounds check
// (data + M vs data_end) already dominated by state.PacketValidatedBytes.
func EvalPacketBoundsBranch(inst asm.Instruction, state InsnAttr) (known, taken bool) {
	var vals [11]Val
	vals[inst.Dst] = regToVal(state.Regs[inst.Dst])
	vals[inst.Src] = regToVal(state.Regs[inst.Src])
	return evalPacketBoundsBranchVals(inst, &vals, state.PacketValidatedBytes)
}

func evalPacketBoundsBranchVals(inst asm.Instruction, regs *[11]Val, pktBytes int32) (known, taken bool) {
	if off, takenProves, ok := packetBoundCheck(inst, regs); ok && pktBytes > 0 && off <= pktBytes {
		return true, takenProves
	}
	return false, false
}

// EvalConstBranch reports whether a conditional branch outcome is statically
// determined at state.
func EvalConstBranch(inst asm.Instruction, state InsnAttr) (known, taken bool) {
	if k, t := EvalPacketBoundsBranch(inst, state); k {
		return true, t
	}
	l := regToVal(state.Regs[inst.Dst])
	r := ValConst(uint64(int64(int32(inst.Constant))))
	if inst.OpCode.Source() == asm.RegSource {
		r = regToVal(state.Regs[inst.Src])
	}
	op, is32 := inst.OpCode.JumpOp(), inst.OpCode.Class() == asm.Jump32Class
	_, _, okT := RefineBranch(op, is32, true, l, r)
	_, _, okF := RefineBranch(op, is32, false, l, r)
	if okT != okF {
		return true, okT
	}
	return false, false
}

// FoldScalarALU constant-folds a scalar BPF ALU instruction.
func FoldScalarALU(alu asm.ALUOp, is32 bool, _ asm.Endianness, dst, src uint64, imm int64) (uint64, bool) {
	if alu == asm.Mov {
		return 0, false
	}
	if alu == asm.Swap {
		if is32 && imm == 64 {
			return 0, false
		}
		return evalALU(alu, dst, uint64(imm), false, false)
	}
	return evalALU(alu, dst, src, is32, false)
}

// AlignAfterAdd returns the guaranteed alignment after adding delta to a
// pointer with baseAlign.
func AlignAfterAdd(baseAlign uint8, delta int64) uint8 {
	if baseAlign <= 1 {
		return 1
	}
	if delta == 0 {
		return baseAlign
	}
	if tz := bits.TrailingZeros64(uint64(delta)); tz >= 3 {
		return min(baseAlign, 8)
	} else {
		return min(baseAlign, uint8(1<<uint(tz)))
	}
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

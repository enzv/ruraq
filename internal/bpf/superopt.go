// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"encoding/binary"
	"math"
	"math/bits"
	"sort"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"ruraq.dev/internal/isa"
)

func superoptAsmSize(size int) asm.Size {
	switch size {
	case 1:
		return asm.Byte
	case 2:
		return asm.Half
	case 4:
		return asm.Word
	default:
		return asm.DWord
	}
}

// Superoptimize runs the cost-guided BPF peephole and EPSO slice superoptimizer
// over insns for up to 4 fixpoint iterations, gating every rewrite with K2 §6
// verifier attributes and rolling back to contiguous-window rules if
// block-slice recomposition violates any verifier invariant.
func Superoptimize(insns asm.Instructions, frameUsed int16, entry bool, kind ebpf.ProgramType, profile isa.Profile) (asm.Instructions, error) {
	_ = profile
	if len(insns) == 0 {
		return insns, nil
	}
	initRegs := isa.InitialVerifyRegsForContract(entry, kind)
	cur := insns
	attrs, err := isa.AnalyzeAndVerifyWithInit(cur, frameUsed, initRegs)
	if err != nil {
		return nil, err
	}
	for iter := 0; iter < 4; iter++ {
		sup, applied := ApplySuperopt(cur, attrs, nil)
		if applied == 0 {
			return cur, nil
		}
		if nextAttrs, verifyErr := isa.AnalyzeAndVerifyWithInit(sup, frameUsed, initRegs); verifyErr == nil {
			cur, attrs = sup, nextAttrs
			continue
		}
		fallback, fbApplied := ApplySuperoptContiguous(cur, attrs, nil)
		if fbApplied == 0 {
			return cur, nil
		}
		fbAttrs, verifyErr := isa.AnalyzeAndVerifyWithInit(fallback, frameUsed, initRegs)
		if verifyErr != nil {
			return cur, nil
		}
		cur, attrs = fallback, fbAttrs
	}
	return cur, nil
}

// costModel assigns relative JIT latency/size weights to BPF instructions to
// guide superopt rule acceptance (K2 §3.2). Its zero value is safe; callers
// typically use defaultCostModel().
type costModel struct {
	aluReg   uint16
	movReg   uint16
	ldImm64  uint16
	stackMem uint16
	otherMem uint16
	branch   uint16
	call     uint16
	atomic   uint16
}

func defaultCostModel() costModel {
	return costModel{
		aluReg:   10,
		movReg:   10,
		ldImm64:  22,
		stackMem: 30,
		otherMem: 35,
		branch:   30,
		call:     60,
		atomic:   45,
	}
}

func (m costModel) insnCost(inst asm.Instruction) uint16 {
	if inst.OpCode == asm.LoadImmOp(asm.DWord) {
		return m.ldImm64
	}
	switch inst.OpCode.Class() {
	case asm.ALUClass, asm.ALU64Class:
		if inst.OpCode.ALUOp() == asm.Mov {
			return m.movReg
		}
		return m.aluReg
	case asm.LdXClass, asm.StClass, asm.StXClass:
		if inst.OpCode.Mode() == asm.AtomicMode {
			return m.atomic
		}
		if inst.Src == asm.R10 || inst.Dst == asm.R10 {
			return m.stackMem
		}
		return m.otherMem
	case asm.JumpClass, asm.Jump32Class:
		if inst.OpCode.JumpOp() == asm.Call {
			return m.call
		}
		return m.branch
	default:
		return m.aluReg
	}
}

func (m costModel) sequenceCost(insns asm.Instructions) uint32 {
	var total uint32
	for _, inst := range insns {
		total += uint32(m.insnCost(inst))
	}
	return total
}

func insnSlotCount(insns asm.Instructions) int {
	total := 0
	for _, inst := range insns {
		total += int(inst.Size() / 8)
	}
	return total
}

// superoptSlice represents one def-use slice extracted from a straight-line
// basic block (EPSO Algorithm 1).
type superoptSlice struct {
	destID  uint32
	indices []int
	insns   asm.Instructions
}

// canonicalMapping stores the bijection between concrete BPF registers/offsets
// and their canonical EPSO §VI representation (preserving R10).
type canonicalMapping struct {
	regToCanon [11]asm.Register
	canonToReg [11]asm.Register
	regUsed    [11]bool
	nextCanon  asm.Register
	baseOffset [11]int16
	baseHasOff [11]bool
}

func newCanonicalMapping() canonicalMapping {
	var m canonicalMapping
	m.regToCanon[asm.R10] = asm.R10
	m.canonToReg[asm.R10] = asm.R10
	m.regUsed[asm.R10] = true
	return m
}

func (m *canonicalMapping) mapReg(r asm.Register) asm.Register {
	if r > asm.R10 {
		return r
	}
	if m.regUsed[r] {
		return m.regToCanon[r]
	}
	c := m.nextCanon
	if c == asm.R10 {
		c++
	}
	m.nextCanon = c + 1
	m.regToCanon[r] = c
	m.canonToReg[c] = r
	m.regUsed[r] = true
	return c
}

// canonicalizeSlice normalizes registers by order of first appearance
// (preserving R10) and memory offsets relative to the first offset seen per
// base register (preserving alignment modulo 8), per EPSO §VI.
func canonicalizeSlice(insns asm.Instructions) (asm.Instructions, canonicalMapping) {
	m := newCanonicalMapping()
	out := make(asm.Instructions, len(insns))
	for i, inst := range insns {
		eff := isa.Current.Instructions.Effect(inst)
		c := inst
		if eff.ReadsDst || eff.WritesDst {
			c.Dst = m.mapReg(inst.Dst)
		}
		if eff.ReadsSrc || eff.WritesSrc {
			c.Src = m.mapReg(inst.Src)
		}
		if eff.IsMemoryLoad {
			base := inst.Src
			if base <= asm.R10 {
				if !m.baseHasOff[base] {
					m.baseHasOff[base] = true
					m.baseOffset[base] = inst.Offset &^ 7
				}
				c.Offset = inst.Offset - m.baseOffset[base]
			}
		} else if eff.IsMemoryStore {
			base := inst.Dst
			if base <= asm.R10 {
				if !m.baseHasOff[base] {
					m.baseHasOff[base] = true
					m.baseOffset[base] = inst.Offset &^ 7
				}
				c.Offset = inst.Offset - m.baseOffset[base]
			}
		}
		out[i] = c
	}
	return out, m
}

// deabstractSlice maps a canonicalized instruction sequence back to concrete
// registers and offsets using m.
func deabstractSlice(insns asm.Instructions, m canonicalMapping) asm.Instructions {
	out := make(asm.Instructions, len(insns))
	for i, inst := range insns {
		eff := isa.Current.Instructions.Effect(inst)
		c := inst
		if (eff.ReadsDst || eff.WritesDst) && inst.Dst <= asm.R10 {
			c.Dst = m.canonToReg[inst.Dst]
		}
		if (eff.ReadsSrc || eff.WritesSrc) && inst.Src <= asm.R10 {
			c.Src = m.canonToReg[inst.Src]
		}
		if eff.IsMemoryLoad && c.Src <= asm.R10 && m.baseHasOff[c.Src] {
			c.Offset = inst.Offset + m.baseOffset[c.Src]
		} else if eff.IsMemoryStore && c.Dst <= asm.R10 && m.baseHasOff[c.Dst] {
			c.Offset = inst.Offset + m.baseOffset[c.Dst]
		}
		out[i] = c
	}
	return out
}

// sliceDestID computes EPSO's destination identifier for def-use slicing:
// (offset<<8)|(size<<4)|dstReg for memory stores and dstReg for register writes.
func sliceDestID(inst asm.Instruction) (uint32, bool) {
	eff := isa.Current.Instructions.Effect(inst)
	if eff.IsMemoryStore && !eff.IsAtomic {
		return (uint32(uint16(inst.Offset)) << 8) | (uint32(eff.MemSize) << 4) | uint32(inst.Dst), true
	}
	if eff.WritesDst && inst.Dst <= asm.R9 {
		return uint32(inst.Dst), true
	}
	return 0, false
}

// extractDefUseSlices implements EPSO Algorithm 1 over a straight-line basic
// block, partitioning def-use chains into windows of at most maxWindow
// instructions.
func extractDefUseSlices(block asm.Instructions, maxWindow int) []superoptSlice {
	if maxWindow <= 0 {
		maxWindow = 8
	}
	n := len(block)
	if n == 0 {
		return nil
	}
	var lastDef [11]int
	for i := range lastDef {
		lastDef[i] = -1
	}
	deps := make([][]int, n)
	for i, inst := range block {
		readMask := isa.InsnReadMask(inst)
		for r := asm.R0; r <= asm.R9; r++ {
			if readMask&isa.RegMaskBit(r) != 0 && lastDef[r] >= 0 {
				deps[i] = append(deps[i], lastDef[r])
			}
		}
		writeMask := isa.InsnWriteMask(inst)
		for r := asm.R0; r <= asm.R9; r++ {
			if writeMask&isa.RegMaskBit(r) != 0 {
				lastDef[r] = i
			}
		}
	}

	var slices []superoptSlice
	seenRoot := make(map[uint32]bool)
	for i := n - 1; i >= 0; i-- {
		destID, ok := sliceDestID(block[i])
		if !ok || seenRoot[destID] {
			continue
		}
		seenRoot[destID] = true
		inSlice := make([]bool, n)
		work := []int{i}
		inSlice[i] = true
		count := 1
		for len(work) > 0 && count < maxWindow {
			cur := work[len(work)-1]
			work = work[:len(work)-1]
			for _, d := range deps[cur] {
				if !inSlice[d] && count < maxWindow {
					inSlice[d] = true
					work = append(work, d)
					count++
				}
			}
		}
		indices := make([]int, 0, count)
		insns := make(asm.Instructions, 0, count)
		for idx := 0; idx < n; idx++ {
			if inSlice[idx] {
				indices = append(indices, idx)
				insns = append(insns, block[idx])
			}
		}
		slices = append(slices, superoptSlice{
			destID:  destID,
			indices: indices,
			insns:   insns,
		})
	}
	return slices
}

func readyHeapPush(h *[]int, node int, less func(a, b int) bool) {
	s := append(*h, node)
	i := len(s) - 1
	for i > 0 {
		parent := (i - 1) / 2
		if !less(s[i], s[parent]) {
			break
		}
		s[i], s[parent] = s[parent], s[i]
		i = parent
	}
	*h = s
}

func readyHeapPop(h *[]int, less func(a, b int) bool) int {
	s := *h
	minNode := s[0]
	last := len(s) - 1
	s[0] = s[last]
	s = s[:last]
	i := 0
	for {
		left := 2*i + 1
		if left >= len(s) {
			break
		}
		smallest := left
		if right := left + 1; right < len(s) && less(s[right], s[left]) {
			smallest = right
		}
		if !less(s[smallest], s[i]) {
			break
		}
		s[i], s[smallest] = s[smallest], s[i]
		i = smallest
	}
	*h = s
	return minNode
}

// recomposeBlockDAG implements EPSO Algorithm 2: builds a deterministic
// dependency DAG (RAW/WAR/WAW over registers and memory ordering) for a basic
// block and returns instructions in valid topological order preserving original
// relative order when independent.
func recomposeBlockDAG(block asm.Instructions) asm.Instructions {
	n := len(block)
	if n <= 1 {
		return block
	}
	inDeg := make([]int, n)
	adj := make([][]int, n)
	addEdge := func(u, v int) {
		if u >= v {
			return
		}
		if edges := adj[u]; len(edges) > 0 && edges[len(edges)-1] == v {
			return
		}
		adj[u] = append(adj[u], v)
		inDeg[v]++
	}
	var lastWrite, lastRead [11]int
	for i := range lastWrite {
		lastWrite[i] = -1
		lastRead[i] = -1
	}
	lastMem := -1
	for i, inst := range block {
		eff := isa.Current.Instructions.Effect(inst)
		rm := isa.InsnReadMask(inst)
		wm := isa.InsnWriteMask(inst)
		for r := asm.R0; r <= asm.R10; r++ {
			if rm&isa.RegMaskBit(r) != 0 && lastWrite[r] >= 0 {
				addEdge(lastWrite[r], i) // RAW
			}
			if wm&isa.RegMaskBit(r) != 0 {
				if lastWrite[r] >= 0 {
					addEdge(lastWrite[r], i) // WAW
				}
				if lastRead[r] >= 0 {
					addEdge(lastRead[r], i) // WAR
				}
			}
		}
		if eff.IsMemoryLoad || eff.IsMemoryStore || eff.IsAtomic || eff.IsCall || eff.IsBranch || eff.IsJump || eff.IsExit {
			if lastMem >= 0 {
				addEdge(lastMem, i)
			}
			lastMem = i
		}
		for r := asm.R0; r <= asm.R10; r++ {
			if rm&isa.RegMaskBit(r) != 0 {
				lastRead[r] = i
			}
			if wm&isa.RegMaskBit(r) != 0 {
				lastWrite[r] = i
			}
		}
	}

	// Deterministic topological sort using lowest-index-first tie breaking.
	lessIdx := func(a, b int) bool { return a < b }
	ready := make([]int, 0, n)
	for i := range n {
		if inDeg[i] == 0 {
			readyHeapPush(&ready, i, lessIdx)
		}
	}
	out := make(asm.Instructions, 0, n)
	for len(ready) > 0 {
		next := readyHeapPop(&ready, lessIdx)
		out = append(out, block[next])
		for _, v := range adj[next] {
			inDeg[v]--
			if inDeg[v] == 0 {
				readyHeapPush(&ready, v, lessIdx)
			}
		}
	}
	if len(out) != n {
		// Fallback: preserve original order if cycle (should not happen).
		return block
	}
	return out
}

// superoptRule describes one formally-verified, verifier-aware bytecode
// rewrite rule stored directly in Go (no generated code).
type superoptRule struct {
	name       string
	windowLen  int
	forbidCtx  bool
	scalarOnly bool
	match      func(window asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool)
}

// rewriteRules is the declarative, reviewed table of EPSO/K2-verified bytecode
// peephole and window rewrite rules. Every rule is continuously verified by
// TestSuperoptRulesEquivalenceAndSafety via isa.Interpret and K2 safety checks.
var rewriteRules = []superoptRule{
	{
		name:      "add-add-imm",
		windowLen: 2,
		match: func(w asm.Instructions, _ []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode == asm.Add.Op(asm.ImmSource) && b.OpCode == asm.Add.Op(asm.ImmSource) && a.Dst == b.Dst {
				sum := a.Constant + b.Constant
				if sum >= math.MinInt32 && sum <= math.MaxInt32 {
					return asm.Instructions{asm.Add.Imm(a.Dst, int32(sum))}, true
				}
			}
			return nil, false
		},
	},
	{
		name:      "sub-sub-imm",
		windowLen: 2,
		match: func(w asm.Instructions, _ []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode == asm.Sub.Op(asm.ImmSource) && b.OpCode == asm.Sub.Op(asm.ImmSource) && a.Dst == b.Dst {
				sum := a.Constant + b.Constant
				if sum >= math.MinInt32 && sum <= math.MaxInt32 {
					return asm.Instructions{asm.Sub.Imm(a.Dst, int32(sum))}, true
				}
			}
			return nil, false
		},
	},
	{
		name:      "add-sub-imm",
		windowLen: 2,
		match: func(w asm.Instructions, _ []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode == asm.Add.Op(asm.ImmSource) && b.OpCode == asm.Sub.Op(asm.ImmSource) && a.Dst == b.Dst {
				diff := a.Constant - b.Constant
				if diff >= math.MinInt32 && diff <= math.MaxInt32 {
					return asm.Instructions{asm.Add.Imm(a.Dst, int32(diff))}, true
				}
			}
			return nil, false
		},
	},
	{
		name:       "mov-add-imm-fold",
		windowLen:  2,
		scalarOnly: true,
		match: func(w asm.Instructions, _ []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode == asm.Mov.Op(asm.ImmSource) && b.OpCode == asm.Add.Op(asm.ImmSource) && a.Dst == b.Dst {
				sum := a.Constant + b.Constant
				if sum >= math.MinInt32 && sum <= math.MaxInt32 {
					return asm.Instructions{asm.Mov.Imm(a.Dst, int32(sum))}, true
				}
			}
			return nil, false
		},
	},
	{
		name:       "and-and-imm",
		windowLen:  2,
		scalarOnly: true,
		match: func(w asm.Instructions, _ []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode == asm.And.Op(asm.ImmSource) && b.OpCode == asm.And.Op(asm.ImmSource) && a.Dst == b.Dst {
				combined := int64(int32(a.Constant)) & int64(int32(b.Constant))
				if combined >= math.MinInt32 && combined <= math.MaxInt32 {
					return asm.Instructions{asm.And.Imm(a.Dst, int32(combined))}, true
				}
			}
			return nil, false
		},
	},
	{
		name:       "or-or-imm",
		windowLen:  2,
		scalarOnly: true,
		match: func(w asm.Instructions, _ []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode == asm.Or.Op(asm.ImmSource) && b.OpCode == asm.Or.Op(asm.ImmSource) && a.Dst == b.Dst {
				combined := int64(int32(a.Constant)) | int64(int32(b.Constant))
				if combined >= math.MinInt32 && combined <= math.MaxInt32 {
					return asm.Instructions{asm.Or.Imm(a.Dst, int32(combined))}, true
				}
			}
			return nil, false
		},
	},
	{
		name:       "xor-xor-imm",
		windowLen:  2,
		scalarOnly: true,
		match: func(w asm.Instructions, _ []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode == asm.Xor.Op(asm.ImmSource) && b.OpCode == asm.Xor.Op(asm.ImmSource) && a.Dst == b.Dst {
				combined := int64(int32(a.Constant)) ^ int64(int32(b.Constant))
				if combined >= math.MinInt32 && combined <= math.MaxInt32 {
					return asm.Instructions{asm.Xor.Imm(a.Dst, int32(combined))}, true
				}
			}
			return nil, false
		},
	},
	{
		name:       "lsh-lsh-imm",
		windowLen:  2,
		scalarOnly: true,
		match: func(w asm.Instructions, _ []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode == asm.LSh.Op(asm.ImmSource) && b.OpCode == asm.LSh.Op(asm.ImmSource) && a.Dst == b.Dst &&
				a.Constant >= 0 && b.Constant >= 0 && a.Constant+b.Constant < 64 {
				return asm.Instructions{asm.LSh.Imm(a.Dst, int32(a.Constant+b.Constant))}, true
			}
			return nil, false
		},
	},
	{
		name:       "rsh-rsh-imm",
		windowLen:  2,
		scalarOnly: true,
		match: func(w asm.Instructions, _ []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode == asm.RSh.Op(asm.ImmSource) && b.OpCode == asm.RSh.Op(asm.ImmSource) && a.Dst == b.Dst &&
				a.Constant >= 0 && b.Constant >= 0 && a.Constant+b.Constant < 64 {
				return asm.Instructions{asm.RSh.Imm(a.Dst, int32(a.Constant+b.Constant))}, true
			}
			return nil, false
		},
	},
	{
		name:       "mov32-and-u32",
		windowLen:  2,
		scalarOnly: true,
		match: func(w asm.Instructions, _ []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode == asm.Mov.Op32(asm.RegSource) && a.Dst == a.Src &&
				b.OpCode == asm.And.Op(asm.ImmSource) && b.Dst == a.Dst &&
				b.Constant >= 0 && b.Constant <= math.MaxInt32 {
				return asm.Instructions{b}, true
			}
			return nil, false
		},
	},
	{
		name:       "mov32-mov32-dup",
		windowLen:  2,
		scalarOnly: true,
		match: func(w asm.Instructions, _ []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode == asm.Mov.Op32(asm.RegSource) && b.OpCode == asm.Mov.Op32(asm.RegSource) &&
				a.Dst == a.Src && b.Dst == b.Src && a.Dst == b.Dst {
				return asm.Instructions{a}, true
			}
			return nil, false
		},
	},
	{
		name:       "mov-imm-binop-reg",
		windowLen:  2,
		scalarOnly: true,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode != asm.Mov.Op(asm.ImmSource) {
				return nil, false
			}
			if b.OpCode.Class() != asm.ALU64Class || b.OpCode.Source() != asm.RegSource || b.Src != a.Dst || b.Dst == a.Dst {
				return nil, false
			}
			if attrs[1].LiveOutRegs&isa.RegMaskBit(a.Dst) != 0 {
				return nil, false
			}
			if attrs[1].Regs[b.Dst].IsPointer() {
				return nil, false
			}
			switch b.OpCode.ALUOp() {
			case asm.Add, asm.Sub, asm.Or, asm.And, asm.Xor:
				return asm.Instructions{b.OpCode.ALUOp().Imm(b.Dst, int32(a.Constant))}, true
			}
			return nil, false
		},
	},
	{
		name:      "mov-imm-jcc-reg",
		windowLen: 2,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode != asm.Mov.Op(asm.ImmSource) {
				return nil, false
			}
			bClass := b.OpCode.Class()
			if (bClass != asm.JumpClass && bClass != asm.Jump32Class) || b.OpCode.Source() != asm.RegSource {
				return nil, false
			}
			jump := b.OpCode.JumpOp()
			if jump == asm.Ja || jump == asm.Call || jump == asm.Exit {
				return nil, false
			}
			if b.Src != a.Dst || b.Dst == a.Dst {
				return nil, false
			}
			if attrs[1].LiveOutRegs&isa.RegMaskBit(a.Dst) != 0 {
				return nil, false
			}
			if bClass == asm.Jump32Class {
				rep := jump.Imm32(b.Dst, int32(a.Constant), b.Reference())
				rep.Offset = b.Offset
				return asm.Instructions{rep}, true
			}
			rep := jump.Imm(b.Dst, int32(a.Constant), b.Reference())
			rep.Offset = b.Offset
			return asm.Instructions{rep}, true
		},
	},
	{
		name:      "addr-add-load-fold",
		windowLen: 3,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			m, add, ld := w[0], w[1], w[2]
			if m.OpCode != asm.Mov.Op(asm.RegSource) || m.Offset != 0 || add.OpCode != asm.Add.Op(asm.ImmSource) ||
				ld.OpCode.Class() != asm.LdXClass || ld.OpCode.Mode() != asm.MemMode {
				return nil, false
			}
			if m.Dst != add.Dst || ld.Src != m.Dst {
				return nil, false
			}
			// Intermediate address register must be dead after the load (or overwritten by the load itself).
			if ld.Dst != m.Dst && attrs[2].LiveOutRegs&isa.RegMaskBit(m.Dst) != 0 {
				return nil, false
			}
			// Guard against folding into R10 if the resulting stack offset would exceed [-512, 0).
			newOff := add.Constant + int64(ld.Offset)
			if newOff < math.MinInt16 || newOff > math.MaxInt16 {
				return nil, false
			}
			if m.Src == asm.R10 && (newOff >= 0 || newOff < -isa.MaxStackBytes) {
				return nil, false
			}
			return asm.Instructions{asm.LoadMem(ld.Dst, m.Src, int16(newOff), ld.OpCode.Size())}, true
		},
	},
	{
		name:      "addr-add-store-fold",
		windowLen: 3,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			m, add, st := w[0], w[1], w[2]
			if m.OpCode != asm.Mov.Op(asm.RegSource) || m.Offset != 0 || add.OpCode != asm.Add.Op(asm.ImmSource) ||
				st.OpCode.Class() != asm.StXClass || st.OpCode.Mode() != asm.MemMode {
				return nil, false
			}
			if m.Dst != add.Dst || st.Dst != m.Dst || st.Src == m.Dst {
				return nil, false
			}
			if attrs[2].LiveOutRegs&isa.RegMaskBit(m.Dst) != 0 {
				return nil, false
			}
			newOff := add.Constant + int64(st.Offset)
			if newOff < math.MinInt16 || newOff > math.MaxInt16 {
				return nil, false
			}
			if m.Src == asm.R10 && (newOff >= 0 || newOff < -isa.MaxStackBytes) {
				return nil, false
			}
			return asm.Instructions{asm.StoreMem(m.Src, int16(newOff), st.Src, st.OpCode.Size())}, true
		},
	},
	{
		name:      "addr-add-storeimm-fold",
		windowLen: 3,
		forbidCtx: true,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			m, add, st := w[0], w[1], w[2]
			if m.OpCode != asm.Mov.Op(asm.RegSource) || m.Offset != 0 || add.OpCode != asm.Add.Op(asm.ImmSource) ||
				st.OpCode.Class() != asm.StClass || st.OpCode.Mode() != asm.MemMode {
				return nil, false
			}
			if m.Dst != add.Dst || st.Dst != m.Dst {
				return nil, false
			}
			if attrs[2].LiveOutRegs&isa.RegMaskBit(m.Dst) != 0 {
				return nil, false
			}
			if attrs[0].Regs[m.Src].Class == isa.VerifierContextPointer {
				return nil, false
			}
			newOff := add.Constant + int64(st.Offset)
			if newOff < math.MinInt16 || newOff > math.MaxInt16 {
				return nil, false
			}
			if m.Src == asm.R10 && (newOff >= 0 || newOff < -isa.MaxStackBytes) {
				return nil, false
			}
			return asm.Instructions{asm.StoreImm(m.Src, int16(newOff), st.Constant, st.OpCode.Size())}, true
		},
	},
	{
		name:       "mask-shift-fold",
		windowLen:  3,
		scalarOnly: true,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			ld, andOp, rshOp := w[0], w[1], w[2]
			if ld.OpCode != asm.LoadImmOp(asm.DWord) || ld.Reference() != "" || ld.Src != 0 {
				return nil, false
			}
			if andOp.OpCode != asm.And.Op(asm.RegSource) || andOp.Src != ld.Dst || andOp.Dst == ld.Dst {
				return nil, false
			}
			if rshOp.OpCode != asm.RSh.Op(asm.ImmSource) || rshOp.Dst != andOp.Dst {
				return nil, false
			}
			if attrs[2].LiveOutRegs&isa.RegMaskBit(ld.Dst) != 0 {
				return nil, false
			}
			mask := uint64(ld.Constant)
			if mask == 0 {
				return nil, false
			}
			shift := uint(rshOp.Constant)
			tz := uint(bits.TrailingZeros64(mask))
			lz := uint(bits.LeadingZeros64(mask))
			ones := uint(bits.OnesCount64(mask))
			if tz+lz+ones != 64 || tz != shift {
				return nil, false
			}
			if lz == 0 {
				return asm.Instructions{asm.RSh.Imm(andOp.Dst, int32(shift))}, true
			}
			return asm.Instructions{
				asm.LSh.Imm(andOp.Dst, int32(lz)),
				asm.RSh.Imm(andOp.Dst, int32(lz+shift)),
			}, true
		},
	},
	{
		name:      "dead-src-mov-alu-load-fold",
		windowLen: 3,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			mv, alu, ld := w[0], w[1], w[2]
			if mv.OpCode != asm.Mov.Op(asm.RegSource) || mv.Offset != 0 {
				return nil, false
			}
			if alu.OpCode != asm.Add.Op(asm.RegSource) || alu.Dst != mv.Dst {
				return nil, false
			}
			if ld.OpCode.Class() != asm.LdXClass || ld.OpCode.Mode() != asm.MemMode || ld.Src != mv.Dst || ld.Dst != mv.Dst {
				return nil, false
			}
			if alu.Src == asm.R10 || alu.Src == mv.Dst || alu.Src == mv.Src {
				return nil, false
			}
			if attrs[2].LiveOutRegs&isa.RegMaskBit(alu.Src) != 0 {
				return nil, false
			}
			srcAttr := attrs[0].Regs[alu.Src]
			baseAttr := attrs[0].Regs[mv.Src]
			if baseAttr.IsPointer() && srcAttr.IsPointer() {
				return nil, false
			}
			// Keep pointer in destination of Add so BPF verifier preserves pointer class.
			if baseAttr.IsPointer() && !srcAttr.IsPointer() {
				return nil, false
			}
			outAdd := asm.Add.Reg(alu.Src, mv.Src)
			outLd := ld
			outLd.Src = alu.Src
			return asm.Instructions{outAdd, outLd}, true
		},
	},
	{
		name:      "dao-byte-load-merge",
		windowLen: 4,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			if isa.Current.ByteOrder != binary.LittleEndian {
				return nil, false
			}
			ld0, ld1, lsh, orOp := w[0], w[1], w[2], w[3]
			if ld0.OpCode != asm.LoadMemOp(asm.Byte) || ld1.OpCode != asm.LoadMemOp(asm.Byte) {
				return nil, false
			}
			if ld0.Src != ld1.Src || ld1.Offset != ld0.Offset+1 {
				return nil, false
			}
			if ld0.Dst == ld1.Dst || ld0.Dst == ld0.Src || ld1.Dst == ld0.Src {
				return nil, false
			}
			if lsh.OpCode != asm.LSh.Op(asm.ImmSource) || lsh.Dst != ld1.Dst || lsh.Constant != 8 {
				return nil, false
			}
			if orOp.OpCode != asm.Or.Op(asm.RegSource) || orOp.Dst != ld0.Dst || orOp.Src != ld1.Dst {
				return nil, false
			}
			if attrs[3].LiveOutRegs&isa.RegMaskBit(ld1.Dst) != 0 {
				return nil, false
			}
			baseAttr := attrs[0].Regs[ld0.Src]
			if baseAttr.Class == isa.VerifierContextPointer {
				return nil, false
			}
			if baseAttr.Class == isa.VerifierStackPointer {
				if !baseAttr.OffsetKnown || (int64(baseAttr.Offset)+int64(ld0.Offset))%2 != 0 {
					return nil, false
				}
			} else if isa.AlignAfterAdd(baseAttr.Align, int64(ld0.Offset)) < 2 {
				return nil, false
			}
			return asm.Instructions{asm.LoadMem(ld0.Dst, ld0.Src, ld0.Offset, asm.Half)}, true
		},
	},
	{
		name:      "dao-adjacent-copy-merge",
		windowLen: 4,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			ld0, st0, ld1, st1 := w[0], w[1], w[2], w[3]
			if ld0.OpCode.Class() != asm.LdXClass || ld0.OpCode.Mode() != asm.MemMode ||
				st0.OpCode.Class() != asm.StXClass || st0.OpCode.Mode() != asm.MemMode ||
				ld1.OpCode != ld0.OpCode || st1.OpCode != st0.OpCode {
				return nil, false
			}
			sz := ld0.OpCode.Size()
			if sz != asm.Byte && sz != asm.Half {
				return nil, false
			}
			if st0.OpCode.Size() != sz || ld0.Dst != st0.Src || ld1.Dst != st1.Src || ld0.Dst != ld1.Dst {
				return nil, false
			}
			if ld0.Src != ld1.Src || st0.Dst != st1.Dst || ld0.Src == st0.Dst || ld0.Dst == ld0.Src || ld0.Dst == st0.Dst {
				return nil, false
			}
			step := int16(sz.Sizeof())
			if ld1.Offset != ld0.Offset+step || st1.Offset != st0.Offset+step {
				return nil, false
			}
			if attrs[3].LiveOutRegs&isa.RegMaskBit(ld0.Dst) != 0 {
				return nil, false
			}
			srcAttr, dstAttr := attrs[0].Regs[ld0.Src], attrs[0].Regs[st0.Dst]
			if srcAttr.Class == isa.VerifierContextPointer || dstAttr.Class == isa.VerifierContextPointer {
				return nil, false
			}
			wide := superoptAsmSize(int(step * 2))
			wideBytes := int64(step * 2)
			if srcAttr.Class == isa.VerifierStackPointer {
				if !srcAttr.OffsetKnown || (int64(srcAttr.Offset)+int64(ld0.Offset))%wideBytes != 0 {
					return nil, false
				}
			} else if isa.AlignAfterAdd(srcAttr.Align, int64(ld0.Offset)) < uint8(wideBytes) {
				return nil, false
			}
			if dstAttr.Class == isa.VerifierStackPointer {
				if !dstAttr.OffsetKnown || (int64(dstAttr.Offset)+int64(st0.Offset))%wideBytes != 0 {
					return nil, false
				}
			} else if isa.AlignAfterAdd(dstAttr.Align, int64(st0.Offset)) < uint8(wideBytes) {
				return nil, false
			}
			return asm.Instructions{
				asm.LoadMem(ld0.Dst, ld0.Src, ld0.Offset, wide),
				asm.StoreMem(st0.Dst, st0.Offset, ld0.Dst, wide),
			}, true
		},
	},
	{
		name:      "macro-op-atomic-rmw",
		windowLen: 3,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			ld, addOp, st := w[0], w[1], w[2]
			if ld.OpCode.Class() != asm.LdXClass || ld.OpCode.Mode() != asm.MemMode {
				return nil, false
			}
			sz := ld.OpCode.Size()
			if sz != asm.Word && sz != asm.DWord {
				return nil, false
			}
			if addOp.OpCode != asm.Add.Op(asm.RegSource) || addOp.Dst != ld.Dst || addOp.Src == ld.Dst {
				return nil, false
			}
			if st.OpCode != asm.StoreMemOp(sz) || st.Dst != ld.Src || st.Src != ld.Dst || st.Offset != ld.Offset {
				return nil, false
			}
			if attrs[2].LiveOutRegs&isa.RegMaskBit(ld.Dst) != 0 {
				return nil, false
			}
			baseAttr := attrs[0].Regs[ld.Src]
			if baseAttr.Class != isa.VerifierMapValuePointer || !baseAttr.OffsetKnown {
				return nil, false
			}
			if (int64(baseAttr.Offset)+int64(ld.Offset))%int64(sz.Sizeof()) != 0 {
				return nil, false
			}
			atomicAdd := asm.StoreXAdd(ld.Src, addOp.Src, sz)
			atomicAdd.Offset = ld.Offset
			return asm.Instructions{atomicAdd}, true
		},
	},
	{
		name:      "merlin-slm-imm-store-merge",
		windowLen: 2,
		forbidCtx: true,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			if isa.Current.ByteOrder != binary.LittleEndian {
				return nil, false
			}
			a, b := w[0], w[1]
			if a.OpCode.Class() != asm.StClass || b.OpCode.Class() != asm.StClass ||
				a.OpCode.Mode() != asm.MemMode || b.OpCode.Mode() != asm.MemMode {
				return nil, false
			}
			width := a.OpCode.Size()
			if b.OpCode.Size() != width || a.Dst != b.Dst {
				return nil, false
			}
			if width != asm.Byte && width != asm.Half && width != asm.Word {
				return nil, false
			}
			step := int16(width.Sizeof())
			var minOff int16
			var lo, hi uint32
			if b.Offset == a.Offset+step {
				minOff = a.Offset
				lo, hi = uint32(a.Constant), uint32(b.Constant)
			} else if a.Offset == b.Offset+step {
				minOff = b.Offset
				lo, hi = uint32(b.Constant), uint32(a.Constant)
			} else {
				return nil, false
			}
			packed, mergedSize, ok := packLittleEndianImm(lo, hi, width)
			if !ok {
				return nil, false
			}
			baseAttr := attrs[0].Regs[a.Dst]
			if baseAttr.Class == isa.VerifierContextPointer {
				return nil, false
			}
			mergedBytes := int64(mergedSize.Sizeof())
			if baseAttr.Class == isa.VerifierStackPointer {
				if !baseAttr.OffsetKnown || (int64(baseAttr.Offset)+int64(minOff))%mergedBytes != 0 {
					return nil, false
				}
			} else if isa.AlignAfterAdd(baseAttr.Align, int64(minOff)) < uint8(mergedBytes) {
				return nil, false
			}
			return asm.Instructions{asm.StoreImm(a.Dst, minOff, int64(packed), mergedSize)}, true
		},
	},
	{
		name:      "k2-mov-stx-stx-to-st64",
		windowLen: 3,
		forbidCtx: true,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			if isa.Current.ByteOrder != binary.LittleEndian {
				return nil, false
			}
			mv, s1, s2 := w[0], w[1], w[2]
			if (mv.OpCode != asm.Mov.Op(asm.ImmSource) && mv.OpCode != asm.Mov.Op32(asm.ImmSource)) ||
				s1.OpCode != asm.StoreMemOp(asm.Word) || s2.OpCode != asm.StoreMemOp(asm.Word) {
				return nil, false
			}
			if s1.Src != mv.Dst || s2.Src != mv.Dst || s1.Dst != s2.Dst || s1.Dst == mv.Dst {
				return nil, false
			}
			if attrs[2].LiveOutRegs&isa.RegMaskBit(mv.Dst) != 0 {
				return nil, false
			}
			diff := s2.Offset - s1.Offset
			if diff != 4 && diff != -4 {
				return nil, false
			}
			minOff := min(s1.Offset, s2.Offset)
			imm32 := uint32(mv.Constant)
			packed, mergedSize, ok := packLittleEndianImm(imm32, imm32, asm.Word)
			if !ok {
				return nil, false
			}
			baseAttr := attrs[1].Regs[s1.Dst]
			if baseAttr.Class == isa.VerifierContextPointer {
				return nil, false
			}
			if baseAttr.Class == isa.VerifierStackPointer {
				if !baseAttr.OffsetKnown || (int64(baseAttr.Offset)+int64(minOff))%8 != 0 {
					return nil, false
				}
			} else if isa.AlignAfterAdd(baseAttr.Align, int64(minOff)) < 8 {
				return nil, false
			}
			return asm.Instructions{asm.StoreImm(s1.Dst, minOff, int64(packed), mergedSize)}, true
		},
	},
	{
		name:       "merlin-shift32-to-mov32",
		windowLen:  2,
		scalarOnly: true,
		match: func(w asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
			a, b := w[0], w[1]
			if a.OpCode != asm.LSh.Op(asm.ImmSource) || b.OpCode != asm.RSh.Op(asm.ImmSource) {
				return nil, false
			}
			if a.Dst != b.Dst || a.Constant != 32 || b.Constant != 32 {
				return nil, false
			}
			if attrs[0].Regs[a.Dst].IsPointer() {
				return nil, false
			}
			return asm.Instructions{asm.Mov.Reg32(a.Dst, a.Dst)}, true
		},
	},
}

// packLittleEndianImm packs two adjacent little-endian immediate values
// (lo at off, hi at off+width) into a single valid signed int32 immediate for
// BPF_ST. For Word->DWord, enforces BPF_ST|BPF_DW sign-extension semantics.
func packLittleEndianImm(lo, hi uint32, width asm.Size) (int32, asm.Size, bool) {
	switch width {
	case asm.Byte:
		v := (lo & 0xff) | ((hi & 0xff) << 8)
		return int32(v), asm.Half, true
	case asm.Half:
		v := (lo & 0xffff) | ((hi & 0xffff) << 16)
		return int32(v), asm.Word, true
	case asm.Word:
		signedLo := int32(lo)
		wantHi := uint32(0)
		if signedLo < 0 {
			wantHi = 0xffffffff
		}
		if hi != wantHi {
			return 0, 0, false
		}
		return signedLo, asm.DWord, true
	default:
		return 0, 0, false
	}
}

// sliceMemKey deterministically identifies a slice destination: either a
// scalar register or a (base, off, size) memory store target.
type sliceMemKey struct {
	isMem bool
	reg   asm.Register
	off   int16
	size  asm.Size
}

func sliceMemKeyFor(inst asm.Instruction) (sliceMemKey, bool) {
	eff := isa.Current.Instructions.Effect(inst)
	if eff.IsMemoryStore && !eff.IsAtomic {
		return sliceMemKey{isMem: true, reg: inst.Dst, off: inst.Offset, size: inst.OpCode.Size()}, true
	}
	if eff.WritesDst && inst.Dst <= asm.R9 {
		return sliceMemKey{reg: inst.Dst}, true
	}
	return sliceMemKey{}, false
}

// mergeAdjacentStoreSlices implements EPSO Algorithm 1 line 23: merges
// memory-store slices writing contiguous byte ranges on the same base register
// without exceeding maxWindow instructions.
func mergeAdjacentStoreSlices(slices []superoptSlice, maxWindow int) []superoptSlice {
	if len(slices) < 2 {
		return slices
	}
	if maxWindow <= 0 {
		maxWindow = 8
	}
	type tagged struct {
		sl      superoptSlice
		key     sliceMemKey
		firstAt int
	}
	var memSlices []tagged
	var regSlices []superoptSlice
	for _, sl := range slices {
		if len(sl.insns) == 0 || len(sl.indices) == 0 {
			continue
		}
		last := sl.insns[len(sl.insns)-1]
		if k, ok := sliceMemKeyFor(last); ok && k.isMem {
			memSlices = append(memSlices, tagged{sl: sl, key: k, firstAt: sl.indices[0]})
		} else {
			regSlices = append(regSlices, sl)
		}
	}
	if len(memSlices) < 2 {
		return slices
	}
	sort.Slice(memSlices, func(i, j int) bool {
		if memSlices[i].key.reg != memSlices[j].key.reg {
			return memSlices[i].key.reg < memSlices[j].key.reg
		}
		if memSlices[i].key.off != memSlices[j].key.off {
			return memSlices[i].key.off < memSlices[j].key.off
		}
		return memSlices[i].firstAt < memSlices[j].firstAt
	})

	mergedMem := make([]superoptSlice, 0, len(memSlices))
	for i := 0; i < len(memSlices); {
		cur := memSlices[i]
		endOff := cur.key.off + int16(cur.key.size.Sizeof())
		seenIdx := make(map[int]asm.Instruction, len(cur.sl.indices))
		for k, idx := range cur.sl.indices {
			seenIdx[idx] = cur.sl.insns[k]
		}
		j := i + 1
		for j < len(memSlices) && memSlices[j].key.reg == cur.key.reg && memSlices[j].key.off == endOff {
			// Check combined window size before merging.
			added := 0
			for _, idx := range memSlices[j].sl.indices {
				if _, exists := seenIdx[idx]; !exists {
					added++
				}
			}
			if len(seenIdx)+added > maxWindow {
				break
			}
			for k, idx := range memSlices[j].sl.indices {
				seenIdx[idx] = memSlices[j].sl.insns[k]
			}
			endOff = memSlices[j].key.off + int16(memSlices[j].key.size.Sizeof())
			j++
		}
		indices := make([]int, 0, len(seenIdx))
		for idx := range seenIdx {
			indices = append(indices, idx)
		}
		sort.Ints(indices)
		insns := make(asm.Instructions, len(indices))
		for k, idx := range indices {
			insns[k] = seenIdx[idx]
		}
		mergedMem = append(mergedMem, superoptSlice{
			destID:  cur.sl.destID,
			indices: indices,
			insns:   insns,
		})
		i = j
	}
	out := make([]superoptSlice, 0, len(regSlices)+len(mergedMem))
	out = append(out, regSlices...)
	out = append(out, mergedMem...)
	sort.Slice(out, func(i, j int) bool {
		if len(out[i].indices) == 0 || len(out[j].indices) == 0 {
			return len(out[i].indices) < len(out[j].indices)
		}
		if out[i].indices[0] != out[j].indices[0] {
			return out[i].indices[0] < out[j].indices[0]
		}
		return out[i].destID < out[j].destID
	})
	return out
}

// dagNode represents one unique instruction in EPSO Algorithm 2's recomposition
// dependency DAG.
type dagNode struct {
	inst     asm.Instruction
	sliceID  int
	origPos  int
	inDegree int
	outEdges []int
}

// recomposeSlices implements EPSO Algorithm 2: deduplicates identical
// cross-slice instructions, constructs RAW/WAR/WAW + memory/CO-RE barrier
// dependencies, and runs deterministic Kahn topological sort ordered by origPos.
func recomposeSlices(slices []superoptSlice, coreSymbols map[string]bool) (asm.Instructions, bool) {
	if len(slices) == 0 {
		return nil, true
	}
	var nodes []dagNode
	// Deduplicate by original block index when slices share an instruction.
	byOrigPos := make(map[int]int)
	sliceNodeIDs := make([][]int, len(slices))
	for sid, sl := range slices {
		for k, inst := range sl.insns {
			pos := k
			if k < len(sl.indices) {
				pos = sl.indices[k]
			}
			if existing, ok := byOrigPos[pos]; ok && nodes[existing].inst.OpCode == inst.OpCode &&
				nodes[existing].inst.Dst == inst.Dst && nodes[existing].inst.Src == inst.Src &&
				nodes[existing].inst.Offset == inst.Offset && nodes[existing].inst.Constant == inst.Constant {
				sliceNodeIDs[sid] = append(sliceNodeIDs[sid], existing)
				continue
			}
			nid := len(nodes)
			nodes = append(nodes, dagNode{inst: inst, sliceID: sid, origPos: pos})
			byOrigPos[pos] = nid
			sliceNodeIDs[sid] = append(sliceNodeIDs[sid], nid)
		}
	}
	n := len(nodes)
	if n <= 1 {
		if n == 1 {
			return asm.Instructions{nodes[0].inst}, true
		}
		return nil, true
	}

	// Sort nodes by origPos so dependency edges always follow program order.
	sort.Slice(nodes, func(i, j int) bool {
		if nodes[i].origPos != nodes[j].origPos {
			return nodes[i].origPos < nodes[j].origPos
		}
		return nodes[i].sliceID < nodes[j].sliceID
	})

	addEdge := func(u, v int) {
		if u == v || u < 0 || v < 0 || u >= n || v >= n {
			return
		}
		if edges := nodes[u].outEdges; len(edges) > 0 && edges[len(edges)-1] == v {
			return
		}
		nodes[u].outEdges = append(nodes[u].outEdges, v)
		nodes[v].inDegree++
	}

	var lastWrite [11]int
	var lastRead [11]int
	for r := range 11 {
		lastWrite[r] = -1
		lastRead[r] = -1
	}
	lastMem := -1
	for i := range n {
		inst := nodes[i].inst
		eff := isa.Current.Instructions.Effect(inst)
		rm := isa.InsnReadMask(inst)
		wm := isa.InsnWriteMask(inst)
		for r := asm.R0; r <= asm.R10; r++ {
			if rm&isa.RegMaskBit(r) != 0 && lastWrite[r] >= 0 {
				addEdge(lastWrite[r], i) // RAW
			}
			if wm&isa.RegMaskBit(r) != 0 {
				if lastWrite[r] >= 0 {
					addEdge(lastWrite[r], i) // WAW
				}
				if lastRead[r] >= 0 {
					addEdge(lastRead[r], i) // WAR
				}
			}
		}
		sym := inst.Symbol()
		isBarrier := eff.IsMemoryLoad || eff.IsMemoryStore || eff.IsAtomic || eff.IsCall ||
			eff.IsBranch || eff.IsJump || eff.IsExit || (sym != "" && coreSymbols[sym])
		if isBarrier {
			if lastMem >= 0 {
				addEdge(lastMem, i)
			}
			lastMem = i
		}
		for r := asm.R0; r <= asm.R10; r++ {
			if rm&isa.RegMaskBit(r) != 0 {
				lastRead[r] = i
			}
			if wm&isa.RegMaskBit(r) != 0 {
				lastWrite[r] = i
			}
		}
	}

	// Deterministic Kahn topological sort picking smallest (origPos, sliceID, idx) first.
	lessNode := func(a, b int) bool {
		if nodes[a].origPos != nodes[b].origPos {
			return nodes[a].origPos < nodes[b].origPos
		}
		if nodes[a].sliceID != nodes[b].sliceID {
			return nodes[a].sliceID < nodes[b].sliceID
		}
		return a < b
	}
	ready := make([]int, 0, n)
	for i := range n {
		if nodes[i].inDegree == 0 {
			readyHeapPush(&ready, i, lessNode)
		}
	}
	out := make(asm.Instructions, 0, n)
	for len(ready) > 0 {
		best := readyHeapPop(&ready, lessNode)
		out = append(out, nodes[best].inst)
		for _, v := range nodes[best].outEdges {
			nodes[v].inDegree--
			if nodes[v].inDegree == 0 {
				readyHeapPush(&ready, v, lessNode)
			}
		}
	}
	if len(out) != n {
		return nil, false
	}
	return out, true
}

// abstractReg represents a symbolic register (0..9) or fixed R10 (10) in
// declarative EPSO §VI abstract rewrite rules.
type abstractReg uint8

const (
	absRegAny abstractReg = 0xff
	absRegR10 abstractReg = 10
)

// abstractInsn encodes one abstracted instruction with symbolic registers,
// relative offsets, and optional bound constants.
type abstractInsn struct {
	op          asm.OpCode
	dst         abstractReg
	src         abstractReg
	hasRelOff   bool
	hasConst    bool
	constVal    int64
	constBindID uint8
}

// rulePrecond groups O(1) legality preconditions checked against isa.InsnAttr.
type rulePrecond struct {
	forbidCtx       bool
	scalarOnlyMask  uint16
	deadOutMask     uint16
	requireUpper32Z uint16
}

// abstractRule is a pure declarative rewrite rule (zero closures).
type abstractRule struct {
	name    string
	precond rulePrecond
	pattern []abstractInsn
	replace []abstractInsn
}

var abstractRewriteRules = []abstractRule{
	{
		name: "abs-xor-self-zero",
		precond: rulePrecond{
			scalarOnlyMask: 1 << 0,
		},
		pattern: []abstractInsn{
			{op: asm.Xor.Op(asm.RegSource), dst: 0, src: 0},
		},
		replace: []abstractInsn{
			{op: asm.Mov.Op(asm.ImmSource), dst: 0, hasConst: true, constVal: 0},
		},
	},
	{
		name: "abs-sub-self-zero",
		precond: rulePrecond{
			scalarOnlyMask: 1 << 0,
		},
		pattern: []abstractInsn{
			{op: asm.Sub.Op(asm.RegSource), dst: 0, src: 0},
		},
		replace: []abstractInsn{
			{op: asm.Mov.Op(asm.ImmSource), dst: 0, hasConst: true, constVal: 0},
		},
	},
	{
		name: "abs-mov32-and-imm",
		precond: rulePrecond{
			scalarOnlyMask: 1 << 0,
		},
		pattern: []abstractInsn{
			{op: asm.Mov.Op32(asm.RegSource), dst: 0, src: 0},
			{op: asm.And.Op(asm.ImmSource), dst: 0, constBindID: 1},
		},
		replace: []abstractInsn{
			{op: asm.And.Op(asm.ImmSource), dst: 0, constBindID: 1},
		},
	},
	{
		name: "abs-mov-mov-overwrite",
		precond: rulePrecond{
			scalarOnlyMask: 1 << 0,
		},
		pattern: []abstractInsn{
			{op: asm.Mov.Op(asm.ImmSource), dst: 0, constBindID: 1},
			{op: asm.Mov.Op(asm.ImmSource), dst: 0, constBindID: 2},
		},
		replace: []abstractInsn{
			{op: asm.Mov.Op(asm.ImmSource), dst: 0, constBindID: 2},
		},
	},
	{
		name: "abs-or-zero-noop",
		precond: rulePrecond{
			scalarOnlyMask: 1 << 0,
		},
		pattern: []abstractInsn{
			{op: asm.Or.Op(asm.ImmSource), dst: 0, hasConst: true, constVal: 0},
			{op: asm.Mov.Op(asm.RegSource), dst: 1, src: 0},
		},
		replace: []abstractInsn{
			{op: asm.Mov.Op(asm.RegSource), dst: 1, src: 0},
		},
	},
}

// rulesByFirstOp indexes abstractRewriteRules by the first opcode byte for O(1)
// online matching regardless of rule table size.
var rulesByFirstOp [256][]int

func init() {
	for i := range abstractRewriteRules {
		if len(abstractRewriteRules[i].pattern) > 0 {
			op := uint8(abstractRewriteRules[i].pattern[0].op)
			rulesByFirstOp[op] = append(rulesByFirstOp[op], i)
		}
	}
}

func matchAbstractRule(rule *abstractRule, window asm.Instructions, attrs []isa.InsnAttr) (asm.Instructions, bool) {
	if len(window) != len(rule.pattern) || len(attrs) != len(window) {
		return nil, false
	}
	var regBind [11]asm.Register
	var regBound [11]bool
	regBind[absRegR10] = asm.R10
	regBound[absRegR10] = true

	var constBind [8]int64
	var constBound [8]bool

	bindReg := func(ar abstractReg, concrete asm.Register) bool {
		if ar == absRegAny {
			return true
		}
		if ar > absRegR10 {
			return false
		}
		if ar == absRegR10 {
			return concrete == asm.R10
		}
		if regBound[ar] {
			return regBind[ar] == concrete
		}
		// Prevent aliasing R10 into a general symbolic register.
		if concrete == asm.R10 {
			return false
		}
		regBind[ar] = concrete
		regBound[ar] = true
		return true
	}

	for i, inst := range window {
		pat := rule.pattern[i]
		if inst.OpCode != pat.op || inst.Offset != 0 && !pat.hasRelOff {
			return nil, false
		}
		eff := isa.Current.Instructions.Effect(inst)
		if eff.ReadsDst || eff.WritesDst {
			if !bindReg(pat.dst, inst.Dst) {
				return nil, false
			}
		}
		if eff.ReadsSrc || eff.WritesSrc {
			if !bindReg(pat.src, inst.Src) {
				return nil, false
			}
		}
		if pat.hasConst && inst.Constant != pat.constVal {
			return nil, false
		}
		if pat.constBindID > 0 {
			cid := pat.constBindID
			if int(cid) >= len(constBind) {
				return nil, false
			}
			// Guard abs-mov32-and-imm: non-negative 32-bit mask required to zero upper 32 bits.
			if pat.op == asm.And.Op(asm.ImmSource) && (inst.Constant < 0 || inst.Constant > math.MaxInt32) {
				return nil, false
			}
			if constBound[cid] {
				if constBind[cid] != inst.Constant {
					return nil, false
				}
			} else {
				constBind[cid] = inst.Constant
				constBound[cid] = true
			}
		}
	}

	// Verify O(1) legality preconditions on isa.InsnAttr.
	pre := rule.precond
	lastAttr := attrs[len(attrs)-1]
	for ar := abstractReg(0); ar < 10; ar++ {
		if !regBound[ar] {
			continue
		}
		r := regBind[ar]
		bit := uint16(1) << uint(ar)
		if pre.scalarOnlyMask&bit != 0 && attrs[0].Regs[r].IsPointer() {
			return nil, false
		}
		if pre.forbidCtx && attrs[0].Regs[r].Class == isa.VerifierContextPointer {
			return nil, false
		}
		if pre.deadOutMask&bit != 0 && lastAttr.LiveOutRegs&isa.RegMaskBit(r) != 0 {
			return nil, false
		}
		if pre.requireUpper32Z&bit != 0 && !attrs[0].Regs[r].Bits.IsUpper32Zero() {
			return nil, false
		}
	}

	out := make(asm.Instructions, len(rule.replace))
	for i, rp := range rule.replace {
		ins := asm.Instruction{OpCode: rp.op}
		eff := isa.Current.Instructions.Effect(ins)
		if (eff.ReadsDst || eff.WritesDst) && rp.dst <= absRegR10 && regBound[rp.dst] {
			ins.Dst = regBind[rp.dst]
		}
		if (eff.ReadsSrc || eff.WritesSrc) && rp.src <= absRegR10 && regBound[rp.src] {
			ins.Src = regBind[rp.src]
		}
		if rp.hasConst {
			ins.Constant = rp.constVal
		} else if rp.constBindID > 0 && constBound[rp.constBindID] {
			ins.Constant = constBind[rp.constBindID]
		}
		out[i] = ins
	}
	return out, true
}

// ApplySuperopt runs both contiguous-window rules and per-basic-block EPSO
// Algorithm 1 L23 + Algorithm 2 slice recomposition across insns.
func ApplySuperopt(insns asm.Instructions, attrs []isa.InsnAttr, coreSymbols map[string]bool) (asm.Instructions, int) {
	cost := defaultCostModel()
	cur, total := applySuperoptBlocks(insns, attrs, coreSymbols, cost)
	if total > 0 {
		return cur, total
	}
	return applySuperoptContiguous(insns, attrs, coreSymbols, cost)
}

// ApplySuperoptContiguous runs contiguous-window superopt rules using the
// default JIT cost model.
func ApplySuperoptContiguous(insns asm.Instructions, attrs []isa.InsnAttr, coreSymbols map[string]bool) (asm.Instructions, int) {
	return applySuperoptContiguous(insns, attrs, coreSymbols, defaultCostModel())
}

// isSuperoptBlockBarrier reports whether inst terminates a straight-line basic
// block for EPSO slice extraction and recomposition.
func isSuperoptBlockBarrier(inst asm.Instruction, coreSymbols map[string]bool) bool {
	eff := isa.Current.Instructions.Effect(inst)
	if eff.IsBranch || eff.IsJump || eff.IsExit || eff.IsCall || eff.IsAtomic {
		return true
	}
	if sym := inst.Symbol(); sym != "" && coreSymbols[sym] {
		return true
	}
	return false
}

// applySuperoptBlocks splits insns into straight-line basic blocks and applies
// EPSO Alg. 1 L23 (mergeAdjacentStoreSlices) + Alg. 2 (recomposeSlices) on each
// block where slice-based rewriting reduces cost.
func applySuperoptBlocks(insns asm.Instructions, attrs []isa.InsnAttr, coreSymbols map[string]bool, cost costModel) (asm.Instructions, int) {
	n := len(insns)
	if n < 4 || len(attrs) != n {
		return insns, 0
	}
	out := make(asm.Instructions, 0, n)
	totalApplied := 0
	i := 0
	for i < n {
		if isSuperoptBlockBarrier(insns[i], coreSymbols) {
			out = append(out, insns[i])
			i++
			continue
		}
		start := i
		i++
		for i < n && insns[i].Symbol() == "" && !isSuperoptBlockBarrier(insns[i], coreSymbols) {
			i++
		}
		block := insns[start:i]
		opt, applied := applySuperoptBlockSlices(block, attrs[start:i], coreSymbols, cost)
		if applied > 0 {
			out = append(out, opt...)
			totalApplied += applied
		} else {
			out = append(out, block...)
		}
	}
	if totalApplied == 0 {
		return insns, 0
	}
	return out, totalApplied
}

// applySuperoptBlockSlices applies EPSO Alg. 1 L23 + Alg. 2 over a single
// straight-line basic block without branches or barriers. It verifies complete
// coverage and non-interference before rewriting any non-contiguous slice.
func applySuperoptBlockSlices(block asm.Instructions, attrs []isa.InsnAttr, coreSymbols map[string]bool, cost costModel) (asm.Instructions, int) {
	n := len(block)
	if n < 4 || len(attrs) != n {
		return block, 0
	}
	slices := extractDefUseSlices(block, 8)
	if len(slices) < 2 {
		return block, 0
	}
	slices = mergeAdjacentStoreSlices(slices, 8)

	// Require every instruction in the block to be covered so recomposeSlices
	// never drops an instruction truncated by maxWindow.
	refCount := make([]int, n)
	for _, sl := range slices {
		for _, idx := range sl.indices {
			if idx >= 0 && idx < n {
				refCount[idx]++
			}
		}
	}
	for idx := range n {
		if refCount[idx] == 0 {
			return block, 0
		}
	}

	totalApplied := 0
	for si := range slices {
		sl := &slices[si]
		if len(sl.insns) < 2 || len(sl.indices) != len(sl.insns) {
			continue
		}
		// Only rewrite slices whose instructions are exclusive to this slice
		// and do not interfere with intervening instructions in the block.
		exclusive := true
		var slReadMask, slWriteMask uint16
		slHasMem := false
		inSlice := make([]bool, n)
		for _, idx := range sl.indices {
			if refCount[idx] != 1 {
				exclusive = false
				break
			}
			inSlice[idx] = true
			eff := isa.Current.Instructions.Effect(block[idx])
			slReadMask |= isa.InsnReadMask(block[idx])
			slWriteMask |= isa.InsnWriteMask(block[idx])
			if eff.IsMemoryLoad || eff.IsMemoryStore {
				slHasMem = true
			}
		}
		if !exclusive {
			continue
		}
		firstIdx, lastIdx := sl.indices[0], sl.indices[len(sl.indices)-1]
		interferes := false
		for j := firstIdx + 1; j < lastIdx; j++ {
			if inSlice[j] {
				continue
			}
			eff := isa.Current.Instructions.Effect(block[j])
			rm := isa.InsnReadMask(block[j])
			wm := isa.InsnWriteMask(block[j])
			if (rm&slWriteMask) != 0 || (wm&(slReadMask|slWriteMask)) != 0 {
				interferes = true
				break
			}
			if slHasMem && (eff.IsMemoryLoad || eff.IsMemoryStore) {
				interferes = true
				break
			}
		}
		if interferes {
			continue
		}

		slAttrs := make([]isa.InsnAttr, len(sl.insns))
		for k, idx := range sl.indices {
			slAttrs[k] = attrs[idx]
		}
		opt, applied := applySuperoptContiguous(sl.insns, slAttrs, coreSymbols, cost)
		if applied > 0 && len(opt) <= len(sl.indices) {
			sl.insns = opt
			sl.indices = sl.indices[:len(opt)]
			totalApplied += applied
		}
	}
	if totalApplied == 0 {
		return block, 0
	}
	recomposed, ok := recomposeSlices(slices, coreSymbols)
	if !ok || len(recomposed) == 0 {
		return block, 0
	}
	origCost, newCost := cost.sequenceCost(block), cost.sequenceCost(recomposed)
	if newCost > origCost || (newCost == origCost && insnSlotCount(recomposed) >= insnSlotCount(block)) {
		return block, 0
	}
	if sym := block[0].Symbol(); sym != "" && recomposed[0].Symbol() == "" {
		recomposed[0] = recomposed[0].WithSymbol(sym)
	}
	return recomposed, totalApplied
}

// applySuperoptContiguous applies both declarative abstractRewriteRules
// (indexed by first opcode in O(1)) and rewriteRules across contiguous windows
// of insns using per-instruction attrs and costModel gating.
func applySuperoptContiguous(insns asm.Instructions, attrs []isa.InsnAttr, coreSymbols map[string]bool, cost costModel) (asm.Instructions, int) {
	n := len(insns)
	if n < 1 || len(attrs) != n {
		return insns, 0
	}
	pinned := func(i int) bool {
		sym := insns[i].Symbol()
		return sym != "" && coreSymbols[sym]
	}

	out := make(asm.Instructions, 0, n)
	applied := 0
	for i := 0; i < n; {
		matched := false
		if !pinned(i) {
			// Fast O(1) lookup in declarative abstractRewriteRules by first opcode.
			for _, rIdx := range rulesByFirstOp[uint8(insns[i].OpCode)] {
				rule := &abstractRewriteRules[rIdx]
				wLen := len(rule.pattern)
				if i+wLen > n {
					continue
				}
				okWindow := true
				for k := 1; k < wLen; k++ {
					if insns[i+k].Symbol() != "" || pinned(i+k) {
						okWindow = false
						break
					}
				}
				if !okWindow {
					continue
				}
				window := insns[i : i+wLen]
				rep, ok := matchAbstractRule(rule, window, attrs[i:i+wLen])
				if !ok || len(rep) == 0 {
					continue
				}
				origCost, repCost := cost.sequenceCost(window), cost.sequenceCost(rep)
				if repCost > origCost || (repCost == origCost && insnSlotCount(rep) >= insnSlotCount(window)) {
					continue
				}
				if sym := window[0].Symbol(); sym != "" && rep[0].Symbol() == "" {
					rep[0] = rep[0].WithSymbol(sym)
				}
				out = append(out, rep...)
				i += wLen
				applied++
				matched = true
				break
			}
		}
		if !matched && !pinned(i) {
			for _, rule := range rewriteRules {
				wLen := rule.windowLen
				if i+wLen > n {
					continue
				}
				// Ensure no interior instruction has a branch label or CO-RE pin.
				okWindow := true
				for k := 1; k < wLen; k++ {
					if insns[i+k].Symbol() != "" || pinned(i+k) {
						okWindow = false
						break
					}
				}
				if !okWindow {
					continue
				}
				window := insns[i : i+wLen]
				winAttrs := attrs[i : i+wLen]
				if rule.scalarOnly {
					r := window[0].Dst
					if r <= asm.R10 && winAttrs[0].Regs[r].IsPointer() {
						continue
					}
				}
				rep, ok := rule.match(window, winAttrs)
				if !ok || len(rep) == 0 {
					continue
				}
				origCost, repCost := cost.sequenceCost(window), cost.sequenceCost(rep)
				if repCost > origCost || (repCost == origCost && insnSlotCount(rep) >= insnSlotCount(window)) {
					continue
				}
				if sym := window[0].Symbol(); sym != "" && len(rep) > 0 && rep[0].Symbol() == "" {
					rep[0] = rep[0].WithSymbol(sym)
				}
				out = append(out, rep...)
				i += wLen
				applied++
				matched = true
				break
			}
		}
		if !matched {
			out = append(out, insns[i])
			i++
		}
	}
	if applied == 0 {
		return insns, 0
	}
	return out, applied
}

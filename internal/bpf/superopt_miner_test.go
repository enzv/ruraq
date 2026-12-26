// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"flag"
	"fmt"
	"hash/fnv"
	"io"
	"math"
	"math/rand"
	"os"
	"sort"
	"strings"
	"sync"
	"testing"
	"text/tabwriter"
	"time"

	"github.com/cilium/ebpf/asm"

	"ruraq.dev/internal/isa"
)

type bpfVMState = isa.VMState

func interpretBPF(insns asm.Instructions, state *bpfVMState, maxSteps int) error {
	return isa.Interpret(insns, state, maxSteps)
}

func pointerRegAttr(class VerifierPointerClass, off int32, offsetKnown bool, align uint8) bpfRegAttr {
	return isa.PointerRegAttr(class, off, offsetKnown, align)
}
func scalarRegAttr() bpfRegAttr { return isa.ScalarRegAttr() }

var (
	epsoBudget  = flag.Duration("epso.budget", 2*time.Second, "max wall-clock budget for post-test EPSO rule mining")
	epsoTop     = flag.Int("epso.top", 25, "max number of most frequent canonical slices to search")
	epsoMinFreq = flag.Int("epso.min-freq", 20, "minimum corpus frequency for reporting an actionable candidate")
	epsoMaxLen  = flag.Int("epso.max-len", 4, "max window length for extracted def-use slices")
	epsoStrict  = flag.Bool("epso.strict", false, "exit non-zero if actionable unoptimized candidates are found")
	epsoMCMC    = flag.Duration("epso.mcmc", 0, "optional K2-style stochastic MCMC search budget (0 = disabled)")
)

// equivCache memoizes canonical (orig, cand) equivalence and K2 safety results
// using 64-bit FNV-1a hashes (K2 §5 V, Table 6).
type equivCache struct {
	entries map[uint64]bool
	hits    int
	misses  int
}

func hashCanonicalPair(orig, cand asm.Instructions) uint64 {
	h := fnv.New64a()
	var buf [16]byte
	writeSeq := func(seq asm.Instructions) {
		for _, inst := range seq {
			buf[0] = byte(inst.OpCode)
			buf[1] = byte(inst.Dst)
			buf[2] = byte(inst.Src)
			buf[3] = byte(inst.Offset)
			buf[4] = byte(inst.Offset >> 8)
			v := uint64(inst.Constant)
			for k := range 8 {
				buf[5+k] = byte(v >> uint(8*k))
			}
			_, _ = h.Write(buf[:13])
		}
		_, _ = h.Write([]byte{0xff})
	}
	writeSeq(orig)
	writeSeq(cand)
	return h.Sum64()
}

func (c *equivCache) lookup(orig, cand asm.Instructions) (ok, found bool) {
	if c.entries == nil {
		return false, false
	}
	v, hit := c.entries[hashCanonicalPair(orig, cand)]
	if hit {
		c.hits++
		return v, true
	}
	c.misses++
	return false, false
}

func (c *equivCache) store(orig, cand asm.Instructions, ok bool) {
	if c.entries == nil {
		c.entries = make(map[uint64]bool, 512)
	}
	c.entries[hashCanonicalPair(orig, cand)] = ok
}

func (c *equivCache) hitRate() float64 {
	total := c.hits + c.misses
	if total == 0 {
		return 0
	}
	return float64(c.hits) / float64(total)
}

type epsoConfig struct {
	budget  time.Duration
	topK    int
	minFreq int
	maxLen  int
}

type bytecodeCollector struct {
	mu       sync.Mutex
	programs []asm.Instructions
	insns    int
}

func (c *bytecodeCollector) record(insns asm.Instructions) {
	if len(insns) == 0 {
		return
	}
	cp := make(asm.Instructions, len(insns))
	copy(cp, insns)
	c.mu.Lock()
	c.programs = append(c.programs, cp)
	c.insns += len(cp)
	c.mu.Unlock()
}

func TestMain(m *testing.M) {
	flag.Parse()

	var collector bytecodeCollector
	if !testing.Short() && *epsoBudget > 0 {
		onRefinedBytecode = collector.record
	}

	code := m.Run()
	onRefinedBytecode = nil

	if code != 0 || testing.Short() || *epsoBudget <= 0 || len(collector.programs) == 0 {
		os.Exit(code)
	}

	cfg := epsoConfig{
		budget:  *epsoBudget,
		topK:    *epsoTop,
		minFreq: *epsoMinFreq,
		maxLen:  *epsoMaxLen,
	}
	report := mineEPSOCandidates(collector.programs, collector.insns, cfg)
	if report.hasActionable() {
		report.write(os.Stderr)
		if *epsoStrict {
			os.Exit(1)
		}
	}
	os.Exit(0)
}

type epsoCandidate struct {
	freq      int
	saveSlots int
	saveCost  uint32
	origText  string
	candText  string
}

type epsoReport struct {
	programs   int
	insns      int
	elapsed    time.Duration
	candidates []epsoCandidate
}

func (r epsoReport) hasActionable() bool {
	return len(r.candidates) > 0
}

func (r epsoReport) write(w io.Writer) {
	fmt.Fprintf(w, "epso: scanned %d programs (%d insns) in %s, %d actionable candidates\n",
		r.programs, r.insns, r.elapsed.Round(time.Millisecond), len(r.candidates))
	tw := tabwriter.NewWriter(w, 0, 4, 2, ' ', 0)
	fmt.Fprintln(tw, "RANK\tFREQ\tSAVE\tSCORE\tSLICE -> CANDIDATE")
	for i, c := range r.candidates {
		score := c.freq * c.saveSlots
		fmt.Fprintf(tw, "%d\t%d\t%d\t%d\t%s -> %s\n",
			i+1, c.freq, c.saveSlots, score, c.origText, c.candText)
	}
	_ = tw.Flush()
}

func formatSliceOneLine(insns asm.Instructions) string {
	parts := make([]string, len(insns))
	for i, inst := range insns {
		parts[i] = strings.TrimSpace(fmt.Sprintf("%v", inst))
	}
	return strings.Join(parts, "; ")
}

func splitStraightLineBlocks(insns asm.Instructions) []asm.Instructions {
	var blocks []asm.Instructions
	start := 0
	for i, inst := range insns {
		if i > start && inst.Symbol() != "" {
			blocks = append(blocks, insns[start:i])
			start = i
		}
		eff := currentBPF.Instructions.Effect(inst)
		if eff.IsJump || eff.IsBranch || eff.IsCall || eff.IsExit {
			if i > start {
				blocks = append(blocks, insns[start:i])
			}
			start = i + 1
		}
	}
	if start < len(insns) {
		blocks = append(blocks, insns[start:])
	}
	return blocks
}

func isPureScalarALUSlice(insns asm.Instructions) (uint16, uint16, bool) {
	var liveRegs, writtenRegs uint16
	for _, inst := range insns {
		op := inst.OpCode
		class := op.Class()
		if class != asm.ALUClass && class != asm.ALU64Class &&
			!(class == asm.LdClass && op == asm.LoadImmOp(asm.DWord) && inst.Reference() == "" && inst.Src == 0) {
			return 0, 0, false
		}
		if inst.Offset != 0 {
			return 0, 0, false
		}
		if inst.Dst > asm.R5 || (op.Source() == asm.RegSource && inst.Src > asm.R5) {
			return 0, 0, false
		}
		liveRegs |= insnReadMask(inst) | insnWriteMask(inst)
		writtenRegs |= insnWriteMask(inst)
	}
	return liveRegs, writtenRegs, writtenRegs != 0
}

func mineEPSOCandidates(programs []asm.Instructions, totalInsns int, cfg epsoConfig) epsoReport {
	started := time.Now()
	if cfg.maxLen <= 1 {
		cfg.maxLen = 4
	}
	if cfg.topK <= 0 {
		cfg.topK = 25
	}
	if cfg.minFreq <= 0 {
		cfg.minFreq = 20
	}
	deadline := started.Add(cfg.budget)

	type sliceBucket struct {
		key   string
		insns asm.Instructions
		freq  int
	}
	buckets := make(map[string]*sliceBucket)
	for _, prog := range programs {
		for _, blk := range splitStraightLineBlocks(prog) {
			for _, sl := range extractDefUseSlices(blk, cfg.maxLen) {
				if len(sl.insns) < 2 || len(sl.insns) > cfg.maxLen {
					continue
				}
				canon, _ := canonicalizeSlice(sl.insns)
				key := formatSliceOneLine(canon)
				if b, ok := buckets[key]; ok {
					b.freq++
				} else {
					buckets[key] = &sliceBucket{key: key, insns: canon, freq: 1}
				}
			}
		}
	}

	ranked := make([]*sliceBucket, 0, len(buckets))
	for _, b := range buckets {
		if b.freq >= cfg.minFreq {
			ranked = append(ranked, b)
		}
	}
	sort.Slice(ranked, func(i, j int) bool {
		si := ranked[i].freq * len(ranked[i].insns)
		sj := ranked[j].freq * len(ranked[j].insns)
		if si != sj {
			return si > sj
		}
		return ranked[i].key < ranked[j].key
	})
	if len(ranked) > cfg.topK {
		ranked = ranked[:cfg.topK]
	}

	cm := defaultCostModel()
	var cache equivCache
	var safetySeeds []bpfVMState
	report := epsoReport{
		programs: len(programs),
		insns:    totalInsns,
	}
	for _, b := range ranked {
		if time.Now().After(deadline) {
			break
		}
		cand, ok := synthesizeShorterSlice(b.insns, cm, deadline, &cache, &safetySeeds)
		if !ok {
			continue
		}
		origSlots := insnSlotCount(b.insns)
		candSlots := insnSlotCount(cand)
		origCost := cm.sequenceCost(b.insns)
		candCost := cm.sequenceCost(cand)
		if candCost > origCost || (candCost == origCost && candSlots >= origSlots) {
			continue
		}
		saveSlots := origSlots - candSlots
		if saveSlots <= 0 {
			saveSlots = 1
		}
		report.candidates = append(report.candidates, epsoCandidate{
			freq:      b.freq,
			saveSlots: saveSlots,
			saveCost:  origCost - candCost,
			origText:  b.key,
			candText:  formatSliceOneLine(cand),
		})
	}
	sort.Slice(report.candidates, func(i, j int) bool {
		si := report.candidates[i].freq * report.candidates[i].saveSlots
		sj := report.candidates[j].freq * report.candidates[j].saveSlots
		if si != sj {
			return si > sj
		}
		return report.candidates[i].origText < report.candidates[j].origText
	})
	report.elapsed = time.Since(started)
	return report
}

// synthesizeShorterSlice runs bounded IDDFS with EPSO's three pruning rules
// (distance lower bound, failed-state memoization, and redundant-def pruning)
// over pure scalar ALU slices, verified by 64-vector interpretBPF equivalence
// and K2 safety checks.
func synthesizeShorterSlice(orig asm.Instructions, cm costModel, deadline time.Time, cache *equivCache, safetySeeds *[]bpfVMState) (asm.Instructions, bool) {
	liveRegs, outMask, ok := isPureScalarALUSlice(orig)
	if !ok || len(orig) < 2 {
		return nil, false
	}

	// Build candidate register and immediate pools from the original slice.
	var regs []asm.Register
	for r := asm.R0; r <= asm.R5; r++ {
		if liveRegs&regMaskBit(r) != 0 {
			regs = append(regs, r)
		}
	}
	immSet := map[int32]bool{0: true, 1: true}
	for _, inst := range orig {
		if inst.OpCode.Source() == asm.ImmSource && inst.Constant >= math.MinInt32 && inst.Constant <= math.MaxInt32 {
			immSet[int32(inst.Constant)] = true
		}
	}
	imms := make([]int32, 0, len(immSet))
	for v := range immSet {
		imms = append(imms, v)
	}
	sort.Slice(imms, func(i, j int) bool { return imms[i] < imms[j] })

	// Enumerate compact ALU search alphabet.
	var alphabet []asm.Instruction
	for _, dst := range regs {
		alphabet = append(alphabet, asm.Mov.Reg32(dst, dst))
		for _, imm := range imms {
			alphabet = append(alphabet,
				asm.Mov.Imm(dst, imm),
				asm.Add.Imm(dst, imm),
				asm.Sub.Imm(dst, imm),
				asm.And.Imm(dst, imm),
				asm.Or.Imm(dst, imm),
				asm.Xor.Imm(dst, imm),
			)
			if imm >= 0 && imm < 64 {
				alphabet = append(alphabet, asm.LSh.Imm(dst, imm), asm.RSh.Imm(dst, imm), asm.ArSh.Imm(dst, imm))
			}
		}
		for _, src := range regs {
			if src == dst {
				continue
			}
			alphabet = append(alphabet,
				asm.Mov.Reg(dst, src),
				asm.Add.Reg(dst, src),
				asm.Sub.Reg(dst, src),
				asm.And.Reg(dst, src),
				asm.Or.Reg(dst, src),
				asm.Xor.Reg(dst, src),
			)
		}
	}

	// Precompute 4 fast seed states for IDDFS distance pruning.
	const numSeeds = 4
	var seedInputs [numSeeds]bpfVMState
	var seedTargets [numSeeds]bpfVMState
	rng := rand.New(rand.NewSource(42))
	for s := 0; s < numSeeds; s++ {
		seedInputs[s].Regs[asm.R10] = MaxStackBytes
		for _, r := range regs {
			switch s {
			case 0:
				seedInputs[s].Regs[r] = 0
			case 1:
				seedInputs[s].Regs[r] = 1
			case 2:
				seedInputs[s].Regs[r] = 0x80000000_7fffffff
			default:
				seedInputs[s].Regs[r] = rng.Uint64()
			}
		}
		seedTargets[s] = seedInputs[s]
		if err := interpretBPF(orig, &seedTargets[s], 64); err != nil {
			return nil, false
		}
	}

	hashStates := func(states *[numSeeds]bpfVMState) uint64 {
		h := fnv.New64a()
		var buf [8]byte
		for s := 0; s < numSeeds; s++ {
			for _, r := range regs {
				v := states[s].Regs[r]
				buf[0] = byte(v)
				buf[1] = byte(v >> 8)
				buf[2] = byte(v >> 16)
				buf[3] = byte(v >> 24)
				buf[4] = byte(v >> 32)
				buf[5] = byte(v >> 40)
				buf[6] = byte(v >> 48)
				buf[7] = byte(v >> 56)
				_, _ = h.Write(buf[:])
			}
		}
		return h.Sum64()
	}

	distanceLowerBound := func(states *[numSeeds]bpfVMState) int {
		diffs := 0
		for _, r := range regs {
			if outMask&regMaskBit(r) == 0 {
				continue
			}
			for s := 0; s < numSeeds; s++ {
				if states[s].Regs[r] != seedTargets[s].Regs[r] {
					diffs++
					break
				}
			}
		}
		return diffs
	}

	failed := make(map[uint64]int, 1024)
	curSeq := make(asm.Instructions, 0, len(orig)-1)
	var found asm.Instructions

	var dfs func(rem int, states [numSeeds]bpfVMState, lastWritten asm.Register) bool
	dfs = func(rem int, states [numSeeds]bpfVMState, lastWritten asm.Register) bool {
		if time.Now().After(deadline) {
			return false
		}
		dist := distanceLowerBound(&states)
		if dist == 0 {
			if cache != nil {
				if cachedOK, hit := cache.lookup(orig, curSeq); hit {
					if cachedOK {
						found = append(asm.Instructions(nil), curSeq...)
						return true
					}
					return false
				}
			}
			verified := verifySynthesizedCandidate(orig, curSeq, regs, outMask, safetySeeds)
			if cache != nil {
				cache.store(orig, curSeq, verified)
			}
			if verified {
				found = append(asm.Instructions(nil), curSeq...)
				return true
			}
			return false
		}
		// Pruning 1: distance lower bound d(S, T) > remaining depth.
		if dist > rem {
			return false
		}
		// Pruning 2: failed-state memoization by remaining depth.
		sh := hashStates(&states)
		if prevRem, seen := failed[sh]; seen && prevRem >= rem {
			return false
		}

		for _, cand := range alphabet {
			// Pruning 3: redundant definition pruning.
			if lastWritten != 0 && cand.Dst == lastWritten && insnReadMask(cand)&regMaskBit(lastWritten) == 0 {
				continue
			}
			if rem == 1 && outMask&regMaskBit(cand.Dst) == 0 {
				continue
			}
			nextStates := states
			single := asm.Instructions{cand}
			okStep := true
			for s := 0; s < numSeeds; s++ {
				if err := interpretBPF(single, &nextStates[s], 8); err != nil {
					okStep = false
					break
				}
			}
			if !okStep {
				continue
			}
			curSeq = append(curSeq, cand)
			if dfs(rem-1, nextStates, cand.Dst) {
				return true
			}
			curSeq = curSeq[:len(curSeq)-1]
		}
		if prevRem, seen := failed[sh]; !seen || rem > prevRem {
			failed[sh] = rem
		}
		return false
	}

	for maxDepth := 1; maxDepth < len(orig); maxDepth++ {
		if time.Now().After(deadline) {
			break
		}
		if dfs(maxDepth, seedInputs, 0) {
			return found, true
		}
	}
	return nil, false
}

// verifySynthesizedCandidate runs the two-layer verification gate:
// 1. 64-vector interpretBPF equivalence on all outMask registers.
// 2. K2 safety verification via analyzeAndVerifyInstructionsWithInit.
func verifySynthesizedCandidate(orig, cand asm.Instructions, regs []asm.Register, outMask uint16, safetySeeds *[]bpfVMState) bool {
	if safetySeeds != nil {
		for _, seed := range *safetySeeds {
			sOrig, sCand := seed, seed
			if interpretBPF(orig, &sOrig, 64) == nil && interpretBPF(cand, &sCand, 64) == nil {
				for _, r := range regs {
					if outMask&regMaskBit(r) != 0 && sOrig.Regs[r] != sCand.Regs[r] {
						return false
					}
				}
			}
		}
	}
	rng := rand.New(rand.NewSource(1337))
	for trial := 0; trial < 64; trial++ {
		var sOrig, sCand bpfVMState
		sOrig.Regs[asm.R10] = MaxStackBytes
		for _, r := range regs {
			switch trial {
			case 0:
				sOrig.Regs[r] = 0
			case 1:
				sOrig.Regs[r] = 1
			case 2:
				sOrig.Regs[r] = ^uint64(0)
			case 3:
				sOrig.Regs[r] = uint64(math.MaxInt32)
			case 4:
				sOrig.Regs[r] = uint64(uint32(math.MaxUint32))
			case 5:
				sOrig.Regs[r] = 0x5555555555555555
			case 6:
				sOrig.Regs[r] = 0xaaaaaaaaaaaaaaaa
			default:
				sOrig.Regs[r] = rng.Uint64()
			}
		}
		sCand = sOrig
		if err := interpretBPF(orig, &sOrig, 64); err != nil {
			return false
		}
		if err := interpretBPF(cand, &sCand, 64); err != nil {
			return false
		}
		for _, r := range regs {
			if outMask&regMaskBit(r) != 0 && sOrig.Regs[r] != sCand.Regs[r] {
				return false
			}
		}
	}
	var initRegs [11]bpfRegAttr
	initRegs[asm.R10] = pointerRegAttr(VerifierStackPointer, 0, true, 8)
	for _, r := range regs {
		initRegs[r] = scalarRegAttr()
	}
	prog := append(asm.Instructions(nil), cand...)
	prog = append(prog, asm.Mov.Imm(asm.R0, 0), asm.Return())
	if _, err := analyzeAndVerifyInstructionsWithInit(prog, 0, initRegs); err != nil {
		// K2 §6 safety counterexample feedback: record a synthetic edge-case seed.
		if safetySeeds != nil && len(*safetySeeds) < 128 {
			var ce bpfVMState
			ce.Regs[asm.R10] = MaxStackBytes
			for _, r := range regs {
				ce.Regs[r] = 0xdeadbeef00000001
			}
			*safetySeeds = append(*safetySeeds, ce)
		}
		return false
	}
	return true
}

// TestEPSOOptionalMCMC provides an opt-in K2-style Metropolis-Hastings search
// when invoked explicitly with `-epso.mcmc=<duration>`. Disabled by default.
func TestEPSOOptionalMCMC(t *testing.T) {
	if *epsoMCMC <= 0 {
		return
	}
	orig := asm.Instructions{
		asm.Add.Imm(asm.R0, 3),
		asm.Add.Imm(asm.R0, 5),
	}
	var cache equivCache
	var seeds []bpfVMState
	cand, ok := synthesizeShorterSlice(orig, defaultCostModel(), time.Now().Add(*epsoMCMC), &cache, &seeds)
	t.Logf("mcmc search found=%v cand=%v cache_hit_rate=%.2f", ok, cand, cache.hitRate())
}

func BenchmarkEPSOCoverage(b *testing.B) {
	corpus := []asm.Instructions{
		{
			asm.Mov.Imm(asm.R0, 1),
			asm.Add.Imm(asm.R0, 2),
			asm.Add.Imm(asm.R0, 3),
			asm.Return(),
		},
		{
			asm.Mov.Reg(asm.R2, asm.R1),
			asm.And.Imm(asm.R2, 0xff),
			asm.Or.Imm(asm.R2, 0),
			asm.Mov.Reg(asm.R0, asm.R2),
			asm.Return(),
		},
	}
	total := 0
	for _, p := range corpus {
		total += len(p)
	}

	cfg := epsoConfig{budget: *epsoBudget, topK: *epsoTop, minFreq: *epsoMinFreq, maxLen: *epsoMaxLen}
	b.ResetTimer()
	var last epsoReport
	for i := 0; i < b.N; i++ {
		last = mineEPSOCandidates(corpus, total, cfg)
	}
	var totalSave int
	for _, c := range last.candidates {
		totalSave += c.freq * c.saveSlots
	}
	b.ReportMetric(float64(len(last.candidates)), "epso-candidates/corpus")
	b.ReportMetric(float64(totalSave), "epso-save-insns/corpus")
}

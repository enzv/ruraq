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
	epsoIDDFS   = flag.Duration("epso.iddfs", 0, "optional bounded IDDFS search budget (0 = disabled)")
)

type synthOutcome uint8

const (
	synthSamplePass synthOutcome = iota
	synthSampleMismatch
	synthUnsafe
	synthTimeout
	synthExhausted
)

func (o synthOutcome) String() string {
	switch o {
	case synthSamplePass:
		return "sample_pass"
	case synthSampleMismatch:
		return "sample_mismatch"
	case synthUnsafe:
		return "unsafe"
	case synthTimeout:
		return "timeout"
	case synthExhausted:
		return "exhausted"
	default:
		return "unknown"
	}
}

type sampleWitness struct {
	trial   int
	reg     asm.Register
	origVal uint64
	candVal uint64
}

type equivCacheEntry struct {
	orig    asm.Instructions
	cand    asm.Instructions
	outMask uint16
	ok      bool
}

// equivCache memoizes canonical (orig, cand, outMask) sample-validation results
// using 64-bit hashes with exact structural equality checks on lookup.
type equivCache struct {
	hashFn  func(orig, cand asm.Instructions, outMask uint16) uint64
	buckets map[uint64][]equivCacheEntry
	hits    int
	misses  int
}

func hashCanonicalPair(orig, cand asm.Instructions, outMask uint16) uint64 {
	h := fnv.New64a()
	var buf [16]byte
	buf[0] = byte(outMask)
	buf[1] = byte(outMask >> 8)
	_, _ = h.Write(buf[:2])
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

func (c *equivCache) key(orig, cand asm.Instructions, outMask uint16) uint64 {
	if c.hashFn != nil {
		return c.hashFn(orig, cand, outMask)
	}
	return hashCanonicalPair(orig, cand, outMask)
}

func (c *equivCache) lookup(orig, cand asm.Instructions, outMask uint16) (ok, found bool) {
	if c.buckets == nil {
		c.misses++
		return false, false
	}
	for _, e := range c.buckets[c.key(orig, cand, outMask)] {
		if e.outMask == outMask && insnsEqualExact(e.orig, orig) && insnsEqualExact(e.cand, cand) {
			c.hits++
			return e.ok, true
		}
	}
	c.misses++
	return false, false
}

func (c *equivCache) store(orig, cand asm.Instructions, outMask uint16, ok bool) {
	if c.buckets == nil {
		c.buckets = make(map[uint64][]equivCacheEntry, 512)
	}
	k := c.key(orig, cand, outMask)
	for i := range c.buckets[k] {
		e := &c.buckets[k][i]
		if e.outMask == outMask && insnsEqualExact(e.orig, orig) && insnsEqualExact(e.cand, cand) {
			e.ok = ok
			return
		}
	}
	c.buckets[k] = append(c.buckets[k], equivCacheEntry{
		orig:    append(asm.Instructions(nil), orig...),
		cand:    append(asm.Instructions(nil), cand...),
		outMask: outMask,
		ok:      ok,
	})
}

func (c *equivCache) hitRate() float64 {
	total := c.hits + c.misses
	if total == 0 {
		return 0
	}
	return float64(c.hits) / float64(total)
}

type epsoConfig struct {
	budget   time.Duration
	topK     int
	minFreq  int
	maxLen   int
	maxNodes int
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
	outcome   synthOutcome
	origText  string
	candText  string
}

type epsoReport struct {
	programs          int
	insns             int
	skippedIneligible int
	elapsed           time.Duration
	candidates        []epsoCandidate
}

func (r epsoReport) hasActionable() bool {
	return len(r.candidates) > 0
}

func (r epsoReport) write(w io.Writer) {
	fmt.Fprintf(w, "epso: scanned %d programs (%d insns, skipped %d ineligible slices) in %s, %d sample_pass candidates\n",
		r.programs, r.insns, r.skippedIneligible, r.elapsed.Round(time.Millisecond), len(r.candidates))
	tw := tabwriter.NewWriter(w, 0, 4, 2, ' ', 0)
	fmt.Fprintln(tw, "RANK\tFREQ\tSLOTS\tCOST\tSTATUS\tSLICE -> CANDIDATE")
	for i, c := range r.candidates {
		fmt.Fprintf(tw, "%d\t%d\t%d\t%d\t%s\t%s -> %s\n",
			i+1, c.freq, c.saveSlots, c.saveCost, c.outcome, c.origText, c.candText)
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

func splitStraightLineBlocks(insns asm.Instructions, coreSymbols map[string]bool) []asm.Instructions {
	var blocks []asm.Instructions
	start := 0
	for i, inst := range insns {
		if i > start && inst.Symbol() != "" {
			blocks = append(blocks, insns[start:i])
			start = i
		}
		if isSuperoptBlockBarrier(inst, coreSymbols) {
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
	skippedIneligible := 0
	for _, prog := range programs {
		for _, blk := range splitStraightLineBlocks(prog, nil) {
			for _, sl := range extractDefUseSlices(blk, cfg.maxLen) {
				if len(sl.insns) < 2 || len(sl.insns) > cfg.maxLen {
					continue
				}
				canon, _ := canonicalizeSlice(sl.insns)
				// Filter scalar synthesis eligibility BEFORE topK ranking so
				// frequent memory slices cannot shadow eligible ALU slices.
				if _, _, ok := isPureScalarALUSlice(canon); !ok {
					skippedIneligible++
					continue
				}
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
	report := epsoReport{
		programs:          len(programs),
		insns:             totalInsns,
		skippedIneligible: skippedIneligible,
	}
	for _, b := range ranked {
		if time.Now().After(deadline) {
			break
		}
		cand, outcome, _ := synthesizeShorterSlice(b.insns, cm, deadline, cfg.maxNodes, &cache)
		if outcome != synthSamplePass {
			continue
		}
		origSlots := insnSlotCount(b.insns)
		candSlots := insnSlotCount(cand)
		origCost := cm.sequenceCost(b.insns)
		candCost := cm.sequenceCost(cand)
		if candCost > origCost || (candCost == origCost && candSlots >= origSlots) {
			continue
		}
		report.candidates = append(report.candidates, epsoCandidate{
			freq:      b.freq,
			saveSlots: origSlots - candSlots,
			saveCost:  origCost - candCost,
			outcome:   outcome,
			origText:  b.key,
			candText:  formatSliceOneLine(cand),
		})
	}
	sort.Slice(report.candidates, func(i, j int) bool {
		si := report.candidates[i].freq * int(report.candidates[i].saveCost)
		sj := report.candidates[j].freq * int(report.candidates[j].saveCost)
		if si != sj {
			return si > sj
		}
		return report.candidates[i].origText < report.candidates[j].origText
	})
	report.elapsed = time.Since(started)
	return report
}

// synthesizeShorterSlice runs bounded IDDFS with EPSO's three pruning rules
// over pure scalar ALU slices, validated by 64-vector interpretBPF sampling
// and internal verifier safety checks.
func synthesizeShorterSlice(orig asm.Instructions, cm costModel, deadline time.Time, maxNodes int, cache *equivCache) (asm.Instructions, synthOutcome, int) {
	liveRegs, outMask, ok := isPureScalarALUSlice(orig)
	if !ok || len(orig) < 2 {
		return nil, synthExhausted, 0
	}

	var regs []asm.Register
	for r := asm.R0; r <= asm.R5; r++ {
		if liveRegs&regMaskBit(r) != 0 {
			regs = append(regs, r)
		}
	}
	immSet := map[int32]bool{0: true, 1: true}
	hasALU32 := false
	for _, inst := range orig {
		if inst.OpCode.Class() == asm.ALUClass {
			hasALU32 = true
		}
		if inst.OpCode.Source() == asm.ImmSource && inst.Constant >= math.MinInt32 && inst.Constant <= math.MaxInt32 {
			immSet[int32(inst.Constant)] = true
		}
	}
	imms := make([]int32, 0, len(immSet))
	for v := range immSet {
		imms = append(imms, v)
	}
	sort.Slice(imms, func(i, j int) bool { return imms[i] < imms[j] })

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
			if hasALU32 {
				alphabet = append(alphabet,
					asm.And.Imm32(dst, imm),
					asm.Or.Imm32(dst, imm),
					asm.Xor.Imm32(dst, imm),
				)
				if imm >= 0 && imm < 32 {
					alphabet = append(alphabet, asm.LSh.Imm32(dst, imm), asm.RSh.Imm32(dst, imm))
				}
			}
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
			return nil, synthExhausted, 0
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
	nodes := 0
	timedOut := false
	lastReject := synthExhausted

	var dfs func(rem int, states [numSeeds]bpfVMState, lastWritten asm.Register) bool
	dfs = func(rem int, states [numSeeds]bpfVMState, lastWritten asm.Register) bool {
		if (!deadline.IsZero() && time.Now().After(deadline)) || (maxNodes > 0 && nodes >= maxNodes) {
			timedOut = true
			return false
		}
		nodes++
		dist := distanceLowerBound(&states)
		if dist == 0 {
			if cache != nil {
				if cachedOK, hit := cache.lookup(orig, curSeq, outMask); hit {
					if cachedOK {
						found = append(asm.Instructions(nil), curSeq...)
						return true
					}
					return false
				}
			}
			outcome, _ := verifySynthesizedCandidate(orig, curSeq, regs, outMask)
			if cache != nil {
				cache.store(orig, curSeq, outMask, outcome == synthSamplePass)
			}
			if outcome == synthSamplePass {
				found = append(asm.Instructions(nil), curSeq...)
				return true
			}
			lastReject = outcome
			return false
		}
		if dist > rem {
			return false
		}
		sh := hashStates(&states)
		if prevRem, seen := failed[sh]; seen && prevRem >= rem {
			return false
		}

		for _, cand := range alphabet {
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
			if timedOut {
				return false
			}
		}
		if prevRem, seen := failed[sh]; !seen || rem > prevRem {
			failed[sh] = rem
		}
		return false
	}

	for maxDepth := 1; maxDepth < len(orig); maxDepth++ {
		if timedOut {
			return nil, synthTimeout, nodes
		}
		if dfs(maxDepth, seedInputs, 0) {
			return found, synthSamplePass, nodes
		}
	}
	if timedOut {
		return nil, synthTimeout, nodes
	}
	return nil, lastReject, nodes
}

// verifySynthesizedCandidate runs sample-based equivalence validation (64
// vectors) plus internal verifier safety checks, returning a concrete witness
// on mismatch without fabricating safety counterexamples.
func verifySynthesizedCandidate(orig, cand asm.Instructions, regs []asm.Register, outMask uint16) (synthOutcome, *sampleWitness) {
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
			return synthSampleMismatch, &sampleWitness{trial: trial}
		}
		if err := interpretBPF(cand, &sCand, 64); err != nil {
			return synthSampleMismatch, &sampleWitness{trial: trial}
		}
		for _, r := range regs {
			if outMask&regMaskBit(r) != 0 && sOrig.Regs[r] != sCand.Regs[r] {
				return synthSampleMismatch, &sampleWitness{
					trial:   trial,
					reg:     r,
					origVal: sOrig.Regs[r],
					candVal: sCand.Regs[r],
				}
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
		return synthUnsafe, nil
	}
	return synthSamplePass, nil
}

// TestEPSOOptionalIDDFS provides an opt-in bounded IDDFS search test when
// invoked explicitly with `-epso.iddfs=<duration>`. Disabled by default.
func TestEPSOOptionalIDDFS(t *testing.T) {
	if *epsoIDDFS <= 0 {
		return
	}
	orig := asm.Instructions{
		asm.Add.Imm(asm.R0, 3),
		asm.Add.Imm(asm.R0, 5),
	}
	var cache equivCache
	cand, outcome, nodes := synthesizeShorterSlice(orig, defaultCostModel(), time.Now().Add(*epsoIDDFS), 0, &cache)
	t.Logf("iddfs search outcome=%s nodes=%d cand=%v cache_hit_rate=%.2f", outcome, nodes, cand, cache.hitRate())
}

func TestEquivCacheCollisionSafety(t *testing.T) {
	cache := equivCache{
		hashFn: func(_, _ asm.Instructions, _ uint16) uint64 { return 0x1234 },
	}
	origA := asm.Instructions{asm.Add.Imm(asm.R0, 1), asm.Add.Imm(asm.R0, 2)}
	candA := asm.Instructions{asm.Add.Imm(asm.R0, 3)}
	origB := asm.Instructions{asm.Add.Imm(asm.R0, 4), asm.Add.Imm(asm.R0, 5)}
	candB := asm.Instructions{asm.Add.Imm(asm.R0, 99)}

	cache.store(origA, candA, regMaskBit(asm.R0), true)
	if ok, hit := cache.lookup(origB, candB, regMaskBit(asm.R0)); hit || ok {
		t.Fatalf("forced hash collision returned false hit: ok=%v hit=%v", ok, hit)
	}
	if ok, hit := cache.lookup(origA, candA, regMaskBit(asm.R0)); !hit || !ok {
		t.Fatalf("expected exact hit for origA/candA, got ok=%v hit=%v", ok, hit)
	}
}

func TestSplitStraightLineBlocksAtomicBarrier(t *testing.T) {
	insns := asm.Instructions{
		asm.Mov.Imm(asm.R0, 1),
		asm.Add.Imm(asm.R0, 2),
		asm.StoreXAdd(asm.R1, asm.R0, asm.DWord),
		asm.Add.Imm(asm.R0, 3),
		asm.Add.Imm(asm.R0, 4),
	}
	blocks := splitStraightLineBlocks(insns, nil)
	if len(blocks) != 2 {
		t.Fatalf("atomic barrier produced %d blocks, want 2", len(blocks))
	}
}

func TestMinerFiltersBeforeTopKAndSynthesizesALU32(t *testing.T) {
	// Memory slice appears 100 times; eligible ALU32 slice appears 25 times.
	// With topK=1, the ineligible memory slice must not shadow the ALU32 slice.
	var corpus []asm.Instructions
	for range 100 {
		corpus = append(corpus, asm.Instructions{
			asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord),
			asm.StoreMem(asm.R10, -16, asm.R0, asm.DWord),
			asm.Return(),
		})
	}
	mask := int32(-0x80000000) // 0x80000000 requires ALU32 AND32 to zero upper 32 bits
	for range 25 {
		corpus = append(corpus, asm.Instructions{
			asm.And.Imm32(asm.R0, mask),
			asm.And.Imm32(asm.R0, mask),
			asm.Return(),
		})
	}
	rep := mineEPSOCandidates(corpus, len(corpus)*3, epsoConfig{
		budget:   2 * time.Second,
		topK:     1,
		minFreq:  20,
		maxLen:   4,
		maxNodes: 2000,
	})
	if rep.skippedIneligible == 0 {
		t.Fatalf("expected ineligible memory slices to be counted, got 0")
	}
	if len(rep.candidates) != 1 {
		t.Fatalf("got %d candidates, want 1 ALU32 candidate (report=%+v)", len(rep.candidates), rep)
	}
	if rep.candidates[0].outcome != synthSamplePass || rep.candidates[0].saveSlots != 1 {
		t.Fatalf("unexpected ALU32 candidate: %+v", rep.candidates[0])
	}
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
	if last.programs == 0 {
		b.Fatal("BenchmarkEPSOCoverage scanned 0 programs")
	}
	var totalSave int
	for _, c := range last.candidates {
		totalSave += c.freq * c.saveSlots
	}
	b.ReportMetric(float64(len(last.candidates)), "epso-candidates/corpus")
	b.ReportMetric(float64(totalSave), "epso-save-insns/corpus")
}

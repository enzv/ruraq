// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"ruraq.dev/internal/mir"
)

const entryErrnoErrorPrefix = "entry error must be nil or syscall.Errno in the Linux errno range"

type errnoWitnessKind uint8

const (
	errnoWitnessNone errnoWitnessKind = iota
	errnoWitnessSentinel
	errnoWitnessOutOfRange
	errnoWitnessUnresolvedCall
	errnoWitnessUnknownAlias
	errnoWitnessUnprovenCycle
	errnoWitnessUnsupported
)

type errnoWitness struct {
	kind     errnoWitnessKind
	producer string
	sentinel string
	index    int
	detail   string
}

type errnoFact struct {
	outcomes mir.ErrorOutcome
	params   uint64
	witness  errnoWitness
}

func (f errnoFact) permittedForEntry() bool {
	return f.outcomes != 0 && f.params == 0 && (f.outcomes&^mir.ErrorOutcomeEntryPermitted) == 0
}

func mergeErrnoFact(dst *errnoFact, src errnoFact) bool {
	newOutcomes := dst.outcomes | src.outcomes
	newParams := dst.params | src.params
	changed := newOutcomes != dst.outcomes || newParams != dst.params
	dst.outcomes = newOutcomes
	dst.params = newParams
	if dst.witness.kind == errnoWitnessNone && src.witness.kind != errnoWitnessNone {
		dst.witness = src.witness
	}
	return changed
}

func (w errnoWitness) format() string {
	switch w.kind {
	case errnoWitnessSentinel:
		if w.producer != "" && w.sentinel != "" {
			return fmt.Sprintf("result %d of %s may contain %s", w.index, w.producer, w.sentinel)
		}
		if w.sentinel != "" {
			return fmt.Sprintf("incoming error may contain %s", w.sentinel)
		}
		return "incoming error may contain a non-errno sentinel"
	case errnoWitnessOutOfRange:
		return fmt.Sprintf("the propagated errno magnitude is outside the proven range 0..%d", mir.MaxLinuxErrno)
	case errnoWitnessUnresolvedCall:
		if w.producer != "" {
			return fmt.Sprintf("an incoming error originates from unsupported call %s", w.producer)
		}
		return "an incoming error originates from an unresolved call"
	case errnoWitnessUnknownAlias:
		return "an incoming error originates from an escaped or aliased memory location"
	case errnoWitnessUnprovenCycle:
		return "an incoming error depends on an unproven cycle"
	case errnoWitnessUnsupported:
		if w.detail != "" {
			return w.detail
		}
	}
	return ""
}

func formatEntryErrnoDiagnostic(fact errnoFact) string {
	if detail := fact.witness.format(); detail != "" {
		return entryErrnoErrorPrefix + ": " + detail
	}
	return entryErrnoErrorPrefix
}

type errnoSummaryCache struct {
	pkgPath   string
	analyses  map[*FunctionIR]*functionAnalysis
	summaries map[*FunctionIR][]errnoFact
	visiting  map[*FunctionIR]bool
}

func newErrnoSummaryCache(pkgPath string, analyses map[*FunctionIR]*functionAnalysis) *errnoSummaryCache {
	return &errnoSummaryCache{
		pkgPath:   pkgPath,
		analyses:  analyses,
		summaries: make(map[*FunctionIR][]errnoFact),
		visiting:  make(map[*FunctionIR]bool),
	}
}

func (c *errnoSummaryCache) summarize(callee *FunctionIR) []errnoFact {
	if c == nil || callee == nil || callee.Signature == nil {
		return nil
	}
	if cached, ok := c.summaries[callee]; ok {
		return cached
	}
	results := callee.Signature.Results()
	if results == nil || results.Len() == 0 {
		return nil
	}
	resCount := results.Len()
	if c.visiting[callee] {
		out := make([]errnoFact, resCount)
		for i := range out {
			if isErrorType(results.At(i).Type()) {
				out[i] = errnoFact{
					outcomes: mir.ErrorOutcomeUnknown,
					witness:  errnoWitness{kind: errnoWitnessUnprovenCycle},
				}
			}
		}
		return out
	}
	if len(callee.Blocks) == 0 {
		out := make([]errnoFact, resCount)
		for i := range out {
			if isErrorType(results.At(i).Type()) {
				out[i] = errnoFact{
					outcomes: mir.ErrorOutcomeUnknown,
					witness:  errnoWitness{kind: errnoWitnessUnresolvedCall, producer: callee.RelName},
				}
			}
		}
		c.summaries[callee] = out
		return out
	}

	c.visiting[callee] = true
	defer delete(c.visiting, callee)

	reachable := reachableBlockSetIR(callee)
	out := make([]errnoFact, resCount)
	sawReturn := false
	var calleeAnalysis *functionAnalysis
	if c.analyses != nil {
		calleeAnalysis = c.analyses[callee]
	}

	for _, blk := range callee.Blocks {
		if blk == nil || (len(reachable) > 0 && !reachable[blk]) {
			continue
		}
		for _, inst := range blk.Instructions {
			if inst == nil || inst.Operation != IROpReturn {
				continue
			}
			sawReturn = true
			if len(inst.Args) != resCount {
				for i := range out {
					if isErrorType(results.At(i).Type()) {
						mergeErrnoFact(&out[i], errnoFact{
							outcomes: mir.ErrorOutcomeUnknown,
							witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "mismatched callee return arity"},
						})
					}
				}
				continue
			}
			for i := 0; i < resCount; i++ {
				if !isErrorType(results.At(i).Type()) {
					continue
				}
				f := analyzeErrnoValueIR(callee, inst.Args[i], c.pkgPath, calleeAnalysis, true, c)
				mergeErrnoFact(&out[i], f)
			}
		}
	}

	for i := 0; i < resCount; i++ {
		if !isErrorType(results.At(i).Type()) {
			continue
		}
		if !sawReturn || (out[i].outcomes == 0 && out[i].params == 0) {
			out[i] = errnoFact{
				outcomes: mir.ErrorOutcomeUnknown,
				witness:  errnoWitness{kind: errnoWitnessUnprovenCycle},
			}
		}
	}

	c.summaries[callee] = out
	return out
}

// validateEntryErrnoReturnIR checks that retVal at an errno-returning entry
// hook has a proven representation in the hook ABI, returning an empty string
// when accepted or a deterministic diagnostic message when rejected.
func validateEntryErrnoReturnIR(fn *FunctionIR, retVal ValueID, pkgPath string, analysis *functionAnalysis, cache *errnoSummaryCache) string {
	if fn == nil || retVal == NoValue {
		return entryErrnoErrorPrefix
	}
	fact := analyzeErrnoValueIR(fn, retVal, pkgPath, analysis, false, cache)
	if fact.permittedForEntry() {
		return ""
	}
	if legacyDirectErrnoResultIR(fn, retVal) {
		return ""
	}
	return formatEntryErrnoDiagnostic(fact)
}

func reachableBlockSetIR(fn *FunctionIR) map[*BlockIR]bool {
	if fn == nil || len(fn.Blocks) == 0 || fn.Blocks[0] == nil {
		return nil
	}
	seen := map[*BlockIR]bool{fn.Blocks[0]: true}
	queue := []*BlockIR{fn.Blocks[0]}
	for len(queue) > 0 {
		blk := queue[0]
		queue = queue[1:]
		for _, succ := range blk.Successors {
			if succ != nil && !seen[succ] {
				seen[succ] = true
				queue = append(queue, succ)
			}
		}
	}
	return seen
}

func analyzeErrnoValueIR(fn *FunctionIR, root ValueID, pkgPath string, analysis *functionAnalysis, allowParams bool, cache *errnoSummaryCache) errnoFact {
	if fn == nil || root == NoValue {
		return errnoFact{
			outcomes: mir.ErrorOutcomeUnknown,
			witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "missing return value"},
		}
	}
	reachable := reachableBlockSetIR(fn)
	paramIdx := make(map[ValueID]int, len(fn.Params))
	for i, pid := range fn.Params {
		paramIdx[pid] = i
	}

	nodes := make(map[ValueID]bool)
	deps := make(map[ValueID][]ValueID)
	revDeps := make(map[ValueID][]ValueID)
	base := make(map[ValueID]errnoFact)

	var discover []ValueID
	enqueueDiscover := func(id ValueID) {
		if !nodes[id] {
			nodes[id] = true
			discover = append(discover, id)
		}
	}
	enqueueDiscover(root)

	for len(discover) > 0 {
		id := discover[0]
		discover = discover[1:]
		bf, nodeDeps := errnoNodeTransferIR(fn, id, pkgPath, analysis, reachable, paramIdx, allowParams, cache)
		base[id] = bf
		if len(nodeDeps) > 0 {
			deps[id] = nodeDeps
			for _, dep := range nodeDeps {
				enqueueDiscover(dep)
				revDeps[dep] = append(revDeps[dep], id)
			}
		}
	}

	order := make([]ValueID, 0, len(nodes))
	for id := range nodes {
		order = append(order, id)
	}
	slices.Sort(order)

	facts := make(map[ValueID]errnoFact, len(nodes))
	inQueue := make(map[ValueID]bool, len(nodes))
	var queue []ValueID
	push := func(id ValueID) {
		if !inQueue[id] {
			inQueue[id] = true
			queue = append(queue, id)
		}
	}

	for _, id := range order {
		f := base[id]
		facts[id] = f
		if f.outcomes != 0 || f.params != 0 {
			push(id)
		}
	}

	propagate := func() {
		for len(queue) > 0 {
			u := queue[0]
			queue = queue[1:]
			inQueue[u] = false
			fu := facts[u]
			for _, v := range revDeps[u] {
				fv := facts[v]
				if mergeErrnoFact(&fv, fu) {
					facts[v] = fv
					push(v)
				}
			}
		}
	}

	// Phase 1: monotone propagation from seeded producers, constants, and params.
	propagate()

	// Phase 2: any reachable dependency that remains empty after convergence
	// belongs to an unseeded cycle; promote it to unknown and re-propagate.
	for _, id := range order {
		f := facts[id]
		if f.outcomes == 0 && f.params == 0 {
			facts[id] = errnoFact{
				outcomes: mir.ErrorOutcomeUnknown,
				witness:  errnoWitness{kind: errnoWitnessUnprovenCycle},
			}
			push(id)
		}
	}
	propagate()

	return facts[root]
}

func errnoNodeTransferIR(
	fn *FunctionIR,
	id ValueID,
	pkgPath string,
	analysis *functionAnalysis,
	reachable map[*BlockIR]bool,
	paramIdx map[ValueID]int,
	allowParams bool,
	cache *errnoSummaryCache,
) (errnoFact, []ValueID) {
	val := fn.Value(id)
	if val == nil {
		return errnoFact{
			outcomes: mir.ErrorOutcomeUnknown,
			witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "missing IR value"},
		}, nil
	}
	if val.Kind == ValConst {
		if val.Const == nil {
			return errnoFact{outcomes: mir.ErrorOutcomeNil}, nil
		}
		return errnoFact{
			outcomes: mir.ErrorOutcomeUnknown,
			witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "non-nil constant is not a valid error"},
		}, nil
	}
	if val.Kind == ValParam {
		if allowParams {
			if idx, ok := paramIdx[id]; ok && idx >= 0 && idx < 64 && isErrorType(val.Type) {
				return errnoFact{params: uint64(1) << uint(idx)}, nil
			}
		}
		return errnoFact{
			outcomes: mir.ErrorOutcomeUnknown,
			witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "an incoming error originates from a parameter without an errno proof"},
		}, nil
	}
	if val.Def == nil {
		return errnoFact{
			outcomes: mir.ErrorOutcomeUnknown,
			witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "an incoming error originates from a global or external value"},
		}, nil
	}

	inst := val.Def
	switch inst.Operation {
	case IROpMakeInterface:
		return errnoMakeInterfaceTransferIR(fn, inst, analysis), nil

	case IROpChangeType, IROpConvert:
		if len(inst.Args) == 1 && isErrorType(val.Type) {
			if src := fn.Value(inst.Args[0]); src != nil && isErrorType(src.Type) {
				return errnoFact{}, []ValueID{src.ID}
			}
		}
		return errnoFact{
			outcomes: mir.ErrorOutcomeUnknown,
			witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "conversion does not preserve error representation"},
		}, nil

	case IROpCall:
		if !isErrorType(val.Type) || inst.Call == nil {
			return errnoFact{
				outcomes: mir.ErrorOutcomeUnknown,
				witness:  errnoWitness{kind: errnoWitnessUnresolvedCall},
			}, nil
		}
		return errnoCallResultTransferIR(inst.Call, 1, 0, pkgPath, cache)

	case IROpExtract:
		if len(inst.Args) != 1 || !isErrorType(val.Type) {
			return errnoFact{
				outcomes: mir.ErrorOutcomeUnknown,
				witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "extracted value is not an error"},
			}, nil
		}
		tupleVal := fn.Value(inst.Args[0])
		if tupleVal == nil || tupleVal.Def == nil || tupleVal.Def.Operation != IROpCall || tupleVal.Def.Call == nil {
			return errnoFact{
				outcomes: mir.ErrorOutcomeUnknown,
				witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "extracted error does not originate from a call"},
			}, nil
		}
		tupleTyp, ok := types.Unalias(tupleVal.Type).(*types.Tuple)
		if !ok || tupleTyp.Len() <= 0 {
			return errnoFact{
				outcomes: mir.ErrorOutcomeUnknown,
				witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "extracted error does not have a tuple call result"},
			}, nil
		}
		return errnoCallResultTransferIR(tupleVal.Def.Call, tupleTyp.Len(), inst.FieldIdx, pkgPath, cache)

	case IROpPhi:
		var incoming []ValueID
		for _, edge := range inst.PhiEdges {
			if edge.Pred != nil && len(reachable) > 0 && !reachable[edge.Pred] {
				continue
			}
			incoming = append(incoming, edge.Value)
		}
		if len(incoming) == 0 {
			return errnoFact{
				outcomes: mir.ErrorOutcomeUnknown,
				witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "phi has no reachable incoming edges"},
			}, nil
		}
		return errnoFact{}, incoming

	case IROpUnOp:
		if inst.Token != token.MUL || len(inst.Args) != 1 {
			return errnoFact{
				outcomes: mir.ErrorOutcomeUnknown,
				witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "unsupported unary operation on error"},
			}, nil
		}
		stores, ok := restrictedLocalErrorSlotStoresIR(fn, inst.Args[0])
		if !ok {
			return errnoFact{
				outcomes: mir.ErrorOutcomeUnknown,
				witness:  errnoWitness{kind: errnoWitnessUnknownAlias},
			}, nil
		}
		// Include initial zero value (nil) conservatively for flow-insensitive local cell.
		return errnoFact{outcomes: mir.ErrorOutcomeNil}, stores

	default:
		return errnoFact{
			outcomes: mir.ErrorOutcomeUnknown,
			witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "unsupported error origin"},
		}, nil
	}
}

func errnoMakeInterfaceTransferIR(fn *FunctionIR, inst *InstructionIR, analysis *functionAnalysis) errnoFact {
	if len(inst.Args) != 1 {
		return errnoFact{
			outcomes: mir.ErrorOutcomeUnknown,
			witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "malformed interface construction"},
		}
	}
	concrete := fn.Value(inst.Args[0])
	if concrete == nil || !isSyscallErrnoType(concrete.Type) {
		return errnoFact{
			outcomes: mir.ErrorOutcomeUnknown,
			witness:  errnoWitness{kind: errnoWitnessUnsupported, detail: "concrete error type is not syscall.Errno"},
		}
	}
	if concrete.Kind == ValConst && concrete.Const != nil {
		number, ok := constant.Uint64Val(concrete.Const)
		if !ok || number > mir.MaxLinuxErrno {
			return errnoFact{
				outcomes: mir.ErrorOutcomeUnknown,
				witness:  errnoWitness{kind: errnoWitnessOutOfRange},
			}
		}
		if number == 0 {
			return errnoFact{outcomes: mir.ErrorOutcomeBoxedZero}
		}
		return errnoFact{outcomes: mir.ErrorOutcomeBoundedErrno}
	}
	if analysis != nil {
		bounds := analysis.RangeBeforeIR(inst, concrete.ID)
		if bounds.IsInt64() && bounds.Min >= 0 && bounds.Max <= mir.MaxLinuxErrno {
			if bounds.Max == 0 {
				return errnoFact{outcomes: mir.ErrorOutcomeBoxedZero}
			}
			if bounds.Min >= 1 {
				return errnoFact{outcomes: mir.ErrorOutcomeBoundedErrno}
			}
			return errnoFact{outcomes: mir.ErrorOutcomeBoxedZero | mir.ErrorOutcomeBoundedErrno}
		}
	}
	return errnoFact{
		outcomes: mir.ErrorOutcomeUnknown,
		witness:  errnoWitness{kind: errnoWitnessOutOfRange},
	}
}

func errnoCallResultTransferIR(call *CallCommonIR, resultCount, resultIndex int, pkgPath string, cache *errnoSummaryCache) (errnoFact, []ValueID) {
	ext := call.ExternalFunction()
	if contract, ok := mir.ResolveErrorResultContract(ext, pkgPath); ok {
		if contract.ResultCount == resultCount && contract.ResultIndex == resultIndex {
			fact := errnoFact{outcomes: contract.Outcomes}
			if contract.Outcomes&mir.ErrorOutcomeSentinel != 0 {
				fact.witness = errnoWitness{
					kind:     errnoWitnessSentinel,
					producer: contract.Producer,
					sentinel: contract.Sentinel,
					index:    resultIndex,
				}
			}
			return fact, nil
		}
	}
	if cache != nil && call.StaticCallee != nil && call.StaticResolution.VisitsBody() &&
		len(call.StaticCallee.Blocks) > 0 && len(call.Args) == len(call.StaticCallee.Params) {
		summaries := cache.summarize(call.StaticCallee)
		if len(summaries) == resultCount && resultIndex >= 0 && resultIndex < len(summaries) {
			s := summaries[resultIndex]
			fact := errnoFact{outcomes: s.outcomes, witness: s.witness}
			var argDeps []ValueID
			for p := 0; p < len(call.Args) && p < 64; p++ {
				if s.params&(uint64(1)<<uint(p)) != 0 {
					argDeps = append(argDeps, call.Args[p])
				}
			}
			return fact, argDeps
		}
	}
	return errnoFact{
		outcomes: mir.ErrorOutcomeUnknown,
		witness: errnoWitness{
			kind:     errnoWitnessUnresolvedCall,
			producer: externalCallDisplayName(ext),
			index:    resultIndex,
		},
	}, nil
}

func externalCallDisplayName(ext *ExternalFunc) string {
	if ext == nil {
		return ""
	}
	pkg := ext.PkgPath
	name := ext.Name
	if pkg == "" && ext.Origin != nil {
		pkg = ext.Origin.PkgPath
		if name == "" {
			name = ext.Origin.Name
		}
	}
	if pkg != "" && name != "" {
		return pkg + "." + name
	}
	return name
}

func restrictedLocalErrorSlotStoresIR(fn *FunctionIR, slotID ValueID) ([]ValueID, bool) {
	slot := fn.Value(slotID)
	if slot == nil || slot.Def == nil || slot.Def.Operation != IROpAlloc || slot.Def.Heap {
		return nil, false
	}
	ptr, ok := types.Unalias(slot.Type).(*types.Pointer)
	if !ok || !isErrorType(ptr.Elem()) {
		return nil, false
	}
	var stores []ValueID
	for _, use := range slot.Users {
		if use == nil {
			continue
		}
		switch use.Operation {
		case IROpStore:
			if len(use.Args) != 2 || use.Args[0] != slot.ID {
				return nil, false
			}
			stores = append(stores, use.Args[1])
		case IROpUnOp:
			if use.Token != token.MUL || len(use.Args) != 1 || use.Args[0] != slot.ID {
				return nil, false
			}
		default:
			return nil, false
		}
	}
	return stores, true
}

// legacyDirectErrnoResultIR preserves backwards compatibility for existing
// entry hooks that return direct dynamic syscall.Errno(x) expressions (such as
// LSM prior-decision returns or map-configured errno values) without allowing
// unbounded dynamic errnos to seed new proofs through calls, extracts, or
// mixed joins.
func legacyDirectErrnoResultIR(fn *FunctionIR, root ValueID) bool {
	if fn == nil || root == NoValue {
		return false
	}
	reachable := reachableBlockSetIR(fn)

	const (
		legacyEmpty uint8 = 0
		legacyOK    uint8 = 1 << 0
		legacyBad   uint8 = 1 << 1
	)

	nodes := make(map[ValueID]bool)
	revDeps := make(map[ValueID][]ValueID)
	base := make(map[ValueID]uint8)

	var discover []ValueID
	enqueueDiscover := func(id ValueID) {
		if !nodes[id] {
			nodes[id] = true
			discover = append(discover, id)
		}
	}
	enqueueDiscover(root)

	for len(discover) > 0 {
		id := discover[0]
		discover = discover[1:]
		b, nodeDeps := legacyErrnoNodeTransferIR(fn, id, reachable)
		base[id] = b
		for _, dep := range nodeDeps {
			enqueueDiscover(dep)
			revDeps[dep] = append(revDeps[dep], id)
		}
	}

	order := make([]ValueID, 0, len(nodes))
	for id := range nodes {
		order = append(order, id)
	}
	slices.Sort(order)

	state := make(map[ValueID]uint8, len(nodes))
	inQueue := make(map[ValueID]bool, len(nodes))
	var queue []ValueID
	push := func(id ValueID) {
		if !inQueue[id] {
			inQueue[id] = true
			queue = append(queue, id)
		}
	}
	for _, id := range order {
		state[id] = base[id]
		if state[id] != legacyEmpty {
			push(id)
		}
	}

	propagate := func() {
		for len(queue) > 0 {
			u := queue[0]
			queue = queue[1:]
			inQueue[u] = false
			su := state[u]
			for _, v := range revDeps[u] {
				if next := state[v] | su; next != state[v] {
					state[v] = next
					push(v)
				}
			}
		}
	}
	propagate()

	for _, id := range order {
		if state[id] == legacyEmpty {
			state[id] = legacyBad
			push(id)
		}
	}
	propagate()

	return state[root] == legacyOK
}

func legacyErrnoNodeTransferIR(fn *FunctionIR, id ValueID, reachable map[*BlockIR]bool) (uint8, []ValueID) {
	const (
		legacyEmpty uint8 = 0
		legacyOK    uint8 = 1 << 0
		legacyBad   uint8 = 1 << 1
	)
	val := fn.Value(id)
	if val == nil {
		return legacyBad, nil
	}
	if val.Kind == ValConst {
		if val.Const == nil {
			return legacyOK, nil
		}
		return legacyBad, nil
	}
	if val.Def == nil {
		return legacyBad, nil
	}
	inst := val.Def
	switch inst.Operation {
	case IROpMakeInterface:
		if len(inst.Args) != 1 {
			return legacyBad, nil
		}
		concrete := fn.Value(inst.Args[0])
		if concrete == nil || !isSyscallErrnoType(concrete.Type) {
			return legacyBad, nil
		}
		if concrete.Kind == ValConst && concrete.Const != nil {
			number, ok := constant.Uint64Val(concrete.Const)
			if !ok || number > mir.MaxLinuxErrno {
				return legacyBad, nil
			}
		}
		return legacyOK, nil
	case IROpChangeType, IROpConvert:
		if len(inst.Args) == 1 && isErrorType(val.Type) {
			if src := fn.Value(inst.Args[0]); src != nil && isErrorType(src.Type) {
				return legacyEmpty, []ValueID{src.ID}
			}
		}
		return legacyBad, nil
	case IROpPhi:
		var incoming []ValueID
		for _, edge := range inst.PhiEdges {
			if edge.Pred != nil && len(reachable) > 0 && !reachable[edge.Pred] {
				continue
			}
			incoming = append(incoming, edge.Value)
		}
		if len(incoming) == 0 {
			return legacyBad, nil
		}
		return legacyEmpty, incoming
	case IROpUnOp:
		if inst.Token != token.MUL || len(inst.Args) != 1 {
			return legacyBad, nil
		}
		stores, ok := restrictedLocalErrorSlotStoresIR(fn, inst.Args[0])
		if !ok {
			return legacyBad, nil
		}
		return legacyOK, stores
	default:
		return legacyBad, nil
	}
}

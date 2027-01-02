// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package bpf

import (
	"cmp"
	"errors"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"sort"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/check"
	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/mir"
)

type repeatedDeferStorageIR struct {
	plan   check.RepeatedDeferPlanIR
	offset int16
}

func (b *backend) deferLoopCountOffset(storage repeatedDeferStorageIR) int16 {
	return int16(int64(storage.offset) + storage.plan.CountOffset)
}

func (b *backend) deferLoopArgumentOffset(storage repeatedDeferStorageIR, slot, argument int) int16 {
	offset := int64(storage.offset) + storage.plan.RecordOffset + int64(slot)*storage.plan.RecordSize + storage.plan.ArgumentSlots[argument]
	return int16(offset)
}

func (b *backend) storeDeferImmediate(offset int16, value int64, size int) {
	if size == 8 {
		b.emit(asm.Mov.Imm(asm.R0, int32(value)), asm.StoreMem(asm.R10, offset, asm.R0, asm.DWord))
		return
	}
	b.emit(asm.StoreImm(asm.R10, offset, value, asmSize(size)))
}

func (b *backend) lowerRepeatedDeferRegistration(deferred *InstructionIR, storage repeatedDeferStorageIR) error {
	if deferred == nil || deferred.Operation != IROpDefer || storage.plan.MaxCalls <= 0 || len(storage.plan.Arguments) != len(storage.plan.ArgumentSizes) {
		return FormatError("repeated defer has an incomplete stack plan")
	}
	done := b.newLabel("defer_loop_registered")
	for slot := range storage.plan.MaxCalls {
		next := b.newLabel("defer_loop_next_slot")
		b.emit(
			asm.LoadMem(asm.R0, asm.R10, b.deferLoopCountOffset(storage), asm.DWord),
			asm.JNE.Imm(asm.R0, int32(slot), next),
		)
		for index, argument := range storage.plan.Arguments {
			value := b.irFunction.Value(argument)
			if value == nil {
				return FormatError("repeated defer argument has no IR value")
			}
			if err := b.loadIR(argument, asm.R0); err != nil {
				return err
			}
			b.normalize(asm.R0, value.Type)
			b.emit(asm.StoreMem(asm.R10, b.deferLoopArgumentOffset(storage, slot, index), asm.R0, asmSize(int(storage.plan.ArgumentSizes[index]))))
		}
		b.storeDeferImmediate(b.deferLoopCountOffset(storage), int64(slot+1), 8)
		b.emit(asm.Ja.Label(done))
		b.mark(next)
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerRepeatedDeferredCalls(deferred *InstructionIR, storage repeatedDeferStorageIR) error {
	if deferred == nil || deferred.Operation != IROpDefer {
		return FormatError("repeated defer has no IR instruction")
	}
	for slot := storage.plan.MaxCalls - 1; slot >= 0; slot-- {
		skip := b.newLabel("defer_loop_skip")
		b.emit(
			asm.LoadMem(asm.R0, asm.R10, b.deferLoopCountOffset(storage), asm.DWord),
			asm.JLE.Imm(asm.R0, int32(slot), skip),
		)
		b.deferOverrides = make(map[ValueID][]int16, len(storage.plan.Arguments))
		b.deferOverrideUses = make(map[ValueID]int, len(storage.plan.Arguments))
		for index, argument := range storage.plan.Arguments {
			b.deferOverrides[argument] = append(b.deferOverrides[argument], b.deferLoopArgumentOffset(storage, slot, index))
		}
		err := b.lowerDeferredCall(deferred)
		usedAllArguments := true
		for argument, offsets := range b.deferOverrides {
			if b.deferOverrideUses[argument] != len(offsets) {
				usedAllArguments = false
			}
		}
		b.deferOverrides = make(map[ValueID][]int16)
		b.deferOverrideUses = make(map[ValueID]int)
		if err != nil {
			return err
		}
		if !usedAllArguments {
			return FormatError("deferred packet-store lowering did not consume its saved arguments")
		}
		b.mark(skip)
	}
	return nil
}

type unwindLowerer struct{}

func (l *unwindLowerer) reservedRegs(_ *FunctionIR) []asm.Register { return nil }

func (l *unwindLowerer) reserveStack(_ *backend) error { return nil }

func (l *unwindLowerer) lower(_ *backend, _ *BlockIR, _ *InstructionIR) (bool, error) {
	return false, nil
}

type ExtraSubprogram struct {
	Symbol       string
	Instructions asm.Instructions
	Metadata     *btf.Func
}

type iterNumScope struct {
	loop        *IterNumLoop
	slotOff     int16
	cbSym       string
	liveIns     []ValueID
	carriedPhis []*InstructionIR
}

func (b *backend) reserveIterNumSlots() error {
	if len(b.iterNumLoops) == 0 {
		return nil
	}
	loops := make([]*IterNumLoop, 0, len(b.iterNumLoops))
	for header, loop := range b.iterNumLoops {
		if header == nil || loop == nil || header.Function != b.irFunction {
			continue
		}
		loops = append(loops, loop)
	}
	if len(loops) == 0 {
		return nil
	}
	// Deterministic outer-to-inner ordering (larger BodyBlocks first, tie-broken by Header.Index).
	sort.Slice(loops, func(i, j int) bool {
		if len(loops[i].BodyBlocks) != len(loops[j].BodyBlocks) {
			return len(loops[i].BodyBlocks) > len(loops[j].BodyBlocks)
		}
		return loops[i].Header.Index < loops[j].Header.Index
	})
	b.iterNumScopes = make(map[*BlockIR]*iterNumScope, len(loops))
	b.activeIterSlots = make([]*iterNumScope, 0, len(loops))
	b.iterNumSkipSteps = make(map[*InstructionIR]bool, len(loops))
	var sharedIterSlots []int16
	for i, loop := range loops {
		if loop.UseBPFLoop {
			var liveIns []ValueID
			seenLive := map[ValueID]bool{}
			var carriedPhis []*InstructionIR
			for _, inst := range loop.Header.Instructions {
				if inst != nil && inst.Operation == IROpPhi && inst.ID != loop.IndexValue {
					carriedPhis = append(carriedPhis, inst)
				}
			}
			for blk := range loop.BodyBlocks {
				if blk == loop.Header {
					continue
				}
				if b.bpfLoopBodyBlocks == nil {
					b.bpfLoopBodyBlocks = map[*BlockIR]bool{}
				}
				b.bpfLoopBodyBlocks[blk] = true
				addLive := func(opID ValueID) {
					if seenLive[opID] {
						return
					}
					v := b.irFunction.Value(opID)
					if v == nil || v.IsConst() || v.Kind == mir.ValGlobal || v.Kind == mir.ValFunc || v.Kind == mir.ValBuiltin {
						return
					}
					if v.Def != nil && loop.BodyBlocks[v.Def.Block] {
						return
					}
					seenLive[opID] = true
					liveIns = append(liveIns, opID)
				}
				for _, inst := range blk.Instructions {
					if inst == nil {
						continue
					}
					for _, opID := range inst.Args {
						addLive(opID)
					}
					for _, pe := range inst.PhiEdges {
						addLive(pe.Value)
					}
				}
			}
			sort.Slice(liveIns, func(a, c int) bool { return liveIns[a] < liveIns[c] })
			ctxSize := 8 * (1 + len(liveIns) + len(carriedPhis))
			ctxOff, err := b.allocateAligned(ctxSize, 8)
			if err != nil {
				return wrapSourceError(b.fset, loop.Header.Instructions[0].Position, err)
			}
			scope := &iterNumScope{
				loop:        loop,
				slotOff:     ctxOff,
				cbSym:       fmt.Sprintf("%s_bpfloop_%d", b.functionSym, i),
				liveIns:     liveIns,
				carriedPhis: carriedPhis,
			}
			b.iterNumScopes[loop.Header] = scope
			if loop.StepInst != nil {
				if stepVal := b.irFunction.Value(loop.StepInst.ID); stepVal != nil && len(stepVal.Users) == 1 &&
					stepVal.Users[0] != nil && stepVal.Users[0].ID == loop.IndexValue {
					b.iterNumSkipSteps[loop.StepInst] = true
				}
			}
			continue
		}
		depth := 0
		for j, other := range loops {
			if j != i && !other.UseBPFLoop && other.BodyBlocks[loop.Header] {
				depth++
			}
		}
		for len(sharedIterSlots) <= depth {
			off, err := b.allocateAligned(8, 8)
			if err != nil {
				return wrapSourceError(b.fset, loop.Header.Instructions[0].Position, err)
			}
			sharedIterSlots = append(sharedIterSlots, off)
		}
		slotOff := sharedIterSlots[depth]
		scope := &iterNumScope{loop: loop, slotOff: slotOff}
		b.iterNumScopes[loop.Header] = scope
		b.activeIterSlots = append(b.activeIterSlots, scope)
		if loop.StepInst != nil {
			if stepVal := b.irFunction.Value(loop.StepInst.ID); stepVal != nil && len(stepVal.Users) == 1 &&
				stepVal.Users[0] != nil && stepVal.Users[0].ID == loop.IndexValue {
				b.iterNumSkipSteps[loop.StepInst] = true
			}
		}
	}
	return nil
}

func (b *backend) activeIterScopesAt(block *BlockIR) []*iterNumScope {
	if block == nil || len(b.activeIterSlots) == 0 {
		return nil
	}
	var scopes []*iterNumScope
	for _, scope := range b.activeIterSlots {
		if scope.loop.BodyBlocks[block] {
			scopes = append(scopes, scope)
		}
	}
	sortIterScopesInnermostFirst(scopes)
	return scopes
}

func (b *backend) exitedIterScopes(from, to *BlockIR) []*iterNumScope {
	if from == nil || to == nil || len(b.activeIterSlots) == 0 {
		return nil
	}
	var scopes []*iterNumScope
	for _, scope := range b.activeIterSlots {
		if scope.loop.BodyBlocks[from] && !scope.loop.BodyBlocks[to] {
			scopes = append(scopes, scope)
		}
	}
	sortIterScopesInnermostFirst(scopes)
	return scopes
}

func (b *backend) enteredIterScopes(from, to *BlockIR) []*iterNumScope {
	if from == nil || to == nil || len(b.activeIterSlots) == 0 {
		return nil
	}
	var scopes []*iterNumScope
	for _, scope := range b.activeIterSlots {
		if scope.loop.Header == to && !scope.loop.BodyBlocks[from] {
			scopes = append(scopes, scope)
		}
	}
	sort.Slice(scopes, func(i, j int) bool {
		if len(scopes[i].loop.BodyBlocks) != len(scopes[j].loop.BodyBlocks) {
			return len(scopes[i].loop.BodyBlocks) > len(scopes[j].loop.BodyBlocks)
		}
		return scopes[i].loop.Header.Index < scopes[j].loop.Header.Index
	})
	return scopes
}

func sortIterScopesInnermostFirst(scopes []*iterNumScope) {
	sort.Slice(scopes, func(i, j int) bool {
		if len(scopes[i].loop.BodyBlocks) != len(scopes[j].loop.BodyBlocks) {
			return len(scopes[i].loop.BodyBlocks) < len(scopes[j].loop.BodyBlocks)
		}
		return scopes[i].loop.Header.Index > scopes[j].loop.Header.Index
	})
}

// linearResourceKind classifies linear BPF resources that release on a unified
// LIFO unwind stack (Task, kptr, Arena, Mutex, dynptr, wq, timer, bpf_iter_num).
type linearResourceKind uint8

const (
	linearResIterNum linearResourceKind = iota + 1
	linearResKptr
	linearResTask
	linearResKsock
	linearResFileDynptr
	linearResArena
	linearResMutex
	linearResWorkqueue
	linearResTimer
)

type linearUnwindEntry struct {
	kind    linearResourceKind
	slotOff int16
	kfunc   string
	mapName string
	ptrVal  ValueID
	pages   uint32
}

type linearUnwindStack struct {
	entries []linearUnwindEntry
}

func (s *linearUnwindStack) push(e linearUnwindEntry) {
	s.entries = append(s.entries, e)
}

func (s *linearUnwindStack) unwindLIFO(b *backend) error {
	for i := len(s.entries) - 1; i >= 0; i-- {
		if err := b.emitLinearResourceRelease(s.entries[i]); err != nil {
			return err
		}
	}
	s.entries = s.entries[:0]
	return nil
}

type linearResourceReleaser func(b *backend, e linearUnwindEntry) error

var linearResourceReleasers = [...]linearResourceReleaser{
	linearResIterNum: func(b *backend, e linearUnwindEntry) error {
		b.emitIterNumDestroy(e.slotOff)
		return nil
	},
	linearResKptr: func(b *backend, e linearUnwindEntry) error {
		if e.kfunc != "" {
			b.emit(kfuncCall(e.kfunc))
		} else {
			b.emit(asm.Mov.Imm(asm.R2, 0), kfuncCall("bpf_obj_drop_impl"))
		}
		return nil
	},
	linearResTask: func(b *backend, _ linearUnwindEntry) error {
		b.emit(kfuncCall(taskReleaseKfunc))
		return nil
	},
	linearResKsock: func(b *backend, _ linearUnwindEntry) error {
		b.emit(kfuncCall("bpf_ksock_release"))
		return nil
	},
	linearResFileDynptr: func(b *backend, e linearUnwindEntry) error {
		b.emitSlotKfuncCall(e.slotOff, "bpf_dynptr_file_discard")
		return nil
	},
	linearResArena: func(b *backend, e linearUnwindEntry) error {
		return b.emitArenaFreePages(e.mapName, e.ptrVal, e.pages)
	},
	linearResMutex: func(b *backend, e linearUnwindEntry) error {
		if e.kfunc != "" {
			b.emit(kfuncCall(e.kfunc))
		} else {
			b.emit(kernelHelperInstruction(asm.FnSpinUnlock))
		}
		return nil
	},
	linearResWorkqueue: func(b *backend, e linearUnwindEntry) error {
		if e.kfunc != "" {
			b.emit(kfuncCall(e.kfunc))
		}
		return nil
	},
	linearResTimer: func(b *backend, e linearUnwindEntry) error {
		if e.kfunc != "" {
			b.emit(kfuncCall(e.kfunc))
		}
		return nil
	},
}

func (b *backend) emitLinearResourceRelease(e linearUnwindEntry) error {
	if int(e.kind) < len(linearResourceReleasers) && linearResourceReleasers[e.kind] != nil {
		return linearResourceReleasers[e.kind](b, e)
	}
	return nil
}

func (b *backend) hasUnwindInsns() bool {
	return b != nil && b.target != nil && b.target.HasUnwindInsns
}

type activeUnwindHandler func(b *backend, action mir.UnwindAction) error

var activeUnwindHandlers = [...]activeUnwindHandler{
	mir.UnwindDefer: func(b *backend, action mir.UnwindAction) error {
		if action.Inst == nil {
			return nil
		}
		return b.lowerDeferredCall(action.Inst)
	},
	mir.UnwindUnlock: func(b *backend, action mir.UnwindAction) error {
		if action.Target != NoValue {
			if err := b.loadIR(action.Target, asm.R1); err != nil {
				return err
			}
		}
		return b.emitLinearResourceRelease(linearUnwindEntry{kind: linearResMutex})
	},
	mir.UnwindRelease: func(b *backend, action mir.UnwindAction) error {
		if action.Target != NoValue {
			if err := b.loadIR(action.Target, asm.R1); err != nil {
				return err
			}
		}
		return b.emitLinearResourceRelease(linearUnwindEntry{kind: linearResKptr})
	},
}

// emitActiveUnwind emits LIFO cleanup for Facts.ActiveUnwind actions.
// When Target.HasUnwindInsns is enabled, abnormal unwind exits can delegate
// frame unwinding to bpf_prog_unwind while keeping the portable
// frame-slot unwind path intact.
func (b *backend) emitActiveUnwind(actions []mir.UnwindAction, kernelUnwind bool) error {
	for _, a := range slices.Backward(actions) {
		if int(a.Kind) < len(activeUnwindHandlers) && activeUnwindHandlers[a.Kind] != nil {
			if err := activeUnwindHandlers[a.Kind](b, a); err != nil {
				return err
			}
		}
	}
	if kernelUnwind && b.hasUnwindInsns() {
		b.emit(asm.Instruction{
			OpCode:   asm.OpCode(asm.JumpClass).SetJumpOp(asm.Call),
			Src:      asm.PseudoKfuncCall,
			Constant: -1,
		}.WithReference("bpf_prog_unwind"))
	}
	return nil
}

func (b *backend) emitDestroyIterScopesLIFO(scopes []*iterNumScope) {
	var stack linearUnwindStack
	// scopes are ordered innermost-first; push outermost-first so LIFO unwinds innermost-first.
	for i := len(scopes) - 1; i >= 0; i-- {
		stack.push(linearUnwindEntry{kind: linearResIterNum, slotOff: scopes[i].slotOff})
	}
	_ = stack.unwindLIFO(b)
}

func (b *backend) emitDestroyActiveItersForBlock(block *BlockIR) {
	if b.blockItersDestroyed || block == nil || len(b.activeIterSlots) == 0 {
		return
	}
	scopes := b.activeIterScopesAt(block)
	if len(scopes) == 0 {
		return
	}
	b.emitDestroyIterScopesLIFO(scopes)
	b.blockItersDestroyed = true
}

func (b *backend) emitEdgeIterTransitions(from, to *BlockIR) error {
	if len(b.activeIterSlots) == 0 {
		return nil
	}
	if exited := b.exitedIterScopes(from, to); len(exited) > 0 {
		b.emitDestroyIterScopesLIFO(exited)
	}
	if entered := b.enteredIterScopes(from, to); len(entered) > 0 {
		for _, scope := range entered {
			if err := b.loadIR(scope.loop.Start, asm.R2); err != nil {
				return err
			}
			if err := b.loadIR(scope.loop.End, asm.R3); err != nil {
				return err
			}
			if scope.loop.EndInclusive {
				b.emit(asm.Add.Imm(asm.R3, 1))
			}
			b.emitIterNumNew(scope.slotOff)
		}
	}
	return nil
}

func (b *backend) lowerIterNumHeader(scope *iterNumScope) error {
	if scope.loop.UseBPFLoop {
		return b.lowerBPFLoopHeader(scope)
	}
	loop := scope.loop
	exitTarget := b.edgeTargetIR(loop.Header, loop.Exit)
	bodyTarget := b.edgeTargetIR(loop.Header, loop.Body)
	b.emitIterNumNext(scope.slotOff)
	b.emit(
		asm.JEq.Imm(asm.R0, 0, exitTarget),
		asm.LoadMem(asm.R0, asm.R0, 0, asm.Word),
	)
	if err := b.storeIR(loop.IndexValue, asm.R0); err != nil {
		return err
	}
	b.emit(asm.Ja.Label(bodyTarget))
	return nil
}

func bpfLoopCallbackMetadata(sym string) *btf.Func {
	return &btf.Func{
		Name:    sym,
		Linkage: btf.StaticFunc,
		Type: &btf.FuncProto{
			Return: &btf.Int{Name: "long", Size: 8, Encoding: btf.Signed},
			Params: []btf.FuncParam{
				{Name: "index", Type: &btf.Int{Name: "unsigned int", Size: 4, Encoding: btf.Unsigned}},
				{Name: "ctx", Type: &btf.Pointer{Target: &btf.Void{}}},
			},
		},
	}
}

func (b *backend) lowerBPFLoopHeader(scope *iterNumScope) error {
	loop := scope.loop
	exitTarget := b.edgeTargetIR(loop.Header, loop.Exit)

	// Compute nr_loops = end - start (+1 if inclusive). Skip bpf_loop if <= 0.
	if err := b.loadIR(loop.Start, asm.R5); err != nil {
		return err
	}
	if err := b.loadIR(loop.End, asm.R1); err != nil {
		return err
	}
	b.emit(asm.Sub.Reg(asm.R1, asm.R5))
	if loop.EndInclusive {
		b.emit(asm.Add.Imm(asm.R1, 1))
	}
	b.emit(asm.JSLE.Imm(asm.R1, 0, exitTarget))

	// Pack ctx struct on parent stack: [0]=start, [8..]=liveIns, [..]=carriedPhis.
	b.emit(asm.StoreMem(asm.R10, scope.slotOff, asm.R5, asm.DWord))
	for i, id := range scope.liveIns {
		if err := b.loadIR(id, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, scope.slotOff+int16(8*(1+i)), asm.R0, asm.DWord))
	}
	phiBase := 1 + len(scope.liveIns)
	for j, phi := range scope.carriedPhis {
		if err := b.loadIR(phi.ID, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, scope.slotOff+int16(8*(phiBase+j)), asm.R0, asm.DWord))
	}

	// Emit bpf_loop(nr_loops, cbSym, &ctx, 0).
	cbPtr := asm.LoadImm(asm.R2, 0, asm.DWord)
	cbPtr.Src = asm.PseudoFunc
	cbPtr = cbPtr.WithReference(scope.cbSym)
	b.emit(
		cbPtr,
		asm.Mov.Reg(asm.R3, asm.R10),
		asm.Add.Imm(asm.R3, int32(scope.slotOff)),
		asm.Mov.Imm(asm.R4, 0),
		kernelHelperInstruction(asm.FnLoop),
	)

	// Unpack final carried phi values from ctx back into parent SSA slots.
	for j, phi := range scope.carriedPhis {
		b.emit(asm.LoadMem(asm.R0, asm.R10, scope.slotOff+int16(8*(phiBase+j)), asm.DWord))
		if err := b.storeIR(phi.ID, asm.R0); err != nil {
			return err
		}
	}
	b.emit(asm.Ja.Label(exitTarget))

	// Synthesize the static callback subprogram for this loop body.
	cbInsns, err := b.lowerBPFLoopCallback(scope)
	if err != nil {
		return err
	}
	b.extraSubprograms = append(b.extraSubprograms, ExtraSubprogram{
		Symbol:       scope.cbSym,
		Instructions: cbInsns,
		Metadata:     bpfLoopCallbackMetadata(scope.cbSym),
	})
	return nil
}

func (b *backend) lowerBPFLoopCallback(scope *iterNumScope) (asm.Instructions, error) {
	loop := scope.loop
	sub := &backend{
		emitter: emitter{
			functionSym:   scope.cbSym,
			symbolAliases: make(map[string]string),
		},
		frame: stackFrame{
			limit:  b.frame.limit,
			fnName: scope.cbSym,
		},
		irFunction:       b.irFunction,
		fset:             b.fset,
		packagePath:      b.packagePath,
		sizes:            b.sizes,
		contract:         b.contract,
		coreEnabled:      b.coreEnabled,
		target:           b.target,
		globals:          b.globals,
		analysis:         b.analysis,
		callSymbolsIR:    b.callSymbolsIR,
		mapResources:     b.mapResources,
		functionPlan:     b.functionPlan,
		functionPlans:    b.functionPlans,
		slotsIR:          make(map[ValueID]int16),
		localsIR:         make(map[ValueID]localStorage),
		labelsIR:         make(map[*BlockIR]string),
		edgeLabels:       make(map[string]string),
		iterNumSkipSteps: b.iterNumSkipSteps,
		stringLiterals:   b.stringLiterals,
		localRodata:      b.localRodata,
	}
	// Reserve ctx pointer slot + slots for index, live-ins, carried phis, and body-defined values.
	ctxPtrOff, err := sub.allocateAligned(8, 8)
	if err != nil {
		return nil, err
	}
	reserveVal := func(id ValueID) error {
		if id == NoValue {
			return nil
		}
		if _, ok := sub.slotsIR[id]; ok {
			return nil
		}
		off, err := sub.allocateAligned(8, 8)
		if err != nil {
			return err
		}
		sub.slotsIR[id] = off
		return nil
	}
	if err := reserveVal(loop.IndexValue); err != nil {
		return nil, err
	}
	for _, id := range scope.liveIns {
		if err := reserveVal(id); err != nil {
			return nil, err
		}
	}
	for _, phi := range scope.carriedPhis {
		if err := reserveVal(phi.ID); err != nil {
			return nil, err
		}
	}
	var bodyBlocks []*BlockIR
	for _, blk := range b.irFunction.Blocks {
		if blk != loop.Header && loop.BodyBlocks[blk] {
			bodyBlocks = append(bodyBlocks, blk)
			sub.labelsIR[blk] = fmt.Sprintf("%s_b%d", scope.cbSym, blk.Index)
			for _, inst := range blk.Instructions {
				if inst != nil && inst.ID != NoValue {
					if err := reserveVal(inst.ID); err != nil {
						return nil, err
					}
				}
			}
		}
	}
	sub.labelsIR[loop.Header] = scope.cbSym + "_continue"
	sub.labelsIR[loop.Exit] = scope.cbSym + "_break"

	// Callback prologue: save R2 (ctx), compute IndexValue = ctx[0] + R1, load liveIns and carriedPhis.
	sub.mark(scope.cbSym)
	sub.emit(
		asm.StoreMem(asm.R10, ctxPtrOff, asm.R2, asm.DWord),
		asm.LoadMem(asm.R0, asm.R2, 0, asm.DWord),
		asm.Add.Reg(asm.R0, asm.R1),
	)
	if err := sub.storeIR(loop.IndexValue, asm.R0); err != nil {
		return nil, err
	}
	for i, id := range scope.liveIns {
		sub.emit(asm.LoadMem(asm.R0, asm.R2, int16(8*(1+i)), asm.DWord))
		if err := sub.storeIR(id, asm.R0); err != nil {
			return nil, err
		}
	}
	phiBase := 1 + len(scope.liveIns)
	for j, phi := range scope.carriedPhis {
		sub.emit(asm.LoadMem(asm.R0, asm.R2, int16(8*(phiBase+j)), asm.DWord))
		if err := sub.storeIR(phi.ID, asm.R0); err != nil {
			return nil, err
		}
	}
	sub.emit(asm.Ja.Label(sub.labelsIR[loop.Body]))

	// Lower body blocks.
	for _, blk := range bodyBlocks {
		sub.currentBlock = blk
		sub.mark(sub.labelsIR[blk])
		for _, inst := range blk.Instructions {
			if b.analysis.OmittedRangeInstrsIR[inst] || b.iterNumSkipSteps[inst] {
				continue
			}
			if err := sub.lowerInstruction(blk, inst); err != nil {
				return nil, wrapSourceError(b.fset, inst.Position, err)
			}
		}
	}
	sub.currentBlock = nil

	// Lower edges originating in bodyBlocks.
	emitCtxWriteback := func(pred *BlockIR, toHeader bool) error {
		sub.emit(asm.LoadMem(asm.R7, asm.R10, ctxPtrOff, asm.DWord))
		for j, phi := range scope.carriedPhis {
			valID := phi.ID
			if toHeader {
				for _, edge := range phi.PhiEdges {
					if edge.Pred == pred {
						valID = edge.Value
						break
					}
				}
			}
			if err := sub.loadIR(valID, asm.R0); err != nil {
				return err
			}
			sub.emit(asm.StoreMem(asm.R7, int16(8*(phiBase+j)), asm.R0, asm.DWord))
		}
		return nil
	}
	for _, blk := range append(bodyBlocks, loop.Header, loop.Exit) {
		for _, pred := range blk.Predecessors {
			if pred == loop.Header || !loop.BodyBlocks[pred] {
				continue
			}
			label := sub.emittedEdgeLabelIR(pred, blk)
			if label == "" {
				continue
			}
			sub.mark(label)
			switch blk {
			case loop.Header:
				if err := emitCtxWriteback(pred, true); err != nil {
					return nil, err
				}
				sub.emit(asm.Mov.Imm(asm.R0, 0), asm.Return())
			case loop.Exit:
				if err := emitCtxWriteback(pred, false); err != nil {
					return nil, err
				}
				sub.emit(asm.Mov.Imm(asm.R0, 1), asm.Return())
			default:
				if err := sub.lowerPhiCopies(blk, pred); err != nil {
					return nil, err
				}
				sub.emit(asm.Ja.Label(sub.labelsIR[blk]))
			}
		}
	}
	// Always emit direct continue/break stubs if referenced by body branches
	// (when Header or Exit has no phis, edgeTargetIR jumps directly to labelsIR).
	needContinue, needBreak := false, false
	for _, ins := range sub.code {
		switch ins.Reference() {
		case sub.labelsIR[loop.Header]:
			needContinue = true
		case sub.labelsIR[loop.Exit]:
			needBreak = true
		}
	}
	if needContinue {
		sub.mark(sub.labelsIR[loop.Header])
		if err := emitCtxWriteback(nil, false); err != nil {
			return nil, err
		}
		sub.emit(asm.Mov.Imm(asm.R0, 0), asm.Return())
	}
	if needBreak {
		sub.mark(sub.labelsIR[loop.Exit])
		if err := emitCtxWriteback(nil, false); err != nil {
			return nil, err
		}
		sub.emit(asm.Mov.Imm(asm.R0, 1), asm.Return())
	}
	if err := sub.resolveSymbolAliases(); err != nil {
		return nil, err
	}
	return sub.code, nil
}

type userRingBufScope struct {
	receive     *InstructionIR
	mapName     string
	resource    mapResource
	header      *BlockIR
	body        *BlockIR
	exit        *BlockIR
	bodyBlocks  map[*BlockIR]bool
	valID       ValueID
	cbSym       string
	slotOff     int16
	liveIns     []ValueID
	carriedPhis []*InstructionIR
}

func (b *backend) reserveUserRingBufScopes() error {
	if b.channels == nil || len(b.channels.UserRingBufRangesIR) == 0 {
		return nil
	}
	var receives []*InstructionIR
	for rec := range b.channels.UserRingBufRangesIR {
		if rec != nil && rec.Block != nil && rec.Block.Function == b.irFunction {
			receives = append(receives, rec)
		}
	}
	if len(receives) == 0 {
		return nil
	}
	sort.Slice(receives, func(i, j int) bool {
		return receives[i].Block.Index < receives[j].Block.Index
	})
	b.userRingBufScopes = make(map[*BlockIR]*userRingBufScope, len(receives))
	for i, rec := range receives {
		mapName := b.channels.UserRingBufRangesIR[rec]
		res, ok := b.mapResources[mapName]
		if !ok {
			return FormatError("user ring buffer %q is missing map resource", mapName)
		}
		header := rec.Block
		if len(header.Instructions) == 0 {
			return FormatError("user ring buffer range header is empty")
		}
		term := header.Instructions[len(header.Instructions)-1]
		if term.Operation != IROpIf || len(term.Targets) != 2 {
			return FormatError("user ring buffer range header must terminate with an If branch")
		}
		body, exit := term.Targets[0], term.Targets[1]
		bodyBlocks := map[*BlockIR]bool{header: true}
		var worklist []*BlockIR
		for _, pred := range header.Predecessors {
			if header.Dominates(pred) && !bodyBlocks[pred] {
				bodyBlocks[pred] = true
				worklist = append(worklist, pred)
			}
		}
		for len(worklist) > 0 {
			cur := worklist[len(worklist)-1]
			worklist = worklist[:len(worklist)-1]
			for _, pred := range cur.Predecessors {
				if pred != nil && !bodyBlocks[pred] && header.Dominates(pred) {
					bodyBlocks[pred] = true
					worklist = append(worklist, pred)
				}
			}
		}
		valID, _ := channelReceiveOutputsIR(rec)
		var carriedPhis []*InstructionIR
		for _, inst := range header.Instructions {
			if inst != nil && inst.Operation == IROpPhi {
				carriedPhis = append(carriedPhis, inst)
			}
		}
		var liveIns []ValueID
		seenLive := map[ValueID]bool{}
		addLive := func(opID ValueID) {
			if seenLive[opID] || opID == valID || opID == rec.ID {
				return
			}
			v := b.irFunction.Value(opID)
			if v == nil || v.IsConst() || v.Kind == mir.ValGlobal || v.Kind == mir.ValFunc || v.Kind == mir.ValBuiltin {
				return
			}
			if v.Def != nil && bodyBlocks[v.Def.Block] {
				return
			}
			seenLive[opID] = true
			liveIns = append(liveIns, opID)
		}
		for blk := range bodyBlocks {
			if blk == header {
				continue
			}
			if b.bpfLoopBodyBlocks == nil {
				b.bpfLoopBodyBlocks = map[*BlockIR]bool{}
			}
			b.bpfLoopBodyBlocks[blk] = true
			for _, inst := range blk.Instructions {
				if inst == nil {
					continue
				}
				for _, opID := range inst.Args {
					addLive(opID)
				}
				for _, pe := range inst.PhiEdges {
					addLive(pe.Value)
				}
			}
		}
		sort.Slice(liveIns, func(a, c int) bool { return liveIns[a] < liveIns[c] })
		var ctxOff int16
		if nSlots := len(liveIns) + len(carriedPhis); nSlots > 0 {
			var err error
			ctxOff, err = b.allocateAligned(8*nSlots, 8)
			if err != nil {
				return wrapSourceError(b.fset, rec.Position, err)
			}
		}
		b.userRingBufScopes[header] = &userRingBufScope{
			receive:     rec,
			mapName:     mapName,
			resource:    res,
			header:      header,
			body:        body,
			exit:        exit,
			bodyBlocks:  bodyBlocks,
			valID:       valID,
			cbSym:       fmt.Sprintf("%s_uringbuf_%d", b.functionSym, i),
			slotOff:     ctxOff,
			liveIns:     liveIns,
			carriedPhis: carriedPhis,
		}
	}
	return nil
}

func userRingBufCallbackMetadata(sym string) *btf.Func {
	return &btf.Func{
		Name:    sym,
		Linkage: btf.StaticFunc,
		Type: &btf.FuncProto{
			Return: &btf.Int{Name: "long", Size: 8, Encoding: btf.Signed},
			Params: []btf.FuncParam{
				{Name: "dynptr", Type: &btf.Pointer{Target: &btf.Struct{Name: "bpf_dynptr", Size: 16}}},
				{Name: "ctx", Type: &btf.Pointer{Target: &btf.Void{}}},
			},
		},
	}
}

func (b *backend) lowerUserRingBufHeader(scope *userRingBufScope) error {
	exitTarget := b.edgeTargetIR(scope.header, scope.exit)
	nSlots := len(scope.liveIns) + len(scope.carriedPhis)
	for i, id := range scope.liveIns {
		if err := b.loadIR(id, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, scope.slotOff+int16(8*i), asm.R0, asm.DWord))
	}
	phiBase := len(scope.liveIns)
	for j, phi := range scope.carriedPhis {
		if err := b.loadIR(phi.ID, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, scope.slotOff+int16(8*(phiBase+j)), asm.R0, asm.DWord))
	}
	cbPtr := asm.LoadImm(asm.R2, 0, asm.DWord)
	cbPtr.Src = asm.PseudoFunc
	cbPtr = cbPtr.WithReference(scope.cbSym)
	b.emit(
		asm.LoadMapPtr(asm.R1, 0).WithReference(scope.mapName),
		cbPtr,
	)
	if nSlots > 0 {
		b.emit(
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(scope.slotOff)),
		)
	} else {
		b.emit(asm.Mov.Imm(asm.R3, 0))
	}
	b.emit(
		asm.Mov.Imm(asm.R4, 0),
		kernelHelperInstruction(asm.FnUserRingbufDrain),
	)
	for j, phi := range scope.carriedPhis {
		b.emit(asm.LoadMem(asm.R0, asm.R10, scope.slotOff+int16(8*(phiBase+j)), asm.DWord))
		if err := b.storeIR(phi.ID, asm.R0); err != nil {
			return err
		}
	}
	b.emit(asm.Ja.Label(exitTarget))

	cbInsns, err := b.lowerUserRingBufCallback(scope)
	if err != nil {
		return err
	}
	b.extraSubprograms = append(b.extraSubprograms, ExtraSubprogram{
		Symbol:       scope.cbSym,
		Instructions: cbInsns,
		Metadata:     userRingBufCallbackMetadata(scope.cbSym),
	})
	return nil
}

func (b *backend) lowerUserRingBufCallback(scope *userRingBufScope) (asm.Instructions, error) {
	sub := &backend{
		emitter: emitter{
			functionSym:   scope.cbSym,
			symbolAliases: make(map[string]string),
		},
		frame: stackFrame{
			limit:  b.frame.limit,
			fnName: scope.cbSym,
		},
		irFunction:     b.irFunction,
		fset:           b.fset,
		packagePath:    b.packagePath,
		sizes:          b.sizes,
		contract:       b.contract,
		coreEnabled:    b.coreEnabled,
		target:         b.target,
		globals:        b.globals,
		analysis:       b.analysis,
		callSymbolsIR:  b.callSymbolsIR,
		mapResources:   b.mapResources,
		functionPlan:   b.functionPlan,
		functionPlans:  b.functionPlans,
		slotsIR:        make(map[ValueID]int16),
		localsIR:       make(map[ValueID]localStorage),
		aggregatesIR:   make(map[ValueID]localStorage),
		labelsIR:       make(map[*BlockIR]string),
		edgeLabels:     make(map[string]string),
		stringLiterals: b.stringLiterals,
		localRodata:    b.localRodata,
	}
	nSlots := len(scope.liveIns) + len(scope.carriedPhis)
	var ctxPtrOff int16
	if nSlots > 0 {
		var err error
		ctxPtrOff, err = sub.allocateAligned(8, 8)
		if err != nil {
			return nil, err
		}
	}
	elemSize := scope.resource.ValueSize
	elemOff, err := sub.allocateAligned(elemSize, 8)
	if err != nil {
		return nil, err
	}
	reserveVal := func(id ValueID) error {
		if id == NoValue {
			return nil
		}
		if _, ok := sub.slotsIR[id]; ok {
			return nil
		}
		off, err := sub.allocateAligned(8, 8)
		if err != nil {
			return err
		}
		sub.slotsIR[id] = off
		return nil
	}
	valIsScalar := false
	if scope.valID != NoValue {
		v := b.irFunction.Value(scope.valID)
		if v != nil {
			if basic, ok := types.Unalias(v.Type).Underlying().(*types.Basic); ok && basic.Info()&(types.IsInteger|types.IsBoolean) != 0 {
				valIsScalar = true
				if err := reserveVal(scope.valID); err != nil {
					return nil, err
				}
			} else {
				sub.aggregatesIR[scope.valID] = localStorage{offset: elemOff, size: elemSize}
				sub.localsIR[scope.valID] = localStorage{offset: elemOff, size: elemSize}
			}
		}
	}
	for _, id := range scope.liveIns {
		if err := reserveVal(id); err != nil {
			return nil, err
		}
	}
	for _, phi := range scope.carriedPhis {
		if err := reserveVal(phi.ID); err != nil {
			return nil, err
		}
	}
	var bodyBlocks []*BlockIR
	for _, blk := range b.irFunction.Blocks {
		if blk != scope.header && scope.bodyBlocks[blk] {
			bodyBlocks = append(bodyBlocks, blk)
			sub.labelsIR[blk] = fmt.Sprintf("%s_b%d", scope.cbSym, blk.Index)
			for _, inst := range blk.Instructions {
				if inst != nil && inst.ID != NoValue {
					if err := reserveVal(inst.ID); err != nil {
						return nil, err
					}
				}
			}
		}
	}
	sub.labelsIR[scope.header] = scope.cbSym + "_continue"
	sub.labelsIR[scope.exit] = scope.cbSym + "_break"

	// Prologue: R1 = dynptr, R2 = ctx.
	// Save R2 if needed, read sample via bpf_dynptr_read(&elem, elemSize, dynptr, 0, 0).
	skipLabel := scope.cbSym + "_skip"
	sub.mark(scope.cbSym)
	if nSlots > 0 {
		sub.emit(asm.StoreMem(asm.R10, ctxPtrOff, asm.R2, asm.DWord))
	}
	sub.emit(
		asm.Mov.Reg(asm.R3, asm.R1),
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(elemOff)),
		asm.Mov.Imm(asm.R2, int32(elemSize)),
		asm.Mov.Imm(asm.R4, 0),
		asm.Mov.Imm(asm.R5, 0),
		kernelHelperInstruction(asm.FnDynptrRead),
		asm.JNE.Imm(asm.R0, 0, skipLabel),
	)
	if valIsScalar {
		sz := asm.DWord
		switch elemSize {
		case 1:
			sz = asm.Byte
		case 2:
			sz = asm.Half
		case 4:
			sz = asm.Word
		}
		sub.emit(asm.LoadMem(asm.R0, asm.R10, elemOff, sz))
		if err := sub.storeIR(scope.valID, asm.R0); err != nil {
			return nil, err
		}
	}
	phiBase := len(scope.liveIns)
	if nSlots > 0 {
		sub.emit(asm.LoadMem(asm.R2, asm.R10, ctxPtrOff, asm.DWord))
		for i, id := range scope.liveIns {
			sub.emit(asm.LoadMem(asm.R0, asm.R2, int16(8*i), asm.DWord))
			if err := sub.storeIR(id, asm.R0); err != nil {
				return nil, err
			}
		}
		for j, phi := range scope.carriedPhis {
			sub.emit(asm.LoadMem(asm.R0, asm.R2, int16(8*(phiBase+j)), asm.DWord))
			if err := sub.storeIR(phi.ID, asm.R0); err != nil {
				return nil, err
			}
		}
	}
	sub.emit(asm.Ja.Label(sub.labelsIR[scope.body]))

	// Lower body blocks.
	for _, blk := range bodyBlocks {
		sub.currentBlock = blk
		sub.mark(sub.labelsIR[blk])
		for _, inst := range blk.Instructions {
			if b.analysis.OmittedRangeInstrsIR[inst] || (inst.ID == scope.valID && inst.Operation == IROpExtract) {
				continue
			}
			if err := sub.lowerInstruction(blk, inst); err != nil {
				return nil, wrapSourceError(b.fset, inst.Position, err)
			}
		}
	}
	sub.currentBlock = nil

	emitCtxWriteback := func(pred *BlockIR, toHeader bool) error {
		if nSlots == 0 {
			return nil
		}
		sub.emit(asm.LoadMem(asm.R7, asm.R10, ctxPtrOff, asm.DWord))
		for j, phi := range scope.carriedPhis {
			valID := phi.ID
			if toHeader {
				for _, edge := range phi.PhiEdges {
					if edge.Pred == pred {
						valID = edge.Value
						break
					}
				}
			}
			if err := sub.loadIR(valID, asm.R0); err != nil {
				return err
			}
			sub.emit(asm.StoreMem(asm.R7, int16(8*(phiBase+j)), asm.R0, asm.DWord))
		}
		return nil
	}
	for _, blk := range append(bodyBlocks, scope.header, scope.exit) {
		for _, pred := range blk.Predecessors {
			if pred == scope.header || !scope.bodyBlocks[pred] {
				continue
			}
			label := sub.emittedEdgeLabelIR(pred, blk)
			if label == "" {
				continue
			}
			sub.mark(label)
			switch blk {
			case scope.header:
				if err := emitCtxWriteback(pred, true); err != nil {
					return nil, err
				}
				sub.emit(asm.Mov.Imm(asm.R0, 0), asm.Return())
			case scope.exit:
				if err := emitCtxWriteback(pred, false); err != nil {
					return nil, err
				}
				sub.emit(asm.Mov.Imm(asm.R0, 1), asm.Return())
			default:
				if err := sub.lowerPhiCopies(blk, pred); err != nil {
					return nil, err
				}
				sub.emit(asm.Ja.Label(sub.labelsIR[blk]))
			}
		}
	}
	needContinue, needBreak := false, false
	for _, ins := range sub.code {
		switch ins.Reference() {
		case sub.labelsIR[scope.header]:
			needContinue = true
		case sub.labelsIR[scope.exit]:
			needBreak = true
		}
	}
	if needContinue {
		sub.mark(sub.labelsIR[scope.header])
		if err := emitCtxWriteback(nil, false); err != nil {
			return nil, err
		}
		sub.emit(asm.Mov.Imm(asm.R0, 0), asm.Return())
	}
	if needBreak {
		sub.mark(sub.labelsIR[scope.exit])
		if err := emitCtxWriteback(nil, false); err != nil {
			return nil, err
		}
		sub.emit(asm.Mov.Imm(asm.R0, 1), asm.Return())
	}
	sub.mark(skipLabel)
	sub.emit(asm.Mov.Imm(asm.R0, 0), asm.Return())
	if err := sub.resolveSymbolAliases(); err != nil {
		return nil, err
	}
	return sub.code, nil
}

func (b *backend) lowerDynamicObjectCallIR(call *InstructionIR) error {
	ownership := functionPlanOwnership(b.functionPlan)
	if call == nil || call.Call == nil || ownership == nil {
		return FormatError("dynamic BPF objects require object BTF and local type-ID relocation support")
	}
	operation, ok := ownership.Call(call)
	if !ok {
		return FormatError("dynamic object call has no ownership proof in FunctionPlan")
	}
	registers, err := currentBPF.Helper.Arguments(2)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	switch operation.Kind {
	case dynamicObjectAllocate:
		if operation.Kfunc != "" {
			if len(call.Call.Args) != 1 {
				return FormatError("allocation method lost its checked argument")
			}
			if operation.AutoRelease {
				b.emitAutoReleaseSlot(call, operation.ReleaseKfunc)
			}
			if err := b.loadIR(call.Call.Args[0], registers[0]); err != nil {
				return err
			}
			b.emit(kfuncCall(operation.Kfunc))
			if operation.AutoRelease {
				if off, ok := b.autoReleaseSlots[call]; ok {
					b.emit(asm.StoreMem(asm.R10, off, currentBPF.Helper.ResultRegister, asm.DWord))
				}
			}
			return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
		}
		if operation.BTF == nil {
			return FormatError("NewObject has no checked local BTF type")
		}
		label := b.valueLabelIR(call.ID, "object_type_id")
		b.mark(label)
		b.emit(asm.LoadImm(registers[0], 0, asm.DWord))
		b.coreRelocations = append(b.coreRelocations, coreRelocation{
			Symbol:     label,
			Accessor:   "0",
			Kind:       coreTypeIDLocal,
			TargetType: operation.BTF,
		})
		b.emit(asm.Mov.Imm(registers[1], 0), kfuncCall("bpf_obj_new_impl"))
		return b.storeIR(call.ID, currentBPF.Helper.ResultRegister)
	case dynamicObjectRelease:
		if len(call.Call.Args) != 1 {
			return FormatError("DropObject lost its checked pointer argument")
		}
		if err := b.loadIR(call.Call.Args[0], registers[0]); err != nil {
			return err
		}
		if operation.Kfunc != "" {
			b.emit(kfuncCall(operation.Kfunc))
			if operation.Kfunc == taskReleaseKfunc {
				b.emit(asm.Mov.Imm(asm.R0, 0))
				return b.storeIR(call.ID, asm.R0)
			}
			return nil
		}
		b.emit(asm.Mov.Imm(registers[1], 0), kfuncCall("bpf_obj_drop_impl"))
	case dynamicObjectDialUDP:
		return b.lowerDialUDDIR(call)
	case dynamicObjectKptrAcquire:
		return b.lowerKptrAcquireIR(call, operation)
	case dynamicObjectKptrSwap:
		return b.lowerKptrSwapOrStoreIR(call, operation, false)
	case dynamicObjectKptrStore:
		return b.lowerKptrSwapOrStoreIR(call, operation, true)
	case dynamicObjectKptrSet:
		return b.lowerKptrSetIR(call, operation)
	case dynamicObjectKptrClear:
		return b.lowerKptrClearIR(call, operation)
	case dynamicObjectSocketWrite:
		if operation.Kfunc == "bpf_ksock_sendto" {
			if len(call.Call.Args) != 3 {
				return FormatError("WriteToUDPAddrPort requires a receiver, payload, and address")
			}
			return b.lowerKernelSocketSendIR(call, call.Call.Args[0], call.Call.Args[1], call.Call.Args[2], "bpf_ksock_sendto")
		}
		return b.lowerKernelSocketWriteIR(call, call.Call.Args[0], call.Call.Args[1])
	case dynamicObjectSocketRelease:
		return b.lowerKernelSocketReleaseIR(call)
	case dynamicObjectBinaryFile:
		return b.lowerBinaryParametersFileIR(call)
	case dynamicObjectFileReadAt:
		if operation.Kfunc == "bpf_dynptr_from_xdp" {
			return b.lowerFragmentReadIR(call)
		}
		if len(call.Call.Args) != 3 {
			return FormatError("kernelFile.ReadAt requires a receiver, destination, and offset")
		}
		return b.lowerKernelFileReadAtIR(call, call.Call.Args[0], call.Call.Args[1], call.Call.Args[2])
	default:
		return FormatError("unknown dynamic object operation %d", operation.Kind)
	}
	return nil
}

func (b *backend) zeroValueStorageIR(value ValueID) {
	if register, ok := b.registersIR[value]; ok {
		b.emit(asm.Mov.Imm(register, 0))
	}
	if offset, ok := b.slotsIR[value]; ok {
		b.emit(asm.StoreImm(asm.R10, offset, 0, asm.DWord))
	}
}

func (b *backend) correlatedErrorBranchPointerIR(errValue ValueID) (ValueID, bool) {
	if b == nil || functionPlanOwnership(b.functionPlan) == nil {
		return NoValue, false
	}
	value := b.irValue(errValue)
	if value == nil || value.Def == nil {
		return NoValue, false
	}
	call := value.Def
	if call.Operation == IROpExtract {
		if call.FieldIdx != 1 || len(call.Args) == 0 {
			return NoValue, false
		}
		tuple := b.irValue(call.Args[0])
		if tuple == nil || tuple.Def == nil {
			return NoValue, false
		}
		call = tuple.Def
	}
	if call.Call == nil {
		return NoValue, false
	}
	operation, found := functionPlanOwnership(b.functionPlan).Call(call)
	if !found {
		return NoValue, false
	}
	if operation.Kind == dynamicObjectDialUDP || operation.Kind == dynamicObjectKptrAcquire {
		if operation.PtrExtractIR != nil {
			return operation.PtrExtractIR.ID, false
		}
	}
	if operation.Kind == dynamicObjectKptrSwap && !operation.InputNil && len(call.Call.Args) >= 2 {
		return call.Call.Args[1], true
	}
	if operation.Kind == dynamicObjectKptrStore && !operation.InputNil && len(call.Call.Args) >= 2 {
		return call.Call.Args[1], true
	}
	return NoValue, false
}

func (b *backend) emitErrnoFromSignedR0(dst asm.Register, prefix string) {
	eioLabel := b.newLabel(prefix + "_eio")
	doneLabel := b.newLabel(prefix + "_done")
	// Sign-extend 32-bit int32 in R0 to 64-bit. Valid Linux failure statuses
	// lie strictly in [-4095, -1]; any non-negative or out-of-range value
	// (including -4096 and math.MinInt32) falls back defensively to syscall.EIO.
	b.emit(
		asm.LSh.Imm(asm.R0, 32),
		asm.ArSh.Imm(asm.R0, 32),
		asm.JSGE.Imm(asm.R0, 0, eioLabel),
		asm.JSLT.Imm(asm.R0, -mir.MaxLinuxErrno, eioLabel),
		asm.Neg.Imm(asm.R0, 0),
		asm.Mov.Reg32(asm.R0, asm.R0),
		asm.LoadImm(dst, int64(bpfErrorTagErrno), asm.DWord),
		asm.Or.Reg(dst, asm.R0),
		asm.Ja.Label(doneLabel),
	)
	b.mark(eioLabel)
	b.emit(
		asm.LoadImm(dst, int64(bpfErrorTagErrno|uint64(linuxErrnoEIO)), asm.DWord),
	)
	b.mark(doneLabel)
}

func (b *backend) emitAutoReleaseSlot(alloc *InstructionIR, releaseKfunc string) {
	if alloc == nil || releaseKfunc == "" {
		return
	}
	off, ok := b.autoReleaseSlots[alloc]
	if !ok {
		return
	}
	skip := b.newLabel("autorel_skip")
	b.emit(
		asm.LoadMem(asm.R1, asm.R10, off, asm.DWord),
		asm.JEq.Imm(asm.R1, 0, skip),
		kfuncCall(releaseKfunc),
		asm.StoreImm(asm.R10, off, 0, asm.DWord),
	)
	b.mark(skip)
}

func (b *backend) emitAutoReleaseAll() {
	ownership := functionPlanOwnership(b.functionPlan)
	if ownership == nil || len(b.autoReleaseSlots) == 0 {
		return
	}
	for i := len(ownership.Allocations) - 1; i >= 0; i-- {
		alloc := ownership.Allocations[i]
		if op, ok := ownership.Call(alloc); ok && op.AutoRelease {
			b.emitAutoReleaseSlot(alloc, op.ReleaseKfunc)
		}
	}
}

func (b *backend) lowerKptrAcquireIR(call *InstructionIR, op dynamicObjectCall) error {
	if op.AutoRelease {
		b.emitAutoReleaseSlot(call, op.ReleaseKfunc)
	}
	done := b.valueLabelIR(call.ID, "kptr_acq_done")
	empty := b.valueLabelIR(call.ID, "kptr_acq_empty")
	unavail := b.valueLabelIR(call.ID, "kptr_acq_unavail")
	useRCU := op.Slot.Resource.RequiresRCUOnKptrAcq && programContractIsSleepable(b.contract)

	if err := b.emitResolveKptrSlotIR(call, op, asm.R0, unavail); err != nil {
		return err
	}

	// Enter RCU read-side critical section when required by sleepable contract.
	if useRCU {
		b.emit(
			asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R0, asm.DWord),
			kfuncCall("bpf_rcu_read_lock"),
			asm.LoadMem(asm.R0, asm.R10, b.ksockScratch+8, asm.DWord),
		)
	}

	// Protected read of kptr slot.
	b.emit(
		asm.LoadMem(asm.R1, asm.R0, 0, asm.DWord),
		asm.JEq.Imm(asm.R1, 0, empty),
		kfuncCall(op.Kfunc),
		asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R0, asm.DWord),
	)
	if useRCU {
		b.emit(kfuncCall("bpf_rcu_read_unlock"))
	}
	b.emit(
		asm.LoadMem(asm.R0, asm.R10, b.ksockScratch+8, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(empty)
	if useRCU {
		b.emit(kfuncCall("bpf_rcu_read_unlock"))
	}
	b.mark(unavail)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	if op.AutoRelease {
		if off, ok := b.autoReleaseSlots[call]; ok {
			b.emit(asm.StoreMem(asm.R10, off, asm.R0, asm.DWord))
		}
	}
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) emitKptrRelease(kfunc string) {
	_ = b.emitLinearResourceRelease(linearUnwindEntry{kind: linearResKptr, kfunc: kfunc})
}

func (b *backend) emitResolveKptrSlotIR(call *InstructionIR, op dynamicObjectCall, dst asm.Register, unavail string) error {
	if op.Slot.IsGlobal {
		b.emit(
			asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Word),
			asm.LoadMapPtr(asm.R1, 0).WithReference(op.Slot.MapName),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.ksockScratch)),
			kernelHelperInstruction(asm.FnMapLookupElem),
			asm.JEq.Imm(asm.R0, 0, unavail),
		)
		if dst != asm.R0 {
			b.emit(asm.Mov.Reg(dst, asm.R0))
		}
		return nil
	}
	if err := b.loadIR(call.Call.Args[0], dst); err != nil {
		return err
	}
	b.emit(asm.JEq.Imm(dst, 0, unavail))
	return nil
}

func (b *backend) lowerKptrSwapOrStoreIR(call *InstructionIR, op dynamicObjectCall, isStore bool) error {
	if !isStore && op.AutoRelease {
		b.emitAutoReleaseSlot(call, op.ReleaseKfunc)
	}
	unavail := b.valueLabelIR(call.ID, "kptr_xchg_unavail")
	done := b.valueLabelIR(call.ID, "kptr_xchg_done")

	if !op.InputNil && op.AcquireKfunc != "" {
		// Borrowed kernel reference: acquire an owned reference before kptr exchange.
		nilAcq := b.valueLabelIR(call.ID, "kptr_acq_nil")
		if err := b.loadIR(call.Call.Args[1], asm.R1); err != nil {
			return err
		}
		b.emit(
			asm.StoreImm(asm.R10, b.ksockScratch+8, 0, asm.DWord),
			asm.JEq.Imm(asm.R1, 0, nilAcq),
			kfuncCall(op.AcquireKfunc),
			asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R0, asm.DWord),
		)
		b.mark(nilAcq)
	}

	if err := b.emitResolveKptrSlotIR(call, op, asm.R1, unavail); err != nil {
		return err
	}

	// Load new reference into R2 and exchange.
	switch {
	case op.InputNil:
		b.emit(asm.Mov.Imm(asm.R2, 0))
	case op.AcquireKfunc != "":
		acqZero := b.valueLabelIR(call.ID, "kptr_acq_zero")
		acqReady := b.valueLabelIR(call.ID, "kptr_acq_ready")
		b.emit(
			asm.LoadMem(asm.R2, asm.R10, b.ksockScratch+8, asm.DWord),
			asm.StoreImm(asm.R10, b.ksockScratch+8, 0, asm.DWord),
			asm.JEq.Imm(asm.R2, 0, acqZero),
			asm.Ja.Label(acqReady),
		)
		b.mark(acqZero)
		b.emit(asm.Mov.Imm(asm.R2, 0))
		b.mark(acqReady)
	default:
		if err := b.loadIR(call.Call.Args[1], asm.R2); err != nil {
			return err
		}
	}
	b.emit(kernelHelperInstruction(asm.FnKptrXchg))
	// Input reference has been consumed on the success path; clear its storage
	// so verifier-visible correlated error checks and auto-release know it is
	// no longer live.
	if !op.InputNil && op.AcquireKfunc == "" {
		b.zeroValueStorageIR(call.Call.Args[1])
		if op.Origin != nil {
			if off, ok := b.autoReleaseSlots[op.Origin]; ok {
				b.emit(asm.StoreImm(asm.R10, off, 0, asm.DWord))
			}
		}
	}

	if isStore {
		b.emit(
			asm.JEq.Imm(asm.R0, 0, done),
			asm.Mov.Reg(asm.R1, asm.R0),
		)
		b.emitKptrRelease(op.Kfunc)
	}
	b.emit(asm.Ja.Label(done))

	b.mark(unavail)
	// When the map slot lookup fails (or the verifier explores the NULL
	// branch on older verifiers), release the unconsumed input kptr.
	if !op.InputNil {
		unavailSkip := done
		if !isStore {
			unavailSkip = b.valueLabelIR(call.ID, "kptr_xchg_unavail_nil")
		}
		if op.AcquireKfunc != "" {
			b.emit(
				asm.LoadMem(asm.R1, asm.R10, b.ksockScratch+8, asm.DWord),
				asm.StoreImm(asm.R10, b.ksockScratch+8, 0, asm.DWord),
			)
		} else {
			if err := b.loadIR(call.Call.Args[1], asm.R1); err != nil {
				return err
			}
			b.zeroValueStorageIR(call.Call.Args[1])
			if op.Origin != nil {
				if off, ok := b.autoReleaseSlots[op.Origin]; ok {
					b.emit(asm.StoreImm(asm.R10, off, 0, asm.DWord))
				}
			}
		}
		b.emit(asm.JEq.Imm(asm.R1, 0, unavailSkip))
		b.emitKptrRelease(op.Kfunc)
		if !isStore {
			b.mark(unavailSkip)
		}
	}
	if !isStore {
		b.emit(asm.Mov.Imm(asm.R0, 0))
	}
	b.mark(done)
	if isStore {
		return nil
	}
	if op.AutoRelease {
		if off, ok := b.autoReleaseSlots[call]; ok {
			b.emit(asm.StoreMem(asm.R10, off, asm.R0, asm.DWord))
		}
	}
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerKptrSetIR(call *InstructionIR, op dynamicObjectCall) error {
	if op.BTF == nil || b.ksockScratch == 0 {
		return FormatError("atomic.Pointer.Store(new(v)) is missing checked object metadata or scratch storage")
	}
	unavailable := b.valueLabelIR(call.ID, "kptr_set_unavailable")
	allocated := b.valueLabelIR(call.ID, "kptr_set_allocated")
	dropOld := b.valueLabelIR(call.ID, "kptr_set_drop_old")
	done := b.valueLabelIR(call.ID, "kptr_set_done")
	typeID := b.newLabel("kptr_set_type_id")
	b.emit(asm.StoreImm(asm.R10, b.ksockScratch+8, 0, asm.DWord))
	b.mark(typeID)
	b.emit(asm.LoadImm(asm.R1, 0, asm.DWord))
	b.coreRelocations = append(b.coreRelocations, coreRelocation{Symbol: typeID, Accessor: "0", Kind: coreTypeIDLocal, TargetType: op.BTF})
	b.emit(asm.Mov.Imm(asm.R2, 0), kfuncCall("bpf_obj_new_impl"), asm.JEq.Imm(asm.R0, 0, unavailable), asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R0, asm.DWord))
	// Copy initialized value from the local *T allocation into the newly allocated kernel object.
	if err := b.loadIR(call.Call.Args[1], asm.R2); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R1, asm.R10, b.ksockScratch+8, asm.DWord))
	if err := b.copyAggregateFieldsZeroPadded(op.Object, asm.R2, 0, asm.R1, 0); err != nil {
		return err
	}
	if err := b.emitResolveKptrSlotIR(call, op, asm.R1, unavailable); err != nil {
		return err
	}
	b.emit(asm.LoadMem(asm.R2, asm.R10, b.ksockScratch+8, asm.DWord), kernelHelperInstruction(asm.FnKptrXchg), asm.JEq.Imm(asm.R0, 0, allocated))
	b.mark(dropOld)
	b.emit(asm.Mov.Reg(asm.R1, asm.R0))
	b.emitKptrRelease(op.Kfunc)
	b.mark(allocated)
	b.emit(asm.Ja.Label(done))
	b.mark(unavailable)
	b.emit(asm.LoadMem(asm.R1, asm.R10, b.ksockScratch+8, asm.DWord), asm.JEq.Imm(asm.R1, 0, done))
	b.emitKptrRelease(op.Kfunc)
	b.mark(done)
	return nil
}

func (b *backend) lowerKptrClearIR(call *InstructionIR, op dynamicObjectCall) error {
	done := b.valueLabelIR(call.ID, "kptr_clear_done")
	if err := b.emitResolveKptrSlotIR(call, op, asm.R1, done); err != nil {
		return err
	}
	b.emit(asm.Mov.Imm(asm.R2, 0), kernelHelperInstruction(asm.FnKptrXchg), asm.JEq.Imm(asm.R0, 0, done), asm.Mov.Reg(asm.R1, asm.R0))
	b.emitKptrRelease(op.Kfunc)
	b.mark(done)
	return nil
}

func (b *backend) lowerDialUDDIR(call *InstructionIR) error {
	ownership := functionPlanOwnership(b.functionPlan)
	if ownership == nil || ownership.KsockLayout == nil {
		return FormatError("DialUDP requires reference kernel BTF with struct bpf_ksock, bpf_ksock_create_opts, and union bpf_ksock_addr")
	}
	layout, _ := ownership.KsockLayout.(*ksockBTFLayout)
	ptrOff, errOff, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("DialUDP tuple storage was not allocated")
	}
	errOutOff, hasErrOut := b.dialErrOutSlotsIR[call]
	if !hasErrOut {
		return FormatError("DialUDP error output slot was not allocated")
	}
	optsOff := b.ksockScratch
	addrOff := b.ksockScratch

	invalidAddr := b.valueLabelIR(call.ID, "dial_invalid")
	v6Opts := b.valueLabelIR(call.ID, "dial_v6_opts")
	doCreate := b.valueLabelIR(call.ID, "dial_create")
	createFailed := b.valueLabelIR(call.ID, "dial_create_fail")
	buildV6 := b.valueLabelIR(call.ID, "dial_addr_v6")
	buildV4In6 := b.valueLabelIR(call.ID, "dial_addr_v4in6")
	doConnect := b.valueLabelIR(call.ID, "dial_connect")
	connectFail := b.valueLabelIR(call.ID, "dial_connect_fail")
	done := b.valueLabelIR(call.ID, "dial_done")

	if len(call.Call.Args) != 3 {
		return FormatError("net.DialUDP requires (network, laddr, raddr) arguments")
	}
	netVal := b.irFunction.Value(call.Call.Args[0])
	if netVal == nil || netVal.Kind != ValConst || netVal.Const == nil || netVal.Const.Kind() != constant.String {
		return FormatError("net.DialUDP network must be constant \"udp\", \"udp4\", or \"udp6\"")
	}
	netName := constant.StringVal(netVal.Const)
	if netName != "udp" && netName != "udp4" && netName != "udp6" {
		return FormatError("net.DialUDP network %q is unsupported; use \"udp\", \"udp4\", or \"udp6\"", netName)
	}
	laddrVal := b.irFunction.Value(call.Call.Args[1])
	if laddrVal != nil && !laddrVal.IsNil() {
		return FormatError("net.DialUDP laddr must be nil in eBPF")
	}
	raddrVal := b.irFunction.Value(call.Call.Args[2])
	if raddrVal == nil || raddrVal.Def == nil || raddrVal.Def.Operation != IROpCall || raddrVal.Def.Call == nil ||
		!isNetUDPAddrFromAddrPortIR(raddrVal.Def.Call.ExternalFunction()) || len(raddrVal.Def.Call.Args) != 1 {
		return FormatError("net.DialUDP raddr must be constructed via net.UDPAddrFromAddrPort(addr)")
	}
	addrPortVal := b.irFunction.Value(raddrVal.Def.Call.Args[0])

	// Validate address kind and populate bpf_ksock_create_opts.
	if err := b.loadAggregateAddress(addrPortVal, asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
		asm.JEq.Imm(asm.R0, netipKindInvalid, invalidAddr),
		asm.StoreImm(asm.R10, optsOff, 0, asm.DWord),
		asm.JEq.Imm(asm.R0, netipKindV6, v6Opts),
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsFamilyOff), linuxAFInet4, asm.Byte),
		asm.Ja.Label(doCreate),
	)
	b.mark(v6Opts)
	b.emit(asm.StoreImm(asm.R10, optsOff+int16(layout.optsFamilyOff), linuxAFInet6, asm.Byte))

	b.mark(doCreate)
	b.emit(
		asm.StoreImm(asm.R10, errOutOff, 0, asm.DWord),
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsTypeOff), linuxSockDgram, asm.Byte),
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsProtocolOff), linuxIPProtoUDP, asm.Byte),
		asm.StoreImm(asm.R10, optsOff+int16(layout.optsReservedOff), 0, asm.Byte),
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(optsOff)),
		asm.Mov.Imm(asm.R2, int32(layout.optsSize)),
		asm.Mov.Reg(asm.R3, asm.R10),
		asm.Add.Imm(asm.R3, int32(errOutOff)),
		kfuncCall("bpf_ksock_create"),
		asm.StoreMem(asm.R10, ptrOff, asm.R0, asm.DWord),
		asm.JEq.Imm(asm.R0, 0, createFailed),
	)

	// Build zeroed full union bpf_ksock_addr.
	if err := b.emitEncodeKsockAddr(addrPortVal, addrOff, layout, buildV6, buildV4In6, doConnect); err != nil {
		return err
	}

	b.mark(doConnect)
	b.emit(
		asm.LoadMem(asm.R1, asm.R10, ptrOff, asm.DWord),
		asm.JEq.Imm(asm.R1, 0, createFailed),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(addrOff)),
		asm.Mov.Imm(asm.R3, int32(layout.addrUnionSize)),
		kfuncCall("bpf_ksock_connect"),
		asm.LSh.Imm(asm.R0, 32),
		asm.ArSh.Imm(asm.R0, 32),
		asm.JNE.Imm(asm.R0, 0, connectFail),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(connectFail)
	skipRel := b.valueLabelIR(call.ID, "dial_conn_skip_rel")
	b.emit(
		asm.StoreMem(asm.R10, errOutOff, asm.R0, asm.Word),
		asm.LoadMem(asm.R1, asm.R10, ptrOff, asm.DWord),
		asm.JEq.Imm(asm.R1, 0, skipRel),
		kfuncCall("bpf_ksock_release"),
	)
	b.mark(skipRel)

	b.mark(createFailed)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, errOutOff, asm.Word),
	)
	b.emitErrnoFromSignedR0(asm.R2, "dial_errno")
	b.emit(
		asm.StoreMem(asm.R10, errOff, asm.R2, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(invalidAddr)
	b.emitTupleErrno(ptrOff, errOff, linuxErrnoEINVAL)

	b.mark(done)
	return nil
}

func (b *backend) emitEncodeKsockAddr(addrPortVal *ValueIR, addrOff int16, layout *ksockBTFLayout, buildV6, buildV4In6, done string) error {
	b.zeroMemory(addrOff, int(layout.addrUnionSize))
	if err := b.loadAggregateAddress(addrPortVal, asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(asm.R2, asm.R1, netipPortOffset, asm.Half),
		asm.HostTo(asm.BE, asm.R2, asm.Half),
		asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
		asm.JEq.Imm(asm.R0, netipKindV6, buildV6),
		asm.JEq.Imm(asm.R0, netipKindV4In6, buildV4In6),
		asm.StoreImm(asm.R10, addrOff+int16(layout.inFamilyOff), linuxAFInet4, asm.Half),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inPortOff), asm.R2, asm.Half),
		asm.LoadMem(asm.R3, asm.R1, 0, asm.Word),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inAddrOff), asm.R3, asm.Word),
		asm.Ja.Label(done),
	)
	b.mark(buildV4In6)
	b.emit(
		asm.StoreImm(asm.R10, addrOff+int16(layout.inFamilyOff), linuxAFInet4, asm.Half),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inPortOff), asm.R2, asm.Half),
		asm.LoadMem(asm.R3, asm.R1, 12, asm.Word),
		asm.StoreMem(asm.R10, addrOff+int16(layout.inAddrOff), asm.R3, asm.Word),
		asm.Ja.Label(done),
	)
	b.mark(buildV6)
	b.emit(
		asm.StoreImm(asm.R10, addrOff+int16(layout.in6FamilyOff), linuxAFInet6, asm.Half),
		asm.StoreMem(asm.R10, addrOff+int16(layout.in6PortOff), asm.R2, asm.Half),
		asm.LoadMem(asm.R3, asm.R1, 0, asm.DWord),
		asm.StoreMem(asm.R10, addrOff+int16(layout.in6AddrOff), asm.R3, asm.DWord),
		asm.LoadMem(asm.R3, asm.R1, 8, asm.DWord),
		asm.StoreMem(asm.R10, addrOff+int16(layout.in6AddrOff)+8, asm.R3, asm.DWord),
	)
	return nil
}

func (b *backend) emitTupleErrorWord(ptrOff, errOff int16, errWord uint64) {
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.LoadImm(asm.R1, int64(errWord), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
	)
}

func (b *backend) emitTupleErrno(ptrOff, errOff int16, errno uint64) {
	b.emitTupleErrorWord(ptrOff, errOff, bpfErrorTagErrno|errno)
}

func (b *backend) lowerKernelSocketWriteIR(call *InstructionIR, sockVal, sliceVal ValueID) error {
	return b.lowerKernelSocketSendIR(call, sockVal, sliceVal, NoValue, "bpf_ksock_send")
}

func (b *backend) lowerKernelSocketSendIR(call *InstructionIR, sockVal, sliceVal, addrVal ValueID, kfunc string) error {
	ptrOff, errOff, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("kernel socket Write tuple storage was not allocated")
	}
	failEIO := b.valueLabelIR(call.ID, "ksock_write_eio")
	failMsgSize := b.valueLabelIR(call.ID, "ksock_write_emsgsize")
	failInvalid := b.valueLabelIR(call.ID, "ksock_write_einval")
	sendNeg := b.valueLabelIR(call.ID, "ksock_write_neg")
	shortWrite := b.valueLabelIR(call.ID, "ksock_write_short")
	done := b.valueLabelIR(call.ID, "ksock_write_done")

	var addrOff int16
	var addrSize uint32
	if addrVal != NoValue {
		ownership := functionPlanOwnership(b.functionPlan)
		layout, _ := ownership.KsockLayout.(*ksockBTFLayout)
		if layout == nil {
			return FormatError("bpf_ksock_sendto requires reference kernel BTF with union bpf_ksock_addr")
		}
		addrSize = layout.addrUnionSize
		off, err := b.allocateAligned(alignTo(max(32, int(addrSize)), 8), 8)
		if err != nil {
			return err
		}
		addrOff = off
		addrPortVal := b.irFunction.Value(addrVal)
		if addrPortVal == nil {
			return FormatError("kernel socket WriteToUDPAddrPort address is missing from module IR")
		}
		if err := b.loadAggregateAddress(addrPortVal, asm.R1); err != nil {
			return err
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R1, netipKindOffset, asm.Byte),
			asm.JEq.Imm(asm.R0, netipKindInvalid, failInvalid),
		)
		addrDone := b.valueLabelIR(call.ID, "ksock_sendto_addr_done")
		v6Label := b.valueLabelIR(call.ID, "ksock_sendto_v6")
		v4In6Label := b.valueLabelIR(call.ID, "ksock_sendto_v4in6")
		if err := b.emitEncodeKsockAddr(addrPortVal, addrOff, layout, v6Label, v4In6Label, addrDone); err != nil {
			return err
		}
		b.mark(addrDone)
	}

	// Load slice length into R3 and check bounds.
	slice := b.irFunction.Value(sliceVal)
	if slice == nil {
		return FormatError("kernel socket Write slice is missing from module IR")
	}
	if isStringType(slice.Type) {
		if err := b.loadStringLength(slice, asm.R3); err != nil {
			return err
		}
	} else if err := b.loadSliceDescriptorIR(slice.ID, "len", asm.R3); err != nil {
		return err
	}
	b.emit(
		asm.JSLT.Imm(asm.R3, 0, failMsgSize),
		asm.JGT.Imm(asm.R3, maxStackBytes, failMsgSize),
		asm.StoreMem(asm.R10, b.ksockScratch+8, asm.R3, asm.DWord),
	)

	// Load slice data pointer into R2; for empty/nil slice use a valid zeroed stack byte.
	if slice.IsNil() {
		b.emit(
			asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Byte),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.ksockScratch)),
			asm.Mov.Imm(asm.R3, 0),
		)
	} else {
		nonEmpty := b.valueLabelIR(call.ID, "ksock_write_nonempty")
		doSend := b.valueLabelIR(call.ID, "ksock_write_send")
		b.emit(
			asm.JNE.Imm(asm.R3, 0, nonEmpty),
			asm.StoreImm(asm.R10, b.ksockScratch, 0, asm.Byte),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(b.ksockScratch)),
			asm.Ja.Label(doSend),
		)
		b.mark(nonEmpty)
		if err := b.loadIR(sliceVal, asm.R2); err != nil {
			return err
		}
		b.mark(doSend)
	}

	if err := b.loadIR(sockVal, asm.R1); err != nil {
		return err
	}
	b.emit(asm.JEq.Imm(asm.R1, 0, failEIO))
	if addrVal != NoValue {
		b.emit(
			asm.Mov.Reg(asm.R4, asm.R10),
			asm.Add.Imm(asm.R4, int32(addrOff)),
			asm.Mov.Imm(asm.R5, int32(addrSize)),
		)
	}
	b.emit(
		kfuncCall(kfunc),
		asm.LSh.Imm(asm.R0, 32),
		asm.ArSh.Imm(asm.R0, 32),
		asm.JSLT.Imm(asm.R0, 0, sendNeg),
		asm.LoadMem(asm.R2, asm.R10, b.ksockScratch+8, asm.DWord),
		asm.JGT.Reg(asm.R0, asm.R2, failEIO),
		asm.JLT.Reg(asm.R0, asm.R2, shortWrite),
		// Exact full write: (len(p), nil)
		asm.StoreMem(asm.R10, ptrOff, asm.R0, asm.DWord),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(shortWrite)
	b.emit(
		asm.StoreMem(asm.R10, ptrOff, asm.R0, asm.DWord),
		asm.LoadImm(asm.R1, int64(bpfSentinelErrShortWrite), asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(sendNeg)
	b.emitErrnoFromSignedR0(asm.R1, "ksock_send_errno")
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(failMsgSize)
	b.emitTupleErrno(ptrOff, errOff, uint64(linuxErrnoEMSGSIZE))
	b.emit(asm.Ja.Label(done))

	if addrVal != NoValue {
		b.mark(failInvalid)
		b.emitTupleErrno(ptrOff, errOff, uint64(linuxErrnoEINVAL))
		b.emit(asm.Ja.Label(done))
	}

	b.mark(failEIO)
	b.emitTupleErrno(ptrOff, errOff, uint64(linuxErrnoEIO))

	b.mark(done)
	return nil
}

func (b *backend) lowerKernelSocketReleaseIR(call *InstructionIR) error {
	if len(call.Call.Args) != 1 {
		return FormatError("KernelSocket.Close requires a socket receiver")
	}
	skip := b.valueLabelIR(call.ID, "ksock_rel_nil")
	if err := b.loadIR(call.Call.Args[0], asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.JEq.Imm(asm.R1, 0, skip),
		kfuncCall("bpf_ksock_release"),
	)
	b.mark(skip)
	if call.Call.Signature() != nil && call.Call.Signature().Results().Len() == 1 && isErrorType(call.Type) {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		return b.storeIR(call.ID, asm.R0)
	}
	return nil
}

func (b *backend) emitCoreFieldLoad(dst, src asm.Register, root *btf.Struct, memberIndex int, size asm.Size) {
	label := b.newLabel("core_field")
	b.mark(label)
	b.emit(asm.LoadMem(dst, src, int16(root.Members[memberIndex].Offset.Bytes()), size))
	b.coreRelocations = append(b.coreRelocations, coreRelocation{
		Symbol:     label,
		Accessor:   fmt.Sprintf("0:%d", memberIndex),
		Kind:       coreFieldByteOffset,
		TargetType: root,
	})
}

func (b *backend) lowerBinaryParametersFileIR(call *InstructionIR) error {
	if len(call.Call.Args) != 1 {
		return FormatError("BinaryParameters.File requires a receiver")
	}
	nilLabel := b.valueLabelIR(call.ID, "bprm_file_nil")
	doneLabel := b.valueLabelIR(call.ID, "bprm_file_done")
	if err := b.loadIR(call.Call.Args[0], asm.R1); err != nil {
		return err
	}
	b.emit(asm.JEq.Imm(asm.R1, 0, nilLabel))
	b.emitCoreFieldLoad(asm.R0, asm.R1, binaryParametersProjection.Root, 0, asm.DWord)
	b.emit(asm.Ja.Label(doneLabel))
	b.mark(nilLabel)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(doneLabel)
	return b.storeIR(call.ID, asm.R0)
}

func (b *backend) lowerKernelFileReadAtIR(call *InstructionIR, fileVal, sliceVal, offVal ValueID) error {
	const (
		fmodeReadAndCanRead = 0x20001 // FMODE_READ | FMODE_CAN_READ
		sIfmtMask           = 0xf000  // S_IFMT
		sIfregVal           = 0x8000  // S_IFREG
	)

	ptrOff, errOff, ok := b.tupleSlotsForIR(call)
	if !ok {
		return FormatError("kernelFile.ReadAt tuple storage was not allocated")
	}
	if b.fileDynptrSlot == 0 || b.fileReadScratch == 0 {
		return FormatError("kernelFile.ReadAt stack scratch was not allocated")
	}
	maxBound, bounded := boundedByteSliceLength(b.irFunction.Value(sliceVal), b.analysis)
	if !bounded || maxBound < 0 || maxBound > maxStackBytes {
		return diag.WrapCode(diag.CodeBounds, FormatError("kernelFile.ReadAt requires a statically bounded writable byte slice within the %d-byte BPF stack limit", maxStackBytes))
	}

	scratchDst := b.fileReadScratch
	scratchBufLen := b.fileReadScratch + 8
	scratchOff := b.fileReadScratch + 16
	scratchAmount := b.fileReadScratch + 24

	zeroRead := b.valueLabelIR(call.ID, "file_readat_zero")
	failEOF := b.valueLabelIR(call.ID, "file_readat_eof")
	failEINVAL := b.valueLabelIR(call.ID, "file_readat_einval")
	failEFAULT := b.valueLabelIR(call.ID, "file_readat_efault")
	failEBADF := b.valueLabelIR(call.ID, "file_readat_ebadf")
	failEIO := b.valueLabelIR(call.ID, "file_readat_eio")
	done := b.valueLabelIR(call.ID, "file_readat_done")

	// Validate signed 64-bit offset before any dereference or dynptr init.
	if err := b.loadIR(offVal, asm.R0); err != nil {
		return err
	}
	b.emit(
		asm.JSLT.Imm(asm.R0, 0, failEINVAL),
		asm.StoreMem(asm.R10, scratchOff, asm.R0, asm.DWord),
	)

	// Reject nil file payload before returning (0, nil) on empty buffers.
	if err := b.loadIR(fileVal, asm.R1); err != nil {
		return err
	}
	b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))
	b.emitCoreFieldLoad(asm.R1, asm.R1, binaryParametersProjection.Root, 0, asm.DWord)
	b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))

	// Validate destination slice length; zero-length reads return (0, nil).
	if err := b.loadSliceDescriptorIR(sliceVal, "len", asm.R2); err != nil {
		return err
	}
	b.emit(
		asm.JSLT.Imm(asm.R2, 0, failEINVAL),
		asm.JGT.Imm(asm.R2, int32(maxBound), failEINVAL),
		asm.JEq.Imm(asm.R2, 0, zeroRead),
		asm.StoreMem(asm.R10, scratchBufLen, asm.R2, asm.DWord),
	)

	slice := b.irFunction.Value(sliceVal)
	if maxBound > 0 && slice != nil && !slice.IsNil() {
		keepBufLen := b.valueLabelIR(call.ID, "file_readat_keep_len")
		initOK := b.valueLabelIR(call.ID, "file_readat_init_ok")
		readErr := b.valueLabelIR(call.ID, "file_readat_read_err")
		shortEOF := b.valueLabelIR(call.ID, "file_readat_short_eof")
		readFailEIO := b.valueLabelIR(call.ID, "file_readat_read_eio")
		cleanup := b.valueLabelIR(call.ID, "file_readat_cleanup")

		// Save destination buffer pointer.
		if err := b.loadIR(sliceVal, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, scratchDst, asm.R0, asm.DWord))

		// Reload bprm->file pointer and validate readable regular file via CO-RE.
		if err := b.loadIR(fileVal, asm.R1); err != nil {
			return err
		}
		b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))
		b.emitCoreFieldLoad(asm.R1, asm.R1, binaryParametersProjection.Root, 0, asm.DWord)
		b.emit(asm.JEq.Imm(asm.R1, 0, failEFAULT))

		b.emitCoreFieldLoad(asm.R2, asm.R1, kernelFileProjection.Root, 0, asm.Word)
		b.emit(
			asm.And.Imm(asm.R2, fmodeReadAndCanRead),
			asm.JNE.Imm(asm.R2, fmodeReadAndCanRead, failEBADF),
		)

		b.emitCoreFieldLoad(asm.R3, asm.R1, kernelFileProjection.Root, 1, asm.DWord)
		b.emit(asm.JEq.Imm(asm.R3, 0, failEIO))

		b.emitCoreFieldLoad(asm.R2, asm.R3, kernelInodeProjection.Root, 0, asm.Half)
		b.emit(
			asm.And.Imm(asm.R2, sIfmtMask),
			asm.JNE.Imm(asm.R2, sIfregVal, failEINVAL),
		)

		// Compute bounded read amount against signed 64-bit inode.i_size.
		b.emitCoreFieldLoad(asm.R4, asm.R3, kernelInodeProjection.Root, 1, asm.DWord)
		b.emit(
			asm.JSLT.Imm(asm.R4, 0, failEIO),
			asm.LoadMem(asm.R5, asm.R10, scratchOff, asm.DWord),
			asm.JSGE.Reg(asm.R5, asm.R4, failEOF),
			asm.Sub.Reg(asm.R4, asm.R5),
			asm.LoadMem(asm.R2, asm.R10, scratchBufLen, asm.DWord),
			asm.JGE.Reg(asm.R4, asm.R2, keepBufLen),
			asm.Mov.Reg(asm.R2, asm.R4),
		)
		b.mark(keepBufLen)
		b.emit(
			asm.JSLT.Imm(asm.R2, 1, failEOF),
			asm.JGT.Imm(asm.R2, int32(maxBound), failEINVAL),
			asm.StoreMem(asm.R10, scratchAmount, asm.R2, asm.DWord),
		)

		// Initialize file dynptr on dedicated 16-byte aligned stack slot.
		// Once bpf_dynptr_from_file is called, every exit path MUST call
		// bpf_dynptr_file_discard, including constructor failure.
		b.emit(
			asm.Mov.Imm(asm.R2, 0),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(b.fileDynptrSlot)),
			kfuncCall("bpf_dynptr_from_file"),
			asm.LSh.Imm(asm.R0, 32),
			asm.ArSh.Imm(asm.R0, 32),
			asm.JEq.Imm(asm.R0, 0, initOK),
		)
		b.emitErrnoFromSignedR0(asm.R1, "file_dynptr_init_errno")
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		// Perform bounded 64-bit-offset read through bpf_dynptr_read.
		b.mark(initOK)
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, scratchDst, asm.DWord),
			asm.LoadMem(asm.R2, asm.R10, scratchAmount, asm.DWord),
			asm.JSLT.Imm(asm.R2, 1, readFailEIO),
			asm.JGT.Imm(asm.R2, int32(maxBound), readFailEIO),
			asm.Mov.Reg(asm.R3, asm.R10),
			asm.Add.Imm(asm.R3, int32(b.fileDynptrSlot)),
			asm.LoadMem(asm.R4, asm.R10, scratchOff, asm.DWord),
			asm.Mov.Imm(asm.R5, 0),
			kernelHelperInstruction(asm.FnDynptrRead),
			asm.LSh.Imm(asm.R0, 32),
			asm.ArSh.Imm(asm.R0, 32),
			asm.JNE.Imm(asm.R0, 0, readErr),
			asm.LoadMem(asm.R1, asm.R10, scratchAmount, asm.DWord),
			asm.LoadMem(asm.R2, asm.R10, scratchBufLen, asm.DWord),
			asm.StoreMem(asm.R10, ptrOff, asm.R1, asm.DWord),
			asm.JLT.Reg(asm.R1, asm.R2, shortEOF),
			asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		b.mark(shortEOF)
		b.emit(
			asm.LoadImm(asm.R0, int64(bpfSentinelErrEOF), asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R0, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		b.mark(readErr)
		b.emitErrnoFromSignedR0(asm.R1, "file_dynptr_read_errno")
		b.emit(
			asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
			asm.StoreMem(asm.R10, errOff, asm.R1, asm.DWord),
			asm.Ja.Label(cleanup),
		)

		b.mark(readFailEIO)
		b.emitTupleErrno(ptrOff, errOff, uint64(linuxErrnoEIO))

		// Unconditionally release the file dynptr.
		b.mark(cleanup)
		b.emitSlotKfuncCall(b.fileDynptrSlot, "bpf_dynptr_file_discard")
		b.emit(asm.Ja.Label(done))

		for _, fail := range []struct {
			label   string
			errWord uint64
		}{
			{failEOF, bpfSentinelErrEOF},
			{failEBADF, bpfErrorTagErrno | uint64(linuxErrnoEBADF)},
			{failEIO, bpfErrorTagErrno | uint64(linuxErrnoEIO)},
		} {
			b.mark(fail.label)
			b.emitTupleErrorWord(ptrOff, errOff, fail.errWord)
			b.emit(asm.Ja.Label(done))
		}
	} else {
		b.emit(asm.Ja.Label(failEINVAL))
	}

	b.mark(zeroRead)
	b.emit(
		asm.StoreImm(asm.R10, ptrOff, 0, asm.DWord),
		asm.StoreImm(asm.R10, errOff, 0, asm.DWord),
		asm.Ja.Label(done),
	)

	b.mark(failEINVAL)
	b.emitTupleErrno(ptrOff, errOff, uint64(linuxErrnoEINVAL))
	b.emit(asm.Ja.Label(done))

	b.mark(failEFAULT)
	b.emitTupleErrno(ptrOff, errOff, uint64(linuxErrnoEFAULT))

	b.mark(done)
	return nil
}

func isArenaAddressSpaceCast(instruction asm.Instruction) bool {
	return instruction.OpCode == asm.Mov.Reg(instruction.Dst, instruction.Dst).OpCode &&
		instruction.Dst == instruction.Src && instruction.Offset == 1 && instruction.Constant == 1
}

func (b *backend) lowerArenaCall(call *InstructionIR, resource mapResource) error {
	arena := functionPlanArena(b.functionPlan)
	if call == nil || resource.Kind != ebpf.Arena || arena == nil {
		return FormatError("arena operation has no arena-map ownership plan")
	}
	operation, ok := arena.Call(call)
	if !ok || operation.MapName != resource.Name || operation.MapGlobal == nil || operation.Instruction == nil || operation.Instruction.Call == nil {
		return FormatError("arena operation has no matching ownership proof")
	}
	instruction := operation.Instruction
	registers, err := currentBPF.Helper.Arguments(5)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(operation.MapName))
	switch operation.Kind {
	case arenaAllocatePages:
		b.emit(
			asm.Mov.Imm(registers[1], 0),
			asm.Mov.Imm(registers[2], int32(operation.Pages)),
			asm.Mov.Imm(registers[3], -1), // NUMA_NO_NODE
			asm.Mov.Imm(registers[4], 0),
			kfuncCall("bpf_arena_alloc_pages"),
		)
		if err := b.storeIR(instruction.ID, currentBPF.Helper.ResultRegister); err != nil {
			return err
		}
	case arenaFree:
		if len(instruction.Call.Args) != 2 {
			return FormatError("Arena.Free lost its checked arguments")
		}
		return b.emitLinearResourceRelease(linearUnwindEntry{
			kind: linearResArena, mapName: operation.MapName, ptrVal: instruction.Call.Args[1], pages: operation.Pages,
		})
	default:
		return FormatError("unknown arena operation %d", operation.Kind)
	}
	return nil
}

func (b *backend) emitArenaFreePages(mapName string, ptrVal ValueID, pages uint32) error {
	registers, err := currentBPF.Helper.Arguments(3)
	if err != nil {
		return err
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.LoadMapPtr(registers[0], 0).WithReference(mapName))
	if err := b.loadIR(ptrVal, registers[1]); err != nil {
		return err
	}
	b.castArenaAllocationResultIR(ptrVal, registers[1])
	b.emit(asm.Mov.Imm(registers[2], int32(pages)), kfuncCall("bpf_arena_free_pages"))
	return nil
}

func (b *backend) lowerArenaDeferredCall(deferred *InstructionIR, operation arenaOperation) error {
	if deferred == nil || operation.Kind != arenaFree || operation.MapGlobal == nil || operation.Origin == nil || operation.Instruction == nil || operation.Instruction.Call == nil || len(operation.Instruction.Call.Args) != 2 {
		return FormatError("deferred Arena.Free has no matching ownership proof")
	}
	return b.emitLinearResourceRelease(linearUnwindEntry{
		kind: linearResArena, mapName: operation.MapName, ptrVal: operation.Instruction.Call.Args[1], pages: operation.Pages,
	})
}

func (b *backend) castArenaAllocationResultIR(value ValueID, register asm.Register) {
	arena := functionPlanArena(b.functionPlan)
	if arena == nil {
		return
	}
	for _, allocation := range arena.Allocations {
		if value == allocation.ID {
			b.emit(arenaAddressSpaceCast(register))
			return
		}
	}
}

type channelScratch struct {
	key           int16
	diagnosticKey int16
	value         int16
	flags         int16
	errno         int16
}

type channelMapLockScratch struct {
	resource *channelResource
	value    int16
	flags    int16
}

type channelSelectScratch struct {
	key           int16
	diagnosticKey int16
	chosen        int16
	best          int16
	errno         int16
	priorities    []int16
	locks         []channelMapLockScratch
	sendValues    []int16
}

type asyncLaunchScratch struct {
	key       int16
	value     int16
	arguments []int16
}

func (b *backend) allocateChannelScratch(instruction *InstructionIR, _ channelResolution) (channelScratch, error) {
	scratch := channelScratch{}
	var err error
	scratch.key, err = b.allocate(4)
	if err != nil {
		return channelScratch{}, err
	}
	scratch.diagnosticKey, err = b.allocate(4)
	if err != nil {
		return channelScratch{}, err
	}
	scratch.value, err = b.allocate(8)
	if err != nil {
		return channelScratch{}, err
	}
	scratch.errno, err = b.allocate(4)
	if err != nil {
		return channelScratch{}, err
	}
	scratch.flags, err = b.allocate(8)
	if err != nil {
		return channelScratch{}, err
	}
	return scratch, nil
}

func (b *backend) allocateChannelSelectScratch(selectStmt *InstructionIR, selection channelSelect) (channelSelectScratch, error) {
	stackAfterScratch, distinctChannels, err := channelSelectStackRequirement(b.frame.bytes(), selection)
	if err != nil {
		return channelSelectScratch{}, err
	}
	if stackAfterScratch > maxStackBytes {
		return channelSelectScratch{}, FormatError("buffered select resource limit: %d communication cases across %d channel maps require %d stack bytes total (%d additional bytes; %d already used; eBPF limit is %d)", len(selection.Cases), distinctChannels, stackAfterScratch, stackAfterScratch-b.frame.bytes(), b.frame.bytes(), maxStackBytes)
	}

	scratch := channelSelectScratch{
		priorities: make([]int16, len(selection.Cases)),
		sendValues: make([]int16, len(selection.Cases)),
	}
	if scratch.key, err = b.allocate(4); err != nil {
		return channelSelectScratch{}, err
	}
	if scratch.diagnosticKey, err = b.allocate(4); err != nil {
		return channelSelectScratch{}, err
	}
	if scratch.chosen, err = b.allocate(8); err != nil {
		return channelSelectScratch{}, err
	}
	if scratch.best, err = b.allocate(8); err != nil {
		return channelSelectScratch{}, err
	}
	if scratch.errno, err = b.allocate(4); err != nil {
		return channelSelectScratch{}, err
	}
	for index, communication := range selection.Cases {
		if scratch.priorities[index], err = b.allocate(4); err != nil {
			return channelSelectScratch{}, err
		}
		_, elementSize, elementAlign := channelResolutionElement(communication.Channel)
		if communication.State.Dir != types.SendOnly || !communication.Channel.Ok || elementSize == 0 {
			continue
		}
		if elementSize < 0 || elementSize > maxChannelBufferBytes || elementAlign <= 0 || elementAlign > 8 {
			return channelSelectScratch{}, FormatError("channel send value has an unsupported size or alignment")
		}
		if scratch.sendValues[index], err = b.allocateAligned(elementSize, elementAlign); err != nil {
			return channelSelectScratch{}, err
		}
	}
	resources := make(map[*channelResource]struct{})
	for _, communication := range selection.Cases {
		if communication.Channel.Resource != nil {
			resources[communication.Channel.Resource] = struct{}{}
		}
	}
	ordered := make([]*channelResource, 0, len(resources))
	for resource := range resources {
		ordered = append(ordered, resource)
	}
	sort.Slice(ordered, func(i, j int) bool { return ordered[i].Identity < ordered[j].Identity })
	scratch.locks = make([]channelMapLockScratch, len(ordered))
	for index, resource := range ordered {
		value, err := b.allocate(8)
		if err != nil {
			return channelSelectScratch{}, err
		}
		flags, err := b.allocate(8)
		if err != nil {
			return channelSelectScratch{}, err
		}
		scratch.locks[index] = channelMapLockScratch{resource: resource, value: value, flags: flags}
	}
	return scratch, nil
}

func channelSelectStackRequirement(current int, selection channelSelect) (required, distinctChannels int, err error) {
	stack := current
	reserve := func(size, alignment int) {
		stack = alignTo(stack, alignment) + size
	}
	for _, size := range []int{4, 4, 8, 8, 4} {
		reserve(size, 8)
	}
	for _, communication := range selection.Cases {
		reserve(4, 8) // Random arbitration priority.
		_, elementSize, elementAlign := channelResolutionElement(communication.Channel)
		if communication.State.Dir != types.SendOnly || !communication.Channel.Ok || elementSize == 0 {
			continue
		}
		if elementSize < 0 || elementSize > maxChannelBufferBytes || elementAlign <= 0 || elementAlign > 8 {
			return 0, 0, FormatError("channel send value has an unsupported size or alignment")
		}
		reserve(elementSize, elementAlign)
	}
	resources := make(map[*channelResource]struct{})
	for _, communication := range selection.Cases {
		if communication.Channel.Resource != nil {
			resources[communication.Channel.Resource] = struct{}{}
		}
	}
	for range resources {
		reserve(8, 8) // Map-value pointer.
		reserve(8, 8) // Resilient-lock flags.
	}
	return stack, len(resources), nil
}

func (b *backend) lowerChannelSelect(selectStmt *InstructionIR) error {
	selection, ok := b.channels.SelectsIR[selectStmt]
	if !ok {
		return FormatError("select has no validated static channel operation")
	}
	if err := b.initializeSelectResults(selectStmt); err != nil {
		return err
	}
	if len(selection.Cases) == 0 || !selectionHasBufferedChannel(selection) {
		return nil
	}
	scratch, exists := b.channelSelectScratch[selectStmt]
	if !exists {
		return FormatError("select channel operation has no transaction scratch")
	}
	diagnosticID, hasDiagnostic := b.channels.DiagnosticIDsIR[selectStmt]
	if selectionHasPersistentChannel(selection) && !hasDiagnostic {
		return FormatError("persistent select operation has no diagnostic identity")
	}
	if hasDiagnostic {
		// The instruction's signed immediate preserves the 32-bit map key.
		b.emit(asm.StoreImm(asm.R10, scratch.diagnosticKey, int64(int32(diagnosticID)), asm.Word))
	}
	for index, communication := range selection.Cases {
		if communication.State.Dir == types.SendOnly && !communication.Channel.Nil &&
			(communication.Channel.Resource != nil || communication.Channel.Local != nil) {
			if err := b.snapshotChannelSend(communication, scratch.sendValues[index]); err != nil {
				return err
			}
		}
	}
	if err := b.randomizeSelectPriorities(scratch); err != nil {
		return err
	}
	mapFailure := ""
	if len(scratch.locks) != 0 {
		mapFailure = b.newLabel("channel_map_failure")
	}
	if err := b.lookupSelectChannels(scratch, mapFailure); err != nil {
		return err
	}
	corrupt := b.newLabel("channel_state_invalid")
	noReady := b.newLabel("channel_select_default")
	done := b.newLabel("channel_select_done")
	lockFailures := make([]string, len(scratch.locks))
	for index := range lockFailures {
		lockFailures[index] = b.newLabel("channel_lock_failure")
	}
	for index, lock := range scratch.locks {
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, lock.value, asm.DWord),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(lock.flags)),
			kfuncCall(bpfResLockKfunc),
			asm.JNE.Imm(asm.R0, 0, lockFailures[index]),
		)
	}

	seenResources := make(map[*channelResource]bool)
	seenLocals := make(map[*localChannelResource]bool)
	for _, communication := range selection.Cases {
		resolution := communication.Channel
		switch {
		case resolution.Resource != nil:
			if seenResources[resolution.Resource] {
				continue
			}
			seenResources[resolution.Resource] = true
		case resolution.Local != nil:
			if seenLocals[resolution.Local] {
				continue
			}
			seenLocals[resolution.Local] = true
		default:
			continue
		}
		if err := b.loadSelectChannelValue(scratch, resolution, asm.R1); err != nil {
			return err
		}
		b.emitChannelStateValidation(resolution, asm.R1, corrupt)
	}

	b.emit(asm.Mov.Imm(asm.R0, -1), asm.StoreMem(asm.R10, scratch.chosen, asm.R0, asm.DWord))
	b.emit(asm.LoadImm(asm.R0, int64(uint64(1)<<32), asm.DWord), asm.StoreMem(asm.R10, scratch.best, asm.R0, asm.DWord))
	for index, communication := range selection.Cases {
		if communication.Channel.Resource == nil && communication.Channel.Local == nil {
			continue
		}
		if err := b.loadSelectChannelValue(scratch, communication.Channel, asm.R1); err != nil {
			return err
		}
		capacity := channelResolutionCapacity(communication.Channel)
		b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word))
		notReady := b.newLabel("channel_case_not_ready")
		if communication.State.Dir == types.SendOnly {
			if communication.Channel.Local != nil {
				b.emit(asm.LoadMem(asm.R0, asm.R1, localChannelClosedOffset, asm.Word), asm.JNE.Imm(asm.R0, 0, notReady))
			}
			if communication.Channel.Local != nil && communication.Channel.Local.Dynamic {
				b.emit(asm.LoadMem(asm.R0, asm.R1, localChannelCapacityOffset, asm.Word), asm.JGE.Reg(asm.R2, asm.R0, notReady))
			} else {
				b.emit(asm.JEq.Imm(asm.R2, int32(capacity), notReady))
			}
		} else {
			if communication.Channel.Local != nil {
				ready := b.newLabel("channel_closed_receive_ready")
				b.emit(asm.JNE.Imm(asm.R2, 0, ready))
				b.emit(asm.LoadMem(asm.R0, asm.R1, localChannelClosedOffset, asm.Word), asm.JEq.Imm(asm.R0, 0, notReady))
				b.mark(ready)
			} else {
				b.emit(asm.JEq.Imm(asm.R2, 0, notReady))
			}
		}
		b.emit(
			asm.LoadMem(asm.R0, asm.R10, scratch.priorities[index], asm.Word),
			asm.LoadMem(asm.R1, asm.R10, scratch.best, asm.DWord),
			asm.JGE.Reg(asm.R0, asm.R1, notReady),
			asm.StoreMem(asm.R10, scratch.best, asm.R0, asm.DWord),
			asm.Mov.Imm(asm.R0, int32(communication.CaseIndex)),
			asm.StoreMem(asm.R10, scratch.chosen, asm.R0, asm.DWord),
		)
		b.mark(notReady)
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.chosen, asm.DWord), asm.JEq.Imm(asm.R0, -1, noReady))
	caseLabels := make([]string, len(selection.Cases))
	for index, communication := range selection.Cases {
		caseLabels[index] = b.newLabel("channel_selected_case")
		b.emit(asm.JEq.Imm(asm.R0, int32(communication.CaseIndex), caseLabels[index]))
	}
	b.emit(asm.Ja.Label(corrupt))
	for index, communication := range selection.Cases {
		b.mark(caseLabels[index])
		if err := b.commitChannelCase(selectStmt, communication, scratch, index, corrupt); err != nil {
			return err
		}
		b.unlockSelectChannels(scratch, len(scratch.locks))
		b.emit(asm.Ja.Label(done))
	}

	b.mark(noReady)
	b.unlockSelectChannels(scratch, len(scratch.locks))
	b.emit(asm.Ja.Label(done))

	b.mark(corrupt)
	b.emit(asm.StoreImm(asm.R10, scratch.errno, -117, asm.Word))
	b.unlockSelectChannels(scratch, len(scratch.locks))
	if hasDiagnostic {
		if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
			return err
		}
	}
	b.emitChannelFailure()

	if mapFailure != "" {
		b.mark(mapFailure)
		b.emit(asm.StoreImm(asm.R10, scratch.errno, -2, asm.Word))
		if hasDiagnostic {
			if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
				return err
			}
		}
		b.emitChannelFailure()
	}

	for failedIndex, label := range lockFailures {
		b.mark(label)
		b.emit(asm.StoreMem(asm.R10, scratch.errno, asm.R0, asm.Word))
		b.unlockSelectChannels(scratch, failedIndex)
		if hasDiagnostic {
			if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
				return err
			}
		}
		b.emitChannelFailure()
	}
	b.mark(done)
	return nil
}

func (b *backend) randomizeSelectPriorities(scratch channelSelectScratch) error {
	if len(scratch.priorities) <= 1 {
		if len(scratch.priorities) == 1 {
			b.emit(asm.StoreImm(asm.R10, scratch.priorities[0], 0, asm.Word))
		}
		return nil
	}
	for index, destination := range scratch.priorities {
		if index == 0 {
			b.emit(
				kernelHelperInstruction(asm.FnGetPrandomU32),
				asm.Mov.Reg32(asm.R0, asm.R0),
				asm.StoreMem(asm.R10, destination, asm.R0, asm.Word),
			)
			continue
		}
		accepted := b.newLabel("channel_random_priority")
		for attempt := 0; attempt < 8; attempt++ {
			retry := b.newLabel("channel_random_retry")
			b.emit(kernelHelperInstruction(asm.FnGetPrandomU32), asm.Mov.Reg32(asm.R0, asm.R0))
			for previous := 0; previous < index; previous++ {
				b.emit(
					asm.LoadMem(asm.R1, asm.R10, scratch.priorities[previous], asm.Word),
					asm.JEq.Reg(asm.R0, asm.R1, retry),
				)
			}
			b.emit(asm.StoreMem(asm.R10, destination, asm.R0, asm.Word), asm.Ja.Label(accepted))
			b.mark(retry)
		}
		for candidate := 0; candidate <= index; candidate++ {
			collision := b.newLabel("channel_priority_fallback_collision")
			for previous := 0; previous < index; previous++ {
				b.emit(
					asm.LoadMem(asm.R0, asm.R10, scratch.priorities[previous], asm.Word),
					asm.JEq.Imm(asm.R0, int32(candidate), collision),
				)
			}
			b.emit(asm.StoreImm(asm.R10, destination, int64(candidate), asm.Word), asm.Ja.Label(accepted))
			b.mark(collision)
			if candidate == index {
				// There are index earlier priorities and index+1 candidates, so
				// this path is unreachable if earlier priorities are distinct.
				b.emit(asm.StoreImm(asm.R10, destination, int64(candidate), asm.Word), asm.Ja.Label(accepted))
			}
		}
		b.mark(accepted)
	}
	return nil
}

func (b *backend) lookupSelectChannels(scratch channelSelectScratch, mapFailure string) error {
	if len(scratch.locks) == 0 {
		return nil
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(asm.StoreImm(asm.R10, scratch.key, 0, asm.Word))
	for _, lock := range scratch.locks {
		b.emit(
			asm.LoadMapPtr(asm.R1, 0).WithReference(lock.resource.MapResource.Name),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(scratch.key)),
			kernelHelperInstruction(asm.FnMapLookupElem),
			asm.JEq.Imm(asm.R0, 0, mapFailure),
		)
		b.emit(asm.StoreMem(asm.R10, lock.value, asm.R0, asm.DWord))
	}
	return nil
}

func (b *backend) loadSelectMapValue(scratch channelSelectScratch, resource *channelResource, register asm.Register) {
	for _, lock := range scratch.locks {
		if lock.resource == resource {
			b.emit(asm.LoadMem(register, asm.R10, lock.value, asm.DWord))
			return
		}
	}
	panic("channel select resource was not preloaded")
}

func (b *backend) loadSelectChannelValue(scratch channelSelectScratch, resolution channelResolution, register asm.Register) error {
	if resolution.Resource != nil {
		b.loadSelectMapValue(scratch, resolution.Resource, register)
		return nil
	}
	if resolution.Local == nil || resolution.Local.IrMake == nil || resolution.Local.IrFunction != b.irFunction {
		return FormatError("local channel storage does not belong to the current function")
	}
	storage, ok := b.channelLocalStorageIR[resolution.Local.IrMake]
	if !ok {
		return FormatError("local channel has no stack backing")
	}
	b.emit(asm.Mov.Reg(register, asm.R10), asm.Add.Imm(register, int32(storage.offset)))
	return nil
}

func (b *backend) unlockSelectChannels(scratch channelSelectScratch, count int) {
	for index := min(count, len(scratch.locks)) - 1; index >= 0; index-- {
		lock := scratch.locks[index]
		b.emit(
			asm.LoadMem(asm.R1, asm.R10, lock.value, asm.DWord),
			asm.Mov.Reg(asm.R2, asm.R10),
			asm.Add.Imm(asm.R2, int32(lock.flags)),
			kfuncCall(bpfResUnlockKfunc),
		)
	}
}

func (b *backend) commitChannelCase(selectStmt *InstructionIR, communication channelCase, scratch channelSelectScratch, caseIndex int, corrupt string) error {
	resolution := communication.Channel
	element, elementSize, _ := channelResolutionElement(resolution)
	capacity := channelResolutionCapacity(resolution)
	if resolution.Resource == nil && resolution.Local == nil {
		return FormatError("selected nil channel case was reported ready")
	}
	if err := b.loadSelectChannelValue(scratch, resolution, asm.R1); err != nil {
		return err
	}
	if communication.State.Dir == types.SendOnly {
		b.emit(
			asm.LoadMem(asm.R2, asm.R1, channelTailOffset, asm.Word),
			asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
		)
		if elementSize != 0 {
			b.channelSlotPointer(resolution, asm.R1, asm.R2, asm.R3)
			if isScalar(element) {
				b.emit(
					asm.LoadMem(asm.R0, asm.R10, scratch.sendValues[caseIndex], b.scalarSize(element)),
					asm.StoreMem(asm.R3, 0, asm.R0, b.scalarSize(element)),
				)
			} else {
				b.emit(asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(scratch.sendValues[caseIndex])))
				if err := b.copyChannelValue(element, asm.R2, asm.R3); err != nil {
					return err
				}
			}
		}
		b.emit(asm.LoadMem(asm.R2, asm.R1, channelTailOffset, asm.Word), asm.Add.Imm(asm.R2, 1))
		wrapped := b.newLabel("channel_tail_wrapped")
		b.emitChannelIndexWrap(resolution, asm.R1, asm.R2, wrapped)
		b.mark(wrapped)
		b.emit(asm.StoreMem(asm.R1, channelTailOffset, asm.R2, asm.Word))
		b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word), asm.Add.Imm(asm.R2, 1))
		b.emit(asm.StoreMem(asm.R1, channelCountOffset, asm.R2, asm.Word))
		return b.setSelectResult(selectStmt, int32(communication.CaseIndex), 0)
	}

	b.emit(
		asm.LoadMem(asm.R2, asm.R1, channelHeadOffset, asm.Word),
		asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
	)
	if resolution.Local != nil {
		empty := b.newLabel("channel_closed_empty_receive")
		done := b.newLabel("channel_receive_committed")
		b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word), asm.JEq.Imm(asm.R2, 0, empty))
		if err := b.emitBufferedChannelReceive(selectStmt, communication, resolution, element, elementSize, corrupt); err != nil {
			return err
		}
		if err := b.setSelectResult(selectStmt, int32(communication.CaseIndex), 1); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
		b.mark(empty)
		b.emit(
			asm.LoadMem(asm.R2, asm.R1, localChannelClosedOffset, asm.Word),
			asm.JEq.Imm(asm.R2, 0, corrupt),
		)
		// The receive extracts were zeroed before case arbitration, matching a
		// receive from a closed, drained Go channel.
		if err := b.setSelectResult(selectStmt, int32(communication.CaseIndex), 0); err != nil {
			return err
		}
		b.mark(done)
		return nil
	}
	if err := b.emitBufferedChannelReceive(selectStmt, communication, resolution, element, elementSize, corrupt); err != nil {
		return err
	}
	return b.setSelectResult(selectStmt, int32(communication.CaseIndex), 1)
}

func (b *backend) emitBufferedChannelReceive(selectStmt *InstructionIR, communication channelCase, resolution channelResolution, element types.Type, elementSize int, corrupt string) error {
	if err := b.loadSelectChannelValue(b.channelSelectScratch[selectStmt], resolution, asm.R1); err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(asm.R2, asm.R1, channelHeadOffset, asm.Word),
		asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt),
	)
	if elementSize != 0 {
		b.channelSlotPointer(resolution, asm.R1, asm.R2, asm.R3)
		if extract := selectExtract(selectStmt, 2+communication.ReceiveIndex); extract != nil {
			if isScalar(element) {
				b.emit(asm.LoadMem(asm.R0, asm.R3, 0, b.scalarSize(element)))
				b.normalize(asm.R0, element)
				if err := b.storeIR(extract.ID, asm.R0); err != nil {
					return err
				}
			} else {
				if err := b.loadIR(extract.ID, asm.R2); err != nil {
					return err
				}
				if err := b.copyChannelValue(element, asm.R3, asm.R2); err != nil {
					return err
				}
			}
		}
	}
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelHeadOffset, asm.Word), asm.Add.Imm(asm.R2, 1))
	wrapped := b.newLabel("channel_head_wrapped")
	b.emitChannelIndexWrap(resolution, asm.R1, asm.R2, wrapped)
	b.mark(wrapped)
	b.emit(asm.StoreMem(asm.R1, channelHeadOffset, asm.R2, asm.Word))
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word), asm.Sub.Imm(asm.R2, 1))
	b.emit(asm.StoreMem(asm.R1, channelCountOffset, asm.R2, asm.Word))
	return nil
}

func (b *backend) initializeSelectResults(selectStmt *InstructionIR) error {
	for _, extract := range selectExtracts(selectStmt) {
		switch extract.FieldIdx {
		case 0:
			b.emit(asm.Mov.Imm(asm.R0, -1))
			if err := b.storeIR(extract.ID, asm.R0); err != nil {
				return err
			}
		case 1:
			b.emit(asm.Mov.Imm(asm.R0, 0))
			if err := b.storeIR(extract.ID, asm.R0); err != nil {
				return err
			}
		default:
			if isAggregateType(extract.Type) {
				storage, ok := b.aggregateStorageForIR(extract.ID)
				if !ok {
					return FormatError("select receive result has no aggregate storage")
				}
				b.zeroMemory(storage.offset, storage.size)
			} else {
				b.emit(asm.Mov.Imm(asm.R0, 0))
				if err := b.storeIR(extract.ID, asm.R0); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

func (b *backend) setSelectResult(selectStmt *InstructionIR, index, receiveOK int32) error {
	for _, extract := range selectExtracts(selectStmt) {
		switch extract.FieldIdx {
		case 0:
			b.emit(asm.Mov.Imm(asm.R0, index))
			if err := b.storeIR(extract.ID, asm.R0); err != nil {
				return err
			}
		case 1:
			b.emit(asm.Mov.Imm(asm.R0, receiveOK))
			if err := b.storeIR(extract.ID, asm.R0); err != nil {
				return err
			}
		}
	}
	return nil
}

func selectExtracts(selectStmt *InstructionIR) []*InstructionIR {
	if selectStmt == nil {
		return nil
	}
	value := selectStmt.Block.Function.Value(selectStmt.ID)
	if value == nil {
		return nil
	}
	var extracts []*InstructionIR
	for _, user := range value.Users {
		if user.Operation == IROpExtract && len(user.Args) == 1 && user.Args[0] == selectStmt.ID {
			extracts = append(extracts, user)
		}
	}
	return extracts
}

func selectExtract(selectStmt *InstructionIR, index int) *InstructionIR {
	for _, extract := range selectExtracts(selectStmt) {
		if extract.FieldIdx == index {
			return extract
		}
	}
	return nil
}

func (b *backend) snapshotChannelSend(communication channelCase, destination int16) error {
	_, elementSize, _ := channelResolutionElement(communication.Channel)
	if communication.Channel.Resource == nil && communication.Channel.Local == nil {
		return FormatError("channel send has no static storage")
	}
	if elementSize == 0 {
		return nil
	}
	if isScalar(communication.Value) {
		if err := b.loadIR(communication.State.Send, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, destination, asm.R0, b.scalarSize(communication.Value)))
		return nil
	}
	if err := b.loadIR(communication.State.Send, asm.R1); err != nil {
		return err
	}
	b.emit(asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(destination)))
	return b.copyChannelValue(communication.Value, asm.R1, asm.R2)
}

// copyChannelValue copies fields rather than the Go struct's raw byte range.
// This avoids reading uninitialized source padding and clears destination
// padding so a reused FIFO slot cannot retain bytes from an earlier value.
func (b *backend) copyChannelValue(typ types.Type, source, destination asm.Register) error {
	size := int(b.sizes.Sizeof(typ))
	if size < 0 || size > maxChannelBufferBytes {
		return FormatError("channel aggregate has an unsupported size")
	}
	b.zeroChannelMemory(destination, size, int(b.sizes.Alignof(typ)))
	return b.copyChannelFields(typ, source, destination, 0, 0)
}

func (b *backend) zeroChannelMemory(destination asm.Register, size, alignment int) {
	for offset := 0; offset < size; {
		remaining := size - offset
		var width asm.Size
		switch {
		case alignment >= 8 && remaining >= 8 && offset%8 == 0:
			width = asm.DWord
		case alignment >= 4 && remaining >= 4 && offset%4 == 0:
			width = asm.Word
		case alignment >= 2 && remaining >= 2 && offset%2 == 0:
			width = asm.Half
		default:
			width = asm.Byte
		}
		if width == asm.DWord {
			b.emit(asm.Mov.Imm(asm.R0, 0), asm.StoreMem(destination, int16(offset), asm.R0, width))
		} else {
			b.emit(asm.StoreImm(destination, int16(offset), 0, width))
		}
		offset += asmSizeBytes(width)
	}
}

func (b *backend) copyChannelFields(typ types.Type, source, destination asm.Register, sourceOffset, destinationOffset int) error {
	if b.sizes.Sizeof(typ) == 0 {
		return nil
	}
	if isScalar(typ) {
		size := int(b.sizes.Sizeof(typ))
		if size != 1 && size != 2 && size != 4 && size != 8 {
			return FormatError("channel scalar has unsupported size %d", size)
		}
		if sourceOffset > int(^uint16(0)>>1) || destinationOffset > int(^uint16(0)>>1) {
			return FormatError("channel field offset exceeds the BPF memory operand range")
		}
		width := b.scalarSize(typ)
		b.emit(
			asm.LoadMem(asm.R0, source, int16(sourceOffset), width),
			asm.StoreMem(destination, int16(destinationOffset), asm.R0, width),
		)
		return nil
	}
	switch underlying := types.Unalias(typ).Underlying().(type) {
	case *types.Array:
		elementSize := int(b.sizes.Sizeof(underlying.Elem()))
		for index := int64(0); index < underlying.Len(); index++ {
			offset := int(index) * elementSize
			if err := b.copyChannelFields(underlying.Elem(), source, destination, sourceOffset+offset, destinationOffset+offset); err != nil {
				return err
			}
		}
		return nil
	case *types.Struct:
		fields := structFields(underlying)
		offsets := b.sizes.Offsetsof(fields)
		for index, field := range fields {
			if field.Name() == "_" {
				continue
			}
			offset := int(offsets[index])
			if err := b.copyChannelFields(field.Type(), source, destination, sourceOffset+offset, destinationOffset+offset); err != nil {
				return err
			}
		}
		return nil
	default:
		return FormatError("channel aggregate contains unsupported field type %s", typ)
	}
}

func (b *backend) channelSlotPointer(resolution channelResolution, channelValue, index, destination asm.Register) {
	_, elementSize, _ := channelResolutionElement(resolution)
	slotsOffset := channelSlotsOffset
	if resolution.Local != nil {
		slotsOffset = localChannelSlotsOffset
	}
	b.emit(asm.Mov.Reg(destination, index))
	if elementSize != 1 {
		b.emit(asm.Mul.Imm(destination, int32(elementSize)))
	}
	b.emit(
		asm.Add.Imm(destination, int32(slotsOffset)),
		asm.Add.Reg(destination, channelValue),
	)
}

func (b *backend) lowerChannelClose(call *InstructionIR) error {
	resolution := b.channels.CloseOpsIR[call]
	if !resolution.Ok || resolution.Local == nil || resolution.Local.IrFunction != b.irFunction {
		return FormatError("close has no validated invocation-local channel")
	}
	storage, ok := b.channelLocalStorageIR[resolution.Local.IrMake]
	if !ok {
		return FormatError("closed local channel has no stack backing")
	}
	b.emit(
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, int32(storage.offset)),
		asm.StoreImm(asm.R1, localChannelClosedOffset, 1, asm.Word),
	)
	return nil
}

func (b *backend) emitChannelIndexBoundsCheck(resolution channelResolution, base, indexReg asm.Register, corrupt string) {
	b.emit(asm.JGE.Imm(indexReg, int32(channelResolutionCapacity(resolution)), corrupt))
	if resolution.Local.Dynamic {
		b.emit(asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word), asm.JGE.Reg(indexReg, asm.R0, corrupt))
	}
}

func (b *backend) emitChannelAdvanceIndex(resolution channelResolution, base asm.Register, indexOff int16, countDelta int32, prefix string) {
	b.emit(asm.LoadMem(asm.R2, base, indexOff, asm.Word), asm.Add.Imm(asm.R2, 1))
	wrapped := b.newLabel(prefix)
	b.emitChannelIndexWrap(resolution, base, asm.R2, wrapped)
	b.mark(wrapped)
	b.emit(
		asm.StoreMem(base, indexOff, asm.R2, asm.Word),
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.Add.Imm(asm.R2, countDelta),
		asm.StoreMem(base, channelCountOffset, asm.R2, asm.Word),
	)
}

func (b *backend) emitLocalChannelReceiveBody(resolution channelResolution, base asm.Register, element types.Type, elementSize int, value, receivedOK ValueID, prefix string) error {
	if value != NoValue && elementSize != 0 {
		b.channelSlotPointer(resolution, base, asm.R2, asm.R3)
		switch {
		case isScalar(element):
			b.emit(asm.LoadMem(asm.R0, asm.R3, 0, b.scalarSize(element)))
			b.normalize(asm.R0, element)
			if err := b.storeIR(value, asm.R0); err != nil {
				return err
			}
		case isAggregateType(element):
			if err := b.loadIR(value, asm.R2); err != nil {
				return err
			}
			if err := b.copyChannelValue(element, asm.R3, asm.R2); err != nil {
				return err
			}
		default:
			return FormatError("channel receive has unsupported element type %s", element)
		}
	}
	if err := b.loadSelectChannelValue(channelSelectScratch{}, resolution, base); err != nil {
		return err
	}
	b.emitChannelAdvanceIndex(resolution, base, channelHeadOffset, -1, prefix)
	if receivedOK != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 1))
		return b.storeIR(receivedOK, asm.R0)
	}
	return nil
}

func (b *backend) lowerReadyLocalChannelSend(send *InstructionIR) error {
	resolution := b.channels.ReadySendsIR[send]
	if !resolution.Ok || resolution.Local == nil || resolution.Local.IrFunction != b.irFunction {
		return FormatError("channel send has no validated ready local-channel state")
	}
	element, elementSize, _ := channelResolutionElement(resolution)
	base, corrupt := asm.R1, b.newLabel("local_channel_send_invalid")
	if err := b.loadSelectChannelValue(channelSelectScratch{}, resolution, base); err != nil {
		return err
	}
	b.emitChannelStateValidation(resolution, base, corrupt)
	b.emit(
		asm.LoadMem(asm.R2, base, localChannelClosedOffset, asm.Word),
		asm.JNE.Imm(asm.R2, 0, corrupt),
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
	)
	if resolution.Local.Dynamic {
		b.emit(asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word), asm.JGE.Reg(asm.R2, asm.R0, corrupt))
	} else {
		b.emit(asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt))
	}
	b.emit(asm.LoadMem(asm.R2, base, channelTailOffset, asm.Word))
	b.emitChannelIndexBoundsCheck(resolution, base, asm.R2, corrupt)
	if elementSize != 0 {
		b.channelSlotPointer(resolution, base, asm.R2, asm.R3)
		switch {
		case isScalar(element):
			if err := b.loadIR(send.Args[1], asm.R0); err != nil {
				return err
			}
			b.emit(asm.StoreMem(asm.R3, 0, asm.R0, b.scalarSize(element)))
		case isAggregateType(element):
			if err := b.loadIR(send.Args[1], asm.R2); err != nil {
				return err
			}
			if err := b.copyChannelValue(element, asm.R2, asm.R3); err != nil {
				return err
			}
		default:
			return FormatError("channel send has unsupported element type %s", element)
		}
	}
	b.emitChannelAdvanceIndex(resolution, base, channelTailOffset, 1, "local_channel_send_tail_wrapped")
	b.emit(asm.Ja.Label(corrupt + "_done"))
	b.mark(corrupt)
	b.emitChannelFailure()
	b.mark(corrupt + "_done")
	return nil
}

func (b *backend) lowerReadyLocalChannelReceive(receive *InstructionIR) error {
	resolution := b.channels.ReadyReceivesIR[receive]
	if !resolution.Ok || resolution.Local == nil || resolution.Local.IrFunction != b.irFunction {
		return FormatError("channel receive has no validated ready local-channel state")
	}
	element, elementSize, _ := channelResolutionElement(resolution)
	value, receivedOK := channelReceiveOutputsIR(receive)
	base, corrupt := asm.R1, b.newLabel("local_channel_receive_invalid")
	if err := b.loadSelectChannelValue(channelSelectScratch{}, resolution, base); err != nil {
		return err
	}
	b.emitChannelStateValidation(resolution, base, corrupt)
	b.emit(
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.JEq.Imm(asm.R2, 0, corrupt),
		asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
	)
	b.emitChannelIndexBoundsCheck(resolution, base, asm.R2, corrupt)
	if err := b.emitLocalChannelReceiveBody(resolution, base, element, elementSize, value, receivedOK, "local_channel_receive_head_wrapped"); err != nil {
		return err
	}
	b.emit(asm.Ja.Label(corrupt + "_done"))
	b.mark(corrupt)
	b.emitChannelFailure()
	b.mark(corrupt + "_done")
	return nil
}

func (b *backend) lowerClosedLocalChannelReceive(receive *InstructionIR) error {
	resolution, ok := b.channels.ClosedReceivesIR[receive]
	if !ok || resolution.Local == nil || resolution.Local.IrFunction != b.irFunction {
		return FormatError("channel receive has no closed local-channel proof")
	}
	element, elementSize, _ := channelResolutionElement(resolution)
	value, receivedOK := channelReceiveOutputsIR(receive)
	if value != NoValue {
		if err := b.zeroChannelReceiveValue(value); err != nil {
			return err
		}
	}
	base, empty, done, corrupt := asm.R1,
		b.newLabel("closed_channel_receive_empty"),
		b.newLabel("closed_channel_receive_done"),
		b.newLabel("closed_channel_receive_invalid")
	if err := b.loadSelectChannelValue(channelSelectScratch{}, resolution, base); err != nil {
		return err
	}
	capacity := channelResolutionCapacity(resolution)
	b.emitChannelStateValidation(resolution, base, corrupt)
	b.emit(
		asm.LoadMem(asm.R2, base, localChannelClosedOffset, asm.Word),
		asm.JNE.Imm(asm.R2, 1, corrupt),
	)
	if _, isRangeReceive := b.channels.RangeReceivesIR[receive]; isRangeReceive {
		// The closed queue contains at most its proven capacity. Keep the
		// induction variable in reserved R9 so the verifier can follow it across
		// the range loop's backedge. The first receive after capacity values
		// yields the terminal (zero, false) result.
		b.emit(
			asm.JGE.Imm(asm.R9, int32(capacity), empty),
			asm.Add.Imm(asm.R9, 1),
		)
	}
	b.emit(
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.JEq.Imm(asm.R2, 0, empty),
		asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
		asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
	)
	if err := b.emitLocalChannelReceiveBody(resolution, base, element, elementSize, value, receivedOK, "closed_channel_receive_head_wrapped"); err != nil {
		return err
	}
	b.emit(asm.Ja.Label(done))
	b.mark(empty)
	if receivedOK != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 0))
		if err := b.storeIR(receivedOK, asm.R0); err != nil {
			return err
		}
	}
	b.emit(asm.Ja.Label(done))
	b.mark(corrupt)
	b.emitChannelFailure()
	b.mark(done)
	return nil
}

func channelRangeEntryBlock(receive *InstructionIR) (*BlockIR, bool) {
	if receive == nil || receive.Block == nil {
		return nil, false
	}
	header := receive.Block
	var entry *BlockIR
	for _, predecessor := range header.Predecessors {
		if header.Dominates(predecessor) {
			continue
		}
		if entry != nil {
			return nil, false
		}
		entry = predecessor
	}
	if entry == nil || len(entry.Instructions) == 0 || len(entry.Successors) != 1 || entry.Successors[0] != header {
		return nil, false
	}
	if entry.Instructions[len(entry.Instructions)-1].Operation != IROpJump {
		return nil, false
	}
	return entry, true
}

func channelReceiveOutputsIR(receive *InstructionIR) (ValueID, ValueID) {
	if receive == nil {
		return NoValue, NoValue
	}
	if !receive.CommaOk {
		return receive.ID, NoValue
	}
	valueIR := receive.Block.Function.Value(receive.ID)
	if valueIR == nil {
		return NoValue, NoValue
	}
	var value, receivedOK ValueID
	for _, referrer := range valueIR.Users {
		if referrer.Operation != IROpExtract || len(referrer.Args) != 1 || referrer.Args[0] != receive.ID {
			continue
		}
		switch referrer.FieldIdx {
		case 0:
			value = referrer.ID
		case 1:
			receivedOK = referrer.ID
		}
	}
	return value, receivedOK
}

func (b *backend) zeroChannelReceiveValue(value ValueID) error {
	result := b.irValue(value)
	if result == nil {
		return FormatError("channel receive result is missing from IR")
	}
	if isAggregateType(result.Type) {
		if err := b.loadIR(value, asm.R1); err != nil {
			return err
		}
		return b.zeroMemoryAt(asm.R1, 0, int(b.sizes.Sizeof(result.Type)), int(b.sizes.Alignof(result.Type)))
	}
	b.emit(asm.Mov.Imm(asm.R0, 0))
	return b.storeIR(value, asm.R0)
}

func (b *backend) lowerLocalChannelMake(makeChan *InstructionIR) error {
	if b.channels == nil || b.channels.ByLocalIR[makeChan] == nil {
		return FormatError("local channel has no validated allocation plan")
	}
	local := b.channels.ByLocalIR[makeChan]
	storage, ok := b.channelLocalStorageIR[local.IrMake]
	if !ok {
		return FormatError("local channel has no allocated stack backing")
	}
	b.zeroMemory(storage.offset, storage.size)
	if local.Dynamic {
		if len(makeChan.Args) != 1 {
			return FormatError("dynamic local channel has no capacity operand")
		}
		if err := b.loadIR(makeChan.Args[0], asm.R0); err != nil {
			return err
		}
		size := b.irValue(makeChan.Args[0])
		if size == nil {
			return FormatError("dynamic local channel capacity is missing from IR")
		}
		b.normalize(asm.R0, size.Type)
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(storage.offset)),
			asm.StoreMem(asm.R1, localChannelCapacityOffset, asm.R0, asm.Word),
		)
	}
	return nil
}

// emitChannelStateValidation checks queue invariants before a select commits
// against a queue. A local dynamic channel uses its stored Go capacity for
// semantic validation, while its proven maximum remains the stack bound.
func (b *backend) emitChannelStateValidation(resolution channelResolution, base asm.Register, corrupt string) {
	capacity := channelResolutionCapacity(resolution)
	if resolution.Local != nil && resolution.Local.Dynamic {
		b.emit(
			asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word),
			asm.JEq.Imm(asm.R0, 0, corrupt),
			asm.JGT.Imm(asm.R0, int32(capacity), corrupt),
			asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
			asm.JGT.Imm(asm.R2, int32(capacity), corrupt),
			asm.JGT.Reg(asm.R2, asm.R0, corrupt),
			asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
			asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
			asm.JGE.Reg(asm.R2, asm.R0, corrupt),
			asm.LoadMem(asm.R2, base, channelTailOffset, asm.Word),
			asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
			asm.JGE.Reg(asm.R2, asm.R0, corrupt),
			asm.LoadMem(asm.R2, base, localChannelClosedOffset, asm.Word),
			asm.JGT.Imm(asm.R2, 1, corrupt),
		)
		return
	}
	b.emit(
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.JGT.Imm(asm.R2, int32(capacity), corrupt),
		asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
		asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
		asm.LoadMem(asm.R2, base, channelTailOffset, asm.Word),
		asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
	)
	if resolution.Local != nil {
		b.emit(asm.LoadMem(asm.R2, base, localChannelClosedOffset, asm.Word), asm.JGT.Imm(asm.R2, 1, corrupt))
	}
}

func (b *backend) emitChannelIndexWrap(resolution channelResolution, base, index asm.Register, wrapped string) {
	if resolution.Local != nil && resolution.Local.Dynamic {
		b.emit(
			asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word),
			asm.JNE.Reg(index, asm.R0, wrapped),
			asm.Mov.Imm(index, 0),
		)
		return
	}
	b.emit(
		asm.JNE.Imm(index, int32(channelResolutionCapacity(resolution)), wrapped),
		asm.Mov.Imm(index, 0),
	)
}

func (b *backend) beginChannelCritical(resource *channelResource, scratch channelScratch, mapFailure, lockFailure string) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(
		asm.StoreImm(asm.R10, scratch.key, 0, asm.Word),
		asm.LoadMapPtr(asm.R1, 0).WithReference(resource.MapResource.Name),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(scratch.key)),
		kernelHelperInstruction(asm.FnMapLookupElem),
		asm.JEq.Imm(asm.R0, 0, mapFailure),
		asm.StoreMem(asm.R10, scratch.value, asm.R0, asm.DWord),
		asm.Mov.Reg(asm.R1, asm.R0),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(scratch.flags)),
		kfuncCall(bpfResLockKfunc),
		asm.JNE.Imm(asm.R0, 0, lockFailure),
	)
	return nil
}

func (b *backend) loadChannelMapValue(scratch channelScratch, register asm.Register) {
	b.emit(asm.LoadMem(register, asm.R10, scratch.value, asm.DWord))
}

func (b *backend) emitChannelUnlock(scratch channelScratch) {
	b.loadChannelMapValue(scratch, asm.R1)
	b.emit(
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(scratch.flags)),
		kfuncCall(bpfResUnlockKfunc),
	)
}

func (b *backend) recordChannelDiagnostic(keyOffset, errnoOffset int16) error {
	if b.channels == nil || b.channels.DiagnosticMap == nil {
		return FormatError("channel runtime failure has no diagnostic map")
	}
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	b.emit(
		asm.LoadMapPtr(asm.R1, 0).WithReference(b.channels.DiagnosticMap.Name),
		asm.Mov.Reg(asm.R2, asm.R10),
		asm.Add.Imm(asm.R2, int32(keyOffset)),
		asm.Mov.Reg(asm.R3, asm.R10),
		asm.Add.Imm(asm.R3, int32(errnoOffset)),
		asm.Mov.Imm(asm.R4, 0),
		kernelHelperInstruction(asm.FnMapUpdateElem),
	)
	return nil
}

func (b *backend) emitChannelFailure() {
	if b.entry {
		failureAction := int32(2)
		if b.contract.Kind == ebpf.XDP {
			failureAction = 1
		}
		if b.contract.Kind == ebpf.SchedCLS {
			failureAction = 2
		}
		b.emit(asm.Mov.Imm(currentBPF.Entry.ResultRegister, failureAction), asm.Return())
		return
	}
	if b.asyncFailureFlag {
		b.markAsyncFailure()
	}
	if b.hasIndirectResult {
		b.emit(asm.LoadMem(asm.R1, asm.R10, b.resultPointer, asm.DWord))
		if resultType, ok := subprogramIndirectResultType(b.irFunction.Signature); ok {
			size := int(b.sizes.Sizeof(resultType))
			for offset := 0; offset < size; {
				width := asm.Byte
				switch {
				case size-offset >= 8 && offset%8 == 0:
					width = asm.DWord
				case size-offset >= 4 && offset%4 == 0:
					width = asm.Word
				case size-offset >= 2 && offset%2 == 0:
					width = asm.Half
				}
				b.emit(asm.StoreImm(asm.R1, int16(offset), 0, width))
				offset += asmSizeBytes(width)
			}
		}
	}
	b.emit(asm.Mov.Imm(currentBPF.Subprogram.ResultRegister, 0), asm.Return())
}

func (b *backend) emitChannelDiagFail(scratch channelScratch, label string, errno int32, imm, unlock bool) error {
	b.mark(label)
	if imm {
		b.emit(asm.StoreImm(asm.R10, scratch.errno, int64(errno), asm.Word))
	} else {
		b.emit(asm.StoreMem(asm.R10, scratch.errno, asm.R0, asm.Word))
	}
	if unlock {
		b.emitChannelUnlock(scratch)
	}
	if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
		return err
	}
	b.emitChannelFailure()
	return nil
}

func (b *backend) lowerChannelLenCap(call *InstructionIR, name string) error {
	resolution := b.channels.LengthsIR[call]
	if !resolution.Ok {
		return FormatError("channel operand has no validated static identity")
	}
	if (name == "cap" && (resolution.Local == nil || !resolution.Local.Dynamic)) || resolution.Nil {
		b.emit(asm.LoadImm(asm.R0, int64(channelResolutionCapacity(resolution)), asm.DWord))
		b.normalize(asm.R0, call.Type)
		return b.storeIR(call.ID, asm.R0)
	}
	if resolution.Local != nil {
		if resolution.Local.IrFunction != b.irFunction {
			return FormatError("local channel query crosses its allocating function")
		}
		storage, ok := b.channelLocalStorageIR[resolution.Local.IrMake]
		if !ok {
			return FormatError("local channel query has no stack backing")
		}
		fieldOff := int16(channelCountOffset)
		if name == "cap" {
			fieldOff = localChannelCapacityOffset
		}
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(storage.offset)),
			asm.LoadMem(asm.R0, asm.R1, fieldOff, asm.Word),
		)
		return b.storeIR(call.ID, asm.R0)
	}
	resource := resolution.Resource
	if resource == nil {
		return FormatError("buffered channel len has no generated map")
	}
	scratch, ok := b.channelScratch[call]
	if !ok {
		return FormatError("channel len has no map lookup scratch")
	}
	diagnosticID, ok := b.channels.DiagnosticIDsIR[call]
	if !ok {
		return FormatError("channel len operation has no diagnostic identity")
	}
	b.emit(asm.StoreImm(asm.R10, scratch.diagnosticKey, int64(int32(diagnosticID)), asm.Word))
	mapFailure := b.newLabel("channel_len_map_failure")
	lockFailure := b.newLabel("channel_len_lock_failure")
	corrupt := b.newLabel("channel_len_state_invalid")
	done := b.newLabel("channel_len_done")
	if err := b.beginChannelCritical(resource, scratch, mapFailure, lockFailure); err != nil {
		return err
	}
	b.loadChannelMapValue(scratch, asm.R1)
	b.emit(
		asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word),
		asm.JGT.Imm(asm.R2, int32(resource.Capacity), corrupt),
		asm.LoadMem(asm.R2, asm.R1, channelHeadOffset, asm.Word), asm.JGE.Imm(asm.R2, int32(resource.Capacity), corrupt),
		asm.LoadMem(asm.R2, asm.R1, channelTailOffset, asm.Word), asm.JGE.Imm(asm.R2, int32(resource.Capacity), corrupt),
		asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word),
	)
	if err := b.storeIR(call.ID, asm.R2); err != nil {
		return err
	}
	b.emitChannelUnlock(scratch)
	b.emit(asm.Ja.Label(done))
	for _, f := range []struct {
		label  string
		errno  int32
		imm    bool
		unlock bool
	}{
		{corrupt, -117, true, true},
		{mapFailure, -2, true, false},
		{lockFailure, 0, false, false},
	} {
		if err := b.emitChannelDiagFail(scratch, f.label, f.errno, f.imm, f.unlock); err != nil {
			return err
		}
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerChannelValueLoad(instruction *InstructionIR) bool {
	if instruction == nil || !isChannelType(instruction.Type) || b.channels == nil {
		return false
	}
	resolution := channelResolveIR(b.channels, b.irFunction, instruction.ID)
	if resolution.Ok {
		var identity int64
		if resolution.Resource != nil {
			identity = int64(resolution.Resource.Identity)
		} else if resolution.Local != nil {
			identity = int64(resolution.Local.Identity)
		}
		b.emit(asm.LoadImm(asm.R0, identity, asm.DWord))
		return b.storeIR(instruction.ID, asm.R0) == nil
	}
	return false
}

// ringSendPlan forwards private initializer values, preserving their original
// evaluation even when reserve fails. Unknown aliases keep the normal copy.
type ringSendPlan struct {
	fields  []ringField
	omitted map[*InstructionIR]bool
}

type ringField struct {
	offset int64
	store  *InstructionIR
}

func planRingSend(fn *FunctionIR, sel *InstructionIR, sizes types.Sizes) *ringSendPlan {
	if sizes == nil || sel.Select == nil || sel.Select.Blocking || len(sel.Select.States) != 1 {
		return nil
	}
	state := sel.Select.States[0]
	channel := fn.Value(state.Chan)
	if channel == nil || state.Dir != types.SendOnly {
		return nil
	}
	ch, ok := types.Unalias(channel.Type).Underlying().(*types.Chan)
	if !ok || ch.Dir() != types.SendOnly {
		return nil
	}
	plan := &ringSendPlan{omitted: make(map[*InstructionIR]bool)}
	if !plan.collect(fn, fn.Value(state.Send), sel, 0, sizes) {
		return nil
	}
	return plan
}

func (p *ringSendPlan) collect(fn *FunctionIR, v *ValueIR, consumer *InstructionIR, offset int64, sizes types.Sizes) bool {
	if v == nil || !isAggregateType(v.Type) || sizes.Sizeof(v.Type) > 32767 || v.Def == nil || v.Def.Operation != IROpUnOp || v.Def.Token != token.MUL || len(v.Def.Args) != 1 || len(v.Users) != 1 || v.Users[0] != consumer {
		return false
	}
	load := v.Def
	ptr := fn.Value(load.Args[0])
	if ptr == nil || ptr.Def == nil || ptr.Def.Operation != IROpAlloc || ptr.Def.Block != consumer.Block || load.Block != consumer.Block {
		return false
	}
	block := consumer.Block.Instructions
	before := func(a, b *InstructionIR) bool { return slices.Index(block, a) < slices.Index(block, b) }
	if !before(ptr.Def, load) || !before(load, consumer) {
		return false
	}
	omitted := []*InstructionIR{ptr.Def, load}
	var fields []ringField
	for _, use := range ptr.Users {
		if use == load {
			continue
		}
		if use.Block != consumer.Block {
			return false
		}
		field := ringField{store: use}
		if use.Operation == IROpFieldAddr || use.Operation == IROpIndexAddr {
			address := fn.Value(use.ID)
			ref := (mir.RegionResolver{Sizes: sizes}).Reference(fn, use.ID)
			if address == nil || len(address.Users) != 1 || !ref.Range.OffsetKnown || len(ref.Regions) != 1 || ref.Regions[0].OwnerID != ptr.ID {
				return false
			}
			field.offset, field.store = ref.Range.Offset, address.Users[0]
			omitted = append(omitted, use)
		}
		store := field.store
		address := use.ID
		if store == use {
			address = ptr.ID
		}
		if store.Operation != IROpStore || len(store.Args) != 2 || store.Args[0] != address || store.Block != consumer.Block || !before(ptr.Def, store) || !before(store, load) {
			return false
		}
		fields = append(fields, field)
		omitted = append(omitted, store)
	}
	slices.SortFunc(fields, func(a, b ringField) int { return cmp.Compare(a.offset, b.offset) })
	end := int64(0)
	for _, field := range fields {
		value := fn.Value(field.store.Args[1])
		if value == nil || field.offset < end {
			return false
		}
		end = field.offset + sizes.Sizeof(value.Type)
		if end > sizes.Sizeof(v.Type) {
			return false
		}
	}
	for _, field := range fields {
		value := fn.Value(field.store.Args[1])
		if sizes.Sizeof(value.Type) == 0 {
			continue
		}
		field.offset += offset
		if !p.collect(fn, value, field.store, field.offset, sizes) {
			p.fields = append(p.fields, field)
		}
	}
	for _, in := range omitted {
		p.omitted[in] = true
	}
	return true
}

func (b *backend) emitRingFields(plan *ringSendPlan, size int) error {
	offset := 0
	for _, field := range plan.fields {
		if err := b.zeroMemoryAt(asm.R1, offset, int(field.offset)-offset, 1); err != nil {
			return err
		}
		value := b.irFunction.Value(field.store.Args[1])
		if err := b.loadIR(value.ID, asm.R2); err != nil {
			return err
		}
		if isScalar(value.Type) {
			b.emit(asm.StoreMem(asm.R1, int16(field.offset), asm.R2, asmSize(int(b.sizes.Sizeof(value.Type)))))
		} else {
			b.emit(asm.Add.Imm(asm.R1, int32(field.offset)))
			if err := b.copyMemory(value.Type, asm.R2, asm.R1); err != nil {
				return err
			}
			b.emit(asm.Sub.Imm(asm.R1, int32(field.offset)))
		}
		offset = int(field.offset + b.sizes.Sizeof(value.Type))
	}
	return b.zeroMemoryAt(asm.R1, offset, size-offset, 1)
}

// lowerRingSend uses the select case index to report a full ring. No
// reservation survives a branch out of this instruction.
func (b *backend) lowerRingSend(sel *InstructionIR, r mapResource) error {
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	full, done := b.newLabel("ring_full"), b.newLabel("ring_done")
	b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(r.Name), asm.Mov.Imm(asm.R2, int32(r.ValueSize)), asm.Mov.Imm(asm.R3, 0), kernelHelperInstruction(asm.FnRingbufReserve), asm.JEq.Imm(asm.R0, 0, full), asm.Mov.Reg(asm.R1, asm.R0))
	if sel.Select == nil || len(sel.Select.States) != 1 {
		return FormatError("ring buffer has no single select communication state")
	}
	if plan := b.ringSends[sel]; plan != nil {
		if err := b.emitRingFields(plan, r.ValueSize); err != nil {
			return err
		}
	} else {
		if err := b.loadIR(sel.Select.States[0].Send, asm.R2); err != nil {
			return err
		}
		if isScalar(r.ValueType) {
			b.emit(asm.StoreMem(asm.R1, 0, asm.R2, asmSize(r.ValueSize)))
		} else if err := b.copyMemory(r.ValueType, asm.R2, asm.R1); err != nil {
			return err
		}
	}
	b.emit(asm.Mov.Imm(asm.R2, 0), kernelHelperInstruction(asm.FnRingbufSubmit))
	if err := b.setSelectResult(sel, 0, 0); err != nil {
		return err
	}
	b.emit(asm.Ja.Label(done))
	b.mark(full)
	if err := b.setSelectResult(sel, -1, 0); err != nil {
		return err
	}
	b.mark(done)
	return nil
}

func (b *backend) lowerQueueSelect(sel *InstructionIR, r mapResource) error {
	if sel.Select == nil || len(sel.Select.States) != 1 || sel.Select.Blocking {
		return FormatError("BPF queue select requires one communication case and a default")
	}
	state := sel.Select.States[0]
	if err := b.validateCallStorage(currentBPF.Helper); err != nil {
		return err
	}
	miss, done := b.newLabel("queue_default"), b.newLabel("queue_done")
	valueOffset := b.resourceScratch.value
	if state.Dir == types.SendOnly {
		if err := b.materializeMapOperandIR(state.Send, r.ValueType, valueOffset); err != nil {
			return err
		}
		if err := b.emitMapStackHelper(r.Name, valueOffset, asm.FnMapPushElem, true); err != nil {
			return err
		}
		b.emit(asm.JNE.Imm(asm.R0, 0, miss))
		if err := b.setSelectResult(sel, 0, 0); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
	} else {
		if err := b.emitMapStackHelper(r.Name, valueOffset, asm.FnMapPopElem, false); err != nil {
			return err
		}
		b.emit(asm.JNE.Imm(asm.R0, 0, miss))
		if extract := selectExtract(sel, 2); extract != nil {
			if isScalar(r.ValueType) {
				b.emit(asm.LoadMem(asm.R0, asm.R10, valueOffset, asmSize(r.ValueSize)))
				b.normalize(asm.R0, r.ValueType)
				if err := b.storeIR(extract.ID, asm.R0); err != nil {
					return err
				}
			} else {
				destination, ok := b.aggregateStorageForIR(extract.ID)
				if !ok {
					return FormatError("queue receive result has no aggregate storage")
				}
				b.emit(asm.Mov.Reg(asm.R1, asm.R10), asm.Add.Imm(asm.R1, int32(valueOffset)),
					asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(destination.offset)))
				if err := b.copyMemory(r.ValueType, asm.R1, asm.R2); err != nil {
					return err
				}
			}
		}
		if err := b.setSelectResult(sel, 0, 1); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
	}
	b.mark(miss)
	if err := b.setSelectResult(sel, -1, 0); err != nil {
		return err
	}
	b.mark(done)
	return nil
}

type channelLowerer struct {
	compilation *channelCompilation
}

func (l *channelLowerer) reservedRegs(fn *FunctionIR) []asm.Register {
	if l.compilation == nil {
		return nil
	}
	for receive := range l.compilation.RangeReceivesIR {
		if receive.Block != nil && receive.Block.Function == fn {
			return []asm.Register{asm.R9}
		}
	}
	return nil
}

func (l *channelLowerer) reserveStack(_ *backend) error { return nil }

func (l *channelLowerer) lower(_ *backend, _ *BlockIR, _ *InstructionIR) (bool, error) {
	return false, nil
}

func lowerAsyncCallback(site *asyncSite, targetSymbol string) (asm.Instructions, error) {
	if site == nil || targetSymbol == "" {
		return nil, FormatError("asynchronous callback has no target symbol")
	}
	registerCount := len(site.Arguments)
	if registerCount > len(currentBPF.Subprogram.ArgumentRegisters) {
		return nil, FormatError("asynchronous callback requires %d arguments but BPF subprograms support at most %d", registerCount, len(currentBPF.Subprogram.ArgumentRegisters))
	}
	code := asm.Instructions{
		asm.Mov.Imm(asm.R6, 0).WithSymbol(site.CallbackSymbol),
		asm.Mov.Imm(asm.R7, 0),
		asm.Mov.Imm(asm.R8, 0),
		asm.Mov.Imm(asm.R9, 0),
		asm.StoreMem(asm.R10, -8, asm.R3, asm.DWord),
		asm.Mov.Reg(asm.R6, asm.R3),
	}
	parameterCount := site.CallbackArgumentCount
	for index := 0; index < parameterCount; index++ {
		argument := site.Arguments[index]
		register := currentBPF.Subprogram.ArgumentRegisters[index]
		size := scalarASMSize(argument.Typ)
		code = append(code, asm.LoadMem(register, asm.R6, argument.Offset, size))
		code = append(code, scalarNormalizationInstructions(register, argument.Typ)...)
	}
	for index := parameterCount; index < len(site.Arguments); index++ {
		argument := site.Arguments[index]
		register := currentBPF.Subprogram.ArgumentRegisters[index]
		code = append(code,
			asm.Mov.Reg(register, asm.R6),
			asm.Add.Imm(register, int32(argument.Offset)),
		)
	}
	code = append(code,
		asm.Call.Label(targetSymbol),
		asm.LoadMem(asm.R6, asm.R10, -8, asm.DWord),
		asm.StoreImm(asm.R6, asyncStateOffset, asyncStateIdle, asm.Word),
		asm.Mov.Imm(asm.R0, 0),
		asm.Return(),
	)
	return code, nil
}

func asyncCompareAndSwapInstruction(dst, src asm.Register, size asm.Size, offset int16) asm.Instruction {
	// cilium/ebpf represents an atomic operation in OpCode, but its Marshal
	// path snapshots Constant before extracting that operation. Preserve the
	// BPF_CMPXCHG immediate here instead of emitting the zero-value BPF_ADD.
	instruction := asm.CmpXchg.Mem(dst, src, size, offset)
	instruction.Constant = int64(asm.CmpXchg >> 8)
	return instruction
}

func scalarASMSize(typ types.Type) asm.Size {
	switch scalarWidth(typ) {
	case 8:
		return asm.Byte
	case 16:
		return asm.Half
	case 32:
		return asm.Word
	default:
		return asm.DWord
	}
}

func scalarNormalizationInstructions(register asm.Register, typ types.Type) asm.Instructions {
	width := scalarWidth(typ)
	if width == 64 {
		return nil
	}
	instructions := asm.Instructions{asm.Mov.Reg32(register, register)}
	if isSigned(typ) {
		shift := int32(64 - width)
		instructions = append(instructions, asm.LSh.Imm(register, shift), asm.ArSh.Imm(register, shift))
	} else if width < 32 {
		instructions = append(instructions, asm.And.Imm32(register, int32((uint64(1)<<width)-1)))
	}
	return instructions
}

func resolveAsyncKfuncObjectReferences(program *ebpf.ProgramSpec, kernelTypes *btf.Spec) error {
	if program == nil {
		return nil
	}
	var name string
	for index, instruction := range program.Instructions {
		if !instruction.IsKfuncCall() || instruction.Reference() != bpfWQSetCallbackKfunc {
			continue
		}
		if name == "" {
			var err error
			name, err = workqueueCallbackObjectName(kernelTypes)
			if err != nil {
				return err
			}
		}
		program.Instructions[index] = instruction.WithReference(name)
	}
	return nil
}

func workqueueCallbackObjectName(kernelTypes *btf.Spec) (string, error) {
	if kernelTypes == nil {
		return bpfWQSetCallbackKfunc, nil
	}

	for _, local := range workqueueKfuncMetadata() {
		if local.Name != bpfWQSetCallbackKfunc && local.Name != bpfWQSetCallbackImpl {
			continue
		}
		var target *btf.Func
		err := kernelTypes.TypeByName(local.Name, &target)
		if errors.Is(err, btf.ErrNotFound) {
			continue
		}
		if err != nil {
			return "", WrapError(fmt.Sprintf("ruraq: resolve workqueue callback %s in reference BTF", local.Name), err)
		}
		if err := btf.CheckTypeCompatibility(local.Type, target.Type); err != nil {
			// Accept KF_IMPLICIT_ARGS 3-argument bpf_wq_set_callback_impl where the
			// kernel strips the trailing implicit aux parameter from the public proto.
			if local.Name == bpfWQSetCallbackImpl {
				if tp, ok := target.Type.(*btf.FuncProto); ok && len(tp.Params) == 3 {
					return local.Name, nil
				}
			}
			return "", WrapError(fmt.Sprintf("ruraq: incompatible workqueue callback %s in reference BTF", local.Name), err)
		}
		return local.Name, nil
	}
	return "", FormatError("ruraq: reference BTF contains neither supported workqueue callback ABI")
}

func resolveAsyncKfuncCalls(program *ebpf.ProgramSpec) error {
	var hasCalls bool
	for _, instruction := range program.Instructions {
		if instruction.Src == asm.PseudoKfuncCall && isCompilerKfuncName(instruction.Reference()) {
			hasCalls = true
			break
		}
	}
	if !hasCalls {
		return nil
	}
	kernelTypes, err := btf.LoadKernelSpec()
	if err != nil {
		return WrapError("ruraq: load kernel BTF for asynchronous workqueue kfuncs", err)
	}
	var ids asyncKfuncIDs
	hasAsyncCalls := false
	for _, instruction := range program.Instructions {
		if instruction.Src == asm.PseudoKfuncCall && isAsyncKfuncName(instruction.Reference()) {
			hasAsyncCalls = true
			break
		}
	}
	if hasAsyncCalls {
		ids, err = resolveAsyncKfuncIDs(kernelTypes)
		if err != nil {
			return WrapError("ruraq: kernel does not provide the required BPF workqueue kfuncs", err)
		}
	}
	for index := range program.Instructions {
		instruction := &program.Instructions[index]
		if instruction.Src != asm.PseudoKfuncCall || !isCompilerKfuncName(instruction.Reference()) {
			continue
		}
		name := instruction.Reference()
		switch name {
		case bpfWQInitKfunc:
			instruction.Constant = int64(ids.Init)
		case bpfWQSetCallbackKfunc, bpfWQSetCallbackImpl:
			instruction.Constant = int64(ids.SetCallback)
		case bpfWQStartKfunc:
			instruction.Constant = int64(ids.Start)
		case bpfResLockKfunc, bpfResUnlockKfunc:
			var function *btf.Func
			if err := kernelTypes.TypeByName(name, &function); err != nil {
				return WrapError(fmt.Sprintf("ruraq: kernel does not provide required channel kfunc %s", name), err)
			}
			id, err := kernelTypes.TypeID(function)
			if err != nil {
				return WrapError(fmt.Sprintf("ruraq: resolve kernel BTF ID for %s", name), err)
			}
			instruction.Constant = int64(id)
		default:
			return FormatError("ruraq: unknown asynchronous kfunc reference %q", name)
		}
		program.Instructions[index] = program.Instructions[index].WithReference("")
	}
	return nil
}

func isAsyncKfuncName(name string) bool {
	call, ok := lookupKernelCallByBTF(name)
	return ok && call.Resource == "workqueue"
}

func isCompilerKfuncName(name string) bool {
	call, ok := lookupKernelCallByBTF(name)
	return ok && (call.Resource == "workqueue" || call.Resource == "resource_spin_lock")
}

func kfuncCall(name string) asm.Instruction {
	call, ok := lookupKernelCallByBTF(name)
	if !ok {
		panic(FormatError("BPF kfunc %q is missing from the kernel-call registry", name))
	}
	return asm.Instruction{
		OpCode:   asm.OpCode(asm.JumpClass).SetJumpOp(asm.Call),
		Src:      asm.PseudoKfuncCall,
		Constant: -1,
	}.WithReference(call.BTFSymbol)
}

type asyncLowerer struct {
	compilation *asyncCompilation
}

func (l *asyncLowerer) reservedRegs(_ *FunctionIR) []asm.Register { return nil }

func (l *asyncLowerer) reserveStack(_ *backend) error { return nil }

func (l *asyncLowerer) lower(_ *backend, _ *BlockIR, _ *InstructionIR) (bool, error) {
	return false, nil
}

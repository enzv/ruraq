// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"go/types"
	"sort"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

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
		return channelSelectScratch{}, FormatError("buffered select resource limit: %d communication cases across %d channel maps require %d stack bytes total (%d additional bytes; %d already used; eBPF limit is %d)", len(selection.cases), distinctChannels, stackAfterScratch, stackAfterScratch-b.frame.bytes(), b.frame.bytes(), maxStackBytes)
	}

	scratch := channelSelectScratch{
		priorities: make([]int16, len(selection.cases)),
		sendValues: make([]int16, len(selection.cases)),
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
	for index, communication := range selection.cases {
		if scratch.priorities[index], err = b.allocate(4); err != nil {
			return channelSelectScratch{}, err
		}
		_, elementSize, elementAlign := channelResolutionElement(communication.channel)
		if communication.state.Dir != types.SendOnly || !communication.channel.ok || elementSize == 0 {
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
	for _, communication := range selection.cases {
		if communication.channel.resource != nil {
			resources[communication.channel.resource] = struct{}{}
		}
	}
	ordered := make([]*channelResource, 0, len(resources))
	for resource := range resources {
		ordered = append(ordered, resource)
	}
	sort.Slice(ordered, func(i, j int) bool { return ordered[i].identity < ordered[j].identity })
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

func channelSelectStackRequirement(current int, selection channelSelect) (required int, distinctChannels int, err error) {
	stack := current
	reserve := func(size, alignment int) {
		stack = alignTo(stack, alignment) + size
	}
	for _, size := range []int{4, 4, 8, 8, 4} {
		reserve(size, 8)
	}
	for _, communication := range selection.cases {
		reserve(4, 8) // Random arbitration priority.
		_, elementSize, elementAlign := channelResolutionElement(communication.channel)
		if communication.state.Dir != types.SendOnly || !communication.channel.ok || elementSize == 0 {
			continue
		}
		if elementSize < 0 || elementSize > maxChannelBufferBytes || elementAlign <= 0 || elementAlign > 8 {
			return 0, 0, FormatError("channel send value has an unsupported size or alignment")
		}
		reserve(elementSize, elementAlign)
	}
	resources := make(map[*channelResource]struct{})
	for _, communication := range selection.cases {
		if communication.channel.resource != nil {
			resources[communication.channel.resource] = struct{}{}
		}
	}
	for range resources {
		reserve(8, 8) // Map-value pointer.
		reserve(8, 8) // Resilient-lock flags.
	}
	return stack, len(resources), nil
}

func (b *backend) lowerChannelSelect(selectStmt *InstructionIR) error {
	selection, ok := b.channels.selectsIR[selectStmt]
	if !ok {
		return FormatError("select has no validated static channel operation")
	}
	if err := b.initializeSelectResults(selectStmt); err != nil {
		return err
	}
	if len(selection.cases) == 0 || !selectionHasBufferedChannel(selection) {
		return nil
	}
	scratch, exists := b.channelSelectScratch[selectStmt]
	if !exists {
		return FormatError("select channel operation has no transaction scratch")
	}
	diagnosticID, hasDiagnostic := b.channels.diagnosticIDsIR[selectStmt]
	if selectionHasPersistentChannel(selection) && !hasDiagnostic {
		return FormatError("persistent select operation has no diagnostic identity")
	}
	if hasDiagnostic {
		// The instruction's signed immediate preserves the 32-bit map key.
		b.emit(asm.StoreImm(asm.R10, scratch.diagnosticKey, int64(int32(diagnosticID)), asm.Word))
	}
	for index, communication := range selection.cases {
		if communication.state.Dir == types.SendOnly && !communication.channel.nil &&
			(communication.channel.resource != nil || communication.channel.local != nil) {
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
	for _, communication := range selection.cases {
		resolution := communication.channel
		switch {
		case resolution.resource != nil:
			if seenResources[resolution.resource] {
				continue
			}
			seenResources[resolution.resource] = true
		case resolution.local != nil:
			if seenLocals[resolution.local] {
				continue
			}
			seenLocals[resolution.local] = true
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
	for index, communication := range selection.cases {
		if communication.channel.resource == nil && communication.channel.local == nil {
			continue
		}
		if err := b.loadSelectChannelValue(scratch, communication.channel, asm.R1); err != nil {
			return err
		}
		capacity := channelResolutionCapacity(communication.channel)
		b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word))
		notReady := b.newLabel("channel_case_not_ready")
		if communication.state.Dir == types.SendOnly {
			if communication.channel.local != nil {
				b.emit(asm.LoadMem(asm.R0, asm.R1, localChannelClosedOffset, asm.Word), asm.JNE.Imm(asm.R0, 0, notReady))
			}
			if communication.channel.local != nil && communication.channel.local.dynamic {
				b.emit(asm.LoadMem(asm.R0, asm.R1, localChannelCapacityOffset, asm.Word), asm.JGE.Reg(asm.R2, asm.R0, notReady))
			} else {
				b.emit(asm.JEq.Imm(asm.R2, int32(capacity), notReady))
			}
		} else {
			if communication.channel.local != nil {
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
			asm.Mov.Imm(asm.R0, int32(communication.caseIndex)),
			asm.StoreMem(asm.R10, scratch.chosen, asm.R0, asm.DWord),
		)
		b.mark(notReady)
	}
	b.emit(asm.LoadMem(asm.R0, asm.R10, scratch.chosen, asm.DWord), asm.JEq.Imm(asm.R0, -1, noReady))
	caseLabels := make([]string, len(selection.cases))
	for index, communication := range selection.cases {
		caseLabels[index] = b.newLabel("channel_selected_case")
		b.emit(asm.JEq.Imm(asm.R0, int32(communication.caseIndex), caseLabels[index]))
	}
	b.emit(asm.Ja.Label(corrupt))
	for index, communication := range selection.cases {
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
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	b.emit(asm.StoreImm(asm.R10, scratch.key, 0, asm.Word))
	for _, lock := range scratch.locks {
		b.emit(
			asm.LoadMapPtr(asm.R1, 0).WithReference(lock.resource.mapResource.name),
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
	if resolution.resource != nil {
		b.loadSelectMapValue(scratch, resolution.resource, register)
		return nil
	}
	if resolution.local == nil || resolution.local.irMake == nil || resolution.local.irFunction != b.irFunction {
		return FormatError("local channel storage does not belong to the current function")
	}
	storage, ok := b.channelLocalStorageIR[resolution.local.irMake]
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
	resolution := communication.channel
	element, elementSize, _ := channelResolutionElement(resolution)
	capacity := channelResolutionCapacity(resolution)
	if resolution.resource == nil && resolution.local == nil {
		return FormatError("selected nil channel case was reported ready")
	}
	if err := b.loadSelectChannelValue(scratch, resolution, asm.R1); err != nil {
		return err
	}
	if communication.state.Dir == types.SendOnly {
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
		return b.setSelectResult(selectStmt, int32(communication.caseIndex), 0)
	}

	b.emit(
		asm.LoadMem(asm.R2, asm.R1, channelHeadOffset, asm.Word),
		asm.JGE.Imm(asm.R2, int32(capacity), corrupt),
	)
	if resolution.local != nil {
		empty := b.newLabel("channel_closed_empty_receive")
		done := b.newLabel("channel_receive_committed")
		b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word), asm.JEq.Imm(asm.R2, 0, empty))
		if err := b.emitBufferedChannelReceive(selectStmt, communication, resolution, element, elementSize, corrupt); err != nil {
			return err
		}
		if err := b.setSelectResult(selectStmt, int32(communication.caseIndex), 1); err != nil {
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
		if err := b.setSelectResult(selectStmt, int32(communication.caseIndex), 0); err != nil {
			return err
		}
		b.mark(done)
		return nil
	}
	if err := b.emitBufferedChannelReceive(selectStmt, communication, resolution, element, elementSize, corrupt); err != nil {
		return err
	}
	return b.setSelectResult(selectStmt, int32(communication.caseIndex), 1)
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
		if extract := selectExtract(selectStmt, 2+communication.receiveIndex); extract != nil {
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
	_, elementSize, _ := channelResolutionElement(communication.channel)
	if communication.channel.resource == nil && communication.channel.local == nil {
		return FormatError("channel send has no static storage")
	}
	if elementSize == 0 {
		return nil
	}
	if isScalar(communication.value) {
		if err := b.loadIR(communication.state.Send, asm.R0); err != nil {
			return err
		}
		b.emit(asm.StoreMem(asm.R10, destination, asm.R0, b.scalarSize(communication.value)))
		return nil
	}
	if err := b.loadIR(communication.state.Send, asm.R1); err != nil {
		return err
	}
	b.emit(asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(destination)))
	return b.copyChannelValue(communication.value, asm.R1, asm.R2)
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
	if resolution.local != nil {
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
	resolution := b.channels.closeOpsIR[call]
	if !resolution.ok || resolution.local == nil || resolution.local.irFunction != b.irFunction {
		return FormatError("close has no validated invocation-local channel")
	}
	storage, ok := b.channelLocalStorageIR[resolution.local.irMake]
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

func (b *backend) lowerReadyLocalChannelSend(send *InstructionIR) error {
	resolution := b.channels.readySendsIR[send]
	if !resolution.ok || resolution.local == nil || resolution.local.irFunction != b.irFunction {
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
	if resolution.local.dynamic {
		b.emit(asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word), asm.JGE.Reg(asm.R2, asm.R0, corrupt))
	} else {
		b.emit(asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt))
	}
	b.emit(asm.LoadMem(asm.R2, base, channelTailOffset, asm.Word))
	if resolution.local.dynamic {
		b.emit(
			asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt),
			asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word),
			asm.JGE.Reg(asm.R2, asm.R0, corrupt),
		)
	} else {
		b.emit(asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt))
	}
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
	b.emit(
		asm.LoadMem(asm.R2, base, channelTailOffset, asm.Word),
		asm.Add.Imm(asm.R2, 1),
	)
	wrapped := b.newLabel("local_channel_send_tail_wrapped")
	b.emitChannelIndexWrap(resolution, base, asm.R2, wrapped)
	b.mark(wrapped)
	b.emit(
		asm.StoreMem(base, channelTailOffset, asm.R2, asm.Word),
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.Add.Imm(asm.R2, 1),
		asm.StoreMem(base, channelCountOffset, asm.R2, asm.Word),
		asm.Ja.Label(corrupt+"_done"),
	)
	b.mark(corrupt)
	b.emitChannelFailure()
	b.mark(corrupt + "_done")
	return nil
}

func (b *backend) lowerReadyLocalChannelReceive(receive *InstructionIR) error {
	resolution := b.channels.readyReceivesIR[receive]
	if !resolution.ok || resolution.local == nil || resolution.local.irFunction != b.irFunction {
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
	if resolution.local.dynamic {
		b.emit(
			asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt),
			asm.LoadMem(asm.R0, base, localChannelCapacityOffset, asm.Word),
			asm.JGE.Reg(asm.R2, asm.R0, corrupt),
		)
	} else {
		b.emit(asm.JGE.Imm(asm.R2, int32(channelResolutionCapacity(resolution)), corrupt))
	}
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
	b.emit(
		asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
		asm.Add.Imm(asm.R2, 1),
	)
	wrapped := b.newLabel("local_channel_receive_head_wrapped")
	b.emitChannelIndexWrap(resolution, base, asm.R2, wrapped)
	b.mark(wrapped)
	b.emit(
		asm.StoreMem(base, channelHeadOffset, asm.R2, asm.Word),
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.Sub.Imm(asm.R2, 1),
		asm.StoreMem(base, channelCountOffset, asm.R2, asm.Word),
	)
	if receivedOK != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 1))
		if err := b.storeIR(receivedOK, asm.R0); err != nil {
			return err
		}
	}
	b.emit(asm.Ja.Label(corrupt + "_done"))
	b.mark(corrupt)
	b.emitChannelFailure()
	b.mark(corrupt + "_done")
	return nil
}

func (b *backend) lowerClosedLocalChannelReceive(receive *InstructionIR) error {
	resolution, ok := b.channels.closedReceivesIR[receive]
	if !ok || resolution.local == nil || resolution.local.irFunction != b.irFunction {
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
	if _, isRangeReceive := b.channels.rangeReceivesIR[receive]; isRangeReceive {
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
			return FormatError("closed channel receive has unsupported element type %s", element)
		}
	}
	if err := b.loadSelectChannelValue(channelSelectScratch{}, resolution, base); err != nil {
		return err
	}
	b.emit(
		asm.LoadMem(asm.R2, base, channelHeadOffset, asm.Word),
		asm.Add.Imm(asm.R2, 1),
	)
	wrapped := b.newLabel("closed_channel_receive_head_wrapped")
	b.emitChannelIndexWrap(resolution, base, asm.R2, wrapped)
	b.mark(wrapped)
	b.emit(
		asm.StoreMem(base, channelHeadOffset, asm.R2, asm.Word),
		asm.LoadMem(asm.R2, base, channelCountOffset, asm.Word),
		asm.Sub.Imm(asm.R2, 1),
		asm.StoreMem(base, channelCountOffset, asm.R2, asm.Word),
	)
	if receivedOK != NoValue {
		b.emit(asm.Mov.Imm(asm.R0, 1))
		if err := b.storeIR(receivedOK, asm.R0); err != nil {
			return err
		}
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
	if b.channels == nil || b.channels.byLocalIR[makeChan] == nil {
		return FormatError("local channel has no validated allocation plan")
	}
	local := b.channels.byLocalIR[makeChan]
	storage, ok := b.channelLocalStorageIR[local.irMake]
	if !ok {
		return FormatError("local channel has no allocated stack backing")
	}
	b.zeroMemory(storage.offset, storage.size)
	if local.dynamic {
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
	if resolution.local != nil && resolution.local.dynamic {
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
	if resolution.local != nil {
		b.emit(asm.LoadMem(asm.R2, base, localChannelClosedOffset, asm.Word), asm.JGT.Imm(asm.R2, 1, corrupt))
	}
}

func (b *backend) emitChannelIndexWrap(resolution channelResolution, base, index asm.Register, wrapped string) {
	if resolution.local != nil && resolution.local.dynamic {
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
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	b.emit(
		asm.StoreImm(asm.R10, scratch.key, 0, asm.Word),
		asm.LoadMapPtr(asm.R1, 0).WithReference(resource.mapResource.name),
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
	if b.channels == nil || b.channels.diagnosticMap == nil {
		return FormatError("channel runtime failure has no diagnostic map")
	}
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	b.emit(
		asm.LoadMapPtr(asm.R1, 0).WithReference(b.channels.diagnosticMap.name),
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
		if b.contract.kind == ebpf.XDP {
			failureAction = 1
		}
		if b.contract.kind == ebpf.SchedCLS {
			failureAction = 2
		}
		b.emit(asm.Mov.Imm(currentBPF.entry.resultRegister, failureAction), asm.Return())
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
	b.emit(asm.Mov.Imm(currentBPF.subprogram.resultRegister, 0), asm.Return())
}

func (b *backend) lowerChannelLenCap(call *InstructionIR, name string) error {
	resolution := b.channels.lengthsIR[call]
	if !resolution.ok {
		return FormatError("channel operand has no validated static identity")
	}
	if name == "cap" && resolution.local != nil && resolution.local.dynamic {
		if resolution.local.irFunction != b.irFunction {
			return FormatError("local channel capacity query crosses its allocating function")
		}
		storage, ok := b.channelLocalStorageIR[resolution.local.irMake]
		if !ok {
			return FormatError("local channel capacity query has no stack backing")
		}
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(storage.offset)),
			asm.LoadMem(asm.R0, asm.R1, localChannelCapacityOffset, asm.Word),
		)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
		return nil
	}
	if name == "cap" || resolution.nil {
		capacity := int64(channelResolutionCapacity(resolution))
		b.emit(asm.LoadImm(asm.R0, capacity, asm.DWord))
		b.normalize(asm.R0, call.Type)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
		return nil
	}
	if resolution.local != nil {
		if resolution.local.irFunction != b.irFunction {
			return FormatError("local channel length query crosses its allocating function")
		}
		storage, ok := b.channelLocalStorageIR[resolution.local.irMake]
		if !ok {
			return FormatError("local channel length query has no stack backing")
		}
		b.emit(
			asm.Mov.Reg(asm.R1, asm.R10),
			asm.Add.Imm(asm.R1, int32(storage.offset)),
			asm.LoadMem(asm.R0, asm.R1, channelCountOffset, asm.Word),
		)
		if err := b.storeIR(call.ID, asm.R0); err != nil {
			return err
		}
		return nil
	}
	resource := resolution.resource
	if resource == nil {
		return FormatError("buffered channel len has no generated map")
	}
	scratch, ok := b.channelScratch[call]
	if !ok {
		return FormatError("channel len has no map lookup scratch")
	}
	diagnosticID, ok := b.channels.diagnosticIDsIR[call]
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
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word))
	b.emit(asm.JGT.Imm(asm.R2, int32(resource.capacity), corrupt))
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelHeadOffset, asm.Word), asm.JGE.Imm(asm.R2, int32(resource.capacity), corrupt))
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelTailOffset, asm.Word), asm.JGE.Imm(asm.R2, int32(resource.capacity), corrupt))
	b.emit(asm.LoadMem(asm.R2, asm.R1, channelCountOffset, asm.Word))
	if err := b.storeIR(call.ID, asm.R2); err != nil {
		return err
	}
	b.emitChannelUnlock(scratch)
	b.emit(asm.Ja.Label(done))
	b.mark(corrupt)
	b.emit(asm.StoreImm(asm.R10, scratch.errno, -117, asm.Word))
	b.emitChannelUnlock(scratch)
	if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
		return err
	}
	b.emitChannelFailure()
	b.mark(mapFailure)
	b.emit(asm.StoreImm(asm.R10, scratch.errno, -2, asm.Word))
	if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
		return err
	}
	b.emitChannelFailure()
	b.mark(lockFailure)
	b.emit(asm.StoreMem(asm.R10, scratch.errno, asm.R0, asm.Word))
	if err := b.recordChannelDiagnostic(scratch.diagnosticKey, scratch.errno); err != nil {
		return err
	}
	b.emitChannelFailure()
	b.mark(done)
	return nil
}

func (b *backend) lowerChannelValueLoad(instruction *InstructionIR) bool {
	if instruction == nil || !isChannelType(instruction.Type) || b.channels == nil {
		return false
	}
	resolution := b.channels.resolveIR(b.irFunction, instruction.ID)
	if resolution.ok {
		var identity int64
		if resolution.resource != nil {
			identity = int64(resolution.resource.identity)
		} else if resolution.local != nil {
			identity = int64(resolution.local.identity)
		}
		b.emit(asm.LoadImm(asm.R0, identity, asm.DWord))
		return b.storeIR(instruction.ID, asm.R0) == nil
	}
	return false
}

// lowerRingSend uses the select case index to report a full ring. No
// reservation survives a branch out of this instruction.
func (b *backend) lowerRingSend(sel *InstructionIR, r mapResource) error {
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	full, done := b.newLabel("ring_full"), b.newLabel("ring_done")
	b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(r.name), asm.Mov.Imm(asm.R2, int32(r.valueSize)), asm.Mov.Imm(asm.R3, 0), kernelHelperInstruction(asm.FnRingbufReserve), asm.JEq.Imm(asm.R0, 0, full), asm.Mov.Reg(asm.R1, asm.R0))
	if sel.Select == nil || len(sel.Select.States) != 1 {
		return FormatError("ring buffer has no single select communication state")
	}
	if err := b.loadIR(sel.Select.States[0].Send, asm.R2); err != nil {
		return err
	}
	if isScalar(r.valueType) {
		b.emit(asm.StoreMem(asm.R1, 0, asm.R2, asmSize(r.valueSize)))
	} else if err := b.copyMemory(r.valueType, asm.R2, asm.R1); err != nil {
		return err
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
	if err := b.validateCallStorage(currentBPF.helper); err != nil {
		return err
	}
	miss, done := b.newLabel("queue_default"), b.newLabel("queue_done")
	valueOffset := b.resourceScratch.value
	if state.Dir == types.SendOnly {
		if err := b.materializeMapOperandIR(state.Send, r.valueType, valueOffset); err != nil {
			return err
		}
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(r.name),
			asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(valueOffset)),
			asm.Mov.Imm(asm.R3, 0), kernelHelperInstruction(asm.FnMapPushElem), asm.JNE.Imm(asm.R0, 0, miss))
		if err := b.setSelectResult(sel, 0, 0); err != nil {
			return err
		}
		b.emit(asm.Ja.Label(done))
	} else {
		b.emit(asm.LoadMapPtr(asm.R1, 0).WithReference(r.name),
			asm.Mov.Reg(asm.R2, asm.R10), asm.Add.Imm(asm.R2, int32(valueOffset)),
			kernelHelperInstruction(asm.FnMapPopElem), asm.JNE.Imm(asm.R0, 0, miss))
		if extract := selectExtract(sel, 2); extract != nil {
			if isScalar(r.valueType) {
				b.emit(asm.LoadMem(asm.R0, asm.R10, valueOffset, asmSize(r.valueSize)))
				b.normalize(asm.R0, r.valueType)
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
				if err := b.copyMemory(r.valueType, asm.R1, asm.R2); err != nil {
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
	for receive := range l.compilation.rangeReceivesIR {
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

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"unsafe"

	"ruraq.dev"
)

var CoreTaskIDs = make(ruraq.Array[uint32], 3)

var CoreTaskIP = make(ruraq.Array[uint64], 1)

func CoreTaskPortability(ctx *ruraq.Tracepoint) {
	task := ctx.Task()
	pid := uint32(task.PID)
	expectedPID := CoreTaskIDs.Lookup(0)
	if expectedPID == nil || *expectedPID != pid {
		return
	}
	tgid := uint32(task.TGID)
	CoreTaskIDs.Update(1, pid)
	CoreTaskIDs.Update(2, tgid)
	CoreTaskIP.Update(0, taskInstructionPointer(task))
	_ = int32(pid + tgid)
}

func taskInstructionPointer(task *ruraq.Task) uint64 {
	return task.Registers().InstructionPointer
}

func CoreTaskLocalMemory(_ *ruraq.Tracepoint) {
	task := new(ruraq.Task)
	task.PID = 17
	_ = task.PID
}

func CoreTaskBranch(ctx *ruraq.Tracepoint) {
	var task *ruraq.Task
	if ctx.PID() != 0 {
		task = ctx.Task()
	}
	if task == nil {
		return
	}
	_ = task.PID
}

func CoreTaskUncheckedNil(ctx *ruraq.Tracepoint) {
	var task *ruraq.Task
	if ctx.PID() != 0 {
		task = ctx.Task()
	}
	_ = task.PID
}

func CoreTaskMixedProvenance(ctx *ruraq.Tracepoint) {
	task := new(ruraq.Task)
	if ctx.PID() != 0 {
		task = ctx.Task()
	}
	_ = task.PID
}

func CoreTaskWrite(ctx *ruraq.Tracepoint) {
	task := ctx.Task()
	task.PID = 1
}

func CoreTaskFabricated(_ *ruraq.Tracepoint) {
	task := new(ruraq.Task)
	_ = int32(task.Registers().InstructionPointer)
}

func CoreTaskUnsafe(ctx *ruraq.Tracepoint) {
	task := ctx.Task()
	_ = *(*int32)(unsafe.Add(unsafe.Pointer(task), 4))
}

func CoreTaskAddressEscape(ctx *ruraq.Tracepoint) {
	task := ctx.Task()
	_ = coreScalar(&task.PID)
}

func coreScalar(value *int32) int32 {
	return *value
}

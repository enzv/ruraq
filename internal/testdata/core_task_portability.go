// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"os"
	"unsafe"

	"ruraq.dev"
)

var CoreTaskIDs [3]uint32

var CoreTaskIP [1]uint64

func CoreTaskPortability(ctx *ruraq.Tracepoint) {
	task := ctx.Task()
	pid := uint32(task.PID)
	if CoreTaskIDs[0] != pid {
		return
	}
	tgid := uint32(task.TGID)
	CoreTaskIDs[1] = pid
	CoreTaskIDs[2] = tgid
	CoreTaskIP[0] = taskInstructionPointer(task)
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
	if os.Getpid() != 0 {
		task = ctx.Task()
	}
	if task == nil {
		return
	}
	_ = task.PID
}

func CoreTaskUncheckedNil(ctx *ruraq.Tracepoint) {
	var task *ruraq.Task
	if os.Getpid() != 0 {
		task = ctx.Task()
	}
	_ = task.PID
}

func CoreTaskMixedProvenance(ctx *ruraq.Tracepoint) {
	task := new(ruraq.Task)
	if os.Getpid() != 0 {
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

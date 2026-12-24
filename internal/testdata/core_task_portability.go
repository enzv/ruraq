// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"os"
	"unsafe"

	"ruraq.dev"
)

type coreTaskStruct struct {
	_    ruraq.KernelType `btf:"task_struct"`
	PID  int32            `btf:"pid"`
	TGID int32            `btf:"tgid"`
}

type localTaskStruct struct {
	PID int32
}

var CoreTaskIDs [3]uint32

var CoreTaskIP [1]uint64

func CoreTaskPortability(_ *ruraq.Tracepoint) {
	task := ruraq.CurrentTask()
	fields := (*coreTaskStruct)(unsafe.Pointer(task))
	pid := uint32(fields.PID)
	if CoreTaskIDs[0] != pid {
		return
	}
	tgid := uint32(fields.TGID)
	CoreTaskIDs[1] = pid
	CoreTaskIDs[2] = tgid
	CoreTaskIP[0] = taskInstructionPointer(task)
	_ = int32(pid + tgid)
}

func taskInstructionPointer(task *ruraq.Task) uint64 {
	return task.Registers().PC()
}

func CoreTaskLocalMemory(_ *ruraq.Tracepoint) {
	task := new(localTaskStruct)
	task.PID = 17
	_ = task.PID
}

func CoreTaskBranch(_ *ruraq.Tracepoint) {
	var task *coreTaskStruct
	if os.Getpid() != 0 {
		task = (*coreTaskStruct)(unsafe.Pointer(ruraq.CurrentTask()))
	}
	if task == nil {
		return
	}
	_ = task.PID
}

func CoreTaskUncheckedNil(_ *ruraq.Tracepoint) {
	var task *coreTaskStruct
	if os.Getpid() != 0 {
		task = (*coreTaskStruct)(unsafe.Pointer(ruraq.CurrentTask()))
	}
	_ = task.PID
}

func CoreTaskMixedProvenance(_ *ruraq.Tracepoint) {
	task := new(ruraq.Task)
	if os.Getpid() != 0 {
		task = ruraq.CurrentTask()
	}
	_ = task.Registers().PC()
}

func CoreTaskWrite(_ *ruraq.Tracepoint) {
	task := (*coreTaskStruct)(unsafe.Pointer(ruraq.CurrentTask()))
	task.PID = 1
}

func CoreTaskFabricated(_ *ruraq.Tracepoint) {
	task := new(ruraq.Task)
	_ = int32(task.Registers().PC())
}

func CoreTaskUnsafe(_ *ruraq.Tracepoint) {
	task := ruraq.CurrentTask()
	_ = *(*int32)(unsafe.Add(unsafe.Pointer(task), 4))
}

func CoreTaskAddressEscape(_ *ruraq.Tracepoint) {
	task := (*coreTaskStruct)(unsafe.Pointer(ruraq.CurrentTask()))
	_ = coreScalar(&task.PID)
}

func coreScalar(value *int32) int32 {
	return *value
}

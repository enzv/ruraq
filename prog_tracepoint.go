// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

// Tracepoint identifies the context parameter of a tracepoint program.
// Its fields are not accessible in v1.
type Tracepoint struct{ taskContext }

// RawTracepoint identifies a non-sleepable Linux raw tracepoint context.
// The selected event determines which arguments are available.
type RawTracepoint struct{ taskContext }

// SyscallNumber returns the syscall number supplied by sys_enter on a 64-bit
// Linux kernel. It panics when called as an ordinary Go method.
func (*RawTracepoint) SyscallNumber() int64 {
	panic("ruraq: SyscallNumber is an eBPF compiler intrinsic")
}

// SyscallResult returns the result supplied by sys_exit on a 64-bit Linux
// kernel. It panics when called as an ordinary Go method.
func (*RawTracepoint) SyscallResult() int64 {
	panic("ruraq: SyscallResult is an eBPF compiler intrinsic")
}

// SetStatus sets the status returned by the BPF_PROG_TEST_RUN system call.
// It panics when called as an ordinary Go method.
func (*RawTracepoint) SetStatus(status int32) {
	panic("ruraq: SetStatus is an eBPF compiler intrinsic")
}

// Tracing is an optional first parameter for BTF-based tracing programs
// (fentry, fexit, btftracepoint, fmodret, lsm) when the program needs the raw
// trampoline context pointer for a context-taking intrinsic.
type Tracing struct{ taskContext }

// TaskIter identifies a Linux task iterator (iter/task) context.
type TaskIter struct{ taskContext }

// Task returns the current task_struct pointer, or nil at the terminal
// end-of-iteration callback.
func (*TaskIter) Task() *Task {
	panic("ruraq: TaskIter.Task is an eBPF compiler intrinsic")
}

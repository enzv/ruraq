// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"time"

	"golang.org/x/sys/unix"
)

// Tracing is an optional first parameter for BTF-based tracing programs
// (fentry, fexit, btftracepoint, fmodret, lsm) when the program needs the raw
// trampoline context pointer for a context-taking intrinsic.
type Tracing struct{ _ opaque[Tracing] }

// FuncArgCount returns the number of arguments of the traced kernel function
// via bpf_get_func_arg_cnt. It panics when called as an ordinary Go method.
func (*Tracing) FuncArgCount() uint32 {
	panic(errIntrinsic)
}

// FuncArg reads the i-th argument of the traced kernel function via
// bpf_get_func_arg. It panics when called as an ordinary Go method.
func (*Tracing) FuncArg(i uint32) (uint64, error) {
	panic(errIntrinsic)
}

// FuncRet reads the return value of the traced kernel function via
// bpf_get_func_ret. It panics when called as an ordinary Go method.
func (*Tracing) FuncRet() (uint64, error) {
	panic(errIntrinsic)
}

// Tracepoint identifies the context parameter of a tracepoint program.
// Its fields are not accessible in v1.
type Tracepoint struct{ _ opaque[Tracepoint] }

// Cookie returns the user-provided attach cookie for the current tracepoint
// link via bpf_get_attach_cookie. It panics when called as an ordinary Go
// method.
func (*Tracepoint) Cookie() uint64 {
	panic(errIntrinsic)
}

// RawTracepoint identifies a non-sleepable Linux raw tracepoint context.
// The selected event determines which arguments are available.
type RawTracepoint struct{ _ opaque[RawTracepoint] }

// Arg returns the i-th 64-bit raw tracepoint argument from
// bpf_raw_tracepoint_args.args[i]. i must be a non-negative compile-time
// constant. It panics when called as an ordinary Go method.
func (*RawTracepoint) Arg(i int) uint64 {
	panic(errIntrinsic)
}

// Cookie returns the user-provided attach cookie for the current raw tracepoint
// link via bpf_get_attach_cookie. It panics when called as an ordinary Go method.
func (*RawTracepoint) Cookie() uint64 {
	panic(errIntrinsic)
}

// FuncArg reads the i-th raw tracepoint argument from ctx->args[i].
// The index must be a compile-time constant from 0 to 5. It panics when called
// as an ordinary Go method.
func (*RawTracepoint) FuncArg(i uint32) (uint64, error) {
	panic(errIntrinsic)
}

// Probe is the entry context of a kernel or user probe.
// Options.KernelBTF supplies the target register layout.
type Probe struct{ _ opaque[Probe] }

// Registers returns a borrowed, read-only view of the probe's saved registers.
// It panics when called as an ordinary Go method.
func (*Probe) Registers() *unix.PtraceRegs {
	panic(errIntrinsic)
}

// Cookie returns the user-provided attach cookie for the current probe link
// via bpf_get_attach_cookie. It panics when called as an ordinary Go method.
func (*Probe) Cookie() uint64 {
	panic(errIntrinsic)
}

// FuncIP returns the address of the traced kernel or user function via
// bpf_get_func_ip. It panics when called as an ordinary Go method.
func (*Probe) FuncIP() uintptr {
	panic(errIntrinsic)
}

// IsReturn reports whether the current kprobe.session invocation is running on
// function return rather than function entry via bpf_session_is_return.
// It panics when called as an ordinary Go method.
func (*Probe) IsReturn() bool {
	panic(errIntrinsic)
}

// SessionCookie returns a pointer to the per-session 64-bit cookie shared
// between function entry and return in a kprobe.session program via
// bpf_session_cookie. It panics when called as an ordinary Go method.
func (*Probe) SessionCookie() *uint64 {
	panic(errIntrinsic)
}

// RetProbe is the return context of a kernel or user probe.
type RetProbe struct{ Probe }

// ReturnValue returns the captured function return register (ax on x86_64).
func (*RetProbe) ReturnValue() uint64 {
	panic(errIntrinsic)
}

// PerfEvent is the read-only entry context of a Linux perf event program.
// Options.KernelBTF supplies its reference ABI.
type PerfEvent struct{ _ opaque[PerfEvent] }

// SamplePeriod returns the sample period reported by the current perf event
// in that event's counter units. It panics when called as an ordinary Go method.
func (*PerfEvent) SamplePeriod() uint64 {
	panic(errIntrinsic)
}

// Cookie returns the user-provided attach cookie for the current perf event
// link via bpf_get_attach_cookie. It panics when called as an ordinary Go
// method.
func (*PerfEvent) Cookie() uint64 {
	panic(errIntrinsic)
}

// TaskIter identifies a Linux task iterator (iter/task) context.
type TaskIter struct{ _ opaque[TaskIter] }

// Task returns the current task_struct pointer, or nil at the terminal
// end-of-iteration callback.
func (*TaskIter) Task() *Task {
	panic(errIntrinsic)
}

// Syscall identifies the opaque context parameter of a sleepable BPF
// syscall program. The compiler does not expose fields on this context; use it
// for programs that need a sleepable execution context and run through
// BPF_PROG_RUN.
type Syscall struct{ _ opaque[Syscall] }

// LIRCMode2 identifies one encoded Linux LIRC_MODE2 sample.
type LIRCMode2 struct{ _ opaque[LIRCMode2] }

// Sample returns the encoded sample, including the LIRC mode and value bits.
func (*LIRCMode2) Sample() uint32 {
	panic(errIntrinsic)
}

// CurrentCPU returns the logical CPU identifier executing the current BPF
// invocation via bpf_get_smp_processor_id. It panics when called as an
// ordinary Go function.
func CurrentCPU() uint32 {
	panic(errIntrinsic)
}

// CurrentTask returns a trusted reference to the current task via
// bpf_get_current_task_btf. It is only valid in task-aware hooks and panics
// when called as an ordinary Go function.
func CurrentTask() *Task {
	panic(errIntrinsic)
}

// AttachCookie returns the user-provided attach cookie for the current BPF
// link via bpf_get_attach_cookie. It panics when called as an ordinary Go
// function.
func AttachCookie() uint64 {
	panic(errIntrinsic)
}

// TracedFuncIP returns the instruction pointer of the traced kernel function
// via bpf_get_func_ip. It panics when called as an ordinary Go function.
func TracedFuncIP() uintptr {
	panic(errIntrinsic)
}

// TAITime returns the current kernel CLOCK_TAI timestamp as a duration since
// the TAI epoch via bpf_ktime_get_tai_ns. It panics when called as an ordinary
// Go function.
func TAITime() time.Duration {
	panic(errIntrinsic)
}

// ProbeReadKernel reads a fixed-layout integer or aggregate value from kernel
// memory address via bpf_probe_read_kernel. T must not contain pointers,
// strings, slices, or booleans. Requires a GPL-compatible license.
func ProbeReadKernel[T any](address uintptr) (T, error) {
	panic(errIntrinsic)
}

// ProbeReadUser reads a fixed-layout integer or aggregate value from user-space
// memory address via bpf_probe_read_user. T must not contain pointers, strings,
// slices, or booleans. Requires a GPL-compatible license.
func ProbeReadUser[T any](address uintptr) (T, error) {
	panic(errIntrinsic)
}

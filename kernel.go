// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"io"
	"iter"
	"syscall"
	"unsafe"

	"golang.org/x/sys/unix"
)

// opaque prevents accidental conversion from struct{} or between distinct
// opaque handle types and disables value comparison (==) at zero byte cost.
type opaque[T any] struct{ _ [0]func(T) }

// KernelType marks a struct as a partial projection of a kernel BTF type.
// Embed it as a blank field and set its btf tag to the kernel struct name.
// Every other field in the projection must have a btf tag naming its kernel
// field or field path.
type KernelType struct{ _ opaque[KernelType] }

// FieldExists reports whether fieldPath exists in the target kernel's BTF for
// the KernelType projection T. It panics when called as an ordinary Go function.
func FieldExists[T any](fieldPath string) bool {
	panic(errIntrinsic)
}

// TypeMatches reports whether the KernelType projection T structurally matches
// the target kernel's BTF type via BPF_CORE_TYPE_MATCHES. It panics when called
// as an ordinary Go function.
func TypeMatches[T any]() bool {
	panic(errIntrinsic)
}

// Task is an opaque handle to Linux struct task_struct. References returned by
// [CurrentTask], [TaskIter.Task], or [Task.Acquire] may be used in the current
// BPF invocation. To read arbitrary task_struct fields via CO-RE, define a
// local [KernelType] projection tagged with `btf:"task_struct"`.
type Task struct{ _ opaque[Task] }

// Comm returns the task's NUL-padded 16-byte command name.
// It panics when called as an ordinary Go method.
func (t *Task) Comm() ([16]byte, error) {
	panic(errIntrinsic)
}

// Registers returns a borrowed, read-only view of the task's saved registers.
// The receiver must be a trusted task reference. Registers requires a
// GPL-compatible BPF object, CO-RE, and the bpf_task_pt_regs kernel helper.
// It panics when called as an ordinary Go method.
func (t *Task) Registers() *unix.PtraceRegs {
	panic(errIntrinsic)
}

// Acquire obtains a reference that the current BPF invocation owns. The
// receiver must be a trusted borrowed task reference. A nil result needs no
// cleanup. A non-nil result must be released by this invocation.
// Acquire panics when called as an ordinary Go method.
func (t *Task) Acquire() *Task {
	panic(errIntrinsic)
}

var _ io.Closer = (*Task)(nil)

// Close releases a live non-nil reference returned by Acquire and returns nil.
// It panics when called as an ordinary Go method.
func (t *Task) Close() error {
	panic(errIntrinsic)
}

// ReadUser copies len(dst) bytes from address addr in the task's user-space
// memory into dst via bpf_copy_from_user_task. Requires a GPL-compatible
// sleepable BPF program. It panics when called as an ordinary Go method.
func (t *Task) ReadUser(dst []byte, addr uintptr) error {
	panic(errIntrinsic)
}

// UnderCgroup reports whether the task belongs to cgroup cg via
// bpf_task_under_cgroup. It panics when called as an ordinary Go method.
func (t *Task) UnderCgroup(cg *Cgroup) bool {
	panic(errIntrinsic)
}

// KernelVMA is an opaque handle to Linux struct vm_area_struct yielded by
// [Task.VMAs].
type KernelVMA struct{ _ opaque[KernelVMA] }

// Threads iterates over all threads belonging to task t via bpf_iter_task.
// It panics when called as an ordinary Go method.
func (t *Task) Threads() iter.Seq[*Task] {
	panic(errIntrinsic)
}

// Tasks iterates over all tasks in the system via bpf_iter_task.
// It panics when called as an ordinary Go function.
func Tasks() iter.Seq[*Task] {
	panic(errIntrinsic)
}

// VMAs iterates over the virtual memory areas of task t via bpf_iter_task_vma.
// It panics when called as an ordinary Go method.
func (t *Task) VMAs() iter.Seq[*KernelVMA] {
	panic(errIntrinsic)
}

// Schedule schedules fn to run in task t's context via bpf_task_work_schedule.
// It panics when called as an ordinary Go method.
func (t *Task) Schedule(fn func(*Task)) error {
	panic(errIntrinsic)
}

// Signal sends POSIX signal sig to the individual task t (PIDTYPE_PID) via
// bpf_send_signal_task. It panics when called as an ordinary Go method.
func (t *Task) Signal(sig syscall.Signal) error {
	panic(errIntrinsic)
}

// SignalGroup sends POSIX signal sig to the thread group of task t
// (PIDTYPE_TGID) via bpf_send_signal_task. It panics when called as an
// ordinary Go method.
func (t *Task) SignalGroup(sig syscall.Signal) error {
	panic(errIntrinsic)
}

// TaskFromVPID looks up a task by its virtual PID in the current PID namespace
// via bpf_task_from_vpid and returns an owned reference, or nil if not found.
// It panics when called as an ordinary Go function.
func TaskFromVPID(vpid int32) *Task {
	panic(errIntrinsic)
}

// KmemCache is an opaque handle to Linux struct kmem_cache yielded by
// [KmemCaches].
type KmemCache struct{ _ opaque[KmemCache] }

// KmemCaches iterates over kernel slab caches via bpf_iter_kmem_cache.
// It panics when called as an ordinary Go function.
func KmemCaches() iter.Seq[*KmemCache] {
	panic(errIntrinsic)
}

// DMABuf is an opaque handle to Linux struct dma_buf yielded by [DMABufs].
type DMABuf struct{ _ opaque[DMABuf] }

// DMABufs iterates over active DMA buffers via bpf_iter_dmabuf.
// It panics when called as an ordinary Go function.
func DMABufs() iter.Seq[*DMABuf] {
	panic(errIntrinsic)
}

// Cgroup is an opaque handle to Linux struct cgroup. References returned by
// [CgroupFromID] or [Cgroup.Acquire] must be released with [Cgroup.Close] when
// non-nil.
type Cgroup struct{ _ opaque[Cgroup] }

// Tasks iterates over all tasks in cgroup c via bpf_iter_css_task.
// It panics when called as an ordinary Go method.
func (c *Cgroup) Tasks() iter.Seq[*Task] {
	panic(errIntrinsic)
}

// Descendants iterates over all descendant cgroups of c via bpf_iter_css.
// It panics when called as an ordinary Go method.
func (c *Cgroup) Descendants() iter.Seq[*Cgroup] {
	panic(errIntrinsic)
}

// Bits iterates over the set bit indices of words via bpf_iter_bits.
// It panics when called as an ordinary Go function.
func Bits(words []uint64) iter.Seq[int] {
	panic(errIntrinsic)
}

// CgroupFromID looks up a cgroup by its 64-bit cgroup v2 ID via
// bpf_cgroup_from_id and returns an owned reference, or nil if not found.
// It panics when called as an ordinary Go method.
func CgroupFromID(id uint64) *Cgroup {
	panic(errIntrinsic)
}

// Acquire obtains an owned reference to c via bpf_cgroup_acquire.
// It panics when called as an ordinary Go method.
func (c *Cgroup) Acquire() *Cgroup {
	panic(errIntrinsic)
}

var _ io.Closer = (*Cgroup)(nil)

// Close releases a live non-nil cgroup reference via bpf_cgroup_release.
// It panics when called as an ordinary Go method.
func (c *Cgroup) Close() error {
	panic(errIntrinsic)
}

// CurrentCgroupID returns the 64-bit cgroup v2 ID of the current task via
// bpf_get_current_cgroup_id. It panics when called as an ordinary Go function.
func CurrentCgroupID() uint64 {
	panic(errIntrinsic)
}

// Socket is an opaque, non-allocatable kernel projection of Linux struct socket
// used as a typed hook argument (for example in LSM socket_bind).
type Socket struct{ _ opaque[Socket] }

// BinaryParameters is a borrowed projection of Linux struct linux_binprm.
// Its lifetime is limited to the current supported kernel invocation.
// It implements io.ReaderAt to read bytes from the executable file.
type BinaryParameters struct{ _ opaque[BinaryParameters] }

var _ io.ReaderAt = (*BinaryParameters)(nil)

// ReadAt reads bytes from the executable file at offset off into p.
func (b *BinaryParameters) ReadAt(p []byte, off int64) (int, error) {
	panic(errIntrinsic)
}

type kernelFile struct{}

type fileDynptr struct {
	opaque [2]uint64
}

//ruraq:kfunc bpf_dynptr_from_file
func fileDynptrFromFile(f *kernelFile, flags uint32, d *fileDynptr) int32 {
	panic(errIntrinsic)
}

//ruraq:kfunc bpf_dynptr_file_discard
func fileDynptrDiscard(d *fileDynptr) int32 {
	panic(errIntrinsic)
}

// Arena declares a BPF_MAP_TYPE_ARENA. MaxPages is a positive compile-time
// capacity in kernel pages. MaxPages cannot exceed 65536, which keeps the
// address range within 4 GiB for supported kernel page sizes. MapExtra is
// optional; when zero, the kernel selects the mapping address automatically,
// and when non-zero it selects a user mapping address aligned to 64 KiB within
// one 4 GiB address window. Arena storage is explicit shared BPF memory; it is
// not Go-managed memory.
//
// The compiler accepts fixed scalar, array, and struct fields and automatically
// computes the required number of 4 KiB pages for each Alloc[T] call, up to
// MaxPages. Allocate and release each allocation on every reachable path.
type Arena struct {
	MaxPages uint32
	MapExtra uint64
}

// Alloc allocates one fixed-layout value in the arena, automatically computing
// the required page count (1 or more 4 KiB pages) from T's size. It returns nil
// on allocation failure. The compiler verifies nullable use, pointer bounds,
// and exactly-once release.
func (Arena) Alloc[T any]() *T {
	panic(errIntrinsic)
}

// Free releases an allocation returned by Alloc. The compiler tracks its page
// count and rejects unproven aliases, double release, leaks, and use after
// release.
func (Arena) Free[T any](object *T) {
	panic(errIntrinsic)
}

// Reserve blocks a range of pages starting at addr in the arena address space
// via bpf_arena_reserve_pages so the arena allocator does not hand them out.
// Passing nil reserves pages from the arena base. It panics when called as an
// ordinary Go method.
func (Arena) Reserve(addr unsafe.Pointer, pages uint32) error {
	panic(errIntrinsic)
}

// CPUMap declares a BPF_MAP_TYPE_CPUMAP for XDP CPU redirection.
type CPUMap struct {
	MaxEntries uint32
}

// Redirect requests XDP redirection to the CPU entry at key via
// bpf_redirect_map, returning fallback (Aborted, Drop, Pass, or Tx) if missing.
func (CPUMap) Redirect(key uint32, fallback Verdict) Verdict {
	panic(errIntrinsic)
}

// XSKMap declares a BPF_MAP_TYPE_XSKMAP for XDP AF_XDP socket redirection.
type XSKMap struct {
	MaxEntries uint32
}

// Redirect requests XDP redirection to the AF_XDP socket at key via
// bpf_redirect_map, returning fallback (Aborted, Drop, Pass, or Tx) if missing.
func (XSKMap) Redirect(key uint32, fallback Verdict) Verdict {
	panic(errIntrinsic)
}

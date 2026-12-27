// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package entries

import (
	"syscall"

	"ruraq.dev"
)

//ruraq:section fentry/bpf_fentry_test2
func Enter(a int32) {}

//ruraq:section fexit/bpf_fentry_test2
func Exit(_ int32, _ uint64, res int32) { _ = res }

//ruraq:section fentry.s/bpf_fentry_test2
func SleepEnter() {}

//ruraq:section fmod_ret/bpf_fentry_test2
func ModRet(a int32, b uint64) error {
	if a != 0 {
		return syscall.EPERM
	}
	return nil
}

//ruraq:section lsm/mmap_addr
func Guard(addr uint64, prev int32) error {
	if prev != 0 {
		return syscall.Errno(-prev)
	}
	if addr < 4096 {
		return syscall.EPERM
	}
	return nil
}

//ruraq:section lsm_cgroup/mmap_addr
func CgroupGuard(addr uint64) int32 {
	if addr < 4096 {
		return int32(ruraq.Drop)
	}
	return int32(ruraq.Pass)
}

//ruraq:section tp_btf/sched_switch
func OnSwitch(preempt int32) { _ = preempt }

//ruraq:section tracepoint/syscalls/sys_enter_openat
func StaticTP(ctx *ruraq.Tracepoint) {}

//ruraq:section tracepoint
func DynamicTP(ctx *ruraq.Tracepoint) {}

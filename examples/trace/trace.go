// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"os"
	"time"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

const (
	openFlagWrOnly   = 0x1
	openFlagRdWr     = 0x2
	openFlagCreat    = 0x40
	inodeModeRegular = 0o100000
	inodeModeMask    = 0o170000
	inodeModeExec    = 0o111
)

type kernelPath struct {
	_         ruraq.KernelType `btf:"path"`
	InodeMode uint16           `btf:"dentry.d_inode.i_mode"`
	NameLen   uint32           `btf:"dentry.d_name.len"`
}

type kernelFile struct {
	_     ruraq.KernelType `btf:"file"`
	Flags uint32           `btf:"f_flags"`
}

// OpenStats aggregates portable CO-RE VFS open audit counters per PID.
type OpenStats struct {
	Syscalls       uint64
	Entered        uint64
	Granted        uint64
	Denied         uint64
	RegularFiles   uint64
	ExecFiles      uint64
	WriteAttempts  uint64
	TotalLatencyNs uint64
}

var (
	//ruraq:map bloom
	watchedPIDs = make(map[uint32]struct{}, 4096)
	//ruraq:map lru
	inFlightStart = make(map[uint32]time.Time, 4096)
	//ruraq:map percpu
	openStats = make(map[uint32]OpenStats, 1024)
)

func isWriteIntent(flags uint32) bool {
	return flags&(openFlagWrOnly|openFlagRdWr|openFlagCreat) != 0
}

func isRegularFile(mode uint16) bool {
	return (mode & inodeModeMask) == inodeModeRegular
}

func isExecutableFile(mode uint16) bool {
	return isRegularFile(mode) && (mode&inodeModeExec) != 0
}

//ruraq:section fentry/do_sys_openat2
func AuditOpenAt(_ *ruraq.Tracing) {
	pid := uint32(os.Getpid())
	if _, ok := watchedPIDs[pid]; !ok {
		return
	}
	st := openStats[pid]
	st.Syscalls++
	openStats[pid] = st
}

//ruraq:section fentry/vfs_open
func EnterOpen(path *kernelPath, file *kernelFile) {
	pid := uint32(os.Getpid())
	if _, ok := watchedPIDs[pid]; !ok {
		return
	}
	if path == nil || file == nil {
		return
	}

	var flags uint32
	if ruraq.FieldExists[kernelFile]("f_flags") {
		flags = file.Flags
	}

	st := openStats[pid]
	st.Entered++
	if isWriteIntent(flags) {
		st.WriteAttempts++
	}
	openStats[pid] = st
	inFlightStart[uint32(unix.Gettid())] = time.Now()
}

//ruraq:section fexit/vfs_open
func ExitOpen(path *kernelPath, _ *kernelFile, ret int32) {
	pid := uint32(os.Getpid())
	if _, ok := watchedPIDs[pid]; !ok {
		return
	}

	st := openStats[pid]
	if ret >= 0 {
		st.Granted++
		if path != nil {
			mode := path.InodeMode
			if isRegularFile(mode) {
				st.RegularFiles++
				if isExecutableFile(mode) {
					st.ExecFiles++
				}
			}
		}
	} else {
		st.Denied++
	}

	tid := uint32(unix.Gettid())
	if started, ok := inFlightStart[tid]; ok {
		delete(inFlightStart, tid)
		if elapsed := time.Since(started); elapsed > 0 {
			st.TotalLatencyNs += uint64(elapsed.Nanoseconds())
		}
	}
	openStats[pid] = st
}

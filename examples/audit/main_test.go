// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"errors"
	"io"
	"os"
	"syscall"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"
)

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"WalkTasks", "OnSysEnter", "OnSysExit"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"targetPID", "events", "inFlightStart", "inFlightNr", "pidStates"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestAudit(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		var st AuditState

		// Benign syscall keeps stageNone and no alert.
		st, alert := advanceAuditState(st, unix.SYS_GETPID, 1234)
		if st.Stage != stageNone || alert != alertNone || st.PrevSyscallNr != unix.SYS_GETPID {
			t.Fatalf("after getpid: state=%+v alert=%d", st, alert)
		}

		// Network socket creation transitions to stageNetworkSocket.
		st, alert = advanceAuditState(st, unix.SYS_SOCKET, 3)
		if st.Stage != stageNetworkSocket || alert != alertNone {
			t.Fatalf("after socket: state=%+v alert=%d", st, alert)
		}

		// Subsequent execve triggers suspicious reverse-shell sequence alert.
		st, alert = advanceAuditState(st, unix.SYS_EXECVE, 0)
		if st.Stage != stageExecOrDup || alert != alertSuspiciousSequence {
			t.Fatalf("after socket->execve: state=%+v alert=%d, want stage=%d alert=%d",
				st, alert, stageExecOrDup, alertSuspiciousSequence)
		}

		// Privilege denial (-EPERM / -EACCES) increments DeniedCount and alerts.
		st, alert = advanceAuditState(st, unix.SYS_OPENAT, -int64(syscall.EACCES))
		if st.DeniedCount != 1 || alert != alertPrivilegeDenied {
			t.Fatalf("after EACCES: state=%+v alert=%d, want DeniedCount=1 alert=%d",
				st, alert, alertPrivilegeDenied)
		}
		st, alert = advanceAuditState(st, unix.SYS_KILL, -int64(syscall.EPERM))
		if st.DeniedCount != 2 || alert != alertPrivilegeDenied {
			t.Fatalf("after EPERM: state=%+v alert=%d, want DeniedCount=2 alert=%d",
				st, alert, alertPrivilegeDenied)
		}
	})

	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	// 1. Trigger iter/task and confirm tasksSeen > 0 and task comm captured.
	iterLink, err := link.AttachIter(link.IterOptions{Program: objs.WalkTasks})
	if err != nil {
		t.Fatalf("AttachIter(WalkTasks): %v", err)
	}
	defer func() { _ = iterLink.Close() }()

	rd, err := iterLink.Open()
	if err != nil {
		t.Fatalf("iterLink.Open(): %v", err)
	}
	if _, err := io.Copy(io.Discard, rd); err != nil {
		_ = rd.Close()
		t.Fatalf("read task iterator: %v", err)
	}
	_ = rd.Close()

	var seen uint64
	if err := objs.TasksSeen.Get(&seen); err != nil {
		t.Fatalf("TasksSeen.Get(): %v", err)
	}
	if seen == 0 {
		t.Fatal("tasksSeen = 0 after draining iter/task, want > 0")
	}

	// 2. Capture correlated raw sys_enter/sys_exit events via BPF_MAP_TYPE_QUEUE.
	selfPID := uint32(os.Getpid())
	if err := objs.TargetPID.Put(uint32(0), selfPID); err != nil {
		t.Fatalf("TargetPID.Put(%d): %v", selfPID, err)
	}

	enterLink, err := link.AttachRawTracepoint(link.RawTracepointOptions{
		Name:    "sys_enter",
		Program: objs.OnSysEnter,
	})
	if err != nil {
		t.Fatalf("AttachRawTracepoint(sys_enter): %v", err)
	}
	defer func() { _ = enterLink.Close() }()

	exitLink, err := link.AttachRawTracepoint(link.RawTracepointOptions{
		Name:    "sys_exit",
		Program: objs.OnSysExit,
	})
	if err != nil {
		t.Fatalf("AttachRawTracepoint(sys_exit): %v", err)
	}
	defer func() { _ = exitLink.Close() }()

	gotPID, _, _ := syscall.RawSyscall(unix.SYS_GETPID, 0, 0, 0)
	if uint32(gotPID) != selfPID {
		t.Fatalf("SYS_GETPID = %d, want %d", gotPID, selfPID)
	}

	// Detach tracepoints before draining so LookupAndDelete's own bpf(2)
	// syscalls do not push new records into the queue faster than we pop.
	_ = enterLink.Close()
	_ = exitLink.Close()

	var sawGetpid bool
	for {
		var ev AuditEvent
		err := objs.Events.LookupAndDelete(nil, &ev)
		if errors.Is(err, ebpf.ErrKeyNotExist) {
			break
		}
		if err != nil {
			t.Fatalf("Events.LookupAndDelete(): %v", err)
		}
		if ev.PID == selfPID && ev.SyscallNr == unix.SYS_GETPID && ev.Result == int64(selfPID) && commString(ev.Comm) != "" {
			sawGetpid = true
		}
	}
	if !sawGetpid {
		t.Fatal("syscall audit queue did not capture correlated SYS_GETPID AuditEvent")
	}
}

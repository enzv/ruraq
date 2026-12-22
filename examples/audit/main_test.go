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
	for _, name := range []string{"targetPID", "events"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestKernel_Audit(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	// 1. Trigger iter/task and confirm tasksSeen > 0.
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

	// 2. Capture raw sys_enter/sys_exit for our own PID via BPF_MAP_TYPE_QUEUE.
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

	gotPID, _, _ := syscall.RawSyscall(syscall.SYS_GETPID, 0, 0, 0)
	if uint32(gotPID) != selfPID {
		t.Fatalf("SYS_GETPID = %d, want %d", gotPID, selfPID)
	}

	// Detach tracepoints before draining so LookupAndDelete's own bpf(2)
	// syscalls do not push new records into the queue faster than we pop.
	_ = enterLink.Close()
	_ = exitLink.Close()

	var sawEnter, sawExit bool
	for {
		var rec SyscallRecord
		err := objs.Events.LookupAndDelete(nil, &rec)
		if errors.Is(err, ebpf.ErrKeyNotExist) {
			break
		}
		if err != nil {
			t.Fatalf("Events.LookupAndDelete(): %v", err)
		}
		if rec.Kind == 1 && rec.Number == syscall.SYS_GETPID {
			sawEnter = true
		}
		if rec.Kind == 2 && rec.Result == int64(selfPID) {
			sawExit = true
		}
	}
	if !sawEnter || !sawExit {
		t.Fatalf("syscall audit queue incomplete: sawEnter=%v sawExit=%v", sawEnter, sawExit)
	}
}

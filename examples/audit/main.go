// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/signal"
	"syscall"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
)

func commString(raw [16]byte) string {
	if idx := bytes.IndexByte(raw[:], 0); idx >= 0 {
		return string(raw[:idx])
	}
	return string(raw[:])
}

func run(ctx context.Context, pid uint) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if err := objs.TargetPID.Put(uint32(0), uint32(pid)); err != nil {
		return fmt.Errorf("configure target PID %d: %w", pid, err)
	}

	iterLink, err := link.AttachIter(link.IterOptions{Program: objs.WalkTasks})
	if err != nil {
		return fmt.Errorf("attach iter/task: %w", err)
	}
	defer func() { _ = iterLink.Close() }()

	rd, err := iterLink.Open()
	if err != nil {
		return fmt.Errorf("open task iterator: %w", err)
	}
	_, _ = io.Copy(io.Discard, rd)
	_ = rd.Close()

	var seen uint64
	_ = objs.TasksSeen.Get(&seen)
	fmt.Printf("task iterator visited %d tasks\n", seen)

	enterLink, err := link.AttachRawTracepoint(link.RawTracepointOptions{
		Name:    "sys_enter",
		Program: objs.OnSysEnter,
	})
	if err != nil {
		return fmt.Errorf("attach raw_tp/sys_enter: %w", err)
	}
	defer func() { _ = enterLink.Close() }()

	exitLink, err := link.AttachRawTracepoint(link.RawTracepointOptions{
		Name:    "sys_exit",
		Program: objs.OnSysExit,
	})
	if err != nil {
		return fmt.Errorf("attach raw_tp/sys_exit: %w", err)
	}
	defer func() { _ = exitLink.Close() }()

	ticker := time.NewTicker(100 * time.Millisecond)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return nil
		case <-ticker.C:
			for {
				var ev AuditEvent
				err := objs.Events.LookupAndDelete(nil, &ev)
				if errors.Is(err, ebpf.ErrKeyNotExist) {
					break
				}
				if err != nil {
					return fmt.Errorf("dequeue event: %w", err)
				}
				fmt.Printf("pid=%d comm=%q nr=%d prev=%d res=%d dur_ns=%d alert=%d\n",
					ev.PID, commString(ev.Comm), ev.SyscallNr, ev.PrevSyscallNr, ev.Result, ev.DurationNs, ev.AlertKind)
			}
		}
	}
}

func main() {
	pid := flag.Uint("pid", uint(os.Getpid()), "PID to audit via raw syscall tracepoints")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *pid)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "audit: %v\n", err)
		os.Exit(1)
	}
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"os/signal"
	"syscall"

	"github.com/cilium/ebpf/link"
	"github.com/cilium/ebpf/ringbuf"
)

func run(ctx context.Context) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	tpLink, err := link.AttachRawTracepoint(link.RawTracepointOptions{
		Name:    "sys_enter",
		Program: objs.MarkTask,
	})
	if err != nil {
		return fmt.Errorf("attach raw_tp/sys_enter: %w", err)
	}
	defer func() { _ = tpLink.Close() }()

	lsmLink, err := link.AttachLSM(link.LSMOptions{
		Program: objs.GuardMmap,
	})
	if err != nil {
		return fmt.Errorf("attach lsm/mmap_addr: %w", err)
	}
	defer func() { _ = lsmLink.Close() }()

	rd, err := ringbuf.NewReader(objs.Denies)
	if err != nil {
		return fmt.Errorf("open denies ring buffer: %w", err)
	}
	defer func() { _ = rd.Close() }()

	go func() {
		<-ctx.Done()
		_ = rd.Close()
	}()

	for {
		rec, err := rd.Read()
		if err != nil {
			if errors.Is(err, ringbuf.ErrClosed) || ctx.Err() != nil {
				return nil
			}
			return fmt.Errorf("read ring buffer: %w", err)
		}
		var ev DenyEvent
		if err := binary.Read(bytes.NewReader(rec.RawSample), binary.LittleEndian, &ev); err != nil {
			continue
		}
		fmt.Printf("denied mmap_addr pid=%d addr=%#x\n", ev.PID, ev.Address)
	}
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "enforce: %v\n", err)
		os.Exit(1)
	}
}

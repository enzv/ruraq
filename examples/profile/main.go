// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"flag"
	"fmt"
	"io"
	"os"
	"os/signal"
	"runtime"
	"syscall"
	"time"

	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"
)

func attachPerfCPUs(progFD int, freq uint64) ([]int, error) {
	numCPU := runtime.NumCPU()
	fds := make([]int, 0, numCPU)
	for cpu := range numCPU {
		attr := unix.PerfEventAttr{
			Type:   unix.PERF_TYPE_SOFTWARE,
			Config: unix.PERF_COUNT_SW_CPU_CLOCK,
			Sample: freq,
			Bits:   unix.PerfBitFreq,
		}
		fd, err := unix.PerfEventOpen(&attr, -1, cpu, -1, unix.PERF_FLAG_FD_CLOEXEC)
		if err != nil {
			for _, openFD := range fds {
				_ = unix.Close(openFD)
			}
			return nil, fmt.Errorf("perf_event_open(cpu=%d): %w", cpu, err)
		}
		if err := unix.IoctlSetInt(fd, unix.PERF_EVENT_IOC_SET_BPF, progFD); err != nil {
			_ = unix.Close(fd)
			for _, openFD := range fds {
				_ = unix.Close(openFD)
			}
			return nil, fmt.Errorf("PERF_EVENT_IOC_SET_BPF(cpu=%d): %w", cpu, err)
		}
		if err := unix.IoctlSetInt(fd, unix.PERF_EVENT_IOC_ENABLE, 0); err != nil {
			_ = unix.Close(fd)
			for _, openFD := range fds {
				_ = unix.Close(openFD)
			}
			return nil, fmt.Errorf("PERF_EVENT_IOC_ENABLE(cpu=%d): %w", cpu, err)
		}
		fds = append(fds, fd)
	}
	return fds, nil
}

func run(ctx context.Context, interval time.Duration, freq, rate uint64) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if err := objs.SampleRate.Put(uint32(0), rate); err != nil {
		return fmt.Errorf("set sample rate: %w", err)
	}

	perfFDs, err := attachPerfCPUs(objs.SampleCPU.FD(), freq)
	if err != nil {
		return err
	}
	defer func() {
		for i := len(perfFDs) - 1; i >= 0; i-- {
			_ = unix.Close(perfFDs[i])
		}
	}()

	tpLink, err := link.Tracepoint("sched", "sched_switch", objs.CaptureSwitch, nil)
	if err != nil {
		return fmt.Errorf("attach tracepoint/sched/sched_switch: %w", err)
	}
	defer func() { _ = tpLink.Close() }()

	iterLink, err := link.AttachIter(link.IterOptions{
		Program: objs.WalkTasks,
	})
	if err != nil {
		return fmt.Errorf("attach iter/task: %w", err)
	}
	defer func() { _ = iterLink.Close() }()

	ticker := time.NewTicker(interval)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return nil
		case <-ticker.C:
			rd, err := iterLink.Open()
			if err == nil {
				_, _ = io.Copy(io.Discard, rd)
				_ = rd.Close()
			}
			var (
				key   ProfileKey
				vals  []uint64
				onCnt int
			)
			onIter := objs.OnCPU.Iterate()
			for onIter.Next(&key, &vals) {
				onCnt++
			}
			var (
				pid    uint32
				offCnt int
			)
			offIter := objs.OffCPUNanos.Iterate()
			for offIter.Next(&pid, &vals) {
				offCnt++
			}
			var (
				comm    [16]byte
				commVal uint64
				commCnt int
			)
			commIter := objs.TaskComms.Iterate()
			for commIter.Next(&comm, &commVal) {
				commCnt++
			}
			fmt.Printf("on_cpu_keys=%d off_cpu_pids=%d task_comms=%d\n", onCnt, offCnt, commCnt)
		}
	}
}

func main() {
	interval := flag.Duration("interval", time.Second, "summary reporting interval")
	freq := flag.Uint64("freq", 99, "perf-event CPU sampling frequency in Hz")
	rate := flag.Uint64("sample-rate", 1, "probabilistic 1-in-N sampling rate (0 or 1 records every event)")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *interval, *freq, *rate)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "profile: %v\n", err)
		os.Exit(1)
	}
}

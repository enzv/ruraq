// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"io"
	"os"
	"runtime"
	"testing"
	"time"

	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"
)

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"SampleCPU", "CaptureSwitch", "WalkTasks"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"sampleRate", "stacks", "onCPU", "sleepStart", "offCPUNanos", "taskComms"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestNative_Profile(t *testing.T) {
	a := []uintptr{0xffffffff81001000, 0xffffffff81002000, 0xffffffff81003000}
	b := []uintptr{0xffffffff81001000, 0xffffffff81002000, 0xffffffff81004000}

	idA1 := foldStack(a, len(a))
	idA2 := foldStack(a, len(a))
	if idA1 == 0 || idA1 != idA2 {
		t.Fatalf("foldStack not deterministic: %#x vs %#x", idA1, idA2)
	}
	if idB := foldStack(b, len(b)); idB == idA1 {
		t.Fatalf("distinct stacks collided: %#x", idB)
	}
	if idShort := foldStack(a, 2); idShort == idA1 {
		t.Fatalf("depth truncation collided: %#x", idShort)
	}
}

func TestNative_SampleRate(t *testing.T) {
	const trials = 4000

	for _, rate := range []uint{0, 1} {
		for i := range 100 {
			if !shouldSample(rate) {
				t.Fatalf("shouldSample(%d) returned false on call %d; want always true", rate, i)
			}
		}
	}

	var hits10 int
	for range trials {
		if shouldSample(10) {
			hits10++
		}
	}
	if hits10 == 0 || hits10 >= trials {
		t.Fatalf("shouldSample(10) hits = %d out of %d; want strictly between 0 and %d", hits10, trials, trials)
	}
	if hits10 < 200 || hits10 > 700 {
		t.Fatalf("shouldSample(10) hits = %d out of %d; outside bounded expectation [200, 700]", hits10, trials)
	}

	var hits100 int
	for range trials {
		if shouldSample(100) {
			hits100++
		}
	}
	if hits100 == 0 || hits100 >= hits10 {
		t.Fatalf("shouldSample(100) hits = %d out of %d; want strictly between 0 and hits10 (%d)", hits100, trials, hits10)
	}
}

func TestKernel_Profile(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	if err := objs.SampleRate.Put(uint32(0), uint64(1)); err != nil {
		t.Fatalf("SampleRate.Put(1): %v", err)
	}

	perfFDs, perfErr := attachPerfCPUs(objs.SampleCPU.FD(), 500)
	if perfErr == nil {
		defer func() {
			for i := len(perfFDs) - 1; i >= 0; i-- {
				_ = unix.Close(perfFDs[i])
			}
		}()
	}

	tpLink, err := link.Tracepoint("sched", "sched_switch", objs.CaptureSwitch, nil)
	if err != nil {
		t.Fatalf("Tracepoint(sched_switch): %v", err)
	}
	defer func() { _ = tpLink.Close() }()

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

	// Generate brief CPU burn + sleep switches for on-CPU and off-CPU capture.
	deadline := time.Now().Add(80 * time.Millisecond)
	var sink uint64
	for time.Now().Before(deadline) {
		for i := range uint64(10000) {
			sink += i * 3
		}
		runtime.Gosched()
		time.Sleep(5 * time.Millisecond)
	}
	_ = sink

	var totalPer uint64
	if perfErr == nil {
		var (
			key       ProfileKey
			vals      []uint64
			foundStks bool
		)
		iter := objs.OnCPU.Iterate()
		for iter.Next(&key, &vals) {
			var sum uint64
			for _, v := range vals {
				sum += v
			}
			if sum > 0 {
				totalPer += sum
				var frames [maxStackDepth]uint64
				if err := objs.Stacks.Lookup(key.StackID, &frames); err == nil && frames[0] != 0 {
					foundStks = true
				}
			}
		}
		if err := iter.Err(); err != nil {
			t.Fatalf("OnCPU.Iterate(): %v", err)
		}
		if totalPer == 0 {
			t.Fatal("no on-CPU perf sample periods captured")
		}
		if !foundStks {
			t.Fatal("no non-zero captured stacks stored in stacks map")
		}
	}

	var (
		pid      uint32
		offVals  []uint64
		totalOff uint64
	)
	offIter := objs.OffCPUNanos.Iterate()
	for offIter.Next(&pid, &offVals) {
		for _, v := range offVals {
			totalOff += v
		}
	}
	if err := offIter.Err(); err != nil {
		t.Fatalf("OffCPUNanos.Iterate(): %v", err)
	}
	if totalOff == 0 {
		t.Fatal("no off-CPU sleep duration captured")
	}

	var (
		comm      [16]byte
		count     uint64
		foundComm bool
	)
	commIter := objs.TaskComms.Iterate()
	for commIter.Next(&comm, &count) {
		if count > 0 && len(bytes.TrimRight(comm[:], "\x00")) > 0 {
			foundComm = true
			break
		}
	}
	if err := commIter.Err(); err != nil {
		t.Fatalf("TaskComms.Iterate(): %v", err)
	}
	if !foundComm {
		t.Fatal("no task command names captured by WalkTasks")
	}

	// Exercise probabilistic sampling (rate > 1) in the kernel datapath.
	const sampledRate uint64 = 4
	if err := objs.SampleRate.Put(uint32(0), sampledRate); err != nil {
		t.Fatalf("SampleRate.Put(%d): %v", sampledRate, err)
	}
	var gotRate uint64
	if err := objs.SampleRate.Lookup(uint32(0), &gotRate); err != nil {
		t.Fatalf("SampleRate.Lookup(): %v", err)
	}
	if gotRate != sampledRate {
		t.Fatalf("SampleRate = %d; want %d", gotRate, sampledRate)
	}

	deadline = time.Now().Add(60 * time.Millisecond)
	for time.Now().Before(deadline) {
		for i := range uint64(10000) {
			sink += i * 3
		}
		runtime.Gosched()
		time.Sleep(2 * time.Millisecond)
	}
	_ = sink

	if perfErr == nil {
		var (
			key           ProfileKey
			vals          []uint64
			totalPerAfter uint64
		)
		iterAfter := objs.OnCPU.Iterate()
		for iterAfter.Next(&key, &vals) {
			for _, v := range vals {
				totalPerAfter += v
			}
		}
		if err := iterAfter.Err(); err != nil {
			t.Fatalf("OnCPU.Iterate() after rate=%d: %v", sampledRate, err)
		}
		if totalPerAfter < totalPer {
			t.Fatalf("on-CPU total regressed after rate=%d: %d < %d", sampledRate, totalPerAfter, totalPer)
		}
	}

	var totalOffAfter uint64
	offIterAfter := objs.OffCPUNanos.Iterate()
	for offIterAfter.Next(&pid, &offVals) {
		for _, v := range offVals {
			totalOffAfter += v
		}
	}
	if err := offIterAfter.Err(); err != nil {
		t.Fatalf("OffCPUNanos.Iterate() after rate=%d: %v", sampledRate, err)
	}
	if totalOffAfter < totalOff {
		t.Fatalf("off-CPU total regressed after rate=%d: %d < %d", sampledRate, totalOffAfter, totalOff)
	}
}

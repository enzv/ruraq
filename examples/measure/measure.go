// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"math/bits"
	"sync/atomic"
	"time"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

const (
	hdrSubBits = 3
	numBuckets = 256
)

var (
	//ruraq:map lru
	inFlightStart = make(map[uint32]time.Time, 4096)
	//ruraq:map lru
	inFlightPC = make(map[uint32]uint64, 4096)
	//ruraq:map percpu
	latencyBuckets [numBuckets]uint64
	successCount   atomic.Uint64
	errorCount     atomic.Uint64
	maxLatencyNs   atomic.Uint64
	slowestPC      atomic.Uint64
)

// hdrBucket maps a nanosecond duration into an HDR Linear-Log2 bucket with
// 3 linear sub-bucket bits (12.5% precision across ns, us, ms, and s scales).
func hdrBucket(ns uint64) uint32 {
	if ns < 16 {
		return uint32(ns)
	}
	exp := uint32(bits.Len64(ns) - 1)
	sub := uint32((ns >> (exp - hdrSubBits)) & 0x7)
	bucket := ((exp - 2) << hdrSubBits) + sub
	if bucket >= numBuckets {
		return numBuckets - 1
	}
	return bucket
}

//ruraq:section uprobe/target_fn
func EnterCall(p *ruraq.Probe) {
	tid := uint32(unix.Gettid())
	inFlightStart[tid] = time.Now()
	inFlightPC[tid] = p.Registers().PC()
}

//ruraq:section uretprobe/target_fn
func ExitCall(rp *ruraq.RetProbe) {
	tid := uint32(unix.Gettid())
	started, ok := inFlightStart[tid]
	if !ok {
		return
	}
	delete(inFlightStart, tid)
	callerPC := inFlightPC[tid]
	delete(inFlightPC, tid)

	elapsed := time.Since(started)
	if elapsed < 0 {
		return
	}
	ns := uint64(elapsed.Nanoseconds())
	latencyBuckets[hdrBucket(ns)]++

	if int64(rp.ReturnValue()) >= 0 {
		successCount.Add(1)
	} else {
		errorCount.Add(1)
	}

	for range 4 {
		cur := maxLatencyNs.Load()
		if ns <= cur {
			break
		}
		if maxLatencyNs.CompareAndSwap(cur, ns) {
			slowestPC.Store(callerPC)
			break
		}
	}
}

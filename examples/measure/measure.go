// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"math/bits"
	"time"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

const numBuckets = 32

var (
	//ruraq:map lru
	inFlight = make(map[uint32]time.Time, 4096)
	//ruraq:map percpu
	latencyBuckets [numBuckets]uint64
)

//ruraq:section uprobe/target_fn
func EnterCall(_ *ruraq.Probe) {
	inFlight[uint32(unix.Gettid())] = time.Now()
}

//ruraq:section uretprobe/target_fn
func ExitCall(_ *ruraq.RetProbe) {
	tid := uint32(unix.Gettid())
	started, ok := inFlight[tid]
	if !ok {
		return
	}
	delete(inFlight, tid)

	elapsed := time.Since(started)
	if elapsed < 0 {
		return
	}
	bucket := uint32(bits.Len64(uint64(elapsed)))
	if bucket >= numBuckets {
		bucket = numBuckets - 1
	}
	latencyBuckets[bucket]++
}

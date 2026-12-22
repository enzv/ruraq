// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"math/bits"
	"time"

	"ruraq.dev"
)

const numBuckets = 32

var (
	inFlight       = make(ruraq.LRUHashMap[uint32, time.Time], 4096)
	latencyBuckets = make(ruraq.PerCPUArray[uint64], numBuckets)
)

//ruraq:section uprobe/target_fn
func EnterCall(ctx *ruraq.Probe) {
	inFlight[ctx.TID()] = time.Now()
}

//ruraq:section uretprobe/target_fn
func ExitCall(ctx *ruraq.RetProbe) {
	tid := ctx.TID()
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
	if count := latencyBuckets.Lookup(bucket); count != nil {
		latencyBuckets.Update(bucket, *count+1)
	}
}

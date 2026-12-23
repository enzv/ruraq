// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Measuring user-space function latency with uprobes
//
// Measuring latency of a user-space function without modifying or
// recompiling the target binary requires correlating entry and return
// events per thread. This guide pairs [ruraq.Probe] (uprobe) and
// [ruraq.RetProbe] (uretprobe) with a //ruraq:map lru map, a
// //ruraq:map percpu array, and [time.Now] to build a lock-free log2
// latency histogram in pure Go.
//
// # Bounded in-flight state and log2 buckets
//
// An LRU hash map stores entry timestamps keyed by thread ID so threads
// that exit before returning never leak map slots. A per-CPU array holds
// 32 log2 nanosecond buckets without cross-CPU lock contention.
//
// snippet measure.go:inFlight
// snippet measure.go:latencyBuckets
//
// # Correlating entry and return by thread ID
//
// EnterCall records time.Now() keyed by unix.Gettid(). ExitCall removes the
// timestamp, computes elapsed nanoseconds via time.Since, and increments
// the matching log2 bucket using math/bits.Len64.
//
// snippet measure.go:EnterCall
// snippet measure.go:ExitCall
//
// # Attaching uprobes and reading the histogram
//
// User space opens the target ELF binary with link.OpenExecutable,
// attaches both uprobe and uretprobe to the requested symbol, and prints
// the aggregated per-CPU histogram on shutdown.
//
// snippet main.go:run
package main

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// HDR Linear-Log2 latency histogram and return-status split with uprobes
//
// Measuring user-space function latency and error rates without recompiling
// the target binary requires correlating entry and return events per thread.
// This example pairs [ruraq.Probe] (uprobe) and [ruraq.RetProbe] (uretprobe)
// with a //ruraq:map lru table, a //ruraq:map percpu HDR Linear-Log2
// histogram, and lock-free atomic max-latency tracking.
//
// # Bounded in-flight state and HDR buckets
//
// An LRU hash map stores entry timestamps and caller instruction pointers
// keyed by thread ID so exited threads never leak slots. A per-CPU array
// holds 256 HDR Linear-Log2 buckets with 3 linear sub-bucket bits.
//
// snippet measure.go:inFlightStart
// snippet measure.go:inFlightPC
// snippet measure.go:latencyBuckets
//
// # Correlating entry registers and return values
//
// EnterCall captures the entry timestamp and caller PC via p.Registers().PC().
// ExitCall computes elapsed nanoseconds, updates the HDR bucket via hdrBucket,
// splits success versus error counts using rp.ReturnValue(), and records the
// slowest caller PC with atomic CompareAndSwap.
//
// snippet measure.go:hdrBucket
// snippet measure.go:EnterCall
// snippet measure.go:ExitCall
//
// # Attaching uprobes and reading the histogram
//
// User space opens the target ELF binary with link.OpenExecutable,
// attaches both uprobe and uretprobe to the requested symbol, and prints
// the aggregated HDR histogram and return-status summary on shutdown.
//
// snippet main.go:run
package main

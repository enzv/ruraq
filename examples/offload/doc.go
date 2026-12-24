// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Adaptive XDP DDoS quarantine with workqueue EWMA and timer leases
//
// An XDP program runs before the kernel allocates a socket buffer. Running
// EWMA rate tracking and lease housekeeping on every frame wastes fast-path
// cycles. Pairing a buffered channel with a goroutine (bpf_wq) and a
// one-shot [time.AfterFunc] timer (bpf_timer) keeps packet drops in O(1)
// while offloading burst analysis and automatic lease expiration.
//
// # Fast-path quarantine table and burst channel
//
// bursts buffers per-/24 burst samples between XDP and the workqueue,
// quarantine stores active /24 drop entries, and stats publishes
// consolidated drop, quarantine, and lease-release counters.
//
// snippet offload.go:BurstSample
// snippet offload.go:QuarantineStats
// snippet offload.go:bursts
// snippet offload.go:quarantine
//
// # Enforcing drops and triggering burst evaluation in XDP
//
// Mitigate masks each IPv4 source address to its /24 prefix, immediately
// returns ruraq.Drop for quarantined subnets, and sends a BurstSample when
// a prefix exceeds burstWatermark. CompareAndSwap ensures at most one
// evaluateBursts workqueue job is scheduled at a time.
//
// snippet offload.go:Mitigate
//
// # Workqueue EWMA scoring and automatic timer-based lease release
//
// evaluateBursts drains queued burst samples in sleepable workqueue context,
// updates an integer EWMA per /24, promotes confirmed abusers into
// quarantine with a slog.Warn alert, and arms time.AfterFunc to lift
// expired leases automatically.
//
// snippet offload.go:evaluateBursts
// snippet offload.go:releaseExpiredLeases
//
// # Userspace lifecycle
//
// The loader attaches Mitigate to the chosen interface with
// link.AttachXDP, streams slog warnings, and prints consolidated stats
// until SIGINT or SIGTERM.
//
// snippet main.go:run
package main

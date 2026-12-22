// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Offloading burst work from XDP with goroutines, timers, and channels
//
// An XDP program runs before the kernel allocates a socket buffer. Doing
// heavy bookkeeping inside the packet path wastes cycles on every frame.
// In Go, the natural boundary between a fast producer and deferred work
// is a buffered [ruraq.Channel] paired with a goroutine (bpf_wq) and a
// one-shot [time.AfterFunc] timer (bpf_timer).
//
// # Buffering alerts without blocking
//
// Declare a fixed-capacity [ruraq.Channel] and package-level atomic
// counters. The compiler lowers the channel to a lock-protected kernel
// ring queue and the atomics to BPF_ATOMIC instructions.
//
// snippet offload.go:alerts
// snippet offload.go:stats
//
// # Dispatching from the packet path
//
// The XDP entry point parses the UDP destination port, pushes an Alert
// using a non-blocking select, and launches drainAlerts on a kernel
// workqueue with the go statement. When CompareAndSwap flips the cooling
// flag, time.AfterFunc arms a one-shot bpf_timer to reset the window.
// When the queue saturates, slog.Warn emits a structured warning to
// user space.
//
// snippet offload.go:Inspect
//
// # Draining work in a kernel workqueue
//
// The workqueue callback runs outside softirq context. It drains queued
// alerts with select and updates the consolidated summary slot without
// delaying packet delivery.
//
// snippet offload.go:drainAlerts
//
// # Userspace lifecycle
//
// The loader attaches Inspect to the chosen interface with
// link.AttachXDP and prints consolidated stats until SIGINT or SIGTERM.
//
// snippet main.go:run
package main

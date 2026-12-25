// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Nanosecond token-bucket and circuit-breaker steering with Netfilter, SkLookup, spin locks, and lock-free atomics
//
// Choosing between a spin lock and lock-free atomics in eBPF comes down to
// data granularity: updating a multi-field token bucket and circuit breaker
// inside a shared BPF map value requires mutual exclusion so concurrent CPUs
// never observe torn token, streak, or cooldown invariants, whereas a
// single-word status bitmask shared across hooks can transition lock-free
// with native BPF atomic instructions. This example combines
// [ruraq.Netfilter] (Linux 6.4+) with variable-offset
// [ruraq.Netfilter.ReadAt], [ruraq.SocketLookup], a [sync.Mutex] compiled to
// bpf_spin_lock inside a native map[K]*V hash map, and a package-level
// [sync/atomic.Uint32] bitmask updated via CompareAndSwap (BPF_CMPXCHG) and And
// (BPF_FETCH|BPF_AND).
//
// # Spin-lock protected token bucket vs. lock-free atomic flags
//
// Embedding sync.Mutex inside portLimiter compiles to a kernel
// bpf_spin_lock so refill, token consumption, drop-streak tracking, and
// cooldown updates commit transactionally inside portTable. Use sync.Mutex
// when multiple fields must remain mutually consistent and keep the critical
// section free of map or helper calls.
//
// In contrast, steerFlags is a single-word [sync/atomic.Uint32] in .bss
// tracking coarse breaker and hook status bits outside the spin lock. Use sync/atomic
// for independent single-word flags or counters where lock-free
// CompareAndSwap and bitwise And avoid lock contention across CPUs.
//
// snippet steer.go:portLimiter
// snippet steer.go:portTable
// snippet steer.go:steerFlags
//
// # Lock-free bitmask transitions with CompareAndSwap and And
//
// When a port trips its circuit breaker, markBreakerOpen runs a bounded
// CompareAndSwap loop (BPF_CMPXCHG) to set flagBreakerOpen, flagAlertArmed,
// and the triggering hook bit without losing concurrent updates from other
// CPUs, returning true only to the caller that claimed the 0-to-1 breaker
// transition. Once the cooldown expires, clearBreakerOpen clears the active
// breaker and hook bits in a single BPF_FETCH|BPF_AND instruction via
// steerFlags.And while preserving flagAlertArmed for user-space inspection.
//
// snippet steer.go:markBreakerOpen
// snippet steer.go:clearBreakerOpen
//
// # Enforcing quotas across Netfilter and SkLookup
//
// FilterNetfilter reads the 20-byte IPv4 header via ReadAt, computes the
// variable IHL to skip IP options, reads L4 ports with a second ReadAt,
// and delegates to allowPort. evalPort executes the multi-field token
// bucket and circuit breaker under st.mu.Lock() with defer st.mu.Unlock(),
// and allowPort then applies any lock-free steerFlags transition outside
// the lock. LookupSocket applies the same quota during socket lookup.
//
// snippet steer.go:allowPort
// snippet steer.go:FilterNetfilter
// snippet steer.go:LookupSocket
//
// # Attaching Netfilter and SkLookup in a network namespace
//
// User space configures a per-port rate limit in portTable, attaches
// FilterNetfilter via link.AttachNetfilter and LookupSocket via
// link.AttachNetNs, and exits cleanly on SIGINT or SIGTERM.
//
// snippet main.go:run
package main

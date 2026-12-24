// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Nanosecond token-bucket and circuit-breaker steering with Netfilter, SkLookup, and spin locks
//
// Updating a multi-field token bucket and circuit breaker inside a shared
// BPF map value requires mutual exclusion so concurrent CPUs never observe
// torn token or cooldown state. This guide combines [ruraq.Netfilter]
// (Linux 6.4+) with variable-offset [ruraq.Netfilter.ReadAt],
// [ruraq.SocketLookup], and a standard [sync.Mutex] compiled directly to
// bpf_spin_lock inside a native map[K]*V hash map.
//
// # Spin-lock protected token bucket and circuit breaker
//
// Embedding sync.Mutex inside portLimiter compiles to a kernel
// bpf_spin_lock, allowing atomic refill, consumption, drop-streak
// tracking, and cooldown updates inside portTable.
//
// snippet steer.go:portLimiter
// snippet steer.go:portTable
//
// # Enforcing quotas across Netfilter and SkLookup
//
// FilterNetfilter reads the 20-byte IPv4 header via ReadAt, computes the
// variable IHL to skip IP options, reads L4 ports with a second ReadAt,
// and executes the token bucket and circuit breaker under st.mu.Lock()
// with defer st.mu.Unlock(). LookupSocket applies the same quota during
// socket lookup.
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

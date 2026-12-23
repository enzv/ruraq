// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Steering packets and sockets with Netfilter, SkLookup, and spin locks
//
// Updating multiple related counters inside a shared BPF map value
// requires mutual exclusion so user space never observes torn state.
// This guide combines [ruraq.Netfilter] (Linux 6.4+) and
// [ruraq.SocketLookup] with a standard [sync.Mutex] compiled directly
// to bpf_spin_lock inside a native map[K]*V hash map.
//
// # Spin-lock protected map state
//
// Embedding sync.Mutex as the first field of portStats compiles to a
// kernel bpf_spin_lock, allowing atomic multi-field updates inside
// portTable.
//
// snippet steer.go:portStats
// snippet steer.go:portTable
//
// # Filtering in Netfilter and dispatching in SkLookup
//
// FilterNetfilter inspects IPv4 TCP/UDP destination ports at the
// Netfilter hook, while LookupSocket enforces the same per-port policy
// during socket lookup, both synchronizing through st.mu with
// defer st.mu.Unlock().
//
// snippet steer.go:FilterNetfilter
// snippet steer.go:LookupSocket
//
// # Attaching Netfilter and SkLookup in a network namespace
//
// User space loads both programs, attaches FilterNetfilter via
// link.AttachNetfilter and LookupSocket via link.AttachNetNs, and exits
// cleanly on SIGINT or SIGTERM.
//
// snippet main.go:run
package main

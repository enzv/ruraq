// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Transparent L4 service rewriting with cgroup/connect4 and map-in-map swaps
//
// Rewriting a destination address during connect(2) lets applications dial
// a stable virtual IP while the kernel connects directly to a live backend.
// Storing backend routes inside a [1]map[uint16]Backend (array of maps)
// lets userspace prepare a new routing table and swap the active slot
// atomically.
//
// # Declaring a map-in-map routing table
//
// The outer array holds a single active slot pointing to an inner
// hash map keyed by service port. Userspace builds a fresh inner map
// and replaces slot 0 in one syscall.
//
// snippet rewrite.go:Backend
// snippet rewrite.go:routes
// snippet rewrite.go:lastLocalPort
//
// # Rewriting connect(2) destinations
//
// Connect4 inspects the requested IPv4 address and port. When the active
// inner table contains a matching Backend, SetAddrPort replaces the socket
// target before the TCP handshake starts.
//
// snippet rewrite.go:Connect4
//
// # Observing established sockets
//
// TrackEstablished attaches to sockops on the same cgroup and records the
// local port whenever an active TCP connection reaches ESTABLISHED.
//
// snippet rewrite.go:TrackEstablished
//
// # Atomic blue/green swap from userspace
//
// The loader creates an inner HashMap, populates its entries, writes its
// file descriptor into slot 0 of Routes, and attaches both cgroup programs.
//
// snippet main.go:run
package main

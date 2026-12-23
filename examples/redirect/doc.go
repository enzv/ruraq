// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Redirecting sockets across TC, SockOps, and SocketMessage
//
// Coordinating multiple eBPF program types in one Go package lets
// packet filtering, socket tracking, and socket-level redirection share
// typed maps and structured logs without C glue. This guide combines
// [ruraq.TC], [ruraq.SockOps], [ruraq.SocketMessage], a native SockMap
// ([1024]net.Conn), and [log/slog].
//
// # Shared kernel state
//
// Package-level maps are shared across every program compiled from the
// package.
//
// snippet redirect.go:localSockets
// snippet redirect.go:policyPorts
//
// # Enforcing ingress port policy in TC
//
// FilterIngress inspects IPv4 TCP and UDP destination ports using
// slices.Contains and drops traffic whose destination port is marked in
// policyPorts.
//
// snippet redirect.go:FilterIngress
//
// # Observing connections and redirecting messages
//
// TrackSocket logs passive TCP connections through Go's standard slog
// package, while RedirectMessage forwards socket messages through the
// shared SockMap.
//
// snippet redirect.go:TrackSocket
// snippet redirect.go:RedirectMessage
//
// # Loading and attaching from user space
//
// User space loads all three programs from one generated BPFObjects
// struct, attaches each to its hook, and drains kernel slog events.
//
// snippet main.go:run
package main

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Service-mesh L4 socket bypass across TCX, SockOps, and SocketMessage
//
// Coordinating multiple eBPF program types in one Go package lets ingress
// filtering, TCP lifecycle observation, and zero-copy socket redirection
// share typed maps and structured logs without C glue. This example combines
// [ruraq.TC] on tcx/ingress, [ruraq.SockOps], [ruraq.SocketMessage], a
// native SockMap ([64]net.Conn), and [log/slog].
//
// # Shared service-mesh state and SockMap
//
// Package-level maps are shared across every program compiled from the
// package: localSockets stores peer sockets in a 64-slot BPF_MAP_TYPE_SOCKMAP,
// policyPorts blocks disallowed ports, meshConfig holds the mesh port and
// optional gateway ifindex, and meshStats tracks per-CPU transitions.
//
// snippet redirect.go:MeshConfig
// snippet redirect.go:localSockets
// snippet redirect.go:policyPorts
// snippet redirect.go:meshConfig
//
// # Protecting mesh ports and redirecting in TCX ingress
//
// FilterIngress runs on tcx/ingress, validates IPv4 TCP/UDP headers with
// slices.Contains, drops blocked or malformed mesh packets, and redirects
// matching mesh traffic via tc.Redirect when a gateway interface is set.
//
// snippet redirect.go:FilterIngress
//
// # Observing socket establishment and bypassing TCP/IP in sk_msg
//
// TrackSocket records active and passive TCP establishments and emits
// structured slog events, while RedirectMessage enforces framed message
// length bounds and redirects valid messages directly into the peer
// socket at localSockets[meshConfig[0].TargetSlot].
//
// snippet redirect.go:TrackSocket
// snippet redirect.go:RedirectMessage
//
// # Loading and attaching from user space
//
// User space loads all three programs from one generated BPFObjects
// struct, attaches TCX ingress, cgroup SockOps, and sk_msg verdict, and
// drains kernel slog events.
//
// snippet main.go:run
package main

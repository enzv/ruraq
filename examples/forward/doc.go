// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Route-level SRv6 gating with LWT and payload-aware sk_reuseport filtering
//
// Not every packet decision belongs in XDP or TC. Linux lightweight
// tunnels (LWT) attach BPF programs directly to routing table entries,
// running only for packets that match a specific prefix or IPv6 Segment
// Routing (SRv6) local SID. At layer 4, sk_reuseport runs before the
// kernel picks a socket from a SO_REUSEPORT group.
//
// # Counting route and socket verdicts without locks
//
// Per-CPU counters separate SRv6 segment passes, IPv4 tunnel passes,
// reuseport accepts, and drops.
//
// snippet forward.go:metrics
//
// # Gating IPv6 Segment Routing headers in lwt_seg6local
//
// Seg6Gate inspects the raw IPv6 header and verifies that Next Header
// carries a Routing Header (43) with room for a 40-byte SRH before
// returning unix.BPF_OK.
//
// snippet forward.go:Seg6Gate
//
// # Filtering LWT IPv4 ingress routes
//
// TunnelIn runs on lwt_in routes and verifies an IPv4 header prefix
// with bytes.HasPrefix followed by an 8-byte UDP payload.
//
// snippet forward.go:TunnelIn
//
// # Inspecting UDP payloads in sk_reuseport
//
// SelectSocket inspects the incoming datagram length and rejects
// undersized frames before they wake a worker socket.
//
// snippet forward.go:SelectSocket
//
// # Binding sk_reuseport from userspace
//
// The loader opens a SO_REUSEPORT UDP socket, attaches SelectSocket via
// SO_ATTACH_REUSEPORT_EBPF, and reports per-CPU totals until interrupted.
//
// snippet main.go:run
package main

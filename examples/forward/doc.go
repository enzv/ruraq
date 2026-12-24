// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Route-level SRv6 uSID gating, RFC 2827 anti-spoofing, and QUIC sk_reuseport filtering
//
// Not every packet decision belongs in XDP or TC. Linux lightweight
// tunnels (LWT) attach BPF programs directly to routing table entries,
// running only for packets that match a specific prefix or IPv6 Segment
// Routing (SRv6) local SID. At layer 4, sk_reuseport runs before the
// kernel picks a socket from a SO_REUSEPORT group.
//
// # Configuring SRv6 uSID, QUIC datagram bounds, and per-CPU counters
//
// Per-CPU counters separate SRv6 segment passes, IPv4 anti-spoofing
// verdicts, and QUIC reuseport accepts from drops without locks, while
// single-slot configuration maps hold the local SRv6 uSID block and
// accepted QUIC UDP datagram size bounds.
//
// snippet forward.go:USIDPrefix
// snippet forward.go:QUICConfig
// snippet forward.go:metrics
//
// # Gating IPv6 Segment Routing headers in lwt_seg6local
//
// Seg6Gate validates the IPv6 header and RFC 8754 Segment Routing Header
// (Routing Type 4, bounded SegmentsLeft and HdrExtLen) and verifies that
// the active segment matches the configured 32-bit uSID block.
//
// snippet forward.go:Seg6Gate
//
// # Enforcing RFC 2827 anti-spoofing in lwt_in
//
// TunnelIn validates encapsulated IPv4 header and total lengths and drops
// packets with spoofed unspecified (0.0.0.0/8), loopback (127.0.0.0/8),
// or multicast (224.0.0.0/4) source addresses.
//
// snippet forward.go:TunnelIn
//
// # Filtering QUIC datagrams in sk_reuseport
//
// SelectSocket enforces minimum RFC 9000 QUIC Short Header + AEAD tag
// length and MTU upper bounds on incoming UDP datagrams before waking a
// worker socket.
//
// snippet forward.go:SelectSocket
//
// # Configuring maps and binding sk_reuseport from userspace
//
// The loader configures the SRv6 uSID prefix and QUIC datagram window,
// optionally pins the LWT programs, binds a SO_REUSEPORT UDP socket with
// SO_ATTACH_REUSEPORT_EBPF, and prints per-CPU totals on exit.
//
// snippet main.go:run
package main

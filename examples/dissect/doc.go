// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Multi-encapsulation dual-stack flow dissection with VXLAN Bloom-filter gating
//
// Linux invokes a flow_dissector program to extract inner flow keys for
// RSS hashing, ECMP steering, and qdisc classification. Pairing
// [ruraq.FlowDissector] with a Bloom filter (//ruraq:map bloom on
// map[uint32]struct{}) lets the dissector decapsulate 802.1Q/QinQ,
// VXLAN, and GRE overlays while gating VXLAN Virtual Network Identifiers
// (VNIs) in O(1) time.
//
// # Declaring the trusted VNI Bloom filter and counters
//
// trustedVNIs is a keyless BPF_MAP_TYPE_BLOOM_FILTER populated from
// userspace with authorized 24-bit VXLAN VNIs. Per-CPU counters track
// parsed flows, authorized VXLAN hits, and rejected frames lock-free.
//
// snippet dissect.go:trustedVNIs
// snippet dissect.go:counters
//
// # Peeling VLAN, VXLAN, and GRE headers into dual-stack flow keys
//
// Dissect peels up to two 802.1Q/802.1ad VLAN tags, decapsulates
// authorized VXLAN or RFC 2784 GRE tunnels, extracts inner IPv4 or IPv6
// TCP/UDP endpoints, and populates kernel flow keys via SetFlow.
//
// snippet dissect.go:Dissect
//
// # Attaching to a network namespace
//
// The loader inserts trusted VXLAN VNIs into trustedVNIs, attaches
// Dissect with link.AttachNetNs, and prints per-CPU totals until
// interrupted.
//
// snippet main.go:run
package main

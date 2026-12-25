// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Multi-encapsulation dual-stack flow dissection with VXLAN Bloom-filter gating
// and L7 UTF-8 flow-label inspection
//
// Linux invokes a flow_dissector program to extract inner flow keys for
// RSS hashing, ECMP steering, and qdisc classification. Pairing
// [ruraq.FlowDissector] with a Bloom filter (//ruraq:map bloom on
// map[uint32]struct{}) lets the dissector decapsulate 802.1Q/QinQ,
// VXLAN, and GRE overlays while gating VXLAN Virtual Network Identifiers
// (VNIs) in O(1) time. When a flow carries an optional 7-byte L7 text tag,
// the datapath trims ASCII edge whitespace with [net/textproto.TrimString]
// and validates UTF-8 boundaries, code points, and rune limits with
// [unicode/utf8] ([unicode/utf8.RuneStart], [unicode/utf8.ValidRune], and
// [unicode/utf8.RuneCountInString]) before recording the flow.
//
// # Declaring the trusted VNI Bloom filter and counters
//
// trustedVNIs is a keyless BPF_MAP_TYPE_BLOOM_FILTER populated from
// userspace with authorized 24-bit VXLAN VNIs. Per-CPU counters track
// parsed flows, authorized VXLAN hits, validated L7-tagged flows, and
// rejected frames lock-free.
//
// snippet dissect.go:trustedVNIs
// snippet dissect.go:counters
//
// # Trimming and validating L7 UTF-8 flow labels
//
// Optional L7 flow tags are unpacked into bounded stack buffers and split
// across compact subprograms so the combined call-chain stack stays within
// Linux's 512-byte eBPF limit. trimL7Tag strips leading and trailing ASCII
// whitespace with textproto.TrimString, checkL7UTF8 enforces UTF-8 rune
// boundaries and valid code points with utf8.RuneStart and utf8.ValidRune,
// and countL7Runes bounds the logical rune count with utf8.RuneCountInString.
//
// snippet dissect.go:trimL7Tag
// snippet dissect.go:checkL7UTF8
// snippet dissect.go:countL7Runes
//
// # Peeling VLAN, VXLAN, and GRE headers into dual-stack flow keys
//
// Dissect peels up to two 802.1Q/802.1ad VLAN tags, decapsulates
// authorized VXLAN or RFC 2784 GRE tunnels, validates any optional L7
// flow label, extracts inner IPv4 or IPv6 TCP/UDP endpoints, and
// populates kernel flow keys via SetFlow.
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

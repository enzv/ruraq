// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Custom IPv4/UDP flow dissection with a Bloom filter fast path
//
// Linux invokes a flow_dissector program to extract flow keys for packet
// hashing and steering. Pairing [ruraq.FlowDissector] with a Bloom
// filter (//ruraq:map bloom on map[uint32]struct{}) lets the dissector
// check membership in constant time without allocating keys in a hash map.
//
// # Declaring the Bloom filter and counters
//
// knownSources is a keyless BPF_MAP_TYPE_BLOOM_FILTER populated from
// userspace. Per-CPU counters track parsed, rejected, and matched flows
// without lock contention.
//
// snippet dissect.go:knownSources
// snippet dissect.go:counters
//
// # Extracting flow keys
//
// Dissect validates Ethernet, IPv4, and UDP headers with bytes.Equal,
// checks the source IP against knownSources, and populates the kernel
// flow keys via SetIPv4Flow.
//
// snippet dissect.go:Dissect
//
// # Attaching to a network namespace
//
// The loader populates knownSources, attaches Dissect with
// link.AttachNetNs, and prints per-CPU totals until interrupted.
//
// snippet main.go:run
package main

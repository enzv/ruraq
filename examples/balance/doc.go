// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Balancing L4 traffic with XDP
//
// Dropping bad traffic in XDP avoids allocating an sk_buff for every
// unwanted packet. This guide builds a complete packet filter and L4
// counter in plain Go using [ruraq.XDP], a native LPM trie
// (map[netip.Prefix]uint8), hash map, and per-CPU array.
//
// # Declaring kernel state
//
// Maps are ordinary package variables. The compiler infers BTF key and
// value layouts directly from the Go types.
//
// snippet balance.go:blockedCIDRs
// snippet balance.go:backendMap
// snippet balance.go:packetCounts
//
// # Parsing headers safely
//
// Calling p.Bytes() gives a Go slice bounded by data and data_end.
// Checking len(pkt) < 34 proves both Ethernet and IPv4 bounds to Go SSA
// and the Linux verifier before reading the source and destination
// addresses, hashing the 5-tuple with hash/fnv, combining overrides via
// cmp.Or, and sampling 1% canary traffic with math/rand/v2.
//
// snippet balance.go:Balance
//
// # Loading and attaching from user space
//
// Running go generate emits standard cilium/ebpf bindings. User space
// loads the object, populates initial CIDR rules, attaches the XDP
// program to the interface, and exits cleanly on SIGINT or SIGTERM.
//
// snippet main.go:run
package main

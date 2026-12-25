// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Maglev L4 load balancing and IPIP DSR encapsulation in XDP
//
// Balancing L4 connections at the XDP layer avoids allocating an sk_buff for
// forwarded traffic. This example implements a Katran-style Maglev consistent
// hash load balancer in plain Go using [ruraq.XDP], an LPM trie ACL
// (map[netip.Prefix]uint8), an LRU 5-tuple flow cache, a prime-sized Maglev
// ring, pure-Go IPIP Direct Server Return (DSR) encapsulation via
// AdjustHead(-20), and optional DevMap redirection ([4]net.Interface).
//
// # Declaring ACLs, Maglev ring, LRU flow cache, and DevMap ports
//
// Host-layout structs describe VIP configuration, real backends, and 5-tuple
// flow keys. aclPrefixes compiles to BPF_MAP_TYPE_LPM_TRIE, flowCache to
// BPF_MAP_TYPE_LRU_HASH, and txPorts to BPF_MAP_TYPE_DEVMAP.
//
// snippet balance.go:VIPConfig
// snippet balance.go:Backend
// snippet balance.go:FlowKey
// snippet balance.go:aclPrefixes
// snippet balance.go:maglevRing
// snippet balance.go:flowCache
// snippet balance.go:txPorts
//
// # Consistent hashing, IPIP DSR encapsulation, and RFC 1071 checksum
//
// Balance drops denied source prefixes, hashes the 5-tuple with hash/fnv into
// maglevRing on cache miss, expands packet headroom with x.AdjustHead(-20),
// writes an outer IPv4 IPIP header with an exact RFC 1071 checksum, and
// redirects via txPorts or falls back to XDP_TX.
//
// snippet balance.go:ipv4HeaderChecksum
// snippet balance.go:buildOuterIPIPHeader
// snippet balance.go:Balance
//
// # Building the Maglev permutation table and attaching from user space
//
// User space computes the Maglev permutation table over prime M = 251,
// populates VIP, backend, ACL, and optional DevMap entries, attaches Balance
// to the target interface, and exits cleanly on SIGINT or SIGTERM.
//
// snippet main.go:buildMaglevTable
// snippet main.go:run
package main

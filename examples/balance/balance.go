// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"cmp"
	"encoding/binary"
	"hash/fnv"
	"math/rand/v2"
	"net/netip"

	"ruraq.dev"
)

var (
	blockedCIDRs = ruraq.LPMTrie[uint8]{MaxEntries: 1024}
	backendMap   = make(ruraq.HashMap[uint32, uint32], 64)
	packetCounts = make(ruraq.PerCPUArray[uint64], 2) // 0 = pass, 1 = drop
)

func parseIPv4Endpoints(pkt []byte) (src [4]byte, dstIP uint32, ok bool) {
	if len(pkt) < 34 || binary.BigEndian.Uint16(pkt[12:14]) != 0x0800 {
		return [4]byte{}, 0, false
	}
	src = [4]byte{pkt[26], pkt[27], pkt[28], pkt[29]}
	dstIP = binary.BigEndian.Uint32(pkt[30:34])
	return src, dstIP, true
}

func pickBackend(pinned uint32, tuple [8]byte) uint32 {
	h := fnv.New32a()
	_, _ = h.Write(tuple[:])
	hashed := (h.Sum32() % 4) + 1
	selected := cmp.Or(pinned, hashed)
	if rand.Uint32N(100) == 0 { //nolint:gosec // Non-cryptographic canary traffic sampling via bpf_get_prandom_u32.
		return 1
	}
	return selected
}

// Balance drops IPv4 packets matching blockedCIDRs, picks a backend using
// backendMap overrides, FNV-1a hashing, and 1% canary sampling, and updates
// per-CPU pass/drop counters.
func Balance(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	if len(pkt) < 34 {
		return ruraq.XDPPass
	}
	srcBytes, dstIP, ok := parseIPv4Endpoints(pkt)
	if !ok {
		return ruraq.XDPPass
	}
	if _, blocked := blockedCIDRs.Match(netip.AddrFrom4(srcBytes)); blocked {
		if c := packetCounts.Lookup(1); c != nil {
			packetCounts.Update(1, *c+1)
		}
		return ruraq.XDPDrop
	}
	var pinned uint32
	if b := backendMap.Lookup(dstIP); b != nil {
		pinned = *b
	}
	selected := pickBackend(pinned, [8]byte{
		pkt[26], pkt[27], pkt[28], pkt[29],
		pkt[30], pkt[31], pkt[32], pkt[33],
	})
	backendMap.Update(dstIP, selected)

	if c := packetCounts.Lookup(0); c != nil {
		packetCounts.Update(0, *c+1)
	}
	return ruraq.XDPPass
}

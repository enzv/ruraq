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
	blockedCIDRs = make(map[netip.Prefix]uint8, 1024)
	backendMap   = make(map[uint32]uint32, 64)
	//ruraq:map percpu
	packetCounts [2]uint64 // 0 = pass, 1 = drop
)

func isBlocked(addr netip.Addr) bool {
	for bits := addr.BitLen(); bits >= 0; bits-- {
		p, err := addr.Prefix(bits)
		if err != nil {
			break
		}
		if _, found := blockedCIDRs[p]; found {
			return true
		}
	}
	return false
}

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
func Balance(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 34 {
		return ruraq.Pass
	}
	srcBytes, dstIP, ok := parseIPv4Endpoints(pkt)
	if !ok {
		return ruraq.Pass
	}
	if isBlocked(netip.AddrFrom4(srcBytes)) {
		packetCounts[1]++
		return ruraq.Drop
	}
	pinned := backendMap[dstIP]
	selected := pickBackend(pinned, [8]byte{
		pkt[26], pkt[27], pkt[28], pkt[29],
		pkt[30], pkt[31], pkt[32], pkt[33],
	})
	backendMap[dstIP] = selected
	packetCounts[0]++
	return ruraq.Pass
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"sync"

	"ruraq.dev"
)

type portStats struct {
	mu      sync.Mutex
	Blocked uint64
	Packets uint64
	Dropped uint64
}

var portTable = make(map[uint16]*portStats, 256)

// FilterNetfilter enforces per-port drop policy at IPv4 Netfilter hooks while
// updating packet and drop counters atomically under bpf_spin_lock.
func FilterNetfilter(nf *ruraq.Netfilter) ruraq.Verdict {
	var hdr [24]byte
	if _, err := nf.ReadAt(hdr[:], 0); err != nil {
		return ruraq.Pass
	}
	// IPv4 without options (20 bytes) + TCP/UDP destination port at [22:24].
	dstPort := binary.BigEndian.Uint16(hdr[22:24])
	st, ok := portTable[dstPort]
	if !ok {
		return ruraq.Pass
	}
	st.mu.Lock()
	defer st.mu.Unlock()
	st.Packets++
	if st.Blocked != 0 {
		st.Dropped++
		return ruraq.Drop
	}
	return ruraq.Pass
}

// LookupSocket enforces per-port drop policy during incoming socket lookup.
func LookupSocket(s *ruraq.SocketLookup) bool {
	st, ok := portTable[s.AddrPort().Port()]
	if !ok {
		return true
	}
	st.mu.Lock()
	defer st.mu.Unlock()
	if st.Blocked != 0 {
		st.Dropped++
		return false
	}
	return true
}

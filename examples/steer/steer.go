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

var portTable = make(ruraq.HashMap[uint16, *portStats], 256)

// FilterNetfilter enforces per-port drop policy at IPv4 Netfilter hooks while
// updating packet and drop counters atomically under bpf_spin_lock.
func FilterNetfilter(ctx *ruraq.Netfilter) ruraq.NetfilterAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.NetfilterAccept
	}
	// IPv4 without options (20 bytes) + TCP/UDP destination port at [22:24].
	dstPort := binary.BigEndian.Uint16(pkt[22:24])
	st, ok := portTable[dstPort]
	if !ok {
		return ruraq.NetfilterAccept
	}
	st.mu.Lock()
	defer st.mu.Unlock()
	st.Packets++
	if st.Blocked != 0 {
		st.Dropped++
		return ruraq.NetfilterDrop
	}
	return ruraq.NetfilterAccept
}

// LookupSocket enforces per-port drop policy during incoming socket lookup.
func LookupSocket(s *ruraq.SocketLookup) bool {
	st, ok := portTable[s.LocalPort()]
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

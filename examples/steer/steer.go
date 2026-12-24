// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"sync"
	"time"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

const (
	nsPerSec             uint64 = 1_000_000_000
	maxRefillWindowNs    uint64 = 10 * nsPerSec
	circuitTripThreshold uint64 = 5
	circuitCooldownNs    uint64 = 5 * nsPerSec
)

// portLimiter holds a per-port nanosecond token bucket and circuit breaker
// synchronized across Netfilter and SkLookup hooks by bpf_spin_lock.
type portLimiter struct {
	mu             sync.Mutex
	Tokens         uint64
	LastNs         uint64
	RatePerSec     uint64
	Burst          uint64
	TrippedUntilNs uint64
	Packets        uint64
	Dropped        uint64
	DroppedStreak  uint64
}

var (
	portTable  = make(map[uint16]*portLimiter, 256)
	clockEpoch = make(map[uint32]time.Time, 1)
)

func monotonicNowNs() uint64 {
	now := time.Now()
	epoch, ok := clockEpoch[0]
	if !ok {
		clockEpoch[0] = now
		return 1
	}
	elapsed := now.Sub(epoch).Nanoseconds()
	if elapsed < 0 {
		return 1
	}
	return uint64(elapsed) + 1
}

func allowPort(port uint16, nowNs uint64) bool {
	st, ok := portTable[port]
	if !ok {
		return true
	}
	st.mu.Lock()
	defer st.mu.Unlock()

	st.Packets++
	if st.TrippedUntilNs != 0 {
		if nowNs < st.TrippedUntilNs {
			st.Dropped++
			return false
		}
		st.TrippedUntilNs = 0
		st.DroppedStreak = 0
	}

	if st.LastNs == 0 {
		st.LastNs = nowNs
	} else if nowNs > st.LastNs && st.RatePerSec > 0 {
		elapsed := nowNs - st.LastNs
		if elapsed > maxRefillWindowNs {
			elapsed = maxRefillWindowNs
		}
		added := (elapsed * st.RatePerSec) / nsPerSec
		if added > 0 {
			st.Tokens += added
			if st.Tokens > st.Burst {
				st.Tokens = st.Burst
			}
			st.LastNs = nowNs
		}
	}

	if st.Tokens > 0 {
		st.Tokens--
		st.DroppedStreak = 0
		return true
	}

	st.Dropped++
	st.DroppedStreak++
	if st.DroppedStreak >= circuitTripThreshold {
		st.TrippedUntilNs = nowNs + circuitCooldownNs
	}
	return false
}

// FilterNetfilter reads the IPv4 header and variable-offset L4 ports via
// Netfilter.ReadAt (handling IP options) and enforces the shared per-port
// token bucket and circuit breaker under bpf_spin_lock.
func FilterNetfilter(nf *ruraq.Netfilter) ruraq.Verdict {
	var ipHdr [20]byte
	if _, err := nf.ReadAt(ipHdr[:], 0); err != nil {
		return ruraq.Pass
	}
	if ipHdr[0]>>4 != 4 {
		return ruraq.Pass
	}
	proto := ipHdr[9]
	if proto != unix.IPPROTO_TCP && proto != unix.IPPROTO_UDP {
		return ruraq.Pass
	}
	ihl := int64(ipHdr[0]&0x0f) * 4
	if ihl < 20 || ihl > 60 {
		return ruraq.Drop
	}

	var ports [4]byte
	if _, err := nf.ReadAt(ports[:], ihl); err != nil {
		return ruraq.Pass
	}
	dstPort := binary.BigEndian.Uint16(ports[2:4])
	nowNs := monotonicNowNs()
	if !allowPort(dstPort, nowNs) {
		return ruraq.Drop
	}
	return ruraq.Pass
}

// LookupSocket applies the same transactional token bucket and circuit breaker
// quota during incoming socket lookup.
func LookupSocket(sk *ruraq.SocketLookup) bool {
	nowNs := monotonicNowNs()
	return allowPort(sk.AddrPort().Port(), nowNs)
}

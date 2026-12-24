// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"log/slog"
	"sync/atomic"
	"time"

	"ruraq.dev"
)

const (
	ethHeaderLen    = 14
	ipv4HeaderMin   = 20
	etherTypeIPv4   = 0x0800
	burstWatermark  = 4
	ewmaThreshold   = 100
	quarantineLease = 50 * time.Millisecond
	maxActiveLeases = 16
)

// BurstSample carries one per-/24 traffic burst from the XDP fast path to the
// kernel workqueue evaluator.
type BurstSample struct {
	SrcNet  uint32
	Bytes   uint32
	Packets uint32
}

// SubnetCounter accumulates fast-path packets and bytes per /24 prefix.
type SubnetCounter struct {
	Packets uint32
	Bytes   uint32
}

// QuarantineStats records consolidated XDP mitigation and lease metrics.
type QuarantineStats struct {
	Dropped            uint64
	Quarantined        uint64
	Released           uint64
	LastQuarantinedNet uint32
	LastEWMA           uint32
}

var (
	bursts = make(chan BurstSample, 16)
	//ruraq:map lru
	subnetCounters = make(map[uint32]SubnetCounter, 1024)
	//ruraq:map lru
	subnetEWMA       = make(map[uint32]uint64, 1024)
	quarantine       = make(map[uint32]uint32, 1024)
	activeLeases     [maxActiveLeases]uint32
	stats            [1]QuarantineStats
	droppedPackets   atomic.Uint64
	quarantinedTotal atomic.Uint64
	releasedTotal    atomic.Uint64
	workerActive     atomic.Bool
)

func subnetPrefix(ipv4 uint32) uint32 {
	return ipv4 & 0xffffff00
}

func updateEWMA(prev, rate uint64) uint64 {
	return (prev*3 + rate) >> 2
}

func releaseExpiredLeases() {
	for i := range uint32(maxActiveLeases) {
		srcNet := activeLeases[i]
		if srcNet == 0 {
			continue
		}
		delete(quarantine, srcNet)
		delete(subnetEWMA, srcNet)
		activeLeases[i] = 0
		released := releasedTotal.Add(1)
		cur := stats[0]
		cur.Released = released
		stats[0] = cur
	}
}

func evaluateBursts() {
	for range 8 {
		select {
		case sample := <-bursts:
			prev := subnetEWMA[sample.SrcNet]
			ewma := updateEWMA(prev, uint64(sample.Bytes))
			subnetEWMA[sample.SrcNet] = ewma
			if ewma >= ewmaThreshold && quarantine[sample.SrcNet] == 0 {
				quarantine[sample.SrcNet] = 1
				for i := range uint32(maxActiveLeases) {
					if activeLeases[i] == 0 {
						activeLeases[i] = sample.SrcNet
						break
					}
				}
				q := quarantinedTotal.Add(1)
				cur := stats[0]
				cur.Quarantined = q
				cur.LastQuarantinedNet = sample.SrcNet
				cur.LastEWMA = uint32(ewma)
				stats[0] = cur
				slog.Warn("quarantined burst subnet", "src_net", sample.SrcNet, "ewma", ewma)
			}
		default:
			workerActive.Store(false)
			return
		}
	}
	workerActive.Store(false)
}

// Mitigate drops packets from quarantined IPv4 /24 prefixes on the XDP fast
// path and offloads burst EWMA evaluation and lease expiration to a kernel
// workqueue and bpf_timer.
func Mitigate(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < ethHeaderLen+ipv4HeaderMin {
		return ruraq.Pass
	}
	if binary.BigEndian.Uint16(pkt[12:14]) != etherTypeIPv4 {
		return ruraq.Pass
	}
	if pkt[ethHeaderLen]>>4 != 4 || pkt[ethHeaderLen]&0x0f < 5 {
		return ruraq.Pass
	}

	srcNet := subnetPrefix(binary.BigEndian.Uint32(pkt[26:30]))
	if quarantine[srcNet] != 0 {
		dropped := droppedPackets.Add(1)
		cur := stats[0]
		cur.Dropped = dropped
		stats[0] = cur
		return ruraq.Drop
	}

	cnt := subnetCounters[srcNet]
	cnt.Packets++
	cnt.Bytes += uint32(len(pkt))
	if cnt.Packets < burstWatermark {
		subnetCounters[srcNet] = cnt
		return ruraq.Pass
	}
	subnetCounters[srcNet] = SubnetCounter{}

	sample := BurstSample{
		SrcNet:  srcNet,
		Bytes:   cnt.Bytes,
		Packets: cnt.Packets,
	}
	select {
	case bursts <- sample:
		if workerActive.CompareAndSwap(false, true) {
			go evaluateBursts()
			time.AfterFunc(quarantineLease, releaseExpiredLeases)
		}
	default:
		slog.Warn("burst queue saturated", "src_net", srcNet, "bytes", sample.Bytes)
	}
	return ruraq.Pass
}

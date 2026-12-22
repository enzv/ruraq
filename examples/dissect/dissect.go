// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"bytes"
	"encoding/binary"
	"net/netip"

	"ruraq.dev"
)

const (
	metricParsed uint32 = iota
	metricRejected
	metricMatched
)

var (
	knownSources = ruraq.BloomFilter[uint32]{MaxEntries: 1024}
	counters     = make(ruraq.PerCPUArray[uint64], 3)
)

func bump(idx uint32) {
	if c := counters.Lookup(idx); c != nil {
		counters.Update(idx, *c+1)
	}
}

// Dissect extracts IPv4/UDP flow keys and checks knownSources in O(1).
func Dissect(ctx *ruraq.FlowDissector) ruraq.FlowVerdict {
	pkt := ctx.Bytes()
	if len(pkt) < 42 {
		bump(metricRejected)
		return ruraq.FlowReject
	}
	hdr := [3]byte{pkt[12], pkt[13], pkt[14]}
	ipv4Eth := [3]byte{0x08, 0x00, 0x45}
	if !bytes.Equal(hdr[:], ipv4Eth[:]) || pkt[23] != byte(ruraq.IPProtoUDP) {
		bump(metricRejected)
		return ruraq.FlowReject
	}
	if pkt[20]&0x3f != 0 || pkt[21] != 0 {
		bump(metricRejected)
		return ruraq.FlowReject
	}

	srcRaw := [4]byte{pkt[26], pkt[27], pkt[28], pkt[29]}
	dstRaw := [4]byte{pkt[30], pkt[31], pkt[32], pkt[33]}
	srcPort := binary.BigEndian.Uint16(pkt[34:36])
	dstPort := binary.BigEndian.Uint16(pkt[36:38])

	srcKey := binary.BigEndian.Uint32(srcRaw[:])
	if knownSources.Contains(srcKey) {
		bump(metricMatched)
	}

	src := netip.AddrPortFrom(netip.AddrFrom4(srcRaw), srcPort)
	dst := netip.AddrPortFrom(netip.AddrFrom4(dstRaw), dstPort)
	ctx.SetIPv4Flow(34, ruraq.IPProtoUDP, src, dst)
	bump(metricParsed)
	return ruraq.FlowParsed
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"hash/fnv"
	"net"
	"net/netip"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

const (
	maglevTableSize = 251
	maxBackends     = 16
	maxTxPorts      = 4

	countPass     uint32 = 0
	countDrop     uint32 = 1
	countEncapTx  uint32 = 2
	countRedirect uint32 = 3

	tcpFlagFIN uint8 = 0x01
	tcpFlagRST uint8 = 0x04
)

// VIPConfig identifies the virtual IP balanced by this node and the outer
// source IPv4 address used for IPIP Direct Server Return encapsulation.
type VIPConfig struct {
	VIP      [4]byte
	EncapSrc [4]byte
}

// Backend identifies a real backend IPv4 address and optional DevMap port slot.
type Backend struct {
	PortSlot uint32
	RealIP   [4]byte
}

// FlowKey is the 5-tuple cached in the LRU flow table.
type FlowKey struct {
	SrcPort uint16
	DstPort uint16
	SrcIP   [4]byte
	DstIP   [4]byte
	Proto   uint8
	_       byte
}

var (
	aclPrefixes = make(map[netip.Prefix]uint8, 256)
	vipConfig   [1]VIPConfig
	backends    [maxBackends]Backend
	maglevRing  [maglevTableSize]uint16
	//ruraq:map lru
	flowCache = make(map[FlowKey]uint16, 4096)
	txPorts   [maxTxPorts]net.Interface
	//ruraq:map percpu
	packetCounts [4]uint64
)

func isDeniedPrefix(addr netip.Addr) bool {
	for bits := addr.BitLen(); bits >= 0; bits-- {
		p, err := addr.Prefix(bits)
		if err != nil {
			break
		}
		if _, ok := aclPrefixes[p]; ok {
			return true
		}
	}
	return false
}

func hashFlow(key FlowKey) uint32 {
	raw := [13]byte{
		key.SrcIP[0], key.SrcIP[1], key.SrcIP[2], key.SrcIP[3],
		key.DstIP[0], key.DstIP[1], key.DstIP[2], key.DstIP[3],
		byte(key.SrcPort >> 8), byte(key.SrcPort),
		byte(key.DstPort >> 8), byte(key.DstPort),
		key.Proto,
	}
	h := fnv.New32a()
	_, _ = h.Write(raw[:])
	return h.Sum32()
}

// ipv4HeaderChecksum computes the RFC 1071 16-bit one's complement checksum
// over a 20-byte IPv4 header.
func ipv4HeaderChecksum(hdr [20]byte) uint16 {
	var sum uint32
	for i := range 10 {
		word := uint32(hdr[2*i])<<8 | uint32(hdr[2*i+1])
		sum += word
	}
	sum = (sum >> 16) + (sum & 0xffff)
	sum += sum >> 16
	return ^uint16(sum)
}

func buildOuterIPIPHeader(encapSrc, realIP [4]byte, innerTotalLen uint16) [20]byte {
	var outer [20]byte
	outer[0] = 0x45 // Version 4, IHL 5
	outerLen := innerTotalLen + 20
	outer[2] = byte(outerLen >> 8)
	outer[3] = byte(outerLen)
	outer[6] = 0x40 // Don't Fragment
	outer[8] = 64   // TTL
	outer[9] = unix.IPPROTO_IPIP
	outer[12] = encapSrc[0]
	outer[13] = encapSrc[1]
	outer[14] = encapSrc[2]
	outer[15] = encapSrc[3]
	outer[16] = realIP[0]
	outer[17] = realIP[1]
	outer[18] = realIP[2]
	outer[19] = realIP[3]
	csum := ipv4HeaderChecksum(outer)
	outer[10] = byte(csum >> 8)
	outer[11] = byte(csum)
	return outer
}

// Balance enforces LPM prefix ACLs, selects a consistent backend via LRU flow
// cache + Maglev table lookup, prepends an IPIP DSR outer IPv4 header via
// AdjustHead(-20), and redirects through DevMap or returns XDP_TX.
func Balance(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 34 || binary.BigEndian.Uint16(pkt[12:14]) != 0x0800 {
		packetCounts[countPass]++
		return ruraq.Pass
	}
	if (pkt[14] & 0x0f) != 5 {
		packetCounts[countPass]++
		return ruraq.Pass
	}

	srcIP := [4]byte{pkt[26], pkt[27], pkt[28], pkt[29]}
	if isDeniedPrefix(netip.AddrFrom4(srcIP)) {
		packetCounts[countDrop]++
		return ruraq.Drop
	}

	cfg := vipConfig[0]
	dstIP := [4]byte{pkt[30], pkt[31], pkt[32], pkt[33]}
	if dstIP != cfg.VIP {
		packetCounts[countPass]++
		return ruraq.Pass
	}

	proto := pkt[23]
	var srcPort, dstPort uint16
	var isClose bool
	switch proto {
	case unix.IPPROTO_TCP:
		if len(pkt) < 54 {
			packetCounts[countPass]++
			return ruraq.Pass
		}
		srcPort = binary.BigEndian.Uint16(pkt[34:36])
		dstPort = binary.BigEndian.Uint16(pkt[36:38])
		flags := pkt[47]
		isClose = (flags & (tcpFlagFIN | tcpFlagRST)) != 0
	case unix.IPPROTO_UDP:
		if len(pkt) < 42 {
			packetCounts[countPass]++
			return ruraq.Pass
		}
		srcPort = binary.BigEndian.Uint16(pkt[34:36])
		dstPort = binary.BigEndian.Uint16(pkt[36:38])
	default:
		packetCounts[countPass]++
		return ruraq.Pass
	}

	key := FlowKey{
		SrcIP:   srcIP,
		DstIP:   dstIP,
		SrcPort: srcPort,
		DstPort: dstPort,
		Proto:   proto,
	}

	backendIdx, ok := flowCache[key]
	if !ok {
		ringSlot := hashFlow(key) % maglevTableSize
		backendIdx = maglevRing[ringSlot]
		if !isClose {
			flowCache[key] = backendIdx
		}
	}
	if backendIdx >= maxBackends {
		packetCounts[countDrop]++
		return ruraq.Drop
	}

	backend := backends[backendIdx]
	if backend.RealIP == ([4]byte{}) {
		packetCounts[countPass]++
		return ruraq.Pass
	}

	innerTotalLen := binary.BigEndian.Uint16(pkt[16:18])
	var eth [14]byte
	copy(eth[:], pkt[:14])

	if err := x.AdjustHead(-20); err != nil {
		return ruraq.Aborted
	}
	pkt = x.Bytes()
	if len(pkt) < 34 {
		return ruraq.Aborted
	}
	copy(pkt[:14], eth[:])

	outer := buildOuterIPIPHeader(cfg.EncapSrc, backend.RealIP, innerTotalLen)
	copy(pkt[14:34], outer[:])

	if slot := backend.PortSlot; slot < maxTxPorts {
		if dev := txPorts[slot]; dev.Index != 0 {
			packetCounts[countRedirect]++
			return x.Redirect(dev)
		}
	}
	packetCounts[countEncapTx]++
	return ruraq.Tx
}

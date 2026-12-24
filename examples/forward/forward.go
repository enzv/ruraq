// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"bytes"
	"encoding/binary"

	"ruraq.dev"
)

const (
	ipv4MinLen        = 20
	ipv6HeaderLen     = 40
	srhHeaderLen      = 8
	ipv6NextRoute     = 43
	srhRoutingType    = 4
	maxSRHSegments    = 4
	udpHeaderLen      = 8
	quicShortMinBytes = 1 + 8 + 16 // 1B short header + 8B DCID + 16B AEAD tag
	quicMinDatagram   = udpHeaderLen + quicShortMinBytes
	quicMaxDatagram   = 1500
)

const (
	countSeg6OK uint32 = iota
	countSeg6Drop
	countTunnelOK
	countTunnelDrop
	countReuseOK
	countReuseDrop
)

// USIDPrefix configures the local 32-bit SRv6 uSID block enforced by Seg6Gate.
type USIDPrefix struct {
	Enabled uint32
	Block   [4]byte
}

// QUICConfig configures the accepted UDP+QUIC datagram size window in sk_reuseport.
type QUICConfig struct {
	MinLen  uint32
	MaxLen  uint32
	Enabled uint32
}

var (
	//ruraq:map percpu
	metrics    [6]uint64
	localUSID  [1]USIDPrefix
	quicConfig [1]QUICConfig
)

func bump(idx uint32) {
	metrics[idx]++
}

func readActiveSegmentBlock(pkt []byte, segmentsLeft uint8) ([4]byte, bool) {
	switch segmentsLeft {
	case 0:
		if len(pkt) < ipv6HeaderLen+srhHeaderLen+16 {
			return [4]byte{}, false
		}
		return [4]byte{pkt[48], pkt[49], pkt[50], pkt[51]}, true
	case 1:
		if len(pkt) < ipv6HeaderLen+srhHeaderLen+32 {
			return [4]byte{}, false
		}
		return [4]byte{pkt[64], pkt[65], pkt[66], pkt[67]}, true
	case 2:
		if len(pkt) < ipv6HeaderLen+srhHeaderLen+48 {
			return [4]byte{}, false
		}
		return [4]byte{pkt[80], pkt[81], pkt[82], pkt[83]}, true
	case 3:
		if len(pkt) < ipv6HeaderLen+srhHeaderLen+64 {
			return [4]byte{}, false
		}
		return [4]byte{pkt[96], pkt[97], pkt[98], pkt[99]}, true
	default:
		return [4]byte{}, false
	}
}

// Seg6Gate validates an IPv6 Segment Routing Header (RFC 8754/8986) and
// verifies that the active segment matches the configured local uSID block.
//
//ruraq:section lwt_seg6local
func Seg6Gate(l *ruraq.LWT) ruraq.Verdict {
	pkt := l.Bytes()
	if len(pkt) < ipv6HeaderLen+srhHeaderLen || pkt[0]>>4 != 6 || pkt[6] != ipv6NextRoute {
		bump(countSeg6Drop)
		return ruraq.Drop
	}

	hdrExtLen := int(pkt[ipv6HeaderLen+1])
	routingType := pkt[ipv6HeaderLen+2]
	segmentsLeft := pkt[ipv6HeaderLen+3]
	lastEntry := pkt[ipv6HeaderLen+4]
	srhLen := (hdrExtLen + 1) * 8

	if routingType != srhRoutingType || segmentsLeft > lastEntry || lastEntry >= maxSRHSegments {
		bump(countSeg6Drop)
		return ruraq.Drop
	}
	if srhLen < srhHeaderLen+(int(lastEntry)+1)*16 || ipv6HeaderLen+srhLen > len(pkt) {
		bump(countSeg6Drop)
		return ruraq.Drop
	}

	activeBlock, ok := readActiveSegmentBlock(pkt, segmentsLeft)
	if !ok {
		bump(countSeg6Drop)
		return ruraq.Drop
	}

	cfg := localUSID[0]
	if cfg.Enabled == 0 || !bytes.Equal(activeBlock[:], cfg.Block[:]) {
		bump(countSeg6Drop)
		return ruraq.Drop
	}

	bump(countSeg6OK)
	return ruraq.Pass
}

// TunnelIn enforces RFC 2827 (BCP 38) anti-spoofing on encapsulated IPv4
// packets entering through an lwt_in route.
//
//ruraq:section lwt_in
func TunnelIn(l *ruraq.LWT) ruraq.Verdict {
	pkt := l.Bytes()
	if len(pkt) < ipv4MinLen || pkt[0]>>4 != 4 {
		bump(countTunnelDrop)
		return ruraq.Drop
	}
	ihl := int(pkt[0]&0x0f) * 4
	if ihl < ipv4MinLen {
		bump(countTunnelDrop)
		return ruraq.Drop
	}
	totalLen := int(binary.BigEndian.Uint16(pkt[2:4]))
	if totalLen < ihl || totalLen > len(pkt) {
		bump(countTunnelDrop)
		return ruraq.Drop
	}

	src0 := pkt[12]
	if src0 == 0 || src0 == 127 || src0&0xf0 == 0xe0 {
		bump(countTunnelDrop)
		return ruraq.Drop
	}

	bump(countTunnelOK)
	return ruraq.Pass
}

// SelectSocket enforces configured UDP+QUIC (RFC 9000) datagram length bounds
// before SO_REUSEPORT dispatch to reject undersized or oversized probes.
func SelectSocket(rp *ruraq.ReusePort) bool {
	cfg := quicConfig[0]
	if cfg.Enabled == 0 {
		bump(countReuseDrop)
		return false
	}
	minLen := cfg.MinLen
	if minLen == 0 {
		minLen = quicMinDatagram
	}
	maxLen := cfg.MaxLen
	if maxLen == 0 {
		maxLen = quicMaxDatagram
	}
	n := uint32(len(rp.Bytes()))
	if n < minLen || n > maxLen {
		bump(countReuseDrop)
		return false
	}
	bump(countReuseOK)
	return true
}

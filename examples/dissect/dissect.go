// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"net/netip"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

const (
	ethHeaderLen   = 14
	vlanTagLen     = 4
	ipv4MinLen     = 20
	ipv6HeaderLen  = 40
	udpHeaderLen   = 8
	vxlanHeaderLen = 8
	greHeaderLen   = 4
	vxlanEncapLen  = ipv4MinLen + udpHeaderLen + vxlanHeaderLen + ethHeaderLen // 50
	greEncapLen    = ipv4MinLen + greHeaderLen                                 // 24
	ethTypeIPv4    = 0x0800
	ethTypeIPv6    = 0x86dd
	ethTypeVLAN    = 0x8100
	ethTypeQinQ    = 0x88a8
	vxlanPort      = 4789
	vxlanFlagI     = 0x08
)

const (
	metricParsed uint32 = iota
	metricRejected
	metricMatched
)

var (
	//ruraq:map bloom
	trustedVNIs = make(map[uint32]struct{}, 1024)
	//ruraq:map percpu
	counters [3]uint64
)

func parseIPv4Flow(l3 []byte, l3Off uint16) (thoff uint16, proto uint8, src, dst netip.AddrPort, ok bool) {
	if len(l3) < ipv4MinLen+4 || l3[0] != 0x45 || l3[6]&0x3f != 0 || l3[7] != 0 {
		return 0, 0, netip.AddrPort{}, netip.AddrPort{}, false
	}
	proto = l3[9]
	if proto != unix.IPPROTO_TCP && proto != unix.IPPROTO_UDP {
		return 0, 0, netip.AddrPort{}, netip.AddrPort{}, false
	}
	var src4, dst4 [4]byte
	copy(src4[:], l3[12:16])
	copy(dst4[:], l3[16:20])
	srcPort := binary.BigEndian.Uint16(l3[20:22])
	dstPort := binary.BigEndian.Uint16(l3[22:24])
	return l3Off + ipv4MinLen, proto,
		netip.AddrPortFrom(netip.AddrFrom4(src4), srcPort),
		netip.AddrPortFrom(netip.AddrFrom4(dst4), dstPort),
		true
}

func parseIPv6Flow(l3 []byte, l3Off uint16) (thoff uint16, proto uint8, src, dst netip.AddrPort, ok bool) {
	if len(l3) < ipv6HeaderLen+4 || l3[0]>>4 != 6 {
		return 0, 0, netip.AddrPort{}, netip.AddrPort{}, false
	}
	proto = l3[6]
	if proto != unix.IPPROTO_TCP && proto != unix.IPPROTO_UDP {
		return 0, 0, netip.AddrPort{}, netip.AddrPort{}, false
	}
	var src6, dst6 [16]byte
	copy(src6[:], l3[8:24])
	copy(dst6[:], l3[24:40])
	srcPort := binary.BigEndian.Uint16(l3[40:42])
	dstPort := binary.BigEndian.Uint16(l3[42:44])
	return l3Off + ipv6HeaderLen, proto,
		netip.AddrPortFrom(netip.AddrFrom16(src6), srcPort),
		netip.AddrPortFrom(netip.AddrFrom16(dst6), dstPort),
		true
}

// Dissect peels up to two 802.1Q/802.1ad VLAN tags, decapsulates authorized
// VXLAN (verified via trustedVNIs BloomFilter) and GRE tunnels, and records
// inner dual-stack IPv4/IPv6 TCP/UDP flow keys via SetFlow.
func Dissect(f *ruraq.FlowDissector) bool {
	pkt := f.Bytes()
	if len(pkt) < ethHeaderLen {
		counters[metricRejected]++
		return false
	}

	ethType := binary.BigEndian.Uint16(pkt[12:14])
	l3Off := uint16(ethHeaderLen)

	// Peel up to two 802.1Q / 802.1ad QinQ VLAN tags.
	if ethType == ethTypeVLAN || ethType == ethTypeQinQ {
		if len(pkt) < ethHeaderLen+vlanTagLen {
			counters[metricRejected]++
			return false
		}
		ethType = binary.BigEndian.Uint16(pkt[16:18])
		l3Off = ethHeaderLen + vlanTagLen
		if ethType == ethTypeVLAN || ethType == ethTypeQinQ {
			if len(pkt) < ethHeaderLen+2*vlanTagLen {
				counters[metricRejected]++
				return false
			}
			ethType = binary.BigEndian.Uint16(pkt[20:22])
			l3Off = ethHeaderLen + 2*vlanTagLen
		}
	}

	// Decapsulate outer IPv4 VXLAN (with BloomFilter VNI authorization) or GRE.
	if ethType == ethTypeIPv4 && l3Off == 14 {
		if len(pkt) < 14+ipv4MinLen || pkt[14] != 0x45 || pkt[20]&0x3f != 0 || pkt[21] != 0 {
			counters[metricRejected]++
			return false
		}
		outerProto := pkt[23]
		if outerProto == unix.IPPROTO_UDP && len(pkt) >= 14+28 && binary.BigEndian.Uint16(pkt[36:38]) == vxlanPort {
			if len(pkt) < 14+vxlanEncapLen || pkt[42]&vxlanFlagI == 0 {
				counters[metricRejected]++
				return false
			}
			vni := uint32(pkt[46])<<16 | uint32(pkt[47])<<8 | uint32(pkt[48])
			if _, trusted := trustedVNIs[vni]; !trusted {
				counters[metricRejected]++
				return false
			}
			counters[metricMatched]++
			l3Off = 14 + vxlanEncapLen
			ethType = binary.BigEndian.Uint16(pkt[62:64])
		} else if outerProto == unix.IPPROTO_GRE {
			if len(pkt) < 14+greEncapLen || pkt[34] != 0 || pkt[35] != 0 {
				counters[metricRejected]++
				return false
			}
			l3Off = 14 + greEncapLen
			ethType = binary.BigEndian.Uint16(pkt[36:38])
		}
	}

	switch ethType {
	case ethTypeIPv4:
		var thoff uint16
		var proto uint8
		var src, dst netip.AddrPort
		var ok bool
		switch l3Off {
		case 14:
			thoff, proto, src, dst, ok = parseIPv4Flow(pkt[14:], 14)
		case 18:
			if len(pkt) >= 18 {
				thoff, proto, src, dst, ok = parseIPv4Flow(pkt[18:], 18)
			}
		case 22:
			if len(pkt) >= 22 {
				thoff, proto, src, dst, ok = parseIPv4Flow(pkt[22:], 22)
			}
		case 38:
			if len(pkt) >= 38 {
				thoff, proto, src, dst, ok = parseIPv4Flow(pkt[38:], 38)
			}
		case 64:
			if len(pkt) >= 64 {
				thoff, proto, src, dst, ok = parseIPv4Flow(pkt[64:], 64)
			}
		}
		if ok {
			f.SetFlow(thoff, proto, src, dst)
			counters[metricParsed]++
			return true
		}
	case ethTypeIPv6:
		var thoff uint16
		var proto uint8
		var src, dst netip.AddrPort
		var ok bool
		switch l3Off {
		case 14:
			thoff, proto, src, dst, ok = parseIPv6Flow(pkt[14:], 14)
		case 22:
			if len(pkt) >= 22 {
				thoff, proto, src, dst, ok = parseIPv6Flow(pkt[22:], 22)
			}
		case 64:
			if len(pkt) >= 64 {
				thoff, proto, src, dst, ok = parseIPv6Flow(pkt[64:], 64)
			}
		}
		if ok {
			f.SetFlow(thoff, proto, src, dst)
			counters[metricParsed]++
			return true
		}
	}

	counters[metricRejected]++
	return false
}

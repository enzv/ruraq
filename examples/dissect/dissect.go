// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"net/netip"
	"net/textproto"
	"unicode/utf8"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

const (
	ethHeaderLen    = 14
	vlanTagLen      = 4
	ipv4MinLen      = 20
	ipv6HeaderLen   = 40
	udpHeaderLen    = 8
	tcpHeaderLen    = 20
	vxlanHeaderLen  = 8
	greHeaderLen    = 4
	vxlanEncapLen   = ipv4MinLen + udpHeaderLen + vxlanHeaderLen + ethHeaderLen // 50
	greEncapLen     = ipv4MinLen + greHeaderLen                                 // 24
	ethTypeIPv4     = 0x0800
	ethTypeIPv6     = 0x86dd
	ethTypeVLAN     = 0x8100
	ethTypeQinQ     = 0x88a8
	vxlanPort       = 4789
	vxlanFlagI      = 0x08
	l7LabelLen      = 7
	l7LabelMaxRunes = 5
	l7TagTruncated  = uint64(0xff) << 56
)

const (
	metricParsed uint32 = iota
	metricRejected
	metricMatched
	metricTagged
)

var (
	//ruraq:map bloom
	trustedVNIs = make(map[uint32]struct{}, 1024)
	//ruraq:map percpu
	counters [4]uint64
)

// trimL7Tag strips leading and trailing ASCII whitespace from a packed L7 flow
// tag (high byte = length 1..7, low 7 bytes = payload) using
// net/textproto.TrimString.
func trimL7Tag(packed uint64) uint64 {
	var in [8]byte
	binary.BigEndian.PutUint64(in[:], packed)
	n := int(in[0])
	if n == 0 || n > l7LabelLen {
		return 0
	}
	trimmed := textproto.TrimString(string(in[1 : 1+n]))
	var out [8]byte
	out[0] = uint8(copy(out[1:], trimmed))
	return binary.BigEndian.Uint64(out[:])
}

// checkL7UTF8 verifies that a trimmed L7 flow tag starts on a UTF-8 rune
// boundary (RuneStart), decodes a valid non-replacement leading rune
// (DecodeRuneInString + ValidRune), and contains no illegal UTF-8 bytes.
func checkL7UTF8(packed uint64) bool {
	var buf [8]byte
	binary.BigEndian.PutUint64(buf[:], packed)
	n := int(buf[0])
	if n == 0 || n > l7LabelLen || !utf8.RuneStart(buf[1]) {
		return false
	}
	s := string(buf[1 : 1+n])
	first, _ := utf8.DecodeRuneInString(s)
	if first == utf8.RuneError || !utf8.ValidRune(first) {
		return false
	}
	var needCont int
	for i := range l7LabelLen {
		if i >= n {
			break
		}
		b := buf[1+i]
		if needCont > 0 {
			if utf8.RuneStart(b) {
				return false
			}
			needCont--
			continue
		}
		if b < utf8.RuneSelf {
			continue
		}
		switch {
		case b >= 0xc2 && b <= 0xdf:
			needCont = 1
		case b >= 0xe0 && b <= 0xef:
			needCont = 2
		case b >= 0xf0 && b <= 0xf4:
			needCont = 3
		default:
			return false
		}
	}
	return needCont == 0
}

// countL7Runes counts UTF-8 runes in a trimmed L7 flow tag using
// unicode/utf8.RuneCountInString.
func countL7Runes(packed uint64) int {
	var buf [8]byte
	binary.BigEndian.PutUint64(buf[:], packed)
	n := int(buf[0])
	if n == 0 || n > l7LabelLen {
		return 0
	}
	return utf8.RuneCountInString(string(buf[1 : 1+n]))
}

// validateL7Label trims ASCII whitespace and validates UTF-8 structure and
// rune count for a 7-byte L7 flow tag.
func validateL7Label(raw [l7LabelLen]byte) (int, bool) {
	var in [8]byte
	in[0] = l7LabelLen
	copy(in[1:], raw[:])
	trimmed := trimL7Tag(binary.BigEndian.Uint64(in[:]))
	if !checkL7UTF8(trimmed) {
		return 0, false
	}
	runes := countL7Runes(trimmed)
	if runes == 0 || runes > l7LabelMaxRunes {
		return 0, false
	}
	return runes, true
}

func readL7Tag(pkt []byte, ethType, l3Off uint16) uint64 {
	var buf [8]byte
	buf[0] = l7LabelLen
	switch ethType {
	case ethTypeIPv4:
		switch l3Off {
		case 14:
			if len(pkt) > 42 && pkt[14] == 0x45 && pkt[20]&0x3f == 0 && pkt[21] == 0 && pkt[23] == unix.IPPROTO_UDP {
				if len(pkt) < 42+l7LabelLen {
					return l7TagTruncated
				}
				copy(buf[1:], pkt[42:42+l7LabelLen])
				return binary.BigEndian.Uint64(buf[:])
			}
		case 38:
			if len(pkt) > 78 && pkt[38] == 0x45 && pkt[44]&0x3f == 0 && pkt[45] == 0 && pkt[47] == unix.IPPROTO_TCP {
				if len(pkt) < 78+l7LabelLen {
					return l7TagTruncated
				}
				copy(buf[1:], pkt[78:78+l7LabelLen])
				return binary.BigEndian.Uint64(buf[:])
			}
		case 64:
			if len(pkt) > 92 && pkt[64] == 0x45 && pkt[70]&0x3f == 0 && pkt[71] == 0 && pkt[73] == unix.IPPROTO_UDP {
				if len(pkt) < 92+l7LabelLen {
					return l7TagTruncated
				}
				copy(buf[1:], pkt[92:92+l7LabelLen])
				return binary.BigEndian.Uint64(buf[:])
			}
		}
	case ethTypeIPv6:
		if l3Off == 22 && len(pkt) > 82 && pkt[22]>>4 == 6 && pkt[28] == unix.IPPROTO_TCP {
			if len(pkt) < 82+l7LabelLen {
				return l7TagTruncated
			}
			copy(buf[1:], pkt[82:82+l7LabelLen])
			return binary.BigEndian.Uint64(buf[:])
		}
	}
	return 0
}

func decapOuter(pkt []byte) uint64 {
	if len(pkt) < ethHeaderLen {
		return 0
	}
	ethType := binary.BigEndian.Uint16(pkt[12:14])
	l3Off := uint16(ethHeaderLen)

	// Peel up to two 802.1Q / 802.1ad QinQ VLAN tags.
	if ethType == ethTypeVLAN || ethType == ethTypeQinQ {
		if len(pkt) < ethHeaderLen+vlanTagLen {
			return 0
		}
		ethType = binary.BigEndian.Uint16(pkt[16:18])
		l3Off = ethHeaderLen + vlanTagLen
		if ethType == ethTypeVLAN || ethType == ethTypeQinQ {
			if len(pkt) < ethHeaderLen+2*vlanTagLen {
				return 0
			}
			ethType = binary.BigEndian.Uint16(pkt[20:22])
			l3Off = ethHeaderLen + 2*vlanTagLen
		}
	}

	// Decapsulate outer IPv4 VXLAN (with BloomFilter VNI authorization) or GRE.
	if ethType == ethTypeIPv4 && l3Off == 14 {
		if len(pkt) < 14+ipv4MinLen || pkt[14] != 0x45 || pkt[20]&0x3f != 0 || pkt[21] != 0 {
			return 0
		}
		outerProto := pkt[23]
		if outerProto == unix.IPPROTO_UDP && len(pkt) >= 14+28 && binary.BigEndian.Uint16(pkt[36:38]) == vxlanPort {
			if len(pkt) < 14+vxlanEncapLen || pkt[42]&vxlanFlagI == 0 {
				return 0
			}
			vni := uint32(pkt[46])<<16 | uint32(pkt[47])<<8 | uint32(pkt[48])
			if _, trusted := trustedVNIs[vni]; !trusted {
				return 0
			}
			ethType = binary.BigEndian.Uint16(pkt[62:64])
			l3Off = 14 + vxlanEncapLen
			return 1<<33 | 1<<32 | uint64(ethType)<<16 | uint64(l3Off)
		} else if outerProto == unix.IPPROTO_GRE {
			if len(pkt) < 14+greEncapLen || pkt[34] != 0 || pkt[35] != 0 {
				return 0
			}
			ethType = binary.BigEndian.Uint16(pkt[36:38])
			l3Off = 14 + greEncapLen
		}
	}
	return 1<<32 | uint64(ethType)<<16 | uint64(l3Off)
}

type ipv4Flow struct {
	thoff   uint16
	proto   uint8
	src     [4]byte
	dst     [4]byte
	srcPort uint16
	dstPort uint16
}

type ipv6Flow struct {
	thoff   uint16
	proto   uint8
	src     [16]byte
	dst     [16]byte
	srcPort uint16
	dstPort uint16
}

func parseIPv4At(pkt []byte, l3Off uint16) (flow ipv4Flow, ok bool) {
	var hdr [ipv4MinLen + 4]byte
	switch l3Off {
	case 14:
		if len(pkt) < 14+ipv4MinLen+4 {
			return flow, false
		}
		copy(hdr[:], pkt[14:14+ipv4MinLen+4])
	case 18:
		if len(pkt) < 18+ipv4MinLen+4 {
			return flow, false
		}
		copy(hdr[:], pkt[18:18+ipv4MinLen+4])
	case 22:
		if len(pkt) < 22+ipv4MinLen+4 {
			return flow, false
		}
		copy(hdr[:], pkt[22:22+ipv4MinLen+4])
	case 38:
		if len(pkt) < 38+ipv4MinLen+4 {
			return flow, false
		}
		copy(hdr[:], pkt[38:38+ipv4MinLen+4])
	case 64:
		if len(pkt) < 64+ipv4MinLen+4 {
			return flow, false
		}
		copy(hdr[:], pkt[64:64+ipv4MinLen+4])
	default:
		return flow, false
	}
	if hdr[0] != 0x45 || hdr[6]&0x3f != 0 || hdr[7] != 0 {
		return flow, false
	}
	proto := hdr[9]
	if proto != unix.IPPROTO_TCP && proto != unix.IPPROTO_UDP {
		return flow, false
	}
	flow.thoff = l3Off + ipv4MinLen
	flow.proto = proto
	flow.src = [4]byte{hdr[12], hdr[13], hdr[14], hdr[15]}
	flow.dst = [4]byte{hdr[16], hdr[17], hdr[18], hdr[19]}
	flow.srcPort = binary.BigEndian.Uint16(hdr[20:22])
	flow.dstPort = binary.BigEndian.Uint16(hdr[22:24])
	return flow, true
}

func parseIPv6At(pkt []byte, l3Off uint16) (flow ipv6Flow, ok bool) {
	var hdr [ipv6HeaderLen + 4]byte
	switch l3Off {
	case 14:
		if len(pkt) < 14+ipv6HeaderLen+4 {
			return flow, false
		}
		copy(hdr[:], pkt[14:14+ipv6HeaderLen+4])
	case 22:
		if len(pkt) < 22+ipv6HeaderLen+4 {
			return flow, false
		}
		copy(hdr[:], pkt[22:22+ipv6HeaderLen+4])
	case 64:
		if len(pkt) < 64+ipv6HeaderLen+4 {
			return flow, false
		}
		copy(hdr[:], pkt[64:64+ipv6HeaderLen+4])
	default:
		return flow, false
	}
	if hdr[0]>>4 != 6 {
		return flow, false
	}
	proto := hdr[6]
	if proto != unix.IPPROTO_TCP && proto != unix.IPPROTO_UDP {
		return flow, false
	}
	flow.src = [16]byte{
		hdr[8], hdr[9], hdr[10], hdr[11], hdr[12], hdr[13], hdr[14], hdr[15],
		hdr[16], hdr[17], hdr[18], hdr[19], hdr[20], hdr[21], hdr[22], hdr[23],
	}
	flow.dst = [16]byte{
		hdr[24], hdr[25], hdr[26], hdr[27], hdr[28], hdr[29], hdr[30], hdr[31],
		hdr[32], hdr[33], hdr[34], hdr[35], hdr[36], hdr[37], hdr[38], hdr[39],
	}
	flow.thoff = l3Off + ipv6HeaderLen
	flow.proto = proto
	flow.srcPort = binary.BigEndian.Uint16(hdr[40:42])
	flow.dstPort = binary.BigEndian.Uint16(hdr[42:44])
	return flow, true
}

// Dissect peels up to two 802.1Q/802.1ad VLAN tags, decapsulates authorized
// VXLAN (verified via trustedVNIs BloomFilter) and GRE tunnels, validates any
// optional L7 flow label with net/textproto and unicode/utf8, and records
// inner dual-stack IPv4/IPv6 TCP/UDP flow keys via SetFlow.
func Dissect(f *ruraq.FlowDissector) bool {
	pkt := f.Bytes()
	outer := decapOuter(pkt)
	if outer&(1<<32) == 0 {
		counters[metricRejected]++
		return false
	}
	if outer&(1<<33) != 0 {
		counters[metricMatched]++
	}
	ethType := uint16(outer >> 16)
	l3Off := uint16(outer)

	if rawTag := readL7Tag(pkt, ethType, l3Off); rawTag != 0 {
		if rawTag == l7TagTruncated {
			counters[metricRejected]++
			return false
		}
		trimmed := trimL7Tag(rawTag)
		if !checkL7UTF8(trimmed) {
			counters[metricRejected]++
			return false
		}
		runes := countL7Runes(trimmed)
		if runes == 0 || runes > l7LabelMaxRunes {
			counters[metricRejected]++
			return false
		}
		counters[metricTagged]++
	}

	switch ethType {
	case ethTypeIPv4:
		v4, ok := parseIPv4At(pkt, l3Off)
		if !ok {
			counters[metricRejected]++
			return false
		}
		f.SetFlow(v4.thoff, v4.proto,
			netip.AddrPortFrom(netip.AddrFrom4(v4.src), v4.srcPort),
			netip.AddrPortFrom(netip.AddrFrom4(v4.dst), v4.dstPort))
		counters[metricParsed]++
		return true
	case ethTypeIPv6:
		v6, ok := parseIPv6At(pkt, l3Off)
		if !ok {
			counters[metricRejected]++
			return false
		}
		f.SetFlow(v6.thoff, v6.proto,
			netip.AddrPortFrom(netip.AddrFrom16(v6.src), v6.srcPort),
			netip.AddrPortFrom(netip.AddrFrom16(v6.dst), v6.dstPort))
		counters[metricParsed]++
		return true
	}

	counters[metricRejected]++
	return false
}

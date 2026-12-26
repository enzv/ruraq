// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"net/netip"
	"ruraq.dev"
)

func parseAddr(pkt []byte) (netip.Addr, uint32, bool) {
	if len(pkt) < 4 {
		return netip.Addr{}, 0, false
	}
	return netip.AddrFrom4([4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}), uint32(len(pkt)), true
}

func Entry(p *ruraq.XDP) ruraq.Verdict {
	addr, n, ok := parseAddr(p.Bytes())
	if !ok || !addr.Is4() || n == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

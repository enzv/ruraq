// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"net/netip"

	"ruraq.dev"
)

var stdlibPrefix = netip.MustParsePrefix("10.1.2.3/8")

func StdlibPrefixValid(_ *ruraq.XDP) ruraq.Verdict {
	address := netip.MustParseAddr("10.2.3.4")
	endpoint := netip.MustParseAddrPort("[2001:db8::1]:9000")
	prefix := netip.PrefixFrom(address, 12)
	if prefix.IsValid() && prefix.Bits() == 12 && stdlibPrefix.Masked().Contains(prefix.Addr()) &&
		endpoint.Port() == 9000 && netip.MustParsePrefix("2001:db8::/32").Contains(endpoint.Addr()) {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func StdlibPrefixInvalid(_ *ruraq.Tracepoint) {
	_ = netip.MustParsePrefix("invalid")
}

func stdlibDynamicPrefix(value string) {
	_ = netip.MustParsePrefix(value)
}

func StdlibPrefixDynamic(_ *ruraq.Tracepoint) {
	stdlibDynamicPrefix("::/0")
}

func StdlibAuditNetipOps(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	ip := [4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}
	port := binary.BigEndian.Uint16(pkt[4:6])
	ap := netip.AddrPortFrom(netip.AddrFrom4(ip), port)
	pref := netip.PrefixFrom(ap.Addr(), 24)
	var flags uint32
	if ap.IsValid() && ap.Addr().Is4() {
		flags |= 1
	}
	if pref.IsValid() && pref.Bits() == 24 {
		flags |= 2
	}
	binary.LittleEndian.PutUint32(pkt[8:12], flags)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(ap.Port()))
	return ruraq.Pass
}

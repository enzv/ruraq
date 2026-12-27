// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"errors"
	"io"
	"net/netip"
	"syscall"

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

func CheckErrorsAndNetip(_ *ruraq.Syscall) error {
	var e error = syscall.Errno(0)
	if e == nil {
		return syscall.EIO
	}
	if !errors.Is(e, syscall.Errno(0)) {
		return syscall.EIO
	}
	if errors.Is(syscall.ENOENT, syscall.EAGAIN) {
		return syscall.EIO
	}
	if !errors.Is(io.ErrShortWrite, io.ErrShortWrite) {
		return syscall.EIO
	}
	a4 := netip.AddrFrom4([4]byte{127, 0, 0, 1})
	if !a4.IsValid() || !a4.Is4() || a4.Is6() || a4.Is4In6() {
		return syscall.EIO
	}
	mapped := netip.AddrFrom16([16]byte{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 127, 0, 0, 1})
	if !mapped.IsValid() || !mapped.Is6() || !mapped.Is4In6() {
		return syscall.EIO
	}
	unmapped := mapped.Unmap()
	if !unmapped.Is4() || unmapped.Is4In6() {
		return syscall.EIO
	}
	var zero netip.AddrPort
	if zero.IsValid() || zero.Port() != 0 {
		return syscall.EIO
	}
	ap := netip.AddrPortFrom(a4, 9000)
	if !ap.IsValid() || ap.Port() != 9000 || !ap.Addr().Is4() {
		return syscall.EIO
	}
	return nil
}

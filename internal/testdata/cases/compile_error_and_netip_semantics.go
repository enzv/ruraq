// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package p

import (
	"errors"
	"io"
	"net/netip"
	"syscall"

	"ruraq.dev"
)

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

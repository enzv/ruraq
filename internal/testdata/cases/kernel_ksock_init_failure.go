// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package initfail

import (
	"errors"
	"net"
	"net/netip"
	"sync/atomic"
	"syscall"

	"ruraq.dev"
)

var Transport atomic.Pointer[net.UDPConn]

func InvalidAddr(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err == nil {
		s.Close()
		return syscall.EIO
	}
	if !errors.Is(err, syscall.EINVAL) {
		return syscall.EIO
	}
	// Ensure slot remains empty.
	s2 := Transport.Load()
	if s2 != nil {
		s2.Close()
		return syscall.EIO
	}
	return nil
}

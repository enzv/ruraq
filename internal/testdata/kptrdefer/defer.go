// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package kptrdefer

import (
	"net"
	"net/netip"
	"sync/atomic"
	"syscall"

	"ruraq.dev"
)

var (
	TargetPort uint16 = 0
	Transport  atomic.Pointer[net.UDPConn]
)

func Setup(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), TargetPort)
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	Transport.Store(s)
	return nil
}

func EarlyReturnAndLIFO(_ *ruraq.Syscall) error {
	s1 := Transport.Load()
	if s1 == nil {
		return syscall.EIO
	}
	defer s1.Close()
	s2 := Transport.Load()
	if s2 == nil {
		return syscall.EIO
	}
	defer s2.Close()
	var buf [4]byte
	buf[0] = 0xab
	if _, err := s2.Write(buf[:]); err != nil {
		return syscall.EIO
	}
	return nil
}

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package kptrglobal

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

func CheckEmpty(_ *ruraq.Syscall) error {
	s := Transport.Load()
	if s != nil {
		s.Close()
		return syscall.EIO
	}
	return nil
}

func InitAndVerify(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), TargetPort)
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	Transport.Store(s)
	a := Transport.Load()
	if a == nil {
		return syscall.EIO
	}
	defer a.Close()
	return nil
}

func ClearSlot(_ *ruraq.Syscall) error {
	Transport.Store(nil)
	return nil
}

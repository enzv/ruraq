// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"errors"
	"io"
	"net"
	"net/netip"
	"sync/atomic"
	"syscall"

	"ruraq.dev"
)

var (
	KsockWrSock   atomic.Pointer[net.UDPConn]
	KsockFailSock atomic.Pointer[net.UDPConn]
	KsockEmptyPort         uint16 = 0
	KsockUDP4Port          uint16 = 0
	KsockUDP4Sock     atomic.Pointer[net.UDPConn]
	KsockUDP6Port          uint16 = 0
	KsockUDP6Sock     atomic.Pointer[net.UDPConn]
	KptrSwapPort           uint16 = 0
	KptrSwapSock      atomic.Pointer[net.UDPConn]
)

func SendViaWriter(_ *ruraq.Syscall) error {
	s := KsockWrSock.Load()
	if s == nil {
		return syscall.EIO
	}
	defer s.Close()
	var w io.Writer = s
	if _, err := io.WriteString(w, "ready"); err != nil {
		return syscall.EIO
	}
	var buf [8]byte
	if _, err := w.Write(buf[:]); err != nil {
		return syscall.EIO
	}
	return nil
}

func KsockInvalidAddr(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err == nil {
		s.Close()
		return syscall.EIO
	}
	if !errors.Is(err, syscall.EINVAL) {
		return syscall.EIO
	}
	s2 := KsockFailSock.Load()
	if s2 != nil {
		s2.Close()
		return syscall.EIO
	}
	return nil
}

func KsockSendEmpty(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockEmptyPort)
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	defer s.Close()
	n, err := s.Write(nil)
	if err != nil {
		return syscall.EIO
	}
	if n != 0 {
		return syscall.EIO
	}
	return nil
}

func ksockUDP4Export(payload []byte) error {
	socket := KsockUDP4Sock.Load()
	if socket == nil {
		return syscall.ENOENT
	}
	defer socket.Close()
	_, err := socket.Write(payload)
	return err
}

func RunUDP4(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockUDP4Port)
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	KsockUDP4Sock.Store(s)
	var payload [8]byte
	binary.BigEndian.PutUint64(payload[:], 0x0102030405060708)
	if err := ksockUDP4Export(payload[:]); err != nil {
		return syscall.EIO
	}
	return nil
}

func RunUDP6(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom16([16]byte{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}), KsockUDP6Port)
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	defer s.Close()
	var payload [4]byte
	payload[0] = 0xde
	payload[1] = 0xad
	payload[2] = 0xbe
	payload[3] = 0xef
	n, err := s.Write(payload[:])
	if err != nil || n != 4 {
		return syscall.EIO
	}
	return nil
}

func SwapLifecycle(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KptrSwapPort)
	s1, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	old1 := KptrSwapSock.Swap(s1)
	if old1 != nil {
		old1.Close()
		return syscall.EIO
	}
	s2, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	old2 := KptrSwapSock.Swap(s2)
	if old2 == nil {
		return syscall.EIO
	}
	old2.Close()
	old3 := KptrSwapSock.Swap(nil)
	if old3 == nil {
		return syscall.EIO
	}
	old3.Close()
	return nil
}

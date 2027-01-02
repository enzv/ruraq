// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"log/slog"
	"net"
	"net/netip"
	"os"
	"sync/atomic"
	"syscall"
	"time"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

// KsockPorts holds load-time UDP target ports in a single shared .rodata
// variable so every entry in ksock.go shares an identical .rodata layout.
type KsockPorts struct {
	UDP4   uint16
	Empty  uint16
	LSM1   uint16
	LSM2   uint16
	Pin    uint16
	Global uint16
	Defer    uint16
	Swap     uint16
	SlogJSON uint16
	SlogText uint16
}

var (
	KsockCfg          = KsockPorts{LSM1: 9000, LSM2: 9001}
	KsockUDP4Sock     atomic.Pointer[net.UDPConn]
	KptrSwapSock      atomic.Pointer[net.UDPConn]
	KsockLSMSock      atomic.Pointer[net.UDPConn]
	KsockPinSock      atomic.Pointer[net.UDPConn]
	KptrGlobalSock    atomic.Pointer[net.UDPConn]
	KptrDeferSock     atomic.Pointer[net.UDPConn]
	KsockSlogJSONSock atomic.Pointer[net.UDPConn]
	KsockSlogTextSock atomic.Pointer[net.UDPConn]
)

func KsockSendEmpty(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockCfg.Empty)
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
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockCfg.UDP4)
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

func SwapLifecycle(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockCfg.Swap)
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

func ksockLSMExport(payload []byte) error {
	socket := KsockLSMSock.Load()
	if socket == nil {
		return syscall.ENOENT
	}
	defer socket.Close()
	_, err := socket.Write(payload)
	return err
}

func KsockLSMInit1(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockCfg.LSM1)
	socket, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	KsockLSMSock.Store(socket)
	return nil
}

func KsockLSMInit2(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockCfg.LSM2)
	socket, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	KsockLSMSock.Store(socket)
	return nil
}

func KsockLSMDisable(_ *ruraq.Syscall) error {
	KsockLSMSock.Store(nil)
	return nil
}

//ruraq:section lsm.s/socket_bind
func KsockLSMAuditBind(ctx *ruraq.Socket, _ *unix.RawSockaddr, _ int32, previous int32) error {
	var payload [20]byte
	binary.BigEndian.PutUint64(payload[0:8], uint64(time.Since(time.Now())))
	binary.BigEndian.PutUint32(payload[8:12], uint32(os.Getpid()))
	binary.BigEndian.PutUint32(payload[12:16], uint32(os.Getuid()))
	binary.BigEndian.PutUint32(payload[16:20], uint32(previous))
	ksockLSMExport(payload[:])
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}

func ksockPinExport(payload []byte) error {
	socket := KsockPinSock.Load()
	if socket == nil {
		return syscall.ENOENT
	}
	defer socket.Close()
	_, err := socket.Write(payload)
	return err
}

func KsockPinInit(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockCfg.Pin)
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	KsockPinSock.Store(s)
	return nil
}

//ruraq:section lsm.s/socket_bind
func KsockPinAuditBind(ctx *ruraq.Socket, _ *unix.RawSockaddr, _ int32, previous int32) error {
	var payload [20]byte
	binary.BigEndian.PutUint64(payload[0:8], uint64(time.Since(time.Now())))
	binary.BigEndian.PutUint32(payload[8:12], uint32(os.Getpid()))
	binary.BigEndian.PutUint32(payload[12:16], uint32(os.Getuid()))
	binary.BigEndian.PutUint32(payload[16:20], uint32(previous))
	ksockPinExport(payload[:])
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}

func KptrGlobalCheckEmpty(_ *ruraq.Syscall) error {
	s := KptrGlobalSock.Load()
	if s != nil {
		s.Close()
		return syscall.EIO
	}
	return nil
}

func KptrGlobalInitAndVerify(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockCfg.Global)
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	KptrGlobalSock.Store(s)
	a := KptrGlobalSock.Load()
	if a == nil {
		return syscall.EIO
	}
	defer a.Close()
	return nil
}

func KptrGlobalClearSlot(_ *ruraq.Syscall) error {
	KptrGlobalSock.Store(nil)
	return nil
}

func KptrDeferSetup(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockCfg.Defer)
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	KptrDeferSock.Store(s)
	return nil
}

func KptrDeferEarlyReturnAndLIFO(_ *ruraq.Syscall) error {
	s1 := KptrDeferSock.Load()
	if s1 == nil {
		return syscall.EIO
	}
	defer s1.Close()
	s2 := KptrDeferSock.Load()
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

func KsockSlogJSONSetup(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockCfg.SlogJSON)
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	KsockSlogJSONSock.Store(s)
	return nil
}

func KsockSlogJSONExport(_ *ruraq.Syscall) error {
	sock := KsockSlogJSONSock.Load()
	if sock == nil {
		return syscall.ENOENT
	}
	h := slog.NewJSONHandler(sock, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelWarn, "bind", 0)
	err := h.Handle(nil, r)
	sock.Close()
	if err != nil {
		return syscall.EIO
	}
	return nil
}

func KsockSlogTextSetup(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), KsockCfg.SlogText)
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	KsockSlogTextSock.Store(s)
	return nil
}

func KsockSlogTextExport(_ *ruraq.Syscall) error {
	sock := KsockSlogTextSock.Load()
	if sock == nil {
		return syscall.ENOENT
	}
	h := slog.NewTextHandler(sock, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelInfo, "event", 0)
	err := h.Handle(nil, r)
	sock.Close()
	if err != nil {
		return syscall.EIO
	}
	return nil
}

type KsockSetupDestination struct {
	IP   [4]byte
	Port uint16
}

type KsockSetupSlot struct {
	Conn atomic.Pointer[net.UDPConn]
}

var (
	KsockSetupDst  [1]KsockSetupDestination
	KsockSetupSock [1]KsockSetupSlot
)

func KsockSetupReturnErr(_ *ruraq.Syscall) error {
	dst := KsockSetupDst[0]
	var addr netip.AddrPort
	if dst.Port != 0 {
		addr = netip.AddrPortFrom(netip.AddrFrom4(dst.IP), dst.Port)
	}
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return err
	}
	if old := KsockSetupSock[0].Conn.Swap(conn); old != nil {
		old.Close()
	}
	return nil
}

func KsockSetupSend(_ *ruraq.Syscall) error {
	conn := KsockSetupSock[0].Conn.Load()
	if conn == nil {
		return syscall.ENOENT
	}
	defer conn.Close()
	var payload [4]byte
	payload[0], payload[1], payload[2], payload[3] = 'p', 'i', 'n', 'g'
	if _, err := conn.Write(payload[:]); err != nil {
		return syscall.EIO
	}
	return nil
}

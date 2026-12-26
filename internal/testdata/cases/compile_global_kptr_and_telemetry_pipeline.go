// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package telemetry

import (
	"encoding/binary"
	"net"
	"net/netip"
	"os"
	"sync/atomic"
	"syscall"
	"time"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

var Transport atomic.Pointer[net.UDPConn]

func Configure(addr netip.AddrPort) error {
	socket, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return err
	}
	Transport.Store(socket)
	return nil
}

func Export(payload []byte) error {
	socket := Transport.Load()
	if socket == nil {
		return syscall.ENOENT
	}
	defer socket.Close()

	_, err := socket.Write(payload)
	return err
}

func InitTransport(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(
		netip.AddrFrom4([4]byte{192, 0, 2, 10}), 9000,
	)
	if err := Configure(addr); err != nil {
		return syscall.EIO
	}
	return nil
}

func DisableTransport(_ *ruraq.Syscall) error {
	Transport.Store(nil)
	return nil
}

//ruraq:section lsm.s/socket_bind
func AuditBind(ctx *ruraq.Socket, _ *unix.RawSockaddr, _ int32, previous int32) error {
	var payload [20]byte
	binary.BigEndian.PutUint64(payload[0:8], uint64(time.Since(time.Now())))
	binary.BigEndian.PutUint32(payload[8:12], uint32(os.Getpid()))
	binary.BigEndian.PutUint32(payload[12:16], uint32(os.Getuid()))
	binary.BigEndian.PutUint32(payload[16:20], uint32(previous))
	_ = Export(payload[:])
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	return nil
}

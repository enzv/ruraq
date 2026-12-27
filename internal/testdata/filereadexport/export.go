// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package filereadexport

import (
	"encoding/binary"
	"net"
	"net/netip"
	"sync/atomic"
	"syscall"

	"ruraq.dev"
)

var (
	TargetPort uint16 = 0
	TrailerOff int64  = 0
	TrailerTag uint64 = 0
	Transport  atomic.Pointer[net.UDPConn]
)

func InitTransport(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom4([4]byte{127, 0, 0, 1}), TargetPort)
	sock, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	Transport.Store(sock)
	return nil
}

func Export(payload []byte) error {
	sock := Transport.Load()
	if sock == nil {
		return syscall.ENOENT
	}
	defer sock.Close()
	_, err := sock.Write(payload)
	return err
}

//ruraq:section lsm.s/bprm_check_security
func AuditExec(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var tag [8]byte
	n, err := bprm.ReadAt(tag[:], TrailerOff)
	if err == nil && n == 8 && binary.LittleEndian.Uint64(tag[:]) == TrailerTag {
		_ = Export(tag[:])
	}
	return nil
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mixed

import (
	"net"
	"sync/atomic"
	"syscall"

	"ruraq.dev"
)

var Transport atomic.Pointer[net.UDPConn]

func exportBytes(p []byte) error {
	sock := Transport.Load()
	if sock == nil {
		return syscall.ENOENT
	}
	defer sock.Close()
	_, err := sock.Write(p)
	return err
}

//ruraq:section lsm.s/bprm_check_security
func FileAndSocket(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var magic [4]byte
	if _, err := bprm.ReadAt(magic[:], 0); err != nil {
		return nil
	}
	sock := Transport.Load()
	if sock == nil {
		return nil
	}
	_, _ = sock.Write(magic[:])
	sock.Close()
	_ = exportBytes(magic[:])
	return nil
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package p

import (
	"io"
	"net"
	"sync/atomic"
	"syscall"

	"ruraq.dev"
)

var Transport atomic.Pointer[net.UDPConn]

func SendViaWriter(_ *ruraq.Syscall) error {
	s := Transport.Load()
	if s == nil {
		return syscall.EIO
	}
	defer s.Close()
	var w io.Writer = s
 if _,err:=io.WriteString(w,"ready");err!=nil{return syscall.EIO}
 
	var buf [8]byte
	if _, err := w.Write(buf[:]); err != nil {
		return syscall.EIO
	}
	return nil
}

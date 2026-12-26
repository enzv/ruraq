// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package p

import (
	"errors"
	"io"
	"os"
	"syscall"

	"ruraq.dev"
)

func Allow(*ruraq.Syscall) error { return nil }
func Deny(*ruraq.Syscall) error  { return syscall.EACCES }
func Variable(ctx *ruraq.Syscall) error {
	e := syscall.Errno(syscall.EACCES)
	if os.Getpid() == 1 {
		e = syscall.EPERM
	}
	return e
}
func Bad(*ruraq.Syscall) error { return errors.New("denied") }
func Mixed(ctx *ruraq.Syscall) error {
	var result error = syscall.EACCES
	if os.Getpid() == 1 {
		result = io.EOF
	}
	return result
}
func Observe(ctx *ruraq.Tracepoint) {
	if os.Getpid() == 1 {
		return
	}
	println("observed")
}

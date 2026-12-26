// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package policy

import (
	"io"
	"syscall"

	"ruraq.dev"
)

//ruraq:section lsm.s/bprm_check_security
func Inspect(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var buf [8]byte
	n, err := bprm.ReadAt(buf[:], 1<<33)
	if err == io.EOF || err == syscall.EINVAL || err == syscall.EFAULT || err == io.ErrShortWrite {
		return nil
	}
	if n > 0 && buf[0] == 0x7f {
		return nil
	}
	return nil
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package repeated

import (
	"ruraq.dev"
	"syscall"
)

var Hits [4]uint64

//ruraq:section lsm.s/bprm_check_security
func CheckRepeated(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	r := bprm
	var a [4]byte
	var b [4]byte
	n1, err1 := r.ReadAt(a[:], 0)
	n2, err2 := r.ReadAt(b[:], 0)
	if err1 == nil && err2 == nil && n1 == 4 && n2 == 4 && a == b {
		Hits[0]++
	}
	return nil
}

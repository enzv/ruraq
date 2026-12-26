// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package pagebound

import (
	"encoding/binary"
	"syscall"

	"ruraq.dev"
)

var Results [4]uint64

//ruraq:section lsm.s/bprm_check_security
func CheckPageBoundary(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var buf [16]byte
	n, err := bprm.ReadAt(buf[:], 4088)
	if err == nil && n == 16 {
		Results[0] = binary.LittleEndian.Uint64(buf[:8])
		Results[1] = binary.LittleEndian.Uint64(buf[8:16])
		Results[2] = 1
	}
	return nil
}

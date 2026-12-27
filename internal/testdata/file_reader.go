// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"io"
	"net"
	"sync/atomic"
	"syscall"

	"ruraq.dev"
)

var (
	FileMixSock atomic.Pointer[net.UDPConn]
	FilePageRes  [4]uint64
	FileRepHits         [4]uint64
	FileReadTrailerOff       int64 = 0
	FileReadResults          [4]uint64
	FileEOFPartialOff        int64 = 0
	FileEOFExactOff          int64 = 0
	FileEOFPastOff           int64 = 0
	FileEOFResults           [4]uint64
	FileOffset64High         int64 = 0
	FileOff64Res      [4]uint64
	ExecDenyOff              int64  = 0
	ExecAllowOff             int64  = 0
	ExecDenyTag              uint64 = 0
	ExecAllowTag             uint64 = 0
	ExecCounts        [4]uint64
)

//ruraq:section lsm.s/bprm_check_security
func FileReaderInspect64(bprm *ruraq.BinaryParameters, previous int32) error {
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

func fileReaderExportBytes(p []byte) error {
	sock := FileMixSock.Load()
	if sock == nil {
		return syscall.ENOENT
	}
	defer sock.Close()
	_, err := sock.Write(p)
	return err
}

//ruraq:section lsm.s/bprm_check_security
func FileReaderAndSocket(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var magic [4]byte
	if _, err := bprm.ReadAt(magic[:], 0); err != nil {
		return nil
	}
	sock := FileMixSock.Load()
	if sock == nil {
		return nil
	}
	_, _ = sock.Write(magic[:])
	sock.Close()
	_ = fileReaderExportBytes(magic[:])
	return nil
}

//ruraq:section lsm.s/bprm_check_security
func CheckPageBoundary(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var buf [16]byte
	n, err := bprm.ReadAt(buf[:], 4088)
	if err == nil && n == 16 {
		FilePageRes[0] = binary.LittleEndian.Uint64(buf[:8])
		FilePageRes[1] = binary.LittleEndian.Uint64(buf[8:16])
		FilePageRes[2] = 1
	}
	return nil
}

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
		FileRepHits[0]++
	}
	return nil
}

//ruraq:section lsm.s/bprm_check_security
func CheckRead(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	r := bprm
	var hdr [4]byte
	n0, err0 := r.ReadAt(hdr[:], 0)
	if err0 != nil || n0 != 4 {
		return nil
	}
	var tail [8]byte
	n1, err1 := r.ReadAt(tail[:], FileReadTrailerOff)
	if err1 != nil || n1 != 8 {
		return nil
	}
	var empty [0]byte
	nZero, errZero := r.ReadAt(empty[:], 0)
	nNeg, errNeg := r.ReadAt(hdr[:], -1)
	if nZero == 0 && errZero == nil && nNeg == 0 && errNeg == syscall.EINVAL {
		FileReadResults[0] = uint64(binary.LittleEndian.Uint32(hdr[:]))
		FileReadResults[1] = binary.LittleEndian.Uint64(tail[:])
		FileReadResults[2] = 1
	}
	_ = io.EOF
	return nil
}

//ruraq:section lsm.s/bprm_check_security
func CheckEOF(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	r := bprm
	var buf [8]byte
	nPart, errPart := r.ReadAt(buf[:], FileEOFPartialOff)
	nExact, errExact := r.ReadAt(buf[:], FileEOFExactOff)
	nPast, errPast := r.ReadAt(buf[:], FileEOFPastOff)

	if nPart == 4 && errPart == io.EOF &&
		nExact == 0 && errExact == io.EOF &&
		nPast == 0 && errPast == io.EOF {
		FileEOFResults[0] = uint64(binary.LittleEndian.Uint32(buf[:4]))
		FileEOFResults[1] = 1
	}
	return nil
}

//ruraq:section lsm.s/bprm_check_security
func CheckOffset64(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var buf [8]byte
	n, err := bprm.ReadAt(buf[:], FileOffset64High)
	if err == nil && n == 8 {
		FileOff64Res[0] = binary.LittleEndian.Uint64(buf[:])
		FileOff64Res[1] = 1
	}
	return nil
}

//ruraq:section lsm.s/bprm_check_security
func GateExec(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var tag [8]byte
	n, err := bprm.ReadAt(tag[:], ExecDenyOff)
	if err == nil && n == 8 {
		v := binary.LittleEndian.Uint64(tag[:])
		if v == ExecDenyTag {
			ExecCounts[0] = 1
			return syscall.EACCES
		}
	}
	n2, err2 := bprm.ReadAt(tag[:], ExecAllowOff)
	if err2 == nil && n2 == 8 {
		v := binary.LittleEndian.Uint64(tag[:])
		if v == ExecAllowTag {
			ExecCounts[1] = 1
		}
	}
	return nil
}

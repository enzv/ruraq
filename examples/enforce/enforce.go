// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"errors"
	"io"
	"os"
	"strings"
	"structs"
	"syscall"
	"unicode"

	"ruraq.dev"
)

const (
	policyAllow    uint8 = 0
	policyRestrict uint8 = 1
	policyDeny     uint8 = 2

	binaryKindOther  uint8 = 0
	binaryKindELF    uint8 = 1
	binaryKindScript uint8 = 2

	alertExecDenied     uint8 = 1
	alertMmapNullPage   uint8 = 2
	alertMmapRestricted uint8 = 3

	minSafeMmapAddr       uint64 = 65536
	maxRestrictedMmapAddr uint64 = 0x0000_7fff_0000_0000

	elfMagic      = "\x7fELF"
	commBinSuffix = ".bin"
)

// AuditAlert is emitted over the ring buffer when VerifyBinary or GuardMmap
// blocks an execution or memory mapping.
type AuditAlert struct {
	_      structs.HostLayout
	Addr   uint64
	PID    uint32
	Reason uint8
	Kind   uint8
	Pad    [2]byte
	Comm   [16]byte
	Digest [32]byte
}

type shaWords struct {
	W [16]uint32
}

type shaState struct {
	H [8]uint32
}

var (
	digestPolicy                   = make(map[[32]byte]uint8, 256)
	commPolicy                     = make(map[[16]byte]uint8, 256)
	taskTrust                      = make(map[*ruraq.Task]uint8)
	alerts       chan<- AuditAlert = make(chan AuditAlert, 4096)
	//ruraq:map percpu
	alertScratch [1]AuditAlert
	//ruraq:map percpu
	shaW [1]shaWords
	//ruraq:map percpu
	shaH [1]shaState
)

//go:noinline
func classifyHeader(hdr *[64]byte, n int) uint8 {
	if n >= 4 &&
		hdr[0] == elfMagic[0] && hdr[1] == elfMagic[1] &&
		hdr[2] == elfMagic[2] && hdr[3] == elfMagic[3] {
		return binaryKindELF
	}
	if n >= 2 && hdr[0] == '#' && hdr[1] == '!' {
		return binaryKindScript
	}
	return binaryKindOther
}

var sha256K = [64]uint32{
	0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
	0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
	0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
	0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
	0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
	0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
	0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
	0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
}

//go:noinline
func hashInitBlock(hdr *[64]byte) {
	hs := &shaH[0]
	hs.H[0] = 0x6a09e667
	hs.H[1] = 0xbb67ae85
	hs.H[2] = 0x3c6ef372
	hs.H[3] = 0xa54ff53a
	hs.H[4] = 0x510e527f
	hs.H[5] = 0x9b05688c
	hs.H[6] = 0x1f83d9ab
	hs.H[7] = 0x5be0cd19
	w := &shaW[0]
	for i := range 16 {
		w.W[i] = uint32(hdr[i*4])<<24 | uint32(hdr[i*4+1])<<16 | uint32(hdr[i*4+2])<<8 | uint32(hdr[i*4+3])
	}
}

//go:noinline
func hashPadBlock() {
	w := &shaW[0]
	for i := range 16 {
		w.W[i] = 0
	}
	w.W[0] = 0x80000000
	w.W[15] = 64 * 8
}

//go:noinline
func hashCompressBlock() {
	w := &shaW[0]
	hs := &shaH[0]
	a := hs.H[0]
	b := hs.H[1]
	c := hs.H[2]
	d := hs.H[3]
	e := hs.H[4]
	f := hs.H[5]
	g := hs.H[6]
	h := hs.H[7]
	for i := range 64 {
		if i >= 16 {
			v := w.W[(i+1)&15]
			t := (v >> 7) | (v << 25)
			t ^= (v >> 18) | (v << 14)
			t ^= v >> 3
			t += w.W[(i+9)&15]
			v = w.W[(i+14)&15]
			s := (v >> 17) | (v << 15)
			s ^= (v >> 19) | (v << 13)
			s ^= v >> 10
			cur := w.W[i&15]
			w.W[i&15] = cur + t + s
		}
		t1 := (e >> 6) | (e << 26)
		t1 ^= (e >> 11) | (e << 21)
		t1 ^= (e >> 25) | (e << 7)
		t1 += h
		t1 += (e & f) ^ (^e & g)
		t1 += sha256K[i]
		t1 += w.W[i&15]
		t2 := (a >> 2) | (a << 30)
		t2 ^= (a >> 13) | (a << 19)
		t2 ^= (a >> 22) | (a << 10)
		t2 += (a & b) ^ (a & c) ^ (b & c)
		h = g
		g = f
		f = e
		e = d + t1
		d = c
		c = b
		b = a
		a = t1 + t2
	}
	hs.H[0] += a
	hs.H[1] += b
	hs.H[2] += c
	hs.H[3] += d
	hs.H[4] += e
	hs.H[5] += f
	hs.H[6] += g
	hs.H[7] += h
}

//go:noinline
func hashWriteDigest(hdr *[64]byte) {
	hs := &shaH[0]
	for i := range 8 {
		v := hs.H[i]
		hdr[i*4] = byte(v >> 24)
		hdr[i*4+1] = byte(v >> 16)
		hdr[i*4+2] = byte(v >> 8)
		hdr[i*4+3] = byte(v)
	}
}

// hashHeader computes the FIPS 180-4 SHA-256 digest of the 64-byte header in
// hdr and writes the 32-byte digest into hdr[:32].
func hashHeader(hdr *[64]byte) {
	hashInitBlock(hdr)
	hashCompressBlock()
	hashPadBlock()
	hashCompressBlock()
	hashWriteDigest(hdr)
}

func checkMmapPolicy(addr uint64, tier uint8) uint8 {
	if addr < minSafeMmapAddr {
		return alertMmapNullPage
	}
	if tier >= policyRestrict && addr > maxRestrictedMmapAddr {
		return alertMmapRestricted
	}
	return 0
}

//go:noinline
func captureCurrentComm() {
	alertScratch[0].Comm, _ = ruraq.CurrentTask().Comm()
}

//go:noinline
func lowerAlertComm() int {
	comm := &alertScratch[0].Comm
	n := 0
	for i := range len(comm) {
		b := comm[i]
		if b == 0 {
			break
		}
		if b < 128 {
			comm[i] = byte(unicode.ToLower(rune(b)))
		}
		n++
	}
	return n
}

//go:noinline
func trimAlertCommSuffix(n int) {
	comm := &alertScratch[0].Comm
	if n < 0 {
		n = 0
	}
	if n > len(comm) {
		n = len(comm)
	}
	trimmed := strings.TrimSuffix(string(comm[:n]), commBinSuffix)
	for i := range len(comm) {
		if i >= len(trimmed) {
			comm[i] = 0
		}
	}
}

// normalizeAlertComm canonicalizes alertScratch[0].Comm by lowercasing ASCII
// runes via unicode.ToLower and stripping commBinSuffix via strings.TrimSuffix.
func normalizeAlertComm() {
	n := lowerAlertComm()
	trimAlertCommSuffix(n)
}

//go:noinline
func lookupExecPolicy(hdr *[64]byte) uint8 {
	var digest [32]byte
	for i := range 32 {
		digest[i] = hdr[i]
	}
	tier := digestPolicy[digest]
	if commTier := commPolicy[alertScratch[0].Comm]; commTier > tier {
		tier = commTier
	}
	if tier != policyDeny {
		if task := ruraq.CurrentTask(); task != nil {
			taskTrust[task] = tier
		}
	}
	return tier
}

//go:noinline
func lookupCommPolicy() uint8 {
	return commPolicy[alertScratch[0].Comm]
}

//go:noinline
func stageExecAlert(kind uint8, hdr *[64]byte) {
	ev := &alertScratch[0]
	ev.Addr = 0
	ev.PID = uint32(os.Getpid())
	ev.Reason = alertExecDenied
	ev.Kind = kind
	for i := range 32 {
		ev.Digest[i] = hdr[i]
	}
}

//go:noinline
func stageMmapAlert(addr uint64, reason uint8) {
	ev := &alertScratch[0]
	ev.Addr = addr
	ev.PID = uint32(os.Getpid())
	ev.Reason = reason
	ev.Kind = 0
	for i := range 32 {
		ev.Digest[i] = 0
	}
}

//go:noinline
func flushAlert() {
	select {
	case alerts <- alertScratch[0]:
	default:
	}
}

//ruraq:section lsm.s/bprm_check_security
func VerifyBinary(bprm *ruraq.BinaryParameters, prev int32) error {
	if prev != 0 {
		return syscall.Errno(-prev)
	}
	var hdr [64]byte
	n, err := bprm.ReadAt(hdr[:], 0)
	if n <= 0 || (err != nil && !errors.Is(err, io.EOF)) {
		return nil
	}
	kind := classifyHeader(&hdr, n)
	hashHeader(&hdr)
	captureCurrentComm()
	normalizeAlertComm()
	if lookupExecPolicy(&hdr) == policyDeny {
		stageExecAlert(kind, &hdr)
		flushAlert()
		return syscall.EPERM
	}
	return nil
}

//ruraq:section lsm/mmap_addr
func GuardMmap(addr uint64, prev int32) error {
	if prev != 0 {
		return syscall.Errno(-prev)
	}
	task := ruraq.CurrentTask()
	var tier uint8
	if task != nil {
		tier = taskTrust[task]
	}
	captureCurrentComm()
	normalizeAlertComm()
	if commTier := lookupCommPolicy(); commTier > tier {
		tier = commTier
	}
	reason := checkMmapPolicy(addr, tier)
	if reason != 0 {
		stageMmapAlert(addr, reason)
		flushAlert()
		return syscall.EPERM
	}
	return nil
}

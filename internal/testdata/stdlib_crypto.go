// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"crypto/fips140"
	"crypto/subtle"
	"encoding/binary"
	"hash"
	"hash/fnv"

	"ruraq.dev"
)

var stdlibLeakedHasher hash.Hash32

func StdlibFNVValid(_ *ruraq.XDP) ruraq.Verdict {
	input := []byte{'a', 'b', 'c'}
	hasher := fnv.New32a()
	count, err := hasher.Write(input)
	hasher64 := fnv.New64a()
	_, _ = hasher64.Write(input[:1])
	_, _ = hasher64.Write(input[1:])
	if err == nil && count == 3 && hasher.Sum32() == 0x1a47e90b && hasher64.Sum64() == 0xe71fa2190541574b {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func StdlibFNVEscape(_ *ruraq.Tracepoint) {
	stdlibLeakedHasher = fnv.New32a()
}

func stdlibExposeHasher() hash.Hash32 {
	return fnv.New32a()
}

func StdlibFNVReturn(_ *ruraq.Tracepoint) {
	_ = stdlibExposeHasher()
}

func StdlibFNVUnbounded(packet *ruraq.XDP) ruraq.Verdict {
	hasher := fnv.New32a()
	_, _ = hasher.Write(packet.Bytes())
	return ruraq.Pass
}

func StdlibAuditHashFNV(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	input := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	h32 := fnv.New32a()
	_, _ = h32.Write(input[:])
	h64 := fnv.New64a()
	_, _ = h64.Write(input[:])
	binary.LittleEndian.PutUint32(pkt[8:12], h32.Sum32())
	binary.LittleEndian.PutUint64(pkt[12:20], h64.Sum64())
	return ruraq.Pass
}

func StdlibAuditSubtleConstantTime(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	a := [4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}
	b := [4]byte{pkt[4], pkt[5], pkt[6], pkt[7]}
	eq := subtle.ConstantTimeCompare(a[:], b[:])
	beq := subtle.ConstantTimeByteEq(pkt[0], pkt[4])
	sel := subtle.ConstantTimeSelect(eq, 0x11223344, 0x55667788)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(eq))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(beq))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(sel))
	return ruraq.Pass
}

func StdlibAuditSubtleXORBytes(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	a := [4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}
	b := [4]byte{pkt[4], pkt[5], pkt[6], pkt[7]}
	var dst [4]byte
	n := subtle.XORBytes(dst[:], a[:], b[:])
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(n))
	binary.LittleEndian.PutUint32(pkt[12:16], binary.LittleEndian.Uint32(dst[:]))
	return ruraq.Pass
}

func StdlibAuditFips140Enabled(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	var out uint32
	if fips140.Enabled() {
		out |= 1
	}
	if len(fips140.Version()) > 0 {
		out |= 2
	}
	binary.LittleEndian.PutUint32(pkt[4:8], out)
	return ruraq.Pass
}

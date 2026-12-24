// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/ascii85"
	"encoding/binary"
	"encoding/hex"
	"strconv"

	"ruraq.dev"
)

func StdlibBinaryRead(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	backing := [9]byte{0xa5, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0}
	var value uint64
	switch binary.LittleEndian.Uint32(pkt[0:4]) {
	case 0:
		value = uint64(binary.LittleEndian.Uint16(backing[1:]))
	case 1:
		value = uint64(binary.BigEndian.Uint16(backing[1:]))
	case 2:
		value = uint64(binary.LittleEndian.Uint32(backing[1:]))
	case 3:
		value = uint64(binary.BigEndian.Uint32(backing[1:]))
	case 4:
		value = binary.LittleEndian.Uint64(backing[1:])
	case 5:
		value = binary.BigEndian.Uint64(backing[1:])
	default:
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint64(pkt[8:16], value)
	return ruraq.Pass
}

func StdlibBinaryWrite(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	backing := [9]byte{}
	value := binary.LittleEndian.Uint64(pkt[0:8])
	var mode uint32
	mode = binary.LittleEndian.Uint32(pkt[8:12])
	switch mode {
	case 0:
		binary.LittleEndian.PutUint16(backing[1:], uint16(value))
	case 1:
		binary.BigEndian.PutUint16(backing[1:], uint16(value))
	case 2:
		binary.LittleEndian.PutUint32(backing[1:], uint32(value))
	case 3:
		binary.BigEndian.PutUint32(backing[1:], uint32(value))
	case 4:
		binary.LittleEndian.PutUint64(backing[1:], value)
	case 5:
		binary.BigEndian.PutUint64(backing[1:], value)
	default:
		return ruraq.Drop
	}
	result := uint64(backing[1])<<56 | uint64(backing[2])<<48 | uint64(backing[3])<<40 | uint64(backing[4])<<32 |
		uint64(backing[5])<<24 | uint64(backing[6])<<16 | uint64(backing[7])<<8 | uint64(backing[8])
	binary.LittleEndian.PutUint64(pkt[16:24], result)
	return ruraq.Pass
}

func StdlibBinaryAppendOutsideSubset(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	backing := [4]byte{}
	appended := binary.LittleEndian.AppendUint32(backing[:0], binary.LittleEndian.Uint32(pkt[0:4]))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(len(appended)))
	return ruraq.Pass
}

func StdlibBinaryShortBufferRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	backing := [3]byte{0x12, 0x34, 0x56}
	value := binary.BigEndian.Uint32(backing[:])
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	return ruraq.Pass
}

func StdlibAuditBinaryEndian(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	v16 := binary.BigEndian.Uint16(pkt[0:2])
	v32 := binary.BigEndian.Uint32(pkt[4:8])
	v64 := binary.BigEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint16(pkt[0:2], v16)
	binary.LittleEndian.PutUint32(pkt[4:8], v32)
	binary.LittleEndian.PutUint64(pkt[16:24], v64)
	return ruraq.Pass
}

func StdlibAuditBinaryAppendVarint(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	u := binary.LittleEndian.Uint64(pkt[0:8])
	s := int64(binary.LittleEndian.Uint64(pkt[8:16]))
	var ubuf [16]byte
	uout := binary.AppendUvarint(ubuf[:0], u)
	var sbuf [16]byte
	sout := binary.AppendVarint(sbuf[:0], s)
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(len(uout))|(uint32(uout[0])<<8))
	binary.LittleEndian.PutUint32(pkt[20:24], uint32(len(sout))|(uint32(sout[0])<<8))
	return ruraq.Pass
}

func StdlibAuditStrconvAppendBool(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	var buf [16]byte
	out := strconv.AppendBool(buf[:0], pkt[0] != 0)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(len(out)))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(out[0]))
	return ruraq.Pass
}

func StdlibAuditHexDecode(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	src := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	var dst [4]byte
	n, err := hex.Decode(dst[:], src[:])
	var errFlag uint32
	if err != nil {
		errFlag = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(n)|(errFlag<<16))
	binary.LittleEndian.PutUint32(pkt[12:16], binary.LittleEndian.Uint32(dst[:]))
	return ruraq.Pass
}

func StdlibAuditAscii85Decode(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	src := [5]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4]}
	var dst [4]byte
	ndst, nsrc, err := ascii85.Decode(dst[:], src[:], true)
	var errFlag uint32
	if err != nil {
		errFlag = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(ndst)|(uint32(nsrc)<<8)|(errFlag<<16))
	binary.LittleEndian.PutUint32(pkt[12:16], binary.LittleEndian.Uint32(dst[:]))
	return ruraq.Pass
}

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"cmp"
	"encoding/binary"
	"math/bits"

	"ruraq.dev"
)

func StdlibBitsLeadingZeros32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.LeadingZeros32(value)))
	return ruraq.Pass
}

func StdlibBitsTrailingZeros64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint64(pkt[0:8])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.TrailingZeros64(value)))
	return ruraq.Pass
}

func StdlibBitsLen16(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := uint16(uint32(binary.LittleEndian.Uint16(pkt[0:2])))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.Len16(value)))
	return ruraq.Pass
}

func StdlibBitsOnesCount32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.OnesCount32(value)))
	return ruraq.Pass
}

func StdlibBitsRotateLeft8(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 5 {
		return ruraq.Drop
	}

	value := uint8(uint32(pkt[0]))
	count := int(int32(binary.LittleEndian.Uint32(pkt[1:5])))
	pkt[0] = byte(uint32(bits.RotateLeft8(value, count)))
	return ruraq.Pass
}

func StdlibBitsReverse16(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 2 {
		return ruraq.Drop
	}

	value := uint16(uint32(binary.LittleEndian.Uint16(pkt[0:2])))
	binary.LittleEndian.PutUint16(pkt[0:2], uint16(uint32(bits.Reverse16(value))))
	return ruraq.Pass
}

func StdlibBitsReverseBytes32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[0:4], bits.ReverseBytes32(value))
	return ruraq.Pass
}

func StdlibBitsAddOutsideSubset(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	_, carry := bits.Add32(binary.LittleEndian.Uint32(pkt[0:4]), binary.LittleEndian.Uint32(pkt[4:8]), 0)
	binary.LittleEndian.PutUint32(pkt[0:4], carry)
	return ruraq.Pass
}

func StdlibAuditCmpCompare(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	a := int32(binary.LittleEndian.Uint32(pkt[0:4]))
	b := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(int32(cmp.Compare(a, b))))
	return ruraq.Pass
}

func StdlibAuditCmpLess(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	a := binary.LittleEndian.Uint32(pkt[0:4])
	b := binary.LittleEndian.Uint32(pkt[4:8])
	var out uint32
	if cmp.Less(a, b) {
		out = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], out)
	return ruraq.Pass
}

func StdlibAuditCmpOr(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	a := binary.LittleEndian.Uint32(pkt[0:4])
	b := binary.LittleEndian.Uint32(pkt[4:8])
	c := binary.LittleEndian.Uint32(pkt[8:12])
	binary.LittleEndian.PutUint32(pkt[12:16], cmp.Or(a, b, c))
	return ruraq.Pass
}

func StdlibAuditBitsRotateLeft(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	v32 := binary.LittleEndian.Uint32(pkt[0:4])
	k := int(int32(binary.LittleEndian.Uint32(pkt[4:8])))
	v64 := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint32(pkt[0:4], bits.RotateLeft32(v32, k))
	binary.LittleEndian.PutUint64(pkt[16:24], bits.RotateLeft64(v64, k))
	return ruraq.Pass
}

func StdlibAuditBitsReverseBytes(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	v16 := binary.LittleEndian.Uint16(pkt[0:2])
	v32 := binary.LittleEndian.Uint32(pkt[4:8])
	v64 := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint16(pkt[0:2], bits.ReverseBytes16(v16))
	binary.LittleEndian.PutUint32(pkt[4:8], bits.ReverseBytes32(v32))
	binary.LittleEndian.PutUint64(pkt[8:16], bits.ReverseBytes64(v64))
	return ruraq.Pass
}

func StdlibAuditBitsLeadingZeros(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	v32 := binary.LittleEndian.Uint32(pkt[0:4])
	v64 := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.LeadingZeros32(v32)))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(bits.LeadingZeros64(v64)))
	return ruraq.Pass
}

func StdlibAuditBitsTrailingZeros(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	v32 := binary.LittleEndian.Uint32(pkt[0:4])
	v64 := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.TrailingZeros32(v32)))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(bits.TrailingZeros64(v64)))
	return ruraq.Pass
}

func StdlibAuditBitsOnesCount(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	v32 := binary.LittleEndian.Uint32(pkt[0:4])
	v64 := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.OnesCount32(v32)))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(bits.OnesCount64(v64)))
	return ruraq.Pass
}

func StdlibAuditBitsAddSubMul(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	a := binary.LittleEndian.Uint32(pkt[0:4])
	b := binary.LittleEndian.Uint32(pkt[4:8])
	carry := binary.LittleEndian.Uint32(pkt[8:12]) & 1
	sum, cOut := bits.Add32(a, b, carry)
	diff, borrow := bits.Sub32(a, b, carry)
	hi, lo := bits.Mul32(a, b)
	binary.LittleEndian.PutUint32(pkt[0:4], sum^cOut)
	binary.LittleEndian.PutUint32(pkt[12:16], diff^borrow)
	binary.LittleEndian.PutUint32(pkt[16:20], hi)
	binary.LittleEndian.PutUint32(pkt[20:24], lo)
	return ruraq.Pass
}

func StdlibAuditBitsUint(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	v := uint(binary.LittleEndian.Uint64(pkt[0:8]))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(bits.Len(v)))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(bits.LeadingZeros(v)))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(bits.TrailingZeros(v)))
	return ruraq.Pass
}

func StdlibAuditMathBitsDivRem(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	hi := binary.LittleEndian.Uint32(pkt[0:4])
	lo := binary.LittleEndian.Uint32(pkt[4:8])
	y := binary.LittleEndian.Uint32(pkt[8:12])
	if y == 0 || y <= hi {
		return ruraq.Drop
	}
	q, r := bits.Div32(hi, lo, y)
	rem32 := bits.Rem32(hi, lo, y)
	binary.LittleEndian.PutUint32(pkt[12:16], q)
	binary.LittleEndian.PutUint32(pkt[16:20], r)
	binary.LittleEndian.PutUint32(pkt[20:24], rem32)
	return ruraq.Pass
}

func StdlibAuditByteSwapPeephole(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	v16 := binary.LittleEndian.Uint16(pkt[0:2])
	v32 := binary.LittleEndian.Uint32(pkt[4:8])
	manual16 := (v16 >> 8) | (v16 << 8)
	manual32 := (v32>>24)&0xff | (v32>>8)&0xff00 | (v32&0xff00)<<8 | (v32&0xff)<<24
	binary.LittleEndian.PutUint16(pkt[8:10], manual16^bits.ReverseBytes16(v16))
	binary.LittleEndian.PutUint32(pkt[12:16], manual32)
	binary.LittleEndian.PutUint32(pkt[16:20], bits.ReverseBytes32(v32))
	return ruraq.Pass
}

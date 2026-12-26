// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package iternumtest

import (
	"encoding/binary"

	"ruraq.dev"
)

func LargeConstantLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	var sum uint64
	for i := 0; i < 50_000; i++ {
		sum += uint64(i)
	}
	binary.LittleEndian.PutUint64(pkt[0:8], sum)
	return ruraq.Pass
}

func DynamicBoundedLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	n := binary.LittleEndian.Uint32(pkt[0:4])
	if n > 100_000 {
		return ruraq.Drop
	}
	var sum uint32
	for i := uint32(0); i < n; i++ {
		sum += i
	}
	binary.LittleEndian.PutUint32(pkt[4:8], sum)
	return ruraq.Pass
}

func SmallConstantLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}
	var sum uint32
	for i := 0; i < 16; i++ {
		sum += uint32(i)
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

func BreakDeferLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	limit := binary.LittleEndian.Uint32(pkt[0:4])
	if limit > 100_000 {
		return ruraq.Drop
	}
	defer binary.LittleEndian.PutUint32(pkt[8:12], 0xdeadbeef)
	var sum uint32
	for i := uint32(0); i < limit; i++ {
		if i == 10_000 {
			break
		}
		sum += i
	}
	binary.LittleEndian.PutUint32(pkt[4:8], sum)
	return ruraq.Pass
}

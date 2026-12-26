// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"

	"ruraq.dev"
)

func IterNumSum50K(ctx *ruraq.XDP) ruraq.Verdict {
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

func IterNumBreakDefer(ctx *ruraq.XDP) ruraq.Verdict {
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

func HybridClassicSmall(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	var sum uint64
	for i := 0; i < 32; i++ {
		sum += uint64(i)
	}
	binary.LittleEndian.PutUint64(pkt[0:8], sum)
	return ruraq.Pass
}

func HybridLargeIterNum(ctx *ruraq.XDP) ruraq.Verdict {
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

func HybridDynamicBreakDefer(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	limit := binary.LittleEndian.Uint32(pkt[0:4])
	if limit > 100_000 {
		return ruraq.Drop
	}
	defer binary.LittleEndian.PutUint32(pkt[8:12], 0xcafebabe)
	var sum uint32
	for i := uint32(0); i < limit; i++ {
		if i == 8_000 {
			break
		}
		sum += i
	}
	binary.LittleEndian.PutUint32(pkt[4:8], sum)
	return ruraq.Pass
}

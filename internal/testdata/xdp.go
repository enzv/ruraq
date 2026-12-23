// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

func XDPFilterMarker(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.Drop
	}
	marker := binary.LittleEndian.Uint32(pkt[14:18])
	if marker == 0x12345678 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func returnPacketView(pkt []byte) []byte { return pkt }

func PacketSliceReturnRejected(p *ruraq.XDP) ruraq.Verdict {
	_ = returnPacketView(p.Bytes())
	return ruraq.Pass
}

func XDPAdjustHeadTail(ctx *ruraq.XDP) ruraq.Verdict {
	if err := ctx.AdjustHead(4); err != nil {
		return ruraq.Drop
	}
	if err := ctx.AdjustTail(-4); err != nil {
		return ruraq.Drop
	}
	pkt := ctx.Bytes()
	if len(pkt) >= 4 && binary.LittleEndian.Uint32(pkt[:4]) != 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

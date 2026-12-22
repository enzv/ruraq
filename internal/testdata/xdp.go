// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

func XDPFilterMarker(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.XDPDrop
	}
	marker := binary.LittleEndian.Uint32(pkt[14:18])
	if marker == 0x12345678 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func returnPacketView(pkt []byte) []byte { return pkt }

func PacketSliceReturnRejected(p *ruraq.XDP) ruraq.XDPAction {
	_ = returnPacketView(p.Bytes())
	return ruraq.XDPPass
}

func XDPAdjustHeadTail(ctx *ruraq.XDP) ruraq.XDPAction {
	if err := ctx.AdjustHead(4); err != nil {
		return ruraq.XDPDrop
	}
	if err := ctx.AdjustTail(-4); err != nil {
		return ruraq.XDPDrop
	}
	pkt := ctx.Bytes()
	if len(pkt) >= 4 && binary.LittleEndian.Uint32(pkt[:4]) != 0 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

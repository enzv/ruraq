// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"ruraq.dev"
	"golang.org/x/sys/unix"
)

//ruraq:section lwt_in
func LWTIPv4Verdict(ctx *ruraq.LWT) int32 {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return unix.BPF_DROP
	}
	return ipv4Route(uint32(pkt[0]), uint32(len(pkt)))
}

//ruraq:section lwt_out
func LWTIPv4Out(ctx *ruraq.LWT) int32 {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return unix.BPF_DROP
	}
	return ipv4Route(uint32(pkt[0]), uint32(len(pkt)))
}

//ruraq:section lwt_xmit
func LWTIPv4Xmit(ctx *ruraq.LWT) int32 {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return unix.BPF_DROP
	}
	return ipv4Route(uint32(pkt[0]), uint32(len(pkt)))
}

func ipv4Route(first, length uint32) int32 {
	// A 20-byte IPv4 header and an 8-byte UDP header precede the payload.
	if first>>4 != 4 || length != 32 {
		return unix.BPF_DROP
	}
	return unix.BPF_OK
}

//ruraq:section lwt_seg6local
func LWTIPv6SegmentVerdict(ctx *ruraq.LWT) int32 {
	// The input has a 40-byte IPv6 header, a 40-byte SRH and UDP.
	pkt := ctx.Bytes()
	if len(pkt) < 1 || pkt[0]>>4 != 6 || len(pkt) != 92 {
		return unix.BPF_DROP
	}
	return unix.BPF_OK
}

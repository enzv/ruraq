// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"bytes"

	"golang.org/x/sys/unix"
	"ruraq.dev"
)

const (
	ipv6HeaderLen   = 40
	srhMinLen       = 40
	ipv6NextRoute   = 43
	minReusePayload = 16
)

const (
	countSeg6OK uint32 = iota
	countSeg6Drop
	countTunnelOK
	countTunnelDrop
	countReuseOK
	countReuseDrop
)

var metrics = make(ruraq.PerCPUArray[uint64], 6)

func bump(idx uint32) {
	if c := metrics.Lookup(idx); c != nil {
		metrics.Update(idx, *c+1)
	}
}

//ruraq:section lwt_seg6local
func Seg6Gate(ctx *ruraq.LWT) int32 {
	pkt := ctx.Bytes()
	if len(pkt) < ipv6HeaderLen+srhMinLen || pkt[0]>>4 != 6 || pkt[6] != ipv6NextRoute {
		bump(countSeg6Drop)
		return unix.BPF_DROP
	}
	bump(countSeg6OK)
	return unix.BPF_OK
}

//ruraq:section lwt_in
func TunnelIn(ctx *ruraq.LWT) int32 {
	pkt := ctx.Bytes()
	if len(pkt) < 28 {
		bump(countTunnelDrop)
		return unix.BPF_DROP
	}
	hdr := [4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}
	ipv4 := [1]byte{0x45}
	if !bytes.HasPrefix(hdr[:], ipv4[:]) {
		bump(countTunnelDrop)
		return unix.BPF_DROP
	}
	bump(countTunnelOK)
	return unix.BPF_OK
}

// SelectSocket filters incoming UDP datagrams before SO_REUSEPORT dispatch.
func SelectSocket(ctx *ruraq.ReusePort) bool {
	if len(ctx.Bytes()) < minReusePayload {
		bump(countReuseDrop)
		return false
	}
	bump(countReuseOK)
	return true
}

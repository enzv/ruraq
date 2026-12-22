// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"net/netip"

	"ruraq.dev"
)

// Backend describes a concrete IPv4 service endpoint.
type Backend struct {
	IPv4 [4]byte
	Port uint16
	Pad  uint16
}

var (
	routes        = make(ruraq.ArrayOfHashMaps[uint32, Backend], 1)
	lastLocalPort = make(ruraq.Array[uint32], 1)
)

//ruraq:section cgroup/connect4
func Connect4(ctx *ruraq.SockAddr) bool {
	table := routes[0]
	if table == nil {
		return true
	}
	if !ctx.Addr().Is4() {
		return true
	}
	dst, ok := table[uint32(ctx.Port())]
	if !ok {
		return true
	}
	target := netip.AddrPortFrom(netip.AddrFrom4(dst.IPv4), dst.Port)
	_ = ctx.SetAddrPort(target)
	return true
}

// TrackEstablished records the client local port on active TCP establishment.
func TrackEstablished(ctx *ruraq.SockOps) bool {
	if ctx.Operation() == ruraq.SockOpActiveEstablished {
		lastLocalPort.Update(0, uint32(ctx.LocalPort()))
	}
	return true
}

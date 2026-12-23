// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"net/netip"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

// Backend describes a concrete IPv4 service endpoint.
type Backend struct {
	IPv4 [4]byte
	Port uint16
	Pad  uint16
}

var (
	routes        [1]map[uint32]Backend
	lastLocalPort [1]uint32
)

//ruraq:section cgroup/connect4
func Connect4(sa *ruraq.SockAddr) bool {
	table := routes[0]
	if table == nil {
		return true
	}
	ep := sa.AddrPort()
	if !ep.Addr().Is4() {
		return true
	}
	dst, ok := table[uint32(ep.Port())]
	if !ok {
		return true
	}
	target := netip.AddrPortFrom(netip.AddrFrom4(dst.IPv4), dst.Port)
	_ = sa.SetAddrPort(target)
	return true
}

// TrackEstablished records the client local port on active TCP establishment.
func TrackEstablished(so *ruraq.SockOps) bool {
	if so.Operation() == unix.BPF_SOCK_OPS_ACTIVE_ESTABLISHED_CB {
		lastLocalPort[0] = uint32(so.LocalPort())
	}
	return true
}

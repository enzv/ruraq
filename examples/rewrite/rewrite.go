// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"net/netip"

	"ruraq.dev"
)

const maxReplicas uint32 = 16

// VIPKey identifies a ClusterIP virtual service (IPv4 + port).
type VIPKey struct {
	IPv4 [4]byte
	Port uint16
}

// VIPSlot indexes a concrete replica slot inside a Blue or Green generation map.
type VIPSlot struct {
	IPv4 [4]byte
	Port uint16
	Slot uint16
}

// Backend describes a concrete IPv4 service endpoint.
type Backend struct {
	IPv4 [4]byte
	Port uint16
}

var (
	generations     [2]map[VIPSlot]Backend
	activeGen       [1]uint32
	serviceReplicas = make(map[VIPKey]uint32, 64)
	bindAllowlist   = make(map[uint16]uint8, 64)
	//ruraq:map percpu
	rrCounter [1]uint32
)

func lookupBackend(ep netip.AddrPort) (netip.AddrPort, bool) {
	gen := activeGen[0] & 1
	table := generations[gen]
	if table == nil {
		return netip.AddrPort{}, false
	}
	if !ep.Addr().Is4() {
		return netip.AddrPort{}, false
	}
	raw := ep.Addr().As16()
	vip := VIPKey{
		IPv4: [4]byte{raw[12], raw[13], raw[14], raw[15]},
		Port: ep.Port(),
	}
	replicas := serviceReplicas[vip]
	if replicas == 0 {
		return netip.AddrPort{}, false
	}
	if replicas > maxReplicas {
		replicas = maxReplicas
	}
	seq := rrCounter[0]
	rrCounter[0] = seq + 1
	slot := uint16(seq % replicas)

	dst, ok := table[VIPSlot{
		IPv4: vip.IPv4,
		Port: vip.Port,
		Slot: slot,
	}]
	if !ok {
		return netip.AddrPort{}, false
	}
	return netip.AddrPortFrom(netip.AddrFrom4(dst.IPv4), dst.Port), true
}

// Connect4 rewrites ClusterIP TCP connect(2) destinations using the active
// Blue/Green generation map and round-robin replica selection.
//
//ruraq:section cgroup/connect4
func Connect4(sa *ruraq.SockAddr) bool {
	if target, ok := lookupBackend(sa.AddrPort()); ok {
		if err := sa.SetAddrPort(target); err != nil {
			return false
		}
	}
	return true
}

// SendMsg4 rewrites ClusterIP UDP sendto/sendmsg destinations using the same
// active Blue/Green generation map and round-robin replica selection.
//
//ruraq:section cgroup/sendmsg4
func SendMsg4(sa *ruraq.SockAddr) bool {
	if target, ok := lookupBackend(sa.AddrPort()); ok {
		if err := sa.SetAddrPort(target); err != nil {
			return false
		}
	}
	return true
}

// Bind4 permits rootless services inside the cgroup to bind to allowlisted
// privileged ports (< 1024) by signaling CAP_NET_BIND_SERVICE bypass.
//
//ruraq:section cgroup/bind4
func Bind4(sa *ruraq.SockAddr) bool {
	ep := sa.AddrPort()
	if !ep.Addr().Is4() {
		return true
	}
	port := ep.Port()
	if port < 1024 && bindAllowlist[port] != 0 {
		sa.BypassCap()
	}
	return true
}

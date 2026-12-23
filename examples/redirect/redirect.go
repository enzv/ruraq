// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"log/slog"
	"net"
	"slices"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

var (
	localSockets [1024]net.Conn
	policyPorts  = make(map[uint16]uint8, 256)
)

// FilterIngress drops IPv4 TCP/UDP packets whose destination port is blocked in
// policyPorts.
func FilterIngress(tc *ruraq.TC) ruraq.Verdict {
	pkt := tc.Bytes()
	if len(pkt) < 38 {
		return ruraq.Pass
	}
	if binary.BigEndian.Uint16(pkt[12:14]) != 0x0800 {
		return ruraq.Pass
	}
	var allowedProtos = [2]byte{6, 17}
	if !slices.Contains(allowedProtos[:], pkt[23]) {
		return ruraq.Pass
	}
	dstPort := binary.BigEndian.Uint16(pkt[36:38])
	if policyPorts[dstPort] != 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

// TrackSocket logs newly established passive TCP connections using slog.
func TrackSocket(so *ruraq.SockOps) bool {
	if so.Operation() == unix.BPF_SOCK_OPS_PASSIVE_ESTABLISHED_CB {
		slog.Info("socket established", "port", so.LocalPort())
	}
	return true
}

// RedirectMessage redirects socket messages through the shared SockMap.
func RedirectMessage(m *ruraq.SocketMessage) ruraq.Verdict {
	if c := localSockets[0]; c != nil {
		return m.Redirect(c, false)
	}
	return ruraq.Drop
}

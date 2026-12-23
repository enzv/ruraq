// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"log/slog"
	"slices"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

var (
	localSockets = ruraq.SockMap{MaxEntries: 1024}
	policyPorts  = make(map[uint16]uint8, 256)
)

// FilterIngress drops IPv4 TCP/UDP packets whose destination port is blocked in
// policyPorts.
func FilterIngress(p *ruraq.TC) ruraq.TCAction {
	pkt := p.Bytes()
	if len(pkt) < 38 {
		return ruraq.TCOK
	}
	if binary.BigEndian.Uint16(pkt[12:14]) != 0x0800 {
		return ruraq.TCOK
	}
	var allowedProtos = [2]byte{6, 17}
	if !slices.Contains(allowedProtos[:], pkt[23]) {
		return ruraq.TCOK
	}
	dstPort := binary.BigEndian.Uint16(pkt[36:38])
	if policyPorts[dstPort] != 0 {
		return ruraq.TCShot
	}
	return ruraq.TCOK
}

// TrackSocket logs newly established passive TCP connections using slog.
func TrackSocket(ctx *ruraq.SockOps) bool {
	if ctx.Operation() == unix.BPF_SOCK_OPS_PASSIVE_ESTABLISHED_CB {
		slog.Info("socket established", "port", ctx.LocalPort())
	}
	return true
}

// RedirectMessage redirects socket messages through the shared SockMap.
func RedirectMessage(ctx *ruraq.SocketMessage) ruraq.SKAction {
	return localSockets.RedirectMsg(ctx, 0, false)
}

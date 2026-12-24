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

const (
	sockMapSlots    = 64
	frameHeaderLen  = 4
	maxFrameLen     = 65536
	ethHeaderLen    = 14
	ipv4MinLen      = 20
	tcpHeaderMinLen = 20
	udpHeaderMinLen = 8
)

const (
	statSockActive uint32 = iota
	statSockPassive
	statMsgRedirect
	statMsgDrop
)

// MeshConfig configures the internal service-mesh port, SockMap bypass target
// slot, and optional TC gateway interface index for ingress redirection.
type MeshConfig struct {
	GatewayIfIndex uint32
	MeshPort       uint16
	TargetSlot     uint16
}

var (
	localSockets [sockMapSlots]net.Conn
	policyPorts  = make(map[uint16]uint8, 256)
	meshConfig   [1]MeshConfig
	//ruraq:map percpu
	meshStats [4]uint64
)

func readIPv4L4DstPort(pkt []byte, ihlWords uint8) (uint16, int, bool) {
	switch ihlWords {
	case 5:
		if len(pkt) < ethHeaderLen+20+4 {
			return 0, 0, false
		}
		return binary.BigEndian.Uint16(pkt[ethHeaderLen+22 : ethHeaderLen+24]), ethHeaderLen + 20, true
	case 6:
		if len(pkt) < ethHeaderLen+24+4 {
			return 0, 0, false
		}
		return binary.BigEndian.Uint16(pkt[ethHeaderLen+26 : ethHeaderLen+28]), ethHeaderLen + 24, true
	case 7:
		if len(pkt) < ethHeaderLen+28+4 {
			return 0, 0, false
		}
		return binary.BigEndian.Uint16(pkt[ethHeaderLen+30 : ethHeaderLen+32]), ethHeaderLen + 28, true
	case 8:
		if len(pkt) < ethHeaderLen+32+4 {
			return 0, 0, false
		}
		return binary.BigEndian.Uint16(pkt[ethHeaderLen+34 : ethHeaderLen+36]), ethHeaderLen + 32, true
	default:
		return 0, 0, false
	}
}

// FilterIngress protects internal mesh ports from blocked or malformed packets
// and optionally redirects mesh traffic to a configured gateway interface.
//
//ruraq:section tcx/ingress
func FilterIngress(tc *ruraq.TC) ruraq.Verdict {
	pkt := tc.Bytes()
	if len(pkt) < ethHeaderLen+ipv4MinLen {
		return ruraq.Pass
	}
	if binary.BigEndian.Uint16(pkt[12:14]) != 0x0800 {
		return ruraq.Pass
	}
	if pkt[ethHeaderLen]>>4 != 4 {
		return ruraq.Drop
	}
	ihlWords := pkt[ethHeaderLen] & 0x0f
	if ihlWords < 5 {
		return ruraq.Drop
	}
	proto := pkt[ethHeaderLen+9]
	var allowedProtos = [2]byte{unix.IPPROTO_TCP, unix.IPPROTO_UDP}
	if !slices.Contains(allowedProtos[:], proto) {
		return ruraq.Pass
	}
	dstPort, l4Off, ok := readIPv4L4DstPort(pkt, ihlWords)
	if !ok {
		return ruraq.Drop
	}
	if policyPorts[dstPort] != 0 {
		return ruraq.Drop
	}

	cfg := meshConfig[0]
	if cfg.MeshPort != 0 && dstPort == cfg.MeshPort {
		ihl := int(ihlWords) * 4
		totalLen := int(binary.BigEndian.Uint16(pkt[ethHeaderLen+2 : ethHeaderLen+4]))
		minL4 := udpHeaderMinLen
		if proto == unix.IPPROTO_TCP {
			minL4 = tcpHeaderMinLen
		}
		if l4Off+minL4 > len(pkt) || totalLen < ihl+minL4 {
			return ruraq.Drop
		}
		if cfg.GatewayIfIndex != 0 {
			return tc.Redirect(net.Interface{Index: int(cfg.GatewayIfIndex)})
		}
	}
	return ruraq.Pass
}

// TrackSocket observes active and passive TCP socket establishment on mesh
// ports, records per-CPU transitions, and emits structured telemetry with slog.
func TrackSocket(so *ruraq.SockOps) bool {
	op := so.Operation()
	port := so.LocalPort()
	meshPort := meshConfig[0].MeshPort

	switch op {
	case unix.BPF_SOCK_OPS_ACTIVE_ESTABLISHED_CB:
		meshStats[statSockActive]++
		slog.Info("mesh socket active", "port", port)
	case unix.BPF_SOCK_OPS_PASSIVE_ESTABLISHED_CB:
		if meshPort == 0 || port == meshPort {
			meshStats[statSockPassive]++
			slog.Info("mesh socket passive", "port", port)
		}
	}
	return true
}

// RedirectMessage validates message framing length bounds and bypasses the
// TCP/IP stack directly into the configured peer SockMap slot's ingress queue.
func RedirectMessage(msg *ruraq.SocketMessage) ruraq.Verdict {
	size := len(msg.Bytes())
	if size < frameHeaderLen || size > maxFrameLen {
		meshStats[statMsgDrop]++
		return ruraq.Drop
	}
	targetSlot := meshConfig[0].TargetSlot
	if targetSlot >= sockMapSlots {
		meshStats[statMsgDrop]++
		return ruraq.Drop
	}
	meshStats[statMsgRedirect]++
	if c := localSockets[targetSlot]; c != nil {
		return msg.Redirect(c, true)
	}
	meshStats[statMsgRedirect]--
	meshStats[statMsgDrop]++
	return ruraq.Drop
}

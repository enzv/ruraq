// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"net/netip"

	"golang.org/x/sys/unix"
	"ruraq.dev"
)

func SocketTrim(ctx *ruraq.SocketFilter) int {
	return len(ctx.Bytes()) / 2
}

func SocketFilterByte(ctx *ruraq.SocketFilter) int {
	packet := ctx.Bytes()
	if len(packet) == 0 {
		return 0
	}
	return int(packet[0])
}

func NetfilterPacketPolicy(ctx *ruraq.Netfilter) ruraq.NetfilterAction {
	// An IPv4 UDP packet with a seven-byte payload carries 35 bytes at LOCAL_OUT.
	if ctx.Packet().Length == 35 {
		return ruraq.NetfilterDrop
	}
	return ruraq.NetfilterAccept
}

func NetfilterPacketWrite(ctx *ruraq.Netfilter) ruraq.NetfilterAction {
	ctx.Packet().Length = 35
	return ruraq.NetfilterAccept
}

func TCDatagramAction(ctx *ruraq.TC) ruraq.TCAction {
	pkt := ctx.Bytes()
	if len(pkt) < 43 {
		return ruraq.TCOK
	}
	if pkt[14] == 0x45 && pkt[23] == 17 && pkt[42] == 'b' {
		return ruraq.TCShot
	}
	return ruraq.TCOK
}

func TCXIngressPolicy(ctx *ruraq.TC) ruraq.TCXAction {
	return ruraq.TCXPass
}

func NetkitPrimaryPolicy(ctx *ruraq.TC) ruraq.NetkitAction {
	return ruraq.NetkitPass
}

func CgroupPacketPolicy(ctx *ruraq.CgroupSKB) bool {
	if len(ctx.Bytes()) == 35 {
		return false
	}
	return true
}

func CgroupDevicePolicy(ctx *ruraq.CgroupDevice) bool {
	if ctx.Minor() == 5 {
		return false
	}
	return true
}

func CgroupSysctlPolicy(ctx *ruraq.Sysctl) bool {
	if ctx.Position() != 0 {
		return false
	}
	return true
}

//ruraq:section cgroup/sock_create
func CgroupSocketPolicy(ctx *ruraq.Sock) bool {
	if ctx.SocketType() == ruraq.SockDgram {
		return false
	}
	return true
}

var DeniedPort = make(ruraq.Array[uint32], 1)

//ruraq:section cgroup/connect4
func CgroupConnectPolicy(ctx *ruraq.SockAddr) bool {
	blocked := DeniedPort.Lookup(0)
	if blocked != nil && uint32(ctx.Port()) == *blocked {
		return false
	}
	return true
}

//ruraq:section cgroup/setsockopt
func CgroupSocketOptionPolicy(ctx *ruraq.SockOpt) bool {
	if ctx.Level() == unix.SOL_SOCKET && ctx.Option() == unix.SO_REUSEADDR {
		return false
	}
	return true
}

var EstablishedPort = make(ruraq.Array[uint32], 1)

func ObserveTCPConnect(ctx *ruraq.SockOps) bool {
	if ctx.Operation() == ruraq.SockOpActiveEstablished {
		EstablishedPort.Update(0, uint32(ctx.LocalPort()))
	}
	return true
}

func DenySocketLookup(ctx *ruraq.SocketLookup) bool {
	blocked := DeniedPort.Lookup(0)
	if blocked != nil && uint32(ctx.LocalPort()) == *blocked {
		return false
	}
	return true
}

func ReusePortPolicy(ctx *ruraq.ReusePort) bool {
	if len(ctx.Bytes()) == 15 {
		return false
	}
	return true
}

func SocketFrameLength(ctx *ruraq.SKSKB) int {
	if len(ctx.Bytes()) < 4 {
		return 0
	}
	if len(ctx.Bytes()) < 8 {
		return 4
	}
	return 8
}

func SocketStreamVerdict(ctx *ruraq.SKSKB) ruraq.SKAction {
	if len(ctx.Bytes()) == 4 {
		return ruraq.SKDrop
	}
	return ruraq.SKPass
}

func SocketMessageVerdict(ctx *ruraq.SocketMessage) ruraq.SKAction {
	if len(ctx.Bytes()) == 7 {
		return ruraq.SKDrop
	}
	return ruraq.SKPass
}

func SelectFlowDissector(ctx *ruraq.FlowDissector) ruraq.FlowVerdict {
	pkt := ctx.Bytes()
	if len(pkt) < 40 {
		return ruraq.FlowReject
	}
	// The packet view for this Ethernet policy begins at the link header.
	if pkt[12] != 8 || pkt[13] != 0 || pkt[14] != 0x45 || pkt[23] != byte(ruraq.IPProtoUDP) ||
		pkt[20]&0x3f != 0 || pkt[21] != 0 || uint32(binary.LittleEndian.Uint16(pkt[38:])) == 0 {
		return ruraq.FlowReject
	}
	srcIP := [4]byte{pkt[26], pkt[27], pkt[28], pkt[29]}
	dstIP := [4]byte{pkt[30], pkt[31], pkt[32], pkt[33]}
	srcPort := uint16(pkt[34])<<8 | uint16(pkt[35])
	dstPort := uint16(pkt[36])<<8 | uint16(pkt[37])
	src := netip.AddrPortFrom(netip.AddrFrom4(srcIP), srcPort)
	dst := netip.AddrPortFrom(netip.AddrFrom4(dstIP), dstPort)
	ctx.SetIPv4Flow(34, ruraq.IPProtoUDP, src, dst)
	return ruraq.FlowParsed
}

func TCPolicy(ctx *ruraq.TC) ruraq.TCAction {
	pkt := ctx.Bytes()
	if len(pkt) < 38 {
		return ruraq.TCShot
	}
	if pkt[14] != 0x45 || pkt[23] != 17 {
		return ruraq.TCShot
	}
	if pkt[30] != 10 || pkt[31] != 0 || pkt[32] != 0 || pkt[33] != 1 {
		return ruraq.TCShot
	}
	if pkt[36] != 0 || pkt[37] != 80 {
		return ruraq.TCShot
	}
	return ruraq.TCOK
}

func TCDNAT(ctx *ruraq.TC) ruraq.TCAction {
	pkt := ctx.Bytes()
	if len(pkt) < 38 {
		return ruraq.TCShot
	}
	if pkt[14] != 0x45 || pkt[23] != 17 {
		return ruraq.TCShot
	}
	checksum := uint32(binary.LittleEndian.Uint16(pkt[24:]))
	oldDestinationWord := uint32(binary.LittleEndian.Uint16(pkt[32:]))
	pkt[30] = 10
	pkt[31] = 0
	pkt[32] = 0
	pkt[33] = 2
	pkt[36] = 31
	pkt[37] = 144
	sum := (uint32(0xffff) ^ checksum) + (uint32(0xffff) ^ oldDestinationWord) + 0x0200
	sum = (sum & 0xffff) + (sum >> 16)
	sum = (sum & 0xffff) + (sum >> 16)
	binary.LittleEndian.PutUint16(pkt[24:], ^uint16(sum))
	return ctx.Redirect(1)
}

func TCReverseNAT(ctx *ruraq.TC) ruraq.TCAction {
	pkt := ctx.Bytes()
	if len(pkt) < 36 {
		return ruraq.TCShot
	}
	if pkt[14] != 0x45 || pkt[23] != 17 {
		return ruraq.TCShot
	}
	checksum := uint32(binary.LittleEndian.Uint16(pkt[24:]))
	oldSourceWord := uint32(binary.LittleEndian.Uint16(pkt[28:]))
	pkt[26] = 10
	pkt[27] = 0
	pkt[28] = 0
	pkt[29] = 1
	pkt[34] = 0
	pkt[35] = 80
	sum := (uint32(0xffff) ^ checksum) + (uint32(0xffff) ^ oldSourceWord) + 0x0100
	sum = (sum & 0xffff) + (sum >> 16)
	sum = (sum & 0xffff) + (sum >> 16)
	binary.LittleEndian.PutUint16(pkt[24:], ^uint16(sum))
	return ruraq.TCOK
}

//ruraq:section cgroup/connect6
func Connect6Endpoint(ctx *ruraq.SockAddr) bool {
	ep := ctx.AddrPort()
	if ctx.Family() == ruraq.SockFamilyInet6 && ctx.Protocol() == ruraq.IPProtoUDP && ep.Addr().Is6() && ep.Port() == 53 {
		return true
	}
	return false
}

//ruraq:section cgroup/getpeername4
func BadAddressWrite(ctx *ruraq.SockAddr) bool {
	_ = ctx.SetAddrPort(netip.AddrPort{})
	return true
}

//ruraq:section cgroup/setsockopt
func BadSockOptReturn(ctx *ruraq.SockOpt) bool {
	_ = ctx.SetRetVal(0)
	return true
}

var TCHookHits = make(ruraq.Array[uint32], 1)

func TCHook(ctx *ruraq.TC) ruraq.TCAction {
	TCHookHits.Update(0, 1234)
	return ruraq.TCOK
}

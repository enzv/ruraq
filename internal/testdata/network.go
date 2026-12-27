// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"golang.org/x/sys/unix"
	"math/bits"
	"net"
	"net/netip"
	"ruraq.dev"
)

func XDPFilterMarker(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 18 {
		return ruraq.Drop
	}
	marker := binary.LittleEndian.Uint32(pkt[14:18])
	if marker == 0x12345678 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func returnPacketView(pkt []byte) []byte { return pkt }

func PacketSliceReturnRejected(p *ruraq.XDP) ruraq.Verdict {
	_ = returnPacketView(p.Bytes())
	return ruraq.Pass
}

func XDPAdjustHeadTail(ctx *ruraq.XDP) ruraq.Verdict {
	if err := ctx.AdjustHead(4); err != nil {
		return ruraq.Drop
	}
	if err := ctx.AdjustTail(-4); err != nil {
		return ruraq.Drop
	}
	pkt := ctx.Bytes()
	if len(pkt) >= 4 && binary.LittleEndian.Uint32(pkt[:4]) != 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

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

func NetfilterPacketPolicy(ctx *ruraq.Netfilter) ruraq.Verdict {
	// An IPv4 UDP packet with a seven-byte payload carries 35 bytes at LOCAL_OUT.
	var buf [36]byte
	if _, err := ctx.ReadAt(buf[:35], 0); err == nil {
		if _, err := ctx.ReadAt(buf[:], 0); err != nil {
			return ruraq.Drop
		}
	}
	return ruraq.Pass
}

func TCDatagramAction(ctx *ruraq.TC) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 43 {
		return ruraq.Pass
	}
	if pkt[14] == 0x45 && pkt[23] == 17 && pkt[42] == 'b' {
		return ruraq.Drop
	}
	return ruraq.Pass
}

//ruraq:section tcx/ingress
func TCXIngressPolicy(ctx *ruraq.TC) ruraq.Verdict {
	return ruraq.Pass
}

//ruraq:section netkit/primary
func NetkitPrimaryPolicy(ctx *ruraq.TC) ruraq.Verdict {
	return ruraq.Pass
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
	if ctx.Type() == unix.SOCK_DGRAM {
		return false
	}
	return true
}

var DeniedPort [1]uint32

//ruraq:section cgroup/connect4
func CgroupConnectPolicy(ctx *ruraq.SockAddr) bool {
	if uint32(ctx.AddrPort().Port()) == DeniedPort[0] {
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

//ruraq:section cgroup/setsockopt
func CgroupSetSockOptBytes(ctx *ruraq.SockOpt) bool {
	cur := ctx.Bytes()
	if len(cur) < 4 {
		return true
	}
	if cur[0] == 0 {
		var val [4]byte
		val[0] = 1
		if err := ctx.SetBytes(val[:]); err != nil {
			return false
		}
	}
	return true
}

var EstablishedPort [1]uint32

func ObserveTCPConnect(ctx *ruraq.SockOps) bool {
	if ctx.Operation() == unix.BPF_SOCK_OPS_ACTIVE_ESTABLISHED_CB {
		EstablishedPort[0] = uint32(ctx.LocalPort())
	}
	return true
}

func DenySocketLookup(ctx *ruraq.SocketLookup) bool {
	if uint32(ctx.AddrPort().Port()) == DeniedPort[0] {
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

func SocketStreamVerdict(ctx *ruraq.SKSKB) ruraq.Verdict {
	if len(ctx.Bytes()) == 4 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func SocketMessageVerdict(ctx *ruraq.SocketMessage) ruraq.Verdict {
	if len(ctx.Bytes()) == 7 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func SelectFlowDissector(ctx *ruraq.FlowDissector) bool {
	pkt := ctx.Bytes()
	if len(pkt) < 40 {
		return false
	}
	// The packet view for this Ethernet policy begins at the link header.
	if pkt[12] != 8 || pkt[13] != 0 || pkt[14] != 0x45 || pkt[23] != unix.IPPROTO_UDP ||
		pkt[20]&0x3f != 0 || pkt[21] != 0 || uint32(binary.LittleEndian.Uint16(pkt[38:])) == 0 {
		return false
	}
	srcIP := [4]byte{pkt[26], pkt[27], pkt[28], pkt[29]}
	dstIP := [4]byte{pkt[30], pkt[31], pkt[32], pkt[33]}
	srcPort := uint16(pkt[34])<<8 | uint16(pkt[35])
	dstPort := uint16(pkt[36])<<8 | uint16(pkt[37])
	src := netip.AddrPortFrom(netip.AddrFrom4(srcIP), srcPort)
	dst := netip.AddrPortFrom(netip.AddrFrom4(dstIP), dstPort)
	ctx.SetFlow(34, unix.IPPROTO_UDP, src, dst)
	return true
}

func TCPolicy(ctx *ruraq.TC) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 38 {
		return ruraq.Drop
	}
	if pkt[14] != 0x45 || pkt[23] != 17 {
		return ruraq.Drop
	}
	if pkt[30] != 10 || pkt[31] != 0 || pkt[32] != 0 || pkt[33] != 1 {
		return ruraq.Drop
	}
	if pkt[36] != 0 || pkt[37] != 80 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func TCDNAT(ctx *ruraq.TC) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 38 {
		return ruraq.Drop
	}
	if pkt[14] != 0x45 || pkt[23] != 17 {
		return ruraq.Drop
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
	return ctx.Redirect(net.Interface{Index: 1})
}

func TCReverseNAT(ctx *ruraq.TC) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 36 {
		return ruraq.Drop
	}
	if pkt[14] != 0x45 || pkt[23] != 17 {
		return ruraq.Drop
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
	return ruraq.Pass
}

//ruraq:section cgroup/connect6
func Connect6Endpoint(ctx *ruraq.SockAddr) bool {
	ep := ctx.AddrPort()
	if ctx.Family() == unix.AF_INET6 && ctx.Protocol() == unix.IPPROTO_UDP && ep.Addr().Is6() && ep.Port() == 53 {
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

var TCHookHits [1]uint32

func TCHook(ctx *ruraq.TC) ruraq.Verdict {
	TCHookHits[0] = 1234
	return ruraq.Pass
}

//ruraq:section cgroup/connect6
func Connect6PortOnly(s *ruraq.SockAddr) bool {
	return s.AddrPort().Port() != 443
}

func VerdictXDPNextRejected(_ *ruraq.XDP) ruraq.Verdict { return ruraq.Next }

func VerdictNetfilterTxRejected(_ *ruraq.Netfilter) ruraq.Verdict { return ruraq.Tx }

func VerdictTCNextRejected(_ *ruraq.TC) ruraq.Verdict { return ruraq.Next }

//ruraq:section cgroup_skb/egress
func CgroupEgressCongestion(c *ruraq.CgroupSKB) ruraq.Verdict {
	c.ReportCongestion()
	return ruraq.Pass
}

//ruraq:section cgroup_skb/ingress
func CgroupIngressCongestionRejected(c *ruraq.CgroupSKB) ruraq.Verdict {
	c.ReportCongestion()
	return ruraq.Pass
}

//ruraq:section cgroup/bind4
func CgroupBindBypass(s *ruraq.SockAddr) ruraq.Verdict {
	s.BypassCap()
	return ruraq.Pass
}

//ruraq:section cgroup/connect4
func CgroupConnectBypassRejected(s *ruraq.SockAddr) ruraq.Verdict {
	s.BypassCap()
	return ruraq.Pass
}

//ruraq:section lwt_in
func LWTIPv4Verdict(ctx *ruraq.LWT) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}
	return ipv4Route(uint32(pkt[0]), uint32(len(pkt)))
}

//ruraq:section lwt_out
func LWTIPv4Out(ctx *ruraq.LWT) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}
	return ipv4Route(uint32(pkt[0]), uint32(len(pkt)))
}

//ruraq:section lwt_xmit
func LWTIPv4Xmit(ctx *ruraq.LWT) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}
	return ipv4Route(uint32(pkt[0]), uint32(len(pkt)))
}

func ipv4Route(first, length uint32) ruraq.Verdict {
	// A 20-byte IPv4 header and an 8-byte UDP header precede the payload.
	if first>>4 != 4 || length != 32 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

//ruraq:section lwt_seg6local
func LWTIPv6SegmentVerdict(ctx *ruraq.LWT) ruraq.Verdict {
	// The input has a 40-byte IPv6 header, a 40-byte SRH and UDP.
	pkt := ctx.Bytes()
	if len(pkt) < 1 || pkt[0]>>4 != 6 || len(pkt) != 92 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func XDPPacketMutate(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.Drop
	}
	ethType := binary.BigEndian.Uint16(pkt[12:14])
	seq := binary.LittleEndian.Uint32(pkt[16:20])
	flags := pkt[14]

	var hdr [16]byte
	copy(hdr[:], pkt[:16])
	var fold uint32
	for i := 0; i < 16; i++ {
		fold = (fold << 3) ^ (fold >> 5) ^ uint32(hdr[i])
	}

	binary.BigEndian.PutUint16(pkt[12:14], ethType^0x00ff)
	binary.LittleEndian.PutUint32(pkt[16:20], seq+fold)
	binary.LittleEndian.PutUint32(pkt[20:24], fold)
	pkt[15] = flags ^ 0x5a

	if flags&0x80 != 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func sharedHelperAdd(x uint32) uint32 {
	sum, carry := bits.Add32(x, 1, 0)
	return sum + carry
}

func SharedHelperContextXDP(p *ruraq.XDP) ruraq.Verdict {
	if sharedHelperAdd(uint32(len(p.Bytes()))) > 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func SharedHelperContextTC(p *ruraq.TC) ruraq.Verdict {
	if sharedHelperAdd(uint32(len(p.Bytes()))) > 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func BadXDPContextBoundary(p *ruraq.XDP) ruraq.Verdict {
	sock, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(netip.MustParseAddrPort("127.0.0.1:9999")))
	if err != nil {
		return ruraq.Drop
	}
	_ = sock.Close()
	return ruraq.Pass
}

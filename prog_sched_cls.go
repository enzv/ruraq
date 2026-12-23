// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import "net"

// TC identifies the opaque __sk_buff context used by supported packet
// hooks. The selected hook determines which methods can be used.
type TC struct {
	taskContext
	tcPacket
}

// Redirect requests that the TC classifier redirect the packet to ifindex.
func (*tcPacket) Redirect(ifindex uint32) Verdict {
	panic("ruraq: TC.Redirect is an eBPF compiler intrinsic")
}

// SocketFilter identifies a socket filter program (socket).
type SocketFilter struct {
	taskContext
	roPacket
}

// CgroupSKB identifies a read-only cgroup socket-buffer program. Its
// ingress or egress attach type is selected by the ELF section.
type CgroupSKB struct {
	taskContext
	roPacket
	congestion bool
}

// ReportCongestion signals ECN/congestion on cgroup_skb/egress by setting
// bit 1 of the program's return verdict before exit.
func (c *CgroupSKB) ReportCongestion() {
	c.congestion = true
}

// LWT identifies a lightweight-tunnel packet program. Its operation is
// selected by the ELF section.
type LWT struct {
	taskContext
	roPacket
}

// SKSKB identifies an sk_skb parser or verdict program. The ELF section
// selects the operation.
type SKSKB struct {
	taskContext
	roPacket
}

// Redirect redirects the socket buffer to c. In eBPF, lookup-and-redirect over
// a package-level [N]net.Conn or map[K]net.Conn fuses into bpf_sk_redirect_map
// or bpf_sk_redirect_hash.
func (*SKSKB) Redirect(c net.Conn, ingress bool) Verdict {
	if c == nil {
		return Drop
	}
	return Pass
}

type tcPacket struct {
	// Data is the host-side packet buffer used by tests and native examples.
	Data []byte
}

// Bytes returns the writable linear part of the packet.
func (p *tcPacket) Bytes() []byte { return p.Data }

type roPacket struct {
	// Data is the host-side packet buffer used by tests and native examples.
	Data []byte
}

// Bytes returns a read-only view of the linear part of the packet.
func (p *roPacket) Bytes() []byte { return p.Data }

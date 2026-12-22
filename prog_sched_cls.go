// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

// TC identifies the opaque __sk_buff context used by supported packet
// hooks. The selected hook determines which methods can be used.
type TC struct {
	taskContext
	tcPacket
}

// TCAction is the verdict of a traffic control classifier or action.
type TCAction int32

const (
	// TCOK continues normal packet processing.
	TCOK TCAction = 0
	// TCShot drops the packet.
	TCShot TCAction = 2
	// TCRedirect redirects the packet to an interface selected by Redirect.
	TCRedirect TCAction = 7
)

// Redirect requests that the TC classifier redirect the packet to ifindex.
func (*tcPacket) Redirect(ifindex uint32) TCAction {
	panic("ruraq: TC.Redirect is an eBPF compiler intrinsic")
}

// TCXAction is the verdict of a TCX program.
type TCXAction int32

const (
	// TCXNext continues evaluation with the next TCX program in the chain.
	TCXNext TCXAction = -1
	// TCXPass accepts the packet and stops TCX chain evaluation.
	TCXPass TCXAction = 0
	// TCXDrop discards the packet.
	TCXDrop TCXAction = 2
	// TCXRedirect redirects the packet to an interface selected by Redirect.
	TCXRedirect TCXAction = 7
)

// NetkitAction is the verdict of a netkit program.
type NetkitAction int32

const (
	// NetkitNext continues evaluation with the next netkit program.
	NetkitNext NetkitAction = -1
	// NetkitPass accepts the packet.
	NetkitPass NetkitAction = 0
	// NetkitDrop discards the packet.
	NetkitDrop NetkitAction = 2
	// NetkitRedirect redirects the packet.
	NetkitRedirect NetkitAction = 7
)

// CgroupVerdict is the verdict of a cgroup program with congestion or bind flags.
type CgroupVerdict int32

const (
	// CgroupDeny rejects the cgroup operation or packet.
	CgroupDeny CgroupVerdict = 0
	// CgroupAllow permits the cgroup operation or packet.
	CgroupAllow CgroupVerdict = 1
	// CgroupCongestion signals ECN/congestion on cgroup_skb/egress (bitwise OR with CgroupAllow/CgroupDeny).
	CgroupCongestion CgroupVerdict = 2
	// CgroupBindBypassCap permits binding to a privileged port on cgroup/bind4 and cgroup/bind6.
	CgroupBindBypassCap CgroupVerdict = 2
)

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

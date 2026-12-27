// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"bytes"
	"io"
	"net"
	"net/netip"
	"syscall"
)

// XDP identifies the context parameter of an XDP program. The context
// is opaque; use its packet read methods to access data with bounds checks.
type XDP struct {
	// Data is the host-side packet buffer used by tests and native examples.
	// The compiler replaces Bytes with the packet pointers from the BPF context.
	Data []byte
}

var _ io.ReaderAt = (*XDP)(nil)

// Bytes returns the linear packet bytes. Reacquire them after either resize operation.
func (x *XDP) Bytes() []byte { return x.Data }

// AdjustHead moves the start by delta bytes and invalidates previous packet views.
func (x *XDP) AdjustHead(delta int32) error {
	if delta < 0 || int64(delta) > int64(len(x.Data)) {
		return syscall.EINVAL
	}
	x.Data = x.Data[delta:]
	return nil
}

// AdjustTail moves the end by delta bytes and invalidates previous packet views.
func (x *XDP) AdjustTail(delta int32) error {
	length := int64(len(x.Data)) + int64(delta)
	if length < 0 || length > int64(cap(x.Data)) {
		return syscall.EINVAL
	}
	x.Data = x.Data[:int(length)]
	return nil
}

// Redirect requests XDP redirection to dev. In eBPF, lookup-and-redirect over
// a package-level [N]net.Interface or map[uint32]net.Interface fuses into
// bpf_redirect_map.
func (*XDP) Redirect(dev net.Interface) Verdict {
	if dev.Index == 0 {
		return Drop
	}
	return Redirect
}

// ReadAt reads packet bytes starting at offset off into p, including
// non-linear XDP fragments. Programs using ReadAt are compiled with XDP
// fragment support.
func (x *XDP) ReadAt(p []byte, off int64) (n int, err error) {
	return bytes.NewReader(x.Data).ReadAt(p, off)
}

// RXTimestamp returns the hardware receive timestamp in nanoseconds for the
// packet via bpf_xdp_metadata_rx_timestamp. The timestamp origin and
// availability depend on the NIC driver; callers receive syscall.EOPNOTSUPP
// when the driver does not support the hint and syscall.ENODATA when the
// packet carries no timestamp. On host execution it returns syscall.ENODATA.
func (*XDP) RXTimestamp() (ns uint64, err error) {
	return 0, syscall.ENODATA
}

// RXHash returns the hardware receive hash and RSS hash type (XDP_RSS_TYPE_*)
// for the packet via bpf_xdp_metadata_rx_hash. Both values are in host byte
// order. Availability depends on the NIC driver; callers receive
// syscall.EOPNOTSUPP when unsupported and syscall.ENODATA when absent. On host
// execution it returns syscall.ENODATA.
func (*XDP) RXHash() (hash, rssType uint32, err error) {
	return 0, 0, syscall.ENODATA
}

// RXVLANTag returns the stripped VLAN protocol (TPID, network byte order) and
// tag control information (TCI, host byte order) via
// bpf_xdp_metadata_rx_vlan_tag. Availability depends on the NIC driver;
// callers receive syscall.EOPNOTSUPP when unsupported and syscall.ENODATA when
// no VLAN tag was stripped. On host execution it returns syscall.ENODATA.
func (*XDP) RXVLANTag() (tpid, tci uint16, err error) {
	return 0, 0, syscall.ENODATA
}

// Pull linearizes the first n bytes of a possibly fragmented XDP packet via
// bpf_xdp_pull_data and invalidates previous packet views. On host execution,
// Data is already linear, so Pull succeeds when n <= len(Data) and returns
// syscall.EINVAL otherwise.
func (x *XDP) Pull(n uint32) error {
	if uint64(n) > uint64(len(x.Data)) {
		return syscall.EINVAL
	}
	return nil
}

// TC identifies the opaque __sk_buff context used by supported packet
// hooks. The selected hook determines which methods can be used.
type TC struct {
	// Data is the host-side packet buffer used by tests and native examples.
	Data []byte
}

// Bytes returns the writable linear part of the packet.
func (t *TC) Bytes() []byte { return t.Data }

// Redirect requests that the TC classifier redirect the packet to dev.
func (*TC) Redirect(dev net.Interface) Verdict {
	if dev.Index == 0 {
		return Drop
	}
	return Redirect
}

// MetadataBytes returns the packet's custom metadata buffer via
// bpf_dynptr_from_skb_meta. It panics when called as an ordinary Go method.
func (*TC) MetadataBytes() []byte {
	panic(errIntrinsic)
}

// NetnsCookie returns the network namespace cookie for the packet via
// bpf_get_netns_cookie. It panics when called as an ordinary Go method.
func (*TC) NetnsCookie() uint64 {
	panic(errIntrinsic)
}

// CgroupSKB identifies a read-only cgroup socket-buffer program. Its
// ingress or egress attach type is selected by the ELF section.
type CgroupSKB struct {
	// Data is the host-side packet buffer used by tests and native examples.
	Data       []byte
	congestion bool
}

// Bytes returns a read-only view of the linear part of the packet.
func (c *CgroupSKB) Bytes() []byte { return c.Data }

// ReportCongestion signals ECN/congestion on cgroup_skb/egress by setting
// bit 1 of the program's return verdict before exit.
func (c *CgroupSKB) ReportCongestion() {
	c.congestion = true
}

// NetnsCookie returns the network namespace cookie for the current socket via
// bpf_get_netns_cookie. It panics when called as an ordinary Go method.
func (*CgroupSKB) NetnsCookie() uint64 {
	panic(errIntrinsic)
}

// SocketFilter identifies a socket filter program (socket).
type SocketFilter struct {
	// Data is the host-side packet buffer used by tests and native examples.
	Data []byte
}

// Bytes returns a read-only view of the linear part of the packet.
func (s *SocketFilter) Bytes() []byte { return s.Data }

// NetnsCookie returns the network namespace cookie for the current socket via
// bpf_get_netns_cookie. It panics when called as an ordinary Go method.
func (*SocketFilter) NetnsCookie() uint64 {
	panic(errIntrinsic)
}

// LWT identifies a lightweight-tunnel packet program. Its operation is
// selected by the ELF section.
type LWT struct {
	// Data is the host-side packet buffer used by tests and native examples.
	Data []byte
}

// Bytes returns a read-only view of the linear part of the packet.
func (l *LWT) Bytes() []byte { return l.Data }

// SKSKB identifies an sk_skb parser or verdict program. The ELF section
// selects the operation.
type SKSKB struct {
	// Data is the host-side packet buffer used by tests and native examples.
	Data []byte
}

// Bytes returns a read-only view of the linear part of the packet.
func (s *SKSKB) Bytes() []byte { return s.Data }

// Redirect redirects the socket buffer to c. In eBPF, lookup-and-redirect over
// a package-level [N]net.Conn or map[K]net.Conn fuses into bpf_sk_redirect_map
// or bpf_sk_redirect_hash.
func (*SKSKB) Redirect(c net.Conn, ingress bool) Verdict {
	if c == nil {
		return Drop
	}
	return Pass
}

// NetnsCookie returns the network namespace cookie for the current socket via
// bpf_get_netns_cookie. It panics when called as an ordinary Go method.
func (*SKSKB) NetnsCookie() uint64 {
	panic(errIntrinsic)
}

// Netfilter identifies an IPv4 or IPv6 Netfilter hook invocation.
type Netfilter struct {
	// Data is the host-side packet buffer used by tests and native examples.
	Data []byte
}

var _ io.ReaderAt = (*Netfilter)(nil)

// ReadAt reads packet bytes starting at offset off into p. In eBPF, it
// requires CO-RE and a GPL-compatible BPF object.
func (n *Netfilter) ReadAt(p []byte, off int64) (int, error) {
	if off < 0 || off > int64(len(n.Data)) {
		return 0, io.EOF
	}
	copied := copy(p, n.Data[off:])
	if copied < len(p) {
		return copied, io.EOF
	}
	return copied, nil
}

// FlowDissector identifies the packet view of a flow dissector.
type FlowDissector struct {
	// Data is the host-side packet buffer used by tests and native examples.
	Data []byte
}

// Bytes returns a read-only view of the linear part of the packet.
func (f *FlowDissector) Bytes() []byte { return f.Data }

// SetFlow records IPv4 or IPv6 endpoints and transport metadata in the flow
// keys. transportOffset is the byte offset of the transport header.
func (*FlowDissector) SetFlow(transportOffset uint16, protocol uint8, src, dst netip.AddrPort) {}

// ReusePort identifies a packet selecting a socket in a reuseport group.
type ReusePort struct {
	// Data is the host-side packet buffer used by tests and native examples.
	Data []byte
}

// Bytes returns a read-only view of the linear part of the packet.
func (r *ReusePort) Bytes() []byte { return r.Data }

// SocketMessage identifies a message sent on a sockmap socket.
type SocketMessage struct {
	// Data is the host-side packet buffer used by tests and native examples.
	Data []byte
}

// Bytes returns a read-only view of the linear part of the packet.
func (s *SocketMessage) Bytes() []byte { return s.Data }

// Redirect redirects the socket message to c. In eBPF, lookup-and-redirect
// over a package-level [N]net.Conn or map[K]net.Conn fuses into
// bpf_msg_redirect_map or bpf_msg_redirect_hash.
func (*SocketMessage) Redirect(c net.Conn, ingress bool) Verdict {
	if c == nil {
		return Drop
	}
	return Pass
}

// NetnsCookie returns the network namespace cookie for the current socket via
// bpf_get_netns_cookie. It panics when called as an ordinary Go method.
func (*SocketMessage) NetnsCookie() uint64 {
	panic(errIntrinsic)
}

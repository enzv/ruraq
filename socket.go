// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"net/netip"
	"syscall"

	"golang.org/x/sys/unix"
)

// Sock identifies a cgroup socket event. The ELF section selects the
// operation.
type Sock struct {
	family     uint32 `btf:"bpf_sock.family"`
	socketType uint32 `btf:"bpf_sock.type"`
	protocol   uint8  `btf:"bpf_sock.protocol"`
}

// Family returns the address family of this socket.
func (s *Sock) Family() uint32 { return s.family }

// Type returns the socket type.
func (s *Sock) Type() uint32 { return s.socketType }

// Protocol returns the transport protocol.
func (s *Sock) Protocol() uint8 { return s.protocol }

// NetnsCookie returns the network namespace cookie for the current socket via
// bpf_get_netns_cookie. It panics when called as an ordinary Go method.
func (*Sock) NetnsCookie() uint64 {
	panic(errIntrinsic)
}

// SockAddr identifies a cgroup socket-address event. The ELF section selects
// the operation and address family.
type SockAddr struct {
	family     uint32   `btf:"bpf_sock_addr.family"`
	socketType uint32   `btf:"bpf_sock_addr.type"`
	protocol   uint8    `btf:"bpf_sock_addr.protocol"`
	addr4      [4]byte  `btf:"bpf_sock_addr.user_ip4"`
	addr6      [16]byte `btf:"bpf_sock_addr.user_ip6"`
	portValue  uint32   `btf:"bpf_sock_addr.user_port"`
	bypassCap  bool
	unixPath   string
}

// Family returns the socket address family for this cgroup hook.
func (s *SockAddr) Family() uint32 { return s.family }

// Type returns the socket type for this cgroup hook.
func (s *SockAddr) Type() uint32 { return s.socketType }

// Protocol returns the transport protocol for this cgroup hook.
func (s *SockAddr) Protocol() uint8 { return s.protocol }

// BypassCap permits binding to a privileged port on cgroup/bind4 and
// cgroup/bind6 by setting bit 1 of the program's return verdict before exit.
func (s *SockAddr) BypassCap() {
	s.bypassCap = true
}

// NetnsCookie returns the network namespace cookie for the current socket via
// bpf_get_netns_cookie. It panics when called as an ordinary Go method.
func (*SockAddr) NetnsCookie() uint64 {
	panic(errIntrinsic)
}

// AddrPort returns the socket address and host-order port.
func (s *SockAddr) AddrPort() netip.AddrPort {
	var addr netip.Addr
	switch s.family {
	case unix.AF_INET:
		addr = netip.AddrFrom4(s.addr4)
	case unix.AF_INET6:
		addr = netip.AddrFrom16(s.addr6)
	}
	return netip.AddrPortFrom(addr, uint16(s.portValue))
}

// SetAddrPort replaces the socket address and host-order port.
func (s *SockAddr) SetAddrPort(addr netip.AddrPort) error {
	if !addr.IsValid() {
		return syscall.EINVAL
	}
	s.addr4 = [4]byte{}
	s.addr6 = [16]byte{}
	if addr.Addr().Is4() {
		s.family = unix.AF_INET
		s.addr4 = addr.Addr().As4()
	} else {
		s.family = unix.AF_INET6
		s.addr6 = addr.Addr().As16()
	}
	s.portValue = uint32(addr.Port())
	return nil
}

// SetUnixPath replaces the AF_UNIX sockaddr_un.sun_path in a cgroup UNIX
// socket address hook via bpf_sock_addr_set_sun_path.
func (s *SockAddr) SetUnixPath(path string) error {
	if path == "" || len(path) > 108 {
		return syscall.EINVAL
	}
	s.family = unix.AF_UNIX
	s.unixPath = path
	return nil
}

// SockOpt identifies a cgroup socket-option event. The ELF section selects
// getsockopt or setsockopt.
type SockOpt struct {
	level    int32  `btf:"bpf_sockopt.level"`
	option   int32  `btf:"bpf_sockopt.optname"`
	optLen   int32  `btf:"bpf_sockopt.optlen"`
	retVal   int32  `btf:"bpf_sockopt.retval"`
	optValue []byte `btf:"bpf_sockopt.optval"`
}

// Level returns the requested socket-option protocol level.
func (s *SockOpt) Level() int32 { return s.level }

// Option returns the requested socket option.
func (s *SockOpt) Option() int32 { return s.option }

// Bytes returns the socket-option value buffer.
func (s *SockOpt) Bytes() []byte { return s.optValue }

// SetBytes replaces the socket-option value buffer.
func (s *SockOpt) SetBytes(b []byte) error {
	s.optValue = b
	s.optLen = int32(len(b))
	return nil
}

// RetVal returns the getsockopt result value.
func (s *SockOpt) RetVal() int32 { return s.retVal }

// SetRetVal sets the getsockopt result value.
func (s *SockOpt) SetRetVal(value int32) error {
	s.retVal = value
	return nil
}

// NetnsCookie returns the network namespace cookie for the current socket via
// bpf_get_netns_cookie. It panics when called as an ordinary Go method.
func (*SockOpt) NetnsCookie() uint64 {
	panic(errIntrinsic)
}

// SockOpt reads a socket option via bpf_getsockopt. It panics when called as
// an ordinary Go method.
func (*SockOpt) SockOpt(level, optname int32, dst []byte) error {
	panic(errIntrinsic)
}

// SetSockOpt writes a socket option via bpf_setsockopt. It panics when called
// as an ordinary Go method.
func (*SockOpt) SetSockOpt(level, optname int32, val []byte) error {
	panic(errIntrinsic)
}

// SockOps identifies a TCP callback attached to a cgroup.
type SockOps struct {
	operation      uint32 `btf:"bpf_sock_ops.op"`
	localPortValue uint32 `btf:"bpf_sock_ops.local_port"`
}

// Operation returns the Linux sockops callback code (unix.BPF_SOCK_OPS_*).
func (s *SockOps) Operation() uint32 {
	return s.operation
}

// LocalPort returns the TCP local port in host byte order.
func (s *SockOps) LocalPort() uint16 {
	return uint16(s.localPortValue)
}

// NetnsCookie returns the network namespace cookie for the current socket via
// bpf_get_netns_cookie. It panics when called as an ordinary Go method.
func (*SockOps) NetnsCookie() uint64 {
	panic(errIntrinsic)
}

// SockOpt reads a socket option via bpf_getsockopt. It panics when called as
// an ordinary Go method.
func (*SockOps) SockOpt(level, optname int32, dst []byte) error {
	panic(errIntrinsic)
}

// SetSockOpt writes a socket option via bpf_setsockopt. It panics when called
// as an ordinary Go method.
func (*SockOps) SetSockOpt(level, optname int32, val []byte) error {
	panic(errIntrinsic)
}

// SocketLookup identifies a TCP or UDP socket lookup.
type SocketLookup struct {
	localAddr      netip.Addr
	localPortValue uint32 `btf:"bpf_sk_lookup.local_port"`
}

// AddrPort returns the requested local endpoint as a netip.AddrPort.
func (s *SocketLookup) AddrPort() netip.AddrPort {
	return netip.AddrPortFrom(s.localAddr, uint16(s.localPortValue))
}

// CgroupDevice identifies a cgroup device access event.
type CgroupDevice struct {
	minor uint32 `btf:"bpf_cgroup_dev_ctx.minor"`
}

// Minor returns the requested device's minor number.
func (c *CgroupDevice) Minor() uint32 { return c.minor }

// Sysctl identifies a cgroup sysctl access event.
type Sysctl struct {
	position uint32 `btf:"bpf_sysctl.file_pos"`
}

// Position returns the current byte offset of the sysctl access.
func (s *Sysctl) Position() uint32 { return s.position }

// ksockCreateOpts mirrors Linux struct bpf_ksock_create_opts.
type ksockCreateOpts struct {
	family   uint32
	sockType uint32
	protocol uint32
	flags    uint32
}

// ksockAddr mirrors Linux union bpf_ksock_addr.
type ksockAddr struct {
	raw [28]byte
}

type kernelSocket struct{}

//ruraq:kfunc bpf_ksock_create
func ksockCreate(opts *ksockCreateOpts, optsSize uint32, errOut *int32) *kernelSocket {
	panic(errIntrinsic)
}

//ruraq:kfunc bpf_ksock_connect
func ksockConnect(s *kernelSocket, addr *ksockAddr, addrSize uint32) int32 {
	panic(errIntrinsic)
}

//ruraq:kfunc bpf_ksock_acquire
func ksockAcquire(s *kernelSocket) *kernelSocket {
	panic(errIntrinsic)
}

//ruraq:kfunc bpf_ksock_send
func ksockSend(s *kernelSocket, data *byte, size uint32) int32 {
	panic(errIntrinsic)
}

//ruraq:kfunc bpf_ksock_release
func ksockRelease(s *kernelSocket) {
	panic(errIntrinsic)
}

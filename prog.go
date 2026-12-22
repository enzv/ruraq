// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"bytes"
	"io"
	"net/netip"
	"syscall"
)

// CgroupDevice identifies a cgroup device access event.
type CgroupDevice struct {
	taskContext
	minor uint32 `btf:"bpf_cgroup_dev_ctx.minor"`
}

// Minor returns the requested device's minor number.
func (c *CgroupDevice) Minor() uint32 { return c.minor }

// Sysctl identifies a cgroup sysctl access event.
type Sysctl struct {
	taskContext
	position uint32 `btf:"bpf_sysctl.file_pos"`
}

// Position returns the current byte offset of the sysctl access.
func (s *Sysctl) Position() uint32 { return s.position }

// Sock identifies a cgroup socket event. The ELF section selects the
// operation.
type Sock struct {
	taskContext
	sockMeta
}

// SockAddr identifies a cgroup socket-address event. The ELF section selects
// the operation and address family.
type SockAddr struct {
	taskContext
	sockAddrMeta
	addr4     [4]byte  `btf:"bpf_sock_addr.user_ip4"`
	addr6     [16]byte `btf:"bpf_sock_addr.user_ip6"`
	portValue uint32   `btf:"bpf_sock_addr.user_port"`
}

// AddrPort returns the socket address and host-order port.
func (s *SockAddr) AddrPort() netip.AddrPort {
	return netip.AddrPortFrom(s.Addr(), s.Port())
}

// Addr returns the socket address.
func (s *SockAddr) Addr() netip.Addr {
	if s.Family() == SockFamilyInet {
		return netip.AddrFrom4(s.addr4)
	}
	if s.Family() == SockFamilyInet6 {
		return netip.AddrFrom16(s.addr6)
	}
	return netip.Addr{}
}

// Port returns the socket port in host byte order.
func (s *SockAddr) Port() uint16 { return uint16(s.portValue) }

// SetAddrPort replaces the socket address and host-order port.
func (s *SockAddr) SetAddrPort(addr netip.AddrPort) error {
	if !addr.IsValid() {
		return syscall.EINVAL
	}
	s.addr4 = [4]byte{}
	s.addr6 = [16]byte{}
	if addr.Addr().Is4() {
		s.sockAddrMeta.family = SockFamilyInet
		s.addr4 = addr.Addr().As4()
	} else {
		s.sockAddrMeta.family = SockFamilyInet6
		s.addr6 = addr.Addr().As16()
	}
	s.portValue = uint32(addr.Port())
	return nil
}

type sockAddrMeta struct {
	family     SockFamily `btf:"bpf_sock_addr.family"`
	socketType SockType   `btf:"bpf_sock_addr.type"`
	protocol   IPProto    `btf:"bpf_sock_addr.protocol"`
}

// Family returns the socket address family for this cgroup hook.
func (s *sockAddrMeta) Family() SockFamily { return s.family }

// SocketType returns the socket type for this cgroup hook.
func (s *sockAddrMeta) SocketType() SockType { return s.socketType }

// Protocol returns the transport protocol for this cgroup hook.
func (s *sockAddrMeta) Protocol() IPProto { return s.protocol }

// SockOpt identifies a cgroup socket-option event. The ELF section selects
// getsockopt or setsockopt.
type SockOpt struct {
	taskContext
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

// OptLen returns the socket-option buffer length.
func (s *SockOpt) OptLen() int32 { return s.optLen }

// OptVal returns the socket-option value buffer.
func (s *SockOpt) OptVal() []byte { return s.optValue }

// SetOptVal replaces the socket-option value buffer.
func (s *SockOpt) SetOptVal(value []byte) error {
	s.optValue = value
	return nil
}

// RetVal returns the getsockopt result value.
func (s *SockOpt) RetVal() int32 { return s.retVal }

// SetRetVal sets the getsockopt result value.
func (s *SockOpt) SetRetVal(value int32) error {
	s.retVal = value
	return nil
}

// SockOps identifies a TCP callback attached to a cgroup.
type SockOps struct {
	taskContext
	operation      SockOp `btf:"bpf_sock_ops.op"`
	localPortValue uint32 `btf:"bpf_sock_ops.local_port"`
}

// Operation returns the Linux sockops callback code.
func (s *SockOps) Operation() SockOp {
	return s.operation
}

// LocalPort returns the TCP local port in host byte order.
func (s *SockOps) LocalPort() uint16 {
	return uint16(s.localPortValue)
}

// SocketLookup identifies a TCP or UDP socket lookup.
type SocketLookup struct {
	taskContext
	localAddr      netip.Addr
	localPortValue uint32 `btf:"bpf_sk_lookup.local_port"`
}

// SKAction is the verdict of a socket buffer or message program.
type SKAction int32

const (
	// SKDrop drops the socket buffer or message.
	SKDrop SKAction = iota
	// SKPass passes the socket buffer or message.
	SKPass
)

// AddrPort returns the requested local endpoint as a netip.AddrPort.
func (s *SocketLookup) AddrPort() netip.AddrPort {
	return netip.AddrPortFrom(s.localAddr, s.LocalPort())
}

// Addr returns the local address selected by this lookup.
func (s *SocketLookup) Addr() netip.Addr {
	return s.localAddr
}

// LocalPort returns the local port in host byte order.
func (s *SocketLookup) LocalPort() uint16 {
	return uint16(s.localPortValue)
}

// ReusePort identifies a packet selecting a socket in a reuseport group.
type ReusePort struct {
	taskContext
	roPacket
}

// SocketMessage identifies a message sent on a sockmap socket.
type SocketMessage struct {
	taskContext
	roPacket
}

// FlowDissector identifies the packet view of a flow dissector.
type FlowDissector struct {
	taskContext
	roPacket
}

// FlowVerdict reports whether a flow dissector supplied flow keys.
type FlowVerdict int32

const (
	// FlowParsed reports flow keys set by the program.
	FlowParsed FlowVerdict = 0
	// FlowReject declines to provide flow keys for the packet.
	FlowReject FlowVerdict = 2
)

// SetIPv4Flow records IPv4 endpoints and transport metadata in the flow keys.
// transportOffset is the byte offset of the transport header.
func (*FlowDissector) SetIPv4Flow(transportOffset uint16, protocol IPProto, src, dst netip.AddrPort) {
	panic("ruraq: FlowDissector.SetIPv4Flow is an eBPF compiler intrinsic")
}

// LIRCMode2 identifies one encoded Linux LIRC_MODE2 sample.
type LIRCMode2 struct{}

// Sample returns the encoded sample, including the LIRC mode and value bits.
func (*LIRCMode2) Sample() uint32 {
	panic("ruraq: LIRCMode2.Sample is an eBPF compiler intrinsic")
}

// SockOp identifies a sockops callback.
type SockOp uint32

const (
	// SockOpVoid is the no-operation callback value.
	SockOpVoid SockOp = 0
	// SockOpTimeoutInit identifies timeout initialization.
	SockOpTimeoutInit SockOp = 1
	// SockOpRWNDInit identifies receive-window initialization.
	SockOpRWNDInit SockOp = 2
	// SockOpTCPConnect identifies a TCP connect callback.
	SockOpTCPConnect SockOp = 3
	// SockOpActiveEstablished identifies active connection establishment.
	SockOpActiveEstablished SockOp = 4
	// SockOpPassiveEstablished identifies passive connection establishment.
	SockOpPassiveEstablished SockOp = 5
	// SockOpNeedsECN identifies ECN negotiation.
	SockOpNeedsECN SockOp = 6
	// SockOpBaseRTT identifies the base RTT callback.
	SockOpBaseRTT SockOp = 7
	// SockOpRTO identifies retransmission timeout updates.
	SockOpRTO SockOp = 8
	// SockOpRetrans identifies a retransmission callback.
	SockOpRetrans SockOp = 9
	// SockOpState identifies a TCP state change callback.
	SockOpState SockOp = 10
	// SockOpTCPListen identifies TCP listen initialization.
	SockOpTCPListen SockOp = 11
	// SockOpRTT identifies RTT updates.
	SockOpRTT SockOp = 12
	// SockOpParseHeaderOptions identifies TCP header-option parsing.
	SockOpParseHeaderOptions SockOp = 13
	// SockOpHeaderOptionsLength identifies a header-option length query.
	SockOpHeaderOptionsLength SockOp = 14
	// SockOpWriteHeaderOptions identifies writing TCP header options.
	SockOpWriteHeaderOptions SockOp = 15
)

// SockFamily identifies a socket address family.
type SockFamily uint32

const (
	// SockFamilyUnix identifies Unix-domain sockets.
	SockFamilyUnix SockFamily = 1
	// SockFamilyInet identifies IPv4 sockets.
	SockFamilyInet SockFamily = 2
	// SockFamilyInet6 identifies IPv6 sockets.
	SockFamilyInet6 SockFamily = 10
)

// IPProto identifies an IP transport protocol.
type IPProto uint8

const (
	// IPProtoICMP identifies ICMP.
	IPProtoICMP IPProto = 1
	// IPProtoIGMP identifies IGMP.
	IPProtoIGMP IPProto = 2
	// IPProtoTCP identifies TCP.
	IPProtoTCP IPProto = 6
	// IPProtoUDP identifies UDP.
	IPProtoUDP IPProto = 17
	// IPProtoIPv6 identifies IPv6 encapsulation.
	IPProtoIPv6 IPProto = 41
	// IPProtoICMPv6 identifies ICMPv6.
	IPProtoICMPv6 IPProto = 58
	// IPProtoSCTP identifies SCTP.
	IPProtoSCTP IPProto = 132
)

// SockType identifies a socket type.
type SockType uint32

const (
	// SockStream is a byte-stream socket.
	SockStream SockType = 1
	// SockDgram is a datagram socket.
	SockDgram SockType = 2
	// SockRaw is a raw socket.
	SockRaw SockType = 3
	// SockRDM is a reliably delivered message socket.
	SockRDM SockType = 4
	// SockSeqpacket is a sequenced-packet socket.
	SockSeqpacket SockType = 5
	// SockDCCP is a DCCP socket.
	SockDCCP SockType = 6
	// SockPacket is a packet socket.
	SockPacket SockType = 10
)

// CurrentCPU returns the logical CPU identifier executing the current BPF
// invocation via bpf_get_smp_processor_id. It panics when called as an
// ordinary Go function.
func CurrentCPU() uint32 {
	panic("ruraq: CurrentCPU is an eBPF compiler intrinsic")
}

// Comm holds a Linux task command name in its fixed 16-byte event layout.
type Comm [16]byte

// Bytes returns a view of the name up to the first NUL.
func (c *Comm) Bytes() []byte {
	if n := bytes.IndexByte(c[:], 0); n >= 0 {
		return c[:n]
	}
	return c[:]
}

// String returns the name up to the first NUL.
func (c Comm) String() string { return string(c.Bytes()) }

type taskContext struct {
	PIDValue  uint32
	TIDValue  uint32
	UIDValue  uint32
	GIDValue  uint32
	CommValue Comm
	TaskValue *Task
}

// PID returns the userspace process ID of the current task.
func (t *taskContext) PID() uint32 { return t.PIDValue }

// TID returns the current thread ID.
func (t *taskContext) TID() uint32 { return t.TIDValue }

// UID returns the current task's user ID.
func (t *taskContext) UID() uint32 { return t.UIDValue }

// GID returns the current task's group ID.
func (t *taskContext) GID() uint32 { return t.GIDValue }

// Comm returns the current task's command name.
func (t *taskContext) Comm() (Comm, error) { return t.CommValue, nil }

// Task returns a trusted reference to the current task.
func (t *taskContext) Task() *Task { return t.TaskValue }

// ProbeReadKernel reads a fixed-layout integer or aggregate value from kernel
// memory address via bpf_probe_read_kernel. T must not contain pointers,
// strings, slices, or booleans. Requires a GPL-compatible license.
func ProbeReadKernel[T any](address uintptr) (T, error) {
	panic("ruraq: ProbeReadKernel is an eBPF compiler intrinsic")
}

// ProbeReadUser reads a fixed-layout integer or aggregate value from user-space
// memory address via bpf_probe_read_user. T must not contain pointers, strings,
// slices, or booleans. Requires a GPL-compatible license.
func ProbeReadUser[T any](address uintptr) (T, error) {
	panic("ruraq: ProbeReadUser is an eBPF compiler intrinsic")
}

// PerfEvent is the read-only entry context of a Linux perf event
// program. CompileOptions.KernelBTF supplies its reference ABI.
type PerfEvent struct{ taskContext }

// SamplePeriod returns the sample period reported by the current perf event
// in that event's counter units. It panics when called as an ordinary Go method.
func (*PerfEvent) SamplePeriod() uint64 {
	panic("ruraq: SamplePeriod is an eBPF compiler intrinsic")
}

// Probe is the entry context of a kernel or user probe.
// CompileOptions.KernelBTF supplies the target register layout.
type Probe struct{ taskContext }

// InstructionPointer returns the captured instruction pointer on targets whose
// bpf_user_pt_regs_t BTF defines an unsigned 64-bit ip member.
// It panics when called as an ordinary Go method.
func (*Probe) InstructionPointer() uint64 {
	panic("ruraq: Probe.InstructionPointer is an eBPF compiler intrinsic")
}

// RetProbe is the return context of a kernel or user probe.
type RetProbe struct{ taskContext }

// InstructionPointer returns the captured instruction pointer.
func (*RetProbe) InstructionPointer() uint64 {
	panic("ruraq: RetProbe.InstructionPointer is an eBPF compiler intrinsic")
}

// ReturnValue returns the captured function return register (ax on x86_64).
func (*RetProbe) ReturnValue() uint64 {
	panic("ruraq: RetProbe.ReturnValue is an eBPF compiler intrinsic")
}

// Task projects selected fields of Linux task_struct. References returned by
// a task-aware hook's Task method may be read in the current BPF invocation.
// The Go struct has its own layout, so allocation or conversion to *Task does
// not grant kernel access.
type Task struct {
	PID  int32
	TGID int32
}

// Registers projects the instruction pointer from Linux pt_regs on targets
// whose BTF exposes a 64-bit unsigned ip field.
type Registers struct {
	InstructionPointer uint64
}

// Registers returns a borrowed, read-only view of the task's saved registers.
// The receiver must be a reference returned by a task-aware hook's Task
// method. Registers requires a GPL-compatible BPF object, CO-RE, and the
// bpf_task_pt_regs kernel helper.
// It panics when called as an ordinary Go method.
func (task *Task) Registers() *Registers {
	panic("ruraq: Task.Registers is an eBPF compiler intrinsic")
}

// Acquire obtains a reference that the current BPF invocation owns. The
// receiver must be a trusted borrowed task reference. A nil result needs no
// cleanup. A non-nil result must be released by this invocation.
// Acquire panics when called as an ordinary Go method.
func (task *Task) Acquire() *Task {
	panic("ruraq: Task.Acquire is an eBPF compiler intrinsic")
}

var _ io.Closer = (*Task)(nil)

// Close releases a live non-nil reference returned by Acquire and returns nil.
// It panics when called as an ordinary Go method.
func (task *Task) Close() error {
	panic("ruraq: Task.Close is an eBPF compiler intrinsic")
}

// NetfilterAction is the verdict of a netfilter hook.
type NetfilterAction uint32

const (
	// NetfilterDrop discards the packet.
	NetfilterDrop NetfilterAction = iota
	// NetfilterAccept permits further processing.
	NetfilterAccept
)

// Netfilter identifies an IPv4 or IPv6 Netfilter hook invocation.
type Netfilter struct{ roPacket }

// Packet returns a borrowed, read-only reference to the packet at the hook.
// It requires CO-RE and a GPL-compatible BPF object.
func (*Netfilter) Packet() *netfilterPacket {
	panic("ruraq: Netfilter.Packet is an eBPF compiler intrinsic")
}

type netfilterPacket struct {
	Length uint32
}

type sockMeta struct {
	family     SockFamily `btf:"bpf_sock.family"`
	socketType SockType   `btf:"bpf_sock.type"`
	protocol   IPProto    `btf:"bpf_sock.protocol"`
}

// Family returns the address family of this socket.
func (s *sockMeta) Family() SockFamily {
	return s.family
}

// SocketType returns the socket type.
func (s *sockMeta) SocketType() SockType {
	return s.socketType
}

// Protocol returns the transport protocol.
func (s *sockMeta) Protocol() IPProto {
	return s.protocol
}

// Socket is an opaque, non-allocatable kernel projection of Linux struct socket
// used as a typed hook argument (for example in LSM socket_bind).
type Socket struct{ taskContext }

// Sockaddr is an opaque, non-allocatable kernel projection of Linux
// struct sockaddr used as a typed hook argument (for example in LSM socket_bind).
type Sockaddr struct{}

// KernelSocket is an opaque, kernel-managed BPF socket reference corresponding
// to Linux struct bpf_ksock. It cannot be allocated directly in BPF source;
// obtain owned references through DialUDP or Kptr[KernelSocket].Acquire and
// close them with Close.
type KernelSocket struct{}

var _ io.WriteCloser = (*KernelSocket)(nil)

// DialUDP creates and connects a kernel UDP datagram socket to addr. It is
// permitted only in an admitted sleepable SYSCALL execution contract and
// requires a GPL-compatible license and compatible kernel BTF. The caller owns
// the returned reference on nil error and must release or transfer it. It panics
// when called as an ordinary Go function.
func DialUDP(addr netip.AddrPort) (*KernelSocket, error) {
	panic("ruraq: DialUDP is an eBPF compiler intrinsic")
}

// Write transmits p as a single best-effort UDP datagram on the connected
// kernel socket. It does not consume s and requires an admitted sleepable
// execution contract outside forbidden hooks and RCU critical sections. It
// panics when called as an ordinary Go method.
func (s *KernelSocket) Write(p []byte) (int, error) {
	panic("ruraq: KernelSocket.Write is an eBPF compiler intrinsic")
}

// Close consumes one owned reference to s and returns nil. It panics when
// called as an ordinary Go method.
func (s *KernelSocket) Close() error {
	panic("ruraq: KernelSocket.Close is an eBPF compiler intrinsic")
}

// ksockCreateOpts is the private raw options layout matching Linux
// struct bpf_ksock_create_opts.
type ksockCreateOpts struct {
	family   uint8
	sockType uint8
	protocol uint8
	reserved uint8
}

// ksockAddr is the private raw address union layout matching Linux
// union bpf_ksock_addr.
type ksockAddr struct {
	raw [28]byte
}

//ruraq:kfunc bpf_ksock_create
func ksockCreate(opts *ksockCreateOpts, optsSize uint32, errOut *int32) *KernelSocket {
	panic("ruraq: ksockCreate is an eBPF compiler intrinsic")
}

//ruraq:kfunc bpf_ksock_connect
func ksockConnect(s *KernelSocket, addr *ksockAddr, addrSize uint32) int32 {
	panic("ruraq: ksockConnect is an eBPF compiler intrinsic")
}

//ruraq:kfunc bpf_ksock_acquire
func ksockAcquire(s *KernelSocket) *KernelSocket {
	panic("ruraq: ksockAcquire is an eBPF compiler intrinsic")
}

//ruraq:kfunc bpf_ksock_send
func ksockSend(s *KernelSocket, data *byte, size uint32) int32 {
	panic("ruraq: ksockSend is an eBPF compiler intrinsic")
}

//ruraq:kfunc bpf_ksock_release
func ksockRelease(s *KernelSocket) {
	panic("ruraq: ksockRelease is an eBPF compiler intrinsic")
}

// BinaryParameters is a borrowed projection of Linux struct linux_binprm.
// Its lifetime is limited to the current supported kernel invocation.
type BinaryParameters struct{}

// File returns a random-access reader for the executable file associated
// with the current binary-parameters object. The reader does not own the file.
func (b *BinaryParameters) File() io.ReaderAt {
	panic("ruraq: BinaryParameters.File is an eBPF compiler intrinsic")
}

type kernelFile struct{}

var _ io.ReaderAt = (*kernelFile)(nil)

// ReadAt reads bytes from the executable file at the given offset.
func (f *kernelFile) ReadAt(p []byte, off int64) (int, error) {
	panic("ruraq: kernel file ReadAt is an eBPF compiler intrinsic")
}

type fileDynptr struct {
	opaque [2]uint64
}

//ruraq:kfunc bpf_dynptr_from_file
func fileDynptrFromFile(f *kernelFile, flags uint32, d *fileDynptr) int32 {
	panic("ruraq: file dynptr initialization is an eBPF compiler intrinsic")
}

//ruraq:kfunc bpf_dynptr_file_discard
func fileDynptrDiscard(d *fileDynptr) int32 {
	panic("ruraq: file dynptr discard is an eBPF compiler intrinsic")
}

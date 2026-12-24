// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"io"
	"net"
	"net/netip"
	"syscall"

	"golang.org/x/sys/unix"
)

// Verdict is the unified return verdict of packet, socket, netfilter, and
// cgroup eBPF programs. The zero value (Drop) is fail-closed. The compiler
// validates at compile time that every reaching Verdict is supported by the
// enclosing hook and lowers it to that hook's Linux kernel ABI integer.
type Verdict uint8

const (
	// Drop discards the packet or denies the operation.
	Drop Verdict = iota
	// Pass permits the packet or operation.
	Pass
	// Next continues evaluation with the next program in a TCX or netkit chain.
	Next
	// Tx transmits the packet back out the receiving XDP interface.
	Tx
	// Redirect redirects the packet to a configured target.
	Redirect
	// Aborted reports an XDP program error.
	Aborted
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
	bypassCap bool
}

// BypassCap permits binding to a privileged port on cgroup/bind4 and
// cgroup/bind6 by setting bit 1 of the program's return verdict before exit.
func (s *SockAddr) BypassCap() {
	s.bypassCap = true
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
		s.sockAddrMeta.family = unix.AF_INET
		s.addr4 = addr.Addr().As4()
	} else {
		s.sockAddrMeta.family = unix.AF_INET6
		s.addr6 = addr.Addr().As16()
	}
	s.portValue = uint32(addr.Port())
	return nil
}

type sockAddrMeta struct {
	family     uint32 `btf:"bpf_sock_addr.family"`
	socketType uint32 `btf:"bpf_sock_addr.type"`
	protocol   uint8  `btf:"bpf_sock_addr.protocol"`
}

// Family returns the socket address family for this cgroup hook.
func (s *sockAddrMeta) Family() uint32 { return s.family }

// SocketType returns the socket type for this cgroup hook.
func (s *sockAddrMeta) SocketType() uint32 { return s.socketType }

// Protocol returns the transport protocol for this cgroup hook.
func (s *sockAddrMeta) Protocol() uint8 { return s.protocol }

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

// SocketLookup identifies a TCP or UDP socket lookup.
type SocketLookup struct {
	taskContext
	localAddr      netip.Addr
	localPortValue uint32 `btf:"bpf_sk_lookup.local_port"`
}

// AddrPort returns the requested local endpoint as a netip.AddrPort.
func (s *SocketLookup) AddrPort() netip.AddrPort {
	return netip.AddrPortFrom(s.localAddr, uint16(s.localPortValue))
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

// Redirect redirects the socket message to c. In eBPF, lookup-and-redirect
// over a package-level [N]net.Conn or map[K]net.Conn fuses into
// bpf_msg_redirect_map or bpf_msg_redirect_hash.
func (*SocketMessage) Redirect(c net.Conn, ingress bool) Verdict {
	if c == nil {
		return Drop
	}
	return Pass
}

// FlowDissector identifies the packet view of a flow dissector.
type FlowDissector struct {
	taskContext
	roPacket
}

// SetIPv4Flow records IPv4 endpoints and transport metadata in the flow keys.
// transportOffset is the byte offset of the transport header.
func (*FlowDissector) SetIPv4Flow(transportOffset uint16, protocol uint8, src, dst netip.AddrPort) {
	panic("ruraq: FlowDissector.SetIPv4Flow is an eBPF compiler intrinsic")
}

// LIRCMode2 identifies one encoded Linux LIRC_MODE2 sample.
type LIRCMode2 struct{}

// Sample returns the encoded sample, including the LIRC mode and value bits.
func (*LIRCMode2) Sample() uint32 {
	panic("ruraq: LIRCMode2.Sample is an eBPF compiler intrinsic")
}

// CurrentCPU returns the logical CPU identifier executing the current BPF
// invocation via bpf_get_smp_processor_id. It panics when called as an
// ordinary Go function.
func CurrentCPU() uint32 {
	panic("ruraq: CurrentCPU is an eBPF compiler intrinsic")
}

type taskContext struct {
	CommValue [16]byte
	TaskValue *Task
}

// Comm returns the current task's NUL-padded 16-byte command name.
func (t *taskContext) Comm() ([16]byte, error) { return t.CommValue, nil }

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

// PerfEvent is the read-only entry context of a Linux perf event program.
// Options.KernelBTF supplies its reference ABI.
type PerfEvent struct{ taskContext }

// SamplePeriod returns the sample period reported by the current perf event
// in that event's counter units. It panics when called as an ordinary Go method.
func (*PerfEvent) SamplePeriod() uint64 {
	panic("ruraq: SamplePeriod is an eBPF compiler intrinsic")
}

// Probe is the entry context of a kernel or user probe.
// Options.KernelBTF supplies the target register layout.
type Probe struct{ taskContext }

// InstructionPointer returns the captured instruction pointer on targets whose
// bpf_user_pt_regs_t BTF defines an unsigned 64-bit ip member.
// It panics when called as an ordinary Go method.
func (*Probe) InstructionPointer() uint64 {
	panic("ruraq: Probe.InstructionPointer is an eBPF compiler intrinsic")
}

// RetProbe is the return context of a kernel or user probe.
type RetProbe struct{ Probe }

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

// Registers returns a borrowed, read-only view of the task's saved registers.
// The receiver must be a reference returned by a task-aware hook's Task
// method. Registers requires a GPL-compatible BPF object, CO-RE, and the
// bpf_task_pt_regs kernel helper.
// It panics when called as an ordinary Go method.
func (t *Task) Registers() *unix.PtraceRegs {
	panic("ruraq: Task.Registers is an eBPF compiler intrinsic")
}

// Acquire obtains a reference that the current BPF invocation owns. The
// receiver must be a trusted borrowed task reference. A nil result needs no
// cleanup. A non-nil result must be released by this invocation.
// Acquire panics when called as an ordinary Go method.
func (t *Task) Acquire() *Task {
	panic("ruraq: Task.Acquire is an eBPF compiler intrinsic")
}

var _ io.Closer = (*Task)(nil)

// Close releases a live non-nil reference returned by Acquire and returns nil.
// It panics when called as an ordinary Go method.
func (t *Task) Close() error {
	panic("ruraq: Task.Close is an eBPF compiler intrinsic")
}

// Netfilter identifies an IPv4 or IPv6 Netfilter hook invocation.
type Netfilter struct{ roPacket }

// Packet returns a borrowed, read-only random-access reader for the packet at
// the hook. It requires CO-RE and a GPL-compatible BPF object.
func (n *Netfilter) Packet() io.ReaderAt {
	return &netfilterPacket{data: n.Data}
}

// PacketLen returns the total byte length of the packet at the Netfilter hook.
func (n *Netfilter) PacketLen() uint32 {
	return uint32(len(n.Data))
}

type netfilterPacket struct {
	Length uint32
	data   []byte
}

var _ io.ReaderAt = (*netfilterPacket)(nil)

// ReadAt reads packet bytes starting at offset off into buf.
func (p *netfilterPacket) ReadAt(buf []byte, off int64) (int, error) {
	if off < 0 || off > int64(len(p.data)) {
		return 0, io.EOF
	}
	n := copy(buf, p.data[off:])
	if n < len(buf) {
		return n, io.EOF
	}
	return n, nil
}

type sockMeta struct {
	family     uint32 `btf:"bpf_sock.family"`
	socketType uint32 `btf:"bpf_sock.type"`
	protocol   uint8  `btf:"bpf_sock.protocol"`
}

// Family returns the address family of this socket.
func (s *sockMeta) Family() uint32 {
	return s.family
}

// SocketType returns the socket type.
func (s *sockMeta) SocketType() uint32 {
	return s.socketType
}

// Protocol returns the transport protocol.
func (s *sockMeta) Protocol() uint8 {
	return s.protocol
}

// Socket is an opaque, non-allocatable kernel projection of Linux struct socket
// used as a typed hook argument (for example in LSM socket_bind).
type Socket struct{ taskContext }

// BinaryParameters is a borrowed projection of Linux struct linux_binprm.
// Its lifetime is limited to the current supported kernel invocation.
// It implements io.ReaderAt to read bytes from the executable file.
type BinaryParameters struct{}

var _ io.ReaderAt = (*BinaryParameters)(nil)

// ReadAt reads bytes from the executable file at offset off into p.
func (b *BinaryParameters) ReadAt(p []byte, off int64) (int, error) {
	panic("ruraq: BinaryParameters.ReadAt is an eBPF compiler intrinsic")
}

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
	panic("ruraq: ksockCreate is an eBPF compiler intrinsic")
}

//ruraq:kfunc bpf_ksock_connect
func ksockConnect(s *kernelSocket, addr *ksockAddr, addrSize uint32) int32 {
	panic("ruraq: ksockConnect is an eBPF compiler intrinsic")
}

//ruraq:kfunc bpf_ksock_acquire
func ksockAcquire(s *kernelSocket) *kernelSocket {
	panic("ruraq: ksockAcquire is an eBPF compiler intrinsic")
}

//ruraq:kfunc bpf_ksock_send
func ksockSend(s *kernelSocket, data *byte, size uint32) int32 {
	panic("ruraq: ksockSend is an eBPF compiler intrinsic")
}

//ruraq:kfunc bpf_ksock_release
func ksockRelease(s *kernelSocket) {
	panic("ruraq: ksockRelease is an eBPF compiler intrinsic")
}

type kernelFile struct{}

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

// KernelType marks a struct as a partial projection of a kernel BTF type.
// Embed it as a blank field and set its btf tag to the kernel struct name.
// Every other field in the projection must have a btf tag naming its kernel
// field or field path.
type KernelType struct{ _ [0]func() }

// FieldExists reports whether fieldPath exists in the target kernel's BTF for
// the KernelType projection T. It is an eBPF compiler intrinsic and returns
// false when called as ordinary Go code.
func FieldExists[T any](fieldPath string) bool { return false }

// CPUMap declares a BPF_MAP_TYPE_CPUMAP for XDP CPU redirection.
type CPUMap struct {
	MaxEntries uint32
}

// Redirect requests XDP redirection to the CPU entry at key via
// bpf_redirect_map, returning fallback (Aborted, Drop, Pass, or Tx) if missing.
func (CPUMap) Redirect(key uint32, fallback Verdict) Verdict {
	panic("ruraq: CPUMap.Redirect is an eBPF compiler intrinsic")
}

// XSKMap declares a BPF_MAP_TYPE_XSKMAP for XDP AF_XDP socket redirection.
type XSKMap struct {
	MaxEntries uint32
}

// Redirect requests XDP redirection to the AF_XDP socket at key via
// bpf_redirect_map, returning fallback (Aborted, Drop, Pass, or Tx) if missing.
func (XSKMap) Redirect(key uint32, fallback Verdict) Verdict {
	panic("ruraq: XSKMap.Redirect is an eBPF compiler intrinsic")
}

// Arena declares a BPF_MAP_TYPE_ARENA. MaxPages is a positive compile-time
// capacity in kernel pages. MaxPages cannot exceed 65536, which keeps the
// address range within 4 GiB for supported kernel page sizes. MapExtra
// optionally selects a user mapping address aligned to 64 KiB; the mapping
// must remain within one 4 GiB address window. Arena storage is explicit
// shared BPF memory; it is not Go-managed memory.
//
// The compiler currently accepts only fixed scalar, array, and struct fields
// whose complete layout fits within one 4 KiB page. Allocate and release each
// page allocation on every reachable path. Allocation counts must be positive
// compile-time constants no larger than MaxPages.
type Arena struct {
	MaxPages uint32
	MapExtra uint64
}

// Alloc allocates one fixed-layout value in the arena.
func (Arena) Alloc[T any]() *T {
	panic("ruraq: Arena.Alloc is an eBPF compiler intrinsic")
}

// AllocPages allocates a fixed number of pages from this arena. It returns nil
// on allocation failure. The compiler verifies the constant page count,
// nullable use, pointer bounds, and exactly-once release.
func (Arena) AllocPages[T any](pages uint32) *T {
	panic("ruraq: Arena.AllocPages is an eBPF compiler intrinsic")
}

// Free releases an allocation returned by Alloc or AllocPages. The compiler
// tracks its page count and rejects unproven aliases, double release, leaks,
// and use after release.
func (Arena) Free[T any](object *T) {
	panic("ruraq: Arena.Free is an eBPF compiler intrinsic")
}

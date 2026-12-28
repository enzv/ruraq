// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package ruraq defines the Go API for writing and compiling Linux eBPF
// programs with Ruraq.
//
// Programs are written as ordinary Go functions whose parameter and return
// types identify the target Linux eBPF hook. Package-level variables declare
// BPF maps and shared state using standard Go types wherever possible, and
// Ruraq compiles each matched package ahead of time into a relocatable ELF
// object suitable for standard eBPF loaders.
//
// # Program types
//
// Each eBPF entry function accepts a pointer to a hook context type from this
// package. Packet, socket, netfilter, and cgroup programs return a [Verdict]
// whose zero value ([Drop]) is fail-closed; the compiler verifies that every
// returned verdict is valid for the enclosing hook and lowers it to the
// corresponding Linux kernel ABI code.
//
// Packet-processing hooks expose linear packet bytes or io.ReaderAt views
// across [XDP], [TC], [CgroupSKB], [SocketFilter], [LWT], [SKSKB],
// [SocketMessage], [Netfilter], [FlowDissector], and [ReusePort].
//
// Socket and cgroup control hooks inspect or rewrite kernel metadata across
// [Sock], [SockAddr], [SockOpt], [SockOps], [SocketLookup], [CgroupDevice],
// and [Sysctl].
//
// Tracing, profiling, and system hooks attach to kernel or user events via
// [Tracing], [Tracepoint], [RawTracepoint], [Probe], [RetProbe], [PerfEvent],
// [TaskIter], [Syscall], and [LIRCMode2].
//
// # Maps and kernel primitives
//
// Ruraq lowers native Go declarations directly into Linux BPF maps and
// concurrency primitives without wrapper types: map[K]V becomes a hash map,
// [N]T becomes an array, map[netip.Prefix]V becomes an LPM trie, [N]net.Conn
// becomes a sockmap, make(map[*Task]V) becomes task-local storage, chan<- T
// becomes a ring buffer, and sync/atomic and sync.Mutex lower to BPF atomics
// and spin locks.
//
// Explicit primitives in this package cover Linux BPF facilities with no
// direct Go equivalent. [Arena] declares shared page-backed arena memory with
// optional MapExtra, automatic multi-page sizing in [Arena.Alloc], and
// statically verified page bounds and release paths, while [CPUMap] and
// [XSKMap] declare XDP CPU and AF_XDP redirection maps. [KernelType] and
// [FieldExists] define CO-RE partial projections of kernel BTF structs and
// test field existence at load time. [Task], [TaskFromVPID], [CurrentCPU],
// [BinaryParameters], [Socket], [ProbeReadKernel], and [ProbeReadUser] provide
// opaque kernel handles, task identity, and safe kernel/user memory reads.
//
// # Compilation and testing
//
// Use "go tool ruraq build" from the command line to compile Go packages into
// relocatable eBPF ELF objects. For ahead-of-time programmatic compilation,
// call [Compile] with [Options] to configure package directories, entry
// selection, build tags, ELF section overrides, license strings, BTF emission,
// CO-RE relocations, and custom kernel BTF specifications.
//
// Packet and socket context types such as [XDP], [TC], [SockAddr], and
// [SockOpt] implement host-side behavior in pure Go, so packet-parsing and
// policy logic can be unit-tested with ordinary "go test" in userspace without
// a Linux kernel or elevated privileges. Kernel-only intrinsics such as
// [TaskFromVPID], [ProbeReadKernel], and [FieldExists] panic when called as
// ordinary Go functions.
//
// Use named fields when constructing packet contexts in host tests. [TC],
// [SocketFilter], [SKSKB], and [SocketMessage] now embed an unexported type
// that provides NetnsCookie. Replace positional literals such as ruraq.TC{pkt}
// with ruraq.TC{Data: pkt}.
//
// For the supported Go language subset, lowering rules, and hook reference,
// see the [Ruraq language specification] and the [Ruraq examples].
//
// [Ruraq language specification]: https://ruraq.dev/ref/spec/
// [Ruraq examples]: https://ruraq.dev/examples/
package ruraq

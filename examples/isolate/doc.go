// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Isolating cgroup v2 workloads across four BPF hooks
//
// Enforcing coherent isolation policies on a cgroup v2 workload spans
// device access, sysctl writes, socket options, and ingress traffic.
// This guide combines [ruraq.CgroupDevice], [ruraq.Sysctl],
// [ruraq.SockOpt], and [ruraq.CgroupSKB] in one Go package backed by a
// native Go hash map and a //ruraq:map percpu array.
//
// # Shared policy and denial counters
//
// All four cgroup programs consult policyFlags using integer keys and
// record blocked operations in denyCounts without cross-CPU locks.
//
// snippet isolate.go:policyFlags
// snippet isolate.go:denyCounts
// snippet isolate.go:isDenied
//
// # Enforcing policy across four cgroup hooks
//
// Each hook inspects its typed kernel context and returns true to allow
// or false to deny the operation.
//
// snippet isolate.go:GuardDevice
// snippet isolate.go:GuardSysctl
// snippet isolate.go:GuardSockOpt
// snippet isolate.go:GuardIngress
//
// # Attaching all four hooks to a cgroup v2 directory
//
// User space loads one BPFObjects struct, attaches all four programs to
// the target cgroup v2 path, and detaches them cleanly in reverse order
// on shutdown.
//
// snippet main.go:run
package main

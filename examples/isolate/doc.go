// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Hardening cgroup v2 workloads and shaping egress with ECN congestion signals
//
// Enforcing multi-tenant isolation on a cgroup v2 hierarchy combines device
// gating, sysctl write validation, socket-option clamping, and sliding-window
// egress congestion signaling. This example unifies [ruraq.CgroupDevice],
// [ruraq.Sysctl], [ruraq.SockOpt], and [ruraq.CgroupSKB] in one Go package
// backed by a host-layout configuration array, atomic window counters, and a
// //ruraq:map percpu array.
//
// # Shared configuration and telemetry state
//
// IsolateConfig publishes runtime thresholds from user space while
// windowStart, windowBytes, and hookCounters track egress volume and per-hook
// enforcement outcomes without cross-CPU locks.
//
// snippet isolate.go:IsolateConfig
// snippet isolate.go:isolateConfig
// snippet isolate.go:hookCounters
//
// # Hardening device nodes, sysctl writes, and socket options
//
// GuardDevice blocks raw memory and host-escape device minors while permitting
// standard pseudo-devices. GuardSysctl rejects partial lseek writes at
// non-zero offsets. GuardSockOpt blocks SO_MARK, SO_BINDTODEVICE, and
// IP_HDRINCL, and clamps oversized SO_SNDBUF requests in place via SetBytes.
//
// snippet isolate.go:GuardDevice
// snippet isolate.go:GuardSysctl
// snippet isolate.go:GuardSockOpt
//
// # Sliding-window egress shaping with ECN feedback
//
// ShapeEgress tracks bytes sent within each time window. Traffic below the
// soft limit passes cleanly, ECN-capable packets between the soft and hard
// limits trigger ReportCongestion (NET_XMIT_CN), and traffic exceeding the
// hard limit is dropped. GuardIngress enforces optional ingress drops.
//
// snippet isolate.go:ShapeEgress
// snippet isolate.go:GuardIngress
//
// # Attaching all five hooks to a cgroup v2 directory
//
// User space loads one BPFObjects struct, seeds IsolateConfig, attaches all
// five programs to the target cgroup v2 path, and detaches them cleanly in
// reverse order on shutdown.
//
// snippet main.go:run
package main

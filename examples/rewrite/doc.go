// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// ClusterIP L4 Blue/Green rewriting and rootless privileged binds with cgroup/sock_addr
//
// Rewriting destination addresses during connect(2) and sendmsg(2) lets
// workloads dial a stable ClusterIP for both TCP and UDP while the kernel
// distributes traffic across live replicas. Storing Blue (slot 0) and
// Green (slot 1) tables inside a [2]map[VIPSlot]Backend array-of-maps lets
// userspace stage a new generation and flip activeGen atomically.
//
// # Declaring Blue/Green map-in-map generations and allowlist
//
// generations holds two inner hash maps (Blue and Green) keyed by VIPSlot.
// activeGen selects slot 0 or 1, serviceReplicas holds the replica count N
// per VIPKey, rrCounter drives lock-free round-robin selection, and
// bindAllowlist enables rootless binds on ports below 1024.
//
// snippet rewrite.go:VIPKey
// snippet rewrite.go:VIPSlot
// snippet rewrite.go:Backend
// snippet rewrite.go:generations
//
// # Rewriting TCP connect(2) and UDP sendmsg(2) destinations
//
// Connect4 and SendMsg4 share lookupBackend to pick the next replica from
// the active generation and replace the socket destination via SetAddrPort.
//
// snippet rewrite.go:lookupBackend
// snippet rewrite.go:Connect4
// snippet rewrite.go:SendMsg4
//
// # Permitting rootless privileged binds via BypassCap
//
// Bind4 inspects cgroup/bind4 requests and calls sa.BypassCap() when a
// port below 1024 appears in bindAllowlist.
//
// snippet rewrite.go:Bind4
//
// # Installing generations and attaching cgroup hooks from userspace
//
// The loader populates an inner generation map, installs its FD into
// generations[0], configures serviceReplicas and bindAllowlist,
// and attaches Connect4, SendMsg4, and Bind4 to the cgroup.
//
// snippet main.go:run
package main

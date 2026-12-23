// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Tracing kernel calls with fentry, fexit, CO-RE, and BloomFilter
//
// BTF trampolines (fentry and fexit) let Go programs instrument kernel
// functions with minimal overhead while [ruraq.KernelType] and
// [ruraq.FieldExists] preserve Compile-Once Run-Everywhere (CO-RE)
// portability across kernel releases. This guide pairs them with a
// native Bloom filter (//ruraq:map bloom) for fast PID filtering and a
// per-CPU hash map for contention-free counters.
//
// # CO-RE type projection and kernel state
//
// Declaring a struct with an anonymous ruraq.KernelType field binds it
// to vmlinux BTF without C headers.
//
// snippet trace.go:taskStruct
// snippet trace.go:watchedPIDs
// snippet trace.go:callCounts
//
// # Instrumenting function entry and exit
//
// EnterOpen checks BTF field availability with FieldExists, filters
// the current PID through watchedPIDs, and increments callCounts.
// ExitOpen tracks completed calls on the matching fexit trampoline.
//
// snippet trace.go:EnterOpen
// snippet trace.go:ExitOpen
//
// # Loading and attaching from user space
//
// User space registers target PIDs in the Bloom filter, attaches both
// tracing programs via link.AttachTracing, and reports counts on a
// periodic ticker until shutdown.
//
// snippet main.go:run
package main

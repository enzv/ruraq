// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package bpf implements Ruraq's BPF backend, lowering validated MIR modules
// into BPF instruction streams ready for object serialization.
//
// The backend translates MIR functions, memory regions, and resource plans
// into 64-bit BPF assembly through coordinated passes covering CFG liveness
// analysis, architectural register allocation (R0-R10), and 512-byte stack
// frame layout with spilling and callee-saved preservation. It lowers MIR
// instructions, builtins, standard-library contracts, kernel helpers and
// kfuncs, static and invocation-local maps, atomic operations, spin locks,
// bounded concurrency primitives, defer/recover unwinding, structured log/slog
// record encoding, and software floating point, followed by verifier-safe
// peephole superoptimization over emitted instruction blocks.
//
// Package boundary: internal/bpf consumes MIR, ISA, and object layout
// definitions and must not import internal/loader, internal/check, go/ssa, or
// go/packages (enforced by depguard).
package bpf

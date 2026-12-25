// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package check performs pre-lowering semantic validation, static safety
// proofs, and resource planning over MIR modules.
//
// Before any BPF instructions are emitted, passes in this package verify that
// every reachable operation conforms to the compiler's target and safety
// invariants. They check the supported Go subset and hook restrictions, run
// dataflow, interval value-range, escape, effect, and packet-bounds analyses,
// prove bounded loop termination and finite recursion domains, enforce linear
// ownership for kptr slots, tasks, sockets, and arena memory, and validate
// bounded concurrency primitives, static BPF map descriptors, and stack and
// instruction budgets.
//
// Package boundary: internal/check operates purely on MIR and must not import
// internal/loader, internal/bpf, go/ssa, or go/packages (enforced by
// depguard).
package check

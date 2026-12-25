// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package mir defines the middle-end intermediate representation (MIR) shared
// between Ruraq's frontend loader, static checker, and BPF backend.
//
// MIR decouples analysis and code generation from go/ssa and go/packages by
// capturing each reachable function's control-flow graph, typed instructions
// and values, global declarations, static data layouts, and entry contracts in
// self-contained module structures. It also models memory regions, pointer
// provenance, slice views, proof witnesses, BPF subprogram calling convention
// and frame ABI rules, resource plans, and kernel-call descriptors (BPF
// helpers and kfuncs) with ownership and release metadata.
//
// Package boundary: internal/mir may depend on internal/diag, internal/isa,
// and internal/obj, and must not import internal/loader, internal/check,
// internal/bpf, go/ssa, or go/packages (enforced by depguard).
package mir

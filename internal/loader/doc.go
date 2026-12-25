// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package loader implements Ruraq's Go frontend: package loading, directive
// parsing, static initialization folding, reachability analysis, and SSA-to-MIR
// lowering.
//
// Using golang.org/x/tools/go/packages and go/ssa, this package loads target
// Go packages, filters package diagnostics to the reachable BPF call graph,
// parses //ruraq:* compiler directives and //go:embed assets from source ASTs,
// folds compile-time package initializers and sync.Once targets, and builds
// normalized [ruraq.dev/internal/mir.Module] values via [BuildModuleIR].
//
// All Go toolchain frontend dependencies (go/packages, go/ssa, and go/analysis
// adapters) are isolated inside this package so downstream verification and
// code generation operate exclusively on MIR.
//
// Package boundary: internal/loader produces MIR for the orchestrator and must
// not import sibling stages internal/check or internal/bpf (enforced by
// depguard).
package loader

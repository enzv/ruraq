// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package internal orchestrates the Ruraq Go-to-eBPF compilation pipeline.
//
// Compilation proceeds through four sequential stages separated by package
// boundaries enforced via golangci-lint depguard rules. Frontend loading in
// ruraq.dev/internal/loader loads and type-checks Go packages, parses
// //ruraq:* and //go:embed directives, folds static initializers, discovers
// reachable functions, and lowers go/ssa into MIR. Static verification in
// ruraq.dev/internal/check validates the supported Go subset, proves memory,
// loop, recursion, ownership, and concurrency bounds, plans static BPF maps,
// and enforces compiler budgets over MIR. Backend lowering in
// ruraq.dev/internal/bpf allocates registers and stack frames and lowers MIR
// into BPF instruction streams, and object emission in ruraq.dev/internal/obj
// serializes relocatable 64-bit little-endian ELF objects, BTF/BTF.ext
// metadata, CO-RE relocations, and ELF notes.
//
// This root internal package owns the program entry contract registry shared
// across compilation and reference generation ([ProgramContracts]), resolves
// hook bindings and kernel BTF references, and exposes the top-level build
// entrypoints consumed by the public ruraq package and cmd/ruraq.
package internal

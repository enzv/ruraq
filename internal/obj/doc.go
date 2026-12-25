// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package obj handles 64-bit little-endian BPF ELF object emission, BTF and
// CO-RE encoding, data section layout, and static ELF inspection.
//
// It assembles relocatable ELF sections (.text, program sections, .maps,
// .rodata, .data, .bss, symbol tables, and relocation tables), performs
// content-addressed .rodata interning via [RodataBuilder] and global
// [DataSection] layout, generates .BTF and .BTF.ext sections with Go-to-BTF
// type mapping and CO-RE relocations, encodes conditional .note.slog call-site
// schemas ([SlogNote]), and inspects emitted BPF ELF objects for verification
// and CLI tooling.
//
// Package boundary: internal/obj depends only on internal/diag, internal/isa,
// and cilium/ebpf; it must not import internal/mir, internal/loader,
// internal/check, internal/bpf, go/ssa, or go/packages (enforced by depguard).
package obj

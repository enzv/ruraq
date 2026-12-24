// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Introduction
//
// This document is the specification for the ruraq Go-to-eBPF compiler. It defines the
// accepted Go language subset, the target BPF instruction encoding and conformance
// groups, the register and stack-frame model, pre-lowering safety proofs, the
// relocatable ELF object format, and package-native Go interoperability.
//
// ruraq loads and type-checks Go packages with the Go toolchain, constructs typed
// Static Single Assignment (SSA) graphs, follows calls reachable from each recognized
// entry function, proves safety and boundedness on reachable code, and emits
// little-endian 64-bit BPF machine code. A package may contain ordinary userspace
// code; only the reachable BPF call graph must fit the supported language subset.
// Parse and type errors still fail compilation.
//
// # Notation and conventions
//
// Normative requirements are stated in declarative present tense. Restrictions imposed
// by current compiler lowering, host platforms, or Linux verifier limits are marked
// explicitly as implementation restrictions.
//
// Target integer widths follow RFC 9669 notation. Signed N-bit integers are written sN
// and unsigned N-bit integers are written uN, where N is 8, 16, 32, or 64.
// Architectural registers are written R0 through R10. Negative offsets relative to
// the frame pointer R10 denote stack frame slots.
//
// Syntax and semantic rules are illustrated with code blocks. Comments mark accepted and
// rejected forms:
//
//	func divideChecked(a, b uint32) uint32 {
//		if b == 0 {
//			return 0
//		}
//		return a / b // valid: divisor is proven nonzero on this path
//	}
//
//	func divideUnchecked(a, b uint32) uint32 {
//		return a / b // invalid: cannot be proven safe (divisor may be zero)
//	}
package internal

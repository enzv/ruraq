---
title: "The ruraq Compilation Specification"
description: "Formal specification for Go SSA lowering, pre-lowering safety proofs, ELF/BTF ABI, and package-native Go interoperability (zbpf.go)."
weight: 10
aliases:
  - "/ref/interop/"
  - "/ref/contracts/"
---

The compiler source is the specification. Each section below is rendered from
the Go package documentation on the implementation files that own that
behavior. The tables come from the active entry contracts, kernel-call
registry, diagnostic messages, and compiler limits.

{{< ref-table "spec" >}}

## Appendix

### Diagnostics

{{< ref-table "diagnostics" >}}

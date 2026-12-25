---
title: "Install & Quick Start"
description: "Install ruraq as a Go module tool, compile a Go package into a Linux BPF ELF with zbpf.go bindings, and verify it against the kernel."
weight: 10
---

`ruraq` installs as a standard Go module tool and integrates directly with `go build`, `go vet`, and `go test` without a C compiler or LLVM toolchain.

## 1. Install the tool

Requires Go 1.27+. Add `ruraq` to your Go module:

```sh
go get -tool ruraq.dev/cmd/ruraq@v0
```

## 2. Compile a Go package

Write an ordinary Go package with a supported eBPF entry signature (for example, `func Ingress(*ruraq.XDP) ruraq.Verdict`), then run:

```sh
go tool ruraq build ./...
go vet -vettool=$(go tool -n ruraq) ./...
go test ./...
go build ./...
```

By default, `ruraq build` compiles all discovered entries in each selected package into `<package>.bpf.o` and emits standard `bpf2go/gen` bindings in `zbpf.go` (`LoadBPF`, `LoadBPFObjects`, `BPFSpecs`, `BPFObjects`, `BPFPrograms`, `BPFMaps`, `BPFVariables`). Repositories using `go generate` can place `//go:generate go tool ruraq build` in a package file, and CI can check freshness without writing via `go tool ruraq build -check`.

## 3. Verify against a kernel

Verify a compiled ELF against the running kernel's capabilities (`cilium/ebpf/features`) and BPF verifier without attaching or pinning:

```sh
go tool ruraq verify filter.bpf.o
```

For offline cross-checks against a reference `vmlinux.btf` without kernel privileges:

```sh
go tool ruraq verify -kernel-btf /path/to/vmlinux.btf filter.bpf.o
```

## Supported platforms

**Go toolchain:** Requires **Go 1.27+** (matching `go.mod`). Installing with `go get -tool` builds `ruraq` automatically with your local Go toolchain, while prebuilt release binaries are compiled with the latest verified `stable` Go toolchain and match its Go minor series. See [Standard Library Coverage](/ref/stdlib/) for the empirical stdlib audit results across Linux kernels from CI.

**Compiler host (`ruraq` CLI binaries):** CI cross-build checks (`make check`) validate the `ruraq` CLI and examples on `linux/amd64` and `linux/arm64`. Prebuilt static release binaries (`make release`) are built for Linux across all Go Linux architectures (`LINUX_GOARCHES`): `linux/386`, `linux/amd64`, `linux/arm`, `linux/arm64`, `linux/loong64`, `linux/mips`, `linux/mips64`, `linux/mips64le`, `linux/mipsle`, `linux/ppc64`, `linux/ppc64le`, `linux/riscv64`, and `linux/s390x`. On any supported Go toolchain host, `ruraq` can also be installed directly from source with `go get -tool`.

**Target eBPF bytecode:** `ruraq` emits relocatable 64-bit little-endian eBPF ELF objects (`bpfel`, RFC 9669) with BTF and CO-RE metadata. See the [Release Build Matrix](/build/) for the Linux kernel versions verified in CI.

## Command overview

{{< ref-table "cli" "usage" >}}

For complete flag details, split plans, and `-elf-only` exports, see [Command Documentation](/doc/cmd/). For the language subset, safety proofs, and `zbpf.go` guarantees, see the [Compilation Specification](/ref/spec/) and [Standard Library Coverage](/ref/stdlib/).

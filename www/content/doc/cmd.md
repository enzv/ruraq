---
title: "Command ruraq"
description: "How to compile Go packages into BPF ELF objects, inspect static metadata, verify programs against a running kernel, and check artifact freshness."
weight: 20
---

The `ruraq` command compiles supported Go packages into Linux BPF ELF objects,
generates package-native `zbpf.go` bindings, inspects static ELF metadata, and
verifies compiled programs against the running kernel. The command help blocks
below are generated from the same `ruraq help` output as
[pkg.go.dev/ruraq.dev/cmd/ruraq](https://pkg.go.dev/ruraq.dev/cmd/ruraq).

For the artifact layout, `//go:embed` path rules, determinism guarantees, and
generated `zbpf.go` contract, see
[Packages, artifacts, and Go interoperability](/ref/spec/#Packages_and_Go_interoperability).

## Installation and workflow

Install `ruraq` as a module tool and invoke it through the Go toolchain:

```text
$ go get -tool ruraq.dev/cmd/ruraq@v0
$ go tool ruraq build ./...
$ go build ./...
$ go test ./...
```

Repositories that prefer `go generate` can add `//go:generate go tool ruraq build`
to a Go source file and run `go generate ./...`. Generation is explicit:
`go build` and `go test` never invoke `ruraq` automatically.

## Usage

{{< ref-table "cli" "usage" >}}

## Commands

### ruraq build

{{< ref-table "cli" "build" >}}

#### Common build invocations

| Invocation | Behavior |
| --- | --- |
| `ruraq build` | Discovers all entries in `.`, compiles one grouped ELF (`<package>.bpf.o`), and emits `zbpf.go`. |
| `ruraq build -split` | Compiles one ELF per selected entry (`<entry>.bpf.o`) and emits one `zbpf.go` for the complete set. |
| `ruraq build -entry Ingress` | Selects one entry and emits a single grouped artifact replacing the package's managed set. |
| `ruraq build -o custom.o` | Overrides the single grouped ELF path; the generated Go filename remains `zbpf.go`. |
| `ruraq build -split -o objects/` | Places split entry ELFs in the embeddable subdirectory `objects/`; `zbpf.go` stays in the package root. |
| `ruraq build ./...` | Emits artifacts in each explicitly selected local package containing entries; skips empty unmanaged packages. |
| `ruraq build -elf-only` | Emits raw ELF objects only using `.o` defaults and working-directory-relative `-o`, with no `zbpf.go`. |
| `ruraq build -elf-only -o dist/ ./...` | Exports raw ELF objects for multiple packages into an explicit output directory. |
| `ruraq build -check` | Recomputes the expected managed output set and compares byte for byte with disk without writing. |
| `ruraq build -split -check` | Verifies freshness for a split artifact set without writing. |

#### Kernel BTF resolution

BTF metadata and supported CO-RE relocations are enabled by default in all CLI
build modes; verbose progress writes to `stderr` so `stdout` stays clean. When a
reachable program requires kernel BTF (such as `fentry`, `fexit`, `lsm`,
`btftracepoint`, `struct_ops`, or register-projected probes), `ruraq` loads
`/sys/kernel/btf/vmlinux` lazily by default (or a module-root `vmlinux.btf` when
present). Programs that do not require kernel BTF compile even if
`/sys/kernel/btf/vmlinux` is absent. Pass `-kernel-btf` with a BTF/ELF file or a
directory containing `vmlinux.btf` to override the default for cross-compilation
or reproducible builds.

#### Command validation rules

Invalid flag and target combinations are rejected before writing any output:

1. **Package-level scope in generated mode.** Generated mode requires full Go packages, not an explicit list of `.go` files. File-list compilation requires `-elf-only`.
2. **Local package writes only.** Outputs are written only inside explicitly selected local module or workspace packages. Imported dependencies, the Go module cache, and the standard library are never modified.
3. **Split output directory.** `-split -o` must specify a directory path, even when only one entry matches; `-split -o file.o` is rejected.
4. **Multi-package output rules.** `-o` is rejected on multi-package generated-mode invocations because each package owns its own embeddable output paths. Multi-package `-elf-only` builds require an explicit output directory (`-o dir/`).
5. **Check mode.** `-check -elf-only` is rejected because raw export is not an inventory operation.
6. **Ownership protection.** Raw `-elf-only` builds refuse to overwrite Go source files or any ELF currently owned by a `zbpf.go` inventory.
7. **Entry filtering.** In generated mode, `-entry` replaces the package's managed artifact set rather than appending to a previous binding. A mistyped `-entry` fails before touching or removing any existing managed files. Single-entry exports that leave `zbpf.go` untouched use `-elf-only -entry -o`.

### ruraq list

{{< ref-table "cli" "list" >}}

### ruraq inspect

{{< ref-table "cli" "inspect" >}}

### ruraq verify

{{< ref-table "cli" "verify" >}}

## Static analyzer (`go vet`)

Run the `ruraq` static analyzer alongside standard `go vet` checks to report
entry-point and pre-lowering safety diagnostics during development:

```text
$ go vet -vettool=$(go tool -n ruraq) ./...
```

## Freshness checks in CI

Because `go build` does not run `go generate` automatically, local workflows and
CI verify that committed artifacts match current sources and reachable
dependencies using `-check`:

```text
$ go tool ruraq build -check
$ go tool ruraq build -split -check
```

`-check` recomputes the complete managed artifact set, compares every expected
file byte for byte against disk, and exits non-zero if any owned file is
missing, modified, or obsolete, without writing to the workspace.

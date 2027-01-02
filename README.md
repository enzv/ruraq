<p align="left">
  <a href="https://ruraq.dev/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="www/static/images/brand/ruraq-horizontal-color-dark.svg">
      <source media="(prefers-color-scheme: light)" srcset="www/static/images/brand/ruraq-horizontal-color-light.svg">
      <img src="www/static/images/brand/ruraq-horizontal-color-light.svg" alt="Ruraq" width="300">
    </picture>
  </a>
</p>

> Ruraq (roo-rak) is Quechua for "the builder."

Ruraq is a Go-to-eBPF compiler targeting the eBPF ISA (RFC 9669), including reachable [standard library](https://ruraq.dev/ref/stdlib/) code. There is no C, no clang, no LLVM, and no second type system. Write Go, test with `go test`, and build with `go build`.

```go
package main

//go:generate go tool ruraq build

import (
	"context"
	"log/slog"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"
	"ruraq.dev"
)

func Trace(s *ruraq.SockOps) bool {
	if s.Operation() == unix.BPF_SOCK_OPS_PASSIVE_ESTABLISHED_CB {
		slog.Info("tcp established", "port", s.LocalPort())
	}
	return true
}

func main() {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		panic(err)
	}
	defer objs.Close()

	hook, err := link.AttachCgroup(link.CgroupOptions{
		Path:    "/sys/fs/cgroup",
		Attach:  ebpf.AttachCGroupSockOps,
		Program: objs.Trace,
	})
	if err != nil {
		panic(err)
	}
	defer hook.Close()

	handler := slog.Default().Handler()
	if err := objs.Logs.Copy(context.Background(), handler); err != nil {
		panic(err)
	}
}
```

```sh
go mod init ports
go get -tool ruraq.dev/cmd/ruraq
go generate
go build
sudo ./ports
# 2026/12/21 10:42:01 INFO tcp established port=443
# 2026/12/21 10:42:03 INFO tcp established port=22
```

That program looks ordinary. That is the point.

Behind those thirty lines of Go, Ruraq lowers Go SSA through a typed mid-level IR into eBPF bytecode, applying closed-world specialization, loop and bounds proofs, register and stack coloring, and verifier-aware bytecode optimization and superoptimization (drawing on ideas from K2, Merlin, and EPSO) before emitting BTF and CO-RE relocations. Readable Go compiles into compact bytecode the Linux verifier accepts without asking you to hand-tune registers or fight C headers.

Most eBPF projects live across two languages, two compilers, two type systems, and a layer of glue to keep them aligned. You write the kernel half in restricted C, the user-space half in Go, and spend your time debugging the seam between them. Why not remove the bridge?

Simplicity is hard to design and complicated to build. If we get it right, eBPF is simply Go.

## License

Except where noted, this repository is licensed under the [Apache License, Version 2.0](LICENSE). In-kernel
eBPF programs and their testdata are dual-licensed under [GPL-2.0-only](LICENSE-GPL-2.0-only) and
[BSD-2-Clause](LICENSE-BSD-2-Clause), and documentation
under `www/content/` is licensed under [CC-BY-4.0](LICENSE-CC-BY-4.0).

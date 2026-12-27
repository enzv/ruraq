// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"encoding/binary"
	"strconv"

	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal"
)

// Verdict is the unified return verdict of packet, socket, netfilter, and
// cgroup eBPF programs. The zero value (Drop) is fail-closed. The compiler
// validates at compile time that every reaching Verdict is supported by the
// enclosing hook and lowers it to that hook's Linux kernel ABI integer.
type Verdict uint8

const (
	// Drop discards the packet or denies the operation.
	Drop Verdict = iota
	// Pass permits the packet or operation.
	Pass
	// Next continues evaluation with the next program in a TCX or netkit chain.
	Next
	// Tx transmits the packet back out the receiving XDP interface.
	Tx
	// Redirect redirects the packet to a configured target.
	Redirect
	// Aborted reports an XDP program error.
	Aborted
	// Continue instructs the kernel flow dissector to continue standard dissection.
	Continue
)

// String returns the Go name of the verdict.
func (v Verdict) String() string {
	switch v {
	case Drop:
		return "Drop"
	case Pass:
		return "Pass"
	case Next:
		return "Next"
	case Tx:
		return "Tx"
	case Redirect:
		return "Redirect"
	case Aborted:
		return "Aborted"
	case Continue:
		return "Continue"
	default:
		return "Verdict(" + strconv.Itoa(int(v)) + ")"
	}
}

const errIntrinsic = "ruraq: eBPF compiler intrinsic"

// Options configures ahead-of-time eBPF compilation. License is required.
type Options struct {
	// Dir is the working directory used to resolve package patterns.
	// An empty value defaults to the current directory (".").
	Dir string
	// Entry optionally limits compilation to one named entry function.
	// When empty, all supported entry functions in each matched package
	// are compiled into one ELF object sharing maps.
	Entry string
	// BuildTags selects source files using ordinary Go build-tag rules.
	BuildTags []string
	// Section overrides the default ELF program section for single-entry
	// compilation.
	Section string
	// License is the license string stored in the ELF object.
	License string
	// ByteOrder selects the eBPF target byte order. Nil defaults to little
	// endian; other byte orders are currently rejected.
	ByteOrder binary.ByteOrder
	// EnableBTF adds function and scalar type metadata to the ELF object.
	EnableBTF bool
	// EnableCORE enables the supported kernel field relocations and also
	// includes the local BTF required to apply them.
	EnableCORE bool
	// KernelBTF overrides the default kernel BTF source (/sys/kernel/btf/vmlinux)
	// for kernel types and hook prototypes. When nil, the default kernel BTF is
	// loaded lazily only if a reachable program requires it.
	KernelBTF *btf.Spec
}

// Compile compiles supported entry functions in each Go package matched by
// patterns into relocatable ELF objects, returning a map from Go package
// import path to ELF bytes. An empty patterns slice selects the package in
// opts.Dir. Callers needing *ebpf.CollectionSpec or kernel loading can pass
// the returned bytes to ebpf.LoadCollectionSpecFromReader.
func Compile(opts *Options, patterns ...string) (map[string][]byte, error) {
	dir := "."
	entry := ""
	if opts != nil {
		if opts.Dir != "" {
			dir = opts.Dir
		}
		entry = opts.Entry
	}
	compiled, err := internal.CompilePackageELFs(dir, patterns, entry, compilerOptions(opts))
	if err != nil {
		return nil, err
	}
	objects := make(map[string][]byte, len(compiled))
	for _, object := range compiled {
		objects[object.PackagePath] = object.Object
	}
	return objects, nil
}

func compilerOptions(opts *Options) *internal.Options {
	if opts == nil {
		return nil
	}
	return &internal.Options{
		BuildTags:  opts.BuildTags,
		Section:    opts.Section,
		License:    opts.License,
		ByteOrder:  opts.ByteOrder,
		EnableBTF:  opts.EnableBTF,
		EnableCORE: opts.EnableCORE,
		KernelBTF:  opts.KernelBTF,
	}
}

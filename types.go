// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

// KernelType marks a struct as a partial projection of a kernel BTF type.
// Embed it as a blank field and set its btf tag to the kernel struct name.
// Every other field in the projection must have a btf tag naming its kernel
// field or field path.
type KernelType struct{ _ [0]func() }

// FieldExists reports whether fieldPath exists in the target kernel's BTF for
// the KernelType projection T. It is an eBPF compiler intrinsic and returns
// false when called as ordinary Go code.
func FieldExists[T any](fieldPath string) bool { return false }

// CPUMap declares a BPF_MAP_TYPE_CPUMAP for XDP CPU redirection.
type CPUMap struct {
	MaxEntries uint32
}

// Redirect requests XDP redirection to the CPU entry at key via
// bpf_redirect_map, returning fallback (Aborted, Drop, Pass, or Tx) if missing.
func (CPUMap) Redirect(key uint32, fallback Verdict) Verdict {
	panic("ruraq: CPUMap.Redirect is an eBPF compiler intrinsic")
}

// XSKMap declares a BPF_MAP_TYPE_XSKMAP for XDP AF_XDP socket redirection.
type XSKMap struct {
	MaxEntries uint32
}

// Redirect requests XDP redirection to the AF_XDP socket at key via
// bpf_redirect_map, returning fallback (Aborted, Drop, Pass, or Tx) if missing.
func (XSKMap) Redirect(key uint32, fallback Verdict) Verdict {
	panic("ruraq: XSKMap.Redirect is an eBPF compiler intrinsic")
}

// Arena declares a BPF_MAP_TYPE_ARENA. MaxPages is a positive compile-time
// capacity in kernel pages. MaxPages cannot exceed 65536, which keeps the
// address range within 4 GiB for supported kernel page sizes. MapExtra
// optionally selects a user mapping address aligned to 64 KiB; the mapping
// must remain within one 4 GiB address window. Arena storage is explicit
// shared BPF memory; it is not Go-managed memory.
//
// The compiler currently accepts only fixed scalar, array, and struct fields
// whose complete layout fits within one 4 KiB page. Allocate and release each
// page allocation on every reachable path. Allocation counts must be positive
// compile-time constants no larger than MaxPages.
type Arena struct {
	MaxPages uint32
	MapExtra uint64
}

// Alloc allocates one fixed-layout value in the arena.
func (Arena) Alloc[T any]() *T {
	panic("ruraq: Arena.Alloc is an eBPF compiler intrinsic")
}

// AllocPages allocates a fixed number of pages from this arena. It returns nil
// on allocation failure. The compiler verifies the constant page count,
// nullable use, pointer bounds, and exactly-once release.
func (Arena) AllocPages[T any](pages uint32) *T {
	panic("ruraq: Arena.AllocPages is an eBPF compiler intrinsic")
}

// Free releases an allocation returned by Alloc or AllocPages. The compiler
// tracks its page count and rejects unproven aliases, double release, leaks,
// and use after release.
func (Arena) Free[T any](object *T) {
	panic("ruraq: Arena.Free is an eBPF compiler intrinsic")
}

---
title: "The ruraq Compilation Specification"
description: "Formal specification for Go SSA lowering, pre-lowering safety proofs, ELF/BTF ABI, and package-native Go interoperability (zbpf.go)."
weight: 10
aliases:
  - "/ref/interop/"
  - "/ref/contracts/"
---

This specification is maintained directly in this document. The embedded
reference tables are generated from the compiler's live entry contracts,
kernel-call registry, diagnostic definitions, and implementation limits.

## Introduction and notation {#Introduction}

This document is the specification for the ruraq Go-to-eBPF compiler. It defines the accepted Go language subset, the target BPF instruction encoding and conformance groups, the register and stack-frame model, pre-lowering safety proofs, the relocatable ELF object format, and package-native Go interoperability.

ruraq loads and type-checks Go packages with the Go toolchain, constructs typed Static Single Assignment (SSA) graphs, follows calls reachable from each recognized entry function, proves safety and boundedness on reachable code, and emits little-endian 64-bit BPF machine code. A package may contain ordinary userspace code; only the reachable BPF call graph must fit the supported language subset. Parse and type errors still fail compilation.

### Notation and conventions {#Notation_and_conventions}

Normative requirements are stated in declarative present tense. Restrictions imposed by current compiler lowering, host platforms, or Linux verifier limits are marked explicitly as implementation restrictions.

Target integer widths follow RFC 9669 notation. Signed `N`-bit integers are written `sN` and unsigned `N`-bit integers are written `uN`, where `N` is `8`, `16`, `32`, or `64`. Architectural registers are written `R0` through `R10`. Negative offsets relative to the frame pointer `R10` denote stack frame slots.

Syntax and semantic rules are illustrated with code blocks. Comments mark accepted and rejected forms:

```go
func divideChecked(a, b uint32) uint32 {
	if b == 0 {
		return 0
	}
	return a / b // valid: divisor is proven nonzero on this path
}

func divideUnchecked(a, b uint32) uint32 {
	return a / b // invalid: cannot be proven safe (divisor may be zero)
}
```

## Compilation model and reachability {#Compilation_model_and_reachability}

Ordinary Go calls are compiled from reachable code regardless of package origin. Package identity matters for Go semantics and exact intrinsic binding. A package path alone cannot justify rejection, omission of a call edge, or an assumption about memory effects.

Compatibility is determined per reachable operation rather than per imported package. Standard library packages, external Go modules, and local packages are lowered identically through the Go frontend.

Every reachable call resolves via its type-checked `*types.Func` identity, receiver type, and instantiated type arguments rather than source spelling or import aliases. Each resolved call follows one of three outcomes: an ordinary Go body is lowered with its reachable callees; a recognized semantic operation is checked against its contract and lowered directly; or an unsupported operation stops compilation with a source position and call chain.

Declarations without a Go SSA body (assembly stubs or runtime-linked functions) are rejected unless they are explicitly recognized semantic operations. User-defined functions or methods sharing the name of a recognized operation remain ordinary Go calls.

### Entry points and execution contracts {#Entry_points_and_execution_contracts}

An entry function binds a Go function to a Linux BPF program type through its Go signature and ELF section. Entry contracts define the program type, context type, return ABI, ELF section, target binding, and context-field permissions. Semantic validation, code generation, and the generated reference tables below all consume the same registry.

The `main` function of `package main` is a userspace entry point and is rejected as a BPF hook.

#### Common entry contracts {#Common_entry_contracts}

Common entries include:

- XDP: `func(*ruraq.XDP) ruraq.Verdict`, section `xdp`.
- TC classifier: `func(*ruraq.TC) ruraq.Verdict`, section `classifier`.
- Tracepoint: `func(*ruraq.Tracepoint)`, section `tracepoint`.
- Raw syscall tracepoint: `func(*ruraq.RawTracepoint)`, section `raw_tp/sys_enter`.
- BPF syscall: `func(*ruraq.Syscall) error`, section `syscall`.

Observation hooks return no value. XDP, TC, TCX, Netkit, socket, Netfilter, and cgroup verdict hooks return [`ruraq.Verdict`](https://pkg.go.dev/ruraq.dev/#Verdict), validated at compile time against the enclosing hook's allowed verdict set and lowered to the Linux kernel ABI integer. Flow-dissector hooks return `bool` (`true` lowers to `BPF_OK`, `false` to `BPF_DROP`). Cgroup congestion and bind-capability modifiers are expressed via [`ruraq.CgroupSKB.ReportCongestion`](https://pkg.go.dev/ruraq.dev/#CgroupSKB.ReportCongestion) and [`ruraq.SockAddr.BypassCap`](https://pkg.go.dev/ruraq.dev/#SockAddr.BypassCap). Syscall, LSM, and `fmod_ret` hooks return `error`; every reaching outcome must be proven `nil` or a bounded Linux [`syscall.Errno`](https://pkg.go.dev/syscall/#Errno) (including errors propagated from audited errno-producing operations such as [`net.DialUDP`](https://pkg.go.dev/net/#DialUDP) and [`ruraq.ProbeReadUser`](https://pkg.go.dev/ruraq.dev/#ProbeReadUser) through locals, joins, or direct helper calls), while sentinel-bearing errors such as [`io.ErrShortWrite`](https://pkg.go.dev/io/#ErrShortWrite) or [`io.EOF`](https://pkg.go.dev/io/#EOF) must be translated explicitly at the boundary.

Programmatic ahead-of-time compilation uses [`ruraq.Compile`](https://pkg.go.dev/ruraq.dev/#Compile) with [`ruraq.Options`](https://pkg.go.dev/ruraq.dev/#Options).

Package `ruraq` defines typed context parameters across packet hooks (`XDP`, `TC`, `CgroupSKB`, `SocketFilter`, `LWT`, `SKSKB`, `Netfilter`, `FlowDissector`, `ReusePort`, `SocketMessage`), socket and cgroup hooks (`Sock`, `SockAddr`, `SockOpt`, `SockOps`, `SocketLookup`, `CgroupDevice`, `Sysctl`), and tracing, probe, and system hooks (`Tracing`, `Tracepoint`, `RawTracepoint`, `Probe`, `RetProbe`, `PerfEvent`, `TaskIter`, `Syscall`, `LIRCMode2`). Contracts sharing an opaque context type are disambiguated by a `//ruraq:section` directive specifying the ELF section. The complete inventory of active program contracts is listed in [Program contracts](#Program_contracts) below.

#### Raw syscall tracepoints {#Raw_syscall_tracepoints}

An entry of type `func(*ruraq.RawTracepoint)` compiles for the non-sleepable `sys_enter` raw tracepoint under section `raw_tp/sys_enter` or `raw_tracepoint/sys_enter`. Calling [`ruraq.RawTracepoint.Arg`](https://pkg.go.dev/ruraq.dev/#RawTracepoint.Arg) with index `1` reads the 64-bit syscall number on `sys_enter` (or the syscall return value under `raw_tp/sys_exit` / `raw_tracepoint/sys_exit`), while leaving the preceding register frame slot opaque.

Implementation restriction: kfunc calls are rejected in raw syscall tracepoint entries.

#### BTF trampolines, extensions, LSM hooks, and `struct_ops` {#BTF_trampolines_extensions_LSM_hooks_and_struct_ops}

BTF-typed contracts resolve kernel prototypes lazily from `/sys/kernel/btf/vmlinux` by default, or from an explicit `-kernel-btf` override for cross-compilation and reproducible builds. Entry parameters must match the integer widths and signedness of the 8-byte trampoline slots in the reference BTF prototype.

```go
//ruraq:section fexit/close_fd
func ObserveExit(fd uint32, result int32) int32 {
	return 0
}

//ruraq:section lsm/mmap_addr
func RestrictMmap(addr uint64, prev int32) int32 {
	if prev != 0 {
		return prev // valid: propagates nonzero previous decision
	}
	if addr < 0x10000 {
		return -1 // valid: negative errno when prev == 0
	}
	return 0
}

//ruraq:section struct_ops (bpf_testmod_ops:test_1)
func TestCallback() int32 {
	return 1
}
```

For `freplace/<function>`, reference BTF must come from the target BPF program, the target must have global BTF linkage (declared in Go with `//ruraq:export` or `//ruraq:export <symbol>`), and its parameters must fit within the five-register BPF limit and return `int32`.

For `struct_ops`, a package-level table variable annotated with `//ruraq:structopstable <btf_type>` binds callback entries whose `//ruraq:section struct_ops` directives reference that table.

For external kernel symbols, an uninitialized package-level pointer variable annotated with `//ruraq:ksym <symbol>` or `//ruraq:ksym <symbol> weak` emits a typed `BTF_VAR_GLOBAL_EXTERN` entry in `.ksyms` (with `STB_WEAK` when `weak` is specified) so loaders resolve missing optional kernel symbols to `nil`.

### Program contracts {#Program_contracts}

{{< ref-table "contracts" >}}

### Calls and dispatch {#Calls_and_dispatch}

Call planning resolves reachable functions, static function values, interfaces, methods, and generic instantiations before BPF code generation. Finite target sets become direct calls with compiler-owned dispatch tags. Dynamic dispatch and unsupported closure captures are rejected.

## Types, operators, and built-ins {#Types_and_representation}

### Booleans and integers {#Booleans_and_integers}

Booleans, fixed-width signed integers (`int8` through `int64`), fixed-width unsigned integers (`uint8` through `uint64`), and native `int`, `uint`, and `uintptr` are supported on a 64-bit source ABI. Operations on sub-64-bit integers normalize results to preserve exact Go truncation and sign-extension semantics.

### Floating-point and complex values {#Floating_point_values}

`float32` and `float64` support IEEE 754 software arithmetic (`+`, `-`, `*`, `/`, unary `-`), relational comparisons, `min` and `max`, integer and float-width conversions, and raw bit conversions via `math.Float32bits`, `math.Float32frombits`, `math.Float64bits`, and `math.Float64frombits`.

Comparisons map non-NaN IEEE 754 bit patterns to signed integer order keys, classify NaN as unordered, and equate negative zero with positive zero. `complex64` and `complex128` arithmetic (`+`, `-`, `*`, `/`, unary `-`), conversions, and the `real`, `imag`, and `complex` built-ins lower in software on fixed-layout stack storage. Floating-point and complex values are excluded from cross-domain BPF map key and value layouts.

### Arrays and structs {#Arrays_and_structs}

Fixed arrays and structs composed of supported types live on the local BPF stack using Go ABI sizes, alignments, and field offsets. Assignments, copies, and direct subprogram arguments preserve Go value semantics. Dynamic array indexing requires range analysis to prove `0 <= i < len(a)`.

Promoted field keys in struct literals and promoted field selectors through nested value embeddings follow Go selection and shadowing rules whenever every path has a fixed supported layout.

### Closed Go error and address subsets {#Closed_Go_error_and_address_subsets}

The built-in `error` interface is supported over a closed dynamic-type domain: `nil`, [`syscall.Errno`](https://pkg.go.dev/syscall/#Errno) (preserving `error(syscall.Errno(0)) != nil`), [`io.ErrShortWrite`](https://pkg.go.dev/io/#ErrShortWrite), and [`io.EOF`](https://pkg.go.dev/io/#EOF), together with `==`/`!=` and [`errors.Is`](https://pkg.go.dev/errors/#Is). Unsupported dynamic error types are rejected.

The bounded `net/netip` subset supports address and prefix inspection, constant `MustParseAddr`, `MustParseAddrPort`, and `MustParsePrefix`, and zero values using a private invocation-local representation that is rejected in public map ABI and unsafe operations. Socket hooks expose typed [`ruraq.SockAddr.AddrPort`](https://pkg.go.dev/ruraq.dev/#SockAddr.AddrPort) and host-order [`ruraq.SockOps.LocalPort`](https://pkg.go.dev/ruraq.dev/#SockOps.LocalPort) values. The supported `time` subset represents [`time.Now`](https://pkg.go.dev/time/#Now) as monotonic uptime and supports `Since`, `Add`, `Sub`, comparisons, and integer duration accessors; wall-clock formatting and sleeping require Go runtime semantics.

### Operators and shifts {#Operators_and_shifts}

Arithmetic (`+`, `-`, `*`, `/`, `%`), bitwise (`&`, `&^`, `|`, `^`), unary (`+`, `-`, `^`), logical, comparison, and integer conversion operators preserve Go semantics on supported integer widths.

Division and remainder require a provably nonzero divisor along every reaching path. The right operand of a shift must have unsigned integer type; shift counts greater than or equal to the operand width preserve Go zero-fill for unsigned operands and sign-fill for signed operands.

Implementation restriction: signed shift counts are rejected at compile time even when provably non-negative.

```go
func shiftLeft(x uint32, n uint32) uint32 {
	return x << n // valid: unsigned shift count
}

func shiftSigned(x uint32, n int) uint32 {
	return x << n // invalid: signed shift count
}
```

### Built-in functions {#Built_in_functions}

```go
func builtinExamples(a, b uint32, dst, src [8]byte, meta PacketMeta) {
	// min and max: fixed-width integers, bounded strings, or float32 / float64 of one width
	m := min(a, b)

	// copy and clear: local fixed-backed slices of pointer-free elements
	copied := copy(dst[:], src[:])
	clear(dst[:])

	// new(T) vs new(x): non-escaping local storage
	pZero := new(PacketMeta) // zeroed on every execution, including in loops
	pCopy := new(meta)       // evaluates meta once and copies without aliasing

	// unsafe queries: compile-time Go source type layout
	sz := unsafe.Sizeof(PacketMeta{})
	al := unsafe.Alignof(PacketMeta{})
	off := unsafe.Offsetof(PacketMeta{}.Proto)
}
```

The compiler keeps non-escaping locals on the BPF stack when the frame fits. It can promote larger locals to a hidden per-CPU scratch map. A promoted pointer cannot escape its function or be used across concurrent re-entry.

Floating-point `min` and `max` propagate NaN, prefer `-0` for `min` and `+0` for `max`, and preserve the first argument on equal nonzero values. `copy([]byte, string)` and `clear` on maps are rejected. An `unsafe.Alignof` operand with a compile-time-known type size is not evaluated at run time.

## Control flow, loops, recursion, and defer {#Statements_and_control_flow}

### Control flow and loops {#Control_flow_and_loops}

`if`, short-circuit boolean expressions, `switch`, `break`, `continue`, labels, `goto`, and `fallthrough` lower through the SSA control-flow graph.

Canonical `for` loops use a zero-based induction variable incremented by one against a stable `<` bound of the same integer type. `range` is supported over integers, fixed arrays (preserving copy semantics and Go's constant-length index-only evaluation rule), pointers to arrays, fixed-backed slices, and Go 1.23+ range-over-func iterators (`iter.Seq` and `iter.Seq2`, desugared inline into the MIR control-flow graph with `return false` translated to a direct exit jump).

Loop lowering uses a hybrid strategy based on MIR CFG natural-loop bounds and target kernel BTF capabilities. Small constant-bounded loops (at most 64 iterations and at most 2,048 estimated instructions) always lower to classic portable BPF jumps, preserving compatibility with Linux 5.15 and 6.1. When target BTF provides Linux 6.4+ open-coded numeric iterators (`struct bpf_iter_num` together with `bpf_iter_num_new`, `bpf_iter_num_next`, and `bpf_iter_num_destroy`), larger static loops and runtime-bounded ascending unit-stride counted loops with proven bounds `0 <= start <= end <= 1_000_000` (and no `defer` registered inside the loop body) lower to `bpf_iter_num`. The compiler reserves an 8-byte-aligned stack iterator slot per loop and emits `bpf_iter_num_destroy` in LIFO order along every exit edge, `break`, and early return before running enclosing `defer` calls. When target BTF exposes Linux 7.4+ scalar evolution (`HasSCEV`), constant-stride `|step| > 1` convergent scalar loops without call clobbers also lower natively. When target BTF lacks `bpf_iter_num`, classic lowering is used for feasible small bounds and loops exceeding classic verifier limits are rejected with a diagnostic requesting a smaller constant bound or Linux 6.4+ `-kernel-btf`.

```go
func sumBytes(buf [16]byte, n uint32) uint32 {
	if n > 16 {
		n = 16
	}
	var sum uint32
	for i := uint32(0); i < n; i++ { // valid: canonical bounded loop
		sum += uint32(buf[i])
	}
	return sum
}

func unboundedLoop(x uint32) uint32 {
	for x > 0 { // invalid: cannot be proven safe (no canonical bound)
		x--
	}
	return x
}
```

Acyclic `defer` statements are supported for direct scalar subprogram calls and XDP or TC packet accesses. Deferred arguments evaluate at the `defer` site and execute in LIFO order on every normal return.

### Bounded recursion {#Bounded_recursion}

Unbounded recursion is rejected. A pure scalar recursive strongly connected component is accepted when every synchronous entry call takes one integer argument, returns one integer result, has no captures, and has a flow-sensitive integer range of at most 16 distinct values that each terminate within 64 recursive calls and 100,000 IR evaluation steps.

```go
func fact(n uint32) uint32 {
	if n <= 1 {
		return 1
	}
	return n * fact(n-1)
}

func Compute(ctx *ruraq.XDP) ruraq.Verdict {
	packet := ctx.Bytes()
	if len(packet) == 0 {
		return ruraq.Drop
	}
	n := uint32(packet[0])
	if n > 12 {
		return ruraq.Drop
	}
	_ = fact(n) // valid: domain [0..12] has 13 <= 16 values; lowered to finite dispatch
	return ruraq.Pass
}
```

Every value in the proven domain is evaluated at compile time under Go integer wrap semantics, and lowering emits a direct dispatch over the exact results with zero recursive BPF frames.

### Defers and recovered panic {#Defers_and_recovered_panic}

Supported `defer` statements are expanded into explicit control flow so releases and deferred scalar calls run on every normal exit path. The compiler tracks supported resource releases and rejects deferred calls whose Go runtime behavior cannot be represented in a BPF invocation.

General `panic` and `recover` are rejected.

Implementation restriction: one bounded recovered form is accepted when a zero-argument helper has one named scalar result, one to three direct `defer` closures updating that result with fixed-width scalar arithmetic, and one constant explicit `panic` in a single straight-line block whose final registered closure calls `recover` directly and discards the payload.

## Memory model, proofs, and linear ownership {#Memory_regions_and_lifetimes}

Before emitting BPF bytecode, the validator runs static analyses over the reachable SSA graph. Region and lifetime facts describe where a value points, how it may be used, and when the verifier considers it valid. Packet views, stack storage, map values, kernel pointers, and owned objects have distinct provenance. Safety checks reject escapes, invalidated packet views, and memory accesses without a dominating bounds proof.

### Memory regions and pointer provenance {#Memory_regions_and_pointer_provenance}

Every SSA pointer value is tracked to a memory region. Pointer arithmetic, dereferences, mutations, and escapes are checked against that region's rules.

Entry contexts are opaque and can only be used through supported context methods. [`ruraq.XDP.Bytes`](https://pkg.go.dev/ruraq.dev/#XDP.Bytes) and the equivalent packet methods allow bounded slice reads and writes; refresh the slice after [`ruraq.XDP.AdjustHead`](https://pkg.go.dev/ruraq.dev/#XDP.AdjustHead) or [`ruraq.XDP.AdjustTail`](https://pkg.go.dev/ruraq.dev/#XDP.AdjustTail).

Local storage includes [`ruraq.Arena.Alloc`](https://pkg.go.dev/ruraq.dev/#Arena.Alloc), `new(T)`, fixed arrays, and structs. Access must be in bounds. Large non-escaping values may use a hidden per-CPU scratch map.

Map values come from native map or slice indexing and from `.data` and `.bss` globals. Check the map lookup's `ok` result before using a value. Borrowed kernel objects from [`ruraq.Task`](https://pkg.go.dev/ruraq.dev/#Task) and [`ruraq.Task.Registers`](https://pkg.go.dev/ruraq.dev/#Task.Registers) allow read-only CO-RE field loads; mutation and escape are rejected.

Owned handles from [`atomic.Pointer.Load`](https://pkg.go.dev/sync/atomic/#Pointer.Load), [`atomic.Pointer.Swap`](https://pkg.go.dev/sync/atomic/#Pointer.Swap), [`ruraq.TaskFromVPID`](https://pkg.go.dev/ruraq.dev/#TaskFromVPID), [`ruraq.CgroupFromID`](https://pkg.go.dev/ruraq.dev/#CgroupFromID), and [`ruraq.Arena.Alloc`](https://pkg.go.dev/ruraq.dev/#Arena.Alloc) require a `nil` check before dereference. Owned `*`[`ruraq.Task`](https://pkg.go.dev/ruraq.dev/#Task) and `*`[`ruraq.Cgroup`](https://pkg.go.dev/ruraq.dev/#Cgroup) references are released automatically by the compiler on every exit path unless transferred; [`ruraq.Arena.Alloc`](https://pkg.go.dev/ruraq.dev/#Arena.Alloc) and [`net.UDPConn`](https://pkg.go.dev/net/#UDPConn) require exactly one release (via [`ruraq.Arena.Free`](https://pkg.go.dev/ruraq.dev/#Arena.Free), [`net.UDPConn.Close`](https://pkg.go.dev/net/#UDPConn.Close), or storing the pointer back into a kptr slot).

### Slices {#Slices}

Slices are valid when backed by fixed local arrays or bounded `make([]T, n)` allocations with proven non-negative length, finite maximum capacity, and non-escaping storage.

```go
func accumulate(n uint32) uint32 {
	var buf [8]uint32
	s := buf[:0]
	if n > 8 {
		n = 8
	}
	for i := uint32(0); i < n; i++ {
		s = append(s, i) // valid: length <= capacity 8 is proven
	}
	var sum uint32
	for _, v := range s {
		sum += v
	}
	return sum
}
```

Dynamic reslice low offsets, unproved bounds, `append` growth beyond backing capacity, and escaping backing storage are rejected.

### Safety proofs and static analysis {#Safety_proofs_and_static_analysis}

Flow analysis propagates integer ranges, non-zero and non-nil facts, memory state, packet bounds, and pointer provenance across the SSA control-flow graph. The compiler analyzer reports the same entry-point and safety rules through `go vet`. A proof is accepted only when it dominates the operation on every path that reaches it.

#### Packet bounds check lowering {#Packet_bounds_check_lowering}

Packet hooks expose linear bytes through [`ruraq.XDP.Bytes`](https://pkg.go.dev/ruraq.dev/#XDP.Bytes). The compiler checks slice bounds against `data_end` before each access. Read-only hooks reject writes. Refresh the slice after [`ruraq.XDP.AdjustHead`](https://pkg.go.dev/ruraq.dev/#XDP.AdjustHead) or [`ruraq.XDP.AdjustTail`](https://pkg.go.dev/ruraq.dev/#XDP.AdjustTail).

```go
func ethType(p *ruraq.XDP) ruraq.Verdict {
	packet := p.Bytes()
	if len(packet) < 14 {
		return ruraq.Drop
	}
	if binary.BigEndian.Uint16(packet[12:14]) == 0x0800 {
		return ruraq.Pass
	}
	return ruraq.Drop
}
```

Conceptual emitted BPF sequence:

```text
r2 = *(u32 *)(r1 + 0)        ; ctx->data
r3 = *(u32 *)(r1 + 4)        ; ctx->data_end
r4 = r2
r4 += 14                     ; offset (12) + width (2)
if r4 > r3 goto out_of_bounds
r0 = *(u16 *)(r2 + 12)       ; verified in-bounds load
exit
out_of_bounds:
r0 = 0
exit
```

#### Value-range analysis {#Value_range_analysis}

Flow-sensitive interval analysis tracks signed and unsigned integer bounds across constants, masked values, comparisons, and branch conditions. Range proofs must dominate every operation that depends on them: nonzero divisors for `/` and `%`, in-bounds dynamic array and slice indexes, non-negative lengths for `make([]T, n)`, and finite domains for bounded recursion specialization.

```go
func readSlot(table [8]uint32, idx uint32) uint32 {
	if idx >= 8 {
		return 0
	}
	return table[idx] // valid: range proof establishes 0 <= idx < 8
}

func readSlotUnchecked(table [8]uint32, idx uint32) uint32 {
	return table[idx] // invalid: cannot be proven safe (index may exceed 7)
}
```

### Linear ownership state machine {#Linear_ownership_state_machine}

Ownership analysis tracks acquired kernel references, borrowed references, object allocations, kptr slots, tasks, and sockets across every return path. Owned kernel handles from [`ruraq.TaskFromVPID`](https://pkg.go.dev/ruraq.dev/#TaskFromVPID), [`ruraq.CgroupFromID`](https://pkg.go.dev/ruraq.dev/#CgroupFromID), and [`ruraq.Arena.Alloc`](https://pkg.go.dev/ruraq.dev/#Arena.Alloc) follow a strict per-path ownership state machine enforced before lowering.

Allocation creates a `nullable` handle. A `nil` check moves the `nil` branch to `done` and the non-nil branch to `live`. Field access keeps a handle `live`. For `*`[`ruraq.Task`](https://pkg.go.dev/ruraq.dev/#Task) and `*`[`ruraq.Cgroup`](https://pkg.go.dev/ruraq.dev/#Cgroup), the compiler synthesizes deterministic release automatically on all exit paths unless transferred into a kptr slot; [`ruraq.Arena.Free`](https://pkg.go.dev/ruraq.dev/#Arena.Free) moves an arena allocation to `done`.

Exiting a function with a handle in `nullable` or `live` state, dereferencing in `nullable` state, or releasing a handle in `done` state fails compilation with `cannot be proven safe`.

### Opaque Kptr slots {#Opaque_Kptr_slots}

[`atomic.Pointer`](https://pkg.go.dev/sync/atomic/#Pointer) represents a persistent BPF referenced-kptr slot when used at package scope or as a top-level field in a supported map value. Package-level zero-initialized `var Slot atomic.Pointer[T]` lowers to a one-entry `BPF_MAP_TYPE_ARRAY` with a BTF kptr-tagged pointer field. Top-level `atomic.Pointer[T]` fields in supported hash or array map values share the same canonical slot operations:

- [`atomic.Pointer.Load`](https://pkg.go.dev/sync/atomic/#Pointer.Load) obtains an independently owned reference via the resource's registered acquire kfunc (entering and leaving an RCU read-side critical section when required in sleepable contexts), returning `nil` when the slot is empty or acquisition fails.
- [`atomic.Pointer.Swap`](https://pkg.go.dev/sync/atomic/#Pointer.Swap) atomically exchanges the slot via `bpf_kptr_xchg`, consuming the new value and returning the previous owned pointer.
- [`atomic.Pointer.Store`](https://pkg.go.dev/sync/atomic/#Pointer.Store) exchanges the reference and releases any non-nil previous reference using the resource's release kfunc; passing `nil` clears and releases the slot, and passing a local allocation allocates a kernel object via `bpf_obj_new`.

Value copies and local stack `atomic.Pointer` kptr variables are rejected.

A package-level `var Transport atomic.Pointer[net.UDPConn]` lowers to a deterministic one-entry `BPF_MAP_TYPE_ARRAY` named `Transport` with a kptr-tagged `struct bpf_ksock` BTF member. Generated `bpf2go` bindings expose `Transport` as an ordinary `*`[`ebpf.Map`](https://pkg.go.dev/github.com/cilium/ebpf/#Map) handle that userspace may pin, share across objects, or close without exposing kernel pointer layouts.

```go
type Entry struct{ Tag uint32 }
type Slot struct{ Ref atomic.Pointer[Entry] }

var slots [1]Slot

func ReplaceEntry(tag uint32) {
	(&slots[0]).Ref.Store(&Entry{Tag: tag})
}

func ClearEntry() {
	(&slots[0]).Ref.Store(nil)
}
```

### Kernel sockets and opaque hook projections {#Kernel_sockets_and_opaque_hook_projections}

[`net.UDPConn`](https://pkg.go.dev/net/#UDPConn) created via [`net.DialUDP`](https://pkg.go.dev/net/#DialUDP) maps to Linux `struct bpf_ksock` (introduced in Linux 7.3) via compiler-owned `//ruraq:kfunc` contracts (`bpf_ksock_create`, `bpf_ksock_connect`, `bpf_ksock_acquire`, `bpf_ksock_send`, `bpf_ksock_release`). [`net.DialUDP`](https://pkg.go.dev/net/#DialUDP) requires a sleepable `SYSCALL` contract. [`net.UDPConn.Write`](https://pkg.go.dev/net/#UDPConn.Write) satisfies [`io.Writer`](https://pkg.go.dev/io/#Writer) for statically resolved calls. [`net.UDPConn.Close`](https://pkg.go.dev/net/#UDPConn.Close) releases one owned reference and works with `defer`.

[`ruraq.Socket`](https://pkg.go.dev/ruraq.dev/#Socket) (`struct socket`), [`unix.RawSockaddr`](https://pkg.go.dev/golang.org/x/sys/unix/#RawSockaddr) (`struct sockaddr`), and [`ruraq.BinaryParameters`](https://pkg.go.dev/ruraq.dev/#BinaryParameters) (`struct linux_binprm`) are opaque, non-allocatable hook argument projections for typed LSM contracts such as `//ruraq:section lsm.s/socket_bind` and `//ruraq:section lsm.s/bprm_check_security`.

### Executable file reader {#Executable_file_reader}

In `//ruraq:section lsm.s/bprm_check_security`, [`ruraq.BinaryParameters`](https://pkg.go.dev/ruraq.dev/#BinaryParameters) implements [`io.ReaderAt`](https://pkg.go.dev/io/#ReaderAt) directly for the executable `struct file` associated with `bprm`. The reader is non-owning, cannot escape the hook invocation, and is resolved statically through closed-world interface specialization across local aliases, homogeneous phis, and shared Go packages accepting [`io.ReaderAt`](https://pkg.go.dev/io/#ReaderAt).

Each `ReadAt(p []byte, off int64) (int, error)` call requires a proven live, writable, statically bounded destination slice, validates signed 64-bit offsets and readable regular-file metadata via CO-RE (`linux_binprm.file`, `file.f_mode`, `file.f_inode`, `inode.i_mode`, `inode.i_size`), allocates a dedicated 16-byte 8-byte-aligned stack `struct bpf_dynptr` slot, invokes `bpf_dynptr_from_file`, reads via `bpf_dynptr_read` (`FnDynptrRead`), and unconditionally invokes `bpf_dynptr_file_discard` on every path after initialization (including constructor errors). Pre-initialization failures (`off < 0`, `nil` file payload, zero-length read, unreadable or non-regular file, `off >= i_size`) return without invoking `bpf_dynptr_from_file` or `bpf_dynptr_file_discard`.

Ordinary Go packages written against [`io.ReaderAt`](https://pkg.go.dev/io/#ReaderAt) (such as executable header or magic inspectors) can be imported both by host Go binaries (passing `*`[`os.File`](https://pkg.go.dev/os/#File) or `*bytes.Reader`) and by `//ruraq:section lsm.s/bprm_check_security` programs (passing `bprm` directly). No BPF-specific imports or build tags are required in the shared package. The generated BPF ELF records `lsm.s/bprm_check_security` with `BPF_F_SLEEPABLE`, CO-RE field relocations, and external kfunc relocations so standard `bpf2go` bindings and `link.AttachLSM` load and attach the program without manual metadata.

### Borrowed tasks {#Borrowed_tasks}

On task-aware hooks, a contextual `*`[`ruraq.Task`](https://pkg.go.dev/ruraq.dev/#Task) entry parameter (and [`ruraq.TaskIter.Task`](https://pkg.go.dev/ruraq.dev/#TaskIter.Task) in task iterators) provides a borrowed read-only `*`[`ruraq.Task`](https://pkg.go.dev/ruraq.dev/#Task) backed by `task_struct` BTF identity and CO-RE relocations (requiring a GPL-compatible license; controlled by `Options.EnableCORE` in the compiler API). [`os.Getpid`](https://pkg.go.dev/os/#Getpid) reports the process ID (TGID), while `unix.Gettid` reports the thread ID (PID). XDP and Netfilter contexts cannot access current-task identity. Mutation, escapes, and unsafe conversions of borrowed references are rejected.

### Arena memory {#Arena_memory}

[`ruraq.Arena`](https://pkg.go.dev/ruraq.dev/#Arena) provides explicit BPF arena memory backed by Linux BPF arena kfuncs. `MapExtra` is optional when zero (the kernel selects the mapping address automatically). [`ruraq.Arena.Alloc`](https://pkg.go.dev/ruraq.dev/#Arena.Alloc) automatically computes the required 4 KiB page count from `T`'s size (supporting multi-page values up to `MaxPages`), and [`ruraq.Arena.Free`](https://pkg.go.dev/ruraq.dev/#Arena.Free) tracks the allocation's originating arena, statically bounded size, and page count so a release cannot target another resource. Defer `Free` after checking the allocation for `nil`.

Lowering emits the Linux arena address-space cast (`MOV64` with `offset = 1`) after the `nil` check.

Implementation restriction: because some loaders strip this reserved offset when re-marshaling individual instruction slices, arena programs must be loaded from raw ELF bytes (for example via `ruraq build` and `LoadBPFObjects`, or [`ruraq.Compile`](https://pkg.go.dev/ruraq.dev/#Compile)).

## Maps, local maps, helpers, and kfuncs {#Variables_globals_and_maps}

### Global variables and initialization {#Global_variables_and_initialization}

Package-level mutable globals are supported for booleans, integers, fixed arrays, and fixed structs composed of those scalar types. Initializers may reference compile-time constants, earlier scalar package values, and fixed composite literals. Immutable initialized scalars, fixed arrays, strings, and `//go:embed` data are placed in `.rodata`.

Visibility distinguishes compile-time constants from load-time configuration in `.rodata`: `const` declarations and unexported package-level `var`s (as well as variables in imported packages) remain eligible for compile-time constant folding and dead-branch pruning. Exported package-level `var`s in the compiled root package placed in `.rodata` are never constant-folded; lowering preserves load-time `.rodata` reads (`BPF_PSEUDO_MAP_VALUE`) with `BTF_KIND_VAR` (`GlobalVar`) linkage so external BPF loaders (`libbpf`, `aya`, `bpftool`, and `cilium/ebpf` via `CollectionSpec.Variables[name].Set(value)`) can override values before `BPF_PROG_LOAD`. BTF describes these sections for userspace inspection and load-time constant rewriting.

Direct reads and writes lower to compiler-generated `.data` maps (nonzero initial bytes) and `.bss` maps (zero-initialized bytes). Package-level `sync/atomic` values lower to BPF atomic operations. Pure `init` bodies (including bounded `for`/`range` loops, `switch`, lookup tables, and pure local helpers) and `sync.OnceValue` / `sync.OnceValues` initializers are evaluated at compile time and frozen into `.rodata`, `.data`, or `.bss`; Go initialization code never runs in the kernel.

Implementation restriction: mutable pointers, strings, floating-point globals, and `init` statements with impure side effects or unresolvable aliasing on live globals are rejected.

### Static BPF maps {#Static_BPF_maps}

Package-level ruraq resource values become ELF map definitions. Their Go types determine key and value layouts, while `make` capacities and resource kinds determine map metadata. The compiler specializes map operations and rejects dynamic resource identity or operations unsupported by the selected kernel map type.

Persistent resources use native Go 1.27 maps, arrays, slices, and channels at package scope. Capacity comes exclusively from Go syntax (`make(..., N)` or `[N]T`), and the closed `//ruraq:map` directive allowlist `{lru, percpu, queue, perf, bloom}` selects kernel map variants where Go syntax alone is ambiguous. The orthogonal `pin` modifier (`//ruraq:map pin`, or combined with a variant such as `//ruraq:map lru, pin`) emits `pinning = LIBBPF_PIN_BY_NAME` (`PinByName`) in the `.maps` BTF descriptor so external loaders and split objects can pin and share maps by name:

| Go declaration | Kernel map type | Notes |
| --- | --- | --- |
| `map[K]V` / `map[K]*V` | `BPF_MAP_TYPE_HASH` | Optional `//ruraq:map lru,percpu` |
| `[N]V` | `BPF_MAP_TYPE_ARRAY` | Optional `//ruraq:map percpu` |
| `chan<- T` | `BPF_MAP_TYPE_RINGBUF` | Send-only event ring buffer |
| `chan T` | `BPF_MAP_TYPE_QUEUE` or perf | Queue or `//ruraq:map perf` |
| `make([]V, 0, N)` | `BPF_MAP_TYPE_STACK` | LIFO append/pop/peek idioms |
| `make(map[netip.Prefix]V, N)` | `BPF_MAP_TYPE_LPM_TRIE` | Canonical prefix-walk loop |
| `//ruraq:map bloom` + `make(map[V]struct{}, N)` | `BPF_MAP_TYPE_BLOOM_FILTER` | Membership filter |
| `[N]net.Interface` / `map[uint32]net.Interface` | `BPF_MAP_TYPE_DEVMAP` / `DEVMAP_HASH` | Device redirect maps |
| `[N]net.Conn` / `map[K]net.Conn` | `BPF_MAP_TYPE_SOCKMAP` / `SOCKHASH` | Socket redirect maps |
| `[N]func(*Ctx) Ret` | `BPF_MAP_TYPE_PROG_ARRAY` | Tail-call program array |
| `[N]map[K]V` / `map[OK]map[K]V` | `BPF_MAP_TYPE_ARRAY_OF_MAPS` / `HASH_OF_MAPS` | Nested maps |
| `make(map[*ruraq.Task]V)` | `BPF_MAP_TYPE_TASK_STORAGE` | Per-task local storage |

Irreducible kernel primitives remain explicit in package `ruraq`: [`ruraq.CPUMap`](https://pkg.go.dev/ruraq.dev/#CPUMap), [`ruraq.XSKMap`](https://pkg.go.dev/ruraq.dev/#XSKMap), and [`ruraq.Arena`](https://pkg.go.dev/ruraq.dev/#Arena).

Implementation restriction: map iteration and `len` on persistent hash maps are not supported in BPF.

```go
var seen = make(map[uint32]uint64, 64)

func count(key uint32) {
	seen[key]++
}
```

### Invocation-local Go maps {#Invocation_local_Go_maps}

Ordinary Go maps inside a BPF invocation are represented by bounded local storage, not kernel maps. A map is accepted when it resolves to a single local `make(map[K]V)` with boolean or integer scalar keys and values and a finite insertion bound fitting the stack budget. Table capacity is derived from reachable insertion sites and bounded loop trip counts rather than the optional capacity hint.

Lookup, update, comma-ok, `len`, `delete`, `clear`, nil-map reads, and read-only `range` follow Go map semantics within the invocation. Writes to a `nil` map and mutation during `range` are rejected.

### Kernel helpers and kfuncs {#Kernel_helpers_and_kfuncs}

The tables below list the Linux BPF helpers and kfuncs recognized by the compiler. Helpers emit stable numeric BPF call IDs; kfuncs emit BTF-resolved calls. Each operation also carries the compiler's ownership, sleepability, program-type, and nullability contracts used by semantic analysis and lowering.

### Linux BPF helpers {#Linux_BPF_helpers}

{{< ref-table "helpers" >}}

### Kernel kfuncs {#Kernel_kfuncs}

{{< ref-table "kfuncs" >}}

## Concurrency, atomics, and spin locks {#Concurrency_timers_atomics_and_spin_locks}

### Concurrency model {#Concurrency_model}

eBPF invocations cannot suspend or run a Go scheduler. [`sync.WaitGroup.Wait`](https://pkg.go.dev/sync/#WaitGroup.Wait), blocking channel operations, [`time.Sleep`](https://pkg.go.dev/time/#Sleep), and general goroutine lifecycles are rejected. Bounded asynchronous calls and timer callbacks lower to persistent kernel workqueue or timer resources with fixed-size captured arguments.

### Bounded go statements {#Bounded_go_statements}

In XDP and TC entries, `go` lowers a restricted subset of Go statements to persistent `bpf_wq` work items. Each static launch site owns 16 reusable work items coordinated by an internal `CMPXCHG` state machine. Targets must be statically known direct calls or function literals with no receiver, no type parameters, no variadic parameters, no results, and at most five argument registers. Arguments and read-only captures must be boolean or integer scalars.

Implementation restriction: if all 16 items are occupied or workqueue submission fails, the entry returns `XDP_DROP` or `TC_ACT_SHOT` without canceling earlier accepted work. Callbacks may start before the entry returns, and the entry never waits for completion.

### Timers {#Timers}

[`time.AfterFunc`](https://pkg.go.dev/time/#AfterFunc) lowers to kernel `bpf_timer` helpers in XDP and TC entries when given a constant duration, a statically known capture-free zero-argument callback, and a discarded `*time.Timer` result.

Implementation restriction: each [`time.AfterFunc`](https://pkg.go.dev/time/#AfterFunc) call site allocates a 16-slot timer map; exhaustion or helper failure returns `XDP_DROP` or `TC_ACT_SHOT`. [`time.Timer.Stop`](https://pkg.go.dev/time/#Timer.Stop), [`time.Timer.Reset`](https://pkg.go.dev/time/#Timer.Reset), channel-based timers, and [`time.Sleep`](https://pkg.go.dev/time/#Sleep) are rejected.

### Buffered channels and select {#Buffered_channels_and_select}

Package-level buffered channels (`chan T`) initialized with `make` lower to compiler-generated array maps with a FIFO ring buffer and a `bpf_res_spin_lock`. Channel-state maps are marked `BPF_F_RDONLY` for userspace. Multi-channel `select` statements acquire locks in stable identity order and release in reverse order. Element type `T` must have a fixed pointer-free layout.

Invocation-local buffered channels use stack storage sized to a constant or control-flow-proven positive maximum capacity.

Supported operations in XDP and TC programs (when kernel BTF exposes resilient-lock types and kfuncs) consist of nonblocking `select` statements with send or receive cases plus `default`. Send operands evaluate before selection, and `default` leaves receive targets unchanged. `len` reads occupancy under lock; `cap` returns capacity; a `nil` channel has zero length and capacity and is never ready.

Invocation-local buffered channels also support `close`, capacity-bounded `range` (when a dominating `close` precedes the `range` outside nested loops), and direct send or receive inside a single linear block where occupancy is statically proven at every operation.

### Persistent channel resources {#Persistent_channel_resources}

Persistent queues, ring buffers, and perf event streams are declared using native Go channels at package scope with `make` and a positive constant capacity. Native Go tests use ordinary buffered channels.

A send-only `chan<- T` lowers to `BPF_MAP_TYPE_RINGBUF`; its capacity counts events and the compiler rounds the storage to the required page size. A bidirectional `chan T` lowers to a bounded FIFO map with a kernel spin lock, to `BPF_MAP_TYPE_QUEUE` with `//ruraq:map queue`, or to `BPF_MAP_TYPE_PERF_EVENT_ARRAY` with `//ruraq:map perf`.

Use nonblocking `select` statements with `default` for BPF sends and receives. The compiler lowers a ring-buffer send to reserve, write, and submit operations. The compiler rejects ring-buffer receives. The kernel cannot block a BPF invocation on a full or empty resource.

```go
var events chan<- DropEvent = make(chan DropEvent, 64)

func emit(event DropEvent) {
	select {
	case events <- event:
	default:
	}
}
```

### Atomic operations {#Atomic_operations}

Atomic lowering preserves the Go operation's width and ordering constraints while emitting the corresponding BPF atomic instruction.

Package-level [`atomic.Int32`](https://pkg.go.dev/sync/atomic/#Int32), [`atomic.Uint32`](https://pkg.go.dev/sync/atomic/#Uint32), [`atomic.Int64`](https://pkg.go.dev/sync/atomic/#Int64), [`atomic.Uint64`](https://pkg.go.dev/sync/atomic/#Uint64), and [`atomic.Bool`](https://pkg.go.dev/sync/atomic/#Bool) values lower to `.bss` or `.data` storage. Their supported `Load`, `Store`, `Add`, `Swap`, `CompareAndSwap`, `And`, and `Or` methods use native BPF atomic instructions where required. Invocation-local atomic values remain supported when their addresses and alignment are proven.

### Spin locks in map values {#Spin_locks_in_map_values}

[`sync.Mutex`](https://pkg.go.dev/sync/#Mutex) fields lower to `bpf_spin_lock` only in `map[K]*V` hash maps and addressable `[N]V` array elements on program types that permit the helper. A map value can contain at most one mutex. Check a map lookup before locking its value, lock one mutex at a time, and release it on every return path. A deferred `Unlock` is supported. Ordinary Go tests use the real [`sync.Mutex`](https://pkg.go.dev/sync/#Mutex) implementation.

Implementation restriction: Linux restricts spin-lock fields to hash and array maps; `make(map[*ruraq.Task]V)` task-storage values, per-CPU maps, LRU maps, queues, stacks, and ring buffers do not support them. `Tracepoint`, `Probe`, `RetProbe`, and `PerfEvent` programs cannot use the helper, and helper, kfunc, map, or channel calls are rejected while holding a spin lock.

## Standard library lowering {#Standard_library_lowering}

ruraq does not maintain a manual allowlist of pure standard library packages. Any reachable standard library function whose SSA call graph contains only supported Go operations is compiled directly from its Go body (`CallResolveOrdinaryBody`), identically to user code, provided it does not depend on garbage collection, dynamic goroutines, or userspace system calls.

Explicit compiler contracts are reserved for operations that cross the Linux kernel boundary or replace runtime-specific internals (such as reflection, assembly stubs, or escaping interface allocations) with fixed-layout BPF equivalents. Each contract is matched by resolved package and object identity, checked against verifier and memory-safety constraints, and applied only when its semantics match Go for the accepted value domain.

| Package / symbol | Recognized operations | Kernel boundary / lowering |
| --- | --- | --- |
| `time` | [`time.Now`](https://pkg.go.dev/time/#Now), monotonic clock ops (`Since`, `Add`, `Sub`), [`time.AfterFunc`](https://pkg.go.dev/time/#AfterFunc) | Monotonic uptime via `bpf_ktime_get_ns`; constant-duration callbacks via `bpf_timer` |
| `log/slog` | [`slog.Debug`](https://pkg.go.dev/log/slog/#Debug), [`slog.Info`](https://pkg.go.dev/log/slog/#Info), [`slog.Warn`](https://pkg.go.dev/log/slog/#Warn), [`slog.Error`](https://pkg.go.dev/log/slog/#Error), [`slog.LogAttrs`](https://pkg.go.dev/log/slog/#LogAttrs) | Compiler-generated `BPF_MAP_TYPE_RINGBUF` event stream and userspace schema |
| `math/rand/v2` | `rand.UintN`, `rand.Uint32`, `rand.Uint64`, and bounded top-level helpers | Kernel PRNG via `bpf_get_prandom_u32` |
| `sync/atomic` | Scalar atomic ops (`Int32`, `Uint32`, `Int64`, `Uint64`, `Bool`) and `atomic.Pointer[T]` | Native BPF atomic instructions and BTF-tagged `kptr` slots (`bpf_kptr_xchg`) |
| `sync.Mutex` | `Lock` and `Unlock` on map value fields | `bpf_spin_lock` / `bpf_spin_unlock` in hash and array map values |
| `net/netip` | `Addr`, `AddrPort`, and `Prefix` value-type constructors and methods | Private invocation-local value representation without `unique.Handle` |
| `os` / `unix` | [`os.Getpid`](https://pkg.go.dev/os/#Getpid), [`os.Getuid`](https://pkg.go.dev/os/#Getuid), [`os.Getgid`](https://pkg.go.dev/os/#Getgid), `unix.Gettid` | Current task identity via `bpf_get_current_pid_tgid` and `bpf_get_current_uid_gid` |
| `io.WriteString` | [`io.WriteString`](https://pkg.go.dev/io/#WriteString) targeting `*`[`net.UDPConn`](https://pkg.go.dev/net/#UDPConn) | Direct kernel socket transmit via `bpf_ksock_send` |
| `context.Background` | [`context.Background`](https://pkg.go.dev/context/#Background) | Static zero-cost sentinel for [`slog.LogAttrs`](https://pkg.go.dev/log/slog/#LogAttrs) |
| `runtime.Callers` | [`runtime.Callers`](https://pkg.go.dev/runtime/#Callers) | Kernel or user stack capture via `bpf_get_stack` |
| `errors.Is` | [`errors.Is`](https://pkg.go.dev/errors/#Is) | Static sentinel error comparison over the closed error domain without reflection |
| `hash/fnv` | [`fnv.New32a`](https://pkg.go.dev/hash/fnv/#New32a), [`fnv.New64a`](https://pkg.go.dev/hash/fnv/#New64a) | Non-escaping stack-local FNV-1a hasher lowering |

For the full empirical compilation and Linux BPF verifier matrix generated automatically in CI, see [Standard Library Coverage](/ref/stdlib/).

### Structured logging with `log/slog` {#Structured_logging_with_log_slog}

Reachable calls to [`slog.Debug`](https://pkg.go.dev/log/slog/#Debug), [`slog.Info`](https://pkg.go.dev/log/slog/#Info), [`slog.Warn`](https://pkg.go.dev/log/slog/#Warn), [`slog.Error`](https://pkg.go.dev/log/slog/#Error), and [`slog.LogAttrs`](https://pkg.go.dev/log/slog/#LogAttrs) use a compiler-generated ring buffer. Messages, attribute keys, source locations, and group names are stored in the generated userspace schema; kernel records carry only fixed-size dynamic values. Supported attributes include booleans, integer scalars, durations, [`netip.Addr`](https://pkg.go.dev/net/netip/#Addr), [`netip.AddrPort`](https://pkg.go.dev/net/netip/#AddrPort), `[16]byte` task comm values (such as from [`ruraq.Task.Comm`](https://pkg.go.dev/ruraq.dev/#Task.Comm)), [`syscall.Errno`](https://pkg.go.dev/syscall/#Errno), bounded strings, and nested [`slog.Group`](https://pkg.go.dev/log/slog/#Group) values. Messages and keys must be compile-time constants. Dynamic strings and each record are statically bounded; records over 4096 bytes are rejected. Raw byte slices and arbitrary structs are not encodable.

```go
//ruraq:section cgroup/connect4
func GuardConnect(c *ruraq.SockAddr) ruraq.Verdict {
	slog.Info("blocked connect", "dst", c.AddrPort(), "pid", os.Getpid())
	return ruraq.Drop
}
```

The minimum log level is stored in the `.rodata` variable `ruraq_slog_level` and defaults to [`slog.LevelInfo`](https://pkg.go.dev/log/slog/#LevelInfo) (zero). Override it before loading through the standard `cilium/ebpf` `CollectionSpec.Variables` API (`spec.Variables["ruraq_slog_level"].Set`). A level guard skips disabled sites; the verifier is free to simplify constant branches, but the BPF ABI does not promise dead-code elimination. Generated `LogReader.All` and `Copy` decode records into standard [`slog.Record`](https://pkg.go.dev/log/slog/#Record) values. `Copy` honors [`slog.Handler.Enabled`](https://pkg.go.dev/log/slog/#Handler.Enabled) and uses short reader deadlines to observe context cancellation without starting a goroutine. Call `Dropped` to read the cumulative ring-buffer-full counter and `Close` to release the reader.

Programs without reachable `log/slog` calls emit no logging maps or reader bindings. Native `go test` calls the real standard-library logger.

## Target BPF ISA, ABI, BTF/CO-RE, ELF, and Go interoperability {#Target_BPF_ISA_ELF_and_BTF_CORE}

### Subprogram calling convention and ABI {#Subprogram_calling_convention_and_ABI}

Entry functions follow the selected Linux BPF program ABI and return one result in `R0`. User-defined functions follow the private ruraq subprogram ABI, which maps source parameters and results to registers and caller-owned stack buffers separately from kernel helper and kfunc dispatch.

A scalar result uses `R0`. Scalar parameters use `R1` through `R5`, with at most five register slots in total.

Aggregate results and multi-value tuples use an indirect result. `R1` points to caller-owned stack storage, and `R2` through `R5` carry up to four explicit register slots. The callee writes fields at Go ABI offsets in the result storage.

A slice parameter consumes three register slots for its data pointer, length, and capacity. Receivers, explicit parameters, closure captures, hidden result pointers, and asynchronous failure flags share the same five-slot budget. Calls that exceed it are rejected.

Indirect results may contain booleans, integers, `float32`, `float64`, and fixed arrays or structs composed recursively of those types. Strings, pointers, slices, maps, interfaces, and channels are not valid tuple members. Emitted BTF function prototypes match the indirect result ABI.

### Instruction encoding {#Instruction_encoding}

ruraq targets the standard 64-bit little-endian BPF ISA defined by RFC 9669. Emitted code uses 64-bit basic instructions and 128-bit wide instructions.

A basic instruction occupies 64 bits. On a little-endian host, `dst_reg` occupies the low four bits of byte 1 and `src_reg` occupies the high four bits.

The 64 bits contain these fields:

| Field | Bits | Description |
| --- | --- | --- |
| `class` | `0..2` | Instruction class, `0x00` through `0x07` |
| `specific` | `3..7` | Class-specific operation, source, or size modifier |
| `dst_reg` | `8..11` | Destination register number, `0` through `10` |
| `src_reg` | `12..15` | Source register number, `0` through `10`, or `LDDW` modifier |
| `off` | `16..31` | Signed byte offset for memory, jump, or address-space cast |
| `imm` | `32..63` | Signed 32-bit immediate value |

A wide instruction appends a second 64-bit word immediately following a basic `LDDW` (`0x18`) instruction for 128 bits total. Bits `64..95` are reserved (`0`) and bits `96..127` hold `next_imm`. Wide instructions are used exclusively for 64-bit immediate loads, map file descriptor pointer loads, and function pointer references.

### Instruction classes and conformance groups {#Instruction_classes_and_conformance_groups}

Programs emitted by ruraq require the RFC 9669 conformance groups `base32`, `base64`, `divmul32`, and `divmul64`. Programs using asynchronous workqueue items additionally require `atomic32` or `atomic64` for compare-and-exchange state transitions.

The instruction classes cover loads, stores, arithmetic, jumps, and 64-bit arithmetic:

| Class | Code | Purpose |
| --- | --- | --- |
| `BPF_LD` | `0x00` | Emits wide `LDDW` instructions for immediates, map pointers, and function references. |
| `BPF_LDX` | `0x01` | Loads register-indirect values of width `B`, `H`, `W`, or `DW`. |
| `BPF_ST` | `0x02` | Stores immediate values. |
| `BPF_STX` | `0x03` | Stores register values and supports atomic `CMPXCHG`. |
| `BPF_ALU` | `0x04` | Emits 32-bit arithmetic and conversion operations. `END` may also operate on 16-bit or 64-bit values. |
| `BPF_JMP` | `0x05` | Emits 64-bit comparisons, unconditional jumps, calls, and exits. |
| `BPF_JMP32` | `0x06` | Emits 32-bit comparisons. |
| `BPF_ALU64` | `0x07` | Emits 64-bit arithmetic and bitwise operations. |

Deprecated classic BPF packet-load instructions (`LD_ABS`, `LD_IND`) are never emitted. Arena address-space casts emit the Linux-reserved instruction formed from `BPF_ALU64`, `BPF_MOV`, and `BPF_X`, with `offset = 1`.

### Architectural registers and liveness allocation {#Architectural_registers_and_liveness_allocation}

The BPF machine provides eleven 64-bit registers with fixed roles:

| Registers | Role |
| --- | --- |
| `R0` | Returns entry, helper, kfunc, and scalar subprogram values; caller-saved. |
| `R1`–`R5` | Carry entry context and call arguments; calls may clobber them. |
| `R6`–`R9` | Hold callee-saved scalar values; subprograms preserve them in spill slots. |
| `R10` | Read-only frame pointer. |

The allocator computes control-flow-graph liveness across conditional branches, loop backedges, and deferred cleanup. Scalar IR values with non-overlapping live intervals are assigned to `R6` through `R9`; remaining values spill to stack slots. Pointer and phi values retain dedicated slots so verifier provenance and edge-copy semantics stay explicit.

### Stack frame layout and compiler budgets {#Stack_frame_layout_and_compiler_budgets}

Each BPF function frame grows downward from `R10` with a portable default ceiling of 512 bytes (expanding to 2,048 bytes when `-kernel-btf` exposes Linux 7.4+ extended-stack support, alongside 16-byte `R0:R2` return pairs, Arena `btf_type_tag("arena")` / `("nullable")` annotations, Arena fetch `AND`/`OR`/`XOR` atomics, and `bpf_ksock_sendto`), and the final instruction stream is checked against the compiler's 100,000-instruction budget (see [Implementation restrictions](#Implementation_restrictions)). After inlining, MIR scalar replacement (`DecomposeMIR`) promotes non-escaping small local structs and arrays (`<= 64` bytes, `<= 8` scalar leaves) into SSA scalars, while dominated packet bounds checks (`BeforePkt`) and immutable `string([]byte)` conversions are elided automatically. Frame regions are allocated in negative offset order from `0` down to the active frame ceiling. Frames may contain saved registers, the entry context pointer, phi and pointer slots, spilled scalars, local aggregates, slice backing, result buffers, or asynchronous state.

Every compiled program must satisfy the compiler budgets before object emission. A specific Linux kernel verifier may enforce tighter runtime or complexity limits.

### ELF sections and relocations {#ELF_sections_and_relocations}

`ruraq build` and [`ruraq.Compile`](https://pkg.go.dev/ruraq.dev/#Compile) emit 64-bit little-endian relocatable BPF ELF objects consumed by `cilium/ebpf`, `libbpf`, `aya`, `bpftool`, and other BPF loaders. Emission does not claim that a kernel has accepted or executed the program. Each entry keeps its own ELF function symbol and program section, while helper subprograms remain namespaced per entry. Package-level maps and `.data`/`.bss` globals used by multiple entries are emitted once in deterministic declaration order.

Packages containing only `//ruraq:export` functions (without a BPF program entry) compile under `ruraq build -elf-only` (and `-split`) to `.text` library objects suitable for static linking with `bpftool gen object` or `freplace` attachment. In `.symtab`, `STB_LOCAL` entries (including `STT_SECTION` symbols and private helper `STT_FUNC` symbols with `BTF_FUNC_STATIC` linkage) are partitioned ahead of all `STB_GLOBAL` entries (entry functions, `//ruraq:export` symbols with `BTF_FUNC_GLOBAL` linkage, maps, global variables, and kfunc externs), with `sh_info` set to the first `STB_GLOBAL` symbol index and `st_size > 0` on every emitted function symbol.

The object uses these ELF sections:

| Section | Contents |
| --- | --- |
| `xdp`, `classifier`, `raw_tp/...` | Entry bytecode and reachable subprograms |
| `.text` | Entryless `//ruraq:export` library functions and private helpers |
| `.maps` | Static map definitions |
| `.struct_ops.link` | `struct_ops` callback maps |
| `.data`, `.rodata`, `.bss` | Package globals (initialized, read-only, zero) |
| `.BTF`, `.BTF.ext` | Type graph, function prototypes, line info, CO-RE |
| `license` | Program license (for example, `GPL`) |

Relocations follow the Linux BPF ELF ABI:

| Relocation | Type | Usage |
| --- | --- | --- |
| `R_BPF_64_64` | `1` | Wide map pointers and function references |
| `R_BPF_64_ABS64` | `2` | Absolute addresses such as `.struct_ops.link` callbacks |
| `R_BPF_64_32` | `10` | PC-relative subprogram and kfunc calls |

### Typed value interoperability {#Typed_value_interoperability}

Generating `ebpf-go` loading scaffolding does not by itself define a cross-domain binary layout proof for Go map keys, map values, or ring-buffer records. Typed value interoperability governs field alignment, host byte order, signedness, 1-byte `bool` encoding, fixed-length arrays, and zeroed canonical padding, explicitly accounting for differences between `encoding/binary.Size` and `unsafe.Sizeof`.

Types containing Go pointers, slices, strings, maps, channels, interfaces, or kptr slots ([`atomic.Pointer`](https://pkg.go.dev/sync/atomic/#Pointer)) are not binary-interchangeable userspace values, though they remain valid inside compiled BPF programs wherever permitted by this specification. [`netip.AddrPort`](https://pkg.go.dev/net/netip/#AddrPort) and `error` use private compiler representations and are not portable map values; userspace configuration maps must use explicit fixed-width pointer-free structs.

For external BPF ABI boundaries (pinned maps declared with `//ruraq:map pin` or `//ruraq:map ..., pin`, `//ruraq:export` parameters, and exported root package struct `var`s), `go vet -vettool` diagnoses Go runtime descriptor fields (strings, slices, interfaces, channels, maps, and function values) and struct layouts whose Go size or field offsets diverge from C ABI alignment unless the struct embeds `_ structs.HostLayout`.

### BTF and CO-RE {#BTF_and_CO_RE}

BTF generation describes Go-derived map layouts and kernel-facing function prototypes. Non-C Go type names (such as generic instantiations and qualified names) are sanitized to canonical C BTF identifiers matching `[A-Za-z_][A-Za-z0-9_]*` with deterministic numeric collision suffixes while preserving plain identifiers, BTF `DATASEC` names, and kernel projection struct names intact. CO-RE records identify relocatable field accesses and target types so the loader can adapt the object to the running kernel's BTF without embedding a generated copy of the kernel's type database.

### Packages, artifacts, and Go interoperability {#Packages_and_Go_interoperability}

#### Artifact plans and naming {#Artifact_plans_and_naming}

Package-native compilation separates entry discovery and lowering from artifact grouping, supporting two plans:

1. **Grouped plan (default).** All selected entries in a package compile into a single ELF object containing separate BPF programs and merged package resources. The default filename is `<package>.bpf.o`.
2. **Split plan.** Each selected entry compiles into an independent ELF object containing only the resource closure reachable from that entry. The default filename for each entry is `<entry>.bpf.o` (lowercased from the Go entry identifier; collisions are rejected rather than silently disambiguated).

Sharing a package-level map declaration across two entries in split mode does not imply that independently loaded ELF objects share a kernel map instance; consumers must arrange map reuse or pinning explicitly if shared runtime state is required.

For identical plans and compiler options, embedded package artifacts and standalone ELF exports produce byte-for-byte identical ELF objects.

```text
# Default grouped layout
filter/
    filter.go
    policy.go
    policy_test.go
    filter.bpf.o
    zbpf.go

# Split layout
filter/
    filter.go
    policy.go
    policy_test.go
    ingress.bpf.o
    egress.bpf.o
    zbpf.go
```

#### Embed path and collision rules {#Embed_path_and_collision_rules}

All embedded ELF paths are validated against Go's `//go:embed` rules before publication. Paths outside the package directory, whitespace in embed paths, symbolic links, nested Go module boundaries, paths aliasing source files or `zbpf.go`, and filename collisions (including collisions on case-insensitive filesystems) are rejected rather than silently disambiguated.

#### Determinism and ownership {#Determinism_and_ownership}

Compilation output is deterministic with respect to selected packages, reachable dependencies, effective Go build configuration, ruraq version, and explicit BTF inputs. Generated files contain no timestamps, machine-specific absolute paths, or implicit host kernel probes.

Generated `zbpf.go` files are identified by the `// Code generated by ruraq; DO NOT EDIT.` header and their `//go:embed` directives track the package's managed ELF set. Publication stages all ELF objects and `zbpf.go`, formats the Go source, validates ELF readability and embed paths, and writes `zbpf.go` last.

Ownership enforcement obeys three safety rules:

1. **Hand-written files are protected.** A hand-written `zbpf.go` or an unrelated generated file is never overwritten.
2. **Unowned ELFs are protected.** A pre-existing ELF outside the `//go:embed` list is adopted only if its bytes match the intended output; otherwise compilation fails.
3. **Safe obsolete cleanup.** Previously embedded ELFs that are no longer part of the plan are removed only after staging succeeds and only when their paths are local regular files inside the package directory.

#### Generated Go contract (`zbpf.go`) {#Generated_Go_contract_zbpfgo}

Both grouped and split plans emit a single `go/format`-formatted file named `zbpf.go` in the package root. For each planned ELF, ruraq parses the canonical ELF for its exact program, map, and variable symbols and delegates scaffolding to the pinned `github.com/cilium/ebpf/cmd/bpf2go/gen.Generate` generator without passing BTF types for regeneration. Existing Go declarations remain the source of truth for application types; the ELF is never reconstructed or rewritten, and no C compiler or kernel syscall is invoked during generation.

Grouped mode uses the stem `BPF`; split mode combines all selected entries into the same `zbpf.go` using stem `BPF<Entry>` for each entry:

```text
// Grouped mode (stem: BPF)
func LoadBPF() (*ebpf.CollectionSpec, error)
func LoadBPFObjects(obj any, opts *ebpf.CollectionOptions) error
type BPFSpecs struct { /* Programs, Maps, Variables */ }
type BPFObjects struct { /* Programs, Maps, Variables */ }

// Split mode (stem: BPF<Entry>, repeated per selected entry)
func LoadBPF<Entry>() (*ebpf.CollectionSpec, error)
func LoadBPF<Entry>Objects(obj any, opts *ebpf.CollectionOptions) error
type BPF<Entry>Specs struct { /* Programs, Maps, Variables */ }
type BPF<Entry>Objects struct { /* Programs, Maps, Variables */ }
```

Each compiled ELF uses standard Linux BPF ELF sections (`libbpf`/`cilium/ebpf` program sections, `.BTF`, `.BTF.ext`, `.maps`, `.data`, `.rodata`, and `.bss`). Generated `zbpf.go` files emit standard `github.com/cilium/ebpf/cmd/bpf2go/gen` declarations (`LoadBPF`, `LoadBPFObjects`, `BPFSpecs`, `BPFObjects`, `BPFPrograms`, `BPFMaps`, and `BPFVariables`), leaving attachment to the consumer with `github.com/cilium/ebpf/link`.

Generated bindings obey four contract guarantees:

1. **Exact byte preservation.** ELF sections, BTF, CO-RE relocations, and special instruction encodings are preserved byte for byte without re-encoding.
2. **Zero runtime registration.** `zbpf.go` contains no `init` registration, no syscalls, and no mutable descriptor state. Because it uses the pinned `bpf2go` generator, generated packages depend on `github.com/cilium/ebpf`; loader-independent output can emit raw ELF objects without `zbpf.go`.
3. **Identifier collision checks.** Every generated package-scope declaration, method, and normalized struct field is checked against both other generated declarations and the package's source declarations; collisions produce a diagnostic error.
4. **Mode API boundary.** Switching a package between grouped mode (`BPF`) and split mode (`BPF<Entry>`) changes its exported Go API.

Implementation restriction: managed `zbpf.go` generation relies on the pinned `bpf2go` generator, which is unavailable on Windows hosts; only raw ELF output is supported on Windows.

#### Consuming generated artifacts {#Consuming_generated_artifacts}

Consumers load embedded specifications and assign handles directly through the generated `bpf2go` API:

```go
func loadFilter() error {
	spec, err := filter.LoadBPF()
	if err != nil {
		return err
	}
	var objects filter.BPFObjects
	if err := spec.LoadAndAssign(&objects, nil); err != nil {
		return err
	}
	defer objects.Close()
	return nil
}
```

In split mode, consumers call `filter.LoadBPFIngress()` or `filter.LoadBPFEgress()`. The consumer owns verifier error handling, attachment, map pinning, and file descriptor lifecycle. Go source selection follows the active `GOOS`, `GOARCH`, build tags, and toolchain settings while the BPF backend targets Linux 64-bit little-endian (`bpfel`); committing `zbpf.go` and its embedded `.bpf.o` files inside a Go module allows downstream consumers to import and build the package without invoking the compiler.

#### Bootstrap and package loading {#Bootstrap_and_package_loading}

Because `zbpf.go` lives in the same package as the BPF source declarations, regenerating a package handles missing or stale embedded ELFs via a build-scoped overlay: during package loading, ruraq-generated `zbpf.go` files are overlaid with `//go:embed` directives stripped so existing declarations remain type-checkable without requiring the embedded ELF to exist on disk.

Generate once before referencing `LoadBPF`, `BPFSpecs`, or `BPFObjects` from non-test files in the same package, and commit generated artifacts when distributing modules. Unrelated generated files in the package are never overwritten or excluded.

## Diagnostics and implementation limits {#Compilation_model_and_diagnostics}

### Compiler diagnostics {#Compiler_diagnostics}

Diagnostics preserve source positions and wrap lower-level causes so both the analyzer and the build command can report actionable errors. Build output shortens source paths without changing the underlying diagnostic.

### Rejection categories {#Rejection_categories}

Semantic validation classifies failures into four categories. It also reports the source position and reachable call path.

- `requires Go runtime semantics` means the operation depends on runtime facilities such as garbage collection, goroutine scheduling, reflection, or general panic unwinding.
- `is not implemented by this compiler` means the operation has a defined contract, but the compiler does not lower it yet.
- `is not supported by the selected eBPF target` means the selected program type or target capability forbids the operation.
- `cannot be proven safe` means static analysis cannot establish a bound, non-nil value, nonzero divisor, ownership rule, or termination condition.

Frontend loading, directive parsing, and internal compiler checks report three additional diagnostic categories:

- `package loading failed` means the Go package could not be loaded or type-checked.
- `invalid compiler directive` means a `//ruraq:*` or `//go:embed` directive is malformed or conflicts with its declaration.
- `compiler invariant failed` means the compiler encountered an internal state that violates a required invariant.

For example:

```text
# example.org/filter
./filter.go:18:14: map lookup result dereferenced without nil check (cannot be proven safe)
```

### Diagnostics {#diagnostics}

{{< ref-table "diagnostics" >}}

### Implementation restrictions {#Implementation_restrictions}

Resource planning combines call depth, stack reservations, map storage, channel scratch, locks, and asynchronous callbacks before code generation. Plans record both limits and measured use so lowering does not independently infer a second resource budget. Every compiled program must satisfy the compiler limits listed below before object emission; a specific Linux kernel verifier may enforce tighter runtime or complexity limits.

{{< ref-table "limits" >}}

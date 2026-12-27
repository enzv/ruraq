---
title: "Frequently Asked Questions (FAQ)"
description: "In-depth answers on ruraq's design philosophy, Go language subset, memory and ownership model, concurrency, ELF packaging, and compiler internals."
weight: 20
---

## Origins and Usage

### What license is written into a compiled eBPF object?

The `-license` build option controls the license string stored in the ELF
object. It defaults to `GPL`. For an in-kernel program distributed under the
project's dual-license terms, pass `-license "Dual BSD/GPL"`. This ELF metadata
is separate from the source license of the Ruraq compiler and CLI.

### What is the purpose of ruraq?

Building production Linux eBPF systems in Go has historically meant splitting a single program across two languages and two build systems. Packet parsers, event structs, map keys, and filtering rules were written once in C for the kernel and written again in Go for the userspace control plane. Struct layouts had to be kept in sync by hand, kernel logic could not be unit-tested with `go test`, and safety bugs often surfaced only as opaque Linux verifier rejections at load time.

ruraq compiles typed Go packages directly into relocatable Linux BPF ELF objects or in-memory program specifications. The goal is to let Go engineers write, type-check, test, and embed kernel programs inside one Go module using ordinary Go tooling. Rather than inventing a new DSL or forcing C idioms into Go, ruraq preserves Go's syntax and semantics wherever they can be lowered faithfully to the BPF Instruction Set Architecture.

### Does ruraq require C headers or an external C compiler?

No. ruraq parses Go packages through `go/packages`, builds typed SSA through `go/ssa`, runs its own semantic validator, range analyzer, escape analyzer, and register allocator, and writes 64-bit little-endian BPF ELF objects directly in Go.

When compiling BTF-typed kernel hooks such as `fentry`, `fexit`, `lsm`, or `struct_ops`, ruraq reads the target's binary BTF (for example `/sys/kernel/btf/vmlinux`) directly through `-kernel-btf` instead of parsing C kernel headers.

### Can I import standard library packages or third-party Go modules?

Yes. Compatibility in ruraq is a property of reachable operations, never of import paths. The compiler does not maintain an allowlist or blocklist of packages. Standard library packages, third-party modules, and local packages are all resolved through the same Go frontend and lowered identically.

If your XDP program imports `math/bits` and calls `bits.ReverseBytes16`, ruraq follows the call into the standard library's Go SSA and compiles it directly. If a different function in an imported package reaches an operation that requires the Go runtime, compilation fails at that exact call site and prints the reachable call chain. Unrelated functions in the same package that are never reached from the BPF entry point do not prevent compilation.

### Why do package ruraq intrinsics panic if called in ordinary Go?

Some declarations, such as kernel-only kfunc intrinsics, represent kernel operations that have no meaningful execution outside a Linux eBPF context. Their Go signatures let ordinary Go builds, `go vet`, and editors type-check programs without compiler plugins. Other APIs, including packet byte slices, task-context backing values, native Go maps and channels, `atomic.Pointer[T]`, and `[N]func(*Ctx) Ret` tail-call tables, retain ordinary Go behavior in `go test`.

Their Go bodies deliberately call `panic` so that accidentally invoking a kernel intrinsic from userspace fails loudly instead of silently returning a fabricated zero or doing nothing.

```go
func currentTaskName(task *ruraq.Task) ([16]byte, error) {
	return task.Comm()
}
```

During compilation, ruraq recognizes calls to these checked `*types.Func` declarations, validates their types and context rules, and emits BPF instructions or helper calls directly. The Go panic body is never compiled into the BPF object.

## Design

### Does ruraq compile the Go runtime into eBPF?

No. The Linux eBPF verifier enforces strict static constraints that preclude a general-purpose runtime. Each BPF function is limited to a 512-byte stack frame, every execution path must terminate within bounded complexity, there is no dynamic heap garbage collector, and kernel hook invocations cannot yield to a user-space scheduler.

Attempting to emulate the Go runtime inside eBPF would either fail the verifier or silently alter what Go programs mean. ruraq instead compiles the subset of Go whose observable behavior can be preserved on the BPF ISA and rejects anything that depends on runtime machinery.

### Does successful compilation guarantee Linux kernel verifier acceptance?

No, though it eliminates the vast majority of verifier failures before you ever load an object. ruraq proves call-graph acyclicity, 512-byte stack frame limits, 100,000-instruction budgets, nonzero divisors, packet bounds checks, mandatory nil checks on map lookups, and linear ownership of kernel handles on Go SSA before emitting bytecode.

Final load-time acceptance still depends on the target Linux kernel release, its specific verifier path-explosion limits, whether required helpers or kfuncs exist in that kernel's BTF, and whether the loading process holds the required Linux capabilities (`CAP_BPF`, `CAP_NET_ADMIN`, or `CAP_SYS_ADMIN`).

### How does ruraq distinguish execution contracts that share the same context type?

Linux reuses the same kernel context structure across several distinct BPF program types whose permissions, attach targets, and return values differ. For instance, `raw_tp/sys_enter` passes a 64-bit syscall number in its second context slot, whereas `raw_tp/sys_exit` passes the syscall return value in that exact same slot. Likewise, several networking hooks share the `__sk_buff` layout with different write permissions and verdict encodings.

ruraq resolves a concrete execution contract before semantic validation and ELF emission. Most entry signatures select a hook directly. When a context represents several attach types, put the required `//ruraq:section` directive on that function; for example, `SockAddr` needs a section such as `cgroup/connect4`. The compiler's supported contracts are listed in [Program contracts](/ref/spec/#Program_contracts).

### How does ruraq validate kernel capabilities without relying on kernel version numbers?

An execution contract defines what ruraq compiles for a given Linux BPF hook, including its Go entry signature, ELF section, attach target, and load flags.

To verify that a compiled ELF object is accepted on a specific kernel, run `go tool ruraq verify object.o`. Without flags, `ruraq verify` checks program types, map types, and helper availability on the running kernel via `cilium/ebpf/features` and performs an isolated verifier load without attaching or pinning. For offline cross-checks, pass `-kernel-btf path` to validate BTF types and kfuncs directly against a reference `vmlinux.btf`.

### How should I run `go vet -vettool` in a large monorepo?

`go vet` spawns the analyzer binary once per package in the transitive dependency graph. In a large monorepo, running `go vet -vettool` across `./...` from a cold cache incurs one `fork/exec` per transitive package even when most packages contain no BPF entries.

Scope `go vet -vettool` to the packages that own your datapath code (for example, `go vet -vettool=$(go tool -n ruraq) ./pkg/datapath/...`) and persist `GOCACHE` across CI runs so `cmd/go` reuses cached vet actions for unchanged dependencies.

### How are large and runtime-bounded loops lowered?

Ruraq uses a hybrid loop lowering strategy. Small constant-bounded loops (at most 64 iterations and at most 2,048 estimated instructions) stay on classic portable BPF jumps so compiled objects remain compatible with Linux 5.15 and 6.1 and preserve minimal instruction overhead.

When target BTF provides Linux 6.4+ open-coded numeric iterators (`struct bpf_iter_num` and `bpf_iter_num_new`, `bpf_iter_num_next`, `bpf_iter_num_destroy`), large static loops and runtime-bounded counted loops with proven bounds (`0 <= start <= end <= 1,000,000`) lower automatically to `bpf_iter_num` with LIFO iterator cleanup on every exit path, including `break`, early `return`, and `defer`. When targeting Linux 7.4+ BTF, `TargetForBTF` also enables extended 2,048-byte stack frames, 16-byte `R0:R2` return pairs, Arena BTF type tags and fetch atomics, `bpf_ksock_sendto`, and scalar-evolution (`HasSCEV`) loops. When targeting older BTF without `bpf_iter_num`, small static loops remain classic BPF jumps while loops exceeding classic verifier limits fail compilation with a diagnostic suggesting a smaller constant bound or Linux 6.4+ `-kernel-btf`.

## Types and Values

### What is the size of int, uint, and uintptr in ruraq?

Native `int`, `uint`, and `uintptr` values require a 64-bit source ABI and are always 64 bits wide, matching the 64-bit architectural BPF registers (`R0` through `R10`).

Operations on narrower fixed-width types (`int8`, `int16`, `int32`, `uint8`, `uint16`, `uint32`) emit explicit width normalization (masking or sign extension) whenever needed so wraparound, right shifts, and comparisons match Go's exact arithmetic rules rather than leaking upper 64-bit register bits.

### How are floating-point and complex numbers supported without BPF FP hardware?

The BPF ISA defines no floating-point registers and no hardware floating-point instructions. Ruraq lowers `float32`, `float64`, `complex64`, and `complex128` in software on 64-bit integer registers and stack slots, covering IEEE 754 arithmetic (`+`, `-`, `*`, `/`, unary `-`), relational comparisons, `min` and `max`, integer and float-width conversions, raw bit conversions (`math.Float32bits`, `math.Float32frombits`, `math.Float64bits`, `math.Float64frombits`), and the `real`, `imag`, and `complex` built-ins.

Comparisons map non-NaN IEEE 754 bit patterns to total-order signed integer keys while treating NaN as unordered and equating `-0` with `+0`. Because floating-point and complex values are lowered purely in software inside an invocation, they are excluded from cross-domain BPF map key and value layouts.

### When should I check `ok` after a persistent map lookup?

The Linux `bpf_map_lookup_elem` helper returns a nullable map-value pointer. Go map indexing exposes that state through the comma-ok result. Check it when the program must distinguish an absent entry from the zero value.

```go
func BumpGood(key uint32) {
	exampleCounts[key]++
}
```

### Can I use ordinary Go maps and append on slices?

Yes, when their backing storage and growth are statically bounded and confined to the current invocation.

A local `make(map[K]V)` is accepted when it resolves to a single local allocation with boolean or integer scalar keys and values and a finite insertion bound that fits inside the 512-byte BPF stack frame. The compiler computes table capacity from reachable insertion sites and bounded loop trip counts rather than trusting the optional `make` size hint. Lookup, update, comma-ok, `len`, `delete`, `clear`, nil-map reads, and read-only `range` all work; writes to a nil map and mutation during `range` are rejected.

Slices backed by fixed local arrays or bounded `make([]T, n)` allocations support aliases, `len`, `cap`, bounds-proven indexing, `range`, `copy`, `clear`, and `append` whenever static analysis proves the backing capacity will never grow.

```go
func CollectBounded(n uint32) uint32 {
	var backing [8]uint32
	s := backing[:0]
	if n > 8 {
		n = 8
	}
	for i := uint32(0); i < n; i++ {
		s = append(s, i*2)
	}
	return uint32(len(s))
}
```

Unbounded `append` growth, dynamic reslice low offsets, and slices whose backing storage escapes the entry function are rejected.

### How are package-level globals and `init` functions compiled?

Supported package-level mutable globals (booleans, integers, and fixed arrays or structs of those scalars) lower to compiler-generated `.data` and `.bss` BPF maps, while immutable globals and `//go:embed` data live in `.rodata`. Pure `init` bodies (including bounded loops, lookup tables, and pure helpers) and `sync.OnceValue` / `sync.OnceValues` initializers are evaluated at compile time and frozen into those sections so Go initialization code never runs in the kernel.

`ruraq build` and `ruraq.Compile` emit those backing sections into the ELF object automatically, and `.rodata` scalars can be overridden before load via `CollectionSpec.Variables`.

## Pointers and Allocation

### What is the difference between `new(T)`, `new(x)`, `atomic.Pointer[T]`, and `Arena`?

Because eBPF has no Go heap garbage collector, ruraq distinguishes local stack allocation from explicit kernel-managed memory.

`new(T)` allocates zero-initialized local storage. The compiler uses the BPF stack when the frame fits. It can promote a large, non-escaping value to a hidden per-CPU scratch map. `new(x)` evaluates `x` once and copies its value into fresh local storage. Neither pointer may escape the current function.

`sync/atomic.Pointer[T]` stores a kernel-owned BTF kptr object in a persistent map value. `Store(&value)` allocates and stores an object, then drops the previous value. `Store(nil)` removes and drops the current object. `Swap` exchanges and returns the old owned reference.

`ruraq.Arena` provides explicit shared page-backed memory. Use it when userspace must share the allocation or when code needs explicit page-backed storage. `MapExtra` is optional when zero. `Alloc[T]` computes the required 4 KiB page count automatically from `T`'s size (supporting multi-page types up to `MaxPages`) and returns a nullable pointer. Check the pointer and release it with `defer arena.Free(pointer)`. Accessing arena memory emits the reserved `MOV64` address-space cast (`offset = 1`), so load arena programs directly from the raw ELF bytes emitted by `ruraq build` or `ruraq.Compile` rather than re-marshaling individual instructions.

```go
func ReplaceEntry(tag uint32) {
	exampleSlot.Store(&ExampleEntry{Tag: tag})
}
```

### How do I know whether a variable lives in a register or on the stack?

The register allocator runs control-flow-graph liveness analysis across branches, loop backedges, and `RunDefers` sites. Scalar SSA values with non-overlapping live intervals are assigned to callee-saved registers `R6` through `R9`, which subprograms save and restore across calls. Remaining scalar intervals spill to stack slots.

Pointer values and SSA `Phi` results always stay in dedicated 8-byte stack slots rather than registers. Keeping pointers and `Phi` joins in explicit stack slots ensures that Linux verifier pointer types, nullability refinements, and edge-copy semantics remain predictable across complex control-flow graphs.

## Concurrency

### Why does go map to Linux workqueues instead of real goroutines?

A Go goroutine depends on a user-space runtime scheduler, growable stacks, and the ability to block on channels or syscalls. Linux eBPF programs run to completion inside kernel hook contexts and cannot suspend.

Rather than building a custom continuation runtime inside BPF, ruraq lowers a restricted subset of `go` statements directly onto Linux `bpf_wq` workqueue callbacks in XDP and TC programs. Launch targets must be statically resolved functions or function literals with no receiver, no type parameters, no variadic parameters, no return values, and scalar arguments fitting in the five BPF argument registers. Closures may capture only read-only scalar locals whose values can be copied at launch; mutable captures, context pointers, and loop-captured closures whose per-launch lifetime cannot be proven are rejected.

### Why are there 16 work items per go statement, and why does saturation drop packets?

Scheduling a single shared `bpf_wq` work item per launch site would overwrite captured arguments and coalesce concurrent launches, losing independent Go calls. Because BPF maps are statically bounded, ruraq generates a 16-entry array map for each static `go` launch site. Each entry stores the kernel work item, a compiler-owned state word coordinated via compare-and-swap, and a snapshot of the scalar payload. A busy slot is never resubmitted, so workqueue coalescing cannot hide an accepted launch.

Go's `go` statement cannot return an error, yet admission can fail when all 16 slots are occupied or `bpf_wq_start` returns an error. Silently dropping accepted work would misrepresent the source program. ruraq therefore surfaces saturation directly in the entry verdict, returning `XDP_DROP` for XDP or `TC_ACT_SHOT` for TC. Launches admitted by earlier statements are not rolled back, and the entry never waits for callbacks to finish.

### Why do channels require non-blocking select with default?

Blocking on an empty or full channel requires suspending the running invocation until another thread wakes it up, which eBPF does not allow. Allowing a blocking send or receive would either be rejected by the verifier or force a silent semantic change.

A package-level bidirectional `make(chan T, N)` lowers to a BPF array-backed channel with a kernel spin lock. Adding `//ruraq:map queue` lowers `make(chan T, N)` to `BPF_MAP_TYPE_QUEUE`, and a send-only `chan<- T = make(chan T, N)` lowers to `BPF_MAP_TYPE_RINGBUF`. Native tests use ordinary buffered Go channels.

```go
func EnqueueDrop(event DropEvent) {
	select {
	case exampleDrops <- event:
	default:
	}
}
```

Use `select` with `default` for BPF sends and receives. A ring buffer supports BPF sends and userspace receives. A BPF queue (`//ruraq:map queue`) supports nonblocking sends and receives in both directions.

Invocation-local buffered channels stored on the BPF stack also support `close`, capacity-bounded `range` when a single `close` dominates the loop outside nested loops, and direct send or receive inside a single linear block where queue occupancy is statically proven at every step.

### How does `log/slog` work in a BPF program?

The compiler assigns each reachable `slog` call a fixed schema and emits only
dynamic attribute values into an internal ring buffer. Message text, keys, and
group names stay in generated userspace code. Messages and keys must be static;
attribute types need a fixed-size encoding, strings need a proven bound, and a
record may not exceed 4096 bytes. The generated `LogReader` yields
`slog.Record` values, forwards them to a standard `slog.Handler`, reports the
drop counter, and implements `io.Closer`. Its reads use short deadlines to
notice context cancellation without a background goroutine. The minimum log level is stored in the `.rodata` variable `ruraq_slog_level`
and can be set before loading through the pinned `cilium/ebpf`
`CollectionSpec.Variables` API. Disabled call sites take a level guard; the
kernel verifier may simplify it, but dead-code elimination is not guaranteed.

### How does multi-case select avoid deadlocks and preserve Go's random choice?

Two entries in the same package can select across the same set of package-level channels in opposite source orders. Acquiring spin locks in source order would create a classic lock-order inversion deadlock under concurrent execution.

Before acquiring any lock, ruraq evaluates all send operands, looks up every participating channel map, and deduplicates locks by stable channel identity. It then acquires those locks in one canonical identity order and releases them in reverse order. While locks are held, ready cases are arbitrated using pseudorandom priorities with bounded collision retries so selection is independent of source order. If all bounded retries collide, a runtime selection failure is recorded in a separate diagnostic map rather than taking `default`. Channel-state maps are marked `BPF_F_RDONLY` for userspace so map file descriptors cannot corrupt FIFO queue state.

### Can package globals use `sync/atomic` or `sync.Mutex`?

Package-level `atomic.Int32`, `atomic.Uint32`, `atomic.Int64`, `atomic.Uint64`, and `atomic.Bool` values use shared `.bss` or `.data` storage. Their supported atomic methods lower to BPF atomic instructions.

`sync.Mutex` fields lower to `bpf_spin_lock` in supported `map[K]*V` and addressable `[N]V` values. Linux only permits spin-lock fields in hash and array maps, so `map[*ruraq.Task]V` values cannot contain a mutex. Each map value can contain one mutex. Do not call helpers, kfuncs, map operations, or channel operations while the lock is held. Native Go tests use the standard library implementations.

## Functions, Methods, and Control Flow

### How do interfaces, closures, and function values work without a Go runtime?

Synchronous function values are accepted when SSA proves either a single capture-free function or a finite `Phi` whose incoming edges each resolve to a capture-free function. A single target lowers to a direct BPF `CALL`; a finite `Phi` lowers to a compiler-owned integer tag and direct-call branches without emitting runtime BPF function pointers.

```go
func CheckPolicy(eth uint32) bool {
	var policy Policy = exactEth(0x0800)
	return policy.Allow(eth)
}
```

Direct non-escaping closures may capture local scalar or fixed aggregate values by reference across calls. Concrete value-receiver methods, pointer-receiver methods on proven non-nil local stack values, and concrete generic instantiations all lower directly through their monomorphized SSA bodies. Open interface dispatch, escaping closures, and unresolved function values are rejected.

### Why are panic, recover, and general recursion rejected?

The Linux kernel verifier requires static termination proofs and forbids unbounded recursive call frames and runtime stack unwinding. General `panic`, `recover`, and open-ended recursion cannot be lowered faithfully to BPF.

Two narrow, statically proven forms are accepted without changing Go semantics. First, a pure scalar recursive strongly connected component over a proven finite integer domain of at most 16 values (terminating within 64 recursive calls and 100,000 SSA steps) is evaluated at compile time under Go's integer rules and lowered to a finite dispatch with zero recursive BPF frames.

```go
func BoundedFactorial(ctx *ruraq.XDP) ruraq.Verdict {
	packet := ctx.Bytes()
	if len(packet) < 2 {
		return ruraq.Drop
	}
	n := uint32(packet[0])
	if n > 12 {
		return ruraq.Drop
	}
	packet[1] = byte(fact(n))
	return ruraq.Pass
}
```

Second, a single straight-line zero-argument helper with one named scalar result, one to three direct `defer` closures updating that result with fixed-width scalar arithmetic, and one constant explicit `panic` caught by a direct `recover` that discards the payload is lowered statically in LIFO order.

### Why does a subprogram call fail with an argument register limit error?

The BPF ISA provides exactly five argument registers (`R1` through `R5`) for every subprogram call. Receivers, explicit parameters, 3-register scalar slice descriptors (pointer, length, capacity), closure captures, hidden caller-owned stack out-parameter pointers for fixed aggregate or multi-value tuple returns, and compiler-generated asynchronous failure flags all share those five registers. Any call whose combined slots exceed five is rejected at compile time.

## Packages, ELF Objects, and Implementation

### Why does ruraq build emit one multi-program ELF per package?

Go packages frequently define multiple BPF entries that work together, such as an XDP ingress filter and a TC egress classifier sharing a hash map, folded `.data` globals, or a persistent channel. Emitting one ELF object per function would duplicate map definitions and prevent entries loaded together from sharing map instances automatically. Merging all entries into one BPF function would destroy independent attach points, return types, and execution lifetimes.

By default, `ruraq build` and `ruraq.Compile` emit one relocatable ELF per Go package. Each entry remains an independent ELF function symbol in its own program section, while package-level maps and globals are emitted once in deterministic declaration order and shared across every entry loaded from that object. Single-entry compilation remains available via `-entry` (or `Options.Entry`).

### Why are helper subprograms not deduplicated across entries?

Each entry in a multi-program package ELF receives its own namespaced copy of reachable helper subprograms. Sharing one compiled subprogram across entries of different program types would require proving that calling conventions, BTF metadata, callback references, verifier context assumptions, and target-specific lowerings are identical for every caller. Keeping helper subprograms isolated per entry guarantees independent verification while still allowing entries to share package-level maps.

### What compiler technology is used to build ruraq?

ruraq is written entirely in Go. Its frontend loads and type-checks Go modules with `golang.org/x/tools/go/packages` and builds SSA with `golang.org/x/tools/go/ssa`. Its middle end performs reachability, interval value-range analysis, escape analysis, memory-region provenance, linear ownership verification, and bounded recursion specialization directly on Go SSA. Its backend performs CFG liveness register allocation (`R6` through `R9`), emits RFC 9669 little-endian BPF instructions, and writes relocatable 64-bit BPF ELF objects with `.BTF`, `.BTF.ext`, and CO-RE relocations.

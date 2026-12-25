// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

var topicEntries = []helpEntry{
	{
		Name:  "directives",
		Short: "compiler directives (//ruraq:section, //ruraq:map, ...)",
		Long: `Ruraq infers most BPF metadata from Go types and signatures and recognizes five
//ruraq: comment directives. Unknown directives or directives detached from a
valid package-level declaration are rejected at compile time.

  - //ruraq:section <section> attaches to a non-generic package-level function
    with a body to select its ELF section name. Use it to disambiguate hooks
    that share a context type (such as cgroup/*, lwt_*, tracepoint/<cat>/<ev>,
    raw_tp/sys_enter, raw_tp/sys_exit, or kprobe/<sym>) and for BTF-typed hooks
    including fentry/<fn>, fexit/<fn>, fmod_ret/<fn>, lsm/<hook>,
    freplace/<fn>, and struct_ops.
  - //ruraq:map <flags> attaches to a single named package-level var declaring
    a native Go map, array, or channel. Flags are a comma-separated subset of
    the closed allowlist {lru, percpu, queue, perf, bloom, pin}: lru and percpu
    apply to map[K]V, percpu applies to [N]V, queue or perf applies to channels,
    bloom applies to make(map[V]struct{}, N), and the orthogonal pin modifier
    (for example //ruraq:map pin or //ruraq:map lru, pin) emits
    LIBBPF_PIN_BY_NAME (PinByName) in .maps BTF so external loaders can pin and
    share maps by name. Map capacity always comes from Go syntax (make(..., N)
    or [N]T), not from //ruraq:map.
  - //ruraq:export [symbol] attaches to a package-level helper function to emit
    global BTF linkage (BTF_FUNC_GLOBAL / STB_GLOBAL) under its Go name or an
    explicit C symbol identifier so another program can attach via
    freplace/<symbol>. Packages containing only //ruraq:export functions (with
    no hook entry) compile under ruraq build -elf-only (and -split) into .text
    library objects suitable for static linking with bpftool gen object.
  - //ruraq:kfunc <symbol> attaches to a non-generic, non-variadic package-level
    function whose body is a canonical panic stub (panic("ruraq: ...")), binding
    the function to an external kernel kfunc validated against reference BTF.
  - //ruraq:structopstable <btf_type> attaches to a single package-level var
    holding a struct literal of struct_ops callbacks, binding the table to the
    named kernel BTF struct type.

Example directives:

	//ruraq:map lru,percpu
	var sessions = make(map[uint32]uint64, 1024)

	//ruraq:section fexit/close_fd
	func ObserveClose(fd uint32, ret int32) int32 {
		return 0
	}

Read-only embedded files use standard Go //go:embed directives (placed in
.rodata), exported package-level var declarations placed in .rodata preserve
load-time reads for external BPF loaders (libbpf, aya, bpftool, cilium/ebpf),
mutable package-level var declarations lower to .data or .bss globals, and the
BPF license string is configured with the -license flag on ruraq build
(default "GPL") rather than a separate //ruraq: directive.
`,
	},
	{
		Name:  "maps",
		Short: "native Go types lowered to BPF maps and kernel primitives",
		Long: `Package-level Go declarations lower directly to Linux BPF ELF .maps definitions.
Key and value layouts come from the Go types, capacity comes exclusively from
Go syntax (make(..., N) or [N]T), and //ruraq:map selects kernel map variants
when Go syntax alone is ambiguous.

Native Go map and channel lowerings:

  - map[K]V and map[K]*V (with make(..., N)): BPF_MAP_TYPE_HASH, with optional
    //ruraq:map lru, percpu, or lru,percpu.
  - [N]T: BPF_MAP_TYPE_ARRAY, with optional //ruraq:map percpu.
  - make(map[netip.Prefix]V, N): BPF_MAP_TYPE_LPM_TRIE for longest-prefix-match
    routing lookups.
  - [N]net.Conn and map[K]net.Conn: BPF_MAP_TYPE_SOCKMAP and
    BPF_MAP_TYPE_SOCKHASH for socket redirection.
  - [N]net.Interface and map[uint32]net.Interface: BPF_MAP_TYPE_DEVMAP and
    BPF_MAP_TYPE_DEVMAP_HASH for XDP device redirection.
  - make(map[*ruraq.Task]V): BPF_MAP_TYPE_TASK_STORAGE for task-local storage.
  - chan<- T: BPF_MAP_TYPE_RINGBUF for streaming events to userspace.
  - chan T: BPF_MAP_TYPE_QUEUE (FIFO) or BPF_MAP_TYPE_PERF_EVENT_ARRAY with
    //ruraq:map perf (//ruraq:map queue selects FIFO explicitly).
  - make([]V, 0, N): BPF_MAP_TYPE_STACK (LIFO push, pop, and peek idioms).
  - //ruraq:map bloom with make(map[V]struct{}, N): BPF_MAP_TYPE_BLOOM_FILTER.
  - //ruraq:map pin (or combined, such as //ruraq:map lru, pin): emits
    LIBBPF_PIN_BY_NAME in .maps BTF to pin and share named maps in /sys/fs/bpf.
  - [N]func(*Ctx) Ret: BPF_MAP_TYPE_PROG_ARRAY for BPF tail calls.
  - [N]map[K]V and map[OK]map[K]V: BPF_MAP_TYPE_ARRAY_OF_MAPS and
    BPF_MAP_TYPE_HASH_OF_MAPS.

Explicit kernel primitives in package ruraq cover BPF map types with no direct
Go language equivalent: ruraq.Arena (BPF_MAP_TYPE_ARENA), ruraq.CPUMap
(BPF_MAP_TYPE_CPUMAP), and ruraq.XSKMap (BPF_MAP_TYPE_XSKMAP).

	var counters [4]uint64
	var routes = make(map[netip.Prefix]uint32, 256)
	var events chan<- Event = make(chan Event, 4096)

Map iteration with range and len on persistent hash maps are not supported in
BPF and are rejected at compile time.
`,
	},
	{
		Name:  "restrictions",
		Short: "static BPF stack, instruction, loop, and recursion limits",
		Long: `Every compiled eBPF program must satisfy Ruraq's static resource and safety
limits before object emission. Specific Linux kernel releases may enforce
tighter runtime complexity limits in the kernel verifier.

Core compilation and execution limits:

  - Stack frame size: 512 bytes maximum per BPF function frame. Non-escaping
    locals remain on the stack when they fit; larger non-reentrant locals may
    be promoted to a hidden per-CPU scratch map.
  - Program instruction budget: 100,000 emitted BPF instructions maximum per
    entry function (with up to 256 reachable functions per call graph).
  - No garbage collector or escaping heap allocation: pointers to local values
    cannot escape their function, and goroutines or dynamic heap allocations
    are rejected.
  - Bounded loops: loops must have static trip counts or provably bounded
    termination so every control-flow path satisfies the verifier.
  - Bounded recursion: general recursion is rejected. A pure scalar recursive
    component is accepted only when every entry takes one integer argument,
    returns one integer result, has no captures, and has a proven domain of at
    most 16 distinct values that each terminate within 64 recursive calls.
    Ruraq evaluates the finite domain at compile time and emits direct dispatch
    with zero recursive BPF frames.
  - Monotonic clocks: time.Now() and time.Since() lower to monotonic kernel
    timestamps without wall-clock dates or time zones.
  - Subprogram ABI: BPF subprogram calls accept at most 5 arguments in
    registers R1 through R5, with a static call depth limit of 8 frames.

Static safety proofs check packet bounds, map pointer nullability, lock acquire
and release intervals, and kernel object or arena lifetimes prior to ELF
emission.
`,
	},
	{
		Name:  "stdlib",
		Short: "standard library reachability and kernel lowerings",
		Long: `Ruraq does not use a package allowlist or blocklist. Standard library packages,
third-party Go modules, and local packages are compiled identically by walking
the SSA call graph reachable from each eBPF entry function.

Pure Go functions whose reachable operations fit within BPF limits compile
directly from source. Functions without a Go SSA body (such as assembly stubs
or runtime-linked symbols) are rejected unless they are explicitly recognized
kernel lowerings.

Recognized standard library kernel-boundary and runtime lowerings (matched by
resolved package and object identity):

  - time: monotonic time.Now(), time.Since(), time.Duration arithmetic, and
    constant-duration time.AfterFunc timers.
  - log/slog: slog.Debug, slog.Info, slog.Warn, slog.Error, slog.LogAttrs, and
    slog.Group lower to a compiler-generated ring buffer filtered by the
    .rodata variable ruraq_slog_level.
  - sync/atomic and sync.Mutex: lower to BPF atomic instructions, kptr slots,
    and bpf_spin_lock / bpf_spin_unlock intervals.
  - math/rand/v2: pseudo-random generation lowered to bpf_get_prandom_u32.
  - net/netip: netip.Addr, netip.AddrPort, and netip.Prefix operations,
    including LPM trie map keys.
  - os.Getpid, os.Getuid, os.Getgid, and runtime.Callers: task identity and
    stack capture via kernel helpers.
  - errors.Is, hash/fnv, and io.WriteString (on *net.UDPConn): fixed-layout
    lowerings avoiding reflection or heap-escaping interfaces.

Pure-Go packages such as math/bits, encoding/binary, crypto/sha256, strings,
unicode/utf8, slices, and maps compile directly from their Go SSA bodies when
their reachable operations fit within BPF limits.

When a reachable call hits an unsupported operation, Ruraq reports the source
file and line of the failing operation followed by an indented call chain
showing how it was called from the entry function:

	# example.org/app
	./helper.go:12:9: unsupported operation ...
		call chain example.org/app.Entry -> example.org/app.helper
`,
	},
	{
		Name:  "btf",
		Short: "emitted BTF metadata, CO-RE relocations, and -kernel-btf",
		Long: `BTF metadata (.BTF and .BTF.ext) and CO-RE relocations are enabled by default
in ruraq build. Emitted objects describe Go-derived map layouts, function
prototypes, line info, and relocatable kernel field accesses so standard eBPF
loaders (cilium/ebpf, libbpf, aya, bpftool) can adapt one binary across Linux
kernel releases. Non-C Go type names such as generic instantiations are
sanitized to canonical C BTF identifiers ([A-Za-z_][A-Za-z0-9_]*).

Portable kernel struct reads use ruraq.KernelType partial projections. Embed a
blank ruraq.KernelType field tagged with the target kernel BTF struct name
(struct tag btf:"task_struct") and declare only the fields you read with their
kernel BTF field names (for example struct tag btf:"pid"). Ruraq records CO-RE
field relocations rather than hardcoding host offsets.

Use ruraq.FieldExists to test at load time whether a field path exists in the
target kernel's BTF before accessing it:

	func inspectTask(_ *ruraq.Syscall) error {
		if ruraq.FieldExists[TaskProjection]("real_parent.tgid") {
			// field exists on target kernel
		}
		return nil
	}

For offline, reproducible, or cross-kernel builds, pass -kernel-btf with a BTF
file or a directory containing vmlinux.btf:

	ruraq build -kernel-btf /path/to/vmlinux.btf ./...

To validate a compiled object's BTF types and kfunc requirements offline
against a target kernel BTF without loading into the host kernel, run:

	ruraq verify -kernel-btf /path/to/vmlinux.btf object.o
`,
	},
}

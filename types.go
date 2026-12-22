// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"errors"
	"net/netip"
)

// KernelType marks a struct as a partial projection of a kernel BTF type.
// Embed it as a blank field and set its btf tag to the kernel struct name.
// Every other field in the projection must have a btf tag naming its kernel
// field or field path.
type KernelType struct{ _ [0]func() }

// FieldExists reports whether fieldPath exists in the target kernel's BTF for
// the KernelType projection T. It is an eBPF compiler intrinsic and returns
// false when called as ordinary Go code.
func FieldExists[T any](fieldPath string) bool { return false }

// ErrEmpty reports that a persistent Kptr slot was observed empty.
var ErrEmpty = errors.New("ruraq: empty reference slot")

// ErrUnavailable reports that a persistent Kptr slot could not be accessed or
// that acquiring an independent reference from a non-empty slot failed.
var ErrUnavailable = errors.New("ruraq: reference unavailable")

// Kptr is an opaque persistent BPF reference slot. A zero-initialized
// package-level Kptr[T] lowers to a one-entry BPF_MAP_TYPE_ARRAY, and a
// top-level Kptr[T] field in a supported HashMap or Array value lowers to a
// BTF-tagged referenced kptr member. Kptr values must not be copied, allocated
// on the stack, or accessed directly; use Acquire, Store, Swap, Set, or Clear.
type Kptr[T any] struct {
	ptr *T
}

// Acquire obtains an independently owned reference to the kernel object stored
// in the slot without removing the slot's reference. It returns (nil, ErrEmpty)
// if the slot is empty, or (nil, ErrUnavailable) if the slot cannot be accessed
// or independent acquisition fails. It panics when called as an ordinary Go
// method.
func (p *Kptr[T]) Acquire() (*T, error) {
	panic("ruraq: Kptr.Acquire is an eBPF compiler intrinsic")
}

// Store atomically replaces the reference in the slot with value and releases
// any previous non-nil reference using the resource's release contract. Passing
// nil clears the slot. On failure before the exchange, Store returns
// ErrUnavailable and leaves value owned by the caller. It panics when called as
// an ordinary Go method.
func (p *Kptr[T]) Store(value *T) error {
	panic("ruraq: Kptr.Store is an eBPF compiler intrinsic")
}

// Set allocates a kernel object initialized with value, installs it in the
// slot, and releases the previously stored object. It returns false if
// allocation or slot access fails.
func (p *Kptr[T]) Set(value T) bool {
	panic("ruraq: Kptr.Set is an eBPF compiler intrinsic")
}

// Clear removes and releases the object stored in the slot.
func (p *Kptr[T]) Clear() {
	panic("ruraq: Kptr.Clear is an eBPF compiler intrinsic")
}

// Swap atomically replaces the reference in the slot with value and returns the
// previous owned reference, if any. A nil previous reference with a nil error
// indicates the slot was previously empty. On failure before the exchange, Swap
// returns (nil, ErrUnavailable) and leaves value owned by the caller. It panics
// when called as an ordinary Go method.
func (p *Kptr[T]) Swap(value *T) (*T, error) {
	panic("ruraq: Kptr.Swap is an eBPF compiler intrinsic")
}

// HashMap declares a persistent BPF resource with make(HashMap[…], capacity).
type HashMap[K comparable, V any] map[K]V

// Channel is a buffered channel that can be declared as a package-level BPF
// resource with make(Channel[T], capacity). Native Go uses ordinary channel
// semantics. In BPF, use non-blocking select with a default case; operations
// that could suspend an invocation are rejected by the compiler.
type Channel[T any] chan T

// Lookup returns a read-only pointer to the value for key, or nil when the key
// is absent. Compiled code must check for nil before reading the value. It
// panics when called as an ordinary Go function.
func (HashMap[K, V]) Lookup(key K) *V {
	panic("ruraq: HashMap.Lookup is an eBPF compiler intrinsic")
}

// Update stores value for key and reports whether the kernel helper succeeded.
// The operation is not atomic with a separate Lookup. It panics when called as
// an ordinary Go function.
func (HashMap[K, V]) Update(key K, value V) bool {
	panic("ruraq: HashMap.Update is an eBPF compiler intrinsic")
}

// Delete removes key from the map and reports whether the kernel helper
// succeeded. Absent keys return false. It panics when called as an ordinary Go
// function.
func (HashMap[K, V]) Delete(key K) bool {
	panic("ruraq: HashMap.Delete is an eBPF compiler intrinsic")
}

// PerCPUHashMap declares a persistent BPF resource with make(PerCPUHashMap[…], capacity).
type PerCPUHashMap[K comparable, V any] map[K]V

// Lookup returns a read-only pointer to the current CPU's value for key, or
// nil when the key is absent. It panics when called as an ordinary Go function.
func (PerCPUHashMap[K, V]) Lookup(key K) *V {
	panic("ruraq: PerCPUHashMap.Lookup is an eBPF compiler intrinsic")
}

// Update stores value in the current CPU's slot for key and reports whether
// the kernel helper succeeded. It panics when called as an ordinary Go function.
func (PerCPUHashMap[K, V]) Update(key K, value V) bool {
	panic("ruraq: PerCPUHashMap.Update is an eBPF compiler intrinsic")
}

// Delete removes key from the map and reports whether the kernel helper
// succeeded. Absent keys return false. It panics when called as an ordinary Go
// function.
func (PerCPUHashMap[K, V]) Delete(key K) bool {
	panic("ruraq: PerCPUHashMap.Delete is an eBPF compiler intrinsic")
}

// LRUHashMap declares a persistent BPF resource with make(LRUHashMap[…], capacity).
type LRUHashMap[K comparable, V any] map[K]V

// Lookup returns a read-only pointer to the value for key, or nil when absent.
// It panics when called as an ordinary Go function.
func (LRUHashMap[K, V]) Lookup(key K) *V {
	panic("ruraq: LRUHashMap.Lookup is an eBPF compiler intrinsic")
}

// Update stores value for key and reports whether the kernel helper succeeded.
// It panics when called as an ordinary Go function.
func (LRUHashMap[K, V]) Update(key K, value V) bool {
	panic("ruraq: LRUHashMap.Update is an eBPF compiler intrinsic")
}

// Delete removes key from the map and reports whether the kernel helper
// succeeded. Absent keys return false. It panics when called as an ordinary Go
// function.
func (LRUHashMap[K, V]) Delete(key K) bool {
	panic("ruraq: LRUHashMap.Delete is an eBPF compiler intrinsic")
}

// LRUPerCPUHashMap declares a persistent BPF resource with make(LRUPerCPUHashMap[…], capacity).
type LRUPerCPUHashMap[K comparable, V any] map[K]V

// Lookup returns a read-only pointer to the current CPU's value for key, or
// nil when absent. It panics when called as an ordinary Go function.
func (LRUPerCPUHashMap[K, V]) Lookup(key K) *V {
	panic("ruraq: LRUPerCPUHashMap.Lookup is an eBPF compiler intrinsic")
}

// Update stores value in the current CPU's slot for key and reports whether
// the kernel helper succeeded. It panics when called as an ordinary Go function.
func (LRUPerCPUHashMap[K, V]) Update(key K, value V) bool {
	panic("ruraq: LRUPerCPUHashMap.Update is an eBPF compiler intrinsic")
}

// Delete removes key from the map and reports whether the kernel helper
// succeeded. Absent keys return false. It panics when called as an ordinary Go
// function.
func (LRUPerCPUHashMap[K, V]) Delete(key K) bool {
	panic("ruraq: LRUPerCPUHashMap.Delete is an eBPF compiler intrinsic")
}

// PerCPUArray declares a persistent BPF resource with make(PerCPUArray[…], capacity).
type PerCPUArray[V any] []V

// Lookup returns a read-only pointer to the current CPU's value at index, or
// nil when index is out of range. It panics when called as an ordinary Go
// function.
func (PerCPUArray[V]) Lookup(index uint32) *V {
	panic("ruraq: PerCPUArray.Lookup is an eBPF compiler intrinsic")
}

// Update stores value in the current CPU's slot at index and reports whether
// the kernel helper succeeded. It panics when called as an ordinary Go function.
func (PerCPUArray[V]) Update(index uint32, value V) bool {
	panic("ruraq: PerCPUArray.Update is an eBPF compiler intrinsic")
}

// LPMTrie stores IP routes and looks them up by longest matching prefix.
type LPMTrie[V any] struct{ MaxEntries uint32 }

// Lookup returns the value stored for exactly prefix, if present.
func (LPMTrie[V]) Lookup(prefix netip.Prefix) (V, bool) { panic("ruraq: LPMTrie.Lookup requires BPF") }

// Match looks up a full IPv4 or IPv6 address.
func (LPMTrie[V]) Match(addr netip.Addr) (V, bool) { panic("ruraq: LPMTrie.Match requires BPF") }

// Update stores a route. An invalid prefix returns syscall.EINVAL.
func (LPMTrie[V]) Update(prefix netip.Prefix, value V) error {
	panic("ruraq: LPMTrie.Update requires BPF")
}

// Delete removes a route. An invalid prefix returns syscall.EINVAL.
func (LPMTrie[V]) Delete(prefix netip.Prefix) error { panic("ruraq: LPMTrie.Delete requires BPF") }

// DevMap declares a BPF_MAP_TYPE_DEVMAP for XDP device redirection.
type DevMap struct {
	MaxEntries uint32
}

// Redirect requests XDP redirection to the device at key via bpf_redirect_map,
// returning fallback (XDPAborted, XDPDrop, XDPPass, or XDPTx) if missing.
// It panics when called as an ordinary Go function.
func (DevMap) Redirect(key uint32, fallback XDPAction) XDPAction {
	panic("ruraq: DevMap.Redirect is an eBPF compiler intrinsic")
}

// DevMapHash declares a BPF_MAP_TYPE_DEVMAP_HASH for XDP device redirection.
type DevMapHash struct {
	MaxEntries uint32
}

// Redirect requests XDP redirection to the hashed device key via
// bpf_redirect_map, returning fallback if missing.
func (DevMapHash) Redirect(key uint32, fallback XDPAction) XDPAction {
	panic("ruraq: DevMapHash.Redirect is an eBPF compiler intrinsic")
}

// CPUMap declares a BPF_MAP_TYPE_CPUMAP for XDP CPU redirection.
type CPUMap struct {
	MaxEntries uint32
}

// Redirect requests XDP redirection to the CPU entry at key via
// bpf_redirect_map, returning fallback if missing.
func (CPUMap) Redirect(key uint32, fallback XDPAction) XDPAction {
	panic("ruraq: CPUMap.Redirect is an eBPF compiler intrinsic")
}

// XSKMap declares a BPF_MAP_TYPE_XSKMAP for XDP AF_XDP socket redirection.
type XSKMap struct {
	MaxEntries uint32
}

// Redirect requests XDP redirection to the AF_XDP socket at key via
// bpf_redirect_map, returning fallback if missing.
func (XSKMap) Redirect(key uint32, fallback XDPAction) XDPAction {
	panic("ruraq: XSKMap.Redirect is an eBPF compiler intrinsic")
}

// Queue declares a BPF_MAP_TYPE_QUEUE backed by a Go buffered channel.
// Initialize it at package scope with make(Queue[V], maxEntries).
type Queue[V any] chan V

// Peek returns the oldest element via bpf_map_peek_elem without removing it,
// reporting whether an element was present.
func (Queue[V]) Peek() (V, bool) {
	panic("ruraq: Queue.Peek is an eBPF compiler intrinsic")
}

// Stack declares a keyless LIFO BPF_MAP_TYPE_STACK.
type Stack[V any] struct {
	MaxEntries uint32
}

// Push pushes value via bpf_map_push_elem (flags 0) without evicting existing
// elements when full.
func (Stack[V]) Push(value V) error {
	panic("ruraq: Stack.Push is an eBPF compiler intrinsic")
}

// Pop pops the newest element via bpf_map_pop_elem and reports whether an
// element was removed.
func (Stack[V]) Pop() (V, bool) {
	panic("ruraq: Stack.Pop is an eBPF compiler intrinsic")
}

// Peek returns the newest element via bpf_map_peek_elem without removing it,
// reporting whether an element was present.
func (Stack[V]) Peek() (V, bool) {
	panic("ruraq: Stack.Peek is an eBPF compiler intrinsic")
}

// BloomFilter declares a keyless BPF_MAP_TYPE_BLOOM_FILTER.
type BloomFilter[V any] struct {
	MaxEntries uint32
}

// Insert inserts value into the Bloom filter via bpf_map_push_elem.
func (BloomFilter[V]) Insert(value V) error {
	panic("ruraq: BloomFilter.Insert is an eBPF compiler intrinsic")
}

// Contains queries possible membership of value via bpf_map_peek_elem.
// False positives are possible; false negatives do not occur for inserted values.
func (BloomFilter[V]) Contains(value V) bool {
	panic("ruraq: BloomFilter.Contains is an eBPF compiler intrinsic")
}

// PerfEventArray declares a BPF_MAP_TYPE_PERF_EVENT_ARRAY emitting fixed-size
// event records of type T.
type PerfEventArray[T any] struct {
	MaxEntries uint32
}

// Output writes event to the current CPU's perf ring via bpf_perf_event_output
// and returns the kernel errno on failure.
func (PerfEventArray[T]) Output(ctx *Tracepoint, event T) error {
	panic("ruraq: PerfEventArray.Output is an eBPF compiler intrinsic")
}

// StackTrace declares a BPF_MAP_TYPE_STACK_TRACE map storing kernel stack
// traces of up to Depth 64-bit instruction pointers.
type StackTrace struct {
	MaxEntries uint32
	Depth      uint32
}

// Capture records the current kernel stack trace via bpf_get_stackid (flags 0).
// It returns the stack ID on success or zero and the kernel errno on failure.
func (StackTrace) Capture(ctx *Tracepoint) (uint32, error) {
	panic("ruraq: StackTrace.Capture is an eBPF compiler intrinsic")
}

// SockMap declares a BPF_MAP_TYPE_SOCKMAP for socket redirection.
type SockMap struct {
	MaxEntries uint32
}

// RedirectSKB redirects an sk_skb/stream_verdict packet to the socket at key
// via bpf_sk_redirect_map.
func (SockMap) RedirectSKB(ctx *SKSKB, key uint32, ingress bool) SKAction {
	panic("ruraq: SockMap.RedirectSKB is an eBPF compiler intrinsic")
}

// RedirectMsg redirects an sk_msg message to the socket at key via
// bpf_msg_redirect_map.
func (SockMap) RedirectMsg(ctx *SocketMessage, key uint32, ingress bool) SKAction {
	panic("ruraq: SockMap.RedirectMsg is an eBPF compiler intrinsic")
}

// SockHash declares a BPF_MAP_TYPE_SOCKHASH for keyed socket redirection.
type SockHash[K any] struct {
	MaxEntries uint32
}

// RedirectSKB redirects an sk_skb/stream_verdict packet to the socket for key
// via bpf_sk_redirect_hash.
func (SockHash[K]) RedirectSKB(ctx *SKSKB, key K, ingress bool) SKAction {
	panic("ruraq: SockHash.RedirectSKB is an eBPF compiler intrinsic")
}

// RedirectMsg redirects an sk_msg message to the socket for key via
// bpf_msg_redirect_hash.
func (SockHash[K]) RedirectMsg(ctx *SocketMessage, key K, ingress bool) SKAction {
	panic("ruraq: SockHash.RedirectMsg is an eBPF compiler intrinsic")
}

// ArrayOfHashMaps declares a BPF_MAP_TYPE_ARRAY_OF_MAPS whose inner template
// is a HashMap[K, V].
type ArrayOfHashMaps[K comparable, V any] []HashMap[K, V]

// HashOfHashMaps declares a BPF_MAP_TYPE_HASH_OF_MAPS whose inner template
// is a HashMap[K, V].
type HashOfHashMaps[OuterK, K comparable, V any] map[OuterK]HashMap[K, V]

// TaskStorage declares a BPF_MAP_TYPE_TASK_STORAGE map storing per-task values
// of type V.
type TaskStorage[V any] map[*Task]V

// Array declares a persistent BPF resource with make(Array[…], capacity).
type Array[V any] []V

// Lookup returns a read-only pointer to the value at index, or nil when index
// is out of range. Compiled code must check for nil before reading the value.
func (a Array[V]) Lookup(index uint32) *V {
	if uint64(index) >= uint64(len(a)) {
		return nil
	}
	return &a[index]
}

// Update stores value at index and reports whether the kernel helper succeeded.
func (a Array[V]) Update(index uint32, value V) bool {
	if uint64(index) >= uint64(len(a)) {
		return false
	}
	a[index] = value
	return true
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

// RingBuffer declares a persistent BPF resource with make(RingBuffer[…], capacity).
type RingBuffer[T any] chan T

// ProgramArray declares a BPF program array whose entries share the entry
// point signature F. Populate it from userspace; calls from BPF are tail calls.
type ProgramArray[F any] []F

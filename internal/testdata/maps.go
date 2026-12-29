// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"net"
	"net/netip"
	"os"
	"runtime"
	"ruraq.dev"
	"sync"
)

var (
	Results        [8]uint32
	Counts                = make(map[uint32]uint64, 128)
	Unchecked             = make(map[uint32]*uint64, 16)
	dynamicEntries uint32 = 8
	Dynamic               = make(map[uint32]uint32, dynamicEntries)
	StringKeys            = make(map[string]uint32, 8)
)

func updateResult(index, processID uint32) bool {
	Results[index] = processID
	return true
}

func ArrayUpdate(ctx *ruraq.Tracepoint) {
	if updateResult(1, uint32(os.Getpid())) {
		return
	}
}

func ArrayUpdateXDP(ctx *ruraq.XDP) ruraq.Verdict {
	Results[2] = 42
	return ruraq.Pass
}

func HashLookup(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value, ok := Counts[binary.LittleEndian.Uint32(pkt[4:8])]
	var packetResult uint32
	if ok {
		packetResult = uint32(value)
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func UncheckedLookup(ctx *ruraq.Tracepoint) {
	HelperOutputs[0] = uint64(*Unchecked[uint32(os.Getpid())])
}

func DynamicMapLookup(ctx *ruraq.Tracepoint) {
	value, ok := Dynamic[0]
	if !ok {
		return
	}
	HelperOutputs[0] = uint64(value)
}

func StringKeyLookup(ctx *ruraq.Tracepoint) {
	value, ok := StringKeys[""]
	if !ok {
		return
	}
	HelperOutputs[0] = uint64(value)
}

type TraceEvent struct {
	PID   uint32
	Kind  uint32
	Value uint64
}

type PointerEvent struct {
	Value *uint64
}

var (
	Events          chan<- TraceEvent   = make(chan TraceEvent, 32768)
	InvalidEvents   chan<- PointerEvent = make(chan PointerEvent, 32768)
	InvalidRingSize chan<- uint32       = make(chan uint32, 0)
)

func EmitEvent(ctx *ruraq.Tracepoint) {
	event := TraceEvent{PID: uint32(os.Getpid()), Kind: 1, Value: 42}
	select {
	case Events <- event:
	default:
	}
}

func InvalidEvent(ctx *ruraq.Tracepoint) {
	event := PointerEvent{}
	select {
	case InvalidEvents <- event:
	default:
	}
}

func InvalidRingCapacity(ctx *ruraq.Tracepoint) {
	event := uint32(1)
	select {
	case InvalidRingSize <- event:
	default:
	}
}

type PaddedKey struct {
	Tag   uint8
	Flags bool
	Port  uint16
	Addr  [4]byte
}

type PaddedVal struct {
	Active bool
	Count  uint64
}

var (
	DelMap      = make(map[uint32]*uint64, 16)
	OtherDelMap = make(map[uint32]uint64, 16)
	AggMap      = make(map[PaddedKey]PaddedVal, 16)
	//ruraq:map percpu
	PCPUHash = make(map[uint32]uint64, 16)
	//ruraq:map percpu
	PCPUArr [8]uint64
	//ruraq:map lru
	LRUHash = make(map[uint32]uint64, 4)
	//ruraq:map lru,percpu
	LRUPCPU   = make(map[uint32]uint64, 4)
	Routes4   = make(map[netip.Prefix]uint32, 16)
	Routes6   = make(map[netip.Prefix]uint32, 16)
	BadRoutes = make(map[netip.Prefix]uint32, 16)
	Devs      [8]net.Interface
	DevHashes = make(map[uint32]net.Interface, 8)
	CPUs      = ruraq.CPUMap{MaxEntries: 8}
	XSKs      = ruraq.XSKMap{MaxEntries: 8}
	WorkQueue = make(chan uint32, 4)
	WorkStack = make([]uint32, 0, 4)
	//ruraq:map bloom
	SeenBloom = make(map[uint32]struct{}, 32)
	//ruraq:map perf
	PerfOut                         = make(chan TraceEvent, 16)
	OtherEvents   chan<- TraceEvent = make(chan TraceEvent, 32768)
	SockArr       [8]net.Conn
	SockTbl       = make(map[uint32]net.Conn, 8)
	NestedArr     [4]map[uint32]uint64
	NestedHash    = make(map[uint32]map[uint32]uint64, 4)
	TaskData      = make(map[*ruraq.Task]uint64)
	TaskDataSized = make(map[*ruraq.Task]uint64, 16)
)

var TaskDataNoMake map[*ruraq.Task]uint64

func HashDeleteOp(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	key := binary.LittleEndian.Uint32(pkt[0:4])
	if _, ok := DelMap[key]; ok {
		delete(DelMap, key)
		return ruraq.Drop
	}
	return ruraq.Pass
}

func deleteFromDelMap(k uint32) {
	delete(DelMap, k)
}

func HashDeleteTransitiveInvalidates(ctx *ruraq.XDP) ruraq.Verdict {
	v := DelMap[1]
	if v == nil {
		return ruraq.Drop
	}
	deleteFromDelMap(1)
	if *v != 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func HashDeleteKeepsUnrelatedLookup(ctx *ruraq.XDP) ruraq.Verdict {
	v := DelMap[1]
	if v == nil {
		return ruraq.Drop
	}
	delete(OtherDelMap, 1)
	if *v != 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func AggregateMapOp(ctx *ruraq.XDP) ruraq.Verdict {
	k := PaddedKey{Tag: 7, Flags: true, Port: 443, Addr: [4]byte{10, 0, 0, 1}}
	v := PaddedVal{Active: true, Count: 99}
	AggMap[k] = v
	if got, ok := AggMap[k]; ok && got.Active && got.Count == 99 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func PerCPUHashOp(ctx *ruraq.XDP) ruraq.Verdict {
	PCPUHash[1] = 7
	if v, ok := PCPUHash[1]; ok && v == 7 {
		delete(PCPUHash, 1)
		return ruraq.Pass
	}
	return ruraq.Drop
}

func PerCPUArrayOp(ctx *ruraq.XDP) ruraq.Verdict {
	PCPUArr[0] = 11
	if PCPUArr[0] == 11 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func LRUHashOp(ctx *ruraq.XDP) ruraq.Verdict {
	LRUHash[1] = 5
	if v, ok := LRUHash[1]; ok && v == 5 {
		delete(LRUHash, 1)
		return ruraq.Pass
	}
	return ruraq.Drop
}

func LRUPerCPUHashOp(ctx *ruraq.XDP) ruraq.Verdict {
	LRUPCPU[1] = 9
	if v, ok := LRUPCPU[1]; ok && v == 9 {
		delete(LRUPCPU, 1)
		return ruraq.Pass
	}
	return ruraq.Drop
}

func LPMTrieIPv4Op(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}
	addr := netip.AddrFrom4([4]byte{pkt[0], 1, 2, 3})
	for bits := addr.BitLen(); bits >= 0; bits-- {
		p, err := addr.Prefix(bits)
		if err != nil {
			break
		}
		if v, ok := Routes4[p]; ok {
			if v == 2 {
				return ruraq.Pass
			}
			return ruraq.Drop
		}
	}
	return ruraq.Drop
}

func LPMTrieIPv6Op(x *ruraq.XDP) ruraq.Verdict {
	k := netip.MustParsePrefix("2001:db8::/64")
	Routes6[k] = 2
	addr := netip.MustParseAddr("2001:db8::1")
	for bits := addr.BitLen(); bits >= 0; bits-- {
		p, err := addr.Prefix(bits)
		if err != nil {
			break
		}
		if v, ok := Routes6[p]; ok {
			delete(Routes6, k)
			if v == 2 {
				return ruraq.Pass
			}
			return ruraq.Drop
		}
	}
	return ruraq.Drop
}

func LPMTrieBadKeyOp(x *ruraq.XDP) ruraq.Verdict {
	BadRoutes[netip.MustParsePrefix("invalid")] = 1
	return ruraq.Drop
}

//ruraq:section xdp/devmap
func XDPDevMapRedirect(x *ruraq.XDP) ruraq.Verdict {
	if dev := Devs[0]; dev.Index != 0 {
		return x.Redirect(dev)
	}
	return ruraq.Pass
}

//ruraq:section xdp/devmap
func XDPDevMapHashRedirect(x *ruraq.XDP) ruraq.Verdict {
	if dev, ok := DevHashes[0]; ok {
		return x.Redirect(dev)
	}
	return ruraq.Pass
}

//ruraq:section xdp/cpumap
func XDPCPUMapRedirect(x *ruraq.XDP) ruraq.Verdict {
	return CPUs.Redirect(0, ruraq.Pass)
}

func XDPXSKMapRedirect(x *ruraq.XDP) ruraq.Verdict {
	return XSKs.Redirect(0, ruraq.Pass)
}

func XDPDevMapBadFallback(x *ruraq.XDP) ruraq.Verdict {
	if dev := Devs[0]; dev.Index != 0 {
		return x.Redirect(dev)
	}
	return ruraq.Redirect
}

func DevMapWrongContext(tp *ruraq.Tracepoint) {
	HelperOutputs[0] = uint64(CPUs.Redirect(0, ruraq.Pass))
}

func QueueOps(x *ruraq.XDP) ruraq.Verdict {
	select {
	case WorkQueue <- 42:
	default:
		return ruraq.Drop
	}
	var popped uint32
	var didPop bool
	select {
	case popped = <-WorkQueue:
		didPop = true
	default:
		return ruraq.Drop
	}
	if didPop && popped == 42 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func StackOps(x *ruraq.XDP) ruraq.Verdict {
	WorkStack = append(WorkStack, 10)
	WorkStack = append(WorkStack, 20)
	var top uint32
	if len(WorkStack) > 0 {
		top = WorkStack[len(WorkStack)-1]
	} else {
		return ruraq.Drop
	}
	if top != 20 {
		return ruraq.Drop
	}
	var popped uint32
	if len(WorkStack) > 0 {
		popped = WorkStack[len(WorkStack)-1]
		WorkStack = WorkStack[:len(WorkStack)-1]
	} else {
		return ruraq.Drop
	}
	if popped != 20 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func BloomFilterOps(x *ruraq.XDP) ruraq.Verdict {
	SeenBloom[1234] = struct{}{}
	if _, ok := SeenBloom[1234]; ok {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func PerfEventOutputOp(tp *ruraq.Tracepoint) {
	ev := TraceEvent{PID: uint32(os.Getpid()), Kind: 2, Value: 77}
	select {
	case PerfOut <- ev:
	default:
	}
}

func StackTraceCaptureOp(tp *ruraq.Tracepoint) {
	var pcs [8]uintptr
	n := runtime.Callers(0, pcs[:])
	HelperOutputs[0] = uint64(n)
}

func RingSend(ctx *ruraq.XDP) ruraq.Verdict {
	select {
	case Events <- TraceEvent{PID: 1, Kind: 9, Value: 42}:
		return ruraq.Pass
	default:
		return ruraq.Drop
	}
}

func RingSendZero(ctx *ruraq.XDP) ruraq.Verdict {
	select {
	case Events <- TraceEvent{}:
	default:
	}
	return ruraq.Pass
}

func RingBlocking(ctx *ruraq.XDP) ruraq.Verdict {
	Events <- TraceEvent{}
	return ruraq.Pass
}
func RingCross(ctx *ruraq.XDP) ruraq.Verdict {
	select {
	case Events <- TraceEvent{}:
	case OtherEvents <- TraceEvent{}:
	default:
	}
	return ruraq.Pass
}

func QueueBlockingSend(ctx *ruraq.XDP) ruraq.Verdict {
	WorkQueue <- 7
	return ruraq.Pass
}

func QueueBlockingReceive(ctx *ruraq.XDP) ruraq.Verdict {
	if <-WorkQueue == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func SockMapRedirectSKBOp(s *ruraq.SKSKB) ruraq.Verdict {
	if c := SockArr[0]; c != nil {
		return s.Redirect(c, true)
	}
	return ruraq.Drop
}

func SockHashRedirectMsgOp(m *ruraq.SocketMessage) ruraq.Verdict {
	if c, ok := SockTbl[1]; ok {
		return m.Redirect(c, false)
	}
	return ruraq.Drop
}

func ArrayOfHashMapsOp(ctx *ruraq.XDP) ruraq.Verdict {
	inner := NestedArr[0]
	if inner == nil {
		return ruraq.Drop
	}
	inner[1] = 54
	inner[1]++
	if v, ok := inner[1]; ok && v == 55 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func HashOfHashMapsOp(ctx *ruraq.XDP) ruraq.Verdict {
	inner, ok := NestedHash[1]
	if !ok {
		return ruraq.Drop
	}
	if _, exists := inner[2]; exists {
		delete(inner, 2)
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ArrayOfHashMapsUnchecked(ctx *ruraq.XDP) ruraq.Verdict {
	inner := NestedArr[0]
	if _, ok := inner[1]; ok {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func NestedHashUpdateRejected(ctx *ruraq.XDP) ruraq.Verdict {
	NestedHash[1] = Counts
	return ruraq.Pass
}

func NestedHashDeleteRejected(ctx *ruraq.XDP) ruraq.Verdict {
	delete(NestedHash, 1)
	return ruraq.Pass
}

func nestedHashHandle() map[uint32]uint64 {
	inner, _ := NestedHash[1]
	return inner
}

func NestedHashHandleEscapeRejected(ctx *ruraq.XDP) ruraq.Verdict {
	if nestedHashHandle() == nil {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func TaskStorageOp(_ *ruraq.Tracepoint, task *ruraq.Task) {
	if task == nil {
		return
	}
	if _, ok := TaskData[task]; !ok {
		TaskData[task] = 123
	}
	if v, ok := TaskData[task]; ok && v == 123 {
		delete(TaskData, task)
	}
}

func TaskStorageUntrusted(ctx *ruraq.Tracepoint) {
	var fake *ruraq.Task
	HelperOutputs[0] = TaskData[fake]
}

func TaskStorageCapacityRejected(_ *ruraq.Tracepoint, task *ruraq.Task) {
	if task != nil {
		TaskDataSized[task] = 1
	}
}

func TaskStorageMissingMakeRejected(_ *ruraq.Tracepoint, task *ruraq.Task) {
	if task != nil {
		TaskDataNoMake[task] = 1
	}
}

type SpinStats struct {
	mu      sync.Mutex
	Packets uint64
	Bytes   uint64
}

type TwoLocks struct {
	first  sync.Mutex
	second sync.Mutex
	Count  uint64
}

var (
	SpinHash  = make(map[uint32]*SpinStats, 16)
	SpinArray [8]SpinStats
	SpinTask  = make(map[*ruraq.Task]*SpinStats)
	//ruraq:map percpu
	SpinPerCPU = make(map[uint32]SpinStats, 16)
	//ruraq:map lru
	SpinLRU                         = make(map[uint32]*SpinStats, 16)
	SpinByValue                     = make(map[uint32]SpinStats, 16)
	SpinTwoFields                   = make(map[uint32]*TwoLocks, 16)
	SpinRingBuffer chan<- SpinStats = make(chan SpinStats, 8)
	SpinQueue                       = make(chan SpinStats, 8)
	SpinStack                       = make([]SpinStats, 0, 8)
	SpinTrie                        = make(map[netip.Prefix]SpinStats, 8)
)

var EscapedSpin *SpinStats

func SpinLockHash(xdp *ruraq.XDP) ruraq.Verdict {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.Drop
	}
	stats.mu.Lock()
	stats.Packets++
	stats.mu.Unlock()
	return ruraq.Pass
}

func SpinLockTracepoint(tp *ruraq.Tracepoint) {
	stats, ok := SpinHash[1]
	if !ok {
		return
	}
	stats.mu.Lock()
	stats.Packets++
	stats.mu.Unlock()
}

func SpinLockKprobe(_ *ruraq.Probe) {
	stats, ok := SpinHash[1]
	if !ok {
		return
	}
	stats.mu.Lock()
	stats.Packets++
	stats.mu.Unlock()
}

func SpinLockPerfEvent(_ *ruraq.PerfEvent) {
	stats, ok := SpinHash[1]
	if !ok {
		return
	}
	stats.mu.Lock()
	stats.Packets++
	stats.mu.Unlock()
}

func SpinLockHashDefer(xdp *ruraq.XDP) ruraq.Verdict {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.Drop
	}
	stats.mu.Lock()
	defer stats.mu.Unlock()
	stats.Bytes++
	if stats.Bytes > 8 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func SpinLockArray(xdp *ruraq.XDP) ruraq.Verdict {
	stats := &SpinArray[0]
	stats.mu.Lock()
	stats.Packets++
	stats.mu.Unlock()
	return ruraq.Pass
}

func SpinLockSleepable(_ *ruraq.Syscall) error {
	stats := &SpinArray[0]
	stats.mu.Lock()
	stats.Packets++
	stats.mu.Unlock()
	return nil
}

func SpinLockCallsHelper(xdp *ruraq.XDP) ruraq.Verdict {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.Drop
	}
	stats.mu.Lock()
	stats.Packets += uint64(ruraq.CurrentCPU())
	stats.mu.Unlock()
	return ruraq.Pass
}

func SpinLockNested(xdp *ruraq.XDP) ruraq.Verdict {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.Drop
	}
	stats.mu.Lock()
	stats.mu.Lock()
	stats.mu.Unlock()
	stats.mu.Unlock()
	return ruraq.Pass
}

func SpinLockMissingUnlock(xdp *ruraq.XDP) ruraq.Verdict {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.Drop
	}
	stats.mu.Lock()
	stats.Packets++
	return ruraq.Pass
}

func SpinLockTaskStorage(_ *ruraq.Tracepoint, task *ruraq.Task) {
	stats, ok := SpinTask[task]
	if !ok {
		return
	}
	stats.mu.Lock()
	stats.Packets++
	stats.mu.Unlock()
}

func SpinLockBadByValue(xdp *ruraq.XDP) ruraq.Verdict {
	if SpinByValue[1].Packets == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func SpinLockBadPerCPU(xdp *ruraq.XDP) ruraq.Verdict {
	if SpinPerCPU[1].Packets == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func SpinLockBadTwoFields(xdp *ruraq.XDP) ruraq.Verdict {
	_, ok := SpinTwoFields[1]
	if !ok {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func SpinLockBadLRU(xdp *ruraq.XDP) ruraq.Verdict {
	if _, ok := SpinLRU[1]; !ok {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func SpinLockBadRingBuffer(xdp *ruraq.XDP) ruraq.Verdict {
	select {
	case SpinRingBuffer <- SpinStats{}:
	default:
	}
	return ruraq.Pass
}

func SpinLockBadQueue(xdp *ruraq.XDP) ruraq.Verdict {
	select {
	case SpinQueue <- SpinStats{}:
	default:
	}
	return ruraq.Pass
}

func SpinLockBadStack(xdp *ruraq.XDP) ruraq.Verdict {
	SpinStack = append(SpinStack, SpinStats{})
	return ruraq.Pass
}

func SpinLockBadLPMTrie(xdp *ruraq.XDP) ruraq.Verdict {
	SpinTrie[netip.MustParsePrefix("10.0.0.0/8")] = SpinStats{}
	return ruraq.Pass
}

func SpinLockMapPointerEscape(xdp *ruraq.XDP) ruraq.Verdict {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.Drop
	}
	EscapedSpin = stats
	return ruraq.Pass
}

func SpinLockArrayPointerEscape(xdp *ruraq.XDP) ruraq.Verdict {
	EscapedSpin = &SpinArray[0]
	return ruraq.Pass
}

func spinHashValuePointer() *SpinStats {
	stats, ok := SpinHash[1]
	if !ok {
		return nil
	}
	return stats
}

func SpinLockHashPointerReturn(xdp *ruraq.XDP) ruraq.Verdict {
	if spinHashValuePointer() == nil {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func spinArrayValuePointer() *SpinStats {
	return &SpinArray[0]
}

func SpinLockArrayPointerReturn(xdp *ruraq.XDP) ruraq.Verdict {
	if spinArrayValuePointer() == nil {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func PacketViewsGuarded(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 14 {
		return ruraq.Drop
	}
	pkt[0] = pkt[1]
	if binary.BigEndian.Uint16(pkt[12:14]) == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func PacketViewsIndex(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if pkt[0] == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func PacketViewsAppend(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(append(pkt, 1)) == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func PacketViewsEscape(p *ruraq.XDP) ruraq.Verdict {
	if len(retainPacketView(p.Bytes())) == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func retainPacketView(packet []byte) []byte { return packet }

func PacketViewsStale(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}
	sub := pkt[:1]
	if err := p.AdjustTail(1); err != nil {
		return ruraq.Drop
	}
	if sub[0] == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func PacketViewsStaleBranch(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) > 4 {
		if err := p.AdjustHead(1); err != nil {
			return ruraq.Drop
		}
	}
	if len(pkt) == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func XDPFragsReaderAt(p *ruraq.XDP) ruraq.Verdict {
	var header [4]byte
	n, err := p.ReadAt(header[:], 18)
	if err != nil || n != len(header) || header[0] != 1 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func ReadOnlySocketFilter(p *ruraq.SocketFilter) int {
	pkt := p.Bytes()
	if len(pkt) > 0 {
		pkt[0] = 1
	}
	return 0
}

func ReadOnlyCgroupSKBIngress(p *ruraq.CgroupSKB) bool {
	pkt := p.Bytes()
	if len(pkt) > 0 {
		pkt[0] = 1
	}
	return false
}

func ReadOnlyFlowDissector(p *ruraq.FlowDissector) bool {
	pkt := p.Bytes()
	if len(pkt) > 0 {
		pkt[0] = 1
	}
	return false
}

var (
	nativeSeen   = make(map[uint16]uint64, 64)
	nativeCounts [4]uint64
	//ruraq:map percpu
	nativeLocal = make(map[uint16]uint64, 8)
)

func NativeMapCount(_ *ruraq.Tracepoint) {
	nativeSeen[2]++
	value, ok := nativeSeen[2]
	if ok {
		nativeSeen[1] = value
		delete(nativeSeen, 2)
	}
}

func NativeMapArray(_ *ruraq.Tracepoint) {
	nativeCounts[0]++
	nativeCounts[1] = nativeCounts[0] + uint64(len(nativeCounts))
}

func NativeMapPerCPU(_ *ruraq.Tracepoint) {
	nativeLocal[3]--
}

func nativeMapIncrement(values map[uint16]uint64) {
	values[2] += 4
}

func NativeMapShared(_ *ruraq.Tracepoint) {
	nativeMapIncrement(nativeSeen)
}

type NativeRingEvent struct {
	Tag   uint16
	Count uint64
}

var nativeDrops chan<- NativeRingEvent = make(chan NativeRingEvent, 64)

func NativeRingEmit(_ *ruraq.Tracepoint) {
	select {
	case nativeDrops <- NativeRingEvent{Tag: 2, Count: 3}:
	default:
	}
}

func nativeRingSend(events chan<- NativeRingEvent) bool {
	select {
	case events <- NativeRingEvent{Tag: 2, Count: 3}:
		return true
	default:
		return false
	}
}

func NativeRingShared(_ *ruraq.Tracepoint) {
	nativeRingSend(nativeDrops)
}

type NativePacketDropEvent struct {
	Protocol uint16
}

var (
	packetSeen                               = make(map[uint16]uint64, 64)
	packetDrops chan<- NativePacketDropEvent = make(chan NativePacketDropEvent, 64)
)

func nativeInspectPacket(packet []byte, seen map[uint16]uint64, drops chan<- NativePacketDropEvent) bool {
	if len(packet) < 14 {
		return false
	}
	protocol := binary.BigEndian.Uint16(packet[12:14])
	seen[protocol]++
	if protocol == 0x0800 {
		return true
	}
	select {
	case drops <- NativePacketDropEvent{Protocol: protocol}:
	default:
	}
	return false
}

func NativeInspectPacketEntry(packet *ruraq.XDP) ruraq.Verdict {
	if nativeInspectPacket(packet.Bytes(), packetSeen, packetDrops) {
		return ruraq.Pass
	}
	return ruraq.Drop
}

var (
	nativeResourceA       = make(map[uint32]uint32, 4)
	nativeResourceB       = make(map[uint32]uint32, 8)
	nativeResourceArray   [4]uint32
	nativeResourceRing    chan<- uint32 = make(chan uint32, 4)
	nativeResourceEntries               = 4
	nativeResourceDynamic               = make(map[uint32]uint32, nativeResourceEntries)
	nativeResourceZero                  = make(map[uint32]uint32, 0)
	nativeResourceMissing               = make(map[uint32]uint32)
	nativeResourceBadRing chan<- uint32 = make(chan uint32, 0)
)

func NativeMapRejectDynamic(_ *ruraq.Tracepoint) {
	nativeResourceDynamic[1]++
}

func NativeMapRejectZero(_ *ruraq.Tracepoint) {
	nativeResourceZero[1]++
}

func NativeMapRejectMissing(_ *ruraq.Tracepoint) {
	nativeResourceMissing[1]++
}

func NativeMapRejectInvalidRing(_ *ruraq.Tracepoint) {
	select {
	case nativeResourceBadRing <- 1:
	default:
	}
}

func NativeMapRejectReassign(_ *ruraq.Tracepoint) {
	nativeResourceA = nativeResourceB
}

func NativeMapRejectLength(_ *ruraq.Tracepoint) {
	HelperOutputs[0] = uint64(len(nativeResourceA))
}

func NativeMapRejectRange(_ *ruraq.Tracepoint) {
	for key := range nativeResourceA {
		delete(nativeResourceA, key)
	}
}

func NativeMapRejectDistinctPhi(_ *ruraq.Tracepoint) {
	values := nativeResourceA
	if ruraq.CurrentCPU() > 0 {
		values = nativeResourceB
	}
	values[0]++
}

func NativeMapRejectMixedPhi(_ *ruraq.Tracepoint) {
	var values map[uint32]uint32 = nativeResourceA
	if ruraq.CurrentCPU() > 0 {
		values = make(map[uint32]uint32)
	}
	values[0]++
}

type NativeFlow struct {
	Packets uint64
}

var (
	nativeFlows      = make(map[uint32]*NativeFlow, 16)
	nativeOtherFlows = make(map[uint32]*NativeFlow, 16)
	nativeStackBad   = make([]uint32, 0, 8)
	nativeRoutesBad  = make(map[netip.Prefix]uint32, 16)
)

//ruraq:map bloom
var nativeBloomBad = make(map[uint32]struct{}, 32)

func NativePointerMapInPlace(_ *ruraq.XDP) ruraq.Verdict {
	if f := nativeFlows[1]; f != nil {
		f.Packets++
		return ruraq.Pass
	}
	nativeFlows[1] = &NativeFlow{Packets: 1}
	return ruraq.Pass
}

func NativePointerMapNilStoreRejected(_ *ruraq.XDP) ruraq.Verdict {
	nativeFlows[1] = nil
	return ruraq.Pass
}

func NativePointerMapCrossMapStoreRejected(_ *ruraq.XDP) ruraq.Verdict {
	if f := nativeOtherFlows[1]; f != nil {
		nativeFlows[1] = f
	}
	return ruraq.Pass
}

func StackBadIndex(_ *ruraq.XDP) ruraq.Verdict {
	if nativeStackBad[0] == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func LPMDirectLookupRejected(_ *ruraq.XDP) ruraq.Verdict {
	if _, ok := nativeRoutesBad[netip.MustParsePrefix("10.0.0.0/8")]; !ok {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func BloomDeleteRejected(_ *ruraq.XDP) ruraq.Verdict {
	delete(nativeBloomBad, 1)
	return ruraq.Pass
}

func CallersNonZeroSkipRejected(_ *ruraq.Tracepoint) {
	var pcs [4]uintptr
	HelperOutputs[0] = uint64(runtime.Callers(1, pcs[:]))
}

var UserCommands = make(<-chan uint32, 1024)

func DrainUserCommands(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}
	var sum uint32
	for cmd := range UserCommands {
		if cmd == 0 {
			break
		}
		sum += cmd
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.Pass
}

var (
	ParityArray [8]uint64
	ParityHash  = make(map[uint32]uint64, 16)
)

func SimulatedBPFMapsParity(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.Drop
	}
	key := binary.LittleEndian.Uint32(pkt[0:4])
	idx := binary.LittleEndian.Uint32(pkt[4:8]) & 7
	delta := binary.LittleEndian.Uint64(pkt[8:16])

	prev, ok := ParityHash[key]
	next := prev + delta
	ParityHash[key] = next
	arrVal := prev ^ delta ^ uint64(idx)
	ParityArray[idx] = arrVal

	var found uint32
	if ok {
		found = 1
	}
	binary.LittleEndian.PutUint64(pkt[0:8], prev)
	binary.LittleEndian.PutUint64(pkt[8:16], next)
	binary.LittleEndian.PutUint64(pkt[16:24], ParityArray[idx])
	binary.LittleEndian.PutUint32(pkt[24:28], found)
	return ruraq.Pass
}

var elemCountHash = make(map[uint32]uint64, 16)

func HashMapElemCount(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	elemCountHash[1] = 7
	n := uint64(len(elemCountHash))
	binary.LittleEndian.PutUint64(pkt[0:8], n)
	return ruraq.Pass
}

func CurrentCgroupIDRead(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint64(pkt[0:8], ruraq.CurrentCgroupID())
	return ruraq.Pass
}

//ruraq:map exclusive
var exclusiveHash = make(map[uint32]uint64, 16)

func MapExclusiveFlag(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	key := binary.LittleEndian.Uint32(pkt[0:4])
	val := binary.LittleEndian.Uint64(pkt[4:12])
	exclusiveHash[key] = val
	binary.LittleEndian.PutUint64(pkt[4:12], exclusiveHash[key])
	return ruraq.Pass
}

//ruraq:map overwrite
var overwriteRing = make(chan uint64, 4096)

func MapOverwriteFlag(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	select {
	case overwriteRing <- binary.LittleEndian.Uint64(pkt[0:8]):
	default:
	}
	return ruraq.Pass
}

//ruraq:map rhash
var resizableHash = make(map[uint32]uint64, 16)

func MapResizableHash(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	key := binary.LittleEndian.Uint32(pkt[0:4])
	val := binary.LittleEndian.Uint64(pkt[4:12])
	resizableHash[key] = val
	binary.LittleEndian.PutUint64(pkt[4:12], resizableHash[key])
	return ruraq.Pass
}

var cgrpCounts = make(map[*ruraq.Cgroup]uint64)

//ruraq:section tp_btf/cgroup_mkdir
func MapCgroupStorage(cg *ruraq.Cgroup) {
	if cg == nil {
		return
	}
	cgrpCounts[cg]++
}

type PercpuKptrCell struct {
	Count uint64
	Tag   uint64
}

//ruraq:map percpu
var percpuKptrs = make(map[uint32]PercpuKptrCell, 8)

func PerCPUKptrMap(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	key := binary.LittleEndian.Uint32(pkt[0:4])
	tag := binary.LittleEndian.Uint64(pkt[4:12])
	cell := percpuKptrs[key]
	cell.Count++
	cell.Tag = tag
	percpuKptrs[key] = cell
	binary.LittleEndian.PutUint64(pkt[4:12], cell.Count+cell.Tag)
	return ruraq.Pass
}

// RingPayload has the same layout as a 48-byte telemetry record.
type RingPayload struct {
	Seq, TS, Cgroup uint64
	PID, UID        uint32
	Comm            [16]byte
}

var RingPayloads chan<- RingPayload = make(chan RingPayload, 73)
var RingSendState [2]uint64

func RingPayloadSend(ctx *ruraq.XDP) ruraq.Verdict {
	RingSendState[0]++
	comm := [16]byte{'t', 'a', 's', 'k'}
	ev := RingPayload{Seq: RingSendState[0], Cgroup: 3, PID: 4, UID: 5, Comm: comm}
	alias := &comm
	alias[0] = 'x'
	select {
	case RingPayloads <- ev:
		RingSendState[1] = uint64(comm[0])
		return ruraq.Pass
	default:
		return ruraq.Drop
	}
}

func RingPayloadReused(ctx *ruraq.XDP) ruraq.Verdict {
	ev := RingPayload{Seq: RingSendState[0], Cgroup: 3, PID: 4, UID: 5, Comm: [16]byte{'t', 'a', 's', 'k'}}
	alias := &ev
	alias.PID = 4
	select {
	case RingPayloads <- ev:
	default:
	}
	RingSendState[0] = ev.Seq
	return ruraq.Pass
}

type RingWord struct {
	Tag   uint8
	Value uint32
}

var RingWords chan<- [2]RingWord = make(chan [2]RingWord, 1)

func RingWordsSend(ctx *ruraq.XDP) ruraq.Verdict {
	select {
	case RingWords <- [2]RingWord{{Tag: 1, Value: 2}, {Tag: 3, Value: 4}}:
	default:
	}
	return ruraq.Pass
}

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"net/netip"
	"sync"

	"ruraq.dev"
)

var (
	Results               = make(ruraq.Array[uint32], 8)
	Counts                = make(ruraq.HashMap[uint32, uint64], 128)
	Unchecked             = make(ruraq.HashMap[uint32, uint64], 16)
	dynamicEntries uint32 = 8
	Dynamic               = make(ruraq.Array[uint32], dynamicEntries)
	StringKeys            = make(ruraq.HashMap[string, uint32], 8)
)

func updateResult(index, processID uint32) bool {
	return Results.Update(index, processID)
}

func ArrayUpdate(ctx *ruraq.Tracepoint) {
	if updateResult(1, ctx.PID()) {
		return
	}
}

func ArrayUpdateXDP(ctx *ruraq.XDP) ruraq.XDPAction {
	if Results.Update(2, 42) {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func HashLookup(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := Counts.Lookup(binary.LittleEndian.Uint32(pkt[4:8]))
	var packetResult uint32
	if value == nil {
		packetResult = 0
	} else {
		packetResult = uint32(*value)
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func UncheckedLookup(ctx *ruraq.Tracepoint) {
	_ = int32(*Unchecked.Lookup(ctx.PID()))
}

func DynamicMapLookup(ctx *ruraq.Tracepoint) {
	value := Dynamic.Lookup(0)
	if value == nil {
		return
	}
	_ = int32(*value)
}

func StringKeyLookup(ctx *ruraq.Tracepoint) {
	value := StringKeys.Lookup("")
	if value == nil {
		return
	}
	_ = int32(*value)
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
	Events          = make(ruraq.RingBuffer[TraceEvent], 32768)
	InvalidEvents   = make(ruraq.RingBuffer[PointerEvent], 32768)
	InvalidRingSize = make(ruraq.RingBuffer[uint32], 0)
)

func EmitEvent(ctx *ruraq.Tracepoint) {
	event := TraceEvent{PID: ctx.PID(), Kind: 1, Value: 42}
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
	DelMap        = make(ruraq.HashMap[uint32, uint64], 16)
	OtherDelMap   = make(ruraq.HashMap[uint32, uint64], 16)
	AggMap        = make(ruraq.HashMap[PaddedKey, PaddedVal], 16)
	PCPUHash      = make(ruraq.PerCPUHashMap[uint32, uint64], 16)
	PCPUArr       = make(ruraq.PerCPUArray[uint64], 8)
	LRUHash       = make(ruraq.LRUHashMap[uint32, uint64], 4)
	LRUPCPU       = make(ruraq.LRUPerCPUHashMap[uint32, uint64], 4)
	Routes4       = ruraq.LPMTrie[uint32]{MaxEntries: 16}
	Routes6       = ruraq.LPMTrie[uint32]{MaxEntries: 16}
	BadRoutes     = ruraq.LPMTrie[uint32]{MaxEntries: 16}
	Devs          = ruraq.DevMap{MaxEntries: 8}
	DevHashes     = ruraq.DevMapHash{MaxEntries: 8}
	CPUs          = ruraq.CPUMap{MaxEntries: 8}
	XSKs          = ruraq.XSKMap{MaxEntries: 8}
	WorkQueue     = make(ruraq.Queue[uint32], 4)
	WorkStack     = ruraq.Stack[uint32]{MaxEntries: 4}
	SeenBloom     = ruraq.BloomFilter[uint32]{MaxEntries: 32}
	PerfOut       = ruraq.PerfEventArray[TraceEvent]{MaxEntries: 16}
	Stacks        = ruraq.StackTrace{MaxEntries: 16, Depth: 8}
	OtherEvents   = make(ruraq.RingBuffer[TraceEvent], 32768)
	SockArr       = ruraq.SockMap{MaxEntries: 8}
	SockTbl       = ruraq.SockHash[uint32]{MaxEntries: 8}
	NestedArr     = make(ruraq.ArrayOfHashMaps[uint32, uint64], 4)
	NestedHash    = make(ruraq.HashOfHashMaps[uint32, uint32, uint64], 4)
	TaskData      = make(ruraq.TaskStorage[uint64])
	TaskDataSized = make(ruraq.TaskStorage[uint64], 16)
)

var TaskDataNoMake ruraq.TaskStorage[uint64]

func HashDeleteOp(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	key := binary.LittleEndian.Uint32(pkt[0:4])
	if DelMap.Delete(key) {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

func deleteFromDelMap(k uint32) bool {
	return DelMap.Delete(k)
}

func HashDeleteTransitiveInvalidates(ctx *ruraq.XDP) ruraq.XDPAction {
	v := DelMap.Lookup(1)
	if v == nil {
		return ruraq.XDPDrop
	}
	deleteFromDelMap(1)
	if *v != 0 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func HashDeleteKeepsUnrelatedLookup(ctx *ruraq.XDP) ruraq.XDPAction {
	v := DelMap.Lookup(1)
	if v == nil {
		return ruraq.XDPDrop
	}
	OtherDelMap.Delete(1)
	if *v != 0 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func AggregateMapOp(ctx *ruraq.XDP) ruraq.XDPAction {
	k := PaddedKey{Tag: 7, Flags: true, Port: 443, Addr: [4]byte{10, 0, 0, 1}}
	v := PaddedVal{Active: true, Count: 99}
	AggMap.Update(k, v)
	if got := AggMap.Lookup(k); got != nil && got.Active && got.Count == 99 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func PerCPUHashOp(ctx *ruraq.XDP) ruraq.XDPAction {
	PCPUHash.Update(1, 7)
	if v := PCPUHash.Lookup(1); v != nil && *v == 7 {
		if PCPUHash.Delete(1) {
			return ruraq.XDPPass
		}
	}
	return ruraq.XDPDrop
}

func PerCPUArrayOp(ctx *ruraq.XDP) ruraq.XDPAction {
	PCPUArr.Update(0, 11)
	if v := PCPUArr.Lookup(0); v != nil && *v == 11 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func LRUHashOp(ctx *ruraq.XDP) ruraq.XDPAction {
	LRUHash.Update(1, 5)
	if v := LRUHash.Lookup(1); v != nil && *v == 5 {
		LRUHash.Delete(1)
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func LRUPerCPUHashOp(ctx *ruraq.XDP) ruraq.XDPAction {
	LRUPCPU.Update(1, 9)
	if v := LRUPCPU.Lookup(1); v != nil && *v == 9 {
		LRUPCPU.Delete(1)
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func LPMTrieIPv4Op(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}
	k := netip.PrefixFrom(netip.MustParseAddr("10.1.2.3"), int(pkt[0]))
	if v, ok := Routes4.Lookup(k); ok {
		return ruraq.XDPAction(v)
	}
	return ruraq.XDPDrop
}

func LPMTrieIPv6Op(ctx *ruraq.XDP) ruraq.XDPAction {
	k := netip.MustParsePrefix("2001:db8::/64")
	if Routes6.Update(k, uint32(ruraq.XDPPass)) != nil {
		return ruraq.XDPDrop
	}
	if v, ok := Routes6.Match(netip.MustParseAddr("2001:db8::1")); ok {
		if Routes6.Delete(k) != nil {
			return ruraq.XDPDrop
		}
		return ruraq.XDPAction(v)
	}
	return ruraq.XDPDrop
}

func LPMTrieBadKeyOp(ctx *ruraq.XDP) ruraq.XDPAction {
	if _, ok := BadRoutes.Lookup(netip.MustParsePrefix("invalid")); ok {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

//ruraq:section xdp/devmap
func XDPDevMapRedirect(ctx *ruraq.XDP) ruraq.XDPAction {
	return Devs.Redirect(0, ruraq.XDPPass)
}

//ruraq:section xdp/devmap
func XDPDevMapHashRedirect(ctx *ruraq.XDP) ruraq.XDPAction {
	return DevHashes.Redirect(0, ruraq.XDPPass)
}

//ruraq:section xdp/cpumap
func XDPCPUMapRedirect(ctx *ruraq.XDP) ruraq.XDPAction {
	return CPUs.Redirect(0, ruraq.XDPPass)
}

func XDPXSKMapRedirect(ctx *ruraq.XDP) ruraq.XDPAction {
	return XSKs.Redirect(0, ruraq.XDPPass)
}

func XDPDevMapBadFallback(ctx *ruraq.XDP) ruraq.XDPAction {
	return Devs.Redirect(0, ruraq.XDPRedirect)
}

func DevMapWrongContext(ctx *ruraq.Tracepoint) {
	_ = Devs.Redirect(0, ruraq.XDPPass)
}

func QueueOps(ctx *ruraq.XDP) ruraq.XDPAction {
	select {
	case WorkQueue <- 42:
	default:
		return ruraq.XDPDrop
	}
	peeked, ok := WorkQueue.Peek()
	if !ok {
		return ruraq.XDPDrop
	}
	var popped uint32
	var didPop bool
	select {
	case popped = <-WorkQueue:
		didPop = true
	default:
		return ruraq.XDPDrop
	}
	if didPop && peeked == 42 && popped == 42 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func StackOps(ctx *ruraq.XDP) ruraq.XDPAction {
	if err := WorkStack.Push(10); err != nil {
		return ruraq.XDPDrop
	}
	if err := WorkStack.Push(20); err != nil {
		return ruraq.XDPDrop
	}
	top, ok := WorkStack.Peek()
	if !ok || top != 20 {
		return ruraq.XDPDrop
	}
	popped, ok := WorkStack.Pop()
	if !ok || popped != 20 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

func BloomFilterOps(ctx *ruraq.XDP) ruraq.XDPAction {
	if err := SeenBloom.Insert(1234); err != nil {
		return ruraq.XDPDrop
	}
	if SeenBloom.Contains(1234) {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func PerfEventOutputOp(ctx *ruraq.Tracepoint) {
	ev := TraceEvent{PID: ctx.PID(), Kind: 2, Value: 77}
	if err := PerfOut.Output(ctx, ev); err != nil {
		return
	}
}

func StackTraceCaptureOp(ctx *ruraq.Tracepoint) {
	id, err := Stacks.Capture(ctx)
	if err != nil {
		return
	}
	_ = int32(id)
}

func RingSend(ctx *ruraq.XDP) ruraq.XDPAction {
	select {
	case Events <- TraceEvent{PID: 1, Kind: 9, Value: 42}:
		return ruraq.XDPPass
	default:
		return ruraq.XDPDrop
	}
}

func RingSendZero(ctx *ruraq.XDP) ruraq.XDPAction {
	select {
	case Events <- TraceEvent{}:
	default:
	}
	return ruraq.XDPPass
}

func RingBlocking(ctx *ruraq.XDP) ruraq.XDPAction {
	Events <- TraceEvent{}
	return ruraq.XDPPass
}
func RingReceive(ctx *ruraq.XDP) ruraq.XDPAction {
	_ = <-Events
	return ruraq.XDPPass
}
func RingCross(ctx *ruraq.XDP) ruraq.XDPAction {
	select {
	case Events <- TraceEvent{}:
	case OtherEvents <- TraceEvent{}:
	default:
	}
	return ruraq.XDPPass
}
func RingSelectReceive(ctx *ruraq.XDP) ruraq.XDPAction {
	select {
	case <-Events:
	default:
	}
	return ruraq.XDPPass
}

func QueueBlockingSend(ctx *ruraq.XDP) ruraq.XDPAction {
	WorkQueue <- 7
	return ruraq.XDPPass
}

func QueueBlockingReceive(ctx *ruraq.XDP) ruraq.XDPAction {
	_ = <-WorkQueue
	return ruraq.XDPPass
}

func SockMapRedirectSKBOp(ctx *ruraq.SKSKB) ruraq.SKAction {
	return SockArr.RedirectSKB(ctx, 0, true)
}

func SockHashRedirectMsgOp(ctx *ruraq.SocketMessage) ruraq.SKAction {
	return SockTbl.RedirectMsg(ctx, 1, false)
}

func ArrayOfHashMapsOp(ctx *ruraq.XDP) ruraq.XDPAction {
	inner := NestedArr[0]
	if inner == nil {
		return ruraq.XDPDrop
	}
	inner[1] = 54
	inner[1]++
	if v, ok := inner[1]; ok && v == 55 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func HashOfHashMapsOp(ctx *ruraq.XDP) ruraq.XDPAction {
	inner, ok := NestedHash[1]
	if !ok {
		return ruraq.XDPDrop
	}
	if _, exists := inner[2]; exists {
		delete(inner, 2)
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func ArrayOfHashMapsUnchecked(ctx *ruraq.XDP) ruraq.XDPAction {
	inner := NestedArr[0]
	if _, ok := inner[1]; ok {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func NestedHashUpdateRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	NestedHash[1] = Counts
	return ruraq.XDPPass
}

func NestedHashDeleteRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	delete(NestedHash, 1)
	return ruraq.XDPPass
}

func nestedHashHandle() ruraq.HashMap[uint32, uint64] {
	inner, _ := NestedHash[1]
	return inner
}

func NestedHashHandleEscapeRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	_ = nestedHashHandle()
	return ruraq.XDPPass
}

func TaskStorageOp(ctx *ruraq.Tracepoint) {
	task := ctx.Task()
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
	_ = TaskData[fake]
}

func TaskStorageCapacityRejected(ctx *ruraq.Tracepoint) {
	task := ctx.Task()
	if task != nil {
		TaskDataSized[task] = 1
	}
}

func TaskStorageMissingMakeRejected(ctx *ruraq.Tracepoint) {
	task := ctx.Task()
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
	SpinHash       = make(ruraq.HashMap[uint32, *SpinStats], 16)
	SpinArray      = make(ruraq.Array[SpinStats], 8)
	SpinTask       = make(ruraq.TaskStorage[*SpinStats])
	SpinPerCPU     = make(ruraq.PerCPUHashMap[uint32, SpinStats], 16)
	SpinLRU        = make(ruraq.LRUHashMap[uint32, *SpinStats], 16)
	SpinByValue    = make(ruraq.HashMap[uint32, SpinStats], 16)
	SpinTwoFields  = make(ruraq.HashMap[uint32, *TwoLocks], 16)
	SpinRingBuffer = make(ruraq.RingBuffer[SpinStats], 8)
	SpinQueue      = make(ruraq.Queue[SpinStats], 8)
	SpinStack      = ruraq.Stack[SpinStats]{MaxEntries: 8}
	SpinTrie       = ruraq.LPMTrie[SpinStats]{MaxEntries: 8}
)

var EscapedSpin *SpinStats

func SpinLockHash(xdp *ruraq.XDP) ruraq.XDPAction {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.XDPDrop
	}
	stats.mu.Lock()
	stats.Packets++
	stats.mu.Unlock()
	return ruraq.XDPPass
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

func SpinLockHashDefer(xdp *ruraq.XDP) ruraq.XDPAction {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.XDPDrop
	}
	stats.mu.Lock()
	defer stats.mu.Unlock()
	stats.Bytes++
	if stats.Bytes > 8 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

func SpinLockArray(xdp *ruraq.XDP) ruraq.XDPAction {
	stats := &SpinArray[0]
	stats.mu.Lock()
	stats.Packets++
	stats.mu.Unlock()
	return ruraq.XDPPass
}

func SpinLockCallsHelper(xdp *ruraq.XDP) ruraq.XDPAction {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.XDPDrop
	}
	stats.mu.Lock()
	stats.Packets += uint64(ruraq.CurrentCPU())
	stats.mu.Unlock()
	return ruraq.XDPPass
}

func SpinLockNested(xdp *ruraq.XDP) ruraq.XDPAction {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.XDPDrop
	}
	stats.mu.Lock()
	stats.mu.Lock()
	stats.mu.Unlock()
	stats.mu.Unlock()
	return ruraq.XDPPass
}

func SpinLockMissingUnlock(xdp *ruraq.XDP) ruraq.XDPAction {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.XDPDrop
	}
	stats.mu.Lock()
	stats.Packets++
	return ruraq.XDPPass
}

func SpinLockTaskStorage(ctx *ruraq.Tracepoint) {
	task := ctx.Task()
	stats, ok := SpinTask[task]
	if !ok {
		return
	}
	stats.mu.Lock()
	stats.Packets++
	stats.mu.Unlock()
}

func SpinLockBadByValue(xdp *ruraq.XDP) ruraq.XDPAction {
	_ = SpinByValue[1]
	return ruraq.XDPPass
}

func SpinLockBadPerCPU(xdp *ruraq.XDP) ruraq.XDPAction {
	_ = SpinPerCPU[1]
	return ruraq.XDPPass
}

func SpinLockBadTwoFields(xdp *ruraq.XDP) ruraq.XDPAction {
	_, ok := SpinTwoFields[1]
	if !ok {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

func SpinLockBadLRU(xdp *ruraq.XDP) ruraq.XDPAction {
	_, _ = SpinLRU[1]
	return ruraq.XDPPass
}

func SpinLockBadRingBuffer(xdp *ruraq.XDP) ruraq.XDPAction {
	select {
	case SpinRingBuffer <- SpinStats{}:
	default:
	}
	return ruraq.XDPPass
}

func SpinLockBadQueue(xdp *ruraq.XDP) ruraq.XDPAction {
	_, _ = SpinQueue.Peek()
	return ruraq.XDPPass
}

func SpinLockBadStack(xdp *ruraq.XDP) ruraq.XDPAction {
	_, _ = SpinStack.Peek()
	return ruraq.XDPPass
}

func SpinLockBadLPMTrie(xdp *ruraq.XDP) ruraq.XDPAction {
	_, _ = SpinTrie.Lookup(netip.MustParsePrefix("10.0.0.0/8"))
	return ruraq.XDPPass
}

func SpinLockMapPointerEscape(xdp *ruraq.XDP) ruraq.XDPAction {
	stats, ok := SpinHash[1]
	if !ok {
		return ruraq.XDPDrop
	}
	EscapedSpin = stats
	return ruraq.XDPPass
}

func SpinLockArrayPointerEscape(xdp *ruraq.XDP) ruraq.XDPAction {
	EscapedSpin = &SpinArray[0]
	return ruraq.XDPPass
}

func spinHashValuePointer() *SpinStats {
	stats, ok := SpinHash[1]
	if !ok {
		return nil
	}
	return stats
}

func SpinLockHashPointerReturn(xdp *ruraq.XDP) ruraq.XDPAction {
	_ = spinHashValuePointer()
	return ruraq.XDPPass
}

func spinArrayValuePointer() *SpinStats {
	return &SpinArray[0]
}

func SpinLockArrayPointerReturn(xdp *ruraq.XDP) ruraq.XDPAction {
	_ = spinArrayValuePointer()
	return ruraq.XDPPass
}

func PacketViewsGuarded(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	if len(pkt) < 14 {
		return ruraq.XDPDrop
	}
	pkt[0] = pkt[1]
	if binary.BigEndian.Uint16(pkt[12:14]) == 0 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

func PacketViewsIndex(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	_ = pkt[0]
	return ruraq.XDPPass
}

func PacketViewsAppend(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	_ = append(pkt, 1)
	return ruraq.XDPPass
}

func PacketViewsEscape(p *ruraq.XDP) ruraq.XDPAction {
	_ = retainPacketView(p.Bytes())
	return ruraq.XDPPass
}

func retainPacketView(packet []byte) []byte { return packet }

func PacketViewsStale(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}
	sub := pkt[:1]
	if err := p.AdjustTail(1); err != nil {
		return ruraq.XDPDrop
	}
	_ = sub[0]
	return ruraq.XDPPass
}

func PacketViewsStaleBranch(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	if len(pkt) > 4 {
		if err := p.AdjustHead(1); err != nil {
			return ruraq.XDPDrop
		}
	}
	_ = len(pkt)
	return ruraq.XDPPass
}

func XDPFragsReaderAt(p *ruraq.XDP) ruraq.XDPAction {
	var header [4]byte
	n, err := p.Packet().ReadAt(header[:], 18)
	if err != nil || n != len(header) || header[0] != 1 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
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

func ReadOnlyFlowDissector(p *ruraq.FlowDissector) ruraq.FlowVerdict {
	pkt := p.Bytes()
	if len(pkt) > 0 {
		pkt[0] = 1
	}
	return ruraq.FlowReject
}

func ReadOnlyNetfilter(p *ruraq.Netfilter) ruraq.NetfilterAction {
	pkt := p.Bytes()
	if len(pkt) > 0 {
		pkt[0] = 1
	}
	return ruraq.NetfilterDrop
}

var (
	nativeSeen   = make(ruraq.HashMap[uint16, uint64], 64)
	nativeCounts = make(ruraq.Array[uint64], 4)
	nativeLocal  = make(ruraq.PerCPUHashMap[uint16, uint64], 8)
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

var nativeDrops = make(ruraq.RingBuffer[NativeRingEvent], 64)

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
	packetSeen  = make(ruraq.HashMap[uint16, uint64], 64)
	packetDrops = make(ruraq.RingBuffer[NativePacketDropEvent], 64)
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

func NativeInspectPacketEntry(packet *ruraq.XDP) ruraq.XDPAction {
	if nativeInspectPacket(packet.Bytes(), packetSeen, packetDrops) {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

var (
	nativeResourceA       = make(ruraq.HashMap[uint32, uint32], 4)
	nativeResourceB       = make(ruraq.HashMap[uint32, uint32], 8)
	nativeResourceArray   = make(ruraq.Array[uint32], 4)
	nativeResourceRing    = make(ruraq.RingBuffer[uint32], 4)
	nativeResourceEntries = 4
	nativeResourceDynamic = make(ruraq.HashMap[uint32, uint32], nativeResourceEntries)
	nativeResourceZero    = make(ruraq.Array[uint32], 0)
	nativeResourceMissing = make(ruraq.HashMap[uint32, uint32])
	nativeResourceBadRing = make(ruraq.RingBuffer[uint32], 0)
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

func NativeMapRejectLocalMap(_ *ruraq.Tracepoint) {
	values := make(ruraq.HashMap[uint32, uint32], 4)
	values[1]++
}

func NativeMapRejectLocalArray(_ *ruraq.Tracepoint) {
	values := make(ruraq.Array[uint32], 4)
	values[1]++
}

func NativeMapRejectLocalRing(_ *ruraq.Tracepoint) {
	values := make(ruraq.RingBuffer[uint32], 4)
	select {
	case values <- 1:
	default:
	}
}

func NativeMapRejectReassign(_ *ruraq.Tracepoint) {
	nativeResourceA = nativeResourceB
}

func NativeMapRejectReslice(_ *ruraq.Tracepoint) {
	nativeResourceArray = nativeResourceArray[1:]
}

func NativeMapRejectLength(_ *ruraq.Tracepoint) {
	_ = len(nativeResourceA)
}

func NativeMapRejectRange(_ *ruraq.Tracepoint) {
	for key := range nativeResourceA {
		delete(nativeResourceA, key)
	}
}

func NativeMapRejectAppend(_ *ruraq.Tracepoint) {
	_ = append(nativeResourceArray, 1)
}

func NativeMapRejectReceive(_ *ruraq.Tracepoint) {
	_ = <-nativeResourceRing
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

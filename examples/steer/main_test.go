// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"encoding/binary"
	"errors"
	"os"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"

	"ruraq.dev"
)

func kernelSupportsNetfilter() bool {
	rel := os.Getenv("RURAQ_KERNEL_RELEASE")
	return !strings.HasPrefix(rel, "5.15") && !strings.HasPrefix(rel, "6.1") && !strings.HasPrefix(rel, "6.6")
}

func buildIPv4WithOptionsPacket(optionBytes int, proto byte, srcPort, dstPort uint16) []byte {
	ihl := 20 + optionBytes
	pkt := make([]byte, ihl+8)
	pkt[0] = 0x40 | byte(ihl/4)
	pkt[9] = proto
	binary.BigEndian.PutUint16(pkt[ihl:ihl+2], srcPort)
	binary.BigEndian.PutUint16(pkt[ihl+2:ihl+4], dstPort)
	return pkt
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"FilterNetfilter", "LookupSocket"} {
		prog := spec.Programs[name]
		if prog == nil {
			t.Fatalf("spec missing program %q", name)
		}
		var hasCmpXchg, hasFetchAnd bool
		for _, ins := range prog.Instructions {
			if ins.OpCode.Class() != asm.StXClass || ins.OpCode.Mode() != asm.AtomicMode {
				continue
			}
			switch ins.OpCode.AtomicOp() {
			case asm.CmpXchg:
				hasCmpXchg = true
			case asm.FetchAnd:
				hasFetchAnd = true
			}
		}
		if !hasCmpXchg || !hasFetchAnd {
			t.Fatalf("program %q atomic ops = (cmpxchg=%v, fetch_and=%v), want both true", name, hasCmpXchg, hasFetchAnd)
		}
	}
	for _, name := range []string{"portTable", "clockEpoch", ".bss"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
	if spec.Variables[BPFVarSteerFlags] == nil {
		t.Fatalf("spec missing variable %q", BPFVarSteerFlags)
	}
	if got, want := int(spec.Maps["portTable"].ValueSize), binary.Size(portLimiterValue{}); got != want {
		t.Fatalf("portTable.ValueSize = %d, want %d", got, want)
	}
}

func TestSteer(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		oldTable := portTable
		oldEpoch := clockEpoch
		oldFlags := steerFlags.Load()
		defer func() {
			portTable = oldTable
			clockEpoch = oldEpoch
			steerFlags.Store(oldFlags)
		}()
		portTable = make(map[uint16]*portLimiter)
		clockEpoch = map[uint32]time.Time{0: time.Now()}
		steerFlags.Store(0)

		const targetPort uint16 = 9000
		portTable[targetPort] = &portLimiter{
			Tokens:     2,
			RatePerSec: 1,
			Burst:      2,
		}

		// IPv4 packet carrying 12 bytes of IP options (IHL = 8 -> 32-byte IP header).
		pkt := buildIPv4WithOptionsPacket(12, unix.IPPROTO_TCP, 45000, targetPort)

		// 1. Token bucket allows burst of 2 packets, then drops without tripping breaker yet.
		for i := range 2 {
			if got := FilterNetfilter(&ruraq.Netfilter{Data: pkt}); got != ruraq.Pass {
				t.Fatalf("burst packet %d = %v, want Pass", i, got)
			}
		}
		if got := FilterNetfilter(&ruraq.Netfilter{Data: pkt}); got != ruraq.Drop {
			t.Fatalf("exhausted packet = %v, want Drop", got)
		}
		if got := steerFlags.Load(); got != 0 {
			t.Fatalf("steerFlags before trip = %#x, want 0", got)
		}

		// 2. Continue dropping until circuitTripThreshold trips the circuit breaker
		// and transitions steerFlags atomically via CompareAndSwap.
		for i := uint64(1); i < circuitTripThreshold; i++ {
			if got := FilterNetfilter(&ruraq.Netfilter{Data: pkt}); got != ruraq.Drop {
				t.Fatalf("streak drop %d = %v, want Drop", i, got)
			}
		}
		st := portTable[targetPort]
		if st.TrippedUntilNs == 0 {
			t.Fatal("expected circuit breaker to trip after consecutive drops")
		}
		wantNFMask := flagBreakerOpen | flagAlertArmed | flagHookNF
		if got := steerFlags.Load(); got != wantNFMask {
			t.Fatalf("steerFlags after Netfilter trip = %#x, want %#x", got, wantNFMask)
		}

		// 3. Even if tokens are replenished while tripped, breaker keeps dropping,
		// and a concurrent SkLookup drop atomically adds flagHookLookup via CompareAndSwap.
		st.Tokens = 2
		if got := FilterNetfilter(&ruraq.Netfilter{Data: pkt}); got != ruraq.Drop {
			t.Fatalf("tripped breaker verdict = %v, want Drop", got)
		}
		if allowPort(targetPort, monotonicNowNs(), flagHookLookup) {
			t.Fatal("allowPort while tripped = true, want false")
		}
		wantBothMask := flagBreakerOpen | flagAlertArmed | flagHookNF | flagHookLookup
		if got := steerFlags.Load(); got != wantBothMask {
			t.Fatalf("steerFlags after SkLookup drop = %#x, want %#x", got, wantBothMask)
		}

		// 4. Advance logical clock past cooldown -> breaker closes and refills,
		// and clearBreakerOpen clears active bits via And while retaining flagAlertArmed.
		clockEpoch[0] = clockEpoch[0].Add(-6 * time.Second)
		if got := FilterNetfilter(&ruraq.Netfilter{Data: pkt}); got != ruraq.Pass {
			t.Fatalf("post-cooldown verdict = %v, want Pass", got)
		}
		if st.TrippedUntilNs != 0 || st.DroppedStreak != 0 {
			t.Fatalf("breaker state after recovery = (tripped=%d, streak=%d), want (0, 0)", st.TrippedUntilNs, st.DroppedStreak)
		}
		if got := steerFlags.Load(); got != flagAlertArmed {
			t.Fatalf("steerFlags after recovery = %#x, want %#x (alert preserved)", got, flagAlertArmed)
		}

		// 5. Direct unit validation of lock-free CompareAndSwap and And transitions.
		steerFlags.Store(0)
		if !markBreakerOpen(flagHookNF) {
			t.Fatal("first markBreakerOpen(flagHookNF) = false, want true (claimed 0->1)")
		}
		if markBreakerOpen(flagHookNF) {
			t.Fatal("duplicate markBreakerOpen(flagHookNF) = true, want false")
		}
		if markBreakerOpen(flagHookLookup) {
			t.Fatal("second-hook markBreakerOpen(flagHookLookup) = true, want false (already open)")
		}
		if got := steerFlags.Load(); got != wantBothMask {
			t.Fatalf("steerFlags after both hooks = %#x, want %#x", got, wantBothMask)
		}
		if prev := clearBreakerOpen(); prev != wantBothMask {
			t.Fatalf("clearBreakerOpen() returned %#x, want %#x", prev, wantBothMask)
		}
		if got := steerFlags.Load(); got != flagAlertArmed {
			t.Fatalf("steerFlags after clearBreakerOpen = %#x, want %#x", got, flagAlertArmed)
		}
		if prev := steerFlags.And(^flagAlertArmed); prev != flagAlertArmed {
			t.Fatalf("steerFlags.And(^flagAlertArmed) = %#x, want %#x", prev, flagAlertArmed)
		}
		if got := steerFlags.Load(); got != 0 {
			t.Fatalf("steerFlags after alert clear = %#x, want 0", got)
		}

		// 6. Malformed IPv4 IHL (< 5) is dropped; unconfigured port passes.
		badIHL := make([]byte, 24)
		badIHL[0] = 0x43 // IPv4, IHL=3 (<5)
		badIHL[9] = unix.IPPROTO_TCP
		if got := FilterNetfilter(&ruraq.Netfilter{Data: badIHL}); got != ruraq.Drop {
			t.Fatalf("malformed IHL verdict = %v, want Drop", got)
		}
		if !LookupSocket(&ruraq.SocketLookup{}) {
			t.Fatal("LookupSocket(unconfigured port 0) = false, want true")
		}
	})

	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	nsFile, err := os.Open("/proc/self/ns/net")
	if err != nil {
		t.Fatalf("open /proc/self/ns/net: %v", err)
	}
	defer func() { _ = nsFile.Close() }()

	cfg := portLimiterValue{
		Tokens:     0,
		RatePerSec: 0,
		Burst:      2,
	}

	if kernelSupportsNetfilter() {
		var objs BPFObjects
		if err := LoadBPFObjects(&objs, nil); err != nil {
			t.Fatalf("LoadBPFObjects(): %v", err)
		}
		defer func() { _ = objs.Close() }()

		var flags uint32
		if err := objs.SteerFlags.Get(&flags); err != nil {
			t.Fatalf("SteerFlags.Get(): %v", err)
		}
		if flags != 0 {
			t.Fatalf("initial steerFlags = %#x, want 0", flags)
		}
		if err := objs.SteerFlags.Set(flagAlertArmed); err != nil {
			t.Fatalf("SteerFlags.Set(flagAlertArmed): %v", err)
		}
		if err := objs.SteerFlags.Get(&flags); err != nil {
			t.Fatalf("SteerFlags.Get() after Set: %v", err)
		}
		if flags != flagAlertArmed {
			t.Fatalf("steerFlags after Set = %#x, want %#x", flags, flagAlertArmed)
		}
		if err := objs.SteerFlags.Set(uint32(0)); err != nil {
			t.Fatalf("SteerFlags.Set(0): %v", err)
		}

		if err := objs.PortTable.Put(uint16(9000), cfg); err != nil {
			t.Fatalf("PortTable.Put(9000): %v", err)
		}

		skLink, err := link.AttachNetNs(int(nsFile.Fd()), objs.LookupSocket)
		if err != nil {
			t.Fatalf("AttachNetNs(LookupSocket): %v", err)
		}
		defer func() { _ = skLink.Close() }()

		nfLink, err := link.AttachNetfilter(link.NetfilterOptions{
			Program:        objs.FilterNetfilter,
			ProtocolFamily: link.NetfilterProtoIPv4,
			Hook:           link.NetfilterInetLocalIn,
			Priority:       10,
		})
		if err != nil {
			if errors.Is(err, syscall.EOPNOTSUPP) || errors.Is(err, ebpf.ErrNotSupported) {
				return
			}
			t.Fatalf("AttachNetfilter(FilterNetfilter): %v", err)
		}
		defer func() { _ = nfLink.Close() }()
		return
	}

	// Kernels < 6.4 lack BPF_PROG_TYPE_NETFILTER; still verify LookupSocket + bpf_spin_lock + BPF atomics.
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	delete(spec.Programs, "FilterNetfilter")
	coll, err := ebpf.NewCollection(spec)
	if err != nil {
		t.Fatalf("ebpf.NewCollection(LookupSocket): %v", err)
	}
	defer coll.Close()

	flagsVar := coll.Variables[BPFVarSteerFlags]
	if flagsVar == nil {
		t.Fatalf("collection missing variable %q", BPFVarSteerFlags)
	}
	var flags uint32
	if err := flagsVar.Get(&flags); err != nil {
		t.Fatalf("steerFlags.Get(): %v", err)
	}
	if flags != 0 {
		t.Fatalf("initial steerFlags = %#x, want 0", flags)
	}

	if err := coll.Maps["portTable"].Put(uint16(9000), cfg); err != nil {
		t.Fatalf("portTable.Put(9000): %v", err)
	}
	skLink, err := link.AttachNetNs(int(nsFile.Fd()), coll.Programs["LookupSocket"])
	if err != nil {
		t.Fatalf("AttachNetNs(LookupSocket): %v", err)
	}
	defer func() { _ = skLink.Close() }()
}

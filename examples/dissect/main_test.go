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

	"github.com/cilium/ebpf"
)

func buildValidUDPFrame(src, dst [4]byte, srcPort, dstPort uint16) []byte {
	frame := make([]byte, 64)
	frame[12] = 0x08
	frame[13] = 0x00 // EtherType IPv4
	frame[14] = 0x45 // IPv4, IHL 5
	frame[23] = 17   // UDP
	copy(frame[26:30], src[:])
	copy(frame[30:34], dst[:])
	binary.BigEndian.PutUint16(frame[34:36], srcPort)
	binary.BigEndian.PutUint16(frame[36:38], dstPort)
	return frame
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	if spec.Programs["Dissect"] == nil {
		t.Fatal("spec missing Dissect program")
	}
	for _, name := range []string{"knownSources", "counters"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestKernel_Dissect(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) ||
			(errors.Is(err, syscall.EINVAL) && strings.HasPrefix(os.Getenv("RURAQ_KERNEL_RELEASE"), "5.15")) {
			t.Skipf("BloomFilter requires Linux 5.16+: %v", err)
		}
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	srcIP := [4]byte{10, 0, 0, 1}
	if err := objs.KnownSources.Put(nil, binary.BigEndian.Uint32(srcIP[:])); err != nil {
		t.Fatalf("KnownSources.Put(): %v", err)
	}

	validFrame := buildValidUDPFrame(srcIP, [4]byte{10, 0, 0, 2}, 12345, 53)
	if _, _, err := objs.Dissect.Test(validFrame); err != nil {
		t.Fatalf("Dissect.Test(valid): %v", err)
	}

	shortFrame := make([]byte, 20)
	if _, _, err := objs.Dissect.Test(shortFrame); err != nil {
		t.Fatalf("Dissect.Test(short): %v", err)
	}

	parsed, err := sumMetric(&objs, metricParsed)
	if err != nil || parsed != 1 {
		t.Fatalf("metricParsed = %d (err=%v), want 1", parsed, err)
	}
	matched, err := sumMetric(&objs, metricMatched)
	if err != nil || matched != 1 {
		t.Fatalf("metricMatched = %d (err=%v), want 1", matched, err)
	}
	rejected, err := sumMetric(&objs, metricRejected)
	if err != nil || rejected != 1 {
		t.Fatalf("metricRejected = %d (err=%v), want 1", rejected, err)
	}
}

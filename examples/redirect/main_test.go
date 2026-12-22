// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"encoding/binary"
	"os"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"

	"ruraq.dev"
)

func buildIPv4TCPFrame(dstPort uint16) []byte {
	frame := make([]byte, 64)
	binary.BigEndian.PutUint16(frame[12:14], 0x0800) // IPv4
	frame[14] = 0x45                                 // IHL 5
	frame[23] = 6                                    // TCP
	binary.BigEndian.PutUint16(frame[36:38], dstPort)
	return frame
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"FilterIngress", "TrackSocket", "RedirectMessage"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"localSockets", "policyPorts"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestNative_FilterIngress(t *testing.T) {
	policyPorts[8080] = 1
	defer delete(policyPorts, 8080)

	var blocked ruraq.TC
	blocked.Data = buildIPv4TCPFrame(8080)
	if got := FilterIngress(&blocked); got != ruraq.TCShot {
		t.Fatalf("FilterIngress(8080) = %v, want TCShot", got)
	}

	var allowed ruraq.TC
	allowed.Data = buildIPv4TCPFrame(443)
	if got := FilterIngress(&allowed); got != ruraq.TCOK {
		t.Fatalf("FilterIngress(443) = %v, want TCOK", got)
	}
}

func TestKernel_Redirect(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	if err := objs.PolicyPorts.Put(uint16(8080), uint8(1)); err != nil {
		t.Fatalf("PolicyPorts.Put(8080): %v", err)
	}

	ret, _, err := objs.FilterIngress.Test(buildIPv4TCPFrame(8080))
	if err != nil {
		t.Fatalf("FilterIngress.Test(blocked): %v", err)
	}
	if ruraq.TCAction(ret) != ruraq.TCShot {
		t.Fatalf("FilterIngress(8080) = %d, want TCShot (%d)", ret, ruraq.TCShot)
	}

	ret, _, err = objs.FilterIngress.Test(buildIPv4TCPFrame(443))
	if err != nil {
		t.Fatalf("FilterIngress.Test(allowed): %v", err)
	}
	if ruraq.TCAction(ret) != ruraq.TCOK {
		t.Fatalf("FilterIngress(443) = %d, want TCOK (%d)", ret, ruraq.TCOK)
	}

	if err := link.RawAttachProgram(link.RawAttachProgramOptions{
		Target:  objs.LocalSockets.FD(),
		Program: objs.RedirectMessage,
		Attach:  ebpf.AttachSkMsgVerdict,
	}); err != nil {
		t.Fatalf("RawAttachProgram(RedirectMessage): %v", err)
	}
	if err := link.RawDetachProgram(link.RawDetachProgramOptions{
		Target:  objs.LocalSockets.FD(),
		Program: objs.RedirectMessage,
		Attach:  ebpf.AttachSkMsgVerdict,
	}); err != nil {
		t.Fatalf("RawDetachProgram(RedirectMessage): %v", err)
	}
}

func BenchmarkKernel_FilterIngress(b *testing.B) {
	if os.Geteuid() != 0 {
		b.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		b.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	frame := buildIPv4TCPFrame(443)
	b.ResetTimer()
	_, dur, err := objs.FilterIngress.Benchmark(frame, b.N, nil)
	if err != nil {
		b.Fatalf("FilterIngress.Benchmark(): %v", err)
	}
	b.ReportMetric(float64(dur.Nanoseconds()), "ns/pkt")
}

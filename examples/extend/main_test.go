// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"encoding/binary"
	"errors"
	"os"
	"syscall"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"

	"ruraq.dev"
	"ruraq.dev/examples/extend/plugin"
)

func buildTCPPacket(dstPort uint16, flags uint8, payload [4]byte) []byte {
	pkt := make([]byte, 64)
	binary.BigEndian.PutUint16(pkt[12:14], 0x0800)
	pkt[14] = 0x45
	binary.BigEndian.PutUint16(pkt[16:18], uint16(len(pkt)-14))
	pkt[23] = unix.IPPROTO_TCP
	binary.BigEndian.PutUint16(pkt[36:38], dstPort)
	pkt[46] = 0x50 // TCP data offset 5
	pkt[47] = flags
	copy(pkt[54:58], payload[:])
	return pkt
}

func buildUDPPacket(dstPort uint16, payload [4]byte) []byte {
	pkt := make([]byte, 64)
	binary.BigEndian.PutUint16(pkt[12:14], 0x0800)
	pkt[14] = 0x45
	binary.BigEndian.PutUint16(pkt[16:18], uint16(len(pkt)-14))
	pkt[23] = unix.IPPROTO_UDP
	binary.BigEndian.PutUint16(pkt[36:38], dstPort)
	binary.BigEndian.PutUint16(pkt[38:40], uint16(len(pkt)-34))
	copy(pkt[42:46], payload[:])
	return pkt
}

func kernelHasSecuritySocketCreate() bool {
	spec, err := btf.LoadKernelSpec()
	if err != nil {
		return false
	}
	var fn *btf.Func
	return spec.TypeByName("security_socket_create", &fn) == nil
}

func TestLoadSpec(t *testing.T) {
	baseSpec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"IngressEntry", "InspectL4L7", "OverrideSocketCreate"} {
		if baseSpec.Programs[name] == nil {
			t.Fatalf("base spec missing program %q", name)
		}
	}
	for _, name := range []string{"stages", "protoCounts", "chaosConfig"} {
		if baseSpec.Maps[name] == nil {
			t.Fatalf("base spec missing map %q", name)
		}
	}
	extSpec, err := plugin.LoadBPF()
	if err != nil {
		t.Fatalf("plugin.LoadBPF(): %v", err)
	}
	prog := extSpec.Programs["EvaluatePayloadHotPatch"]
	if prog == nil || prog.SectionName != "freplace/EvaluatePayload" {
		t.Fatalf("plugin EvaluatePayloadHotPatch = %+v, want section freplace/EvaluatePayload", prog)
	}
	if extSpec.Maps[".rodata"] == nil {
		t.Fatal("plugin spec missing .rodata map for embedded signatures")
	}
}

func TestExtend(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		// Illegal TCP SYN+FIN and NULL scans must be dropped by base policy.
		synFin := buildTCPPacket(80, uint8(tcpFlagSYN|tcpFlagFIN), [4]byte{'G', 'E', 'T', ' '})
		if got := InspectL4L7(&ruraq.XDP{Data: synFin}); got != ruraq.Drop {
			t.Fatalf("InspectL4L7(SYN+FIN) = %v, want Drop", got)
		}
		nullScan := buildTCPPacket(80, 0, [4]byte{})
		if got := InspectL4L7(&ruraq.XDP{Data: nullScan}); got != ruraq.Drop {
			t.Fatalf("InspectL4L7(NULL) = %v, want Drop", got)
		}
		normalSYN := buildTCPPacket(443, uint8(tcpFlagSYN), [4]byte{'G', 'E', 'T', ' '})
		if got := InspectL4L7(&ruraq.XDP{Data: normalSYN}); got != ruraq.Pass {
			t.Fatalf("InspectL4L7(SYN) = %v, want Pass", got)
		}

		// Memcached amplification signature passes base policy, dropped by hot-patch.
		ampSig := binary.BigEndian.Uint32([]byte("stat"))
		udpAmp := buildUDPPacket(11211, [4]byte{'s', 't', 'a', 't'})
		if got := InspectL4L7(&ruraq.XDP{Data: udpAmp}); got != ruraq.Pass {
			t.Fatalf("base InspectL4L7(UDP stat) = %v, want Pass", got)
		}
		if got := plugin.EvaluatePayloadHotPatch(unix.IPPROTO_UDP, 11211, ampSig); got != actionDrop {
			t.Fatalf("plugin EvaluatePayloadHotPatch(UDP stat) = %d, want actionDrop (%d)", got, actionDrop)
		}
		if got := plugin.EvaluatePayloadHotPatch(unix.IPPROTO_UDP, 11211, 0x01020304); got != actionPass {
			t.Fatalf("plugin EvaluatePayloadHotPatch(benign UDP) = %d, want actionPass (%d)", got, actionPass)
		}
	})

	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	baseSpec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	// Load XDP pipeline programs + maps independently so fmod_ret target
	// availability never blocks tail-call/freplace verification.
	delete(baseSpec.Programs, "OverrideSocketCreate")
	coll, err := ebpf.NewCollection(baseSpec)
	if err != nil {
		t.Fatalf("ebpf.NewCollection(XDP pipeline): %v", err)
	}
	defer coll.Close()

	ingressProg := coll.Programs["IngressEntry"]
	inspectProg := coll.Programs["InspectL4L7"]
	stagesMap := coll.Maps["stages"]

	if err := stagesMap.Put(uint32(0), uint32(inspectProg.FD())); err != nil {
		t.Fatalf("stages.Put(0, InspectL4L7): %v", err)
	}

	synFinFrame := buildTCPPacket(80, uint8(tcpFlagSYN|tcpFlagFIN), [4]byte{'G', 'E', 'T', ' '})
	ampUDPFrame := buildUDPPacket(11211, [4]byte{'s', 't', 'a', 't'})
	benignUDPFrame := buildUDPPacket(5353, [4]byte{'p', 'i', 'n', 'g'})

	// Phase 1: base pipeline drops TCP SYN+FIN and passes UDP "stat".
	ret, _, err := ingressProg.Test(synFinFrame)
	if err != nil {
		t.Fatalf("IngressEntry.Test(SYN+FIN): %v", err)
	}
	if ret != 1 {
		t.Fatalf("base SYN+FIN: got %d, want XDP_DROP (1)", ret)
	}
	ret, _, err = ingressProg.Test(ampUDPFrame)
	if err != nil {
		t.Fatalf("IngressEntry.Test(UDP stat before freplace): %v", err)
	}
	if ret != 2 {
		t.Fatalf("before freplace UDP stat: got %d, want XDP_PASS (2)", ret)
	}

	// Phase 2: attach freplace hot-patch live onto a standalone InspectL4L7
	// program (Linux forbids freplace onto a program currently stored in a
	// prog_array); UDP "stat" flips from XDP_PASS to XDP_DROP.
	extBaseSpec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF() for freplace target: %v", err)
	}
	freplaceTarget, err := ebpf.NewProgram(extBaseSpec.Programs["InspectL4L7"])
	if err != nil {
		t.Fatalf("load standalone InspectL4L7: %v", err)
	}
	defer func() { _ = freplaceTarget.Close() }()

	extSpec, err := plugin.LoadBPF()
	if err != nil {
		t.Fatalf("plugin.LoadBPF(): %v", err)
	}
	extSpec.Programs["EvaluatePayloadHotPatch"].AttachTarget = freplaceTarget
	extSpec.Programs["EvaluatePayloadHotPatch"].AttachTo = "EvaluatePayload"

	var ext plugin.BPFObjects
	if err := extSpec.LoadAndAssign(&ext, nil); err != nil {
		t.Fatalf("load plugin objects: %v", err)
	}
	defer func() { _ = ext.Close() }()

	freplaceLink, err := link.AttachFreplace(freplaceTarget, "EvaluatePayload", ext.EvaluatePayloadHotPatch)
	if err != nil {
		t.Fatalf("AttachFreplace: %v", err)
	}

	ret, _, err = freplaceTarget.Test(ampUDPFrame)
	if err != nil {
		_ = freplaceLink.Close()
		t.Fatalf("InspectL4L7.Test(UDP stat with freplace): %v", err)
	}
	if ret != 1 {
		_ = freplaceLink.Close()
		t.Fatalf("with freplace UDP stat: got %d, want XDP_DROP (1)", ret)
	}
	ret, _, err = freplaceTarget.Test(benignUDPFrame)
	if err != nil {
		_ = freplaceLink.Close()
		t.Fatalf("InspectL4L7.Test(benign UDP with freplace): %v", err)
	}
	if ret != 2 {
		_ = freplaceLink.Close()
		t.Fatalf("with freplace benign UDP: got %d, want XDP_PASS (2)", ret)
	}

	// Phase 3: close freplace link; UDP "stat" reverts to XDP_PASS.
	if err := freplaceLink.Close(); err != nil {
		t.Fatalf("freplaceLink.Close(): %v", err)
	}
	ret, _, err = freplaceTarget.Test(ampUDPFrame)
	if err != nil {
		t.Fatalf("InspectL4L7.Test(UDP stat after revert): %v", err)
	}
	if ret != 2 {
		t.Fatalf("after revert UDP stat: got %d, want XDP_PASS (2)", ret)
	}

	// Phase 4: verify fmod_ret/security_socket_create returns EPERM for SOCK_DGRAM on test PID.
	if kernelHasSecuritySocketCreate() {
		fullSpec, err := LoadBPF()
		if err != nil {
			t.Fatalf("LoadBPF() for fmod_ret: %v", err)
		}
		delete(fullSpec.Programs, "IngressEntry")
		delete(fullSpec.Programs, "InspectL4L7")
		chaosColl, err := ebpf.NewCollection(fullSpec)
		if err != nil {
			t.Fatalf("ebpf.NewCollection(OverrideSocketCreate): %v", err)
		}
		defer chaosColl.Close()

		rule := ChaosRule{
			TargetPID: uint32(os.Getpid()),
			SockType:  syscall.SOCK_DGRAM,
			Errno:     int32(syscall.EPERM),
			Enabled:   1,
		}
		if err := chaosColl.Maps["chaosConfig"].Put(uint32(0), rule); err != nil {
			t.Fatalf("chaosConfig.Put(): %v", err)
		}

		trLink, err := link.AttachTracing(link.TracingOptions{Program: chaosColl.Programs["OverrideSocketCreate"]})
		if err != nil {
			t.Fatalf("AttachTracing(fmod_ret): %v", err)
		}
		defer func() { _ = trLink.Close() }()

		fd, err := syscall.Socket(syscall.AF_INET, syscall.SOCK_DGRAM, 0)
		if err == nil {
			_ = syscall.Close(fd)
			t.Fatal("Socket(AF_INET, SOCK_DGRAM) succeeded, want EPERM from fmod_ret")
		}
		if !errors.Is(err, syscall.EPERM) {
			t.Fatalf("Socket(AF_INET, SOCK_DGRAM) = %v, want EPERM", err)
		}
	}
}

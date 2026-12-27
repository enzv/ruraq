// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"net"
	"os"
	"syscall"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"

	"ruraq.dev"
)

func buildIPv4TCPFrame(dstPort, ipTotalLen uint16, payloadLen int) []byte {
	frame := make([]byte, ethHeaderLen+ipv4MinLen+tcpHeaderMinLen+payloadLen)
	binary.BigEndian.PutUint16(frame[12:14], 0x0800) // IPv4
	frame[14] = 0x45                                 // IHL 5
	binary.BigEndian.PutUint16(frame[16:18], ipTotalLen)
	frame[23] = unix.IPPROTO_TCP
	binary.BigEndian.PutUint16(frame[36:38], dstPort)
	return frame
}

func buildFramedMsg(magic0, magic1 byte, slot uint16, body []byte) []byte {
	msg := make([]byte, frameHeaderLen+len(body))
	msg[0] = magic0
	msg[1] = magic1
	binary.BigEndian.PutUint16(msg[2:4], slot)
	copy(msg[frameHeaderLen:], body)
	return msg
}

func dialLoopbackPair(t *testing.T) (client, server *net.TCPConn) {
	t.Helper()
	ln, err := net.ListenTCP("tcp4", &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatalf("ListenTCP: %v", err)
	}
	defer func() { _ = ln.Close() }()

	done := make(chan *net.TCPConn, 1)
	errCh := make(chan error, 1)
	go func() {
		conn, acceptErr := ln.AcceptTCP()
		if acceptErr != nil {
			errCh <- acceptErr
			return
		}
		done <- conn
	}()

	c, err := net.DialTCP("tcp4", nil, ln.Addr().(*net.TCPAddr))
	if err != nil {
		t.Fatalf("DialTCP: %v", err)
	}
	t.Cleanup(func() { _ = c.Close() })

	select {
	case s := <-done:
		t.Cleanup(func() { _ = s.Close() })
		return c, s
	case acceptErr := <-errCh:
		t.Fatalf("AcceptTCP: %v", acceptErr)
		return nil, nil
	}
}

func putConnInSockMap(t *testing.T, m *ebpf.Map, slot uint32, conn *net.TCPConn) {
	t.Helper()
	raw, err := conn.SyscallConn()
	if err != nil {
		t.Fatalf("SyscallConn: %v", err)
	}
	var putErr error
	if err := raw.Control(func(fd uintptr) {
		putErr = m.Update(slot, uint32(fd), ebpf.UpdateAny)
	}); err != nil {
		t.Fatalf("Control: %v", err)
	}
	if putErr != nil {
		t.Fatalf("SockMap.Update(slot=%d): %v", slot, putErr)
	}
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
	for _, name := range []string{"localSockets", "policyPorts", "meshConfig", "meshStats"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
	if got, want := int(spec.Maps["meshConfig"].ValueSize), binary.Size(MeshConfig{}); got != want {
		t.Fatalf("meshConfig.ValueSize = %d, want %d", got, want)
	}
}

func TestRedirect(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		oldPolicy := policyPorts
		oldMeshCfg := meshConfig
		oldStats := meshStats
		oldSocks := localSockets
		defer func() {
			policyPorts = oldPolicy
			meshConfig = oldMeshCfg
			meshStats = oldStats
			localSockets = oldSocks
		}()

		policyPorts = map[uint16]uint8{8080: 1}
		meshConfig[0] = MeshConfig{MeshPort: 15001, TargetSlot: 1, GatewayIfIndex: 7}
		meshStats = [4]uint64{}
		localSockets = [sockMapSlots]net.Conn{}

		// 1. FilterIngress: blocked port drops, malformed mesh packet drops, valid mesh redirects, normal passes.
		if got := FilterIngress(&ruraq.TC{Data: buildIPv4TCPFrame(8080, 40, 0)}); got != ruraq.Drop {
			t.Fatalf("FilterIngress(blocked 8080) = %v, want Drop", got)
		}
		if got := FilterIngress(&ruraq.TC{Data: buildIPv4TCPFrame(15001, 24, 0)}); got != ruraq.Drop {
			t.Fatalf("FilterIngress(malformed mesh TotalLen) = %v, want Drop", got)
		}
		if got := FilterIngress(&ruraq.TC{Data: buildIPv4TCPFrame(15001, 40, 0)}); got != ruraq.Redirect {
			t.Fatalf("FilterIngress(mesh gateway redirect) = %v, want Redirect", got)
		}
		if got := FilterIngress(&ruraq.TC{Data: buildIPv4TCPFrame(443, 40, 0)}); got != ruraq.Pass {
			t.Fatalf("FilterIngress(allowed 443) = %v, want Pass", got)
		}

		// 2. RedirectMessage: valid framed message redirects to TargetSlot; undersized or missing slot drops.
		p1, p2 := net.Pipe()
		defer func() { _ = p1.Close(); _ = p2.Close() }()
		localSockets[1] = p1

		valid := buildFramedMsg(0x52, 0x51, 1, []byte("hello"))
		if got := RedirectMessage(&ruraq.SocketMessage{Data: valid}); got != ruraq.Pass {
			t.Fatalf("RedirectMessage(valid slot 1) = %v, want Pass", got)
		}
		tooShort := []byte{0x52, 0x51}
		if got := RedirectMessage(&ruraq.SocketMessage{Data: tooShort}); got != ruraq.Drop {
			t.Fatalf("RedirectMessage(undersized) = %v, want Drop", got)
		}
		meshConfig[0].TargetSlot = 2
		if got := RedirectMessage(&ruraq.SocketMessage{Data: valid}); got != ruraq.Drop {
			t.Fatalf("RedirectMessage(empty slot 2) = %v, want Drop", got)
		}
		if meshStats[statMsgRedirect] != 1 || meshStats[statMsgDrop] != 2 {
			t.Fatalf("meshStats redirect/drop = %d/%d, want 1/2", meshStats[statMsgRedirect], meshStats[statMsgDrop])
		}
	})

	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) || errors.Is(err, syscall.EINVAL) || errors.Is(err, syscall.EOPNOTSUPP) {
			spec, specErr := LoadBPF()
			if specErr != nil {
				t.Fatalf("LoadBPF(): %v", specErr)
			}
			spec.Programs["FilterIngress"].AttachType = ebpf.AttachNone
			if err2 := loadBPFObjectsWithLogs(spec, &objs, nil); err2 != nil {
				t.Fatalf("loadBPFObjectsWithLogs(fallback AttachNone): %v", err2)
			}
		} else {
			t.Fatalf("LoadBPFObjects(): %v", err)
		}
	}
	defer func() { _ = objs.Close() }()

	if err := objs.PolicyPorts.Put(uint16(8080), uint8(1)); err != nil {
		t.Fatalf("PolicyPorts.Put(8080): %v", err)
	}
	if err := objs.MeshConfig.Put(uint32(0), MeshConfig{MeshPort: 15001, TargetSlot: 1, GatewayIfIndex: 1}); err != nil {
		t.Fatalf("MeshConfig.Put: %v", err)
	}

	ret, _, err := objs.FilterIngress.Test(buildIPv4TCPFrame(8080, 40, 0))
	if err != nil {
		t.Fatalf("FilterIngress.Test(blocked): %v", err)
	}
	if ret != 2 {
		t.Fatalf("FilterIngress(8080) = %d, want TC_ACT_SHOT (2)", ret)
	}

	ret, _, err = objs.FilterIngress.Test(buildIPv4TCPFrame(15001, 24, 0))
	if err != nil {
		t.Fatalf("FilterIngress.Test(malformed mesh): %v", err)
	}
	if ret != 2 {
		t.Fatalf("FilterIngress(malformed 15001) = %d, want TC_ACT_SHOT (2)", ret)
	}

	ret, _, err = objs.FilterIngress.Test(buildIPv4TCPFrame(15001, 40, 0))
	if err != nil {
		t.Fatalf("FilterIngress.Test(mesh redirect): %v", err)
	}
	if ret != 7 {
		t.Fatalf("FilterIngress(mesh 15001) = %d, want TC_ACT_REDIRECT (7)", ret)
	}

	ret, _, err = objs.FilterIngress.Test(buildIPv4TCPFrame(443, 40, 0))
	if err != nil {
		t.Fatalf("FilterIngress.Test(allowed): %v", err)
	}
	if ret != 0 {
		t.Fatalf("FilterIngress(443) = %d, want TC_ACT_OK (0)", ret)
	}

	// Attach sk_msg verdict to LocalSockets and prove kernel socket-bypass
	// delivery from clientA (slot 0) directly into unrelated serverB (slot 1).
	if err := link.RawAttachProgram(link.RawAttachProgramOptions{
		Target:  objs.LocalSockets.FD(),
		Program: objs.RedirectMessage,
		Attach:  ebpf.AttachSkMsgVerdict,
	}); err != nil {
		t.Fatalf("RawAttachProgram(RedirectMessage): %v", err)
	}
	defer func() {
		_ = link.RawDetachProgram(link.RawDetachProgramOptions{
			Target:  objs.LocalSockets.FD(),
			Program: objs.RedirectMessage,
			Attach:  ebpf.AttachSkMsgVerdict,
		})
	}()

	clientA, _ := dialLoopbackPair(t)
	_, serverB := dialLoopbackPair(t)
	putConnInSockMap(t, objs.LocalSockets, 0, clientA)
	putConnInSockMap(t, objs.LocalSockets, 1, serverB)

	payload := buildFramedMsg(0x52, 0x51, 1, []byte("mesh-bypass"))
	if _, err := clientA.Write(payload); err != nil {
		t.Fatalf("clientA.Write(valid framed msg): %v", err)
	}

	_ = serverB.SetReadDeadline(time.Now().Add(2 * time.Second))
	got := make([]byte, len(payload))
	if _, err := io.ReadFull(serverB, got); err != nil {
		t.Fatalf("serverB.ReadFull: %v", err)
	}
	if !bytes.Equal(got, payload) {
		t.Fatalf("serverB received %x, want %x", got, payload)
	}

	// Undersized message (< 4 bytes) is dropped by RedirectMessage (SK_DROP).
	_, _ = clientA.Write([]byte{0x52, 0x51})

	redirected, err := sumMeshStat(&objs, statMsgRedirect)
	if err != nil || redirected != 1 {
		t.Fatalf("statMsgRedirect = %d (err=%v), want 1", redirected, err)
	}
	dropped, err := sumMeshStat(&objs, statMsgDrop)
	if err != nil || dropped != 1 {
		t.Fatalf("statMsgDrop = %d (err=%v), want 1", dropped, err)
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

	frame := buildIPv4TCPFrame(443, 40, 0)
	b.ResetTimer()
	_, dur, err := objs.FilterIngress.Benchmark(frame, b.N, nil)
	if err != nil {
		b.Fatalf("FilterIngress.Benchmark(): %v", err)
	}
	b.ReportMetric(float64(dur.Nanoseconds()), "ns/pkt")
}

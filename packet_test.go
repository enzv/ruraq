// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq_test

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"net"
	"net/netip"
	"syscall"
	"testing"

	ruraq "ruraq.dev"
)

func TestXDPNativeExecution(t *testing.T) {
	data := []byte{1, 2, 3, 4}
	xdp := &ruraq.XDP{Data: data}
	if got := xdp.Bytes(); &got[0] != &data[0] {
		t.Fatal("XDP.Bytes did not return the backing packet buffer")
	}

	var buf [2]byte
	n, err := xdp.ReadAt(buf[:], 1)
	if err != nil || n != 2 || !bytes.Equal(buf[:], []byte{2, 3}) {
		t.Fatalf("XDP.ReadAt(1) = (%d, %v, %v), want (2, nil, [2 3])", n, err, buf[:])
	}
	if _, err := xdp.ReadAt(buf[:], 10); !errors.Is(err, io.EOF) {
		t.Fatalf("XDP.ReadAt(10) err = %v, want io.EOF", err)
	}

	if err := xdp.AdjustHead(1); err != nil {
		t.Fatalf("AdjustHead(1): %v", err)
	}
	if got, want := xdp.Bytes(), []byte{2, 3, 4}; !bytes.Equal(got, want) {
		t.Fatalf("XDP bytes after AdjustHead = %v, want %v", got, want)
	}
	if err := xdp.AdjustTail(-1); err != nil {
		t.Fatalf("AdjustTail(-1): %v", err)
	}
	if got, want := xdp.Bytes(), []byte{2, 3}; !bytes.Equal(got, want) {
		t.Fatalf("XDP bytes after AdjustTail = %v, want %v", got, want)
	}

	if got := xdp.Redirect(net.Interface{}); got != ruraq.Drop {
		t.Fatalf("XDP.Redirect(zero) = %v, want Drop", got)
	}
	if got := xdp.Redirect(net.Interface{Index: 2}); got != ruraq.Redirect {
		t.Fatalf("XDP.Redirect(ifindex=2) = %v, want Redirect", got)
	}

	var stages [1]func(*ruraq.XDP) ruraq.Verdict
	stages[0] = func(*ruraq.XDP) ruraq.Verdict { return ruraq.Drop }
	if got := stages[0](&ruraq.XDP{}); got != ruraq.Drop {
		t.Fatalf("native program array dispatch = %v, want %v", got, ruraq.Drop)
	}
}

func TestTCNetfilterAndSocketPackets(t *testing.T) {
	data := []byte("hello-packet")

	tc := &ruraq.TC{Data: data}
	if got := tc.Bytes(); &got[0] != &data[0] {
		t.Fatal("TC.Bytes did not return the backing packet buffer")
	}
	if got := tc.Redirect(net.Interface{}); got != ruraq.Drop {
		t.Fatalf("TC.Redirect(zero) = %v, want Drop", got)
	}
	if got := tc.Redirect(net.Interface{Index: 3}); got != ruraq.Redirect {
		t.Fatalf("TC.Redirect(ifindex=3) = %v, want Redirect", got)
	}

	nf := &ruraq.Netfilter{Data: data}
	var buf [6]byte
	n, err := nf.ReadAt(buf[:], 6)
	if err != nil || n != 6 || string(buf[:]) != "packet" {
		t.Fatalf("Netfilter.ReadAt(6) = (%d, %v, %q), want (6, nil, %q)", n, err, buf[:], "packet")
	}
	if _, err := nf.ReadAt(buf[:], int64(len(data)+1)); !errors.Is(err, io.EOF) {
		t.Fatalf("Netfilter.ReadAt(past-end) err = %v, want io.EOF", err)
	}

	c1, c2 := net.Pipe()
	defer c1.Close()
	defer c2.Close()

	skb := &ruraq.SKSKB{Data: data}
	if got := skb.Redirect(nil, true); got != ruraq.Drop {
		t.Fatalf("SKSKB.Redirect(nil) = %v, want Drop", got)
	}
	if got := skb.Redirect(c1, true); got != ruraq.Pass {
		t.Fatalf("SKSKB.Redirect(conn) = %v, want Pass", got)
	}

	msg := &ruraq.SocketMessage{Data: data}
	if got := msg.Redirect(nil, false); got != ruraq.Drop {
		t.Fatalf("SocketMessage.Redirect(nil) = %v, want Drop", got)
	}
	if got := msg.Redirect(c1, false); got != ruraq.Pass {
		t.Fatalf("SocketMessage.Redirect(conn) = %v, want Pass", got)
	}

	fd := &ruraq.FlowDissector{Data: data}
	if got := fd.Bytes(); &got[0] != &data[0] {
		t.Fatal("FlowDissector.Bytes did not return the backing packet buffer")
	}
	fd.SetFlow(34, 17, netip.MustParseAddrPort("192.0.2.1:1234"), netip.MustParseAddrPort("198.51.100.2:443"))

	cg := &ruraq.CgroupSKB{Data: data}
	sf := &ruraq.SocketFilter{Data: data}
	tcVal := &ruraq.TC{Data: data}
	for _, fn := range []func(){
		func() { _ = cg.NetnsCookie() },
		func() { _ = sf.NetnsCookie() },
		func() { _ = skb.NetnsCookie() },
		func() { _ = msg.NetnsCookie() },
		func() { _ = tcVal.NetnsCookie() },
		func() { _ = tcVal.MetadataBytes() },
	} {
		func() {
			defer func() {
				if recover() == nil {
					t.Fatal("kernel-only method did not panic on host execution")
				}
			}()
			fn()
		}()
	}

	xdp := &ruraq.XDP{Data: data}
	if err := xdp.Pull(uint32(len(data))); err != nil {
		t.Fatalf("XDP.Pull(len(data)) = %v, want nil", err)
	}
	if err := xdp.Pull(uint32(len(data)) + 1); !errors.Is(err, syscall.EINVAL) {
		t.Fatalf("XDP.Pull(len(data)+1) = %v, want EINVAL", err)
	}
}

func TestVerdictString(t *testing.T) {
	cases := []struct {
		v    ruraq.Verdict
		want string
	}{
		{ruraq.Drop, "Drop"},
		{ruraq.Pass, "Pass"},
		{ruraq.Next, "Next"},
		{ruraq.Tx, "Tx"},
		{ruraq.Redirect, "Redirect"},
		{ruraq.Aborted, "Aborted"},
		{ruraq.Continue, "Continue"},
		{ruraq.Verdict(99), "Verdict(99)"},
	}
	for _, tc := range cases {
		if got := tc.v.String(); got != tc.want {
			t.Errorf("Verdict(%d).String() = %q, want %q", tc.v, got, tc.want)
		}
	}
}

func ExampleXDP() {
	pkt := &ruraq.XDP{Data: []byte("ruraq-xdp")}
	var prefix [5]byte
	_, _ = pkt.ReadAt(prefix[:], 0)
	fmt.Println(string(prefix[:]), len(pkt.Bytes()))
	// Output: ruraq 9
}

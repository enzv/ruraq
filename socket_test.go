// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq_test

import (
	"bytes"
	"fmt"
	"net/netip"
	"testing"

	ruraq "ruraq.dev"
)

func TestSockAddrNativeRoundTrip(t *testing.T) {
	var sa ruraq.SockAddr
	for _, want := range []netip.AddrPort{
		netip.MustParseAddrPort("192.0.2.10:8080"),
		netip.MustParseAddrPort("[2001:db8::1]:443"),
	} {
		if err := sa.SetAddrPort(want); err != nil {
			t.Fatalf("SetAddrPort(%v): %v", want, err)
		}
		if got := sa.AddrPort(); got != want {
			t.Fatalf("AddrPort() = %v, want %v", got, want)
		}
	}
	sa.BypassCap()
}

func TestSockOptNativeRoundTrip(t *testing.T) {
	var opt ruraq.SockOpt
	val := []byte{1, 2, 3, 4}
	if err := opt.SetBytes(val); err != nil {
		t.Fatalf("SetBytes: %v", err)
	}
	if got := opt.Bytes(); len(got) != len(val) || !bytes.Equal(got, val) {
		t.Fatalf("Bytes() = %v (len %d), want %v (len %d)", got, len(got), val, len(val))
	}
	if err := opt.SetRetVal(-1); err != nil {
		t.Fatalf("SetRetVal: %v", err)
	}
	if got := opt.RetVal(); got != -1 {
		t.Fatalf("RetVal() = %d, want -1", got)
	}
	var buf [4]byte
	if err := opt.SockOpt(1, 2, buf[:]); err != nil {
		t.Fatalf("SockOpt.SockOpt: %v", err)
	}
	if err := opt.SetSockOpt(1, 2, buf[:]); err != nil {
		t.Fatalf("SockOpt.SetSockOpt: %v", err)
	}
	if got := opt.NetnsCookie(); got != 0 {
		t.Fatalf("SockOpt.NetnsCookie() = %d, want 0", got)
	}

	var sk ruraq.Sock
	if got := sk.NetnsCookie(); got != 0 {
		t.Fatalf("Sock.NetnsCookie() = %d, want 0", got)
	}
	var sa ruraq.SockAddr
	if got := sa.NetnsCookie(); got != 0 {
		t.Fatalf("SockAddr.NetnsCookie() = %d, want 0", got)
	}
	var ops ruraq.SockOps
	if err := ops.SockOpt(6, 1, buf[:]); err != nil {
		t.Fatalf("SockOps.SockOpt: %v", err)
	}
	if err := ops.SetSockOpt(6, 1, buf[:]); err != nil {
		t.Fatalf("SockOps.SetSockOpt: %v", err)
	}
	if got := ops.NetnsCookie(); got != 0 {
		t.Fatalf("SockOps.NetnsCookie() = %d, want 0", got)
	}
}

func ExampleSockAddr() {
	var sa ruraq.SockAddr
	_ = sa.SetAddrPort(netip.MustParseAddrPort("192.0.2.1:80"))
	fmt.Println(sa.AddrPort())
	// Output: 192.0.2.1:80
}

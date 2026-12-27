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
	var sk ruraq.Sock
	var sa ruraq.SockAddr
	var ops ruraq.SockOps
	for _, fn := range []func(){
		func() { _ = opt.SockOpt(1, 2, buf[:]) },
		func() { _ = opt.SetSockOpt(1, 2, buf[:]) },
		func() { _ = opt.NetnsCookie() },
		func() { _ = sk.NetnsCookie() },
		func() { _ = sa.NetnsCookie() },
		func() { _ = ops.SockOpt(6, 1, buf[:]) },
		func() { _ = ops.SetSockOpt(6, 1, buf[:]) },
		func() { _ = ops.NetnsCookie() },
	} {
		func() {
			defer func() {
				if recover() == nil {
					t.Fatal("kernel-only socket method did not panic on host execution")
				}
			}()
			fn()
		}()
	}
}

func ExampleSockAddr() {
	var sa ruraq.SockAddr
	_ = sa.SetAddrPort(netip.MustParseAddrPort("192.0.2.1:80"))
	fmt.Println(sa.AddrPort())
	// Output: 192.0.2.1:80
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"bytes"
	"net/netip"
	"testing"

	"golang.org/x/sys/unix"
)

func TestPacketBytesNativeView(t *testing.T) {
	data := []byte{1, 2, 3, 4}
	xdp := XDP{Data: data}
	if got := xdp.Bytes(); &got[0] != &data[0] {
		t.Fatal("XDP.Bytes did not return the backing packet buffer")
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

	var tc TC
	tc.Data = data
	if got := tc.Bytes(); &got[0] != &data[0] {
		t.Fatal("TC.Bytes did not return the backing packet buffer")
	}
	var readOnly SocketFilter
	readOnly.Data = data
	if got := readOnly.Bytes(); &got[0] != &data[0] {
		t.Fatal("read-only Bytes did not return the backing packet buffer")
	}
}

func TestNativeContextAndProgramArray(t *testing.T) {
	comm := Comm{'w', 'o', 'r', 'k', 0, 'x'}
	ctx := SockAddr{
		taskContext:  taskContext{CommValue: comm},
		sockAddrMeta: sockAddrMeta{family: unix.AF_INET6},
		addr6:        netip.MustParseAddr("2001:db8::1").As16(),
		portValue:    443,
	}
	name, err := ctx.Comm()
	if err != nil {
		t.Fatalf("Comm(): %v", err)
	}
	if got, want := name.String(), "work"; got != want {
		t.Fatalf("Comm() string = %q, want %q", got, want)
	}
	if got, want := ctx.AddrPort(), netip.MustParseAddrPort("[2001:db8::1]:443"); got != want {
		t.Fatalf("AddrPort() = %v, want %v", got, want)
	}

	var stages [1]func(*XDP) XDPAction
	stages[0] = func(*XDP) XDPAction { return XDPDrop }
	if got := stages[0](&XDP{}); got != XDPDrop {
		t.Fatalf("native program array dispatch = %v, want %v", got, XDPDrop)
	}
}

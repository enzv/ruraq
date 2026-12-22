// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"bytes"
	"net/netip"
	"testing"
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
		taskContext:  taskContext{PIDValue: 17, TIDValue: 23, UIDValue: 31, GIDValue: 37, CommValue: comm},
		sockAddrMeta: sockAddrMeta{family: SockFamilyInet6},
		addr6:        netip.MustParseAddr("2001:db8::1").As16(),
		portValue:    443,
	}
	if ctx.PID() != 17 || ctx.TID() != 23 || ctx.UID() != 31 || ctx.GID() != 37 {
		t.Fatal("task context did not preserve its native backing values")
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
	if ctx.Port() != 443 || ctx.Addr() != netip.MustParseAddr("2001:db8::1") {
		t.Fatal("socket address accessors did not preserve host-order values")
	}

	stages := make(ProgramArray[func(*XDP) XDPAction], 1)
	stages[0] = func(*XDP) XDPAction { return XDPDrop }
	if got := stages[0](&XDP{}); got != XDPDrop {
		t.Fatalf("native ProgramArray dispatch = %v, want %v", got, XDPDrop)
	}
}

func TestNativeArrayLookupAndUpdate(t *testing.T) {
	values := Array[int]{10, 20}
	if got := values.Lookup(1); got == nil || *got != 20 {
		t.Fatalf("Lookup(1) = %v, want pointer to 20", got)
	}
	if got := values.Lookup(2); got != nil {
		t.Fatalf("Lookup(2) = %v, want nil", got)
	}
	if !values.Update(1, 42) || values[1] != 42 {
		t.Fatalf("Update(1, 42) = false or left value %d", values[1])
	}
	if values.Update(2, 7) {
		t.Fatal("Update(2, 7) succeeded out of range")
	}
}

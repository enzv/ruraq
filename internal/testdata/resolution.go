// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"errors"
	"io"
	"math/bits"
	"net/http"
	"net/netip"
	"strings"
	"syscall"

	"ruraq.dev"
)

func ResolutionTrimBounded(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	got := strings.TrimPrefix(string(buf[:]), "rq:")
	if got == "ok123" {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func ResolutionEdgesAdd32(p *ruraq.XDP) ruraq.XDPAction {
	n := uint32(len(p.Bytes()))
	sum, carry := bits.Add32(n, 1, 0)
	if sum+carry == 0 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

type resolutionCounter struct {
	n uint32
}

func (c *resolutionCounter) bump(delta uint32) uint32 {
	c.n += delta
	return c.n
}

func resolutionWriteDeferred(dst *[4]byte, v uint32) {
	binary.LittleEndian.PutUint32(dst[:], v)
}

func ResolutionEffects(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}
	var c resolutionCounter
	var out [4]byte
	first := c.bump(1)
	defer resolutionWriteDeferred(&out, first)
	second := c.bump(uint32(len(pkt)))
	binary.LittleEndian.PutUint32(pkt[0:4], first)
	binary.LittleEndian.PutUint32(pkt[4:8], second)
	return ruraq.XDPPass
}

var resolutionLeaked []byte

type resolutionSafeWriter struct{ total int }

func (w *resolutionSafeWriter) Write(p []byte) (int, error) {
	w.total += len(p)
	return len(p), nil
}

type resolutionRetainingWriter struct{}

func (w *resolutionRetainingWriter) Write(p []byte) (int, error) {
	resolutionLeaked = p
	return len(p), nil
}

func resolutionWriteThrough(w io.Writer) int {
	var buf [4]byte
	buf[0] = 1
	n, _ := w.Write(buf[:])
	return n
}

func ResolutionEscapeSafe(p *ruraq.XDP) ruraq.XDPAction {
	var w resolutionSafeWriter
	if resolutionWriteThrough(&w) == 4 && w.total == 4 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func ResolutionEscapeRetaining(p *ruraq.XDP) ruraq.XDPAction {
	var w resolutionRetainingWriter
	if resolutionWriteThrough(&w) == 4 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func ResolutionEscapeMixed(p *ruraq.XDP) ruraq.XDPAction {
	var safe resolutionSafeWriter
	var retain resolutionRetainingWriter
	var w io.Writer = &safe
	if len(p.Bytes()) > 64 {
		w = &retain
	}
	var buf [4]byte
	buf[0] = 1
	if n, _ := w.Write(buf[:]); n == 4 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

type resolutionTypedErr struct{}

func (*resolutionTypedErr) Error() string { return "typed" }

func resolutionCheckErr(n int) error {
	if n == 0 {
		return nil
	}
	return syscall.EPERM
}

func resolutionCheckTypedNil(n int) error {
	if n == 0 {
		var p *resolutionTypedErr
		return p
	}
	return syscall.EPERM
}

func ResolutionTypedNil(p *ruraq.XDP) ruraq.XDPAction {
	err := resolutionCheckErr(len(p.Bytes()))
	if err == nil {
		return ruraq.XDPPass
	}
	if errors.Is(err, syscall.EPERM) {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

func ResolutionTypedNilRejected(p *ruraq.XDP) ruraq.XDPAction {
	err := resolutionCheckTypedNil(len(p.Bytes()))
	if err == nil {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func ResolutionUnprovableStringSlice(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	s := string(buf[:])
	n := int(pkt[8])
	// Unprovable: n is not guarded by n <= len(s) before slicing.
	sub := s[n:]
	if len(sub) > 0 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func ResolutionAdd32Parity(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}
	x := binary.LittleEndian.Uint32(pkt[0:4])
	y := binary.LittleEndian.Uint32(pkt[4:8])
	c := binary.LittleEndian.Uint32(pkt[8:12]) & 1
	sum, out := bits.Add32(x, y, c)
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	binary.LittleEndian.PutUint32(pkt[4:8], out)
	return ruraq.XDPPass
}

func ResolutionStringVectors(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
	}
	inLen := int(pkt[0])
	if inLen > 8 {
		return ruraq.XDPDrop
	}
	prefLen := int(pkt[1])
	if prefLen > 4 {
		return ruraq.XDPDrop
	}
	inBuf := [8]byte{pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7], pkt[8], pkt[9]}
	prefBuf := [4]byte{pkt[10], pkt[11], pkt[12], pkt[13]}
	s := string(inBuf[:inLen])
	prefix := string(prefBuf[:prefLen])
	trimmed := strings.TrimPrefix(s, prefix)
	pkt[14] = byte(len(trimmed))
	if len(trimmed) > 0 {
		pkt[15] = trimmed[0]
	} else {
		pkt[15] = 0
	}
	return ruraq.XDPPass
}

func resolutionSharedAdd(x uint32) uint32 {
	sum, carry := bits.Add32(x, 1, 0)
	return sum + carry
}

func ResolutionContextXDP(p *ruraq.XDP) ruraq.XDPAction {
	if resolutionSharedAdd(uint32(len(p.Bytes()))) > 0 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func ResolutionContextTC(p *ruraq.TC) ruraq.TCAction {
	if resolutionSharedAdd(uint32(len(p.Bytes()))) > 0 {
		return ruraq.TCOK
	}
	return ruraq.TCShot
}

// XDP hook cannot call DialUDP (sleepable/syscall only); must be rejected by
// mandatory boundary contract and never fall back to host panic stub.
func ResolutionBadXDPBoundary(p *ruraq.XDP) ruraq.XDPAction {
	sock, err := ruraq.DialUDP(netip.MustParseAddrPort("127.0.0.1:9999"))
	if err != nil {
		return ruraq.XDPDrop
	}
	_ = sock.Close()
	return ruraq.XDPPass
}

// Unreachable incompatible function in the same package must not block compilation.
func resolutionUnreachableHTTP() {
	_ = http.ListenAndServe(":0", nil)
}

func ResolutionReachableOnly(p *ruraq.XDP) ruraq.XDPAction {
	if len(p.Bytes()) < 14 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPPass
}

func ResolutionValidView(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	if len(pkt) < 14 {
		return ruraq.XDPDrop
	}
	if pkt[0] == 0x45 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func ResolutionInvalidatedView(p *ruraq.XDP) ruraq.XDPAction {
	pkt := p.Bytes()
	if len(pkt) < 14 {
		return ruraq.XDPDrop
	}
	_ = p.AdjustHead(2)
	if pkt[0] == 0x45 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

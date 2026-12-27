// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures
import (
	"encoding/binary"
	"iter"
	"math"
	"ruraq.dev"
	"errors"
	"io"
	"math/bits"
	"net"
	"net/http"
	"net/netip"
	"strings"
	"syscall"
)

type OracleHeader struct {
	Kind  uint16
	Flags uint8
	Pad   uint8
	Seq   uint32
}

type OracleRecord struct {
	Hdr OracleHeader
	Acc uint64
	Tag uint32
}

var (
	OracleArray [8]uint64
	OracleHash  = make(map[uint32]uint64, 16)
)

func OracleInt32ArithBitwise(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 28 {
		return ruraq.Drop
	}
	a := binary.LittleEndian.Uint32(pkt[0:4])
	b := binary.LittleEndian.Uint32(pkt[4:8])
	shift := pkt[8] & 31

	sum := a + b
	diff := a - b
	prod := a * b
	bitmix := (a & b) ^ (a | b) ^ (a << shift) ^ (b >> shift)

	sa, sb := int32(a), int32(b)
	arsh := uint32(sa >> shift)
	var sdiv, smod uint32
	if sb != 0 && !(sa == -1<<31 && sb == -1) {
		sdiv = uint32(sa / sb)
		smod = uint32(sa % sb)
	}

	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	binary.LittleEndian.PutUint32(pkt[4:8], diff)
	binary.LittleEndian.PutUint32(pkt[8:12], prod)
	binary.LittleEndian.PutUint32(pkt[12:16], bitmix)
	binary.LittleEndian.PutUint32(pkt[16:20], arsh)
	binary.LittleEndian.PutUint32(pkt[20:24], sdiv)
	binary.LittleEndian.PutUint32(pkt[24:28], smod)
	if (sum^bitmix)&1 == 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func OracleInt64ArithBitwise(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 48 {
		return ruraq.Drop
	}
	a := binary.LittleEndian.Uint64(pkt[0:8])
	b := binary.LittleEndian.Uint64(pkt[8:16])
	shift := pkt[16] & 63

	sum := a + b
	diff := a - b
	prod := a * b
	bitmix := (a & b) ^ (a | b) ^ (a << shift) ^ (b >> shift) ^ uint64(int64(a)>>shift)
	var udiv, umod uint64
	if b != 0 {
		udiv = a / b
		umod = a % b
	}

	binary.LittleEndian.PutUint64(pkt[0:8], sum)
	binary.LittleEndian.PutUint64(pkt[8:16], diff)
	binary.LittleEndian.PutUint64(pkt[16:24], prod)
	binary.LittleEndian.PutUint64(pkt[24:32], bitmix)
	binary.LittleEndian.PutUint64(pkt[32:40], udiv)
	binary.LittleEndian.PutUint64(pkt[40:48], umod)
	return ruraq.Pass
}

func OracleFloat32Ops(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	a := math.Float32frombits(binary.LittleEndian.Uint32(pkt[0:4]))
	b := math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8]))

	add := a + b
	sub := a - b
	mul := a * b
	div := a / b
	neg := -a

	var flags uint32
	if a < b {
		flags |= 1
	}
	if a == b {
		flags |= 2
	}
	if a > b {
		flags |= 4
	}
	if a <= b {
		flags |= 8
	}

	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(add))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(sub))
	binary.LittleEndian.PutUint32(pkt[8:12], math.Float32bits(mul))
	binary.LittleEndian.PutUint32(pkt[12:16], math.Float32bits(div))
	binary.LittleEndian.PutUint32(pkt[16:20], math.Float32bits(neg))
	binary.LittleEndian.PutUint32(pkt[20:24], flags)
	return ruraq.Pass
}

func OracleFloat64Ops(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 48 {
		return ruraq.Drop
	}
	a := math.Float64frombits(binary.LittleEndian.Uint64(pkt[0:8]))
	b := math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16]))

	add := a + b
	sub := a - b
	mul := a * b
	div := a / b
	neg := -a

	var flags uint64
	if a < b {
		flags |= 1
	}
	if a == b {
		flags |= 2
	}
	if a > b {
		flags |= 4
	}
	if a <= b {
		flags |= 8
	}

	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(add))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(sub))
	binary.LittleEndian.PutUint64(pkt[16:24], math.Float64bits(mul))
	binary.LittleEndian.PutUint64(pkt[24:32], math.Float64bits(div))
	binary.LittleEndian.PutUint64(pkt[32:40], math.Float64bits(neg))
	binary.LittleEndian.PutUint64(pkt[40:48], flags)
	return ruraq.Pass
}

func OracleComplexOps(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 64 {
		return ruraq.Drop
	}
	c1 := complex(
		math.Float32frombits(binary.LittleEndian.Uint32(pkt[0:4])),
		math.Float32frombits(binary.LittleEndian.Uint32(pkt[4:8])),
	)
	c2 := complex(
		math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12])),
		math.Float32frombits(binary.LittleEndian.Uint32(pkt[12:16])),
	)
	z1 := complex(
		math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24])),
		math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32])),
	)
	z2 := complex(
		math.Float64frombits(binary.LittleEndian.Uint64(pkt[32:40])),
		math.Float64frombits(binary.LittleEndian.Uint64(pkt[40:48])),
	)

	csum := c1 + c2
	cprod := c1 * c2
	zdiff := z1 - z2
	zprod := z1 * z2

	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(real(csum)))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(imag(csum)))
	binary.LittleEndian.PutUint32(pkt[8:12], math.Float32bits(real(cprod)))
	binary.LittleEndian.PutUint32(pkt[12:16], math.Float32bits(imag(cprod)))
	binary.LittleEndian.PutUint64(pkt[16:24], math.Float64bits(real(zdiff)))
	binary.LittleEndian.PutUint64(pkt[24:32], math.Float64bits(imag(zdiff)))
	binary.LittleEndian.PutUint64(pkt[32:40], math.Float64bits(real(zprod)))
	binary.LittleEndian.PutUint64(pkt[40:48], math.Float64bits(imag(zprod)))
	return ruraq.Pass
}

func OracleXDPPacketMutate(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.Drop
	}
	ethType := binary.BigEndian.Uint16(pkt[12:14])
	seq := binary.LittleEndian.Uint32(pkt[16:20])
	flags := pkt[14]

	var hdr [16]byte
	copy(hdr[:], pkt[:16])
	var fold uint32
	for i := 0; i < 16; i++ {
		fold = (fold << 3) ^ (fold >> 5) ^ uint32(hdr[i])
	}

	binary.BigEndian.PutUint16(pkt[12:14], ethType^0x00ff)
	binary.LittleEndian.PutUint32(pkt[16:20], seq+fold)
	binary.LittleEndian.PutUint32(pkt[20:24], fold)
	pkt[15] = flags ^ 0x5a

	if flags&0x80 != 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func OracleStringsAndSlices(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.Drop
	}
	var buf [16]byte
	copy(buf[:], pkt[:16])
	head := buf[0:4]
	tail := buf[4:16]

	var tag uint32
	if string(head) == "GET " {
		tag = 1
	} else if string(head) == "POST" {
		tag = 2
	} else if string(head) == "HTTP" {
		tag = 3
	}

	var rev [12]byte
	var sum uint32
	for i := 0; i < len(tail); i++ {
		sum += uint32(tail[i]) * uint32(i+1)
		rev[i] = tail[len(tail)-1-i]
	}
	copy(pkt[16:28], rev[:])
	binary.LittleEndian.PutUint32(pkt[28:32], sum^(tag<<24))
	return ruraq.Pass
}

func transformOracleRecord(rec OracleRecord, delta uint32) OracleRecord {
	rec.Hdr.Seq += delta
	rec.Acc += uint64(rec.Hdr.Kind) + uint64(rec.Hdr.Seq)
	rec.Tag ^= uint32(rec.Acc) ^ uint32(rec.Hdr.Flags)
	return rec
}

func OracleStructs(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	rec := OracleRecord{
		Hdr: OracleHeader{
			Kind:  binary.LittleEndian.Uint16(pkt[0:2]),
			Flags: pkt[2],
			Pad:   pkt[3],
			Seq:   binary.LittleEndian.Uint32(pkt[4:8]),
		},
		Acc: binary.LittleEndian.Uint64(pkt[8:16]),
		Tag: binary.LittleEndian.Uint32(pkt[16:20]),
	}
	delta := binary.LittleEndian.Uint32(pkt[20:24])
	out := transformOracleRecord(rec, delta)

	binary.LittleEndian.PutUint16(pkt[0:2], out.Hdr.Kind)
	pkt[2] = out.Hdr.Flags
	pkt[3] = out.Hdr.Pad
	binary.LittleEndian.PutUint32(pkt[4:8], out.Hdr.Seq)
	binary.LittleEndian.PutUint64(pkt[8:16], out.Acc)
	binary.LittleEndian.PutUint32(pkt[16:20], out.Tag)
	return ruraq.Pass
}

func OracleSimulatedBPFMaps(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.Drop
	}
	key := binary.LittleEndian.Uint32(pkt[0:4])
	idx := binary.LittleEndian.Uint32(pkt[4:8]) & 7
	delta := binary.LittleEndian.Uint64(pkt[8:16])

	prev, ok := OracleHash[key]
	next := prev + delta
	OracleHash[key] = next
	arrVal := prev ^ delta ^ uint64(idx)
	OracleArray[idx] = arrVal

	var found uint32
	if ok {
		found = 1
	}
	binary.LittleEndian.PutUint64(pkt[0:8], prev)
	binary.LittleEndian.PutUint64(pkt[8:16], next)
	binary.LittleEndian.PutUint64(pkt[16:24], OracleArray[idx])
	binary.LittleEndian.PutUint32(pkt[24:28], found)
	return ruraq.Pass
}

func oracleSeqU32(start, step, count uint32) iter.Seq[uint32] {
	return func(yield func(uint32) bool) {
		val := start
		for i := uint32(0); i < count && i < 16; i++ {
			if !yield(val) {
				return
			}
			val += step
		}
	}
}

func oracleSeq2Pairs(base, count uint32) iter.Seq2[uint32, uint32] {
	return func(yield func(uint32, uint32) bool) {
		for i := uint32(0); i < count && i < 12; i++ {
			if !yield(i, base^((i+1)*0x11)) {
				return
			}
		}
	}
}

func OracleIterSeqEarlyBreak(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.Drop
	}
	start := binary.LittleEndian.Uint32(pkt[0:4])
	step := binary.LittleEndian.Uint32(pkt[4:8]) & 0xff
	limit := binary.LittleEndian.Uint32(pkt[8:12])
	stopIdx := binary.LittleEndian.Uint32(pkt[12:16]) & 7

	var seqSum, seqCount uint32
	for v := range oracleSeqU32(start, step, 12) {
		seqSum += v
		seqCount++
		if seqSum >= limit && seqCount >= 2 {
			break
		}
	}

	var seq2Acc, seq2LastK uint32
	for k, v := range oracleSeq2Pairs(start, 10) {
		seq2Acc = (seq2Acc << 3) ^ (seq2Acc >> 5) ^ (v + k*13)
		seq2LastK = k
		if k == stopIdx {
			break
		}
	}

	binary.LittleEndian.PutUint32(pkt[16:20], seqSum)
	binary.LittleEndian.PutUint32(pkt[20:24], seqCount)
	binary.LittleEndian.PutUint32(pkt[24:28], seq2Acc)
	binary.LittleEndian.PutUint32(pkt[28:32], seq2LastK)
	if (seqSum^seq2Acc)&1 == 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func oracleLoopDeferHelper(seed, step, stopAt uint32) (acc uint32) {
	acc = seed ^ 0x5a5a
	for i := uint32(0); i < 6; i++ {
		if i == stopAt {
			break
		}
		captured := seed + i*step
		defer func(k, v uint32) {
			acc = acc*31 + k*7 + v
		}(i, captured)
	}
	acc += 3
	return acc
}

func OracleDeferBoundedLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	seed := binary.LittleEndian.Uint32(pkt[0:4])
	step := binary.LittleEndian.Uint32(pkt[4:8])
	stopAt := binary.LittleEndian.Uint32(pkt[8:12]) & 7

	res1 := oracleLoopDeferHelper(seed, step, stopAt)
	res2 := oracleLoopDeferHelper(seed^0xff, step+1, 6)

	binary.LittleEndian.PutUint32(pkt[12:16], res1)
	binary.LittleEndian.PutUint32(pkt[16:20], res2)
	binary.LittleEndian.PutUint32(pkt[20:24], res1^res2)
	return ruraq.Pass
}

func oracleNamedReturnHelper(a, b, mode uint32) (res uint64) {
	scale := uint64(2)
	defer func(snap uint64) {
		res += snap + scale
	}(uint64(a))
	if mode&1 != 0 {
		defer func() {
			res = res*3 + uint64(b)
		}()
	}
	defer func() {
		res ^= uint64(a) << 8
	}()
	scale = uint64(b&15) + 5
	res = uint64(a)*7 + uint64(b)
	return
}

func OracleDeferNamedReturn(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	a := binary.LittleEndian.Uint32(pkt[0:4])
	b := binary.LittleEndian.Uint32(pkt[4:8])
	mode := binary.LittleEndian.Uint32(pkt[8:12])

	out := oracleNamedReturnHelper(a, b, mode)
	binary.LittleEndian.PutUint64(pkt[12:20], out)
	binary.LittleEndian.PutUint32(pkt[20:24], uint32(out^(out>>32)))
	if out&1 == 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ResolutionTrimBounded(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	got := strings.TrimPrefix(string(buf[:]), "rq:")
	if got == "ok123" {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ResolutionEdgesAdd32(p *ruraq.XDP) ruraq.Verdict {
	n := uint32(len(p.Bytes()))
	sum, carry := bits.Add32(n, 1, 0)
	if sum+carry == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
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

func ResolutionEffects(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	var c resolutionCounter
	var out [4]byte
	first := c.bump(1)
	defer resolutionWriteDeferred(&out, first)
	second := c.bump(uint32(len(pkt)))
	binary.LittleEndian.PutUint32(pkt[0:4], first)
	binary.LittleEndian.PutUint32(pkt[4:8], second)
	return ruraq.Pass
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

func ResolutionEscapeSafe(p *ruraq.XDP) ruraq.Verdict {
	var w resolutionSafeWriter
	if resolutionWriteThrough(&w) == 4 && w.total == 4 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ResolutionEscapeRetaining(p *ruraq.XDP) ruraq.Verdict {
	var w resolutionRetainingWriter
	if resolutionWriteThrough(&w) == 4 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ResolutionEscapeMixed(p *ruraq.XDP) ruraq.Verdict {
	var safe resolutionSafeWriter
	var retain resolutionRetainingWriter
	var w io.Writer = &safe
	if len(p.Bytes()) > 64 {
		w = &retain
	}
	var buf [4]byte
	buf[0] = 1
	if n, _ := w.Write(buf[:]); n == 4 {
		return ruraq.Pass
	}
	return ruraq.Drop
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

func ResolutionTypedNil(p *ruraq.XDP) ruraq.Verdict {
	err := resolutionCheckErr(len(p.Bytes()))
	if err == nil {
		return ruraq.Pass
	}
	if errors.Is(err, syscall.EPERM) {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func ResolutionTypedNilRejected(p *ruraq.XDP) ruraq.Verdict {
	err := resolutionCheckTypedNil(len(p.Bytes()))
	if err == nil {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ResolutionUnprovableStringSlice(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	s := string(buf[:])
	n := int(pkt[8])
	// Unprovable: n is not guarded by n <= len(s) before slicing.
	sub := s[n:]
	if len(sub) > 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ResolutionAdd32Parity(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	x := binary.LittleEndian.Uint32(pkt[0:4])
	y := binary.LittleEndian.Uint32(pkt[4:8])
	c := binary.LittleEndian.Uint32(pkt[8:12]) & 1
	sum, out := bits.Add32(x, y, c)
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	binary.LittleEndian.PutUint32(pkt[4:8], out)
	return ruraq.Pass
}

func ResolutionStringVectors(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	inLen := int(pkt[0])
	if inLen > 8 {
		return ruraq.Drop
	}
	prefLen := int(pkt[1])
	if prefLen > 4 {
		return ruraq.Drop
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
	return ruraq.Pass
}

func resolutionSharedAdd(x uint32) uint32 {
	sum, carry := bits.Add32(x, 1, 0)
	return sum + carry
}

func ResolutionContextXDP(p *ruraq.XDP) ruraq.Verdict {
	if resolutionSharedAdd(uint32(len(p.Bytes()))) > 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ResolutionContextTC(p *ruraq.TC) ruraq.Verdict {
	if resolutionSharedAdd(uint32(len(p.Bytes()))) > 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

// XDP hook cannot call net.DialUDP (sleepable/syscall only); must be rejected by
// mandatory boundary contract and never fall back to host panic stub.
func ResolutionBadXDPBoundary(p *ruraq.XDP) ruraq.Verdict {
	sock, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(netip.MustParseAddrPort("127.0.0.1:9999")))
	if err != nil {
		return ruraq.Drop
	}
	_ = sock.Close()
	return ruraq.Pass
}

// Unreachable incompatible function in the same package must not block compilation.
func resolutionUnreachableHTTP() {
	_ = http.ListenAndServe(":0", nil)
}

func ResolutionReachableOnly(p *ruraq.XDP) ruraq.Verdict {
	if len(p.Bytes()) < 14 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func ResolutionValidView(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 14 {
		return ruraq.Drop
	}
	if pkt[0] == 0x45 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ResolutionInvalidatedView(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 14 {
		return ruraq.Drop
	}
	_ = p.AdjustHead(2)
	if pkt[0] == 0x45 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

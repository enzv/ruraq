// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"bytes"
	"cmp"
	"context"
	"crypto/fips140"
	"crypto/subtle"
	"encoding/ascii85"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"go/token"
	"golang.org/x/sys/unix"
	"hash"
	"hash/fnv"
	"image"
	"io"
	"log/slog"
	"math/bits"
	"net/netip"
	"path"
	"reflect"
	"ruraq.dev"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
	"unicode"
	"unicode/utf8"
	"weak"
)

type packetBufWriter struct {
	buf *[136]byte
	n   int
}

func (w *packetBufWriter) Write(p []byte) (int, error) {
	n := 0
	for i := 0; i < len(p); i++ {
		idx := w.n
		if idx < 0 || idx >= len(w.buf) {
			break
		}
		w.buf[idx] = p[i]
		w.n = idx + 1
		n++
	}
	return n, nil
}

func StdlibSlogJSONEmpty(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	handler := slog.NewJSONHandler(&w, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelInfo, "event", 0)
	if err := handler.Handle(nil, r); err != nil {
		return ruraq.Drop
	}
	copy(pkt[:128], out[:128])
	return ruraq.Pass
}

func StdlibSlogTextEmpty(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	handler := slog.NewTextHandler(&w, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelWarn, "event", 0)
	if err := handler.Handle(nil, r); err != nil {
		return ruraq.Drop
	}
	copy(pkt[:128], out[:128])
	return ruraq.Pass
}

func StdlibSlogJSONUint(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	handler := slog.NewJSONHandler(&w, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelInfo, "req", 0)
	r.AddAttrs(slog.Uint64("uid", uint64(pkt[1])))
	if err := handler.Handle(nil, r); err != nil {
		return ruraq.Drop
	}
	copy(pkt[:128], out[:128])
	return ruraq.Pass
}

func StdlibSlogJSONBool(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	handler := slog.NewJSONHandler(&w, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelInfo, "req", 0)
	r.AddAttrs(slog.Bool("ok", pkt[2] != 0))
	if err := handler.Handle(nil, r); err != nil {
		return ruraq.Drop
	}
	copy(pkt[:128], out[:128])
	return ruraq.Pass
}

func StdlibSlogJSONStrings(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	handler := slog.NewJSONHandler(&w, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelInfo, "req", 0)
	r.AddAttrs(
		slog.Duration("lat", time.Duration(pkt[3])*time.Millisecond),
		slog.String("msg2", "a\"b\ncé"),
	)
	if err := handler.Handle(nil, r); err != nil {
		return ruraq.Drop
	}
	copy(pkt[:128], out[:128])
	return ruraq.Pass
}

func StdlibSlogTextBool(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	handler := slog.NewTextHandler(&w, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelWarn, "req", 0)
	r.AddAttrs(slog.Bool("ok", pkt[2] != 0))
	if err := handler.Handle(nil, r); err != nil {
		return ruraq.Drop
	}
	copy(pkt[:128], out[:128])
	return ruraq.Pass
}

func StdlibSlogTextQuoted(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	handler := slog.NewTextHandler(&w, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelWarn, "req", 0)
	r.AddAttrs(
		slog.String("msg2", "a b=c"),
	)
	if err := handler.Handle(nil, r); err != nil {
		return ruraq.Drop
	}
	copy(pkt[:128], out[:128])
	return ruraq.Pass
}

func StdlibSlogJSONLevelFilter(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	h := slog.NewJSONHandler(&w, &slog.HandlerOptions{Level: slog.LevelError})
	if h.Enabled(nil, slog.LevelInfo) {
		r := slog.NewRecord(time.Time{}, slog.LevelInfo, "skip", 0)
		if err := h.Handle(nil, r); err != nil {
			return ruraq.Drop
		}
	}
	if h.Enabled(nil, slog.LevelError) {
		r := slog.NewRecord(time.Time{}, slog.LevelError, "keep", 0)
		r.AddAttrs(slog.Int("code", int(pkt[0])))
		if err := h.Handle(nil, r); err != nil {
			return ruraq.Drop
		}
	}
	copy(pkt[:128], out[:128])
	return ruraq.Pass
}

func StdlibSlogTextLevelFilter(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	h := slog.NewTextHandler(&w, &slog.HandlerOptions{Level: slog.LevelWarn})
	if h.Enabled(nil, slog.LevelDebug) {
		r := slog.NewRecord(time.Time{}, slog.LevelDebug, "skip", 0)
		if err := h.Handle(nil, r); err != nil {
			return ruraq.Drop
		}
	}
	if h.Enabled(nil, slog.LevelWarn) {
		r := slog.NewRecord(time.Time{}, slog.LevelWarn, "keep", 0)
		r.AddAttrs(slog.Int("code", int(pkt[0])))
		if err := h.Handle(nil, r); err != nil {
			return ruraq.Drop
		}
	}
	copy(pkt[:128], out[:128])
	return ruraq.Pass
}

func StdlibBytesEqual(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	left := [5]byte{'A', 0, 0x7f, 0x80, 0xff}
	right := [4]byte{0, 0x7f, 0x80, 0xff}
	if binary.LittleEndian.Uint32(pkt[0:4]) != 0 {
		right[2]++
	}
	result := uint32(0)
	if bytes.Equal(left[1:], right[:]) {
		result = 1
	}
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
}

func StdlibBytesCompare(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	leftBacking := [4]byte{'a', 0, 'b', 'c'}
	rightBacking := [4]byte{'a', 0, 'b', 'c'}
	left := leftBacking[:]
	right := rightBacking[:]
	switch binary.LittleEndian.Uint32(pkt[0:4]) {
	case 1:
		left[3] = 'd'
	case 2:
		left[3] = 'b'
	case 3:
		left = left[:3]
	case 4:
		right = right[:3]
	}
	result := int32(bytes.Compare(left, right))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(result))
	return ruraq.Pass
}

func StdlibBytesNilEmpty(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	var nilBytes []byte
	emptyBacking := [1]byte{0xff}
	empty := emptyBacking[:0]
	result := uint32(0)
	if bytes.Equal(nilBytes, empty) && bytes.Compare(nilBytes, empty) == 0 {
		result = 1
	}
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
}

func StdlibBytesUppercaseOutsideSubset(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	input := []byte{'a'}
	upper := bytes.ToUpper(input)
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(upper[0]))
	return ruraq.Pass
}

func StdlibStringsBounded(ctx *ruraq.XDP) ruraq.Verdict {
	value := "ABCD"
	needle := "BC"
	if strings.HasPrefix(value, "AB") && strings.HasSuffix(value, "CD") &&
		strings.Contains(value, needle) && strings.IndexByte(value, 'C') == 2 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func StdlibStringsUnboundedParameter(needle string) bool {
	return strings.Contains("ruraq", needle)
}

func StdlibStringsComm(_ *ruraq.Tracepoint, task *ruraq.Task) {
	comm, err := task.Comm()
	if err == nil && strings.HasPrefix(unix.ByteSliceToString(comm[:]), "curl") {
		return
	}
}

func StdlibBytesCutPrefix(_ *ruraq.XDP) ruraq.Verdict {
	value := []byte{'A', 'B', 'C', 'D'}
	if after, found := bytes.CutPrefix(value, []byte{'A', 'B'}); found && len(after) == 2 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func StdlibBytesCutSuffix(_ *ruraq.XDP) ruraq.Verdict {
	value := []byte{'A', 'B', 'C', 'D'}
	if before, found := bytes.CutSuffix(value, []byte{'C', 'D'}); found && len(before) == 2 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func StdlibStringsCutPrefix(_ *ruraq.XDP) ruraq.Verdict {
	if after, found := strings.CutPrefix("ABCD", "AB"); found && len(after) == 2 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func StdlibStringsCutSuffix(_ *ruraq.XDP) ruraq.Verdict {
	if before, found := strings.CutSuffix("ABCD", "CD"); found && len(before) == 2 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func StdlibSequencesBytes(_ *ruraq.XDP) ruraq.Verdict {
	input := []byte{1, 2, 3, 0, 0}
	trimmed := input[:3]
	if len(trimmed) == 3 && bytes.HasPrefix(trimmed, []byte{1}) && bytes.HasSuffix(trimmed, []byte{3}) &&
		bytes.Contains(trimmed, []byte{1, 2}) && bytes.LastIndexByte(trimmed, 2) == 1 && bytes.IndexByte(trimmed, 3) == 2 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func StdlibSequencesSlices(_ *ruraq.XDP) ruraq.Verdict {
	values := []int16{-2, 1, 3}
	if slices.Equal(values, []int16{-2, 1, 3}) && slices.Contains(values, 1) && slices.Index(values, -2) == 0 {
		clear(values)
		if cmp.Or(values[0], min(int16(3), max(values[1], 2)), 5) == 2 {
			return ruraq.Pass
		}
	}
	return ruraq.Drop
}

func StdlibSlogScalar(packet *ruraq.XDP) ruraq.Verdict {
	slog.Info("packet dropped", "length", len(packet.Bytes()), "cpu", uint64(ruraq.CurrentCPU()))
	return ruraq.Pass
}

func StdlibSlogGroup(packet *ruraq.XDP) ruraq.Verdict {
	slog.Info("packet dropped", slog.Group("network", "length", len(packet.Bytes())))
	return ruraq.Pass
}

func StdlibSlogLogAttrs(packet *ruraq.XDP) ruraq.Verdict {
	slog.LogAttrs(nil, slog.LevelInfo, "packet dropped", slog.Int("length", len(packet.Bytes())))
	return ruraq.Pass
}

func StdlibSlogBackground(packet *ruraq.XDP) ruraq.Verdict {
	slog.LogAttrs(context.Background(), slog.LevelInfo, "packet dropped", slog.Int("length", len(packet.Bytes())))
	return ruraq.Pass
}

func StdlibSlogDynamicMessage(_ *ruraq.Tracepoint, task *ruraq.Task) {
	comm, _ := task.Comm()
	slog.Info(unix.ByteSliceToString(comm[:]))
}

func StdlibSlogDynamicKey(_ *ruraq.Tracepoint, task *ruraq.Task) {
	comm, _ := task.Comm()
	slog.Info("event", unix.ByteSliceToString(comm[:]), uint32(1))
}

func StdlibSlogUnbalanced(_ *ruraq.XDP) ruraq.Verdict {
	slog.Info("event", "key")
	return ruraq.Pass
}

func StdlibSlogBadContext(_ *ruraq.XDP) ruraq.Verdict {
	slog.LogAttrs(context.TODO(), slog.LevelInfo, "event")
	return ruraq.Pass
}

func StdlibSlogBadLevel(_ *ruraq.XDP) ruraq.Verdict {
	slog.LogAttrs(nil, slog.Level(ruraq.CurrentCPU()), "event")
	return ruraq.Pass
}

func StdlibSlogBadValue(_ *ruraq.XDP) ruraq.Verdict {
	var payload []byte
	slog.Info("event", "payload", payload)
	return ruraq.Pass
}

func StdlibSlogBadLogger(_ *ruraq.XDP) ruraq.Verdict {
	slog.New(nil)
	return ruraq.Pass
}

func StdlibSlogBadSetDefault(_ *ruraq.XDP) ruraq.Verdict {
	slog.SetDefault(nil)
	return ruraq.Pass
}

func StdlibSlogUnsuppressedTime(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	h := slog.NewJSONHandler(&w, nil)
	r := slog.NewRecord(time.Now(), slog.LevelInfo, "event", 0)
	if err := h.Handle(nil, r); err != nil {
		return ruraq.Drop
	}
	return ruraq.Pass
}

type stdlibSlogUnsupportedStruct struct {
	A int
	B string
}

func StdlibSlogAnyUnsupportedStruct(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	h := slog.NewJSONHandler(&w, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelInfo, "event", 0)
	r.AddAttrs(slog.Any("obj", stdlibSlogUnsupportedStruct{A: int(pkt[0]), B: "x"}))
	if err := h.Handle(nil, r); err != nil {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func StdlibSlogUnboundedString(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 128 {
		return ruraq.Drop
	}
	var out [136]byte
	w := packetBufWriter{buf: &out}
	h := slog.NewJSONHandler(&w, nil)
	r := slog.NewRecord(time.Time{}, slog.LevelInfo, "event", 0)
	r.AddAttrs(slog.String("huge", stdlibSlogPayload1024))
	if err := h.Handle(nil, r); err != nil {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func StdlibSlogBadFormattedPrint(_ *ruraq.XDP) ruraq.Verdict {
	fmt.Printf("packet length=%d", 64)
	return ruraq.Pass
}

const stdlibSlogPayload16 = "0123456789abcdef"

const stdlibSlogPayload256 = stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16

const stdlibSlogPayload1024 = stdlibSlogPayload256 + stdlibSlogPayload256 + stdlibSlogPayload256 + stdlibSlogPayload256

const stdlibSlogPayload2048 = stdlibSlogPayload1024 + stdlibSlogPayload1024

func StdlibSlogOversized(_ *ruraq.XDP) ruraq.Verdict {
	slog.Info("oversized record", "first", stdlibSlogPayload2048, "second", stdlibSlogPayload2048)
	return ruraq.Pass
}

type stdlibSlogLockedValue struct {
	mu sync.Mutex
}

var slogLocks = make(map[uint32]*stdlibSlogLockedValue, 4)

func StdlibSlogUnderSpinLock(_ *ruraq.XDP) ruraq.Verdict {
	value, ok := slogLocks[0]
	if !ok {
		return ruraq.Drop
	}
	value.mu.Lock()
	slog.Info("locked")
	value.mu.Unlock()
	return ruraq.Pass
}

func StdlibSlogAllAttributeKinds(_ *ruraq.Tracepoint, task *ruraq.Task) {
	comm, _ := task.Comm()
	slog.Info("attributes",
		slog.Bool("enabled", true),
		slog.Int("count", 3),
		slog.Int64("signed", -4),
		slog.Uint64("unsigned", 5),
		slog.String("comm", unix.ByteSliceToString(comm[:])),
		slog.Duration("elapsed", time.Second),
		slog.Any("command", comm),
	)
}

func StdlibAuditSlicesEqualCompare(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	left := [4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}
	right := [4]byte{pkt[4], pkt[5], pkt[6], pkt[7]}
	var eq uint32
	if slices.Equal(left[:], right[:]) {
		eq = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], eq)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(int32(slices.Compare(left[:], right[:]))))
	return ruraq.Pass
}

func StdlibAuditSlicesContainsIndex(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	vals := [4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}
	needle := pkt[4]
	var has uint32
	if slices.Contains(vals[:], needle) {
		has = 1
	}
	idx := int32(slices.Index(vals[:], needle))
	binary.LittleEndian.PutUint32(pkt[8:12], has)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(idx))
	return ruraq.Pass
}

func StdlibAuditSlicesReverse(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	vals := [4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}
	slices.Reverse(vals[:])
	pkt[0], pkt[1], pkt[2], pkt[3] = vals[0], vals[1], vals[2], vals[3]
	return ruraq.Pass
}

func StdlibAuditSlicesMinMax(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	vals := [4]uint32{
		binary.LittleEndian.Uint32(pkt[0:4]),
		binary.LittleEndian.Uint32(pkt[4:8]),
		binary.LittleEndian.Uint32(pkt[8:12]),
		binary.LittleEndian.Uint32(pkt[12:16]),
	}
	lo := slices.Min(vals[:])
	hi := slices.Max(vals[:])
	binary.LittleEndian.PutUint32(pkt[0:4], lo)
	binary.LittleEndian.PutUint32(pkt[16:20], hi)
	return ruraq.Pass
}

func StdlibAuditBytesPrefixSuffix(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	var prefix = [2]byte{'G', 'O'}
	var suffix = [2]byte{'!', '!'}
	var flags uint32
	if bytes.HasPrefix(buf[:], prefix[:]) {
		flags |= 1
	}
	if bytes.HasSuffix(buf[:], suffix[:]) {
		flags |= 2
	}
	if bytes.Equal(buf[0:2], prefix[:]) {
		flags |= 4
	}
	binary.LittleEndian.PutUint32(pkt[8:12], flags)
	return ruraq.Pass
}

func StdlibAuditBytesSearch(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	var needle = [2]byte{'G', 'O'}
	var has uint32
	if bytes.Contains(buf[:], needle[:]) {
		has = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], has)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(int32(bytes.IndexByte(buf[:], 'O')+bytes.LastIndexByte(buf[:], '!'))))
	return ruraq.Pass
}

func StdlibAuditStringsOps(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	s := string(buf[:])
	var flags uint32
	if strings.HasPrefix(s, "GO") {
		flags |= 1
	}
	if strings.HasSuffix(s, "!!") {
		flags |= 2
	}
	if strings.Contains(s, "BPF") {
		flags |= 4
	}
	binary.LittleEndian.PutUint32(pkt[8:12], flags)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(int32(strings.IndexByte(s, 'B'))))
	return ruraq.Pass
}

func StdlibAuditAtomicOps(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	var v atomic.Uint32
	v.Store(binary.LittleEndian.Uint32(pkt[0:4]))
	added := v.Add(binary.LittleEndian.Uint32(pkt[4:8]))
	swapped := v.Swap(added ^ 0x55)
	if v.CompareAndSwap(added^0x55, added+1) {
		binary.LittleEndian.PutUint32(pkt[8:12], v.Load())
	}
	binary.LittleEndian.PutUint32(pkt[12:16], swapped)
	return ruraq.Pass
}

func StdlibAuditTimeDuration(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	ms := time.Duration(binary.LittleEndian.Uint32(pkt[0:4])) * time.Millisecond
	d := ms + 250*time.Microsecond
	binary.LittleEndian.PutUint64(pkt[8:16], uint64(d))
	return ruraq.Pass
}

const (
	rodataHex16       = "0123456789abcdef"
	rodataStr17       = "0123456789abcdefX"
	rodataNonPow2_200 = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcd"
)

var (
	rodataCRC256 = [256]uint32{
		0x00000000, 0x77073096, 0xee0e612c, 0x990951ba, 0x076dc419, 0x706af48f, 0xe963a535, 0x9e6495a3,
		0x0edb8832, 0x79dcb8a4, 0xe0d5e91e, 0x97d2d988, 0x09b64c2b, 0x7eb17cbd, 0xe7b82d07, 0x90bf1d91,
		255: 0x2d02ef8d,
	}
	rodataInt16_64 = [64]int16{
		0: -32768, 1: -1234, 2: -1, 3: 0, 4: 42, 31: -9999, 63: 32767,
	}
	rodataInt8_32 = [32]int8{
		0: -128, 1: -1, 2: 0, 3: 1, 15: -42, 31: 127,
	}
	rodataUint64_16 = [16]uint64{
		0: 0x0102030405060708, 1: 0xfedcba9876543210, 7: 0xdeadbeefcafebabe, 15: 0xffffffffffffffff,
	}
	rodataMutable32 = [32]uint32{1, 2, 3, 4}
)

func RodataConstIndexFold(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}
	pkt[0] = rodataHex16[5]
	return ruraq.Pass
}

func RodataStringAndUint32Array(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	idx := int(pkt[0])
	var ch byte
	if idx < len(rodataStr17) {
		ch = rodataStr17[idx]
	}
	tbl := [64]uint32{0: 10, 1: 20, 2: 30, 63: 640}
	v := tbl[pkt[1]&63]
	pkt[4] = ch
	pkt[8] = byte(v)
	pkt[9] = byte(v >> 8)
	pkt[10] = byte(v >> 16)
	pkt[11] = byte(v >> 24)
	return ruraq.Pass
}

func RodataMutableArrayNotFrozen(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	rodataMutable32[0] = binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[4:8], rodataMutable32[pkt[0]&31])
	return ruraq.Pass
}

func RodataHex16FastAndGeneral(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	fast := rodataHex16[pkt[0]&0xf]
	dyn := int(int32(binary.LittleEndian.Uint32(pkt[4:8])))
	var general byte = '?'
	if dyn >= 0 && dyn < len(rodataHex16) {
		general = rodataHex16[dyn]
	}
	pkt[8] = fast
	pkt[9] = general
	return ruraq.Pass
}

func RodataNonPow2SignedIndex(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	idx := int32(binary.LittleEndian.Uint32(pkt[0:4]))
	var out byte = '!'
	if idx >= 0 && idx < int32(len(rodataNonPow2_200)) {
		out = rodataNonPow2_200[idx]
	}
	pkt[8] = out
	return ruraq.Pass
}

func RodataUint32AndSignedArrays(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	u32 := rodataCRC256[pkt[0]]
	i16 := int32(rodataInt16_64[pkt[1]&63])
	i8 := int32(rodataInt8_32[pkt[2]&31])
	binary.LittleEndian.PutUint32(pkt[8:12], u32)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(i16))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(i8))
	return ruraq.Pass
}

func RodataUint64Array(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	v := rodataUint64_16[pkt[0]&15]
	binary.LittleEndian.PutUint64(pkt[8:16], v)
	return ruraq.Pass
}

var (
	rodataROSliceU16    = []uint16{10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160}
	rodataROSliceStruct = []rodataRangePair{
		{Lo: 1, Hi: 5},
		{Lo: 10, Hi: 20},
		{Lo: 100, Hi: 200},
		{Lo: 300, Hi: 400},
	}
	errRodataSentinelA = errors.New("rodata sentinel A")
	errRodataSentinelB = errors.New("rodata sentinel B")
)

type rodataRangePair struct {
	Lo uint32
	Hi uint32
}

func RodataReadOnlySliceAndSentinel(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	u16 := rodataROSliceU16[pkt[0]&15]
	pair := rodataROSliceStruct[pkt[1]&3]
	err := errRodataSentinelA
	if pkt[2] != 0 {
		err = errRodataSentinelB
	}
	var flag uint32
	if err == errRodataSentinelB {
		flag = 1
	}
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(u16)+uint32(len(rodataROSliceU16)))
	binary.LittleEndian.PutUint32(pkt[8:12], pair.Lo+pair.Hi)
	binary.LittleEndian.PutUint32(pkt[12:16], flag)
	return ruraq.Pass
}

func RodataLocalConstArray(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	tbl := [16]int16{0: -300, 1: -1, 2: 0, 3: 42, 15: 32000}
	v := int32(tbl[pkt[0]&15])
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(v))
	return ruraq.Pass
}

func StdlibAuditStringsCut(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	sep := [2]byte{pkt[8], pkt[9]}
	before, after, found := strings.Cut(string(buf[:]), string(sep[:]))
	var flag uint32
	if found {
		flag = 1
	}
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(len(before))|(uint32(len(after))<<8)|(flag<<16))
	return ruraq.Pass
}

func StdlibAuditBytesCutAndLastIndex(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	sep := [2]byte{pkt[8], pkt[9]}
	before, after, found := bytes.Cut(buf[:], sep[:])
	last := bytes.LastIndex(buf[:], sep[:])
	var flag uint32
	if found {
		flag = 1
	}
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(len(before))|(uint32(len(after))<<8)|(flag<<16))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(int32(last)))
	return ruraq.Pass
}

func StdlibAuditPathBase(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	base := path.Base(string(buf[:]))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(len(base)))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(base[0]))
	return ruraq.Pass
}

func StdlibAuditImagePtRect(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	x0 := int(int32(binary.LittleEndian.Uint32(pkt[0:4])))
	y0 := int(int32(binary.LittleEndian.Uint32(pkt[4:8])))
	x1 := int(int32(binary.LittleEndian.Uint32(pkt[8:12])))
	y1 := int(int32(binary.LittleEndian.Uint32(pkt[12:16])))
	pt := image.Pt(x0, y0)
	rect := image.Rect(x0, y0, x1, y1)
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(pt.X+rect.Min.X+rect.Max.X))
	binary.LittleEndian.PutUint32(pkt[20:24], uint32(pt.Y+rect.Min.Y+rect.Max.Y))
	return ruraq.Pass
}

func StdlibAuditGoToken(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	n := int(pkt[0])
	if n > 8 {
		n = 8
	}
	buf := [8]byte{pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7], pkt[8]}
	ident := string(buf[:n])
	tok := token.Lookup(ident)
	var isKW uint32
	if token.IsKeyword(ident) {
		isKW = 1
	}
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(tok))
	binary.LittleEndian.PutUint32(pkt[16:20], isKW)
	return ruraq.Pass
}

func StdlibAuditSlicesContainsFunc(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	arr := [4]uint32{
		binary.LittleEndian.Uint32(pkt[0:4]),
		binary.LittleEndian.Uint32(pkt[4:8]),
		binary.LittleEndian.Uint32(pkt[8:12]),
		binary.LittleEndian.Uint32(pkt[12:16]),
	}
	var found uint32
	if slices.ContainsFunc(arr[:], func(v uint32) bool { return v == 42 }) {
		found = 1
	}
	binary.LittleEndian.PutUint32(pkt[16:20], found)
	return ruraq.Pass
}

func StdlibAuditWeakPointer(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	v := binary.LittleEndian.Uint32(pkt[0:4])
	wp := weak.Make(&v)
	wp2 := weak.Make(&v)
	var eq uint32
	if wp == wp2 {
		eq = 1
	}
	var nonZero uint32
	if wp != (weak.Pointer[uint32]{}) {
		nonZero = 1
	}
	binary.LittleEndian.PutUint32(pkt[4:8], nonZero)
	binary.LittleEndian.PutUint32(pkt[8:12], eq)
	return ruraq.Pass
}

func StdlibAuditReflectTypeFor(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	t32 := reflect.TypeFor[uint32]()
	t64 := reflect.TypeFor[uint64]()
	sz := uint32(t32.Size()) + uint32(t64.Size())
	al := uint32(t32.Align()) + uint32(t64.Align())
	bitsSum := uint32(t32.Bits()) + uint32(t64.Bits())
	binary.LittleEndian.PutUint32(pkt[4:8], sz)
	binary.LittleEndian.PutUint32(pkt[8:12], al)
	binary.LittleEndian.PutUint32(pkt[12:16], bitsSum)
	return ruraq.Pass
}

var stdlibLeakedHasher hash.Hash32

func StdlibFNVValid(_ *ruraq.XDP) ruraq.Verdict {
	input := []byte{'a', 'b', 'c'}
	hasher := fnv.New32a()
	count, err := hasher.Write(input)
	hasher64 := fnv.New64a()
	n1, err1 := hasher64.Write(input[:1])
	n2, err2 := hasher64.Write(input[1:])
	if err == nil && err1 == nil && err2 == nil && count == 3 && n1+n2 == 3 && hasher.Sum32() == 0x1a47e90b && hasher64.Sum64() == 0xe71fa2190541574b {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func StdlibFNVEscape(_ *ruraq.Tracepoint) {
	stdlibLeakedHasher = fnv.New32a()
}

func stdlibExposeHasher() hash.Hash32 {
	return fnv.New32a()
}

func StdlibFNVReturn(_ *ruraq.Tracepoint) {
	if stdlibExposeHasher() == nil {
		return
	}
}

func StdlibFNVUnbounded(packet *ruraq.XDP) ruraq.Verdict {
	hasher := fnv.New32a()
	if _, err := hasher.Write(packet.Bytes()); err != nil {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func StdlibAuditHashFNV(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	input := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	h32 := fnv.New32a()
	if _, err := h32.Write(input[:]); err != nil {
		return ruraq.Drop
	}
	h64 := fnv.New64a()
	if _, err := h64.Write(input[:]); err != nil {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[8:12], h32.Sum32())
	binary.LittleEndian.PutUint64(pkt[12:20], h64.Sum64())
	return ruraq.Pass
}

func StdlibAuditSubtleConstantTime(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	a := [4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}
	b := [4]byte{pkt[4], pkt[5], pkt[6], pkt[7]}
	eq := subtle.ConstantTimeCompare(a[:], b[:])
	beq := subtle.ConstantTimeByteEq(pkt[0], pkt[4])
	sel := subtle.ConstantTimeSelect(eq, 0x11223344, 0x55667788)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(eq))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(beq))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(sel))
	return ruraq.Pass
}

func StdlibAuditSubtleXORBytes(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	a := [4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}
	b := [4]byte{pkt[4], pkt[5], pkt[6], pkt[7]}
	var dst [4]byte
	n := subtle.XORBytes(dst[:], a[:], b[:])
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(n))
	binary.LittleEndian.PutUint32(pkt[12:16], binary.LittleEndian.Uint32(dst[:]))
	return ruraq.Pass
}

func StdlibAuditFips140Enabled(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	var out uint32
	if fips140.Enabled() {
		out |= 1
	}
	if len(fips140.Version()) > 0 {
		out |= 2
	}
	binary.LittleEndian.PutUint32(pkt[4:8], out)
	return ruraq.Pass
}

func StdlibBinaryRead(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	backing := [9]byte{0xa5, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0}
	var value uint64
	switch binary.LittleEndian.Uint32(pkt[0:4]) {
	case 0:
		value = uint64(binary.LittleEndian.Uint16(backing[1:]))
	case 1:
		value = uint64(binary.BigEndian.Uint16(backing[1:]))
	case 2:
		value = uint64(binary.LittleEndian.Uint32(backing[1:]))
	case 3:
		value = uint64(binary.BigEndian.Uint32(backing[1:]))
	case 4:
		value = binary.LittleEndian.Uint64(backing[1:])
	case 5:
		value = binary.BigEndian.Uint64(backing[1:])
	default:
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint64(pkt[8:16], value)
	return ruraq.Pass
}

func StdlibBinaryWrite(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	backing := [9]byte{}
	value := binary.LittleEndian.Uint64(pkt[0:8])
	var mode uint32
	mode = binary.LittleEndian.Uint32(pkt[8:12])
	switch mode {
	case 0:
		binary.LittleEndian.PutUint16(backing[1:], uint16(value))
	case 1:
		binary.BigEndian.PutUint16(backing[1:], uint16(value))
	case 2:
		binary.LittleEndian.PutUint32(backing[1:], uint32(value))
	case 3:
		binary.BigEndian.PutUint32(backing[1:], uint32(value))
	case 4:
		binary.LittleEndian.PutUint64(backing[1:], value)
	case 5:
		binary.BigEndian.PutUint64(backing[1:], value)
	default:
		return ruraq.Drop
	}
	result := uint64(backing[1])<<56 | uint64(backing[2])<<48 | uint64(backing[3])<<40 | uint64(backing[4])<<32 |
		uint64(backing[5])<<24 | uint64(backing[6])<<16 | uint64(backing[7])<<8 | uint64(backing[8])
	binary.LittleEndian.PutUint64(pkt[16:24], result)
	return ruraq.Pass
}

func StdlibBinaryAppendOutsideSubset(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	backing := [4]byte{}
	appended := binary.LittleEndian.AppendUint32(backing[:0], binary.LittleEndian.Uint32(pkt[0:4]))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(len(appended)))
	return ruraq.Pass
}

func StdlibBinaryShortBufferRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	backing := [3]byte{0x12, 0x34, 0x56}
	value := binary.BigEndian.Uint32(backing[:])
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	return ruraq.Pass
}

func StdlibAuditBinaryEndian(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	v16 := binary.BigEndian.Uint16(pkt[0:2])
	v32 := binary.BigEndian.Uint32(pkt[4:8])
	v64 := binary.BigEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint16(pkt[0:2], v16)
	binary.LittleEndian.PutUint32(pkt[4:8], v32)
	binary.LittleEndian.PutUint64(pkt[16:24], v64)
	return ruraq.Pass
}

func StdlibAuditBinaryAppendVarint(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	u := binary.LittleEndian.Uint64(pkt[0:8])
	s := int64(binary.LittleEndian.Uint64(pkt[8:16]))
	var ubuf [16]byte
	uout := binary.AppendUvarint(ubuf[:0], u)
	var sbuf [16]byte
	sout := binary.AppendVarint(sbuf[:0], s)
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(len(uout))|(uint32(uout[0])<<8))
	binary.LittleEndian.PutUint32(pkt[20:24], uint32(len(sout))|(uint32(sout[0])<<8))
	return ruraq.Pass
}

func StdlibAuditStrconvAppendBool(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	var buf [16]byte
	out := strconv.AppendBool(buf[:0], pkt[0] != 0)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(len(out)))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(out[0]))
	return ruraq.Pass
}

func StdlibAuditHexDecode(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	src := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	var dst [4]byte
	n, err := hex.Decode(dst[:], src[:])
	var errFlag uint32
	if err != nil {
		errFlag = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(n)|(errFlag<<16))
	binary.LittleEndian.PutUint32(pkt[12:16], binary.LittleEndian.Uint32(dst[:]))
	return ruraq.Pass
}

func StdlibAuditAscii85Decode(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	src := [5]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4]}
	var dst [4]byte
	ndst, nsrc, err := ascii85.Decode(dst[:], src[:], true)
	var errFlag uint32
	if err != nil {
		errFlag = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(ndst)|(uint32(nsrc)<<8)|(errFlag<<16))
	binary.LittleEndian.PutUint32(pkt[12:16], binary.LittleEndian.Uint32(dst[:]))
	return ruraq.Pass
}

func StdlibBitsLeadingZeros32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.LeadingZeros32(value)))
	return ruraq.Pass
}

func StdlibBitsTrailingZeros64(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint64(pkt[0:8])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.TrailingZeros64(value)))
	return ruraq.Pass
}

func StdlibBitsLen16(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := uint16(uint32(binary.LittleEndian.Uint16(pkt[0:2])))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.Len16(value)))
	return ruraq.Pass
}

func StdlibBitsOnesCount32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.OnesCount32(value)))
	return ruraq.Pass
}

func StdlibBitsRotateLeft8(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 5 {
		return ruraq.Drop
	}

	value := uint8(uint32(pkt[0]))
	count := int(int32(binary.LittleEndian.Uint32(pkt[1:5])))
	pkt[0] = byte(uint32(bits.RotateLeft8(value, count)))
	return ruraq.Pass
}

func StdlibBitsReverse16(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 2 {
		return ruraq.Drop
	}

	value := uint16(uint32(binary.LittleEndian.Uint16(pkt[0:2])))
	binary.LittleEndian.PutUint16(pkt[0:2], uint16(uint32(bits.Reverse16(value))))
	return ruraq.Pass
}

func StdlibBitsReverseBytes32(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[0:4], bits.ReverseBytes32(value))
	return ruraq.Pass
}

func StdlibBitsAddOutsideSubset(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	_, carry := bits.Add32(binary.LittleEndian.Uint32(pkt[0:4]), binary.LittleEndian.Uint32(pkt[4:8]), 0)
	binary.LittleEndian.PutUint32(pkt[0:4], carry)
	return ruraq.Pass
}

func StdlibAuditCmpCompare(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	a := int32(binary.LittleEndian.Uint32(pkt[0:4]))
	b := int32(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(int32(cmp.Compare(a, b))))
	return ruraq.Pass
}

func StdlibAuditCmpLess(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}
	a := binary.LittleEndian.Uint32(pkt[0:4])
	b := binary.LittleEndian.Uint32(pkt[4:8])
	var out uint32
	if cmp.Less(a, b) {
		out = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], out)
	return ruraq.Pass
}

func StdlibAuditCmpOr(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	a := binary.LittleEndian.Uint32(pkt[0:4])
	b := binary.LittleEndian.Uint32(pkt[4:8])
	c := binary.LittleEndian.Uint32(pkt[8:12])
	binary.LittleEndian.PutUint32(pkt[12:16], cmp.Or(a, b, c))
	return ruraq.Pass
}

func StdlibAuditBitsRotateLeft(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	v32 := binary.LittleEndian.Uint32(pkt[0:4])
	k := int(int32(binary.LittleEndian.Uint32(pkt[4:8])))
	v64 := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint32(pkt[0:4], bits.RotateLeft32(v32, k))
	binary.LittleEndian.PutUint64(pkt[16:24], bits.RotateLeft64(v64, k))
	return ruraq.Pass
}

func StdlibAuditBitsReverseBytes(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	v16 := binary.LittleEndian.Uint16(pkt[0:2])
	v32 := binary.LittleEndian.Uint32(pkt[4:8])
	v64 := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint16(pkt[0:2], bits.ReverseBytes16(v16))
	binary.LittleEndian.PutUint32(pkt[4:8], bits.ReverseBytes32(v32))
	binary.LittleEndian.PutUint64(pkt[8:16], bits.ReverseBytes64(v64))
	return ruraq.Pass
}

func StdlibAuditBitsLeadingZeros(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	v32 := binary.LittleEndian.Uint32(pkt[0:4])
	v64 := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.LeadingZeros32(v32)))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(bits.LeadingZeros64(v64)))
	return ruraq.Pass
}

func StdlibAuditBitsTrailingZeros(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	v32 := binary.LittleEndian.Uint32(pkt[0:4])
	v64 := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.TrailingZeros32(v32)))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(bits.TrailingZeros64(v64)))
	return ruraq.Pass
}

func StdlibAuditBitsOnesCount(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	v32 := binary.LittleEndian.Uint32(pkt[0:4])
	v64 := binary.LittleEndian.Uint64(pkt[8:16])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.OnesCount32(v32)))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(bits.OnesCount64(v64)))
	return ruraq.Pass
}

func StdlibAuditBitsAddSubMul(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	a := binary.LittleEndian.Uint32(pkt[0:4])
	b := binary.LittleEndian.Uint32(pkt[4:8])
	carry := binary.LittleEndian.Uint32(pkt[8:12]) & 1
	sum, cOut := bits.Add32(a, b, carry)
	diff, borrow := bits.Sub32(a, b, carry)
	hi, lo := bits.Mul32(a, b)
	binary.LittleEndian.PutUint32(pkt[0:4], sum^cOut)
	binary.LittleEndian.PutUint32(pkt[12:16], diff^borrow)
	binary.LittleEndian.PutUint32(pkt[16:20], hi)
	binary.LittleEndian.PutUint32(pkt[20:24], lo)
	return ruraq.Pass
}

func StdlibAuditBitsUint(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	v := uint(binary.LittleEndian.Uint64(pkt[0:8]))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(bits.Len(v)))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(bits.LeadingZeros(v)))
	binary.LittleEndian.PutUint32(pkt[16:20], uint32(bits.TrailingZeros(v)))
	return ruraq.Pass
}

func StdlibAuditMathBitsDivRem(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}
	hi := binary.LittleEndian.Uint32(pkt[0:4])
	lo := binary.LittleEndian.Uint32(pkt[4:8])
	y := binary.LittleEndian.Uint32(pkt[8:12])
	if y == 0 || y <= hi {
		return ruraq.Drop
	}
	q, r := bits.Div32(hi, lo, y)
	rem32 := bits.Rem32(hi, lo, y)
	binary.LittleEndian.PutUint32(pkt[12:16], q)
	binary.LittleEndian.PutUint32(pkt[16:20], r)
	binary.LittleEndian.PutUint32(pkt[20:24], rem32)
	return ruraq.Pass
}

func StdlibAuditByteSwapPeephole(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}
	v16 := binary.LittleEndian.Uint16(pkt[0:2])
	v32 := binary.LittleEndian.Uint32(pkt[4:8])
	manual16 := (v16 >> 8) | (v16 << 8)
	manual32 := (v32>>24)&0xff | (v32>>8)&0xff00 | (v32&0xff00)<<8 | (v32&0xff)<<24
	binary.LittleEndian.PutUint16(pkt[8:10], manual16^bits.ReverseBytes16(v16))
	binary.LittleEndian.PutUint32(pkt[12:16], manual32)
	binary.LittleEndian.PutUint32(pkt[16:20], bits.ReverseBytes32(v32))
	return ruraq.Pass
}

var stdlibPrefix = netip.MustParsePrefix("10.1.2.3/8")

func StdlibPrefixValid(_ *ruraq.XDP) ruraq.Verdict {
	address := netip.MustParseAddr("10.2.3.4")
	endpoint := netip.MustParseAddrPort("[2001:db8::1]:9000")
	prefix := netip.PrefixFrom(address, 12)
	if prefix.IsValid() && prefix.Bits() == 12 && stdlibPrefix.Masked().Contains(prefix.Addr()) &&
		endpoint.Port() == 9000 && netip.MustParsePrefix("2001:db8::/32").Contains(endpoint.Addr()) {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func StdlibPrefixInvalid(_ *ruraq.Tracepoint) {
	if netip.MustParsePrefix("invalid").IsValid() {
		return
	}
}

func stdlibDynamicPrefix(value string) {
	if netip.MustParsePrefix(value).IsValid() {
		return
	}
}

func StdlibPrefixDynamic(_ *ruraq.Tracepoint) {
	stdlibDynamicPrefix("::/0")
}

func StdlibAuditNetipOps(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	ip := [4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}
	port := binary.BigEndian.Uint16(pkt[4:6])
	ap := netip.AddrPortFrom(netip.AddrFrom4(ip), port)
	pref := netip.PrefixFrom(ap.Addr(), 24)
	var flags uint32
	if ap.IsValid() && ap.Addr().Is4() {
		flags |= 1
	}
	if pref.IsValid() && pref.Bits() == 24 {
		flags |= 2
	}
	binary.LittleEndian.PutUint32(pkt[8:12], flags)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(ap.Port()))
	return ruraq.Pass
}

func CheckErrorsAndNetip(_ *ruraq.Syscall) error {
	var e error = syscall.Errno(0)
	if e == nil {
		return syscall.EIO
	}
	if !errors.Is(e, syscall.Errno(0)) {
		return syscall.EIO
	}
	if errors.Is(syscall.ENOENT, syscall.EAGAIN) {
		return syscall.EIO
	}
	if !errors.Is(io.ErrShortWrite, io.ErrShortWrite) {
		return syscall.EIO
	}
	a4 := netip.AddrFrom4([4]byte{127, 0, 0, 1})
	if !a4.IsValid() || !a4.Is4() || a4.Is6() || a4.Is4In6() {
		return syscall.EIO
	}
	mapped := netip.AddrFrom16([16]byte{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 127, 0, 0, 1})
	if !mapped.IsValid() || !mapped.Is6() || !mapped.Is4In6() {
		return syscall.EIO
	}
	unmapped := mapped.Unmap()
	if !unmapped.Is4() || unmapped.Is4In6() {
		return syscall.EIO
	}
	var zero netip.AddrPort
	if zero.IsValid() || zero.Port() != 0 {
		return syscall.EIO
	}
	ap := netip.AddrPortFrom(a4, 9000)
	if !ap.IsValid() || ap.Port() != 9000 || !ap.Addr().Is4() {
		return syscall.EIO
	}
	return nil
}

func StdlibAuditUTF8ValidAndLen(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	r := rune(int32(binary.LittleEndian.Uint32(pkt[0:4])))
	var valid uint32
	if utf8.ValidRune(r) {
		valid = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], valid)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(int32(utf8.RuneLen(r))))
	return ruraq.Pass
}

func StdlibAuditUnicodeCase(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	r := rune(binary.LittleEndian.Uint32(pkt[0:4]))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(unicode.ToLower(r)))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(unicode.ToUpper(r)))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(unicode.SimpleFold(r)))
	return ruraq.Pass
}

func StdlibAuditUtf8DecodeLastRune(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	r, sz := utf8.DecodeLastRuneInString(string(buf[:]))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(r))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(sz))
	return ruraq.Pass
}

func StdlibAuditUnicodeUpper(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	r := rune(binary.LittleEndian.Uint32(pkt[0:4]))
	var v uint32
	if unicode.IsUpper(r) {
		v = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], v)
	return ruraq.Pass
}

func StdlibAuditUnicodeDigit(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	r := rune(binary.LittleEndian.Uint32(pkt[0:4]))
	var v uint32
	if unicode.IsDigit(r) {
		v = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], v)
	return ruraq.Pass
}

func StdlibTrimPrefixBounded(p *ruraq.XDP) ruraq.Verdict {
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

func StdlibBitsAdd32Edges(p *ruraq.XDP) ruraq.Verdict {
	n := uint32(len(p.Bytes()))
	sum, carry := bits.Add32(n, 1, 0)
	if sum+carry == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func StdlibBitsAdd32Parity(p *ruraq.XDP) ruraq.Verdict {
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

func StdlibStringVectors(p *ruraq.XDP) ruraq.Verdict {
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

func StdlibStringAdversarialNULAndUnicode(p *ruraq.XDP) ruraq.Verdict {
	pkt := p.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	nulA := "abc\x00def"
	nulB := "abc\x00xyz"
	asciiLong := "ruraq-deterministic-ebpf-string-scan"
	var flags byte
	if len(nulA) == 7 {
		flags |= 1 << 0
	}
	if strings.Compare(nulA, nulB) < 0 {
		flags |= 1 << 1
	}
	if strings.IndexByte(nulA, 'd') == 4 {
		flags |= 1 << 2
	}
	if strings.Index(nulA, "def") == 4 {
		flags |= 1 << 3
	}
	if strings.EqualFold("k", "\u212a") {
		flags |= 1 << 4
	}
	if !strings.EqualFold(nulA, nulB) {
		flags |= 1 << 5
	}
	if strings.IndexByte(asciiLong, 'z') == -1 && strings.IndexByte(asciiLong, 's') == 15 {
		flags |= 1 << 6
	}
	if strings.Index(asciiLong, "ebpf") == 20 && strings.Compare(asciiLong, "ruraq-deterministic-ebpf-string-zzzz") < 0 {
		flags |= 1 << 7
	}
	pkt[0] = flags
	return ruraq.Pass
}

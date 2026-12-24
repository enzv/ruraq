// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"bytes"
	"cmp"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"go/token"
	"image"
	"log/slog"
	"path"
	"reflect"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"time"
	"weak"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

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

func StdlibStringsComm(_ *ruraq.Tracepoint) {
	comm, err := ruraq.CurrentTask().Comm()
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

func StdlibSlogDynamicMessage(_ *ruraq.Tracepoint) {
	comm, _ := ruraq.CurrentTask().Comm()
	slog.Info(unix.ByteSliceToString(comm[:]))
}

func StdlibSlogDynamicKey(_ *ruraq.Tracepoint) {
	comm, _ := ruraq.CurrentTask().Comm()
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

func StdlibSlogAllAttributeKinds(_ *ruraq.Tracepoint) {
	comm, _ := ruraq.CurrentTask().Comm()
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

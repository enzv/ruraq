// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"bytes"
	"cmp"
	"context"
	"encoding/binary"
	"fmt"
	"hash"
	"hash/fnv"
	"log/slog"
	"math/bits"
	"net/netip"
	"slices"
	"strings"
	"sync"
	"time"

	"ruraq.dev"
)

var (
	stdlibPrefix       = netip.MustParsePrefix("10.1.2.3/8")
	stdlibLeakedHasher hash.Hash32
)

func StdlibBitsLeadingZeros32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.LeadingZeros32(value)))
	return ruraq.XDPPass
}

func StdlibBitsTrailingZeros64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint64(pkt[0:8])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.TrailingZeros64(value)))
	return ruraq.XDPPass
}

func StdlibBitsLen16(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := uint16(uint32(binary.LittleEndian.Uint16(pkt[0:2])))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.Len16(value)))
	return ruraq.XDPPass
}

func StdlibBitsOnesCount32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(bits.OnesCount32(value)))
	return ruraq.XDPPass
}

func StdlibBitsRotateLeft8(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 5 {
		return ruraq.XDPDrop
	}

	value := uint8(uint32(pkt[0]))
	count := int(int32(binary.LittleEndian.Uint32(pkt[1:5])))
	pkt[0] = byte(uint32(bits.RotateLeft8(value, count)))
	return ruraq.XDPPass
}

func StdlibBitsReverse16(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 2 {
		return ruraq.XDPDrop
	}

	value := uint16(uint32(binary.LittleEndian.Uint16(pkt[0:2])))
	binary.LittleEndian.PutUint16(pkt[0:2], uint16(uint32(bits.Reverse16(value))))
	return ruraq.XDPPass
}

func StdlibBitsReverseBytes32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[0:4])
	binary.LittleEndian.PutUint32(pkt[0:4], bits.ReverseBytes32(value))
	return ruraq.XDPPass
}

func StdlibBitsAddOutsideSubset(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	_, carry := bits.Add32(binary.LittleEndian.Uint32(pkt[0:4]), binary.LittleEndian.Uint32(pkt[4:8]), 0)
	binary.LittleEndian.PutUint32(pkt[0:4], carry)
	return ruraq.XDPPass
}

func StdlibBinaryRead(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.XDPDrop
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
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint64(pkt[8:16], value)
	return ruraq.XDPPass
}

func StdlibBinaryWrite(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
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
		return ruraq.XDPDrop
	}
	result := uint64(backing[1])<<56 | uint64(backing[2])<<48 | uint64(backing[3])<<40 | uint64(backing[4])<<32 |
		uint64(backing[5])<<24 | uint64(backing[6])<<16 | uint64(backing[7])<<8 | uint64(backing[8])
	binary.LittleEndian.PutUint64(pkt[16:24], result)
	return ruraq.XDPPass
}

func StdlibBinaryAppendOutsideSubset(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	backing := [4]byte{}
	appended := binary.LittleEndian.AppendUint32(backing[:0], binary.LittleEndian.Uint32(pkt[0:4]))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(len(appended)))
	return ruraq.XDPPass
}

func StdlibBinaryShortBufferRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	backing := [3]byte{0x12, 0x34, 0x56}
	value := binary.BigEndian.Uint32(backing[:])
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	return ruraq.XDPPass
}

func StdlibBytesEqual(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func StdlibBytesCompare(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func StdlibBytesNilEmpty(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	var nilBytes []byte
	emptyBacking := [1]byte{0xff}
	empty := emptyBacking[:0]
	result := uint32(0)
	if bytes.Equal(nilBytes, empty) && bytes.Compare(nilBytes, empty) == 0 {
		result = 1
	}
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.XDPPass
}

func StdlibBytesUppercaseOutsideSubset(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	input := []byte{'a'}
	upper := bytes.ToUpper(input)
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(upper[0]))
	return ruraq.XDPPass
}

func StdlibStringsBounded(ctx *ruraq.XDP) ruraq.XDPAction {
	value := "ABCD"
	needle := "BC"
	if strings.HasPrefix(value, "AB") && strings.HasSuffix(value, "CD") &&
		strings.Contains(value, needle) && strings.IndexByte(value, 'C') == 2 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func StdlibStringsUnboundedParameter(needle string) bool {
	return strings.Contains("ruraq", needle)
}

func StdlibStringsComm(ctx *ruraq.Tracepoint) {
	comm, err := ctx.Comm()
	if err == nil && strings.HasPrefix(comm.String(), "curl") {
		return
	}
}

func StdlibBytesCutPrefix(_ *ruraq.XDP) ruraq.XDPAction {
	value := []byte{'A', 'B', 'C', 'D'}
	if after, found := bytes.CutPrefix(value, []byte{'A', 'B'}); found && len(after) == 2 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func StdlibBytesCutSuffix(_ *ruraq.XDP) ruraq.XDPAction {
	value := []byte{'A', 'B', 'C', 'D'}
	if before, found := bytes.CutSuffix(value, []byte{'C', 'D'}); found && len(before) == 2 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func StdlibStringsCutPrefix(_ *ruraq.XDP) ruraq.XDPAction {
	if after, found := strings.CutPrefix("ABCD", "AB"); found && len(after) == 2 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func StdlibStringsCutSuffix(_ *ruraq.XDP) ruraq.XDPAction {
	if before, found := strings.CutSuffix("ABCD", "CD"); found && len(before) == 2 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func StdlibPrefixValid(_ *ruraq.XDP) ruraq.XDPAction {
	address := netip.MustParseAddr("10.2.3.4")
	endpoint := netip.MustParseAddrPort("[2001:db8::1]:9000")
	prefix := netip.PrefixFrom(address, 12)
	if prefix.IsValid() && prefix.Bits() == 12 && stdlibPrefix.Masked().Contains(prefix.Addr()) &&
		endpoint.Port() == 9000 && netip.MustParsePrefix("2001:db8::/32").Contains(endpoint.Addr()) {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func StdlibPrefixInvalid(_ *ruraq.Tracepoint) {
	_ = netip.MustParsePrefix("invalid")
}

func stdlibDynamicPrefix(value string) {
	_ = netip.MustParsePrefix(value)
}

func StdlibPrefixDynamic(_ *ruraq.Tracepoint) {
	stdlibDynamicPrefix("::/0")
}

func StdlibSequencesBytes(_ *ruraq.XDP) ruraq.XDPAction {
	input := []byte{1, 2, 3, 0, 0}
	trimmed := bytes.TrimRight(input, "\x00")
	if len(trimmed) == 3 && bytes.HasPrefix(trimmed, []byte{1}) && bytes.HasSuffix(trimmed, []byte{3}) &&
		bytes.Contains(trimmed, []byte{1, 2}) && bytes.LastIndexByte(trimmed, 2) == 1 && bytes.IndexByte(trimmed, 3) == 2 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func StdlibSequencesSlices(_ *ruraq.XDP) ruraq.XDPAction {
	values := []int16{-2, 1, 3}
	if slices.Equal(values, []int16{-2, 1, 3}) && slices.Contains(values, 1) && slices.Index(values, -2) == 0 {
		clear(values)
		if cmp.Or(values[0], min(int16(3), max(values[1], 2)), 5) == 2 {
			return ruraq.XDPPass
		}
	}
	return ruraq.XDPDrop
}

func StdlibFNVValid(_ *ruraq.XDP) ruraq.XDPAction {
	input := []byte{'a', 'b', 'c'}
	hasher := fnv.New32a()
	count, err := hasher.Write(input)
	hasher64 := fnv.New64a()
	_, _ = hasher64.Write(input[:1])
	_, _ = hasher64.Write(input[1:])
	if err == nil && count == 3 && hasher.Sum32() == 0x1a47e90b && hasher64.Sum64() == 0xe71fa2190541574b {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func StdlibFNVEscape(_ *ruraq.Tracepoint) {
	stdlibLeakedHasher = fnv.New32a()
}

func stdlibExposeHasher() hash.Hash32 {
	return fnv.New32a()
}

func StdlibFNVReturn(_ *ruraq.Tracepoint) {
	_ = stdlibExposeHasher()
}

func StdlibFNVUnbounded(packet *ruraq.XDP) ruraq.XDPAction {
	hasher := fnv.New32a()
	_, _ = hasher.Write(packet.Bytes())
	return ruraq.XDPPass
}

func StdlibSlogScalar(packet *ruraq.XDP) ruraq.XDPAction {
	slog.Info("packet dropped", "length", len(packet.Bytes()), "cpu", uint64(ruraq.CurrentCPU()))
	return ruraq.XDPPass
}

func StdlibSlogGroup(packet *ruraq.XDP) ruraq.XDPAction {
	slog.Info("packet dropped", slog.Group("network", "length", len(packet.Bytes())))
	return ruraq.XDPPass
}

func StdlibSlogLogAttrs(packet *ruraq.XDP) ruraq.XDPAction {
	slog.LogAttrs(nil, slog.LevelInfo, "packet dropped", slog.Int("length", len(packet.Bytes())))
	return ruraq.XDPPass
}

func StdlibSlogBackground(packet *ruraq.XDP) ruraq.XDPAction {
	slog.LogAttrs(context.Background(), slog.LevelInfo, "packet dropped", slog.Int("length", len(packet.Bytes())))
	return ruraq.XDPPass
}

func StdlibSlogDynamicMessage(tracepoint *ruraq.Tracepoint) {
	comm, _ := tracepoint.Comm()
	slog.Info(comm.String())
}

func StdlibSlogDynamicKey(tracepoint *ruraq.Tracepoint) {
	comm, _ := tracepoint.Comm()
	slog.Info("event", comm.String(), uint32(1))
}

func StdlibSlogUnbalanced(_ *ruraq.XDP) ruraq.XDPAction {
	slog.Info("event", "key")
	return ruraq.XDPPass
}

func StdlibSlogBadContext(_ *ruraq.XDP) ruraq.XDPAction {
	slog.LogAttrs(context.TODO(), slog.LevelInfo, "event")
	return ruraq.XDPPass
}

func StdlibSlogBadLevel(_ *ruraq.XDP) ruraq.XDPAction {
	slog.LogAttrs(nil, slog.Level(ruraq.CurrentCPU()), "event")
	return ruraq.XDPPass
}

func StdlibSlogBadValue(_ *ruraq.XDP) ruraq.XDPAction {
	var payload []byte
	slog.Info("event", "payload", payload)
	return ruraq.XDPPass
}

func StdlibSlogBadLogger(_ *ruraq.XDP) ruraq.XDPAction {
	slog.New(nil)
	return ruraq.XDPPass
}

func StdlibSlogBadSetDefault(_ *ruraq.XDP) ruraq.XDPAction {
	slog.SetDefault(nil)
	return ruraq.XDPPass
}

func StdlibSlogBadFormattedPrint(_ *ruraq.XDP) ruraq.XDPAction {
	fmt.Printf("packet length=%d", 64)
	return ruraq.XDPPass
}

const stdlibSlogPayload16 = "0123456789abcdef"
const stdlibSlogPayload256 = stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16 + stdlibSlogPayload16
const stdlibSlogPayload1024 = stdlibSlogPayload256 + stdlibSlogPayload256 + stdlibSlogPayload256 + stdlibSlogPayload256
const stdlibSlogPayload2048 = stdlibSlogPayload1024 + stdlibSlogPayload1024

func StdlibSlogOversized(_ *ruraq.XDP) ruraq.XDPAction {
	slog.Info("oversized record", "first", stdlibSlogPayload2048, "second", stdlibSlogPayload2048)
	return ruraq.XDPPass
}

type stdlibSlogLockedValue struct {
	mu sync.Mutex
}

var slogLocks = make(ruraq.HashMap[uint32, *stdlibSlogLockedValue], 4)

func StdlibSlogUnderSpinLock(_ *ruraq.XDP) ruraq.XDPAction {
	value, ok := slogLocks[0]
	if !ok {
		return ruraq.XDPDrop
	}
	value.mu.Lock()
	slog.Info("locked")
	value.mu.Unlock()
	return ruraq.XDPPass
}

func StdlibSlogAllAttributeKinds(tracepoint *ruraq.Tracepoint) {
	comm, _ := tracepoint.Comm()
	slog.Info("attributes",
		slog.Bool("enabled", true),
		slog.Int("count", 3),
		slog.Int64("signed", -4),
		slog.Uint64("unsigned", 5),
		slog.String("comm", comm.String()),
		slog.Duration("elapsed", time.Second),
		slog.Any("command", comm),
	)
}

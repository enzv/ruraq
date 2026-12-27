// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"errors"
	"io"
	"net/netip"
	"os"
	"syscall"

	"ruraq.dev"
)

type ABIFrameWord uint16

type ABIFramePair struct {
	Left  uint16
	Right uint32
}

type ABIFrameEmpty struct{}

var abiEscapedPointer *uint32

func abiZeroArguments() uint32 {
	return 17
}

func abiOneArgument(value ABIFrameWord) uint32 {
	return uint32(value) + 17
}

func abiTwoArguments(prefix uint8, value uint64) uint64 {
	return uint64(prefix) + value
}

func abiFourArguments(a, b, c, d uint32) uint32 {
	return a + 3*b + 5*c + 7*d
}

func abiFiveArguments(a, b, c, d, e uint32) uint32 {
	return a + b + c + d + e
}

//go:noinline
func abiSixArguments(a, b, c, d, e, f uint32) uint64 {
	return uint64(a) + 2*uint64(b) + 3*uint64(c) + 4*uint64(d) + 5*uint64(e) + 6*uint64(f)
}

func abiFiveResults(seed uint32) (uint8, uint64, ABIFramePair, uint32, ABIFrameEmpty) {
	return uint8(seed >> 24), uint64(seed) + 0x100000001,
		ABIFramePair{Left: uint16(seed), Right: seed >> 16}, seed ^ 0xa5a5a5a5, ABIFrameEmpty{}
}

func abiFrameRelay(a, b, c, d, e, f, g, h, i, j, k, l uint32) (uint32, uint64) {
	sum := sumTwelveArguments(a, b, c, d, e, f, g, h, i, j, k, l)
	return sum, uint64(sum)<<32 | uint64(a)
}

func abiMutateAliases(left, right *uint32) {
	*left += 3
	*right *= 2
}

func abiMutateAndEscape(left, right *uint32) {
	*left += 3
	abiEscapedPointer = right
}

func ABIFrameZeroArguments(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	result := abiZeroArguments()
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	if result == 17 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ABIFrameOneArgument(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	result := abiOneArgument(ABIFrameWord(binary.LittleEndian.Uint32(pkt[4:8])))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	if result == 0x5689 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ABIFrameTwoArguments(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	result := abiTwoArguments(uint8(binary.LittleEndian.Uint32(pkt[4:8])), uint64(binary.LittleEndian.Uint32(pkt[8:12])))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(result))
	if result == 0x33 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ABIFrameFourArguments(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}

	result := abiFourArguments(binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16]), binary.LittleEndian.Uint32(pkt[16:20]))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	if result == 85 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ABIFrameFiveArguments(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	result := abiFiveArguments(binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16]), binary.LittleEndian.Uint32(pkt[16:20]), binary.LittleEndian.Uint32(pkt[20:24]))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	if result == 15 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ABIFrameSixArguments(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 28 {
		return ruraq.Drop
	}

	result := abiSixArguments(
		binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16]),
		binary.LittleEndian.Uint32(pkt[16:20]), binary.LittleEndian.Uint32(pkt[20:24]), binary.LittleEndian.Uint32(pkt[24:28]),
	)
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(result))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(result>>32))
	if result == 91 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ABIFrameFiveResults(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 28 {
		return ruraq.Drop
	}

	kind, wide, pair, checksum, _ := abiFiveResults(binary.LittleEndian.Uint32(pkt[24:28]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(kind))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(wide))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(wide>>32))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(pair.Left))
	binary.LittleEndian.PutUint32(pkt[16:20], pair.Right)
	binary.LittleEndian.PutUint32(pkt[20:24], checksum)
	if kind == 0x12 && wide == 0x112345679 && pair.Left == 0x5678 && pair.Right == 0x1234 && checksum == 0xb791f3dd {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ABIFrameNestedCall(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	low, wide := abiFrameRelay(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)
	binary.LittleEndian.PutUint32(pkt[0:4], low)
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(wide))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(wide>>32))
	if low == 78 && wide == 0x4e00000001 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ABIFramePointerAlias(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[4:8])
	abiMutateAliases(&value, &value)
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	if value == 26 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ABIFramePointerEscapeRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[4:8])
	abiMutateAndEscape(&value, &value)
	return ruraq.Verdict(value)
}

//go:noinline
func sumTwelveArguments(a, b, c, d, e, f, g, h, i, j, k, l uint32) uint32 {
	return a + b + c + d + e + f + g + h + i + j + k + l
}

func mixedFrameResults(a uint8, b uint64, pair [2]uint32, d, e uint32) (uint8, uint64) {
	return a + uint8(pair[0]), b + uint64(pair[1]) + uint64(d) + uint64(e)
}

func ABIFrameTwelveArguments(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	result := sumTwelveArguments(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	if result == 78 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ABIFrameMixedTuple(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	first, second := mixedFrameResults(3, 10, [2]uint32{4, 5}, 2, 3)
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(first))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(second))
	if first == 7 && second == 20 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

var CallABIResults [1]uint32

type UnsupportedResultRecord struct {
	Value *uint32
}

//go:noinline
func sumFive(a, b, c, d, e uint64) uint64 {
	return a + b + c + d + e
}

//go:noinline
func sixArguments(a, b, c, d, e, f uint32) uint32 {
	return a + b + c + d + e + f
}

func twoResults(value uint32) (uint32, uint32) {
	return value, value
}

func unsupportedPointerResults(value uint32) (uint32, UnsupportedResultRecord) {
	return value, UnsupportedResultRecord{}
}

func tooManyArgumentsWithResults(a, b, c, d, e uint32) (uint32, uint32) {
	return a + b + c, d + e
}

func CallABIRegisters(ctx *ruraq.Tracepoint) {
	pid := uint64(os.Getpid())
	print("keep pid live across helper")
	result := sumFive(pid, pid+1, pid+2, pid+3, pid+4)
	packetResult := uint32(result + pid)
	CallABIResults[0] = packetResult
	_ = int32(packetResult)
}

func CallABISixArguments(ctx *ruraq.Tracepoint) {
	_ = int32(sixArguments(1, 2, 3, 4, 5, 6))
}

func CallABIMultipleResults(ctx *ruraq.Tracepoint) {
	value, _ := twoResults(1)
	_ = int32(value)
}

func UnsupportedPointerResults(ctx *ruraq.Tracepoint) {
	value, _ := unsupportedPointerResults(1)
	_ = int32(value)
}

func MultipleResultsExceedArgumentRegisters(ctx *ruraq.Tracepoint) {
	first, second := tooManyArgumentsWithResults(1, 2, 3, 4, 5)
	_ = int32(first + second)
}

type MultiResultRecord struct {
	Sequence uint32
	Kind     uint16
}

var DeferOut [1]uint32

func scalarResults(value uint32) (uint8, uint32) {
	return uint8(value >> 24), value ^ 0xa5a5a5a5
}

func forwardScalarResults(value uint32) (uint8, uint32) {
	return scalarResults(value)
}

func mixedResults(value uint32) (uint8, MultiResultRecord, uint16) {
	return uint8(value >> 24), MultiResultRecord{
		Sequence: value ^ 0x5a5a5a5a,
		Kind:     uint16(value),
	}, uint16(value >> 8)
}

func namedResults(value uint32) (high uint8, low uint32) {
	if value&1 == 0 {
		high = uint8(value >> 24)
		low = value >> 1
		return
	}
	high = uint8(value >> 16)
	low = value << 1
	return
}

func scalarAndBoundedString(value uint32) (uint32, string) {
	return value + 1, "a\x00é"
}

func recordAndReturn(value uint32) (stored uint32, doubled uint32) {
	DeferOut[0] = value
	stored = value
	doubled = value * 2
	return
}

func MultiResultScalarForward(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	high, value := forwardScalarResults(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(high))
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	return ruraq.Pass
}

func MultiResultAggregateLayout(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}

	high, record, tail := mixedResults(binary.LittleEndian.Uint32(pkt[16:20]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(high))
	binary.LittleEndian.PutUint32(pkt[4:8], record.Sequence)
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(record.Kind))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(tail))
	return ruraq.Pass
}

func MultiResultNamedReturns(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	high, low := namedResults(binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(high))
	binary.LittleEndian.PutUint32(pkt[4:8], low)
	return ruraq.Pass
}

func MultiResultBoundedString(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value, text := scalarAndBoundedString(binary.LittleEndian.Uint32(pkt[4:8]))
	if len(text) != 4 || text != "a\x00é" {
		return ruraq.Drop
	}
	DeferOut[0] = value + uint32(len(text))
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(len(text)))
	return ruraq.Pass
}

func MultiResultDeferredDiscard(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	defer recordAndReturn(binary.LittleEndian.Uint32(pkt[4:8]))
	return ruraq.Pass
}

func parseZeroAggAddr(pkt []byte) (netip.Addr, uint32, bool) {
	if len(pkt) < 4 {
		return netip.Addr{}, 0, false
	}
	return netip.AddrFrom4([4]byte{pkt[0], pkt[1], pkt[2], pkt[3]}), uint32(len(pkt)), true
}

func ZeroAggregateMultiReturn(p *ruraq.XDP) ruraq.Verdict {
	addr, n, ok := parseZeroAggAddr(p.Bytes())
	if !ok || !addr.Is4() || n == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func ErrnoABIAllow(*ruraq.Syscall) error { return nil }
func ErrnoABIDeny(*ruraq.Syscall) error  { return syscall.EACCES }
func ErrnoABIVariable(_ *ruraq.Syscall) error {
	e := syscall.Errno(syscall.EACCES)
	if os.Getpid() == 1 {
		e = syscall.EPERM
	}
	return e
}
func ErrnoABIBad(*ruraq.Syscall) error { return errors.New("denied") }
func ErrnoABIMixed(_ *ruraq.Syscall) error {
	var result error = syscall.EACCES
	if os.Getpid() == 1 {
		result = io.EOF
	}
	return result
}
func ErrnoABIObserve(_ *ruraq.Tracepoint) {
	if os.Getpid() == 1 {
		return
	}
	println("observed")
}

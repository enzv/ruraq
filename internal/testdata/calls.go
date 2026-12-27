// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"errors"
	"io"
	"net/http"
	"net/netip"
	"os"
	"ruraq.dev"
	"syscall"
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
}

func CallABISixArguments(ctx *ruraq.Tracepoint) {
	if sixArguments(1, 2, 3, 4, 5, 6) == 0 {
		return
	}
}

func CallABIMultipleResults(ctx *ruraq.Tracepoint) {
	value, _ := twoResults(1)
	if value == 0 {
		return
	}
}

func UnsupportedPointerResults(ctx *ruraq.Tracepoint) {
	value, _ := unsupportedPointerResults(1)
	if value == 0 {
		return
	}
}

func MultipleResultsExceedArgumentRegisters(ctx *ruraq.Tracepoint) {
	first, second := tooManyArgumentsWithResults(1, 2, 3, 4, 5)
	if first+second == 0 {
		return
	}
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

func ClosureCapture(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	base := uint32(uint32(pkt[0]))
	add := func(value uint32) uint32 { return base + value }
	packetResult := add(2)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ClosureCaptureAfterMutation(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	base := uint32(uint32(pkt[0]))
	read := func() uint32 { return base }
	base += 4
	packetResult := read()
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ClosureMutatesCapture(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	base := uint32(uint32(pkt[0]))
	add := func(value uint32) uint32 {
		base += value
		return base
	}
	packetResult := add(2) + add(3)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ClosureSharedCapture(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	base := uint32(uint32(pkt[0]))
	add := func(value uint32) uint32 {
		base += value
		return base
	}
	multiply := func(value uint32) uint32 {
		base *= value
		return base
	}
	packetResult := add(2) + multiply(3) + add(1)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ClosureMutatesStruct(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.Drop
	}

	cell := struct{ Left, Right uint32 }{Left: binary.LittleEndian.Uint32(pkt[4:8]), Right: binary.LittleEndian.Uint32(pkt[8:12])}
	update := func(delta uint32) {
		cell.Left += delta
		cell.Right += cell.Left
	}
	update(binary.LittleEndian.Uint32(pkt[12:16]))
	update(binary.LittleEndian.Uint32(pkt[16:20]))
	packetResult := cell.Left*16 + cell.Right
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ClosureSharedStruct(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	cell := struct{ Value uint32 }{Value: uint32(uint32(pkt[0]))}
	increment := func() { cell.Value++ }
	read := func() uint32 { return cell.Value }
	increment()
	increment()
	packetResult := read()
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ClosureMutatesArray(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.Drop
	}

	values := [3]uint32{binary.LittleEndian.Uint32(pkt[4:8]), binary.LittleEndian.Uint32(pkt[8:12]), binary.LittleEndian.Uint32(pkt[12:16])}
	increment := func(index uint32) {
		if index >= uint32(len(values)) {
			return
		}
		values[index]++
	}
	increment(binary.LittleEndian.Uint32(pkt[16:20]))
	increment(binary.LittleEndian.Uint32(pkt[20:24]))
	packetResult := values[0] + values[1]*10 + values[2]*100
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func ClosureInvalidatesNonZeroProof(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	divisor := binary.LittleEndian.Uint32(pkt[4:8])
	if divisor == 0 {
		return 0
	}
	clear := func() { divisor = 0 }
	clear()
	if binary.LittleEndian.Uint32(pkt[0:4])/divisor == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func ClosurePassedToFunctionParameter(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	base := uint32(uint32(pkt[0]))
	read := func() uint32 { return base }
	base += 4
	consume := func(function func() uint32) uint32 { return function() }
	packetResult := consume(read)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

type wordTransform func(uint32) uint32

func addOne(value uint32) uint32 { return value + 1 }

func triple(value uint32) uint32 { return value * 3 }

func IndirectFunctionClosedPhi(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	value := binary.LittleEndian.Uint32(pkt[4:8])
	transform := wordTransform(addOne)
	if binary.LittleEndian.Uint32(pkt[8:12]) != 0 {
		transform = triple
	}
	result := transform(value)
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func IndirectFunctionStaticValue(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	transform := wordTransform(addOne)
	result := transform(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func IndirectFunctionNilTarget(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	var transform wordTransform
	if binary.LittleEndian.Uint32(pkt[8:12]) != 0 {
		transform = addOne
	}
	result := transform(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

type StaticAdder interface {
	Add(uint32) uint32
}

type StaticNumber uint32

func (number StaticNumber) Add(value uint32) uint32 {
	return uint32(number) + value
}

type OtherStaticNumber uint32

func (number OtherStaticNumber) Add(value uint32) uint32 {
	return uint32(number) + value + 100
}

type StaticPointerAdder interface {
	Add(uint32) uint32
}

type StaticPointerNumber struct {
	Value uint32
}

func (number *StaticPointerNumber) Add(value uint32) uint32 {
	number.Value += value
	return number.Value
}

func StaticInterfaceCall(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var adder StaticAdder = StaticNumber(uint32(pkt[0]))
	packetResult := adder.Add(2)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func StaticInterfaceCallAfterMutation(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	number := StaticNumber(uint32(pkt[0]))
	var adder StaticAdder = number
	number += 3
	packetResult := adder.Add(uint32(number))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func StaticInterfacePhiCall(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	condition := uint32(pkt[0])
	value := StaticNumber(uint32(pkt[1]))
	var adder StaticAdder
	if condition == 0 {
		adder = value
	} else {
		adder = value + 1
	}
	packetResult := adder.Add(3)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func DynamicInterfaceTarget(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var adder StaticAdder
	if uint32(pkt[0]) == 0 {
		adder = StaticNumber(1)
	} else {
		adder = OtherStaticNumber(2)
	}
	value := adder.Add(3)
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	return ruraq.Pass
}

func invokeStaticAdder(adder StaticAdder) uint32 {
	return adder.Add(3)
}

func OpenInterfaceTargetRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var adder StaticAdder = StaticNumber(uint32(pkt[0]))
	value := invokeStaticAdder(adder)
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	return ruraq.Pass
}

func StaticPointerInterfaceCall(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	number := StaticPointerNumber{Value: uint32(uint32(pkt[0]))}
	var adder StaticPointerAdder = &number
	result := adder.Add(3)
	packetResult := result*10 + number.Value
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func NilPointerInterfaceCall(ctx *ruraq.XDP) ruraq.Verdict {
	var number *StaticPointerNumber
	var adder StaticPointerAdder = number
	return ruraq.Verdict(adder.Add(3))
}

type AssertScalar uint32

type AssertOtherScalar uint32

type AssertUnhandledScalar uint32

func TypeAssertKnownSuccess(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	input := uint32(uint32(pkt[0]))
	var value any = AssertScalar(input)
	asserted := value.(AssertScalar)
	if uint32(asserted) != input {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(asserted))
	return ruraq.Pass
}

func TypeAssertKnownFailureCommaOK(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var value any = AssertScalar(uint32(pkt[0]))
	asserted, ok := value.(AssertOtherScalar)
	if ok || asserted != 0 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], 1)
	return ruraq.Pass
}

func TypeAssertClosedWorldPhi(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	condition := uint32(pkt[0])
	input := uint32(uint32(pkt[1]))
	var value any
	if condition == 0 {
		value = AssertScalar(input)
	} else {
		value = AssertOtherScalar(input + 100)
	}
	asserted, ok := value.(AssertScalar)
	result := uint32(0x80000000)
	if ok {
		result = uint32(asserted)
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func TypeAssertClosedWorldMayPanicRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}

	var value any
	if uint32(pkt[0]) == 0 {
		value = AssertScalar(1)
	} else {
		value = AssertOtherScalar(2)
	}
	if value.(AssertScalar) == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func TypeSwitchClosedScalarSet(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var value any
	input := uint32(uint32(pkt[1]))
	switch uint32(pkt[0]) {
	case 0:
		value = AssertScalar(input)
	case 1:
		value = AssertOtherScalar(input + 100)
	default:
		value = AssertUnhandledScalar(input + 200)
	}
	result := uint32(0)
	switch concrete := value.(type) {
	case AssertScalar:
		result = uint32(concrete) + 10
	case AssertOtherScalar:
		result = uint32(concrete) + 20
	default:
		result = 30
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func TypeSwitchGroupedScalarCases(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	var value any
	input := uint32(uint32(pkt[1]))
	switch uint32(pkt[0]) {
	case 0:
		value = AssertScalar(input)
	case 1:
		value = AssertOtherScalar(input + 100)
	default:
		value = AssertUnhandledScalar(input + 200)
	}

	result := uint32(0)
	switch value.(type) {
	case AssertScalar, AssertOtherScalar:
		result = 10
	default:
		result = 20
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

type RangeNumber uint32

func MethodValue(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	packetResult := uint32(RangeNumber(binary.LittleEndian.Uint32(pkt[4:8])).Add(binary.LittleEndian.Uint32(pkt[8:12])))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func MethodExpressionValueReceiver(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	add := RangeNumber.Add
	packetResult := uint32(add(RangeNumber(binary.LittleEndian.Uint32(pkt[4:8])), binary.LittleEndian.Uint32(pkt[8:12])))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func (number RangeNumber) Add(value uint32) RangeNumber {
	return number + RangeNumber(value)
}

func (pair RangePair) Bump() uint32 {
	pair.X++
	return uint32(pair.X)*10 + pair.Y
}

func StructMethodValue(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	pair := RangePair{X: uint8(binary.LittleEndian.Uint32(pkt[4:8])), Y: binary.LittleEndian.Uint32(pkt[8:12])}
	packetResult := pair.Bump() + uint32(pair.X)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func (number *RangeNumber) Increment() {
	(*number)++
}

func (number *RangeNumber) ReturnIncrement() uint32 {
	(*number)++
	return uint32(*number)
}

func (pair *RangePair) BumpPointer() uint32 {
	pair.X++
	return uint32(pair.X)*10 + pair.Y
}

func PointerMethod(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	number := RangeNumber(binary.LittleEndian.Uint32(pkt[4:8]))
	number.Increment()
	packetResult := uint32(number)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func MethodExpressionPointerReceiver(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	increment := (*RangeNumber).ReturnIncrement
	number := RangeNumber(binary.LittleEndian.Uint32(pkt[4:8]))
	packetResult := increment(&number) + uint32(number)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func MethodValueSavedValueReceiver(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	number := RangeNumber(binary.LittleEndian.Uint32(pkt[4:8]))
	add := number.Add
	number = 100
	packetResult := uint32(add(binary.LittleEndian.Uint32(pkt[8:12])))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func MethodValueSavedPointerReceiver(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	number := RangeNumber(binary.LittleEndian.Uint32(pkt[4:8]))
	increment := number.ReturnIncrement
	packetResult := increment() + uint32(number)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

type MethodExpressionTarget uint32

func (number MethodExpressionTarget) Add(value uint32) MethodExpressionTarget {
	return number + MethodExpressionTarget(value)
}

func (number MethodExpressionTarget) Sub(value uint32) MethodExpressionTarget {
	return number - MethodExpressionTarget(value)
}

func MethodExpressionFiniteTargetSet(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	operation := MethodExpressionTarget.Add
	if uint32(pkt[0]) != 0 {
		operation = MethodExpressionTarget.Sub
	}
	result := operation(MethodExpressionTarget(binary.LittleEndian.Uint32(pkt[4:8])), binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(result))
	return ruraq.Pass
}

func PointerStructMethod(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	pair := RangePair{X: uint8(binary.LittleEndian.Uint32(pkt[4:8])), Y: binary.LittleEndian.Uint32(pkt[8:12])}
	result := pair.BumpPointer()
	packetResult := result + uint32(pair.X)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func PointerMethodNil(ctx *ruraq.XDP) ruraq.Verdict {
	var number *RangeNumber
	return ruraq.Verdict(number.ReturnIncrement())
}

func variadicCount(values ...uint32) uint32 {
	return uint32(len(values))
}

func variadicIsNil(values ...uint32) uint32 {
	if values == nil {
		return 1
	}
	return 0
}

func variadicReplaceFirst(values ...uint32) uint32 {
	if len(values) == 0 {
		return 0
	}
	values[0] ^= 0xdeadbeef
	return values[0]
}

func variadicWeighted(values ...uint32) uint32 {
	if len(values) != 3 {
		return 0
	}
	return values[0] + 2*values[1] + 3*values[2]
}

func variadicWithPrefix(prefix uint32, values ...uint32) uint32 {
	result := prefix
	for index, value := range values {
		result += uint32(index+1) * value
	}
	return result
}

func nextVariadicArgument(sequence *uint32, value uint32) uint32 {
	*sequence = *sequence*10 + value
	return value
}

type variadicWord uint32

func variadicWordSum(values ...variadicWord) variadicWord {
	var result variadicWord
	for _, value := range values {
		result += value
	}
	return result
}

func VariadicZeroArguments(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	count := variadicCount()
	binary.LittleEndian.PutUint32(pkt[0:4], count)
	if count == 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func VariadicZeroArgumentsIsNil(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	isNil := variadicIsNil()
	binary.LittleEndian.PutUint32(pkt[0:4], isNil)
	if isNil == 1 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func VariadicPackedArguments(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	count := variadicCount(4, 5, 6)
	binary.LittleEndian.PutUint32(pkt[0:4], count)
	if count == 3 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func VariadicPackedValues(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	result := variadicWeighted(4, 5, 6)
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	if result == 32 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func VariadicSliceSpread(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := []uint32{11, 22, 33}
	count := variadicCount(values...)
	binary.LittleEndian.PutUint32(pkt[0:4], count)
	if count == 3 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func VariadicSliceSpreadPreservesBacking(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	values := []uint32{11, 22, 33}
	returned := variadicReplaceFirst(values...)
	binary.LittleEndian.PutUint32(pkt[0:4], returned)
	binary.LittleEndian.PutUint32(pkt[4:8], values[0])
	binary.LittleEndian.PutUint32(pkt[8:12], values[1])
	if returned == 0xdeadbee4 && values[0] == 0xdeadbee4 && values[1] == 22 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func VariadicEmptyNonNilSpread(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := make([]uint32, 0)
	isNil := variadicIsNil(values...)
	binary.LittleEndian.PutUint32(pkt[0:4], isNil)
	if isNil == 0 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func VariadicPrefixAndSpread(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	values := []uint32{2, 3, 5}
	result := variadicWithPrefix(7, values...)
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	if result == 30 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func VariadicArgumentsEvaluatedLeftToRight(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	var sequence uint32
	result := variadicWeighted(
		nextVariadicArgument(&sequence, 1),
		nextVariadicArgument(&sequence, 2),
		nextVariadicArgument(&sequence, 3),
	)
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	binary.LittleEndian.PutUint32(pkt[4:8], sequence)
	if result == 14 && sequence == 123 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func VariadicNamedElementType(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	result := variadicWordSum(variadicWord(4), variadicWord(6))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(result))
	if result == 10 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

var TCProgramArray [4]func(*ruraq.TC) ruraq.Verdict

func TCTailCaller(ctx *ruraq.TC) ruraq.Verdict {
	stage := uint32(0)
	if stage < uint32(len(TCProgramArray)) {
		if TCProgramArray[stage] != nil {
			TCProgramArray[stage](ctx)
		}
	}
	return ruraq.Drop
}

func TCTailCallee(ctx *ruraq.TC) ruraq.Verdict {
	return ruraq.Pass
}

var RuntimeChannel = make(chan int32, 1)

func semanticNoop() {}

func CurrentPID() uint32 {
	return 7
}

func SameNameAsIntrinsic(ctx *ruraq.Tracepoint) {
	if CurrentPID() == 0 {
		return
	}
}

func unrelatedGoroutine() {
	go semanticNoop()
}

func ReachableEntryOnly(ctx *ruraq.Tracepoint) {
}

func ConstantDeadGoroutine(ctx *ruraq.Tracepoint) {
	if false {
		for {
			go semanticNoop()
		}
	}
}

func ConstantComparisonDeadGoroutine(ctx *ruraq.Tracepoint) {
	if 2 < 1 {
		go semanticNoop()
	}
}

func ReachableGoroutine(ctx *ruraq.Tracepoint) {
	go semanticNoop()
}

func ReachableChannelSend(ctx *ruraq.Tracepoint) {
	channel := make(chan int32, 1)
	channel <- 1
}

func ReachableChannelReceive(ctx *ruraq.Tracepoint) {
	channel := make(chan int32, 1)
	HelperOutputs[0] = uint64(<-channel)
}

func ReachableSelect(ctx *ruraq.Tracepoint) {
	select {
	case <-RuntimeChannel:
	}
}

func ReachablePanic(ctx *ruraq.Tracepoint) {
	panic("unavailable in eBPF")
}

func ReachableRecover(ctx *ruraq.Tracepoint) {
	_ = recover()
}

func ReachablePrint(ctx *ruraq.Tracepoint) {
	print("pid", uint32(os.Getpid()), 1, 2, 3)
}

func ReachablePrintln(ctx *ruraq.Tracepoint) {
	println(true)
}

func ReachableDynamicInterface(ctx *ruraq.Tracepoint) {
	var value any = uint32(1)
	_, ok := value.(string)
	if ok {
		return
	}
}

func ReachableDefer(ctx *ruraq.Tracepoint) {
	defer semanticNoop()
}

func mutualFirst(value uint32) uint32 {
	if value == 0 {
		return 0
	}
	return mutualSecond(value - 1)
}

func mutualSecond(value uint32) uint32 {
	return mutualFirst(value)
}

func ReachableMutualRecursion(ctx *ruraq.Tracepoint) {
	if mutualFirst(1) == 0 {
		return
	}
}

func ContextDereference(ctx *ruraq.Tracepoint) {
	copy := *ctx
	if copy.Cookie() == 0 {
		return
	}
}

func DynamicPrintk(ctx *ruraq.Tracepoint) {
	buf := [2]byte{'a', byte(os.Getpid())}
	print(string(buf[:]))
}

type typedNilErr struct{}

func (*typedNilErr) Error() string { return "typed" }

func checkErrForParity(n int) error {
	if n == 0 {
		return nil
	}
	return syscall.EPERM
}

func checkTypedNilErr(n int) error {
	if n == 0 {
		var p *typedNilErr
		return p
	}
	return syscall.EPERM
}

func TypedNilInterface(p *ruraq.XDP) ruraq.Verdict {
	err := checkErrForParity(len(p.Bytes()))
	if err == nil {
		return ruraq.Pass
	}
	if errors.Is(err, syscall.EPERM) {
		return ruraq.Drop
	}
	return ruraq.Pass
}

func TypedNilInterfaceRejected(p *ruraq.XDP) ruraq.Verdict {
	err := checkTypedNilErr(len(p.Bytes()))
	if err == nil {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func unreachableHTTPProbe() {
	if err := http.ListenAndServe(":0", nil); err != nil {
		HelperOutputs[0] = 1
	}
}

func ReachableCallGraphOnly(p *ruraq.XDP) ruraq.Verdict {
	if len(p.Bytes()) < 14 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

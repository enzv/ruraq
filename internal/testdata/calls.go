// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

func ClosureCapture(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	base := uint32(uint32(pkt[0]))
	add := func(value uint32) uint32 { return base + value }
	packetResult := add(2)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func ClosureCaptureAfterMutation(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	base := uint32(uint32(pkt[0]))
	read := func() uint32 { return base }
	base += 4
	packetResult := read()
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func ClosureMutatesCapture(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	base := uint32(uint32(pkt[0]))
	add := func(value uint32) uint32 {
		base += value
		return base
	}
	packetResult := add(2) + add(3)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func ClosureSharedCapture(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func ClosureMutatesStruct(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 20 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func ClosureSharedStruct(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	cell := struct{ Value uint32 }{Value: uint32(uint32(pkt[0]))}
	increment := func() { cell.Value++ }
	read := func() uint32 { return cell.Value }
	increment()
	increment()
	packetResult := read()
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func ClosureMutatesArray(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func ClosureInvalidatesNonZeroProof(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	divisor := binary.LittleEndian.Uint32(pkt[4:8])
	if divisor == 0 {
		return 0
	}
	clear := func() { divisor = 0 }
	clear()
	return ruraq.XDPAction(binary.LittleEndian.Uint32(pkt[0:4]) / divisor)
}

func ClosurePassedToFunctionParameter(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	base := uint32(uint32(pkt[0]))
	read := func() uint32 { return base }
	base += 4
	consume := func(function func() uint32) uint32 { return function() }
	packetResult := consume(read)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

type wordTransform func(uint32) uint32

func addOne(value uint32) uint32 { return value + 1 }

func triple(value uint32) uint32 { return value * 3 }

func IndirectFunctionClosedPhi(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	value := binary.LittleEndian.Uint32(pkt[4:8])
	transform := wordTransform(addOne)
	if binary.LittleEndian.Uint32(pkt[8:12]) != 0 {
		transform = triple
	}
	result := transform(value)
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func IndirectFunctionStaticValue(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	transform := wordTransform(addOne)
	result := transform(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func IndirectFunctionNilTarget(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	var transform wordTransform
	if binary.LittleEndian.Uint32(pkt[8:12]) != 0 {
		transform = addOne
	}
	result := transform(binary.LittleEndian.Uint32(pkt[4:8]))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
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

func StaticInterfaceCall(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var adder StaticAdder = StaticNumber(uint32(pkt[0]))
	packetResult := adder.Add(2)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func StaticInterfaceCallAfterMutation(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	number := StaticNumber(uint32(pkt[0]))
	var adder StaticAdder = number
	number += 3
	packetResult := adder.Add(uint32(number))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func StaticInterfacePhiCall(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func DynamicInterfaceTarget(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var adder StaticAdder
	if uint32(pkt[0]) == 0 {
		adder = StaticNumber(1)
	} else {
		adder = OtherStaticNumber(2)
	}
	value := adder.Add(3)
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	return ruraq.XDPPass
}

func invokeStaticAdder(adder StaticAdder) uint32 {
	return adder.Add(3)
}

func OpenInterfaceTargetRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var adder StaticAdder = StaticNumber(uint32(pkt[0]))
	value := invokeStaticAdder(adder)
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	return ruraq.XDPPass
}

func StaticPointerInterfaceCall(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	number := StaticPointerNumber{Value: uint32(uint32(pkt[0]))}
	var adder StaticPointerAdder = &number
	result := adder.Add(3)
	packetResult := result*10 + number.Value
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func NilPointerInterfaceCall(ctx *ruraq.XDP) ruraq.XDPAction {
	var number *StaticPointerNumber
	var adder StaticPointerAdder = number
	return ruraq.XDPAction(adder.Add(3))
}

type AssertScalar uint32

type AssertOtherScalar uint32

type AssertUnhandledScalar uint32

func TypeAssertKnownSuccess(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	input := uint32(uint32(pkt[0]))
	var value any = AssertScalar(input)
	asserted := value.(AssertScalar)
	if uint32(asserted) != input {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(asserted))
	return ruraq.XDPPass
}

func TypeAssertKnownFailureCommaOK(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var value any = AssertScalar(uint32(pkt[0]))
	asserted, ok := value.(AssertOtherScalar)
	if ok || asserted != 0 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], 1)
	return ruraq.XDPPass
}

func TypeAssertClosedWorldPhi(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func TypeAssertClosedWorldMayPanicRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}

	var value any
	if uint32(pkt[0]) == 0 {
		value = AssertScalar(1)
	} else {
		value = AssertOtherScalar(2)
	}
	_ = value.(AssertScalar)
	return ruraq.XDPPass
}

func TypeSwitchClosedScalarSet(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

func TypeSwitchGroupedScalarCases(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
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
	return ruraq.XDPPass
}

type RangeNumber uint32

func MethodValue(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	packetResult := uint32(RangeNumber(binary.LittleEndian.Uint32(pkt[4:8])).Add(binary.LittleEndian.Uint32(pkt[8:12])))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func MethodExpressionValueReceiver(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	add := RangeNumber.Add
	packetResult := uint32(add(RangeNumber(binary.LittleEndian.Uint32(pkt[4:8])), binary.LittleEndian.Uint32(pkt[8:12])))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func (number RangeNumber) Add(value uint32) RangeNumber {
	return number + RangeNumber(value)
}

func (pair RangePair) Bump() uint32 {
	pair.X++
	return uint32(pair.X)*10 + pair.Y
}

func StructMethodValue(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	pair := RangePair{X: uint8(binary.LittleEndian.Uint32(pkt[4:8])), Y: binary.LittleEndian.Uint32(pkt[8:12])}
	packetResult := pair.Bump() + uint32(pair.X)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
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

func PointerMethod(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	number := RangeNumber(binary.LittleEndian.Uint32(pkt[4:8]))
	number.Increment()
	packetResult := uint32(number)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func MethodExpressionPointerReceiver(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	increment := (*RangeNumber).ReturnIncrement
	number := RangeNumber(binary.LittleEndian.Uint32(pkt[4:8]))
	packetResult := increment(&number) + uint32(number)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func MethodValueSavedValueReceiver(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	number := RangeNumber(binary.LittleEndian.Uint32(pkt[4:8]))
	add := number.Add
	number = 100
	packetResult := uint32(add(binary.LittleEndian.Uint32(pkt[8:12])))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func MethodValueSavedPointerReceiver(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	number := RangeNumber(binary.LittleEndian.Uint32(pkt[4:8]))
	increment := number.ReturnIncrement
	packetResult := increment() + uint32(number)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

type MethodExpressionTarget uint32

func (number MethodExpressionTarget) Add(value uint32) MethodExpressionTarget {
	return number + MethodExpressionTarget(value)
}

func (number MethodExpressionTarget) Sub(value uint32) MethodExpressionTarget {
	return number - MethodExpressionTarget(value)
}

func MethodExpressionFiniteTargetSet(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	operation := MethodExpressionTarget.Add
	if uint32(pkt[0]) != 0 {
		operation = MethodExpressionTarget.Sub
	}
	result := operation(MethodExpressionTarget(binary.LittleEndian.Uint32(pkt[4:8])), binary.LittleEndian.Uint32(pkt[8:12]))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(result))
	return ruraq.XDPPass
}

func PointerStructMethod(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	pair := RangePair{X: uint8(binary.LittleEndian.Uint32(pkt[4:8])), Y: binary.LittleEndian.Uint32(pkt[8:12])}
	result := pair.BumpPointer()
	packetResult := result + uint32(pair.X)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func PointerMethodNil(ctx *ruraq.XDP) ruraq.XDPAction {
	var number *RangeNumber
	return ruraq.XDPAction(number.ReturnIncrement())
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

func VariadicZeroArguments(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	count := variadicCount()
	binary.LittleEndian.PutUint32(pkt[0:4], count)
	if count == 0 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func VariadicZeroArgumentsIsNil(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	isNil := variadicIsNil()
	binary.LittleEndian.PutUint32(pkt[0:4], isNil)
	if isNil == 1 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func VariadicPackedArguments(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	count := variadicCount(4, 5, 6)
	binary.LittleEndian.PutUint32(pkt[0:4], count)
	if count == 3 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func VariadicPackedValues(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	result := variadicWeighted(4, 5, 6)
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	if result == 32 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func VariadicSliceSpread(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := []uint32{11, 22, 33}
	count := variadicCount(values...)
	binary.LittleEndian.PutUint32(pkt[0:4], count)
	if count == 3 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func VariadicSliceSpreadPreservesBacking(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	values := []uint32{11, 22, 33}
	returned := variadicReplaceFirst(values...)
	binary.LittleEndian.PutUint32(pkt[0:4], returned)
	binary.LittleEndian.PutUint32(pkt[4:8], values[0])
	binary.LittleEndian.PutUint32(pkt[8:12], values[1])
	if returned == 0xdeadbee4 && values[0] == 0xdeadbee4 && values[1] == 22 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func VariadicEmptyNonNilSpread(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := make([]uint32, 0)
	isNil := variadicIsNil(values...)
	binary.LittleEndian.PutUint32(pkt[0:4], isNil)
	if isNil == 0 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func VariadicPrefixAndSpread(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	values := []uint32{2, 3, 5}
	result := variadicWithPrefix(7, values...)
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	if result == 30 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func VariadicArgumentsEvaluatedLeftToRight(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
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
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

func VariadicNamedElementType(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	result := variadicWordSum(variadicWord(4), variadicWord(6))
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(result))
	if result == 10 {
		return ruraq.XDPPass
	}
	return ruraq.XDPDrop
}

var TCProgramArray = make(ruraq.ProgramArray[func(*ruraq.TC) ruraq.TCAction], 4)

func TCTailCaller(ctx *ruraq.TC) ruraq.TCAction {
	stage := uint32(0)
	if stage < uint32(len(TCProgramArray)) {
		if TCProgramArray[stage] != nil {
			TCProgramArray[stage](ctx)
		}
	}
	return ruraq.TCShot
}

func TCTailCallee(ctx *ruraq.TC) ruraq.TCAction {
	return ruraq.TCOK
}

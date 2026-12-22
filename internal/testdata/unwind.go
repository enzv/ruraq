// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

func DeferLIFO(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	captured := binary.LittleEndian.Uint32(pkt[0:4])
	defer binary.LittleEndian.PutUint32(pkt[0:4], 1)
	defer binary.LittleEndian.PutUint32(pkt[0:4], 2)
	defer binary.LittleEndian.PutUint32(pkt[4:8], captured)
	binary.LittleEndian.PutUint32(pkt[0:4], 9)
	return 0
}

func DeferArgumentTiming(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := uint32(1)
	defer binary.LittleEndian.PutUint32(pkt[0:4], value)
	value = 2
	return 0
}

func DeferInBranch(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	if uint32(pkt[0]) != 0 {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 2)
	} else {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 1)
	}
	return 0
}

func DeferConditionalOrder(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	defer binary.LittleEndian.PutUint32(pkt[4:8], 1)
	if uint32(pkt[0]) != 0 {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 2)
	}
	return 0
}

func DeferMultipleReturns(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	if uint32(pkt[0]) == 0 {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 3)
		return 0
	}
	defer binary.LittleEndian.PutUint32(pkt[4:8], 4)
	return 0
}

func DeferInLoop(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	for index := uint32(0); index < 2; index++ {
		defer binary.LittleEndian.PutUint32(pkt[0:4], index)
	}
	return 0
}

func DeferEightCalls(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	for index := uint32(0); index < 8; index++ {
		defer binary.LittleEndian.PutUint32(pkt[0:4], index)
	}
	return 0
}

func DeferLoopOverCapacityRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	for index := uint32(0); index < 9; index++ {
		defer binary.LittleEndian.PutUint32(pkt[0:4], index)
	}
	return 0
}

func deferredNamedResult(value uint32) (result uint32) {
	a, b, c, d, e := uint32(1), uint32(2), uint32(3), uint32(4), uint32(5)
	defer func() { result += value + a + b + c + d + e }()
	defer func() { result *= 3 }()
	result = 11
	value = 9
	return
}

func DeferNamedResultClosures(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	result := deferredNamedResult(5)
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func DeferOpaqueContextCaptureRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	defer func() { _ = ctx.Bytes() }()
	return ruraq.XDPPass
}

func RecoverOutsideDefer(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	if recover() != nil {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], 42)
	return ruraq.XDPPass
}

func RecoverOutsideDeferCommaOk(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value, ok := recover().(uint32)
	if ok || value != 0 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], 42)
	return ruraq.XDPPass
}

func RecoverInsideDeferredFunctionRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	defer func() { _ = recover() }()
	return ruraq.XDPPass
}

func RecoverOutsideDeferSingleResultAssertionRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	return ruraq.XDPAction(recover().(uint32))
}

func panicWithoutRecovery() {
	panic("unhandled panic")
}

func ExplicitPanicInHelperRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	panicWithoutRecovery()
	return ruraq.XDPPass
}

func recoverExplicitPanic() (result uint32) {
	defer func() {
		result = 42
		_ = recover()
	}()
	panic("caught")
}

func RecoverExplicitPanic(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	if recoverExplicitPanic() != 42 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], 42)
	return ruraq.XDPPass
}

func recoverPanicThreeDefers() (result uint32) {
	defer func() { result = result*10 + 1 }()
	defer func() { result = result*10 + 2 }()
	defer func() {
		result = result*10 + 3
		_ = recover()
	}()
	panic("three defers")
}

func RecoverExplicitPanicThreeDefers(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := recoverPanicThreeDefers()
	if value != 321 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	return ruraq.XDPPass
}

func recoverConditionalPanic(panicNow bool) (result uint32) {
	defer func() {
		result += 10
		_ = recover()
	}()
	result = 20
	if panicNow {
		panic("conditional panic")
	}
	result++
	return
}

func RecoverExplicitPanicConditional(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	result := recoverConditionalPanic(uint32(pkt[0]) != 0)
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.XDPPass
}

func recoverConditionalDeferNotOnEveryPanicPath(panicNow, installRecovery bool) (result uint32) {
	if installRecovery {
		defer func() { _ = recover() }()
	}
	if panicNow {
		panic("not always recovered")
	}
	return 1
}

func RecoverConditionalDeferWithoutCoverageRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 2 {
		return ruraq.XDPDrop
	}

	return ruraq.XDPAction(recoverConditionalDeferNotOnEveryPanicPath(uint32(pkt[0]) != 0, uint32(pkt[1]) != 0))
}

func recoverPanicFourDefers() (result uint32) {
	defer func() { result = result*10 + 1 }()
	defer func() { result = result*10 + 2 }()
	defer func() { result = result*10 + 3 }()
	defer func() {
		result = result*10 + 4
		_ = recover()
	}()
	panic("four defers")
}

func RecoverExplicitPanicFourDefersRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	return ruraq.XDPAction(recoverPanicFourDefers())
}

func recoverPanicPayloadObserved() (result uint32) {
	defer func() {
		if recover() != nil {
			result = 42
		}
	}()
	panic("caught")
}

func RecoverExplicitPanicPayloadObservedRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	return ruraq.XDPAction(recoverPanicPayloadObserved())
}

func TCDeferStore(ctx *ruraq.TC) ruraq.TCAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.TCShot
	}

	defer binary.LittleEndian.PutUint32(pkt[0:4], 0x12345678)
	return ruraq.TCOK
}

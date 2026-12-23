// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

func DeferLIFO(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	captured := binary.LittleEndian.Uint32(pkt[0:4])
	defer binary.LittleEndian.PutUint32(pkt[0:4], 1)
	defer binary.LittleEndian.PutUint32(pkt[0:4], 2)
	defer binary.LittleEndian.PutUint32(pkt[4:8], captured)
	binary.LittleEndian.PutUint32(pkt[0:4], 9)
	return 0
}

func DeferArgumentTiming(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := uint32(1)
	defer binary.LittleEndian.PutUint32(pkt[0:4], value)
	value = 2
	return 0
}

func DeferInBranch(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	if uint32(pkt[0]) != 0 {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 2)
	} else {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 1)
	}
	return 0
}

func DeferConditionalOrder(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	defer binary.LittleEndian.PutUint32(pkt[4:8], 1)
	if uint32(pkt[0]) != 0 {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 2)
	}
	return 0
}

func DeferMultipleReturns(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	if uint32(pkt[0]) == 0 {
		defer binary.LittleEndian.PutUint32(pkt[4:8], 3)
		return 0
	}
	defer binary.LittleEndian.PutUint32(pkt[4:8], 4)
	return 0
}

func DeferInLoop(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	for index := uint32(0); index < 2; index++ {
		defer binary.LittleEndian.PutUint32(pkt[0:4], index)
	}
	return 0
}

func DeferEightCalls(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	for index := uint32(0); index < 8; index++ {
		defer binary.LittleEndian.PutUint32(pkt[0:4], index)
	}
	return 0
}

func DeferLoopOverCapacityRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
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

func DeferNamedResultClosures(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	result := deferredNamedResult(5)
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.Pass
}

func DeferOpaqueContextCaptureRejected(ctx *ruraq.XDP) ruraq.Verdict {
	defer func() { _ = ctx.Bytes() }()
	return ruraq.Pass
}

func RecoverOutsideDefer(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	if recover() != nil {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], 42)
	return ruraq.Pass
}

func RecoverOutsideDeferCommaOk(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value, ok := recover().(uint32)
	if ok || value != 0 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], 42)
	return ruraq.Pass
}

func RecoverInsideDeferredFunctionRejected(ctx *ruraq.XDP) ruraq.Verdict {
	defer func() { _ = recover() }()
	return ruraq.Pass
}

func RecoverOutsideDeferSingleResultAssertionRejected(ctx *ruraq.XDP) ruraq.Verdict {
	return ruraq.Verdict(recover().(uint32))
}

func panicWithoutRecovery() {
	panic("unhandled panic")
}

func ExplicitPanicInHelperRejected(ctx *ruraq.XDP) ruraq.Verdict {
	panicWithoutRecovery()
	return ruraq.Pass
}

func recoverExplicitPanic() (result uint32) {
	defer func() {
		result = 42
		_ = recover()
	}()
	panic("caught")
}

func RecoverExplicitPanic(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	if recoverExplicitPanic() != 42 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], 42)
	return ruraq.Pass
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

func RecoverExplicitPanicThreeDefers(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	value := recoverPanicThreeDefers()
	if value != 321 {
		return ruraq.Drop
	}
	binary.LittleEndian.PutUint32(pkt[0:4], value)
	return ruraq.Pass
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

func RecoverExplicitPanicConditional(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	result := recoverConditionalPanic(uint32(pkt[0]) != 0)
	binary.LittleEndian.PutUint32(pkt[4:8], result)
	return ruraq.Pass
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

func RecoverConditionalDeferWithoutCoverageRejected(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 2 {
		return ruraq.Drop
	}

	_ = recoverConditionalDeferNotOnEveryPanicPath(uint32(pkt[0]) != 0, uint32(pkt[1]) != 0)
	return ruraq.Pass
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

func RecoverExplicitPanicFourDefersRejected(ctx *ruraq.XDP) ruraq.Verdict {
	_ = recoverPanicFourDefers()
	return ruraq.Pass
}

func recoverPanicPayloadObserved() (result uint32) {
	defer func() {
		if recover() != nil {
			result = 42
		}
	}()
	panic("caught")
}

func RecoverExplicitPanicPayloadObservedRejected(ctx *ruraq.XDP) ruraq.Verdict {
	_ = recoverPanicPayloadObserved()
	return ruraq.Pass
}

func TCDeferStore(ctx *ruraq.TC) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.Drop
	}

	defer binary.LittleEndian.PutUint32(pkt[0:4], 0x12345678)
	return ruraq.Pass
}

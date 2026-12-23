// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"os"

	"ruraq.dev"
)

func factorialRecursive(n uint32) uint32 {
	if n == 0 {
		return 1
	}
	return n * factorialRecursive(n-1)
}

func FactorialConstants(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	var value uint32
	switch binary.LittleEndian.Uint32(pkt[0:4]) {
	case 0:
		value = factorialRecursive(0)
	case 1:
		value = factorialRecursive(1)
	case 2:
		value = factorialRecursive(2)
	case 3:
		value = factorialRecursive(3)
	case 4:
		value = factorialRecursive(4)
	case 5:
		value = factorialRecursive(5)
	case 6:
		value = factorialRecursive(6)
	case 7:
		value = factorialRecursive(7)
	case 8:
		value = factorialRecursive(8)
	case 9:
		value = factorialRecursive(9)
	case 10:
		value = factorialRecursive(10)
	case 11:
		value = factorialRecursive(11)
	case 12:
		value = factorialRecursive(12)
	default:
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[4:8], value)
	return ruraq.XDPPass
}

func evenRecursive(n uint32) uint32 {
	if n == 0 {
		return 1
	}
	return oddRecursive(n - 1)
}

func oddRecursive(n uint32) uint32 {
	if n == 0 {
		return 0
	}
	return evenRecursive(n - 1)
}

func MutualRecursionConstants(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], evenRecursive(8))
	return ruraq.XDPPass
}

func FactorialBoundedInput(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	n := binary.LittleEndian.Uint32(pkt[0:4])
	if n > 15 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[4:8], factorialRecursive(n))
	return ruraq.XDPPass
}

func FactorialBeyondSpecializationLimit(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	n := binary.LittleEndian.Uint32(pkt[0:4])
	if n > 16 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[4:8], factorialRecursive(n))
	return ruraq.XDPPass
}

func FactorialBeyondDepthBudget(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	n := binary.LittleEndian.Uint32(pkt[0:4])
	if n != 65 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[4:8], factorialRecursive(n))
	return ruraq.XDPPass
}

func MutualRecursionBoundedInput(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	n := binary.LittleEndian.Uint32(pkt[0:4])
	if n > 8 {
		return ruraq.XDPDrop
	}
	binary.LittleEndian.PutUint32(pkt[4:8], evenRecursive(n))
	return ruraq.XDPPass
}

func UnboundedRecursiveInput(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], factorialRecursive(binary.LittleEndian.Uint32(pkt[0:4])))
	return ruraq.XDPPass
}

func UnboundedMutualRecursiveInput(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], evenRecursive(binary.LittleEndian.Uint32(pkt[0:4])))
	return ruraq.XDPPass
}

func divergingRecursive(n uint32) uint32 {
	return divergingRecursive(n)
}

func NonTerminatingConstantRecursion(ctx *ruraq.XDP) ruraq.XDPAction {
	return ruraq.XDPAction(divergingRecursive(0))
}

func recursive(value uint32) uint32 {
	return recursive(value)
}

func RecursiveCall(ctx *ruraq.Tracepoint) {
	_ = int32(recursive(uint32(os.Getpid())))
}

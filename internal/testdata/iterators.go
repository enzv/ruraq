// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"iter"
)
import "ruraq.dev"

func rangeValues(yield func(uint32) bool) {
	for value := uint32(1); value <= 3; value++ {
		if !yield(value) {
			return
		}
	}
}

func rangeIndexed(yield func(uint32, uint32) bool) {
	for index, value := range [3]uint32{1, 2, 3} {
		if !yield(uint32(index), value) {
			return
		}
	}
}

func rangeValuesIgnoringFalse(yield func(uint32) bool) {
	for value := uint32(1); value <= 3; value++ {
		yield(value)
	}
}

func rangeValuesPanicking(yield func(uint32) bool) {
	if !yield(1) {
		return
	}
	panic("iterator panic")
}

func RangeFuncSum(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var sum uint32
	for value := range rangeValues {
		sum += value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.XDPPass
}

func RangeFuncTwoValues(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var weighted uint32
	for index, value := range iter.Seq2[uint32, uint32](rangeIndexed) {
		weighted += index * value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], weighted)
	return ruraq.XDPPass
}

func RangeFuncSeq(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}
	var sum uint32
	for value := range iter.Seq[uint32](rangeValues) {
		sum += value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.XDPPass
}

func RangeFuncContinue(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var sum uint32
	for value := range rangeValues {
		if value == 2 {
			continue
		}
		sum += value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.XDPPass
}

func RangeFuncBreak(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var sum uint32
	for value := range rangeValues {
		sum += value
		if value == 2 {
			break
		}
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.XDPPass
}

func RangeFuncLabeledExit(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var sum uint32
outer:
	for value := range rangeValues {
		if value == 2 {
			break outer
		}
		sum += value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.XDPPass
}

func RangeFuncReturn(ctx *ruraq.XDP) ruraq.XDPAction {
	for value := range rangeValues {
		if value == 2 {
			return ruraq.XDPDrop
		}
	}
	return ruraq.XDPPass
}

func RangeFuncIgnoringFalseRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var sum uint32
	for value := range rangeValuesIgnoringFalse {
		sum += value
	}
	binary.LittleEndian.PutUint32(pkt[0:4], sum)
	return ruraq.XDPPass
}

func RangeFuncIteratorPanicRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	for value := range rangeValuesPanicking {
		_ = value
	}
	return ruraq.XDPPass
}

func rangeValuesUnbounded(yield func(uint32) bool) {
	for value := uint32(0); ; value++ {
		if !yield(value) {
			return
		}
	}
}

func recursiveRangeHelper() {
	recursiveRangeHelper()
}

func recursiveRangeValues(yield func(uint32) bool) {
	recursiveRangeHelper()
	if !yield(1) {
		return
	}
}

func selectRangeValues(seq iter.Seq[uint32]) iter.Seq[uint32] {
	return seq
}

func RangeFuncUnboundedRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	for value := range rangeValuesUnbounded {
		_ = value
	}
	return ruraq.XDPPass
}

func RangeFuncRecursiveRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	for value := range recursiveRangeValues {
		_ = value
	}
	return ruraq.XDPPass
}

func RangeFuncDynamicRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	for value := range selectRangeValues(iter.Seq[uint32](rangeValues)) {
		_ = value
	}
	return ruraq.XDPPass
}

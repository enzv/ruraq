// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package loopplan

func AscendingStep() {
	for index := uint32(1); index < 10; index += 3 {
	}
}

func DescendingStep() {
	for index := int32(10); index > 0; index -= 3 {
	}
}

func DescendingInclusive() {
	for index := int32(10); index >= 2; index -= 2 {
	}
}

func ReversedCondition() {
	for index := int32(5); 0 < index; index-- {
	}
}

func ExactUnequalStride() {
	for index := uint32(0); index != 12; index += 3 {
	}
}

func UnreachableUnequalStride() {
	for index := uint32(0); index != 10; index += 4 {
	}
}

func AscendingWrap() {
	for index := uint8(254); index <= 255; index++ {
	}
}

func DynamicDescending(limit uint32) {
	for index := uint32(15); index > limit; index-- {
	}
}

func DynamicNonUnit(limit uint32) {
	for index := uint32(0); index < limit; index += 2 {
	}
}

func DynamicInclusive(limit uint32) {
	for index := uint32(0); index <= limit; index++ {
	}
}

func DynamicStringLength(value string) {
	for index := 0; index < len(value); index++ {
	}
}

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package loopplan

func AscendingStatic() {
	index := uint8(1)
	for {
		if index >= uint8(6) {
			break
		}
		index++
	}
}

func DescendingStatic() {
	index := int8(7)
	for {
		if index <= int8(2) {
			break
		}
		index--
	}
}

func AscendingDynamic(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit {
			break
		}
		index++
	}
}

func DynamicStride(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit {
			break
		}
		index += 2
	}
}

func MutatedBound(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit {
			break
		}
		limit++
		index++
	}
}

func SkippedProgress(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit {
			break
		}
		if index == 1 {
			continue
		}
		index++
	}
}

func WrongDirection() {
	index := uint32(0)
	for {
		if index <= 5 {
			break
		}
		index++
	}
}

func InclusiveWrap() {
	index := uint8(254)
	for {
		if index > uint8(255) {
			break
		}
		index++
	}
}

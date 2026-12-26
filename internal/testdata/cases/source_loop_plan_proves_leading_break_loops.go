// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loops
func ascendingStatic() {
	index := uint8(1)
	for {
		if index >= uint8(6) { break }
		index++
	}
}
func descendingStatic() {
	index := int8(7)
	for {
		if index <= int8(2) { break }
		index--
	}
}
func ascendingDynamic(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit { break }
		index++
	}
}
func dynamicStride(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit { break }
		index += 2
	}
}
func mutatedBound(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit { break }
		limit++
		index++
	}
}
func skippedProgress(limit uint32) {
	index := uint32(0)
	for {
		if index >= limit { break }
		if index == 1 { continue }
		index++
	}
}
func wrongDirection() {
	index := uint32(0)
	for {
		if index <= 5 { break }
		index++
	}
}
func inclusiveWrap() {
	index := uint8(254)
	for {
		if index > uint8(255) { break }
		index++
	}
}

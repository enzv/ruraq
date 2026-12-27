// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package loopplan

func Static() {
	for index := uint32(0); index < 32; index++ {
	}
}

func Dynamic(limit uint32) {
	for index := uint32(0); index < limit; index++ {
	}
}

func Mutated() {
	limit := uint32(8)
	for index := uint32(0); index < limit; index++ {
		limit--
	}
}

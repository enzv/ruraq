// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package netlib

var DefaultWeight uint32 = 7

//ruraq:map pin
var counters = make(map[uint32]uint64, 16)

func foldWeight(x, n uint32) uint32 {
	sum := x
	for i := range uint32(8) {
		if i >= n {
			break
		}
		v := (sum ^ (i * 31)) + ((sum >> 3) & 0xff)
		if v&1 == 0 {
			sum += (v ^ 0x5a) + i + 1
		} else {
			sum ^= (v + 17) ^ (i << 2)
		}
		if v&2 != 0 {
			sum += (v >> 1) ^ 0x13
		} else {
			sum += (v << 1) ^ 0x29
		}
	}
	return sum
}

//ruraq:export score_flow
func ScoreFlow(key, n uint32) uint32 {
	a := foldWeight(DefaultWeight, n)
	b := foldWeight(key, n)
	total := a + b
	counters[key] = uint64(total)
	return total
}

//ruraq:export
func ResetKey(key uint32) {
	counters[key] = 0
}

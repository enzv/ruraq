// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq


var Shared = make(map[uint32]uint32, 8)

func FirstMapEntry(ctx *ruraq.Tracepoint) {
	Shared[1] = 11
}

func SecondEntry(ctx *ruraq.Tracepoint) {
	Shared[2] = 22
}

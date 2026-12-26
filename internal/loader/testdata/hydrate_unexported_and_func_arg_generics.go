// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package genpkg

type pairItem struct {
	Key uint32
}

func sortPair[E any](a, b E, cmp func(x, y E) int) E {
	if cmp(a, b) <= 0 {
		return a
	}
	return b
}

func Apply[T any, F func(a, b T) int](a, b T, f F) int {
	return f(a, b)
}

func cmpItem(a, b pairItem) int {
	if a.Key < b.Key {
		return -1
	}
	if a.Key > b.Key {
		return 1
	}
	return 0
}

func cmpU32(a, b uint32) int {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

func EntryUnexported(a, b uint32) uint32 {
	res := sortPair(pairItem{Key: a}, pairItem{Key: b}, cmpItem)
	return res.Key
}

func EntryFuncArg(a, b uint32) int {
	return Apply[uint32, func(a, b uint32) int](a, b, cmpU32)
}

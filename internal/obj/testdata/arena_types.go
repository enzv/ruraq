// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package arena_test

type Node struct {
	Val  uint64
	Next *Node
}

type Tree struct {
	Key   uint32
	Left  *Tree
	Right *Tree
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

//ruraq:structopstable sched_ext_ops
var Ops struct{}

var initCount [1]uint64

//ruraq:section struct_ops.s/init
func Init() int32 {
	initCount[0]++
	return 0
}

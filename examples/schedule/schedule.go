// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"ruraq.dev"
)

//ruraq:structopstable sched_ext_ops
var Ops struct{}

var initCount = make(ruraq.Array[uint64], 1)

//ruraq:section struct_ops.s/init
func Init() int32 {
	if c := initCount.Lookup(0); c != nil {
		initCount.Update(0, *c+1)
	}
	return 0
}

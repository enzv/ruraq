// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package testpkg

import "ruraq.dev"

//ruraq:structopstable example_ops
var OpsA struct{}

//ruraq:section struct_ops/init
func InitA() int32 { return 0 }

//ruraq:section struct_ops/finish
func FinishA(val int32) int32 { return val + 1 }

func Ingress(ctx *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package structops

import "ruraq.dev"

//ruraq:structopstable example_ops
var OpsA struct{}

//ruraq:section struct_ops/init
func InitA() int32 { return 0 }

//ruraq:section struct_ops/finish
func FinishA(val int32) int32 { return val + 1 }

func Ingress(ctx *ruraq.XDP) ruraq.Verdict { return ruraq.Pass }

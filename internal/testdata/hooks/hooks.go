// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package hooks

import "ruraq.dev"

var Observed [4]int32

func ExplicitTCX(ctx *ruraq.TC) ruraq.Verdict {
	if len(ctx.Bytes()) >= 14 {
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ExplicitCgroupIngress(ctx *ruraq.CgroupSKB) bool {
	return len(ctx.Bytes()) > 0
}

//ruraq:section cgroup_skb/egress
func ExplicitCgroupEgress(c *ruraq.CgroupSKB) ruraq.Verdict {
	if len(c.Bytes()) > 0 {
		c.ReportCongestion()
		return ruraq.Pass
	}
	return ruraq.Drop
}

func ExplicitSocketFilter(ctx *ruraq.SocketFilter) int {
	if len(ctx.Bytes()) >= 14 {
		return 64
	}
	return 0
}

//ruraq:section fentry/bpf_fentry_test2
func VoidPrefixFentry(a int32) {
	Observed[0] = a
}

//ruraq:section fexit/bpf_fentry_test2
func VoidFexit(_ int32, _ uint64, result int32) {
	Observed[1] = result
}

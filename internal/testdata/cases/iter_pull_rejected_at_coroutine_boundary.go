// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"iter"

	"ruraq.dev"
)

func PullRejected(_ *ruraq.XDP) ruraq.Verdict {
	_, _ = iter.Pull[uint32](nil)
	return ruraq.Pass
}

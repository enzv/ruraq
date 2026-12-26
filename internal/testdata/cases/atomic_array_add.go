// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package testpkg
import("sync/atomic";"ruraq.dev")
var counts [4]atomic.Uint64
var signed [4]atomic.Int64
func Count(*ruraq.Tracepoint){counts[1].Add(1);if signed[2].Add(-1)==0{counts[0].Add(1)}}

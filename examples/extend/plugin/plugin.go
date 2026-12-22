// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package plugin

import "ruraq.dev"

//ruraq:section freplace/policy_verdict
func AllowAll(mode int32) int32 {
	_ = mode
	return int32(ruraq.XDPPass)
}

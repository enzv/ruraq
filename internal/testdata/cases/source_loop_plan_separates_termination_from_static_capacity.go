// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loops
func static() { for index := uint32(0); index < 32; index++ {} }
func dynamic(limit uint32) { for index := uint32(0); index < limit; index++ {} }
func mutated() {
	limit := uint32(8)
	for index := uint32(0); index < limit; index++ { limit-- }
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loops
func ascendingStep() { for index := uint32(1); index < 10; index += 3 {} }
func descendingStep() { for index := int32(10); index > 0; index -= 3 {} }
func descendingInclusive() { for index := int32(10); index >= 2; index -= 2 {} }
func reversedCondition() { for index := int32(5); 0 < index; index-- {} }
func exactUnequalStride() { for index := uint32(0); index != 12; index += 3 {} }
func unreachableUnequalStride() { for index := uint32(0); index != 10; index += 4 {} }
func ascendingWrap() { for index := uint8(254); index <= 255; index++ {} }
func dynamicDescending(limit uint32) { for index := uint32(15); index > limit; index-- {} }
func dynamicNonUnit(limit uint32) { for index := uint32(0); index < limit; index += 2 {} }
func dynamicInclusive(limit uint32) { for index := uint32(0); index <= limit; index++ {} }
func dynamicStringLength(value string) { for index := 0; index < len(value); index++ {} }

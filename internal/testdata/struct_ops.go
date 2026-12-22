// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

var structOpsValues = [2]uint32{0x6b736f70, 0}

func StructOpsRegister() int32 {
	structOpsValues[1] = structOpsValues[0]*3 + 7
	return 0
}

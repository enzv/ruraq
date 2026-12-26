// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"unsafe"

	"ruraq.dev"
)

func WriteRodataString(_ *ruraq.XDP) ruraq.Verdict {
	s := "hello"
	b := unsafe.Slice(unsafe.StringData(s), len(s))
	b[0] = 'X'
	return ruraq.Pass
}

func ForgeUintptr(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	p := (*uint32)(unsafe.Pointer(uintptr(pkt[0]) + 1))
	if *p == 0 {
		return ruraq.Drop
	}
	return ruraq.Pass
}

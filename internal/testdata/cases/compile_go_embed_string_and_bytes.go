// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	_ "embed"

	"ruraq.dev"
)

//go:embed sig/magic.bin
var magicStr string

//go:embed sig/magic.bin
var magicRO []byte

func FilterEmbed(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 8 {
		return ruraq.Pass
	}
	if len(magicRO) == 6 && pkt[0] == magicRO[0] && pkt[5] == magicRO[5] && len(magicStr) == 6 && magicStr[0] == 'R' {
		return ruraq.Drop
	}
	return ruraq.Pass
}

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package embedsig

import (
	_ "embed"

	"ruraq.dev"
)

//go:embed sig/magic.txt
var magicStr string

//go:embed sig/magic.txt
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

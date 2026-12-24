// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package plugin

import (
	_ "embed"

	"golang.org/x/sys/unix"
)

const (
	tcpFlagFIN uint32 = 0x01
	tcpFlagSYN uint32 = 0x02

	actionPass int32 = 0
	actionDrop int32 = 1
)

//go:embed signatures.txt
var blockedSignatures string

//ruraq:section freplace/evaluate_payload
func EvaluatePayloadHotPatch(protoAndFlags, _ uint32, sig uint32) int32 {
	proto := protoAndFlags & 0xff
	flags := (protoAndFlags >> 8) & 0xff
	if proto == unix.IPPROTO_TCP {
		if flags&(tcpFlagSYN|tcpFlagFIN) == (tcpFlagSYN | tcpFlagFIN) {
			return actionDrop
		}
		if flags == 0 {
			return actionDrop
		}
	}
	const sigLineLen = 5
	for slot := range len(blockedSignatures) / sigLineLen {
		off := slot * sigLineLen
		if off+4 > len(blockedSignatures) {
			break
		}
		entry := uint32(blockedSignatures[off])<<24 |
			uint32(blockedSignatures[off+1])<<16 |
			uint32(blockedSignatures[off+2])<<8 |
			uint32(blockedSignatures[off+3])
		if sig == entry {
			return actionDrop
		}
	}
	return actionPass
}

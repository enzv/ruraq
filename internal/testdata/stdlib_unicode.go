// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"unicode"
	"unicode/utf8"

	"ruraq.dev"
)

func StdlibAuditUTF8ValidAndLen(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	r := rune(int32(binary.LittleEndian.Uint32(pkt[0:4])))
	var valid uint32
	if utf8.ValidRune(r) {
		valid = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], valid)
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(int32(utf8.RuneLen(r))))
	return ruraq.Pass
}

func StdlibAuditUnicodeCase(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	r := rune(binary.LittleEndian.Uint32(pkt[0:4]))
	binary.LittleEndian.PutUint32(pkt[4:8], uint32(unicode.ToLower(r)))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(unicode.ToUpper(r)))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(unicode.SimpleFold(r)))
	return ruraq.Pass
}

func StdlibAuditUtf8DecodeLastRune(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	buf := [8]byte{pkt[0], pkt[1], pkt[2], pkt[3], pkt[4], pkt[5], pkt[6], pkt[7]}
	r, sz := utf8.DecodeLastRuneInString(string(buf[:]))
	binary.LittleEndian.PutUint32(pkt[8:12], uint32(r))
	binary.LittleEndian.PutUint32(pkt[12:16], uint32(sz))
	return ruraq.Pass
}

func StdlibAuditUnicodeUpper(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	r := rune(binary.LittleEndian.Uint32(pkt[0:4]))
	var v uint32
	if unicode.IsUpper(r) {
		v = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], v)
	return ruraq.Pass
}

func StdlibAuditUnicodeDigit(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}
	r := rune(binary.LittleEndian.Uint32(pkt[0:4]))
	var v uint32
	if unicode.IsDigit(r) {
		v = 1
	}
	binary.LittleEndian.PutUint32(pkt[8:12], v)
	return ruraq.Pass
}

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

const (
	byteSpectrum0 = "\x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f\x20\x21\x22\x23\x24\x25\x26\x27\x28\x29\x2a\x2b\x2c\x2d\x2e\x2f\x30\x31\x32\x33\x34\x35\x36\x37\x38\x39\x3a\x3b\x3c\x3d\x3e\x3f"
	byteSpectrum1 = "\x40\x41\x42\x43\x44\x45\x46\x47\x48\x49\x4a\x4b\x4c\x4d\x4e\x4f\x50\x51\x52\x53\x54\x55\x56\x57\x58\x59\x5a\x5b\x5c\x5d\x5e\x5f\x60\x61\x62\x63\x64\x65\x66\x67\x68\x69\x6a\x6b\x6c\x6d\x6e\x6f\x70\x71\x72\x73\x74\x75\x76\x77\x78\x79\x7a\x7b\x7c\x7d\x7e\x7f"
	byteSpectrum2 = "\x80\x81\x82\x83\x84\x85\x86\x87\x88\x89\x8a\x8b\x8c\x8d\x8e\x8f\x90\x91\x92\x93\x94\x95\x96\x97\x98\x99\x9a\x9b\x9c\x9d\x9e\x9f\xa0\xa1\xa2\xa3\xa4\xa5\xa6\xa7\xa8\xa9\xaa\xab\xac\xad\xae\xaf\xb0\xb1\xb2\xb3\xb4\xb5\xb6\xb7\xb8\xb9\xba\xbb\xbc\xbd\xbe\xbf"
	byteSpectrum3 = "\xc0\xc1\xc2\xc3\xc4\xc5\xc6\xc7\xc8\xc9\xca\xcb\xcc\xcd\xce\xcf\xd0\xd1\xd2\xd3\xd4\xd5\xd6\xd7\xd8\xd9\xda\xdb\xdc\xdd\xde\xdf\xe0\xe1\xe2\xe3\xe4\xe5\xe6\xe7\xe8\xe9\xea\xeb\xec\xed\xee\xef\xf0\xf1\xf2\xf3\xf4\xf5\xf6\xf7\xf8\xf9\xfa\xfb\xfc\xfd\xfe\xff"
)

func stringByteDigest(value string) uint32 {
	hash := uint32(2166136261)
	for index := 0; index < len(value); index++ {
		hash ^= uint32(value[index])
		hash *= 16777619
	}
	return hash
}

func stringBoundary32Fingerprint(value string) uint32 {
	fingerprint := uint32(len(value))
	if len(value) > 31 {
		fingerprint = fingerprint*33 + uint32(value[31])
	}
	return fingerprint
}

func stringBoundary64Fingerprint(value string) uint32 {
	fingerprint := uint32(len(value))
	if len(value) > 31 {
		fingerprint = fingerprint*33 + uint32(value[31])
	}
	if len(value) > 32 {
		fingerprint = fingerprint*33 + uint32(value[32])
	}
	if len(value) > 63 {
		fingerprint = fingerprint*33 + uint32(value[63])
	}
	return fingerprint
}

func stringBoundary128Fingerprint(value string) uint32 {
	fingerprint := uint32(len(value))
	if len(value) > 31 {
		fingerprint = fingerprint*33 + uint32(value[31])
	}
	if len(value) > 32 {
		fingerprint = fingerprint*33 + uint32(value[32])
	}
	if len(value) > 63 {
		fingerprint = fingerprint*33 + uint32(value[63])
	}
	if len(value) > 64 {
		fingerprint = fingerprint*33 + uint32(value[64])
	}
	if len(value) > 127 {
		fingerprint = fingerprint*33 + uint32(value[127])
	}
	return fingerprint
}

func stringIdentity(value string) string {
	return value
}

func StringLiteralLength(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := "a\x00é"
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(len(value)))
	return ruraq.XDPPass
}

func StringBytesConversionCopies(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	bytes := []byte{0x61, 0x00, 0xc3, 0xa9}
	value := string(bytes)
	bytes[0] = 'z'
	result := uint32(value[0])*100 + uint32(len(value))
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StringRangeInvalidUTF8(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := string([]byte{0x61, 0xff, 0xc3, 0xa9})
	var result uint32
	for index, character := range value {
		result += uint32(index+1) * uint32(character)
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StringConcatAndCompare(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	left := "go\x00"
	right := "lang"
	joined := left + right
	var result uint32
	if joined == "go\x00lang" {
		result = uint32(len(joined))
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StringIndexAndSlice(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := "Aé\x00Z"
	part := value[1:3]
	result := uint32(value[1])<<24 | uint32(value[2])<<16 | uint32(len(part))<<8
	if part == "é" {
		result |= 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StringRangeUTF8Widths(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := "A¢€🌍"
	var result uint32
	for index, character := range value {
		result += uint32(index+1) * uint32(character)
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StringRuneToUTF8(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	value := string(rune(0x1f30d))
	bytes := []byte(value)
	result := uint32(bytes[0])<<24 | uint32(bytes[1])<<16 | uint32(bytes[2])<<8 | uint32(bytes[3])
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StringInvalidRuneReplacement(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	negative := string(rune(-1))
	tooLarge := string(rune(0x110000))
	var result uint32
	if negative == "�" && tooLarge == "�" && len(negative) == 3 && len(tooLarge) == 3 {
		result = uint32(negative[0])<<24 | uint32(negative[1])<<16 | uint32(negative[2])<<8 | uint32(tooLarge[2])
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StringToBytesCopies(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	source := "A\x00é"
	mutable := []byte(source)
	mutable[0] = 'Z'
	result := uint32(0)
	if source[0] == 'A' && mutable[0] == 'Z' && mutable[1] == 0 &&
		mutable[2] == 0xc3 && mutable[3] == 0xa9 {
		result = uint32(len(mutable))*10000 + uint32(source[0])*100 + uint32(mutable[0])
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StringCopyFromString(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.XDPDrop
	}

	source := "A\x00é"
	destination := [6]byte{0, 0, 0, 0, 0x55, 0x66}
	count := copy(destination[:], source)
	first := uint32(destination[0])<<24 | uint32(destination[1])<<16 |
		uint32(destination[2])<<8 | uint32(destination[3])
	tail := uint32(destination[4])<<8 | uint32(destination[5])
	binary.LittleEndian.PutUint32(pkt[0:4], uint32(count))
	binary.LittleEndian.PutUint32(pkt[4:8], first)
	binary.LittleEndian.PutUint32(pkt[8:12], tail)
	return ruraq.XDPPass
}

func StringCopyTruncatesToDestination(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	source := "A\x00é"
	destination := [2]byte{0xff, 0xff}
	count := copy(destination[:], source)
	result := uint32(count)<<16 | uint32(destination[0])<<8 | uint32(destination[1])
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StringLexicographicMinMax(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	high := "\xff"
	low := "\x00x"
	result := uint32(0)
	if min(high, low) == low && max(high, low) == high {
		result = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StringCallAndPhi(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	selected := "left"
	if binary.LittleEndian.Uint32(pkt[4:8]) != 0 {
		selected = "right\x00"
	}
	forwarded := stringIdentity(selected)
	result := uint32(0)
	if len(forwarded) > 3 {
		result = uint32(len(forwarded))<<24 | uint32(forwarded[0])<<16
		if len(forwarded) == 4 {
			result |= uint32(forwarded[3]) << 8
		} else if len(forwarded) > 5 {
			result |= uint32(forwarded[5]) << 8
		}
	}
	if forwarded == selected {
		result |= 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], result)
	return ruraq.XDPPass
}

func StringBoundary32(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var backing [32]byte
	for index := 0; index < len(backing); index++ {
		backing[index] = byte(index*7 + 3)
	}
	value := string(backing[:])
	binary.LittleEndian.PutUint32(pkt[0:4], stringBoundary32Fingerprint(value))
	return ruraq.XDPPass
}

func StringBoundary64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var backing [64]byte
	for index := 0; index < len(backing); index++ {
		backing[index] = byte(index*7 + 3)
	}
	value := string(backing[:])
	binary.LittleEndian.PutUint32(pkt[0:4], stringBoundary64Fingerprint(value))
	return ruraq.XDPPass
}

func StringBoundary128(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var backing [128]byte
	for index := 0; index < len(backing); index++ {
		backing[index] = byte(index*7 + 3)
	}
	value := string(backing[:])
	binary.LittleEndian.PutUint32(pkt[0:4], stringBoundary128Fingerprint(value))
	return ruraq.XDPPass
}

func StringByteSpectrum0(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], stringByteDigest(byteSpectrum0))
	return ruraq.XDPPass
}

func StringByteSpectrum1(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], stringByteDigest(byteSpectrum1))
	return ruraq.XDPPass
}

func StringByteSpectrum2(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], stringByteDigest(byteSpectrum2))
	return ruraq.XDPPass
}

func StringByteSpectrum3(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	binary.LittleEndian.PutUint32(pkt[0:4], stringByteDigest(byteSpectrum3))
	return ruraq.XDPPass
}

func StringOutOfBoundsIndexRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	value := "x"
	return ruraq.XDPAction(uint32(value[1]))
}

func StringUnprovenIndexRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.XDPDrop
	}

	value := "bounded"
	return ruraq.XDPAction(uint32(value[binary.LittleEndian.Uint32(pkt[4:8])]))
}

func stringReturnLocalBacking() string {
	backing := [3]byte{'o', 'b', 'p'}
	return string(backing[:])
}

func StringReturnLocalBackingRejected(ctx *ruraq.XDP) ruraq.XDPAction {
	return ruraq.XDPAction(uint32(len(stringReturnLocalBacking())))
}

func StaticStringLength(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	text := "λ"
	packetResult := uint32(len(text))
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

func StaticStringComparison(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 4 {
		return ruraq.XDPDrop
	}

	var packetResult uint32
	if "a" < "b" {
		packetResult = 1
	}
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.XDPPass
}

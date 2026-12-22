// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"go/constant"
	"go/token"
	"go/types"
	"hash/fnv"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
)

func TestBoundedStringLengthFromFunctionIR(t *testing.T) {
	function := &FunctionIR{Values: []*ValueIR{nil}}
	left := function.NewConst(constant.MakeString("native "), types.Typ[types.String])
	right := function.NewConst(constant.MakeString("IR"), types.Typ[types.String])
	id := ValueID(len(function.Values))
	instruction := &InstructionIR{
		ID: id, Operation: IROpBinOp, Token: token.ADD, Args: []ValueID{left, right},
	}
	value := &ValueIR{ID: id, Kind: ValInstr, Type: types.Typ[types.String], Function: function, Def: instruction}
	function.Values = append(function.Values, value)

	got, ok := boundedStringLengthIR(value, nil, make(map[*ValueIR]bool))
	if !ok || got != int64(len("native IR")) {
		t.Fatalf("boundedStringLengthIR() = (%d, %v), want (%d, true)", got, ok, len("native IR"))
	}
}

func TestBoundedStringHostReferences(t *testing.T) {
	stringRangeFingerprint := func(value string) uint32 {
		var result uint32
		for index, character := range value {
			result += uint32(index+1) * uint32(character)
		}
		return result
	}
	boundaryFingerprint := func(value string, indexes ...int) uint32 {
		result := uint32(len(value))
		for _, index := range indexes {
			if len(value) > index {
				result = result*33 + uint32(value[index])
			}
		}
		return result
	}
	byteDigest := func(value string) uint32 {
		hash := fnv.New32a()
		_, _ = hash.Write([]byte(value))
		return hash.Sum32()
	}
	boundaryValue := func(length int) string {
		backing := make([]byte, length)
		for index := range backing {
			backing[index] = byte(index*7 + 3)
		}
		return string(backing)
	}

	byteSource := []byte{'a', 0, 0xc3, 0xa9}
	byteString := string(byteSource)
	byteSource[0] = 'z'
	stringSource := "A\x00é"
	mutable := []byte(stringSource)
	mutable[0] = 'Z'
	stringDestination := [6]byte{0, 0, 0, 0, 0x55, 0x66}
	stringCopyCount := copy(stringDestination[:], "A\x00é")
	shortDestination := [2]byte{0xff, 0xff}
	shortCopyCount := copy(shortDestination[:], "A\x00é")
	invalid := string([]byte{'a', 0xff, 0xc3, 0xa9})
	widths := "A¢€🌍"
	runeBytes := []byte(string(rune(0x1f30d)))
	negativeRune, largeRune := string(rune(-1)), string(rune(0x110000))
	left, right := "go\x00", "lang"
	joined := left + right
	indexed := "Aé\x00Z"
	hostStringIdentity := func(value string) string { return value }
	leftSelection := hostStringIdentity("left")
	selected := hostStringIdentity("right\x00")
	var spectrum [4]string
	for index := range spectrum {
		var value []byte
		for byteValue := index * 64; byteValue < (index+1)*64; byteValue++ {
			value = append(value, byte(byteValue))
		}
		spectrum[index] = string(value)
	}

	tests := []struct {
		name string
		got  uint32
		want uint32
	}{
		{name: "byte length includes NUL and UTF-8 bytes", got: uint32(len("a\x00é")), want: 4},
		{name: "byte slice to string copies", got: uint32(byteString[0])*100 + uint32(len(byteString)), want: 9704},
		{name: "range invalid UTF-8 uses RuneError", got: stringRangeFingerprint(invalid), want: 131862},
		{name: "concatenation preserves NUL", got: func() uint32 {
			if joined == "go\x00lang" {
				return uint32(len(joined))
			}
			return 0
		}(), want: 7},
		{name: "index and slice are byte based", got: func() uint32 {
			part := indexed[1:3]
			result := uint32(indexed[1])<<24 | uint32(indexed[2])<<16 | uint32(len(part))<<8
			if part == "é" {
				result |= 1
			}
			return result
		}(), want: 0xc3a90201},
		{name: "range reports UTF-8 byte starts", got: stringRangeFingerprint(widths), want: 928144},
		{name: "rune to UTF-8", got: uint32(runeBytes[0])<<24 | uint32(runeBytes[1])<<16 | uint32(runeBytes[2])<<8 | uint32(runeBytes[3]), want: 0xf09f8c8d},
		{name: "invalid rune replacement", got: uint32(negativeRune[0])<<24 | uint32(negativeRune[1])<<16 | uint32(negativeRune[2])<<8 | uint32(largeRune[2]), want: 0xefbfbdbd},
		{name: "string to bytes returns independent mutable storage", got: uint32(len(mutable))*10000 + uint32(stringSource[0])*100 + uint32(mutable[0]), want: 46590},
		{name: "copy from string preserves destination tail", got: uint32(stringCopyCount)<<24 | uint32(stringDestination[0])<<16 | uint32(stringDestination[1])<<8 | uint32(stringDestination[2]), want: 0x044100c3},
		{name: "copy from string truncates to destination", got: uint32(shortCopyCount)<<16 | uint32(shortDestination[0])<<8 | uint32(shortDestination[1]), want: 0x024100},
		{name: "string min and max use byte order", got: func() uint32 {
			if min("\xff", "\x00x") == "\x00x" && max("\xff", "\x00x") == "\xff" {
				return 1
			}
			return 0
		}(), want: 1},
		{name: "helper preserves selected trailing NUL", got: func() uint32 {
			forwarded := selected
			result := uint32(len(forwarded))<<24 | uint32(forwarded[0])<<16 | uint32(forwarded[5])<<8
			if forwarded == selected {
				result |= 1
			}
			return result
		}(), want: 0x06720001},
		{name: "helper preserves left phi arm", got: uint32(len(leftSelection))<<24 | uint32(leftSelection[0])<<16 | uint32(leftSelection[3])<<8 | 1, want: 0x046c7401},
		{name: "32 byte boundary", got: boundaryFingerprint(boundaryValue(32), 31), want: 1276},
		{name: "64 byte boundaries", got: boundaryFingerprint(boundaryValue(64), 31, 32, 63), want: 2547227},
		{name: "128 byte boundaries", got: boundaryFingerprint(boundaryValue(128), 31, 32, 63, 64, 127), want: 983634618},
		{name: "byte spectrum 0", got: byteDigest(spectrum[0]), want: 1832519941},
		{name: "byte spectrum 1", got: byteDigest(spectrum[1]), want: 2310673669},
		{name: "byte spectrum 2", got: byteDigest(spectrum[2]), want: 2480027397},
		{name: "byte spectrum 3", got: byteDigest(spectrum[3]), want: 1740003589},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if test.got != test.want {
				t.Fatalf("native Go reference = %#x, want %#x", test.got, test.want)
			}
		})
	}
}

func TestCompileBoundedStringOperations(t *testing.T) {
	for _, entry := range []string{
		"StringLiteralLength",
		"StringBytesConversionCopies",
		"StringRangeInvalidUTF8",
		"StringConcatAndCompare",
		"StringIndexAndSlice",
		"StringRangeUTF8Widths",
		"StringRuneToUTF8",
		"StringInvalidRuneReplacement",
		"StringToBytesCopies",
		"StringCopyFromString",
		"StringCopyTruncatesToDestination",
		"StringLexicographicMinMax",
		"StringCallAndPhi",
		"StringBoundary32",
		"StringBoundary64",
		"StringBoundary128",
		"StringByteSpectrum0",
		"StringByteSpectrum1",
		"StringByteSpectrum2",
		"StringByteSpectrum3",
	} {
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/strings.go", entry, ebpf.XDP)
			if err != nil {
				t.Fatalf("compile bounded string entry: %v", err)
			}
			if program == nil || program.Type != ebpf.XDP || len(program.Instructions) == 0 {
				t.Fatalf("program = %#v, want nonempty XDP program", program)
			}
		})
	}
}

func TestCompileBoundedStringELFRoundTrip(t *testing.T) {
	for _, entry := range []string{
		"StringLiteralLength",
		"StringBytesConversionCopies",
		"StringRangeInvalidUTF8",
		"StringConcatAndCompare",
		"StringIndexAndSlice",
		"StringRangeUTF8Widths",
		"StringRuneToUTF8",
		"StringInvalidRuneReplacement",
		"StringToBytesCopies",
		"StringCopyFromString",
		"StringCopyTruncatesToDestination",
		"StringLexicographicMinMax",
		"StringCallAndPhi",
		"StringBoundary32",
		"StringBoundary64",
		"StringBoundary128",
		"StringByteSpectrum0",
		"StringByteSpectrum1",
		"StringByteSpectrum2",
		"StringByteSpectrum3",
	} {
		t.Run(entry, func(t *testing.T) {
			object, err := testCompileObject("testdata/strings.go", entry, ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
			if err != nil {
				t.Fatalf("compile bounded string BTF ELF: %v", err)
			}
			collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
			if err != nil {
				t.Fatalf("parse bounded string ELF: %v", err)
			}
			if len(collection.Programs) != 1 || collection.Programs[entry] == nil {
				t.Fatalf("ELF programs = %v, want only %q", collection.Programs, entry)
			}
		})
	}
}

func TestCompileStringRejectsUnsafeBoundsAndLifetimes(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "StringOutOfBoundsIndexRejected", want: "string byte index is not proven within the runtime byte length"},
		{entry: "StringUnprovenIndexRejected", want: "string byte index is not proven within the runtime byte length"},
		{entry: "StringReturnLocalBackingRejected", want: "returned string must have bounded storage whose backing outlives the callee"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/strings.go", test.entry, ebpf.XDP)
			if err == nil || program != nil || !strings.Contains(err.Error(), test.want) || !strings.Contains(err.Error(), "strings.go:") {
				t.Fatalf("CompileFile() = (%v, %v), want source-located error containing %q", program, err, test.want)
			}
		})
	}
}

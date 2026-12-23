// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal_test

import (
	"encoding/binary"
	"math/rand/v2"
	"testing"

	"ruraq.dev/internal"
	fixtures "ruraq.dev/internal/testdata"
)

func TestKernel_ResolutionDiffAdd32(t *testing.T) {
	internal.Subject(t, internal.SubjectSubprogramABI)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "testdata/resolution.go", "ResolutionAdd32Parity")
	vectors := []struct {
		x, y, c uint32
	}{
		{0, 0, 0},
		{0xffffffff, 0, 1},
		{0xffffffff, 0xffffffff, 1},
		{0x7fffffff, 1, 0},
	}
	for _, v := range vectors {
		pkt := make([]byte, 16)
		binary.LittleEndian.PutUint32(pkt[0:4], v.x)
		binary.LittleEndian.PutUint32(pkt[4:8], v.y)
		binary.LittleEndian.PutUint32(pkt[8:12], v.c)
		diffRunXDP(t, prog, fixtures.ResolutionAdd32Parity, pkt)
	}
	// Deterministic PRNG fuzz vectors.
	rng := rand.New(rand.NewPCG(0x5275726171, 0x20261222))
	for range 16 {
		pkt := make([]byte, 16)
		binary.LittleEndian.PutUint32(pkt[0:4], rng.Uint32())
		binary.LittleEndian.PutUint32(pkt[4:8], rng.Uint32())
		binary.LittleEndian.PutUint32(pkt[8:12], rng.Uint32())
		diffRunXDP(t, prog, fixtures.ResolutionAdd32Parity, pkt)
	}
	// Short-packet boundary input (len < 16 -> XDPDrop).
	diffRunXDP(t, prog, fixtures.ResolutionAdd32Parity, make([]byte, minXDPPacketBytes))
}

func TestKernel_ResolutionDiffStrings(t *testing.T) {
	internal.Subject(t, internal.SubjectSubprogramABI)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "testdata/resolution.go", "ResolutionStringVectors")
	cases := []struct {
		name   string
		in     string
		prefix string
	}{
		{"empty_prefix", "hello", ""},
		{"exact_match", "rq:", "rq:"},
		{"prefix_match", "rq:ok123", "rq:"},
		{"mismatch", "no:ok123", "rq:"},
		{"longer_prefix", "rq", "rq:x"},
		{"utf8_multibyte", "ñandú", "ñ"},
		{"invalid_raw_bytes", "\xff\xfe\xfd\x01", "\xff\xfe"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			pkt := make([]byte, 16)
			pkt[0] = byte(len(tc.in))
			pkt[1] = byte(len(tc.prefix))
			copy(pkt[2:10], tc.in)
			copy(pkt[10:14], tc.prefix)
			diffRunXDP(t, prog, fixtures.ResolutionStringVectors, pkt)
		})
	}
	// Short-packet boundary input (len < 16 -> XDPDrop).
	diffRunXDP(t, prog, fixtures.ResolutionStringVectors, make([]byte, minXDPPacketBytes))
}

func TestKernel_ResolutionDiffEffects(t *testing.T) {
	internal.Subject(t, internal.SubjectSubprogramABI)
	t.Parallel()
	internal.RequireKernelTests(t)
	prog := loadDiffXDP(t, "testdata/resolution.go", "ResolutionEffects")
	for _, size := range []int{minXDPPacketBytes, 16, 32, 64} {
		pkt := make([]byte, size)
		diffRunXDP(t, prog, fixtures.ResolutionEffects, pkt)
	}
}

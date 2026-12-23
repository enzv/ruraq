// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package isa

import (
	"strings"
	"testing"

	"github.com/cilium/ebpf/asm"
)

func TestAnalyzeAndVerifyValidProgram(t *testing.T) {
	insns := asm.Instructions{
		asm.Mov.Imm(asm.R2, 7),
		asm.StoreMem(asm.R10, -8, asm.R2, asm.DWord),
		asm.LoadMem(asm.R3, asm.R10, -8, asm.DWord),
		asm.Add.Imm(asm.R3, 5),
		asm.Mov.Reg(asm.R0, asm.R3),
		asm.Return(),
	}
	attrs, err := AnalyzeAndVerify(insns, 8, true)
	if err != nil {
		t.Fatalf("AnalyzeAndVerify() error = %v", err)
	}
	if len(attrs) != len(insns) {
		t.Fatalf("len(attrs) = %d, want %d", len(attrs), len(insns))
	}
	if !attrs[1].Regs[asm.R2].ConstKnown || attrs[1].Regs[asm.R2].ConstVal != 7 {
		t.Fatalf("attrs[1].Regs[R2] = %+v, want const 7", attrs[1].Regs[asm.R2])
	}
	if attrs[4].LiveOutRegs&RegMaskBit(asm.R0) == 0 {
		t.Fatalf("expected R0 live-out after Mov R0, R3; liveOutRegs=%#x", attrs[4].LiveOutRegs)
	}
	if err := VerifyEmitted(insns, 8); err != nil {
		t.Fatalf("VerifyEmitted() error = %v", err)
	}
}

func TestVerifyEmittedRejectsErrors(t *testing.T) {
	t.Run("frame overflow", func(t *testing.T) {
		insns := asm.Instructions{asm.Mov.Imm(asm.R0, 0), asm.Return()}
		if err := VerifyEmitted(insns, MaxStackBytes+8); err == nil || !strings.Contains(err.Error(), "exceeds") {
			t.Fatalf("VerifyEmitted() = %v, want frame overflow error", err)
		}
	})

	t.Run("uninitialized register", func(t *testing.T) {
		insns := asm.Instructions{asm.Mov.Reg(asm.R0, asm.R3), asm.Return()}
		if err := VerifyEmitted(insns, 0); err == nil || !strings.Contains(err.Error(), "uninitialized register") {
			t.Fatalf("VerifyEmitted() = %v, want uninitialized register error", err)
		}
	})

	t.Run("uninitialized stack read", func(t *testing.T) {
		insns := asm.Instructions{
			asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord),
			asm.Return(),
		}
		if err := VerifyEmitted(insns, 8); err == nil || !strings.Contains(err.Error(), "uninitialized stack byte") {
			t.Fatalf("VerifyEmitted() = %v, want uninitialized stack byte error", err)
		}
	})

	t.Run("write to R10", func(t *testing.T) {
		insns := asm.Instructions{
			asm.Mov.Imm(asm.R10, 0),
			asm.Mov.Imm(asm.R0, 0),
			asm.Return(),
		}
		if err := VerifyEmitted(insns, 0); err == nil || !strings.Contains(err.Error(), "read-only frame pointer R10") {
			t.Fatalf("VerifyEmitted() = %v, want R10 write error", err)
		}
	})

	t.Run("unreachable instruction", func(t *testing.T) {
		insns := asm.Instructions{
			asm.Mov.Imm(asm.R0, 0),
			asm.Return(),
			asm.Mov.Imm(asm.R0, 1),
		}
		if err := VerifyEmitted(insns, 0); err == nil || !strings.Contains(err.Error(), "unreachable") {
			t.Fatalf("VerifyEmitted() = %v, want unreachable instruction error", err)
		}
	})
}

func TestFoldScalarALU(t *testing.T) {
	tests := []struct {
		name   string
		alu    asm.ALUOp
		is32   bool
		endian asm.Endianness
		dst    uint64
		src    uint64
		imm    int64
		want   uint64
		wantOK bool
	}{
		{name: "add64", alu: asm.Add, dst: 10, src: 32, want: 42, wantOK: true},
		{name: "sub32_wrap", alu: asm.Sub, is32: true, dst: 0, src: 1, want: 0xffffffff, wantOK: true},
		{name: "div_zero", alu: asm.Div, dst: 99, src: 0, want: 0, wantOK: true},
		{name: "mod_zero", alu: asm.Mod, is32: true, dst: 99, src: 0, want: 0, wantOK: true},
		{name: "arsh64", alu: asm.ArSh, dst: ^uint64(0), src: 4, want: ^uint64(0), wantOK: true},
		{name: "swap32_16", alu: asm.Swap, is32: true, endian: asm.BE, dst: 0x1234, imm: 16, want: 0x3412, wantOK: true},
		{name: "swap32_32", alu: asm.Swap, is32: true, endian: asm.BE, dst: 0x12345678, imm: 32, want: 0x78563412, wantOK: true},
		{name: "swap32_64_unsupported", alu: asm.Swap, is32: true, endian: asm.BE, dst: 0x123456789abcdef0, imm: 64, want: 0, wantOK: false},
		{name: "swap64_16", alu: asm.Swap, is32: false, endian: asm.BE, dst: 0x1234, imm: 16, want: 0x3412, wantOK: true},
		{name: "swap64_32", alu: asm.Swap, is32: false, endian: asm.BE, dst: 0x12345678, imm: 32, want: 0x78563412, wantOK: true},
		{name: "swap64_64", alu: asm.Swap, is32: false, endian: asm.BE, dst: 0x0123456789abcdef, imm: 64, want: 0xefcdab8967452301, wantOK: true},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := FoldScalarALU(tc.alu, tc.is32, tc.endian, tc.dst, tc.src, tc.imm)
			if ok != tc.wantOK || got != tc.want {
				t.Fatalf("FoldScalarALU(%v, is32=%v, dst=%#x, src=%#x, imm=%d) = (%#x, %v), want (%#x, %v)",
					tc.alu, tc.is32, tc.dst, tc.src, tc.imm, got, ok, tc.want, tc.wantOK)
			}
		})
	}
}

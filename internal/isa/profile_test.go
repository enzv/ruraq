// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package isa

import (
	"reflect"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

func TestForKernel(t *testing.T) {
	p510 := ForKernel(5, 10)
	if p510.HasAtomicBitwise || p510.HasMOVSX || p510.HasBSWAP || p510.HasSignedDivMod || p510.HasGOTOL {
		t.Fatalf("ForKernel(5, 10) = %+v, want all false", p510)
	}
	p515 := ForKernel(5, 15)
	if !p515.HasAtomicBitwise || p515.HasMOVSX || p515.HasBSWAP || p515.HasSignedDivMod || p515.HasGOTOL {
		t.Fatalf("ForKernel(5, 15) = %+v, want only HasAtomicBitwise", p515)
	}
	p66 := ForKernel(6, 6)
	if !p66.HasAtomicBitwise || !p66.HasMOVSX || !p66.HasBSWAP || !p66.HasSignedDivMod || !p66.HasGOTOL {
		t.Fatalf("ForKernel(6, 6) = %+v, want all true", p66)
	}
}

func TestCurrentBPFCallConventions(t *testing.T) {
	wantEntryArgs := []asm.Register{asm.R1}
	wantCallArgs := []asm.Register{asm.R1, asm.R2, asm.R3, asm.R4, asm.R5}
	wantClobbers := []asm.Register{asm.R0, asm.R1, asm.R2, asm.R3, asm.R4, asm.R5}
	if !reflect.DeepEqual(Current.Entry.ArgumentRegisters, wantEntryArgs) || Current.Entry.ResultRegister != asm.R0 {
		t.Fatalf("entry ABI = %#v, want arguments %v and result R0", Current.Entry, wantEntryArgs)
	}
	for _, test := range []struct {
		name       string
		convention CallConvention
	}{
		{name: "helper", convention: Current.Helper},
		{name: "subprogram", convention: Current.Subprogram},
	} {
		name, convention := test.name, test.convention
		if !reflect.DeepEqual(convention.ArgumentRegisters, wantCallArgs) || convention.ResultRegister != asm.R0 {
			t.Errorf("%s ABI = %#v, want arguments %v and result R0", name, convention, wantCallArgs)
		}
		if !reflect.DeepEqual(convention.ClobberedRegisters, wantClobbers) {
			t.Errorf("%s clobbers = %v, want %v", name, convention.ClobberedRegisters, wantClobbers)
		}
		if err := convention.ValidateEffects(); err != nil {
			t.Errorf("%s ValidateEffects() = %v", name, err)
		}
		registers, err := convention.Arguments(5)
		if err != nil || !reflect.DeepEqual(registers, wantCallArgs) {
			t.Errorf("%s five-argument mapping = %v, %v", name, registers, err)
		}
		if _, err := convention.Arguments(6); err == nil {
			t.Errorf("%s accepted a sixth argument", name)
		}
	}
	if registers, err := Current.Subprogram.Arguments(0); err != nil || len(registers) != 0 {
		t.Errorf("zero-argument mapping = %v, %v", registers, err)
	}
}

func TestCurrentBPFInstructionForms(t *testing.T) {
	callbackReference := asm.LoadImm(asm.R2, -1, asm.DWord).WithReference("callback")
	callbackReference.Src = asm.PseudoFunc
	accepted := []asm.Instruction{
		asm.Add.Reg(asm.R0, asm.R1),
		asm.Div.Reg(asm.R0, asm.R1),
		asm.Mod.Reg(asm.R0, asm.R1),
		asm.Neg.Imm(asm.R0, 0),
		asm.Mov.Imm(asm.R0, 1),
		asm.JSLT.Reg32(asm.R0, asm.R1, "target"),
		asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord),
		asm.StoreImm(asm.R10, -8, 0, asm.Word),
		asm.BSwap(asm.R0, asm.Word),
		asm.CmpXchg.Mem(asm.R1, asm.R2, asm.Word, 16),
		asm.StoreXAdd(asm.R1, asm.R2, asm.DWord),
		asm.FetchAdd.Mem(asm.R1, asm.R2, asm.DWord, 16),
		asm.LoadImm(asm.R0, 1, asm.DWord),
		asm.LoadMapPtr(asm.R1, 0).WithReference("map"),
		callbackReference,
		asm.FnMapLookupElem.Call(),
		asm.FnGetCurrentTaskBtf.Call(),
		asm.FnSpinLock.Call(),
		asm.FnSpinUnlock.Call(),
		asm.FnKptrXchg.Call(),
		asm.Call.Label("subprogram"),
		asm.Return(),
		asm.FnKtimeGetNs.Call(),
	}
	for _, instruction := range accepted {
		if err := Current.Instructions.Validate(instruction); err != nil {
			t.Errorf("rejected supported instruction %s: %v", instruction, err)
		}
	}

	rejected := []asm.Instruction{
		asm.LoadAbs(0, asm.Word),
		asm.FetchAdd.Mem(asm.R1, asm.R2, asm.Half, 16),
		asm.FnSendSignal.Call(),
	}
	for _, instruction := range rejected {
		if err := Current.Instructions.Validate(instruction); err == nil {
			t.Errorf("accepted unsupported instruction %s", instruction)
		}
	}
}

func TestVerifyObjectRejectsInvalidInputs(t *testing.T) {
	if _, err := VerifyObject(nil, "Entry", nil); err == nil || !strings.Contains(err.Error(), "non-empty ELF") {
		t.Fatalf("VerifyObject(nil, Entry, nil) error = %v, want empty-object diagnostic", err)
	}
	if _, err := VerifyObject([]byte("not an ELF"), "", nil); err == nil || !strings.Contains(err.Error(), "entry name") {
		t.Fatalf("VerifyObject(raw, '', nil) error = %v, want empty-entry diagnostic", err)
	}
	if _, err := VerifyObject([]byte("not an ELF"), "Entry", nil); err == nil || !strings.Contains(err.Error(), "parse ELF") {
		t.Fatalf("VerifyObject(invalid, Entry, nil) error = %v, want ELF parse diagnostic", err)
	}
}

func TestRequirementsForProgramAndStructOpsRoot(t *testing.T) {
	prog := &ebpf.ProgramSpec{
		Type:     ebpf.StructOps,
		AttachTo: "sched_ext_ops:enqueue",
		Instructions: asm.Instructions{
			asm.FnKtimeGetNs.Call(),
			asm.Return(),
		},
	}
	if got := StructOpsAttachmentRoot(prog); got != "sched_ext_ops" {
		t.Fatalf("StructOpsAttachmentRoot() = %q, want sched_ext_ops", got)
	}
	reqs := RequirementsForProgram(prog, map[string]*ebpf.MapSpec{
		"m": {Type: ebpf.Array},
	})
	if len(reqs) != 3 {
		t.Fatalf("RequirementsForProgram() = %+v, want 3 requirements", reqs)
	}
	if reqs[0].Kind != CapBTF || reqs[0].Name != "sched_ext_ops" {
		t.Errorf("req[0] = %+v, want btf:sched_ext_ops", reqs[0])
	}
	if reqs[1].Kind != CapHelperCall {
		t.Errorf("req[1] = %+v, want helper requirement", reqs[1])
	}
	if reqs[2].Kind != CapMap || reqs[2].Name != ebpf.Array.String() {
		t.Errorf("req[2] = %+v, want map:Array", reqs[2])
	}
}

func TestInterpretBPFAndInstructionEffects(t *testing.T) {
	insns := asm.Instructions{
		asm.Mov.Imm(asm.R2, 10),
		asm.StoreMem(asm.R10, -8, asm.R2, asm.DWord),
		asm.LoadMem(asm.R3, asm.R10, -8, asm.DWord),
		asm.Add.Imm(asm.R3, 32),
		asm.Mov.Reg(asm.R0, asm.R3),
		asm.Return(),
	}
	effMov := Current.Instructions.Effect(insns[0])
	if !effMov.WritesDst || effMov.ReadsDst || effMov.ReadsSrc {
		t.Fatalf("unexpected MovImm effect: %+v", effMov)
	}
	effCall := Current.Instructions.Effect(asm.FnGetCurrentPidTgid.Call())
	if !effCall.IsCall || !effCall.ClobbersCallerSaved || !effCall.WritesR0 {
		t.Fatalf("unexpected Call effect: %+v", effCall)
	}
	if mask := InsnReadMask(insns[3]); mask != RegMaskBit(asm.R3) {
		t.Fatalf("InsnReadMask(Add.Imm R3) = %#x, want %#x", mask, RegMaskBit(asm.R3))
	}
	if mask := InsnWriteMask(insns[0]); mask != RegMaskBit(asm.R2) {
		t.Fatalf("InsnWriteMask(Mov.Imm R2) = %#x, want %#x", mask, RegMaskBit(asm.R2))
	}
	state := &VMState{}
	state.Regs[asm.R10] = MaxStackBytes
	if err := Interpret(insns, state, 100); err != nil {
		t.Fatalf("Interpret() error = %v", err)
	}
	if state.Regs[asm.R0] != 42 {
		t.Fatalf("Interpret() R0 = %d, want 42", state.Regs[asm.R0])
	}
}

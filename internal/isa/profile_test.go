// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package isa

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"reflect"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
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

func buildBTFSpec(t *testing.T, types ...btf.Type) *btf.Spec {
	t.Helper()
	b, err := btf.NewBuilder(types, nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder: %v", err)
	}
	raw, err := b.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("btf.Builder.Marshal: %v", err)
	}
	spec, err := btf.LoadSpecFromReader(bytes.NewReader(raw))
	if err != nil {
		t.Fatalf("btf.LoadSpecFromReader: %v", err)
	}
	return spec
}

func btfVoidFunc(name string) *btf.Func {
	return &btf.Func{
		Name: name,
		Type: &btf.FuncProto{Return: &btf.Void{}},
	}
}

func TestTargetForBTF(t *testing.T) {
	if Current.MaxStackBytes != MaxStackBytes {
		t.Fatalf("Current.MaxStackBytes = %d, want %d", Current.MaxStackBytes, MaxStackBytes)
	}
	nilTarget := TargetForBTF(nil)
	if nilTarget.MaxStackBytes != MaxStackBytes || nilTarget.HasIterNum || nilTarget.HasRegPairRet16 || nilTarget.HasArenaTags || nilTarget.HasKsockWQAndSendto || nilTarget.HasUnwindInsns || nilTarget.HasSCEV {
		t.Fatalf("TargetForBTF(nil) = %+v, want portable defaults", nilTarget)
	}

	// Linux 6.x BTF: iter_num + arena with arena type tag, but no 7.4 markers.
	spec6x := buildBTFSpec(t,
		btfVoidFunc("bpf_iter_num_new"),
		btfVoidFunc("bpf_iter_num_next"),
		btfVoidFunc("bpf_iter_num_destroy"),
		btfVoidFunc("bpf_arena_alloc_pages"),
		&btf.Pointer{Target: &btf.TypeTag{Value: "arena", Type: &btf.Void{}}},
	)
	t6x := TargetForBTF(spec6x)
	if !t6x.HasIterNum || !t6x.HasArenaTags {
		t.Fatalf("TargetForBTF(6.x) = %+v, want HasIterNum and HasArenaTags", t6x)
	}
	if t6x.MaxStackBytes != MaxStackBytes || t6x.HasKsockWQAndSendto || t6x.HasRegPairRet16 || t6x.HasUnwindInsns || t6x.HasSCEV {
		t.Fatalf("TargetForBTF(6.x) = %+v, unexpected 7.4 capabilities enabled", t6x)
	}

	// Arena kfunc without arena type tag must not enable HasArenaTags.
	specArenaNoTag := buildBTFSpec(t, btfVoidFunc("bpf_arena_alloc_pages"))
	if got := TargetForBTF(specArenaNoTag); got.HasArenaTags {
		t.Fatalf("TargetForBTF(arena without tag) enabled HasArenaTags")
	}

	// Linux 7.4+ BTF marker (bpf_ksock_sendto).
	spec74 := buildBTFSpec(t,
		btfVoidFunc("bpf_iter_num_new"),
		btfVoidFunc("bpf_iter_num_next"),
		btfVoidFunc("bpf_iter_num_destroy"),
		btfVoidFunc("bpf_ksock_sendto"),
	)
	t74 := TargetForBTF(spec74)
	if !t74.HasIterNum || !t74.HasKsockWQAndSendto || !t74.HasRegPairRet16 || !t74.HasUnwindInsns || !t74.HasSCEV || t74.MaxStackBytes != MaxExtendedStackBytes {
		t.Fatalf("TargetForBTF(7.4) = %+v, want all 7.4 capabilities and MaxStackBytes=%d", t74, MaxExtendedStackBytes)
	}

	// Explicit individual 7.4 markers.
	specMarkers := buildBTFSpec(t,
		btfVoidFunc("bpf_reg_pair_ret16"),
		btfVoidFunc("bpf_unwind"),
		btfVoidFunc("bpf_verifier_scev"),
		btfVoidFunc("bpf_stack_2048"),
	)
	tMarkers := TargetForBTF(specMarkers)
	if !tMarkers.HasRegPairRet16 || !tMarkers.HasUnwindInsns || !tMarkers.HasSCEV || tMarkers.MaxStackBytes != MaxExtendedStackBytes {
		t.Fatalf("TargetForBTF(markers) = %+v, want marker capabilities", tMarkers)
	}
}

func TestVerifyConfigurableMaxStackBytes(t *testing.T) {
	insns := asm.Instructions{
		asm.Mov.Imm(asm.R2, 99),
		asm.StoreMem(asm.R10, -1024, asm.R2, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, -1024, asm.DWord),
		asm.Return(),
	}
	if err := VerifyEmitted(insns, 1024); err == nil {
		t.Fatal("VerifyEmitted accepted 1024-byte stack under default 512-byte limit")
	}
	t74 := Current
	t74.MaxStackBytes = MaxExtendedStackBytes
	if err := VerifyEmittedForTarget(insns, 1024, t74); err != nil {
		t.Fatalf("VerifyEmittedForTarget(2048) rejected valid 1024-byte stack: %v", err)
	}
	if err := VerifyEmittedForTarget(insns, 2056, t74); err == nil {
		t.Fatal("VerifyEmittedForTarget(2048) accepted 2056-byte stack")
	}
}

func TestVerifyRegPairRet16(t *testing.T) {
	pairInsns := asm.Instructions{
		asm.Mov.Imm(asm.R0, 0x11),
		asm.Mov.Imm(asm.R2, 0x22),
		asm.Return(),
	}
	attrsPortable, err := AnalyzeAndVerifyWithOptions(pairInsns, 0, InitialVerifyRegs(true), VerifyOptions{MaxStackBytes: MaxStackBytes})
	if err != nil {
		t.Fatalf("portable verify failed: %v", err)
	}
	if attrsPortable[1].LiveOutRegs&RegMaskBit(asm.R2) != 0 {
		t.Fatalf("portable mode marked R2 live across Exit: LiveOutRegs=%#x", attrsPortable[1].LiveOutRegs)
	}

	attrsPair, err := AnalyzeAndVerifyWithOptions(pairInsns, 0, InitialVerifyRegs(true), VerifyOptions{MaxStackBytes: MaxStackBytes, HasRegPairRet16: true})
	if err != nil {
		t.Fatalf("HasRegPairRet16 verify failed: %v", err)
	}
	if attrsPair[1].LiveOutRegs&RegMaskBit(asm.R2) == 0 {
		t.Fatalf("HasRegPairRet16 did not keep R2 live across Exit: LiveOutRegs=%#x", attrsPair[1].LiveOutRegs)
	}
	if attrsPair[1].NeedHigh32&RegMaskBit(asm.R2) == 0 {
		t.Fatalf("HasRegPairRet16 did not preserve high 32 bits of R2 across Exit: NeedHigh32=%#x", attrsPair[1].NeedHigh32)
	}

	uninitR2 := asm.Instructions{
		asm.Mov.Imm(asm.R0, 7),
		asm.Return(),
	}
	if _, err := AnalyzeAndVerifyWithOptions(uninitR2, 0, InitialVerifyRegs(true), VerifyOptions{MaxStackBytes: MaxStackBytes, HasRegPairRet16: true}); err == nil {
		t.Fatal("HasRegPairRet16 accepted Exit with uninitialized R2")
	}
}

// buildMinimalBPFELF constructs a minimal relocatable BPF ELF64 containing a
// single XDP program with optional extern kfunc call relocations.
func buildMinimalBPFELF(t *testing.T, progName string, insns asm.Instructions) []byte {
	t.Helper()
	var codeBuf bytes.Buffer
	if err := insns.Marshal(&codeBuf, binary.LittleEndian); err != nil {
		t.Fatalf("insns.Marshal: %v", err)
	}
	code := codeBuf.Bytes()

	// Collect extern kfunc symbols and relocations.
	var kfuncs []string
	kfuncIdx := map[string]uint32{}
	var rels []elf.Rel64
	byteOff := uint64(0)
	for _, in := range insns {
		if in.IsKfuncCall() {
			ref := in.Reference()
			idx, ok := kfuncIdx[ref]
			if !ok {
				idx = uint32(2 + len(kfuncs)) // 0=null, 1=progName
				kfuncIdx[ref] = idx
				kfuncs = append(kfuncs, ref)
			}
			rels = append(rels, elf.Rel64{
				Off:  byteOff,
				Info: elf.R_INFO(idx, 10), // R_BPF_64_32
			})
		}
		byteOff += uint64(in.Width()) * 8
	}

	var strtab bytes.Buffer
	addStr := func(buf *bytes.Buffer, s string) uint32 {
		off := uint32(buf.Len())
		buf.WriteString(s)
		buf.WriteByte(0)
		return off
	}
	addStr(&strtab, "")
	progNameOff := addStr(&strtab, progName)
	kfuncNameOffs := make([]uint32, len(kfuncs))
	for i, k := range kfuncs {
		kfuncNameOffs[i] = addStr(&strtab, k)
	}

	var shstrtab bytes.Buffer
	addStr(&shstrtab, "")
	shXdp := addStr(&shstrtab, "xdp")
	shRelXdp := addStr(&shstrtab, ".relxdp")
	shSymtab := addStr(&shstrtab, ".symtab")
	shStrtab := addStr(&shstrtab, ".strtab")
	shShstrtab := addStr(&shstrtab, ".shstrtab")

	// Build .symtab: [0]=null, [1]=progName (GLOBAL FUNC in sec 1), [2..]=extern kfuncs (GLOBAL NOTYPE UNDEF).
	var symBuf bytes.Buffer
	syms := []elf.Sym64{
		{},
		{Name: progNameOff, Info: elf.ST_INFO(elf.STB_GLOBAL, elf.STT_FUNC), Shndx: 1, Value: 0, Size: uint64(len(code))},
	}
	for _, off := range kfuncNameOffs {
		syms = append(syms, elf.Sym64{
			Name:  off,
			Info:  elf.ST_INFO(elf.STB_GLOBAL, elf.STT_NOTYPE),
			Shndx: uint16(elf.SHN_UNDEF),
		})
	}
	for _, s := range syms {
		_ = binary.Write(&symBuf, binary.LittleEndian, s)
	}

	var relBuf bytes.Buffer
	for _, r := range rels {
		_ = binary.Write(&relBuf, binary.LittleEndian, r)
	}

	// Layout: ELF header (64B) | xdp | .relxdp | .symtab | .strtab | .shstrtab | section headers.
	align8 := func(n uint64) uint64 { return (n + 7) &^ 7 }
	offXdp := uint64(64)
	offRel := align8(offXdp + uint64(len(code)))
	offSym := align8(offRel + uint64(relBuf.Len()))
	offStr := align8(offSym + uint64(symBuf.Len()))
	offShstr := align8(offStr + uint64(strtab.Len()))
	offShdr := align8(offShstr + uint64(shstrtab.Len()))

	sections := []elf.Section64{
		{}, // 0: SHT_NULL
		{Name: shXdp, Type: uint32(elf.SHT_PROGBITS), Flags: uint64(elf.SHF_ALLOC | elf.SHF_EXECINSTR), Off: offXdp, Size: uint64(len(code)), Addralign: 8},
		{Name: shRelXdp, Type: uint32(elf.SHT_REL), Off: offRel, Size: uint64(relBuf.Len()), Link: 3, Info: 1, Addralign: 8, Entsize: 16},
		{Name: shSymtab, Type: uint32(elf.SHT_SYMTAB), Off: offSym, Size: uint64(symBuf.Len()), Link: 4, Info: 1, Addralign: 8, Entsize: 24},
		{Name: shStrtab, Type: uint32(elf.SHT_STRTAB), Off: offStr, Size: uint64(strtab.Len()), Addralign: 1},
		{Name: shShstrtab, Type: uint32(elf.SHT_STRTAB), Off: offShstr, Size: uint64(shstrtab.Len()), Addralign: 1},
	}

	hdr := elf.Header64{
		Ident:     [elf.EI_NIDENT]byte{0x7f, 'E', 'L', 'F', byte(elf.ELFCLASS64), byte(elf.ELFDATA2LSB), byte(elf.EV_CURRENT)},
		Type:      uint16(elf.ET_REL),
		Machine:   uint16(elf.EM_BPF),
		Version:   uint32(elf.EV_CURRENT),
		Shoff:     offShdr,
		Ehsize:    64,
		Shentsize: 64,
		Shnum:     uint16(len(sections)),
		Shstrndx:  5,
	}

	var out bytes.Buffer
	_ = binary.Write(&out, binary.LittleEndian, hdr)
	padTo := func(off uint64) {
		for uint64(out.Len()) < off {
			out.WriteByte(0)
		}
	}
	padTo(offXdp)
	out.Write(code)
	padTo(offRel)
	out.Write(relBuf.Bytes())
	padTo(offSym)
	out.Write(symBuf.Bytes())
	padTo(offStr)
	out.Write(strtab.Bytes())
	padTo(offShstr)
	out.Write(shstrtab.Bytes())
	padTo(offShdr)
	for _, sh := range sections {
		_ = binary.Write(&out, binary.LittleEndian, sh)
	}
	return out.Bytes()
}

func TestInterpretObjectExtendedStackRegPairAndIterNum(t *testing.T) {
	// 1. Extended stack (2048 bytes) + R0:R2 16-byte return pair.
	stackPairInsns := asm.Instructions{
		asm.Mov.Imm(asm.R3, 0x1234),
		asm.StoreMem(asm.R10, -1024, asm.R3, asm.DWord),
		asm.LoadMem(asm.R0, asm.R10, -1024, asm.DWord),
		asm.Mov.Imm(asm.R2, 0x5678),
		asm.Return(),
	}
	objStackPair := buildMinimalBPFELF(t, "StackPair", stackPairInsns)

	// Default 512-byte stack must reject -1024 access.
	if _, err := InterpretObject(objStackPair, "StackPair", &VMContext{}); err == nil {
		t.Fatal("InterpretObject allowed -1024 stack access with default 512-byte stack")
	}

	t74 := Current
	t74.MaxStackBytes = MaxExtendedStackBytes
	t74.HasRegPairRet16 = true
	ctx := &VMContext{Target: &t74}
	retLo, err := InterpretObject(objStackPair, "StackPair", ctx)
	if err != nil {
		t.Fatalf("InterpretObject(2048, R0:R2) failed: %v", err)
	}
	if retLo != 0x1234 || ctx.RetHigh != 0x5678 {
		t.Fatalf("InterpretObject(2048, R0:R2) = (%#x, %#x), want (0x1234, 0x5678)", retLo, ctx.RetHigh)
	}

	// 2. bpf_iter_num_{new,next,destroy} summing [1, 6) = 15.
	kfuncOp := asm.OpCode(asm.JumpClass).SetJumpOp(asm.Call)
	iterNew := asm.Instruction{OpCode: kfuncOp, Src: asm.PseudoKfuncCall}.WithReference("bpf_iter_num_new")
	iterNext := asm.Instruction{OpCode: kfuncOp, Src: asm.PseudoKfuncCall}.WithReference("bpf_iter_num_next")
	iterDestroy := asm.Instruction{OpCode: kfuncOp, Src: asm.PseudoKfuncCall}.WithReference("bpf_iter_num_destroy")
	iterInsns := asm.Instructions{
		asm.Mov.Imm(asm.R6, 0), // sum = 0
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, -8),
		asm.Mov.Imm(asm.R2, 1),
		asm.Mov.Imm(asm.R3, 6),
		iterNew,
		asm.Mov.Reg(asm.R1, asm.R10).WithSymbol("loop"),
		asm.Add.Imm(asm.R1, -8),
		iterNext,
		asm.JEq.Imm(asm.R0, 0, "done"),
		asm.LoadMem(asm.R4, asm.R0, 0, asm.Word),
		asm.Add.Reg(asm.R6, asm.R4),
		asm.Ja.Label("loop"),
		asm.Mov.Reg(asm.R1, asm.R10).WithSymbol("done"),
		asm.Add.Imm(asm.R1, -8),
		iterDestroy,
		asm.Mov.Reg(asm.R0, asm.R6),
		asm.Return(),
	}
	if err := VerifyEmitted(iterInsns, 8); err != nil {
		t.Fatalf("VerifyEmitted(iterInsns) failed: %v", err)
	}
	objIter := buildMinimalBPFELF(t, "IterSum", iterInsns)
	gotSum, err := InterpretObject(objIter, "IterSum", &VMContext{})
	if err != nil {
		t.Fatalf("InterpretObject(IterSum) failed: %v", err)
	}
	if gotSum != 15 {
		t.Fatalf("InterpretObject(IterSum) = %d, want 15", gotSum)
	}
}

func TestVMContextCookiesAndFuncIP(t *testing.T) {
	t.Parallel()
	insns := asm.Instructions{
		asm.FnGetAttachCookie.Call(),
		asm.Mov.Reg(asm.R6, asm.R0),
		asm.FnGetFuncIp.Call(),
		asm.Xor.Reg(asm.R6, asm.R0),
		asm.FnGetNetnsCookie.Call(),
		asm.Xor.Reg(asm.R6, asm.R0),
		asm.Mov.Reg(asm.R0, asm.R6),
		asm.Return(),
	}
	obj := buildMinimalBPFELF(t, "CookiesAndIP", insns)
	const (
		cookie = uint64(0x1122334455667788)
		funcIP = uint64(0xffffffff81001234)
		netns  = uint64(0x00000000cafe0001)
	)
	got, err := InterpretObject(obj, "CookiesAndIP", &VMContext{
		AttachCookie: cookie,
		FuncIP:       funcIP,
		NetnsCookie:  netns,
	})
	if err != nil {
		t.Fatalf("InterpretObject(CookiesAndIP): %v", err)
	}
	want := cookie ^ funcIP ^ netns
	if got != want {
		t.Fatalf("InterpretObject(CookiesAndIP) = %#x, want %#x", got, want)
	}
}

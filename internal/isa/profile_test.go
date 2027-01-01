// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package isa

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"net/netip"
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
	if nilTarget.MaxStackBytes != MaxStackBytes || nilTarget.HasBPFLoop || nilTarget.HasEnum64 || nilTarget.HasUserRingBuf || nilTarget.HasKfuncMod || nilTarget.HasIterNum || nilTarget.HasRegPairRet16 || nilTarget.HasArenaTags || nilTarget.HasKsockWQAndSendto || nilTarget.HasUnwindInsns || nilTarget.HasSCEV {
		t.Fatalf("TargetForBTF(nil) = %+v, want portable defaults", nilTarget)
	}

	// BTF exposing bpf_loop, 64-bit enum, USER_RINGBUF, and btf_kfunc_id_set (without iter_num).
	specLoopAndRingBuf := buildBTFSpec(t,
		&btf.Enum{Name: "bpf_func_id", Size: 4, Values: []btf.EnumValue{{Name: "BPF_FUNC_loop", Value: 181}}},
		&btf.Enum{Name: "bpf_map_type", Size: 4, Values: []btf.EnumValue{{Name: "BPF_MAP_TYPE_USER_RINGBUF", Value: 31}}},
		&btf.Enum{Name: "test_enum64", Size: 8, Signed: true, Values: []btf.EnumValue{{Name: "V1", Value: 1}}},
		&btf.Struct{Name: "btf_kfunc_id_set", Size: 8},
	)
	tLoop := TargetForBTF(specLoopAndRingBuf)
	if !tLoop.HasBPFLoop || !tLoop.HasEnum64 || !tLoop.HasUserRingBuf || !tLoop.HasKfuncMod {
		t.Fatalf("TargetForBTF(loop+ringbuf) = %+v, want HasBPFLoop, HasEnum64, HasUserRingBuf, and HasKfuncMod", tLoop)
	}
	if tLoop.HasIterNum || tLoop.HasArenaTags || tLoop.HasKsockWQAndSendto || tLoop.MaxStackBytes != MaxStackBytes {
		t.Fatalf("TargetForBTF(loop+ringbuf) = %+v, unexpected iter_num/arena/extended-stack capabilities enabled", tLoop)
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

	// Collect extern kfunc symbols, local subprogram symbols, and relocations.
	type subfunc struct {
		name string
		off  uint64
	}
	var subfuncs []subfunc
	var kfuncs []string
	kfuncIdx := map[string]uint32{}
	var rels []elf.Rel64
	byteOff := uint64(0)
	for _, in := range insns {
		if sym := in.Symbol(); strings.HasPrefix(sym, "sub_") {
			subfuncs = append(subfuncs, subfunc{name: sym, off: byteOff})
		}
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
	subNameOffs := make([]uint32, len(subfuncs))
	for i, sf := range subfuncs {
		subNameOffs[i] = addStr(&strtab, sf.name)
	}

	var shstrtab bytes.Buffer
	addStr(&shstrtab, "")
	shXdp := addStr(&shstrtab, "xdp")
	shRelXdp := addStr(&shstrtab, ".relxdp")
	shSymtab := addStr(&shstrtab, ".symtab")
	shStrtab := addStr(&shstrtab, ".strtab")
	shShstrtab := addStr(&shstrtab, ".shstrtab")

	// Build .symtab: [0]=null, [1]=progName (GLOBAL FUNC in sec 1), [2..]=extern kfuncs, then local subfuncs.
	var symBuf bytes.Buffer
	progSize := uint64(len(code))
	if len(subfuncs) > 0 {
		progSize = subfuncs[0].off
	}
	syms := []elf.Sym64{
		{},
		{Name: progNameOff, Info: elf.ST_INFO(elf.STB_GLOBAL, elf.STT_FUNC), Shndx: 1, Value: 0, Size: progSize},
	}
	for _, off := range kfuncNameOffs {
		syms = append(syms, elf.Sym64{
			Name:  off,
			Info:  elf.ST_INFO(elf.STB_GLOBAL, elf.STT_NOTYPE),
			Shndx: uint16(elf.SHN_UNDEF),
		})
	}
	for i, sf := range subfuncs {
		end := uint64(len(code))
		if i+1 < len(subfuncs) {
			end = subfuncs[i+1].off
		}
		syms = append(syms, elf.Sym64{
			Name:  subNameOffs[i],
			Info:  elf.ST_INFO(elf.STB_GLOBAL, elf.STT_FUNC),
			Shndx: 1,
			Value: sf.off,
			Size:  end - sf.off,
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
	// Extended stack (2048 bytes) + R0:R2 16-byte return pair.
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

	// Bpf_iter_num_{new,next,destroy} summing [1, 6) = 15.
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

func TestVMInterpretBPFLoop(t *testing.T) {
	t.Parallel()
	// Main: stack[-8] = 0 (accumulator), call bpf_loop(10, cb, &stack[-8], 0), return stack[-8].
	// Callback: if idx == 5 return 1 (break); else *ctx += idx; return 0 (continue).
	loadCB := asm.Instruction{
		OpCode:   asm.LoadImmOp(asm.DWord),
		Dst:      asm.R2,
		Src:      asm.PseudoFunc,
		Constant: 7, // relative offset from pc+1 (word 4) to loop_cb (word 11)
	}
	insns := asm.Instructions{
		asm.Mov.Imm(asm.R0, 0),
		asm.StoreMem(asm.R10, -8, asm.R0, asm.DWord),
		asm.Mov.Imm(asm.R1, 10),
		loadCB,
		asm.Mov.Reg(asm.R3, asm.R10),
		asm.Add.Imm(asm.R3, -8),
		asm.Mov.Imm(asm.R4, 0),
		asm.FnLoop.Call(),
		asm.LoadMem(asm.R0, asm.R10, -8, asm.DWord),
		asm.Return(),
		// Callback: R1 = idx, R2 = ctx
		asm.JEq.Imm(asm.R1, 5, "cb_break").WithSymbol("sub_loop_cb"),
		asm.LoadMem(asm.R3, asm.R2, 0, asm.DWord),
		asm.Add.Reg(asm.R3, asm.R1),
		asm.StoreMem(asm.R2, 0, asm.R3, asm.DWord),
		asm.Mov.Imm(asm.R0, 0),
		asm.Return(),
		asm.Mov.Imm(asm.R0, 1).WithSymbol("cb_break"),
		asm.Return(),
	}
	obj := buildMinimalBPFELF(t, "LoopBreakSum", insns)
	got, err := InterpretObject(obj, "LoopBreakSum", &VMContext{})
	if err != nil {
		t.Fatalf("InterpretObject(LoopBreakSum): %v", err)
	}
	// Sum of 0+1+2+3+4 = 10 before breaking at idx == 5.
	if got != 10 {
		t.Fatalf("InterpretObject(LoopBreakSum) = %d, want 10", got)
	}
}

func TestVMXDPAdjustAndUAPICodecs(t *testing.T) {
	t.Parallel()
	// Shrink head by 2, grow tail by 4, return new length via FnXdpGetBuffLen.
	insns := asm.Instructions{
		asm.Mov.Reg(asm.R6, asm.R1),
		asm.Mov.Imm(asm.R2, 2),
		asm.FnXdpAdjustHead.Call(),
		asm.JNE.Imm(asm.R0, 0, "fail"),
		asm.Mov.Reg(asm.R1, asm.R6),
		asm.Mov.Imm(asm.R2, 4),
		asm.FnXdpAdjustTail.Call(),
		asm.JNE.Imm(asm.R0, 0, "fail"),
		asm.Mov.Reg(asm.R1, asm.R6),
		asm.FnXdpGetBuffLen.Call(),
		asm.Return(),
		asm.Mov.Imm(asm.R0, 999).WithSymbol("fail"),
		asm.Return(),
	}
	obj := buildMinimalBPFELF(t, "XDPAdjust", insns)
	ctx := &VMContext{Data: []byte{10, 20, 30, 40, 50, 60}}
	got, err := InterpretObject(obj, "XDPAdjust", ctx)
	if err != nil {
		t.Fatalf("InterpretObject(XDPAdjust): %v", err)
	}
	// 6 - 2 + 4 = 8; leading bytes are [30, 40, 50, 60, 0, 0, 0, 0].
	if got != 8 || len(ctx.Data) != 8 || ctx.Data[0] != 30 || ctx.Data[3] != 60 || ctx.Data[4] != 0 {
		t.Fatalf("XDPAdjust = (ret=%d, data=%v), want (8, [30 40 50 60 0 0 0 0])", got, ctx.Data)
	}

	// UAPI SockAddr round-trip (IPv4 and IPv6).
	a4 := netip.MustParseAddrPort("192.0.2.10:8080")
	if got4 := DecodeSockAddrCtx(EncodeSockAddrCtx(2, 1, 6, a4)); got4 != a4 {
		t.Fatalf("DecodeSockAddrCtx(v4) = %v, want %v", got4, a4)
	}
	a6 := netip.MustParseAddrPort("[2001:db8::1]:443")
	if got6 := DecodeSockAddrCtx(EncodeSockAddrCtx(10, 1, 6, a6)); got6 != a6 {
		t.Fatalf("DecodeSockAddrCtx(v6) = %v, want %v", got6, a6)
	}
	optBuf := EncodeSockOptCtx(1, 2, -1, []byte{1, 2, 3, 4})
	if optLen, retVal := DecodeSockOptCtx(optBuf); optLen != 4 || retVal != -1 {
		t.Fatalf("DecodeSockOptCtx = (%d, %d), want (4, -1)", optLen, retVal)
	}
	if len(EncodeSockCtx(2, 1, 6)) != 80 || len(EncodeNetfilterCtx()) != 16 || len(EncodeFlowDissectorCtx()) != 256 {
		t.Fatal("unexpected UAPI context buffer length")
	}
}

func TestBTFDoesNotImplyProbedFeatures(t *testing.T) {
	t.Parallel()

	for _, name := range []string{
		"bpf_dynptr_slice", "bpf_sock_destroy", "bpf_map_sum_elem_count",
		"bpf_cpumask_create", "bpf_rbtree_add_impl", "bpf_throw",
		"bpf_load_acq_store_rel", "bpf_ksock_sendto", "bpf_cpuv4",
		"bpf_movsx", "bpf_memsx", "bpf_bswap", "bpf_sdiv", "bpf_gotol",
		"bpf_sleepable_spinlock",
	} {
		t.Run(name, func(t *testing.T) {
			target := TargetForBTF(buildBTFSpec(t, btfVoidFunc(name)))
			if target.ProbedFeatures != (ProbedFeatures{}) {
				t.Fatalf("%s alone enabled %+v", name, target.ProbedFeatures)
			}
			if name == "bpf_dynptr_slice" && !target.HasDynptrSlice {
				t.Fatal("missing direct dynptr_slice capability")
			}
		})
	}
}

func TestCPUv4InstructionsAndVM(t *testing.T) {
	t.Parallel()

	// Verify and interpret MOVSX8/16/32, MEMSX B/H/W, BSWAP 16/32/64, SDIV/SMOD, and GOTOL.
	insns := asm.Instructions{
		// Store -5 (0xfb) at stack[-8], load with LoadMemSX byte -> -5
		asm.Mov.Imm(asm.R1, 0xfb),
		asm.StoreMem(asm.R10, -8, asm.R1, asm.Byte),
		asm.LoadMemSX(asm.R2, asm.R10, -8, asm.Byte), // R2 = -5
		// MovSX16 from 0xfffe (-2) -> -2
		asm.Mov.Imm(asm.R3, 0xfffe),
		asm.MovSX16.Reg(asm.R3, asm.R3), // R3 = -2
		// SDiv: -5 / -2 = 2
		asm.Mov.Reg(asm.R4, asm.R2),
		asm.SDiv.Reg(asm.R4, asm.R3), // R4 = 2
		// SMod: -5 % -2 = -1
		asm.Mov.Reg(asm.R5, asm.R2),
		asm.SMod.Reg(asm.R5, asm.R3), // R5 = -1
		// R4 + R5 = 1
		asm.Add.Reg(asm.R4, asm.R5), // R4 = 1
		// BSwap 16 on 0x1234 -> 0x3412
		asm.Mov.Imm(asm.R6, 0x1234),
		asm.BSwap(asm.R6, asm.Half), // R6 = 0x3412
		// Conditional branch keeps the fallback reachable while GOTOL jumps over it.
		asm.JEq.Imm(asm.R4, 0, "alt"),
		asm.Instruction{
			OpCode:   asm.OpCode(asm.Jump32Class).SetJumpOp(asm.Ja),
			Constant: 1,
		},
		asm.Mov.Imm(asm.R6, 0).WithSymbol("alt"),
		asm.Add.Reg(asm.R6, asm.R4),
		asm.Mov.Reg(asm.R0, asm.R6),
		asm.Return(),
	}
	if err := VerifyEmitted(insns, 8); err != nil {
		t.Fatalf("VerifyEmitted(CPUv4) failed: %v", err)
	}
	obj := buildMinimalBPFELF(t, "CPUv4Ops", insns)
	got, err := InterpretObject(obj, "CPUv4Ops", &VMContext{})
	if err != nil {
		t.Fatalf("InterpretObject(CPUv4Ops): %v", err)
	}
	const want = uint64(0x3412 + 1)
	if got != want {
		t.Fatalf("InterpretObject(CPUv4Ops) = %#x, want %#x", got, want)
	}
}

func TestModernTargetAndMayGotoVM(t *testing.T) {
	t.Parallel()

	spec := buildBTFSpec(t,
		btfVoidFunc("bpf_throw"),
		btfVoidFunc("bpf_session_is_return"),
	)
	tgt := TargetForBTF(spec)
	if !tgt.HasGlobalArgTags || !tgt.HasMayGoto || !tgt.HasBPFThrow || !tgt.HasFastcall || !tgt.HasPercpuKptr || !tgt.HasSessionProbe || !tgt.HasUniversalPidTgid {
		t.Fatalf("TargetForBTF(bpf_throw+session) = %+v, want all modern capabilities enabled", tgt)
	}

	// Verify and execute a dynamic loop bounded by may_goto (BPF_JMP | BPF_JCOND).
	insns := asm.Instructions{
		asm.Mov.Imm(asm.R0, 0),
		asm.Instruction{
			OpCode: asm.OpCode(asm.JumpClass).SetJumpOp(asm.JCOND),
			Offset: -1,
		}.WithSymbol("loop").WithReference("done"),
		asm.Add.Imm(asm.R0, 1),
		asm.Ja.Label("loop"),
		asm.Return().WithSymbol("done"),
	}
	if err := VerifyEmitted(insns, 0); err != nil {
		t.Fatalf("VerifyEmitted(may_goto) failed: %v", err)
	}
	obj := buildMinimalBPFELF(t, "MayGotoLoop", insns)
	got, err := InterpretObject(obj, "MayGotoLoop", &VMContext{MaxSteps: 5000})
	if err != nil {
		t.Fatalf("InterpretObject(MayGotoLoop): %v", err)
	}
	if got != 1024 {
		t.Fatalf("InterpretObject(MayGotoLoop) = %d, want 1024", got)
	}
}

func TestLoadAcqStoreRelVMAndTarget(t *testing.T) {
	t.Parallel()

	spec := buildBTFSpec(t,
		btfVoidFunc("bpf_stream_vprintk"),
		btfVoidFunc("bpf_strcasecmp"),
	)
	tgt := TargetForBTF(spec)
	if !tgt.HasLoadAcqStoreRel || !tgt.HasSignedArenaLoad || !tgt.HasStringKfuncs || !tgt.HasProgStream || !tgt.HasPrivateStack || !tgt.HasArrayNullElision || !tgt.HasUptr {
		t.Fatalf("TargetForBTF(stream+string) = %+v, want all acqu/rel, stream, string, and uptr capabilities", tgt)
	}

	// Store-release 0x12345678 into stack[-8], load-acquire back into R0.
	insns := asm.Instructions{
		asm.Mov.Imm(asm.R2, 0x12345678),
		StoreRel(asm.R10, -8, asm.R2, asm.DWord),
		LoadAcq(asm.R0, asm.R10, -8, asm.DWord),
		asm.Return(),
	}
	if err := VerifyEmitted(insns, 8); err != nil {
		t.Fatalf("VerifyEmitted(LoadAcq/StoreRel) failed: %v", err)
	}
	var st VMState
	st.Regs[asm.R10] = MaxStackBytes
	if err := Interpret(insns, &st, 16); err != nil {
		t.Fatalf("Interpret(LoadAcq/StoreRel) error = %v", err)
	}
	if st.Regs[asm.R0] != 0x12345678 {
		t.Fatalf("Interpret(LoadAcq/StoreRel) R0 = %#x, want 0x12345678", st.Regs[asm.R0])
	}
}

func TestImplicitArgsAndCallXGotoXTarget(t *testing.T) {
	t.Parallel()

	// 3-parameter bpf_wq_set_callback_impl signals KF_IMPLICIT_ARGS and inferred
	// extended ABI capabilities, without falsely enabling directly proven BTF
	// capabilities whose enum values are absent.
	wqSpec := buildBTFSpec(t, &btf.Func{
		Name: "bpf_wq_set_callback_impl",
		Type: &btf.FuncProto{
			Return: &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed},
			Params: []btf.FuncParam{
				{Name: "wq", Type: &btf.Pointer{Target: &btf.Void{}}},
				{Name: "cb", Type: &btf.Pointer{Target: &btf.Void{}}},
				{Name: "flags", Type: &btf.Int{Name: "u32", Size: 4}},
			},
		},
	})
	wqTgt := TargetForBTF(wqSpec)
	if !wqTgt.HasImplicitArgs || !wqTgt.HasStackArgsR11 || !wqTgt.HasByValue16Args || !wqTgt.HasVoidGlobalFunc ||
		wqTgt.MaxCallFrames != 16 || !wqTgt.HasCallX || !wqTgt.HasGlobalPerCPUData || !wqTgt.HasArenaData || !wqTgt.HasBTFLoc {
		t.Fatalf("TargetForBTF(KF_IMPLICIT_ARGS) = %+v, want inferred extended ABI capabilities", wqTgt)
	}
	if wqTgt.HasResizableHash || wqTgt.HasGotoX || wqTgt.HasRingbufOverwrite {
		t.Fatalf("TargetForBTF(KF_IMPLICIT_ARGS) falsely enabled directly proven BTF capabilities: rhash=%v gotox=%v overwrite=%v",
			wqTgt.HasResizableHash, wqTgt.HasGotoX, wqTgt.HasRingbufOverwrite)
	}

	// Directly proven enum capabilities require their exact BTF enum entries.
	fullSpec := buildBTFSpec(t,
		&btf.Enum{
			Name: "bpf_map_type",
			Size: 4,
			Values: []btf.EnumValue{
				{Name: "BPF_MAP_TYPE_CGRP_STORAGE", Value: 32},
				{Name: "BPF_MAP_TYPE_INSN_ARRAY", Value: 34},
				{Name: "BPF_MAP_TYPE_RHASH", Value: 35},
			},
		},
		&btf.Enum{
			Name: "",
			Size: 4,
			Values: []btf.EnumValue{
				{Name: "BPF_F_RB_OVERWRITE", Value: 1 << 19},
			},
		},
	)
	fullTgt := TargetForBTF(fullSpec)
	if !fullTgt.HasCgroupStorage || !fullTgt.HasResizableHash || !fullTgt.HasGotoX || !fullTgt.HasRingbufOverwrite {
		t.Fatalf("TargetForBTF(map enums) = %+v, want direct BTF enum capabilities", fullTgt)
	}
	if fullTgt.HasImplicitArgs {
		t.Fatalf("TargetForBTF(map enums) falsely enabled HasImplicitArgs")
	}

	if err := Current.Instructions.Validate(CallX(asm.R6)); err != nil {
		t.Fatalf("Validate(CallX) = %v, want nil", err)
	}
	if err := Current.Instructions.Validate(GotoX(asm.R6)); err != nil {
		t.Fatalf("Validate(GotoX) = %v, want nil", err)
	}
}

func TestStrictVMNestedSubprogramCallsPreserveR6ToR9(t *testing.T) {
	prog := asm.Instructions{
		asm.Mov.Imm(asm.R6, 0x101),
		asm.Mov.Imm(asm.R7, 0x202),
		asm.Mov.Imm(asm.R8, 0x303),
		asm.Mov.Imm(asm.R9, 0x404),
		asm.Mov.Imm(asm.R1, 10),
		asm.Call.Label("middle"),
		asm.Add.Reg(asm.R6, asm.R0),
		asm.Mov.Imm(asm.R1, 20),
		asm.Call.Label("middle"),
		asm.Add.Reg(asm.R0, asm.R6),
		asm.Add.Reg(asm.R0, asm.R7),
		asm.Add.Reg(asm.R0, asm.R8),
		asm.Add.Reg(asm.R0, asm.R9),
		asm.Return(),

		// middle(r1): overwrites R6..R9, calls leaf(r1), returns r6 + leaf(r1)
		asm.Mov.Reg(asm.R6, asm.R1).WithSymbol("middle"),
		asm.Mov.Imm(asm.R7, 0x777),
		asm.Mov.Imm(asm.R8, 0x888),
		asm.Mov.Imm(asm.R9, 0x999),
		asm.Call.Label("leaf"),
		asm.Add.Reg(asm.R0, asm.R6),
		asm.Return(),

		// leaf(r1): overwrites R6..R9 and returns r1 + 5
		asm.Mov.Imm(asm.R6, -1).WithSymbol("leaf"),
		asm.Mov.Imm(asm.R7, -2),
		asm.Mov.Imm(asm.R8, -3),
		asm.Mov.Imm(asm.R9, -4),
		asm.Mov.Reg(asm.R0, asm.R1),
		asm.Add.Imm(asm.R0, 5),
		asm.Return(),
	}
	st := &VMState{Regs: [11]uint64{asm.R10: MaxStackBytes}}
	e := &vm{
		state:    st,
		ctx:      &VMContext{},
		strict:   true,
		minWrite: MaxStackBytes,
		maxStack: MaxStackBytes,
		stack:    make([]byte, MaxStackBytes),
		mapAddrs: map[string][2]uint64{},
	}
	if err := e.exec(prog, 128); err != nil {
		t.Fatalf("strict VM nested call failed: %v", err)
	}
	want := uint64(0x101 + 25 + 45 + 0x202 + 0x303 + 0x404)
	if st.Regs[asm.R0] != want {
		t.Fatalf("nested call R0 = %#x, want %#x", st.Regs[asm.R0], want)
	}
}

func TestStrictVMOutParamStackBufferSurvivesSubprogramCall(t *testing.T) {
	// Caller passes an uninitialized out-parameter stack buffer (R1 = R10 - 16)
	// to a subprogram that writes to it and also uses its own local stack slot.
	// The callee's frame must start below R10 - 16 so Exit does not wipe the
	// caller's out-parameter buffer.
	prog := asm.Instructions{
		asm.Mov.Reg(asm.R1, asm.R10),
		asm.Add.Imm(asm.R1, -16),
		asm.Call.Label("write_out"),
		asm.LoadMem(asm.R0, asm.R10, -16, asm.DWord),
		asm.LoadMem(asm.R2, asm.R10, -8, asm.DWord),
		asm.Add.Reg(asm.R0, asm.R2),
		asm.Return(),

		asm.StoreImm(asm.R10, -8, 0x99, asm.DWord).WithSymbol("write_out"),
		asm.StoreImm(asm.R1, 0, 0x1111, asm.DWord),
		asm.StoreImm(asm.R1, 8, 0x2222, asm.DWord),
		asm.Mov.Imm(asm.R0, 0),
		asm.Return(),
	}
	st := &VMState{Regs: [11]uint64{asm.R10: MaxStackBytes}}
	e := &vm{
		state:    st,
		ctx:      &VMContext{},
		strict:   true,
		minWrite: MaxStackBytes,
		maxStack: MaxStackBytes,
		stack:    make([]byte, MaxStackBytes),
		mapAddrs: map[string][2]uint64{},
	}
	if err := e.exec(prog, 64); err != nil {
		t.Fatalf("out-param subprogram VM failed: %v", err)
	}
	if st.Regs[asm.R0] != 0x3333 {
		t.Fatalf("out-param result = %#x, want 0x3333", st.Regs[asm.R0])
	}
}

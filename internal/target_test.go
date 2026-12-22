// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"os"
	"reflect"
	"runtime"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"
	"golang.org/x/sys/unix"
)

func TestCurrentBPFCallConventions(t *testing.T) {
	wantEntryArgs := []asm.Register{asm.R1}
	wantCallArgs := []asm.Register{asm.R1, asm.R2, asm.R3, asm.R4, asm.R5}
	wantClobbers := []asm.Register{asm.R0, asm.R1, asm.R2, asm.R3, asm.R4, asm.R5}
	if !reflect.DeepEqual(currentBPF.entry.argumentRegisters, wantEntryArgs) || currentBPF.entry.resultRegister != asm.R0 {
		t.Fatalf("entry ABI = %#v, want arguments %v and result R0", currentBPF.entry, wantEntryArgs)
	}
	for _, test := range []struct {
		name       string
		convention callConvention
	}{
		{name: "helper", convention: currentBPF.helper},
		{name: "subprogram", convention: currentBPF.subprogram},
	} {
		name, convention := test.name, test.convention
		if !reflect.DeepEqual(convention.argumentRegisters, wantCallArgs) || convention.resultRegister != asm.R0 {
			t.Errorf("%s ABI = %#v, want arguments %v and result R0", name, convention, wantCallArgs)
		}
		if !reflect.DeepEqual(convention.clobberedRegisters, wantClobbers) {
			t.Errorf("%s clobbers = %v, want %v", name, convention.clobberedRegisters, wantClobbers)
		}
		registers, err := convention.arguments(5)
		if err != nil || !reflect.DeepEqual(registers, wantCallArgs) {
			t.Errorf("%s five-argument mapping = %v, %v", name, registers, err)
		}
		if _, err := convention.arguments(6); err == nil {
			t.Errorf("%s accepted a sixth argument", name)
		}
	}
	if registers, err := currentBPF.subprogram.arguments(0); err != nil || len(registers) != 0 {
		t.Errorf("zero-argument mapping = %v, %v", registers, err)
	}
}

func TestNativeCallLicense(t *testing.T) {
	for _, instruction := range []asm.Instruction{
		kfuncCall(bpfWQInitKfunc), kfuncCall(taskAcquireKfunc),
		asm.FnTracePrintk.Call(), asm.FnGetCurrentTaskBtf.Call(), asm.FnTimerStart.Call(),
	} {
		instructions := asm.Instructions{instruction}
		if err := validateKernelHelperLicense(instructions, nil, "Proprietary"); err == nil ||
			!strings.Contains(err.Error(), "requires a GPL-compatible") {
			t.Errorf("non-GPL %s = %v, want license diagnostic", instruction, err)
		}
		if err := validateKernelHelperLicense(instructions, nil, "Dual BSD/GPL"); err != nil {
			t.Errorf("dual-licensed %s = %v", instruction, err)
		}
	}
	if err := validateKernelHelperLicense(asm.Instructions{asm.FnMapLookupElem.Call()}, nil, "Proprietary"); err != nil {
		t.Errorf("non-GPL map lookup = %v", err)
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
		if err := currentBPF.instructions.validate(instruction); err != nil {
			t.Errorf("rejected supported instruction %s: %v", instruction, err)
		}
	}

	rejected := []asm.Instruction{
		asm.LoadAbs(0, asm.Word),
		asm.FetchAdd.Mem(asm.R1, asm.R2, asm.Half, 16),
		asm.FnSendSignal.Call(),
	}
	for _, instruction := range rejected {
		if err := currentBPF.instructions.validate(instruction); err == nil {
			t.Errorf("accepted unsupported instruction %s", instruction)
		}
	}
}

func TestCompileCallABI(t *testing.T) {
	first, err := testCompileCollection("testdata/abi.go", "CallABIRegisters", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	second, err := testCompileCollection("testdata/abi.go", "CallABIRegisters", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	program := first.Programs["CallABIRegisters"]
	if program == nil {
		t.Fatal("CompileCollection() omitted CallABIRegisters")
	}
	secondProgram := second.Programs["CallABIRegisters"]
	if secondProgram == nil {
		t.Fatal("second CompileCollection() omitted CallABIRegisters")
	}
	if len(first.Maps) != 2 || first.Maps["CallABIResults"] == nil || first.Maps[".rodata"] == nil {
		t.Fatalf("CompileCollection() maps = %v, want CallABIResults and the Printk string data section", mapKeys(first.Maps))
	}
	mapSpec := first.Maps["CallABIResults"]
	if mapSpec.Type != ebpf.Array || mapSpec.KeySize != 4 || mapSpec.ValueSize != 4 || mapSpec.MaxEntries != 1 {
		t.Fatalf("CallABIResults map = %+v, want one-entry uint32 array", mapSpec)
	}
	if !reflect.DeepEqual(program.Instructions, secondProgram.Instructions) {
		t.Fatal("repeated call ABI compilation returned different instructions")
	}

	var taskPIDCall, printkCall, subprogramCall, mapUpdateCall int
	var mapReference bool
	taskPIDCallIndex, printkIndex, subprogramIndex := -1, -1, -1
	for index, instruction := range program.Instructions {
		mapReference = mapReference || (instruction.IsLoadFromMap() && instruction.Reference() == "CallABIResults")
		if !instruction.IsBuiltinCall() {
			if instruction.OpCode.JumpOp() == asm.Call && instruction.Reference() != "" {
				subprogramCall++
				subprogramIndex = index
				calleeStart := -1
				for candidate, calleeInstruction := range program.Instructions {
					if calleeInstruction.Symbol() == instruction.Reference() {
						calleeStart = candidate
						break
					}
				}
				if calleeStart < 0 {
					t.Fatalf("subprogram target %q has no prologue", instruction.Reference())
				}
				prologueEnd := min(calleeStart+40, len(program.Instructions))
				for argument := range 5 {
					incoming := asm.Register(int(asm.R1) + argument)
					if !storesOrMovesArgument(program.Instructions[calleeStart:prologueEnd], incoming) {
						t.Errorf("parameter %d is not captured from %s in the subprogram prologue", argument+1, incoming)
					}
				}
				for argument := range 5 {
					argRegister := asm.Register(int(asm.R1) + argument)
					if !writesRegister(program.Instructions[max(0, index-40):index], argRegister) {
						t.Errorf("argument %d is not prepared in %s before the subprogram call", argument+1, argRegister)
					}
				}
				resultEnd := min(index+1+len(calleeSavedRegisters)+4, len(program.Instructions))
				if !storesOrMovesArgument(program.Instructions[index+1:resultEnd], currentBPF.subprogram.resultRegister) {
					t.Errorf("subprogram result %s is not preserved after the call", currentBPF.subprogram.resultRegister)
				}
			}
			continue
		}
		switch instruction.Constant {
		case int64(asm.FnGetCurrentPidTgid):
			taskPIDCall++
			taskPIDCallIndex = index
		case int64(asm.FnTracePrintk):
			printkCall++
			printkIndex = index
			if index < 3 || program.Instructions[index-3].Dst != currentBPF.helper.argumentRegisters[0] ||
				program.Instructions[index-1].Dst != currentBPF.helper.argumentRegisters[1] {
				t.Errorf("Printk arguments were not prepared in R1 and R2")
			}
		case int64(asm.FnMapUpdateElem):
			mapUpdateCall++
		}
	}
	if taskPIDCall != 1 || printkCall != 1 || subprogramCall != 1 || mapUpdateCall != 1 || !mapReference {
		t.Fatalf("calls/references: task PID=%d Printk=%d subprogram=%d MapUpdate=%d map=%v; want one of each and CallABIResults", taskPIDCall, printkCall, subprogramCall, mapUpdateCall, mapReference)
	}
	pidSaved, pidRegister, pidSlot := findSavedCallResult(program.Instructions[taskPIDCallIndex+1:printkIndex], currentBPF.helper.resultRegister)
	if !pidSaved {
		t.Error("task PID result was not preserved from R0 across the helper call")
	}
	if pidRegister != 0 {
		if !readsRegister(program.Instructions[printkIndex+1:subprogramIndex], pidRegister) ||
			!readsRegister(program.Instructions[subprogramIndex+2:], pidRegister) {
			t.Errorf("pid value in callee-saved register %s was not live across both calls", pidRegister)
		}
	} else if !hasStackLoadAtOffset(program.Instructions[printkIndex+1:subprogramIndex], pidSlot) ||
		!hasStackLoadAtOffset(program.Instructions[subprogramIndex+2:], pidSlot) {
		t.Error("pid value was not reloaded from its stack slot after calls")
	}
}

func storesOrMovesArgument(instructions []asm.Instruction, incoming asm.Register) bool {
	for _, instruction := range instructions {
		if (instruction.OpCode == asm.StoreMemOp(asm.DWord) && instruction.Src == incoming && instruction.Dst == asm.R10) ||
			(isRegisterMove(instruction) && instruction.Src == incoming &&
				instruction.Dst >= asm.R6 && instruction.Dst <= asm.R9) {
			return true
		}
	}
	return false
}

func writesRegister(instructions []asm.Instruction, register asm.Register) bool {
	for _, instruction := range instructions {
		if instruction.Dst == register && instruction.OpCode.Class() != asm.JumpClass && instruction.OpCode.Class() != asm.Jump32Class {
			return true
		}
	}
	return false
}

func readsRegister(instructions []asm.Instruction, register asm.Register) bool {
	for _, instruction := range instructions {
		if instruction.Src == register {
			return true
		}
	}
	return false
}

func findSavedCallResult(instructions []asm.Instruction, result asm.Register) (bool, asm.Register, int16) {
	for _, instruction := range instructions {
		if instruction.OpCode == asm.StoreMemOp(asm.DWord) && instruction.Dst == asm.R10 && instruction.Src == result {
			return true, 0, instruction.Offset
		}
		if isRegisterMove(instruction) && instruction.Src == result &&
			instruction.Dst >= asm.R6 && instruction.Dst <= asm.R9 {
			return true, instruction.Dst, 0
		}
	}
	return false, 0, 0
}

func isRegisterMove(instruction asm.Instruction) bool {
	return instruction.OpCode.Class() == asm.ALU64Class && instruction.OpCode.ALUOp() == asm.Mov &&
		instruction.OpCode.Source() == asm.RegSource
}

func TestCompileRejectsUnsupportedSubprogramSignatures(t *testing.T) {
	tests := []struct {
		entry string
		want  string
	}{
		{entry: "UnsupportedPointerResults", want: "multiple return values must be supported scalars, fixed aggregates, or bounded strings"},
	}
	for _, test := range tests {
		t.Run(test.entry, func(t *testing.T) {
			program, err := testCompileFile("testdata/abi.go", test.entry, ebpf.TracePoint)
			if err == nil || program != nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("CompileFile() = (%v, %v), want error containing %q", program, err, test.want)
			}
			if strings.Contains(test.entry, "MultipleResults") && !strings.Contains(err.Error(), "abi.go:") {
				t.Errorf("CompileFile() error = %v, want a source-located multiple-result diagnostic", err)
			}
		})
	}
}

func TestCompileFrameABICases(t *testing.T) {
	for _, test := range []struct {
		file  string
		entry string
		kind  ebpf.ProgramType
	}{
		{file: "testdata/abi.go", entry: "CallABISixArguments", kind: ebpf.TracePoint},
		{file: "testdata/abi.go", entry: "MultipleResultsExceedArgumentRegisters", kind: ebpf.TracePoint},
		{file: "testdata/abi.go", entry: "ABIFrameTwelveArguments", kind: ebpf.XDP},
		{file: "testdata/abi.go", entry: "ABIFrameMixedTuple", kind: ebpf.XDP},
		{file: "testdata/abi.go", entry: "ABIFrameZeroArguments", kind: ebpf.XDP},
		{file: "testdata/abi.go", entry: "ABIFrameOneArgument", kind: ebpf.XDP},
		{file: "testdata/abi.go", entry: "ABIFrameTwoArguments", kind: ebpf.XDP},
		{file: "testdata/abi.go", entry: "ABIFrameFourArguments", kind: ebpf.XDP},
		{file: "testdata/abi.go", entry: "ABIFrameFiveArguments", kind: ebpf.XDP},
		{file: "testdata/abi.go", entry: "ABIFrameSixArguments", kind: ebpf.XDP},
		{file: "testdata/abi.go", entry: "ABIFrameFiveResults", kind: ebpf.XDP},
		{file: "testdata/abi.go", entry: "ABIFrameNestedCall", kind: ebpf.XDP},
		{file: "testdata/abi.go", entry: "ABIFramePointerAlias", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicZeroArguments", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicZeroArgumentsIsNil", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicPackedArguments", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicPackedValues", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicSliceSpread", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicSliceSpreadPreservesBacking", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicEmptyNonNilSpread", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicPrefixAndSpread", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicArgumentsEvaluatedLeftToRight", kind: ebpf.XDP},
		{file: "testdata/calls.go", entry: "VariadicNamedElementType", kind: ebpf.XDP},
	} {
		entry := test.entry
		t.Run(entry, func(t *testing.T) {
			program, err := testCompileFile(test.file, entry, test.kind)
			if err != nil {
				t.Fatalf("CompileFile() error = %v", err)
			}
			if program == nil || len(program.Instructions) == 0 {
				t.Fatalf("CompileFile() = %#v, want nonempty frame-ABI program", program)
			}
		})
	}
}

func TestCompileFrameABIDoesNotStackPromoteAnEscapingAlias(t *testing.T) {
	program, err := testCompileFile("testdata/abi.go", "ABIFramePointerEscapeRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "heap allocation") {
		t.Fatalf("CompileFile() = (%v, %v), want an explicit rejection for a pointer alias retained beyond the call", program, err)
	}
}

func TestCompileSubprogramMultipleResults(t *testing.T) {
	program, err := testCompileFile("testdata/abi.go", "CallABIMultipleResults", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileFile() error = %v", err)
	}
	if program == nil || program.Type != ebpf.TracePoint || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want nonempty tracepoint program", program)
	}
}

func TestSubprogramCallPreservesAllocatedRegisters(t *testing.T) {
	collection, err := testCompileCollection("testdata/abi.go", "CallABIRegisters", ebpf.TracePoint)
	if err != nil {
		t.Fatal(err)
	}
	program := collection.Programs["CallABIRegisters"]
	if program == nil {
		t.Fatal("CompileCollection() omitted CallABIRegisters")
	}
	callIndex := -1
	for index, instruction := range program.Instructions {
		if instruction.OpCode.JumpOp() == asm.Call && instruction.Reference() != "" {
			callIndex = index
			break
		}
	}
	if callIndex < 0 {
		t.Fatal("program has no subprogram call")
	}
	if callIndex < len(calleeSavedRegisters) || callIndex+len(calleeSavedRegisters) >= len(program.Instructions) {
		t.Fatal("subprogram call has no caller-save sequence")
	}
	for index, register := range calleeSavedRegisters {
		store := program.Instructions[callIndex-len(calleeSavedRegisters)+index]
		load := program.Instructions[callIndex+1+index]
		if store.OpCode != asm.StoreMemOp(asm.DWord) || store.Dst != asm.R10 || store.Src != register {
			t.Errorf("call does not save %s immediately before the subprogram", register)
		}
		if load.OpCode != asm.LoadMemOp(asm.DWord) || load.Dst != register || load.Src != asm.R10 || load.Offset != store.Offset {
			t.Errorf("call does not restore %s from its caller stack slot", register)
		}
	}
	target := program.Instructions[callIndex].Reference()
	start := -1
	for index, instruction := range program.Instructions {
		if instruction.Symbol() == target {
			start = index
			break
		}
	}
	if start < 0 || start+len(calleeSavedRegisters) >= len(program.Instructions) {
		t.Fatalf("subprogram %q has no register initialization", target)
	}
	for index, register := range calleeSavedRegisters {
		instruction := program.Instructions[start+index]
		if instruction.OpCode != asm.Mov.Imm(register, 0).OpCode || instruction.Dst != register || instruction.Constant != 0 {
			t.Errorf("subprogram must initialize %s before reading it", register)
		}
	}
}

func hasStackLoadAtOffset(instructions asm.Instructions, offset int16) bool {
	for _, instruction := range instructions {
		if instruction.OpCode == asm.LoadMemOp(asm.DWord) && instruction.Src == asm.R10 && instruction.Offset == offset {
			return true
		}
	}
	return false
}

func TestCompileFileRejectsUnsupportedProgramType(t *testing.T) {
	spec, err := testCompileFile("testdata/tracepoint.go", "TracepointRingbufEvent", ebpf.ProgramType(1<<31))
	if err == nil || spec != nil || !strings.Contains(err.Error(), "not supported") {
		t.Fatalf("CompileFile() = (%v, %v), want unsupported-type error", spec, err)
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
	object, err := testCompileObject("testdata/xdp.go", "XDPFilterMarker", ebpf.XDP, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile XDPFilterMarker: %v", err)
	}
	if _, err := VerifyObject(object, "MissingEntry", nil); err == nil || !strings.Contains(err.Error(), "absent from the ELF") {
		t.Fatalf("VerifyObject(object, MissingEntry, nil) error = %v, want missing-entry diagnostic", err)
	}
}

func TestVerifyObjectOfflineBTF(t *testing.T) {
	object, err := testCompileObject("testdata/xdp.go", "XDPFilterMarker", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("compile XDPFilterMarker: %v", err)
	}
	builder, err := btf.NewBuilder([]btf.Type{&btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}}, nil)
	if err != nil {
		t.Fatalf("btf.NewBuilder: %v", err)
	}
	rawBTF, err := builder.Marshal(nil, nil)
	if err != nil {
		t.Fatalf("marshal synthetic BTF: %v", err)
	}
	refSpec, err := btf.LoadSpecFromReader(bytes.NewReader(rawBTF))
	if err != nil {
		t.Fatalf("LoadSpecFromReader: %v", err)
	}
	res, err := VerifyObject(object, "XDPFilterMarker", refSpec)
	if err != nil {
		t.Fatalf("VerifyObject offline BTF: %v", err)
	}
	if res.Entry != "XDPFilterMarker" || res.ProgramType != "xdp" || res.Mode != "btf" {
		t.Fatalf("VerifyObject result = %+v, want entry=XDPFilterMarker type=xdp mode=btf", res)
	}
}

func TestKernel_Targets_KernelEnvironment(t *testing.T) {
	subject(t, subjectTarget)
	t.Parallel()
	requireKernelTests(t)

	var uts unix.Utsname
	if err := unix.Uname(&uts); err != nil {
		t.Fatalf("read kernel release: %v", err)
	}
	release := unix.ByteSliceToString(uts.Release[:])
	arch := unix.ByteSliceToString(uts.Machine[:])
	recordKernelEnvironment(t, release, arch, runtime.Version())
	if want := os.Getenv("RURAQ_KERNEL_RELEASE"); want != "" && !kernelReleaseMatches(release, want) {
		t.Fatalf("kernel release = %q, want %q", release, want)
	}
	if _, err := btf.LoadKernelSpec(); err != nil {
		t.Fatalf("read kernel BTF: %v", err)
	}
}

func kernelReleaseMatches(release, want string) bool {
	if release == want || strings.HasPrefix(release, want+"-") {
		return true
	}
	if before, after, ok := strings.Cut(want, "-"); ok && release == before+".0-"+after {
		return true
	}
	return false
}

func TestKernel_Targets_Verify(t *testing.T) {
	subject(t, subjectTarget)
	t.Parallel()
	requireKernelTests(t)
	artifact := kernelProgramArtifact{
		source: "internal/testdata/xdp.go",
		entry:  "XDPFilterMarker",
		kind:   ebpf.XDP,
	}
	object, err := kernelTestObject(t, artifact, &Options{License: "GPL"})
	if err != nil {
		t.Fatalf("compile verify fixture: %v", err)
	}
	res, err := VerifyObject(object, "XDPFilterMarker", nil)
	recordKernelVerifierOutcome(t, err)
	if permissionUnavailable(err) {
		t.Fatalf("target verification probes are unavailable in the enabled kernel job: %v", err)
	}
	if err != nil {
		t.Fatalf("VerifyObject: %v", err)
	}
	if res.Entry != "XDPFilterMarker" || res.ProgramType != "xdp" || res.Mode != "kernel" {
		t.Fatalf("VerifyObject result = %+v, want entry=XDPFilterMarker type=xdp mode=kernel", res)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		t.Fatalf("read verify fixture: %v", err)
	}
	recordCollection(t, collection)
}

func TestCompileHelperCalls(t *testing.T) {
	t.Run("scalars and comm", func(t *testing.T) {
		obj, err := testCompileObject("testdata/tracepoint_process.go", "TracepointScalarAndCommHelpers", ebpf.TracePoint, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		prog := spec.Programs["TracepointScalarAndCommHelpers"]
		if prog == nil {
			t.Fatal("missing compiled program")
		}
		seen := make(map[asm.BuiltinFunc]bool)
		for _, ins := range prog.Instructions {
			if ins.IsBuiltinCall() {
				seen[asm.BuiltinFunc(ins.Constant)] = true
			}
		}
		for _, want := range []asm.BuiltinFunc{
			asm.FnKtimeGetNs, asm.FnGetSmpProcessorId, asm.FnGetCurrentUidGid, asm.FnGetPrandomU32, asm.FnGetCurrentComm,
		} {
			if !seen[want] {
				t.Errorf("missing expected helper call %v", want)
			}
		}
	})

	t.Run("math rand v2 bounded and 64-bit", func(t *testing.T) {
		obj, err := testCompileObject("testdata/tracepoint_process.go", "TracepointRandomSamples", ebpf.TracePoint, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		prog := spec.Programs["TracepointRandomSamples"]
		if prog == nil {
			t.Fatal("missing compiled program")
		}
		var randomCalls int
		for _, ins := range prog.Instructions {
			if ins.IsBuiltinCall() && asm.BuiltinFunc(ins.Constant) == asm.FnGetPrandomU32 {
				randomCalls++
			}
		}
		if randomCalls != 4 {
			t.Fatalf("random helper calls = %d, want 4", randomCalls)
		}
	})

	t.Run("reject zero math rand bound", func(t *testing.T) {
		_, err := testCompileObject("testdata/tracepoint_process.go", "TracepointRandomZeroRejected", ebpf.TracePoint, &Options{License: "GPL", EnableBTF: true})
		if err == nil || !strings.Contains(err.Error(), "bound must be statically proven positive") {
			t.Fatalf("CompileObject error = %v, want positive-bound diagnostic", err)
		}
	})

	t.Run("task storage of monotonic time", func(t *testing.T) {
		obj, err := testCompileObject("testdata/tracepoint_process.go", "TracepointTaskTime", ebpf.RawTracepoint, &Options{License: "GPL", EnableBTF: true, EnableCORE: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		if mapSpec := spec.Maps["StartTimes"]; mapSpec == nil || mapSpec.Type != ebpf.TaskStorage || mapSpec.ValueSize != 8 {
			t.Fatalf("TaskStorage time map = %+v, want 8-byte monotonic values", mapSpec)
		}
	})

	t.Run("hash map of monotonic time", func(t *testing.T) {
		obj, err := testCompileObject("testdata/tracepoint_process.go", "TracepointHashTime", ebpf.TracePoint, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		if mapSpec := spec.Maps["HashStartTimes"]; mapSpec == nil || mapSpec.Type != ebpf.Hash || mapSpec.ValueSize != 8 {
			t.Fatalf("HashMap time map = %+v, want 8-byte monotonic values", mapSpec)
		}
	})

	t.Run("probe read kernel and user", func(t *testing.T) {
		obj, err := testCompileObject("testdata/tracepoint_process.go", "TracepointProbeReadHelpers", ebpf.TracePoint, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		prog := spec.Programs["TracepointProbeReadHelpers"]
		seen := make(map[asm.BuiltinFunc]bool)
		for _, ins := range prog.Instructions {
			if ins.IsBuiltinCall() {
				seen[asm.BuiltinFunc(ins.Constant)] = true
			}
		}
		for _, want := range []asm.BuiltinFunc{asm.FnProbeReadKernel, asm.FnProbeReadUser} {
			if !seen[want] {
				t.Errorf("missing expected helper call %v", want)
			}
		}
	})

	t.Run("XDP adjust head and tail", func(t *testing.T) {
		obj, err := testCompileObject("testdata/xdp.go", "XDPAdjustHeadTail", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
		if err != nil {
			t.Fatalf("CompileObject: %v", err)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
		if err != nil {
			t.Fatalf("LoadCollectionSpecFromReader: %v", err)
		}
		prog := spec.Programs["XDPAdjustHeadTail"]
		seen := make(map[asm.BuiltinFunc]bool)
		for _, ins := range prog.Instructions {
			if ins.IsBuiltinCall() {
				seen[asm.BuiltinFunc(ins.Constant)] = true
			}
		}
		for _, want := range []asm.BuiltinFunc{asm.FnXdpAdjustHead, asm.FnXdpAdjustTail} {
			if !seen[want] {
				t.Errorf("missing expected helper call %v", want)
			}
		}
	})
}

func TestCompileRejectsInvalidHelperContracts(t *testing.T) {
	tests := []struct {
		name    string
		file    string
		entry   string
		kind    ebpf.ProgramType
		license string
		want    string
	}{
		{name: "println requires GPL", file: "testdata/tracepoint_process.go", entry: "TracepointProcessEvent", kind: ebpf.TracePoint, license: "Apache-2.0", want: "GPL-compatible"},
		{name: "probe read bool rejected", file: "testdata/tracepoint_process.go", entry: "TracepointProbeReadBoolRejected", kind: ebpf.TracePoint, license: "GPL", want: "without booleans or pointers"},
		{name: "probe read requires GPL", file: "testdata/tracepoint_process.go", entry: "TracepointProbeReadHelpers", kind: ebpf.TracePoint, license: "Apache-2.0", want: "GPL-compatible"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			obj, err := testCompileObject(tc.file, tc.entry, tc.kind, &Options{License: tc.license, EnableBTF: true})
			if err == nil || obj != nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("CompileObject(%s) = (%d bytes, %v), want error containing %q", tc.entry, len(obj), err, tc.want)
			}
		})
	}
}

func TestCompileCommName(t *testing.T) {
	if _, err := testCompileFile("testdata/tracepoint_process.go", "TracepointCommName", ebpf.TracePoint); err != nil {
		t.Fatal(err)
	}
}

func TestSocketEndpoints(t *testing.T) {
	for _, tc := range []struct {
		entry, section string
		kind           ebpf.ProgramType
		offsets        []int16
	}{
		{"Connect6Endpoint", "cgroup/connect6", ebpf.CGroupSockAddr, []int16{8, 12, 16, 20, 24, 28, 36}},
		{"CgroupConnectPolicy", "cgroup/connect4", ebpf.CGroupSockAddr, []int16{24}},
		{"DenySocketLookup", "sk_lookup", ebpf.SkLookup, []int16{60}},
	} {
		t.Run(tc.entry, func(t *testing.T) {
			obj, err := testCompileObject("testdata/tc.go", tc.entry, tc.kind, &Options{License: "GPL", Section: tc.section})
			if err != nil {
				t.Fatal(err)
			}
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
			if err != nil {
				t.Fatal(err)
			}
			loads := make(map[int16]bool)
			for _, ins := range spec.Programs[tc.entry].Instructions {
				if ins.OpCode == asm.LoadMemOp(asm.Word) && ins.Src == asm.R1 {
					loads[ins.Offset] = true
				}
			}
			for _, off := range tc.offsets {
				if !loads[off] {
					t.Errorf("missing context word at offset %d in %v", off, loads)
				}
			}
		})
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
	effMov := currentBPF.instructions.effect(insns[0])
	if !effMov.writesDst || effMov.readsDst || effMov.readsSrc {
		t.Fatalf("unexpected MovImm effect: %+v", effMov)
	}
	effCall := currentBPF.instructions.effect(asm.FnGetCurrentPidTgid.Call())
	if !effCall.isCall || !effCall.clobbersCallerSaved || !effCall.writesR0 {
		t.Fatalf("unexpected Call effect: %+v", effCall)
	}
	state := &bpfVMState{}
	state.Regs[asm.R10] = MaxStackBytes
	if err := interpretBPF(insns, state, 100); err != nil {
		t.Fatalf("interpretBPF() error = %v", err)
	}
	if state.Regs[asm.R0] != 42 {
		t.Fatalf("interpretBPF() R0 = %d, want 42", state.Regs[asm.R0])
	}
}

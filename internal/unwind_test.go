// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"bytes"
	"go/types"
	"path/filepath"
	"strings"
	"testing"

	"github.com/cilium/ebpf"

	"ruraq.dev/internal/bpf"
)

func TestRecoverOutsideDeferReturnsNil(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "RecoverOutsideDefer", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(RecoverOutsideDefer) error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(RecoverOutsideDefer) = %#v, want a nonempty XDP program", program)
	}
	if got := recoverOutsideDeferHostReference(); got != 42 {
		t.Fatalf("native Go reference = %d, want 42", got)
	}
}

func TestRecoverOutsideDeferCommaOkReturnsZeroAndFalse(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "RecoverOutsideDeferCommaOk", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(RecoverOutsideDeferCommaOk) error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(RecoverOutsideDeferCommaOk) = %#v, want a nonempty XDP program", program)
	}
	if got := recoverOutsideDeferCommaOkHostReference(); got != 42 {
		t.Fatalf("native Go reference = %d, want 42", got)
	}
}

func TestRecoverExplicitPanicReturnsDeferredNamedResult(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "RecoverExplicitPanic", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(RecoverExplicitPanic) error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(RecoverExplicitPanic) = %#v, want a nonempty XDP program", program)
	}
	if got := recoverExplicitPanicHostReference(); got != 42 {
		t.Fatalf("native Go reference = %d, want deferred named result 42", got)
	}
}

func TestMIRExplicitPanicRecoveryPlanUsesIR(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/unwind.go", "RecoverExplicitPanic")
	var helper *FunctionIR
	for _, function := range module.Functions {
		if function.Name == "recoverExplicitPanic" {
			helper = function
			break
		}
	}
	if helper == nil {
		t.Fatal("existing unwind fixture has no recoverExplicitPanic helper in ModuleIR")
	}
	panicInst, recoverInst, defers, hasResult, ok := bpf.PlanExplicitPanicRecoveryDetailsIR(helper, helper.Blocks)
	if !ok {
		t.Fatal("MIR planner rejected the existing bounded explicit-recovery fixture")
	}
	if panicInst == nil || recoverInst == nil || len(defers) != 1 || !hasResult {
		t.Fatalf("MIR recovery plan is incomplete: panic=%v recover=%v defers=%d result=%v", panicInst, recoverInst, len(defers), hasResult)
	}
}

func TestMIRRepeatedDeferPlanUsesValueIDs(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/unwind.go", "DeferInLoop")
	function := module.Entry
	if function == nil || function.Source == nil {
		t.Fatal("compiled module has no source-backed entry FunctionIR")
	}
	plans := bpf.PlanRepeatedDeferArgsIR(function, function.Source.TypesInfo, function.Blocks, function.Source.TypesSizes, function.PkgPath)
	if len(plans) != 1 {
		t.Fatalf("MIR repeated-defer plans = %d, want 1", len(plans))
	}
	for _, plan := range plans {
		if plan.MaxCalls <= 0 || len(plan.Arguments) != 1 {
			t.Fatalf("MIR repeated-defer plan has maxCalls=%d and %d arguments, want a bounded call with one dynamic argument", plan.MaxCalls, len(plan.Arguments))
		}
		if plan.Arguments[0] == NoValue || function.Value(plan.Arguments[0]) == nil {
			t.Fatalf("MIR repeated-defer argument ID %d is not defined in the entry function", plan.Arguments[0])
		}
	}
}

func TestMIRClosedChannelRecoveryPlanUsesIR(t *testing.T) {
	module := buildIRFixtureFrom(t, "testdata/channels.go", "ChannelSendClosedRecovered")
	var helper *FunctionIR
	for _, function := range module.Functions {
		if function.Name == "recoverClosedLocalChannelSend" {
			helper = function
			break
		}
	}
	if helper == nil {
		t.Fatal("existing channel fixture has no recovery helper in ModuleIR")
	}
	var send *InstructionIR
	for _, block := range helper.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpSend {
				send = instruction
			}
		}
	}
	sendInst, recoverInst, defers, ok := bpf.PlanClosedChannelSendRecoveryDetailsIR(helper, helper.Blocks, send)
	if !ok || sendInst != send || recoverInst == nil || len(defers) != 1 {
		t.Fatalf("MIR closed-channel recovery plan = (%v, %v, %d, %t), want the send, one defer, and recover", sendInst, recoverInst, len(defers), ok)
	}
}

func TestRecoverExplicitPanicThreeDefersPreserveLIFO(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "RecoverExplicitPanicThreeDefers", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(RecoverExplicitPanicThreeDefers) error = %v", err)
	}
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("CompileFile(RecoverExplicitPanicThreeDefers) = %#v, want a nonempty XDP program", program)
	}
	if got := recoverExplicitPanicThreeDefersHostReference(); got != 321 {
		t.Fatalf("native Go reference = %d, want 321 from LIFO deferred effects", got)
	}
}

func TestRecoverExplicitPanicConditionalBranchesMatchGo(t *testing.T) {
	object, err := testCompileFile("testdata/unwind.go", "RecoverExplicitPanicConditional", ebpf.XDP)
	if err != nil {
		t.Fatalf("CompileFile(RecoverExplicitPanicConditional) error = %v", err)
	}
	if object == nil || len(object.Instructions) == 0 {
		t.Fatalf("CompileFile(RecoverExplicitPanicConditional) = %#v, want a nonempty XDP program", object)
	}
	for _, test := range []struct {
		panicNow bool
		want     uint32
	}{{panicNow: false, want: 31}, {panicNow: true, want: 30}} {
		if got := recoverConditionalPanicHostReference(test.panicNow); got != test.want {
			t.Errorf("native Go reference with panicNow=%t = %d, want %d", test.panicNow, got, test.want)
		}
	}
	elf, err := testCompileObject("testdata/unwind.go", "RecoverExplicitPanicConditional", ebpf.XDP, &Options{License: "GPL", EnableBTF: true})
	if err != nil {
		t.Fatalf("CompileObject(RecoverExplicitPanicConditional) error = %v", err)
	}
	collection, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(elf))
	if err != nil {
		t.Fatalf("parse conditional-recovery BTF/ELF: %v", err)
	}
	if len(collection.Programs) != 1 || collection.Programs["RecoverExplicitPanicConditional"] == nil {
		t.Fatalf("ELF programs = %v, want only RecoverExplicitPanicConditional", collection.Programs)
	}
}

func TestRecoverConditionalDeferMustCoverEveryPanicPath(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "RecoverConditionalDeferWithoutCoverageRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want a rejection and no program", program, err)
	}
	for _, want := range []string{"unwind.go:", "panic requires Go panic and recovery semantics"} {
		if !strings.Contains(err.Error(), want) {
			t.Errorf("CompileFile() error = %q, want it to contain %q", err, want)
		}
	}
}

func TestRecoverExplicitPanicFourDefersRemainRejected(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "RecoverExplicitPanicFourDefersRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "unwind.go:") ||
		!strings.Contains(err.Error(), "panic requires Go panic and recovery semantics") {
		t.Fatalf("CompileFile() error = %q, want source-located rejection beyond the three-defer bound", err)
	}
}

func TestRecoverExplicitPanicPayloadUseRemainsRejected(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "RecoverExplicitPanicPayloadObservedRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "unwind.go:") ||
		!strings.Contains(err.Error(), "panic requires Go panic and recovery semantics") {
		t.Fatalf("CompileFile() error = %q, want source-located rejection for payload-dependent recovery", err)
	}
}

func recoverOutsideDeferHostReference() uint32 {
	if recover() != nil {
		return uint32(testXDPDrop)
	}
	return 42
}

func recoverOutsideDeferCommaOkHostReference() uint32 {
	value, ok := recover().(uint32)
	if ok || value != 0 {
		return uint32(testXDPDrop)
	}
	return 42
}

func recoverExplicitPanicHostReference() (result uint32) {
	defer func() {
		result = 42
		_ = recover()
	}()
	panic("caught")
}

func recoverExplicitPanicThreeDefersHostReference() (result uint32) {
	defer func() { result = result*10 + 1 }()
	defer func() { result = result*10 + 2 }()
	defer func() {
		result = result*10 + 3
		_ = recover()
	}()
	panic("three defers")
}

func recoverConditionalPanicHostReference(panicNow bool) (result uint32) {
	defer func() {
		result += 10
		_ = recover()
	}()
	result = 20
	if panicNow {
		panic("conditional panic")
	}
	result++
	return
}

func TestRecoverInsideDeferredFunctionRemainsRejected(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "RecoverInsideDeferredFunctionRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "unwind.go:") || !strings.Contains(err.Error(), "recover requires Go panic and recovery semantics") {
		t.Fatalf("CompileFile() error = %q, want source-located recovery diagnostic", err)
	}
}

func TestRecoverOutsideDeferSingleResultAssertionRemainsRejected(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "RecoverOutsideDeferSingleResultAssertionRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	if !strings.Contains(err.Error(), "unwind.go:") ||
		!strings.Contains(err.Error(), "single-result type assertion on recover outside a deferred function always panics") {
		t.Fatalf("CompileFile() error = %q, want source-located assertion panic diagnostic", err)
	}
}

func TestExplicitPanicInReachableHelperRemainsRejected(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "ExplicitPanicInHelperRejected", ebpf.XDP)
	if err == nil || program != nil {
		t.Fatalf("CompileFile() = (%v, %v), want rejection and no program", program, err)
	}
	for _, want := range []string{
		"unwind.go:",
		"panic requires Go panic and recovery semantics",
		"call chain",
		"ExplicitPanicInHelperRejected",
	} {
		if !strings.Contains(err.Error(), want) {
			t.Fatalf("CompileFile() error = %q, want it to contain %q", err, want)
		}
	}
}

func TestSemanticValidationAcceptsDirectDefer(t *testing.T) {
	spec, err := testCompileFile("testdata/semantic.go", "ReachableDefer", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileFile() error = %v", err)
	}
	if spec == nil || len(spec.Instructions) == 0 {
		t.Fatalf("CompileFile() = %#v, want nonempty program", spec)
	}
}

func TestCompileDeferMutatesNamedResultThroughClosures(t *testing.T) {
	path, err := filepath.Abs("testdata/unwind.go")
	if err != nil {
		t.Fatal(err)
	}
	compiled, err := compileSource(path, "DeferNamedResultClosures", ebpf.XDP, true)
	if err != nil {
		t.Fatalf("compile named-result deferred closures: %v", err)
	}
	program := compiled.program
	if program == nil || len(program.Instructions) == 0 {
		t.Fatalf("program = %#v, want a nonempty XDP entry", program)
	}
	var closureABI CallLayout
	foundClosure := false
	for _, function := range compiled.moduleIR.Functions {
		if function.Name != "deferredNamedResult$1" {
			continue
		}
		if functionPlan, ok := compiled.resourcePlan.FunctionPlans[function]; ok && functionPlan.HasABI {
			closureABI, foundClosure = functionPlan.ABI, true
		}
		break
	}
	if !foundClosure {
		t.Fatal("resource plan omitted the first deferred closure")
	}
	if closureABI.Kind != FrameABI || len(closureABI.Arguments.Fields) != 7 {
		t.Fatalf("deferred closure ABI = kind %v with %d fields, want FrameABI with seven captures", closureABI.Kind, len(closureABI.Arguments.Fields))
	}
	for index, field := range closureABI.Arguments.Fields {
		if _, ok := types.Unalias(field.SourceType).Underlying().(*types.Pointer); !ok {
			t.Errorf("deferred closure capture %d has source type %s, want a typed pointer", index, field.SourceType)
		}
	}
}

func TestCompileDeferRejectsOpaqueContextCapture(t *testing.T) {
	program, err := testCompileFile("testdata/unwind.go", "DeferOpaqueContextCaptureRejected", ebpf.XDP)
	if err == nil || program != nil || !strings.Contains(err.Error(), "closure") || !strings.Contains(err.Error(), "unwind.go:") {
		t.Fatalf("CompileFile() = (%v, %v), want source-located rejection of an opaque context capture", program, err)
	}
}

func TestSemanticValidationAllowsRecoverOutsidePanic(t *testing.T) {
	spec, err := testCompileFile("testdata/semantic.go", "ReachableRecover", ebpf.TracePoint)
	if err != nil {
		t.Fatalf("CompileFile(ReachableRecover) error = %v", err)
	}
	if spec == nil {
		t.Fatal("CompileFile(ReachableRecover) returned a nil program")
	}
	if len(spec.Instructions) == 0 {
		t.Fatalf("CompileFile(ReachableRecover) program = %#v, want nonempty instructions because recover outside a panic returns nil", spec)
	}
}

func TestKernel_Unwind_RecoverClosedChannelSend(t *testing.T) {
	subject(t, subjectDefer)
	t.Parallel()
	requireKernelTests(t)
	program, err := kernelTestXDPProgram(t, "internal/testdata/channels.go", "ChannelSendClosedRecovered")
	if permissionUnavailable(err) {
		t.Fatalf("kernel XDP program loading is unavailable in the enabled integration job: %v", err)
	}
	if err != nil {
		t.Fatalf("prepare ChannelSendClosedRecovered: %v", err)
	}
	want := nativeRecoveredClosedChannelSend()
	got, err := kernelProgramResult(t, program, xdpPacketWords(0))
	if err != nil {
		t.Fatalf("run ChannelSendClosedRecovered: %v", err)
	}
	if got != want {
		t.Fatalf("packet result = %d, want %d from native Go send-to-closed panic recovery", got, want)
	}
}

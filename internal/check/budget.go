// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Implementation restrictions
//
// Resource planning combines call depth, stack reservations, map storage, channel
// scratch, locks, and asynchronous callbacks before code generation. Plans record both
// limits and measured use so lowering does not independently infer a second resource
// budget. Every compiled program must satisfy the compiler limits listed below before
// object emission; a specific Linux kernel verifier may enforce tighter runtime or
// complexity limits.
package check

import (
	"fmt"
	"go/token"
	"math"
	"sort"

	"github.com/cilium/ebpf"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
	"ruraq.dev/internal/mir"
)

const (
	// MaxStackBytes is the Linux BPF stack limit per function frame.
	MaxStackBytes = isa.MaxStackBytes
	// MaxProgramInstructions is the maximum emitted instruction budget.
	MaxProgramInstructions = 100_000
	// MaxCallDepth is the maximum subprogram call depth accepted by the compiler.
	MaxCallDepth = 8
	// MaxFunctions is the maximum number of functions in one compiled call graph.
	MaxFunctions = 256
)

// ReentrancyClass classifies whether a compiled program's scratch storage is
// isolated per invocation or shared across concurrent invocations.
type ReentrancyClass uint8

const (
	ReentrancyPerInvocation ReentrancyClass = iota
	ReentrancySharedState
)

// FunctionBudget is the target-facing resource contract for one source
// function. Static reservations are known before lowering; measured fields are
// filled from emitted code and checked against the same limits.
type FunctionBudget struct {
	StackLimit               int
	InstructionLimit         int
	CallDepthLimit           int
	CallDepth                int
	ReservedGeneralRegisters int
	CommittedStackBytes      int
	RepeatedDeferBytes       int
	MeasuredStackBytes       int
	MeasuredInstructionCount int
	Measured                 bool
}

// Validate checks that the function's static reservations, call depth, and
// measured codegen usage satisfy its planned resource limits.
func (b FunctionBudget) Validate(name string) error {
	if name == "" {
		name = "<anonymous>"
	}
	if b.StackLimit < 0 {
		return diag.Errorf("ruraq: %s has negative stack limit %d", name, b.StackLimit)
	}
	if b.InstructionLimit < 0 {
		return diag.Errorf("ruraq: %s has negative instruction limit %d", name, b.InstructionLimit)
	}
	if b.CallDepthLimit < 0 {
		return diag.Errorf("ruraq: %s has negative call depth limit %d", name, b.CallDepthLimit)
	}
	if b.CallDepth < 0 {
		return diag.Errorf("ruraq: %s has negative call depth %d", name, b.CallDepth)
	}
	if b.CommittedStackBytes < 0 {
		return diag.Errorf("ruraq: %s has negative committed stack use %d", name, b.CommittedStackBytes)
	}
	if b.MeasuredStackBytes < 0 {
		return diag.Errorf("ruraq: %s has negative measured stack use %d", name, b.MeasuredStackBytes)
	}
	if b.MeasuredInstructionCount < 0 {
		return diag.Errorf("ruraq: %s has negative measured instruction count %d", name, b.MeasuredInstructionCount)
	}

	callDepthLimit := b.CallDepthLimit
	if callDepthLimit == 0 {
		callDepthLimit = MaxCallDepth
	}
	if b.CallDepth > callDepthLimit {
		return diag.Errorf("ruraq: %s call depth %d exceeds planned limit %d", name, b.CallDepth, callDepthLimit)
	}

	if b.StackLimit > 0 {
		if b.CommittedStackBytes > b.StackLimit {
			return diag.Errorf("ruraq: %s committed stack use %d exceeds planned limit %d", name, b.CommittedStackBytes, b.StackLimit)
		}
		if b.MeasuredStackBytes > b.StackLimit {
			return diag.Errorf("ruraq: %s measured stack use %d exceeds planned limit %d", name, b.MeasuredStackBytes, b.StackLimit)
		}
	}
	if b.Measured && b.MeasuredStackBytes < b.CommittedStackBytes {
		return diag.Errorf("ruraq: %s measured stack use %d is below committed reservation %d", name, b.MeasuredStackBytes, b.CommittedStackBytes)
	}

	if b.InstructionLimit > 0 && b.MeasuredInstructionCount > b.InstructionLimit {
		return diag.Errorf("ruraq: %s measured instruction use %d exceeds planned limit %d", name, b.MeasuredInstructionCount, b.InstructionLimit)
	}

	return nil
}

// CallSiteIRPlan is the lowering contract for one statically resolved call.
// Its identities and operands are local to the caller's mir.Func.
type CallSiteIRPlan struct {
	Site              *mir.Inst
	Callee            *mir.Func
	Arguments         []mir.ValueID
	Captures          []mir.ValueID
	Layout            mir.CallLayout
	FunctionParameter *mir.Value
}

// CallSitePlan is the resource planner's IR call-edge contract for backend
// lowering.
type CallSitePlan struct {
	Kind   mir.CallKind
	Layout mir.CallLayout

	IR                  CallSiteIRPlan
	CallSiteIR          *mir.Inst
	CalleeIR            *mir.Func
	ArgumentsIR         []mir.ValueID
	CapturesIR          []mir.ValueID
	FunctionParameterIR *mir.Value
}

// FunctionPlan binds one function's verified IR, effects, lifetime facts,
// calling convention, and resource budget so lowering cannot infer a second
// ABI or budget independently.
type FunctionPlan struct {
	Function             *mir.Func
	Entry                bool
	Effects              mir.EffectSummary
	Escapes              mir.EscapeSummary
	Proofs               []mir.ProofWitness
	ABI                  mir.CallLayout
	HasABI               bool
	CallSites            []CallSitePlan
	FunctionParameters   map[*mir.Value]mir.FunctionParameterPlan
	Ownership            any
	Arena                any
	Budget               FunctionBudget
	RequiredCapabilities []isa.Requirement
}

// SelectResourcePlan records the planned stack and channel requirements for
// one buffered select statement.
type SelectResourcePlan struct {
	Function           *mir.Func
	CommunicationCases int
	DistinctChannels   int
	MinimumStackBytes  int
}

// LocalChannelInput summarizes one invocation-local channel for resource planning.
type LocalChannelInput struct {
	Function    *mir.Func
	Bytes       uint64
	Dynamic     bool
	Minimum     int
	Capacity    int
	MakePos     token.Pos
	MissingFunc bool
}

// ChannelRangeInput summarizes one closed-channel range receive for resource planning.
type ChannelRangeInput struct {
	Function    *mir.Func
	Position    token.Pos
	Capacity    int
	MissingFunc bool
}

// ChannelSelectInput summarizes one buffered select statement for resource planning.
type ChannelSelectInput struct {
	Instruction        *mir.Inst
	Function           *mir.Func
	CommunicationCases int
	DistinctChannels   int
	MinimumStackBytes  int
}

// OwnershipFunctionInput carries opaque per-function ownership/arena metadata
// and its associated proofs into resource planning.
type OwnershipFunctionInput struct {
	Plan            any
	Proofs          []mir.ProofWitness
	AllocationCount int
}

// ResourcePlanInput supplies subsystem-specific resource commitments collected
// before module resource planning.
type ResourcePlanInput struct {
	GoMapStackBytes       map[*mir.Func]uint64
	HasNilGoMapOwner      bool
	OwnershipByFunc       map[*mir.Func]OwnershipFunctionInput
	HasOwnership          bool
	ArenaByFunc           map[*mir.Func]OwnershipFunctionInput
	HasArena              bool
	AsyncWorkItemSlots    int
	AsyncMaxCapture       int
	AsyncHasSites         bool
	AsyncFailureFuncs     map[*mir.Func]bool
	LocalChannels         []LocalChannelInput
	ChannelRanges         []ChannelRangeInput
	HasGlobalChannels     bool
	ChannelSelects        []ChannelSelectInput
	ChannelSelectError    error
}

// ResourcePlan holds the limits and statically known resource commitments for
// one compilation. Lowering reports its measured frame and instruction usage
// back to this plan before an object is emitted.
type ResourcePlan struct {
	ProgramType         ebpf.ProgramType
	StackLimit          int
	InstructionLimit    int
	FunctionLimit       int
	CallDepthLimit      int
	MaxCallDepth        int
	StackPeak           int
	InstructionEstimate int
	MapPayloadBytes     uint64
	MapEntries          uint64
	LocalMapBytes       uint64
	LocalChannelBytes   uint64
	ObjectRefs          int
	ScratchSlots        int
	LockIntervals       int
	Reentrancy          ReentrancyClass
	AsyncWorkItemSlots  int
	AsyncMaxCapture     int
	Selects             map[*mir.Inst]SelectResourcePlan
	FunctionPlans       map[*mir.Func]FunctionPlan
	Proofs              []mir.ProofWitness
}

// PlanModuleResources resolves source-level resource obligations before code
// generation. Dynamic stack placement remains measured by the backend and is
// checked against this same plan before artifact emission.
func PlanModuleResources(module *mir.Module, programType ebpf.ProgramType, input ResourcePlanInput, maps map[string]*ebpf.MapSpec) (*ResourcePlan, error) {
	if module == nil || module.Entry == nil {
		return nil, diag.Errorf("ruraq: resource planning requires a verified module IR")
	}
	plan := &ResourcePlan{
		ProgramType:      programType,
		StackLimit:       MaxStackBytes,
		InstructionLimit: MaxProgramInstructions,
		FunctionLimit:    MaxFunctions,
		CallDepthLimit:   MaxCallDepth,
		Reentrancy:       ReentrancyPerInvocation,
		Selects:          make(map[*mir.Inst]SelectResourcePlan),
		FunctionPlans:    make(map[*mir.Func]FunctionPlan, len(module.Functions)),
		Proofs:           append([]mir.ProofWitness(nil), module.Proofs...),
	}
	if len(module.Functions) > plan.FunctionLimit {
		return nil, diag.Errorf("ruraq: resource plan has %d functions; target limit is %d", len(module.Functions), plan.FunctionLimit)
	}
	if input.HasNilGoMapOwner {
		return nil, diag.Errorf("ruraq: native Go map table owner is outside the module resource plan")
	}
	localMapBytesByFunction := make(map[*mir.Func]uint64)
	for function, size := range input.GoMapStackBytes {
		if function == nil {
			return nil, diag.Errorf("ruraq: native Go map table owner is outside the module resource plan")
		}
		if size > uint64(plan.StackLimit) {
			return nil, diag.Errorf("ruraq: native Go map tables in %s require %d stack bytes; target limit is %d", function.QualifiedName(), size, plan.StackLimit)
		}
		if size > math.MaxUint64-localMapBytesByFunction[function] {
			return nil, diag.Errorf("ruraq: native Go map table reservations overflow in %s", function.QualifiedName())
		}
		if size > math.MaxUint64-plan.LocalMapBytes {
			return nil, diag.Errorf("ruraq: total native Go map table reservations overflow")
		}
		localMapBytesByFunction[function] += size
		plan.LocalMapBytes += size
	}
	for function, bytes := range localMapBytesByFunction {
		if bytes > uint64(plan.StackLimit) {
			return nil, diag.Errorf("ruraq: native Go map tables in %s require %d stack bytes; target limit is %d", function.QualifiedName(), bytes, plan.StackLimit)
		}
	}
	depths, depth, err := moduleCallDepths(module)
	if err != nil {
		return nil, err
	}
	if depth > plan.CallDepthLimit {
		return nil, diag.Errorf("ruraq: resource plan call depth %d exceeds target limit %d", depth, plan.CallDepthLimit)
	}
	plan.MaxCallDepth = depth
	for _, function := range module.Functions {
		if function == nil {
			return nil, diag.Errorf("ruraq: resource plan contains a nil function")
		}
		functionPlan := FunctionPlan{
			Function:           function,
			Entry:              function == module.Entry,
			Effects:            CloneEffectSummary(function.Effects),
			FunctionParameters: make(map[*mir.Value]mir.FunctionParameterPlan),
			Budget: FunctionBudget{
				StackLimit:       plan.StackLimit,
				InstructionLimit: plan.InstructionLimit,
				CallDepthLimit:   plan.CallDepthLimit,
				CallDepth:        depths[function],
			},
		}
		if own, ok := input.OwnershipByFunc[function]; ok && own.Plan != nil {
			functionPlan.Ownership = own.Plan
			functionPlan.Proofs = append(functionPlan.Proofs, own.Proofs...)
		}
		if ar, ok := input.ArenaByFunc[function]; ok && ar.Plan != nil {
			functionPlan.Arena = ar.Plan
			functionPlan.Proofs = append(functionPlan.Proofs, ar.Proofs...)
		}
		for parameter, callback := range module.FunctionParameterIR {
			if parameter.Function == function {
				functionPlan.FunctionParameters[parameter] = callback
			}
		}
		escapes, ok := module.EscapeSummaries[function]
		if ok {
			functionPlan.Escapes = CloneEscapeSummary(escapes)
		}
		plan.FunctionPlans[function] = functionPlan
	}
	for function, bytes := range localMapBytesByFunction {
		functionPlan, ok := plan.FunctionPlans[function]
		if !ok {
			return nil, diag.Errorf("ruraq: native Go map table owner %s is outside the module resource plan", function.QualifiedName())
		}
		functionPlan.Budget.CommittedStackBytes = int(bytes)
		plan.FunctionPlans[function] = functionPlan
	}

	for name, spec := range maps {
		if spec == nil || spec.ValueSize == 0 || spec.MaxEntries == 0 {
			continue
		}
		payload := uint64(spec.ValueSize) * uint64(spec.MaxEntries)
		if payload > math.MaxUint64-plan.MapPayloadBytes {
			return nil, diag.Errorf("ruraq: resource plan map payload overflows for %q", name)
		}
		plan.MapPayloadBytes += payload
		entries := uint64(spec.MaxEntries)
		if entries > math.MaxUint64-plan.MapEntries {
			return nil, diag.Errorf("ruraq: resource plan map entry count overflows for %q", name)
		}
		plan.MapEntries += entries
	}
	if len(maps) != 0 {
		plan.Reentrancy = ReentrancySharedState
	}
	plan.AsyncWorkItemSlots = input.AsyncWorkItemSlots
	plan.AsyncMaxCapture = input.AsyncMaxCapture
	if input.AsyncHasSites {
		plan.Reentrancy = ReentrancySharedState
	}

	localChannelBytesByFunction := make(map[*mir.Func]uint64)
	for _, local := range input.LocalChannels {
		if local.MissingFunc || local.Function == nil {
			return nil, diag.Errorf("ruraq: resource plan found a local channel without a function owner")
		}
		function := local.Function
		if _, ok := plan.FunctionPlans[function]; !ok {
			return nil, diag.Errorf("ruraq: local channel owner %s is outside the module resource plan", function.QualifiedName())
		}
		if local.Bytes > math.MaxUint64-localChannelBytesByFunction[function] {
			return nil, diag.Errorf("ruraq: local channel backing size overflows in %s", function.QualifiedName())
		}
		localChannelBytesByFunction[function] += local.Bytes
		plan.LocalChannelBytes += local.Bytes
		if local.Dynamic {
			plan.Proofs = append(plan.Proofs, mir.ProofWitness{
				Rule: mir.ProofBoundedResource, Function: function.QualifiedName(),
				Position: local.MakePos, Subject: "invocation-local channel capacity",
				Reason: fmt.Sprintf("flow analysis proves make capacity is within %d..%d; stack backing reserves the maximum of %d elements", local.Minimum, local.Capacity, local.Capacity),
				Target: "invocation stack",
			})
		}
	}
	rangedFunctions := make(map[*mir.Func]bool)
	for _, receive := range input.ChannelRanges {
		if receive.MissingFunc || receive.Function == nil {
			return nil, diag.Errorf("ruraq: resource plan found a channel range without a local channel identity")
		}
		function := receive.Function
		functionPlan, ok := plan.FunctionPlans[function]
		if !ok {
			return nil, diag.Errorf("ruraq: channel range owner %s is outside the module resource plan", function.QualifiedName())
		}
		if !rangedFunctions[function] {
			functionPlan.Budget.ReservedGeneralRegisters++
			rangedFunctions[function] = true
		}
		plan.FunctionPlans[function] = functionPlan
		plan.Proofs = append(plan.Proofs, mir.ProofWitness{
			Rule: mir.ProofBoundedResource, Function: function.QualifiedName(),
			Position: receive.Position, Subject: "closed local channel range iteration count",
			Reason: fmt.Sprintf("the closed queue can yield at most %d values; a reserved verifier-visible induction register bounds the terminal receive", receive.Capacity),
			Target: "reserved callee-saved register",
		})
	}
	for function, bytes := range localChannelBytesByFunction {
		functionPlan, ok := plan.FunctionPlans[function]
		if !ok {
			return nil, diag.Errorf("ruraq: local channel owner %s is outside the module resource plan", function.QualifiedName())
		}
		if bytes > uint64(plan.StackLimit) || uint64(functionPlan.Budget.CommittedStackBytes)+bytes > uint64(plan.StackLimit) {
			required := uint64(functionPlan.Budget.CommittedStackBytes) + bytes
			return nil, diag.Errorf("ruraq: local map and buffered-channel storage in %s require %d stack bytes; target limit is %d", function.QualifiedName(), required, plan.StackLimit)
		}
		functionPlan.Budget.CommittedStackBytes += int(bytes)
		plan.FunctionPlans[function] = functionPlan
	}
	if input.HasGlobalChannels {
		plan.Reentrancy = ReentrancySharedState
		plan.LockIntervals = 1
	}
	if input.ChannelSelectError != nil {
		return nil, input.ChannelSelectError
	}
	for _, sel := range input.ChannelSelects {
		if sel.Instruction == nil || sel.Function == nil {
			return nil, diag.Errorf("ruraq: resource plan cannot locate channel select in module IR")
		}
		plan.Selects[sel.Instruction] = SelectResourcePlan{
			Function:           sel.Function,
			CommunicationCases: sel.CommunicationCases,
			DistinctChannels:   sel.DistinctChannels,
			MinimumStackBytes:  sel.MinimumStackBytes,
		}
		plan.ScratchSlots = max(plan.ScratchSlots, (sel.MinimumStackBytes+7)/8)
		plan.LockIntervals = max(plan.LockIntervals, sel.DistinctChannels)
		plan.Proofs = append(plan.Proofs, mir.ProofWitness{
			Rule:     mir.ProofBoundedResource,
			Function: sel.Function.QualifiedName(),
			Position: sel.Instruction.Position,
			Subject:  "buffered select scratch",
			Reason:   fmt.Sprintf("%d cases across %d channel maps require at least %d stack bytes", sel.CommunicationCases, sel.DistinctChannels, sel.MinimumStackBytes),
		})
	}

	plan.ObjectRefs = countOwnedRegionReferences(module, input)
	for _, function := range module.Functions {
		if summary, ok := module.EscapeSummaries[function]; ok {
			for _, fact := range EscapeFactsSorted(summary) {
				origin := "<unknown>"
				if fact.Origin != nil {
					origin = fact.Origin.String()
				}
				plan.Proofs = append(plan.Proofs, mir.ProofWitness{
					Rule: mir.ProofEscapeAnalysis, Function: function.QualifiedName(), Position: fact.Position,
					Subject: fmt.Sprintf("%s rooted at %s crosses a lifetime boundary", origin, mir.MemoryRegionOwnerName(fact.Region)),
					Reason:  fact.Reason, Origin: fact.Origin, Target: "Go object lifetime",
				})
			}
		}
		if function == module.Entry {
			continue
		}
		if function.Source == nil || function.Source.TypesSizes == nil {
			return nil, diag.Errorf("ruraq: resource plan has no target type sizes for %s", function.QualifiedName())
		}
		asyncFailure := input.AsyncFailureFuncs[function]
		functionPlan := plan.FunctionPlans[function]
		layout, err := mir.PlanSubprogramABI(function, function.Source.TypesSizes, asyncFailure, functionPlan.FunctionParameters, module.InterfaceParamIR)
		if err != nil {
			wrapped := diag.Wrap(fmt.Sprintf("ruraq: resource plan ABI for %s", function.QualifiedName()), err)
			if function.Source.Fset != nil && function.Pos != token.NoPos {
				return nil, wrapSourceError(function.Source.Fset, function.Pos, wrapped)
			}
			return nil, wrapped
		}
		functionPlan.ABI = layout
		functionPlan.HasABI = true
		kind := "register"
		reason := "arguments and results fit the BPF subprogram register convention"
		if layout.Kind == mir.FrameABI {
			kind = "typed frame"
			reason = fmt.Sprintf("%d typed argument fields and %d result fields use compiler-owned frames", len(layout.Arguments.Fields), len(layout.Results.Fields))
		}
		proof := mir.ProofWitness{
			Rule:     mir.ProofSubprogramABI,
			Function: function.QualifiedName(),
			Position: function.Pos,
			Subject:  kind,
			Reason:   reason,
		}
		plan.Proofs = append(plan.Proofs, proof)
		functionPlan.Proofs = append(functionPlan.Proofs, proof)
		plan.FunctionPlans[function] = functionPlan
	}
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Caller == nil || edge.Kind == mir.CallAsynchronous || edge.Callee == nil {
			continue
		}
		if edge.CallSite == nil {
			return nil, diag.Errorf("ruraq: resource plan found a call edge without an IR call site in %s", edge.Caller.QualifiedName())
		}
		callerPlan, callerOK := plan.FunctionPlans[edge.Caller]
		calleePlan, calleeOK := plan.FunctionPlans[edge.Callee]
		if !callerOK || !calleeOK || !calleePlan.HasABI {
			return nil, diag.Errorf("ruraq: resource plan cannot resolve ABI for call from %s to %s", edge.Caller.QualifiedName(), edge.Callee.QualifiedName())
		}
		callerPlan.CallSites = append(callerPlan.CallSites, CallSitePlan{
			Kind:   edge.Kind,
			Layout: calleePlan.ABI,
			IR: CallSiteIRPlan{
				Site: edge.CallSite, Callee: edge.Callee,
				Arguments: append([]mir.ValueID(nil), edge.Arguments...),
				Captures:  append([]mir.ValueID(nil), edge.Captures...),
				Layout:    calleePlan.ABI, FunctionParameter: edge.FunctionParameter,
			},
			CallSiteIR: edge.CallSite, CalleeIR: edge.Callee,
			ArgumentsIR:         append([]mir.ValueID(nil), edge.Arguments...),
			CapturesIR:          append([]mir.ValueID(nil), edge.Captures...),
			FunctionParameterIR: edge.FunctionParameter,
		})
		plan.FunctionPlans[edge.Caller] = callerPlan
	}
	for function, functionPlan := range plan.FunctionPlans {
		sort.SliceStable(functionPlan.CallSites, func(i, j int) bool {
			left, right := functionPlan.CallSites[i], functionPlan.CallSites[j]
			if left.CallSiteIR.Position != right.CallSiteIR.Position {
				return left.CallSiteIR.Position < right.CallSiteIR.Position
			}
			return left.CalleeIR.QualifiedName() < right.CalleeIR.QualifiedName()
		})
		plan.FunctionPlans[function] = functionPlan
	}
	for function, functionPlan := range plan.FunctionPlans {
		for _, proof := range plan.Proofs {
			if proof.Function == function.QualifiedName() && !containsProof(functionPlan.Proofs, proof) {
				functionPlan.Proofs = append(functionPlan.Proofs, proof)
			}
		}
		plan.FunctionPlans[function] = functionPlan
	}
	return plan, nil
}

// ContainsProof reports whether proofs already contains an entry matching candidate.
func ContainsProof(proofs []mir.ProofWitness, candidate mir.ProofWitness) bool {
	return containsProof(proofs, candidate)
}

func containsProof(proofs []mir.ProofWitness, candidate mir.ProofWitness) bool {
	for _, proof := range proofs {
		if proof.Rule == candidate.Rule && proof.Function == candidate.Function && proof.Position == candidate.Position && proof.Subject == candidate.Subject && proof.Reason == candidate.Reason {
			return true
		}
	}
	return false
}

// RecordFunctionAnalysis adds the range and dereference facts consumed by
// semantic validation to the same per-function contract used by lowering.
// It is called after interprocedural parameter facts have converged and
// before any BPF instructions are emitted.
func (plan *ResourcePlan) RecordFunctionAnalysis(function *mir.Func, deferBytes int, proofs []mir.ProofWitness) error {
	if plan == nil || function == nil {
		return diag.Errorf("ruraq: missing function plan or analysis while recording proofs")
	}
	functionPlan, ok := plan.FunctionPlans[function]
	if !ok || functionPlan.Function != function {
		return diag.Errorf("ruraq: %s is absent from the semantic resource plan", function.QualifiedName())
	}
	committed := functionPlan.Budget.CommittedStackBytes - functionPlan.Budget.RepeatedDeferBytes + deferBytes
	if committed > functionPlan.Budget.StackLimit {
		return diag.Errorf("ruraq: %s repeated defer records require %d stack bytes; target limit is %d", function.QualifiedName(), committed, functionPlan.Budget.StackLimit)
	}
	functionPlan.Budget.CommittedStackBytes = committed
	functionPlan.Budget.RepeatedDeferBytes = deferBytes
	for _, proof := range proofs {
		if containsProof(functionPlan.Proofs, proof) {
			continue
		}
		functionPlan.Proofs = append(functionPlan.Proofs, proof)
		plan.Proofs = append(plan.Proofs, proof)
	}
	plan.FunctionPlans[function] = functionPlan
	return nil
}

func moduleCallDepths(module *mir.Module) (map[*mir.Func]int, int, error) {
	state := make(map[*mir.Func]uint8, len(module.Functions))
	depths := make(map[*mir.Func]int, len(module.Functions))
	var visit func(*mir.Func) (int, error)
	visit = func(function *mir.Func) (int, error) {
		if state[function] == 1 {
			return 0, diag.Errorf("ruraq: resource plan found recursive call cycle at %s", function.QualifiedName())
		}
		if state[function] == 2 {
			return depths[function], nil
		}
		state[function] = 1
		depth := 1
		for _, edge := range function.Calls {
			if edge.Kind == mir.CallAsynchronous || edge.Callee == nil {
				continue
			}
			childDepth, err := visit(edge.Callee)
			if err != nil {
				return 0, err
			}
			depth = max(depth, childDepth+1)
		}
		state[function] = 2
		depths[function] = depth
		return depth, nil
	}
	maximum := 0
	for _, function := range module.Functions {
		depth, err := visit(function)
		if err != nil {
			return nil, 0, err
		}
		maximum = max(maximum, depth)
	}
	return depths, maximum, nil
}

// RecordFunctionUsage records measured stack and instruction usage for function
// and validates it against the pre-codegen budget.
func (plan *ResourcePlan) RecordFunctionUsage(function *mir.Func, stackBytes, instructionSlots int) error {
	if plan == nil || function == nil {
		return diag.Errorf("ruraq: missing resource plan or function during code generation")
	}
	if stackBytes < 0 || stackBytes > plan.StackLimit {
		return diag.Errorf("ruraq: %s uses %d stack bytes; resource plan limit is %d", function.QualifiedName(), stackBytes, plan.StackLimit)
	}
	if instructionSlots < 0 || instructionSlots > plan.InstructionLimit {
		return diag.Errorf("ruraq: %s uses %d instruction slots; resource plan limit is %d", function.QualifiedName(), instructionSlots, plan.InstructionLimit)
	}
	functionPlan, ok := plan.FunctionPlans[function]
	if !ok {
		return diag.Errorf("ruraq: %s is absent from the resource plan", function.QualifiedName())
	}
	if functionPlan.Budget.Measured {
		return diag.Errorf("ruraq: resource usage for %s was recorded more than once", function.QualifiedName())
	}
	if stackBytes < functionPlan.Budget.CommittedStackBytes {
		return diag.Errorf("ruraq: %s emitted frame uses %d stack bytes but its resource plan reserves %d", function.QualifiedName(), stackBytes, functionPlan.Budget.CommittedStackBytes)
	}
	functionPlan.Budget.MeasuredStackBytes = stackBytes
	functionPlan.Budget.MeasuredInstructionCount = instructionSlots
	functionPlan.Budget.Measured = true
	plan.FunctionPlans[function] = functionPlan
	plan.StackPeak = max(plan.StackPeak, stackBytes)
	plan.InstructionEstimate += instructionSlots
	return nil
}

// VerifyEmitted verifies that all planned functions have recorded usage within
// their planned stack and instruction budgets.
func (plan *ResourcePlan) VerifyEmitted(instructionCount int) error {
	if plan == nil {
		return diag.Errorf("ruraq: missing resource plan after code generation")
	}
	if instructionCount < 0 || instructionCount > plan.InstructionLimit {
		return diag.Errorf("ruraq: generated program uses %d instructions; resource plan limit is %d", instructionCount, plan.InstructionLimit)
	}
	plan.InstructionEstimate = instructionCount
	for function, functionPlan := range plan.FunctionPlans {
		if !functionPlan.Budget.Measured {
			return diag.Errorf("ruraq: resource usage for %s was not recorded", function.QualifiedName())
		}
		if functionPlan.Budget.MeasuredStackBytes > functionPlan.Budget.StackLimit {
			return diag.Errorf("ruraq: %s measured stack use %d exceeds planned limit %d", function.QualifiedName(), functionPlan.Budget.MeasuredStackBytes, functionPlan.Budget.StackLimit)
		}
		if functionPlan.Budget.MeasuredInstructionCount > functionPlan.Budget.InstructionLimit {
			return diag.Errorf("ruraq: %s measured instruction use %d exceeds planned limit %d", function.QualifiedName(), functionPlan.Budget.MeasuredInstructionCount, functionPlan.Budget.InstructionLimit)
		}
	}
	return nil
}

func countOwnedRegionReferences(module *mir.Module, input ResourcePlanInput) int {
	if input.HasOwnership || input.HasArena {
		count := 0
		for _, own := range input.OwnershipByFunc {
			count += own.AllocationCount
		}
		for _, ar := range input.ArenaByFunc {
			count += ar.AllocationCount
		}
		return count
	}
	owners := make(map[mir.MemoryRegion]struct{})
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				for _, refs := range [][]mir.MemoryRef{instruction.Reads, instruction.Writes} {
					for _, ref := range refs {
						for _, region := range ref.Regions {
							if region.Kind == mir.RegionOwnedObject || region.Kind == mir.RegionArena {
								owners[region] = struct{}{}
							}
						}
					}
				}
			}
		}
	}
	return len(owners)
}

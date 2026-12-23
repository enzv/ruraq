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
package internal

import (
	"fmt"
	"go/token"
	"math"
	"sort"

	"github.com/cilium/ebpf"
)

const (
	// MaxCallDepth is the maximum subprogram call depth accepted by the compiler.
	MaxCallDepth = 8
	// MaxFunctions is the maximum number of functions in one compiled call graph.
	MaxFunctions = 256
	maxCallDepth = MaxCallDepth
	maxFunctions = MaxFunctions
)

type reentrancyClass uint8

const (
	reentrancyPerInvocation reentrancyClass = iota
	reentrancySharedState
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

// FunctionPlan binds one function's verified IR, effects, lifetime facts,
// calling convention, and resource budget so lowering cannot infer a second
// ABI or budget independently.
type FunctionPlan struct {
	Function             *FunctionIR
	Entry                bool
	Effects              EffectSummary
	Escapes              EscapeSummary
	Proofs               []ProofWitness
	ABI                  CallLayout
	HasABI               bool
	CallSites            []CallSitePlan
	FunctionParameters   map[*ValueIR]FunctionParameterPlanIR
	Ownership            *objectOwnershipFunctionPlan
	Arena                *arenaFunctionPlan
	Budget               FunctionBudget
	RequiredCapabilities []CapabilityRequirement
}

// resourcePlan holds the limits and statically known resource commitments for
// one compilation. Lowering reports its measured frame and instruction usage
// back to this plan before an object is emitted.
type resourcePlan struct {
	programType         ebpf.ProgramType
	channels            *channelCompilation
	stackLimit          int
	instructionLimit    int
	functionLimit       int
	callDepthLimit      int
	maxCallDepth        int
	stackPeak           int
	instructionEstimate int
	mapPayloadBytes     uint64
	mapEntries          uint64
	localMapBytes       uint64
	localChannelBytes   uint64
	objectRefs          int
	scratchSlots        int
	lockIntervals       int
	reentrancy          reentrancyClass
	asyncWorkItemSlots  int
	asyncMaxCapture     int
	selects             map[*InstructionIR]selectResourcePlan
	functionPlans       map[*FunctionIR]FunctionPlan
	proofs              []ProofWitness
}

type selectResourcePlan struct {
	function           *FunctionIR
	communicationCases int
	distinctChannels   int
	minimumStackBytes  int
}

// PlanModuleResources resolves source-level resource obligations before code
// generation. Dynamic stack placement remains measured by the backend and is
// checked against this same plan before artifact emission.
func PlanModuleResources(module *ModuleIR, programType ebpf.ProgramType, channels *channelCompilation, async *asyncCompilation, maps map[string]*ebpf.MapSpec, goMaps ...*goMapCompilation) (*resourcePlan, error) {
	if module == nil || module.Entry == nil {
		return nil, FormatError("ruraq: resource planning requires a verified module IR")
	}
	plan := &resourcePlan{
		programType:      programType,
		channels:         channels,
		stackLimit:       maxStackBytes,
		instructionLimit: maxProgramInstructions,
		functionLimit:    maxFunctions,
		callDepthLimit:   maxCallDepth,
		reentrancy:       reentrancyPerInvocation,
		selects:          make(map[*InstructionIR]selectResourcePlan),
		functionPlans:    make(map[*FunctionIR]FunctionPlan, len(module.Functions)),
		proofs:           append([]ProofWitness(nil), module.Proofs...),
	}
	if len(module.Functions) > plan.functionLimit {
		return nil, FormatError("ruraq: resource plan has %d functions; target limit is %d", len(module.Functions), plan.functionLimit)
	}
	localMapBytesByFunction := make(map[*FunctionIR]uint64)
	if len(goMaps) != 0 && goMaps[0] != nil {
		for function, size := range goMaps[0].stackBytesIR {
			if function == nil {
				return nil, FormatError("ruraq: native Go map table owner is outside the module resource plan")
			}
			if size > uint64(plan.stackLimit) {
				return nil, FormatError("ruraq: native Go map tables in %s require %d stack bytes; target limit is %d", qualifiedFunctionIR(function), size, plan.stackLimit)
			}
			if size > math.MaxUint64-localMapBytesByFunction[function] {
				return nil, FormatError("ruraq: native Go map table reservations overflow in %s", qualifiedFunctionIR(function))
			}
			if size > math.MaxUint64-plan.localMapBytes {
				return nil, FormatError("ruraq: total native Go map table reservations overflow")
			}
			localMapBytesByFunction[function] += size
			plan.localMapBytes += size
		}
	}
	for function, bytes := range localMapBytesByFunction {
		if bytes > uint64(plan.stackLimit) {
			return nil, FormatError("ruraq: native Go map tables in %s require %d stack bytes; target limit is %d", qualifiedFunctionIR(function), bytes, plan.stackLimit)
		}
	}
	depths, depth, err := moduleCallDepths(module)
	if err != nil {
		return nil, err
	}
	if depth > plan.callDepthLimit {
		return nil, FormatError("ruraq: resource plan call depth %d exceeds target limit %d", depth, plan.callDepthLimit)
	}
	plan.maxCallDepth = depth
	for _, function := range module.Functions {
		if function == nil {
			return nil, FormatError("ruraq: resource plan contains a nil function")
		}
		functionPlan := FunctionPlan{
			Function:           function,
			Entry:              function == module.Entry,
			Effects:            cloneEffectSummary(function.Effects),
			FunctionParameters: make(map[*ValueIR]FunctionParameterPlanIR),
			Budget: FunctionBudget{
				StackLimit:       plan.stackLimit,
				InstructionLimit: plan.instructionLimit,
				CallDepthLimit:   plan.callDepthLimit,
				CallDepth:        depths[function],
			},
		}
		if module.Ownership != nil {
			functionPlan.Ownership = module.Ownership.FunctionIRs[function]
			if functionPlan.Ownership != nil {
				functionPlan.Proofs = append(functionPlan.Proofs, functionPlan.Ownership.Proofs...)
			}
		}
		if module.Arena != nil {
			functionPlan.Arena = module.Arena.Functions[function]
			if functionPlan.Arena != nil {
				functionPlan.Proofs = append(functionPlan.Proofs, functionPlan.Arena.Proofs...)
			}
		}
		for parameter, callback := range module.FunctionParameterIR {
			if parameter.Function == function {
				functionPlan.FunctionParameters[parameter] = callback
			}
		}
		escapes, ok := module.EscapeSummaries[function]
		if ok {
			functionPlan.Escapes = cloneEscapeSummary(escapes)
		}
		plan.functionPlans[function] = functionPlan
	}
	for function, bytes := range localMapBytesByFunction {
		functionPlan, ok := plan.functionPlans[function]
		if !ok {
			return nil, FormatError("ruraq: native Go map table owner %s is outside the module resource plan", qualifiedFunctionIR(function))
		}
		functionPlan.Budget.CommittedStackBytes = int(bytes)
		plan.functionPlans[function] = functionPlan
	}

	for name, spec := range maps {
		if spec == nil || spec.ValueSize == 0 || spec.MaxEntries == 0 {
			continue
		}
		payload := uint64(spec.ValueSize) * uint64(spec.MaxEntries)
		if payload > math.MaxUint64-plan.mapPayloadBytes {
			return nil, FormatError("ruraq: resource plan map payload overflows for %q", name)
		}
		plan.mapPayloadBytes += payload
		entries := uint64(spec.MaxEntries)
		if entries > math.MaxUint64-plan.mapEntries {
			return nil, FormatError("ruraq: resource plan map entry count overflows for %q", name)
		}
		plan.mapEntries += entries
	}
	if len(maps) != 0 {
		plan.reentrancy = reentrancySharedState
	}
	if async != nil {
		plan.asyncWorkItemSlots = len(async.sites) * asyncWorkItemCount
		if len(async.sites) != 0 {
			plan.reentrancy = reentrancySharedState
		}
		for _, site := range async.sites {
			plan.asyncMaxCapture = max(plan.asyncMaxCapture, site.valueSize)
		}
	}
	if channels != nil {
		localChannelBytesByFunction := make(map[*FunctionIR]uint64)
		for _, local := range channels.byLocalIR {
			if local == nil || local.irFunction == nil {
				return nil, FormatError("ruraq: resource plan found a local channel without a function owner")
			}
			function := local.irFunction
			if _, ok := plan.functionPlans[function]; !ok {
				return nil, FormatError("ruraq: local channel owner %s is outside the module resource plan", qualifiedFunctionIR(function))
			}
			bytes := uint64(localChannelSlotsOffset) + uint64(local.capacity)*uint64(local.elementSize)
			if bytes > math.MaxUint64-localChannelBytesByFunction[function] {
				return nil, FormatError("ruraq: local channel backing size overflows in %s", qualifiedFunctionIR(function))
			}
			localChannelBytesByFunction[function] += bytes
			plan.localChannelBytes += bytes
			if local.dynamic {
				plan.proofs = append(plan.proofs, ProofWitness{
					Rule: ProofBoundedResource, Function: qualifiedFunctionIR(function),
					Position: local.irMake.Position, Subject: "invocation-local channel capacity",
					Reason: fmt.Sprintf("flow analysis proves make capacity is within %d..%d; stack backing reserves the maximum of %d elements", local.minimum, local.capacity, local.capacity),
					Target: "invocation stack",
				})
			}
		}
		rangedFunctions := make(map[*FunctionIR]bool)
		for receive, resolution := range channels.rangeReceivesIR {
			if receive == nil || resolution.local == nil || receive.Block == nil || receive.Block.Function == nil {
				return nil, FormatError("ruraq: resource plan found a channel range without a local channel identity")
			}
			function := receive.Block.Function
			functionPlan, ok := plan.functionPlans[function]
			if !ok {
				return nil, FormatError("ruraq: channel range owner %s is outside the module resource plan", qualifiedFunctionIR(function))
			}
			if !rangedFunctions[function] {
				functionPlan.Budget.ReservedGeneralRegisters++
				rangedFunctions[function] = true
			}
			plan.functionPlans[function] = functionPlan
			plan.proofs = append(plan.proofs, ProofWitness{
				Rule: ProofBoundedResource, Function: qualifiedFunctionIR(function),
				Position: receive.Position, Subject: "closed local channel range iteration count",
				Reason: fmt.Sprintf("the closed queue can yield at most %d values; a reserved verifier-visible induction register bounds the terminal receive", resolution.local.capacity),
				Target: "reserved callee-saved register",
			})
		}
		for function, bytes := range localChannelBytesByFunction {
			functionPlan, ok := plan.functionPlans[function]
			if !ok {
				return nil, FormatError("ruraq: local channel owner %s is outside the module resource plan", qualifiedFunctionIR(function))
			}
			if bytes > uint64(plan.stackLimit) || uint64(functionPlan.Budget.CommittedStackBytes)+bytes > uint64(plan.stackLimit) {
				required := uint64(functionPlan.Budget.CommittedStackBytes) + bytes
				return nil, FormatError("ruraq: local map and buffered-channel storage in %s require %d stack bytes; target limit is %d", qualifiedFunctionIR(function), required, plan.stackLimit)
			}
			functionPlan.Budget.CommittedStackBytes += int(bytes)
			plan.functionPlans[function] = functionPlan
		}
		if len(channels.byGlobal) != 0 {
			plan.reentrancy = reentrancySharedState
			plan.lockIntervals = 1
		}
		type plannedSelect struct {
			instruction *InstructionIR
			selection   channelSelect
		}
		selects := make([]plannedSelect, 0, len(channels.selectsIR))
		for instruction, selection := range channels.selectsIR {
			if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
				return nil, FormatError("ruraq: resource plan cannot locate channel select in module IR")
			}
			selects = append(selects, plannedSelect{instruction: instruction, selection: selection})
		}
		sort.Slice(selects, func(i, j int) bool { return selects[i].instruction.Position < selects[j].instruction.Position })
		for _, planned := range selects {
			instruction, selection := planned.instruction, planned.selection
			if !selectionHasBufferedChannel(selection) {
				continue
			}
			function := instruction.Block.Function
			if function == nil {
				return nil, FormatError("ruraq: channel select has no owning function in module IR")
			}
			minimum, distinctChannels, err := channelSelectStackRequirement(int(localChannelBytesByFunction[function]), selection)
			if err != nil {
				return nil, err
			}
			plan.selects[instruction] = selectResourcePlan{
				function:           function,
				communicationCases: len(selection.cases),
				distinctChannels:   distinctChannels,
				minimumStackBytes:  minimum,
			}
			plan.scratchSlots = max(plan.scratchSlots, (minimum+7)/8)
			plan.lockIntervals = max(plan.lockIntervals, distinctChannels)
			plan.proofs = append(plan.proofs, ProofWitness{
				Rule:     ProofBoundedResource,
				Function: qualifiedFunctionIR(function),
				Position: instruction.Position,
				Subject:  "buffered select scratch",
				Reason:   fmt.Sprintf("%d cases across %d channel maps require at least %d stack bytes", len(selection.cases), distinctChannels, minimum),
			})
		}
	}
	plan.objectRefs = countOwnedRegionReferences(module)
	for _, function := range module.Functions {
		if summary, ok := module.EscapeSummaries[function]; ok {
			for _, fact := range escapeFactsSorted(summary) {
				origin := "<unknown>"
				if fact.Origin != nil {
					origin = fact.Origin.String()
				}
				plan.proofs = append(plan.proofs, ProofWitness{
					Rule: ProofEscapeAnalysis, Function: qualifiedFunctionIR(function), Position: fact.Position,
					Subject: fmt.Sprintf("%s rooted at %s crosses a lifetime boundary", origin, memoryRegionOwnerName(fact.Region)),
					Reason:  fact.Reason, Origin: fact.Origin, Target: "Go object lifetime",
				})
			}
		}
		if function == module.Entry {
			continue
		}
		if function.Source == nil || function.Source.TypesSizes == nil {
			return nil, FormatError("ruraq: resource plan has no target type sizes for %s", qualifiedFunctionIR(function))
		}
		asyncFailure := async != nil && async.failureFunctionsIR[function]
		functionPlan := plan.functionPlans[function]
		layout, err := planSubprogramABIWithFunctionParameterIR(function, function.Source.TypesSizes, asyncFailure, functionPlan.FunctionParameters, module.InterfaceParamIR)
		if err != nil {
			wrapped := WrapError(fmt.Sprintf("ruraq: resource plan ABI for %s", qualifiedFunctionIR(function)), err)
			if function.Source.Fset != nil && function.Pos != token.NoPos {
				return nil, wrapSourceError(function.Source.Fset, function.Pos, wrapped)
			}
			return nil, wrapped
		}
		functionPlan.ABI = layout
		functionPlan.HasABI = true
		kind := "register"
		reason := "arguments and results fit the BPF subprogram register convention"
		if layout.Kind == FrameABI {
			kind = "typed frame"
			reason = fmt.Sprintf("%d typed argument fields and %d result fields use compiler-owned frames", len(layout.Arguments.Fields), len(layout.Results.Fields))
		}
		proof := ProofWitness{
			Rule:     ProofSubprogramABI,
			Function: qualifiedFunctionIR(function),
			Position: function.Pos,
			Subject:  kind,
			Reason:   reason,
		}
		plan.proofs = append(plan.proofs, proof)
		functionPlan.Proofs = append(functionPlan.Proofs, proof)
		plan.functionPlans[function] = functionPlan
	}
	for _, edge := range module.CallEdges {
		if edge == nil || edge.Caller == nil || edge.Kind == CallAsynchronous || edge.Callee == nil {
			continue
		}
		if edge.CallSite == nil {
			return nil, FormatError("ruraq: resource plan found a call edge without an IR call site in %s", qualifiedFunctionIR(edge.Caller))
		}
		callerPlan, callerOK := plan.functionPlans[edge.Caller]
		calleePlan, calleeOK := plan.functionPlans[edge.Callee]
		if !callerOK || !calleeOK || !calleePlan.HasABI {
			return nil, FormatError("ruraq: resource plan cannot resolve ABI for call from %s to %s", qualifiedFunctionIR(edge.Caller), qualifiedFunctionIR(edge.Callee))
		}
		callerPlan.CallSites = append(callerPlan.CallSites, CallSitePlan{
			Kind:   edge.Kind,
			Layout: calleePlan.ABI,
			IR: CallSiteIRPlan{
				Site: edge.CallSite, Callee: edge.Callee,
				Arguments: append([]ValueID(nil), edge.Arguments...),
				Captures:  append([]ValueID(nil), edge.Captures...),
				Layout:    calleePlan.ABI, FunctionParameter: edge.FunctionParameter,
			},
			CallSiteIR: edge.CallSite, CalleeIR: edge.Callee,
			ArgumentsIR:         append([]ValueID(nil), edge.Arguments...),
			CapturesIR:          append([]ValueID(nil), edge.Captures...),
			FunctionParameterIR: edge.FunctionParameter,
		})
		plan.functionPlans[edge.Caller] = callerPlan
	}
	for function, functionPlan := range plan.functionPlans {
		sort.SliceStable(functionPlan.CallSites, func(i, j int) bool {
			left, right := functionPlan.CallSites[i], functionPlan.CallSites[j]
			if left.CallSiteIR.Position != right.CallSiteIR.Position {
				return left.CallSiteIR.Position < right.CallSiteIR.Position
			}
			return qualifiedFunctionIR(left.CalleeIR) < qualifiedFunctionIR(right.CalleeIR)
		})
		plan.functionPlans[function] = functionPlan
	}
	for function, functionPlan := range plan.functionPlans {
		for _, proof := range plan.proofs {
			if proof.Function == qualifiedFunctionIR(function) && !containsProof(functionPlan.Proofs, proof) {
				functionPlan.Proofs = append(functionPlan.Proofs, proof)
			}
		}
		plan.functionPlans[function] = functionPlan
	}
	return plan, nil
}

func containsProof(proofs []ProofWitness, candidate ProofWitness) bool {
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
func (plan *resourcePlan) RecordFunctionAnalysis(function *FunctionIR, analysis *functionAnalysis) error {
	if plan == nil || function == nil || analysis == nil {
		return FormatError("ruraq: missing function plan or analysis while recording proofs")
	}
	functionPlan, ok := plan.functionPlans[function]
	if !ok || functionPlan.Function != function {
		return FormatError("ruraq: %s is absent from the semantic resource plan", qualifiedFunctionIR(function))
	}
	deferBytes, err := repeatedDeferStorageBytesIR(analysis.deferLoopPlansIR)
	if err != nil {
		return WrapError(fmt.Sprintf("ruraq: %s", qualifiedFunctionIR(function)), err)
	}
	committed := functionPlan.Budget.CommittedStackBytes - functionPlan.Budget.RepeatedDeferBytes + deferBytes
	if committed > functionPlan.Budget.StackLimit {
		return FormatError("ruraq: %s repeated defer records require %d stack bytes; target limit is %d", qualifiedFunctionIR(function), committed, functionPlan.Budget.StackLimit)
	}
	functionPlan.Budget.CommittedStackBytes = committed
	functionPlan.Budget.RepeatedDeferBytes = deferBytes
	for _, proof := range functionAnalysisProofsIR(function, analysis, plan.channels) {
		if containsProof(functionPlan.Proofs, proof) {
			continue
		}
		functionPlan.Proofs = append(functionPlan.Proofs, proof)
		plan.proofs = append(plan.proofs, proof)
	}
	plan.functionPlans[function] = functionPlan
	return nil
}

func moduleCallDepths(module *ModuleIR) (map[*FunctionIR]int, int, error) {
	state := make(map[*FunctionIR]uint8, len(module.Functions))
	depths := make(map[*FunctionIR]int, len(module.Functions))
	var visit func(*FunctionIR) (int, error)
	visit = func(function *FunctionIR) (int, error) {
		if state[function] == 1 {
			return 0, FormatError("ruraq: resource plan found recursive call cycle at %s", qualifiedFunctionIR(function))
		}
		if state[function] == 2 {
			return depths[function], nil
		}
		state[function] = 1
		depth := 1
		for _, edge := range function.Calls {
			if edge.Kind == CallAsynchronous || edge.Callee == nil {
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

func (plan *resourcePlan) RecordFunctionUsage(function *FunctionIR, stackBytes, instructionSlots int) error {
	if plan == nil || function == nil {
		return FormatError("ruraq: missing resource plan or function during code generation")
	}
	if stackBytes < 0 || stackBytes > plan.stackLimit {
		return FormatError("ruraq: %s uses %d stack bytes; resource plan limit is %d", qualifiedFunctionIR(function), stackBytes, plan.stackLimit)
	}
	if instructionSlots < 0 || instructionSlots > plan.instructionLimit {
		return FormatError("ruraq: %s uses %d instruction slots; resource plan limit is %d", qualifiedFunctionIR(function), instructionSlots, plan.instructionLimit)
	}
	functionPlan, ok := plan.functionPlans[function]
	if !ok {
		return FormatError("ruraq: %s is absent from the resource plan", qualifiedFunctionIR(function))
	}
	if functionPlan.Budget.Measured {
		return FormatError("ruraq: resource usage for %s was recorded more than once", qualifiedFunctionIR(function))
	}
	if stackBytes < functionPlan.Budget.CommittedStackBytes {
		return FormatError("ruraq: %s emitted frame uses %d stack bytes but its resource plan reserves %d", qualifiedFunctionIR(function), stackBytes, functionPlan.Budget.CommittedStackBytes)
	}
	functionPlan.Budget.MeasuredStackBytes = stackBytes
	functionPlan.Budget.MeasuredInstructionCount = instructionSlots
	functionPlan.Budget.Measured = true
	plan.functionPlans[function] = functionPlan
	plan.stackPeak = max(plan.stackPeak, stackBytes)
	plan.instructionEstimate += instructionSlots
	return nil
}

func (plan *resourcePlan) VerifyEmitted(instructionCount int) error {
	if plan == nil {
		return FormatError("ruraq: missing resource plan after code generation")
	}
	if instructionCount < 0 || instructionCount > plan.instructionLimit {
		return FormatError("ruraq: generated program uses %d instructions; resource plan limit is %d", instructionCount, plan.instructionLimit)
	}
	plan.instructionEstimate = instructionCount
	for function, functionPlan := range plan.functionPlans {
		if !functionPlan.Budget.Measured {
			return FormatError("ruraq: resource usage for %s was not recorded", qualifiedFunctionIR(function))
		}
		if functionPlan.Budget.MeasuredStackBytes > functionPlan.Budget.StackLimit {
			return FormatError("ruraq: %s measured stack use %d exceeds planned limit %d", qualifiedFunctionIR(function), functionPlan.Budget.MeasuredStackBytes, functionPlan.Budget.StackLimit)
		}
		if functionPlan.Budget.MeasuredInstructionCount > functionPlan.Budget.InstructionLimit {
			return FormatError("ruraq: %s measured instruction use %d exceeds planned limit %d", qualifiedFunctionIR(function), functionPlan.Budget.MeasuredInstructionCount, functionPlan.Budget.InstructionLimit)
		}
	}
	return nil
}

func countOwnedRegionReferences(module *ModuleIR) int {
	if module != nil && (module.Ownership != nil || module.Arena != nil) {
		count := 0
		if module.Ownership != nil {
			for _, function := range module.Ownership.FunctionIRs {
				count += len(function.Allocations)
			}
		}
		if module.Arena != nil {
			for _, function := range module.Arena.Functions {
				count += len(function.Allocations)
			}
		}
		return count
	}
	owners := make(map[MemoryRegion]struct{})
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				for _, refs := range [][]MemoryRef{instruction.Reads, instruction.Writes} {
					for _, ref := range refs {
						for _, region := range ref.Regions {
							if region.Kind == RegionOwnedObject || region.Kind == RegionArena {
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

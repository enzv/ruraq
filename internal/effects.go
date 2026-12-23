// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"fmt"
	"go/token"
	"go/types"
	"sort"
	"strings"
)

// EffectSummary is a conservative summary of memory and control effects for a
// function. Parameter and capture indices are expressed in the callee's IR
// order, which lets a call site substitute its own region identities.
type EffectSummary struct {
	ReadRegions     map[MemoryRegion]struct{}
	WriteRegions    map[MemoryRegion]struct{}
	ReadParameters  map[int]struct{}
	WriteParameters map[int]struct{}
	ReadCaptures    map[int]struct{}
	WriteCaptures   map[int]struct{}
	ReadAccesses    map[MemoryAccess]struct{}
	WriteAccesses   map[MemoryAccess]struct{}
	EscapesValues   bool
	MayBlock        bool
	MayGo           bool
	MayPanic        bool
	Unknown         bool
}

type effectBuilder struct {
	module   *ModuleIR
	function *FunctionIR
	resolver memoryRegionResolver
}

// ComputeEffectSummaries computes direct memory effects and closes them over
// the statically known call graph. The result is conservative: unknown calls
// remain explicit, and pointer arguments are never treated as read-only
// without a summary that proves it.
func ComputeEffectSummaries(module *ModuleIR) (map[*FunctionIR]EffectSummary, error) {
	if module == nil {
		return nil, FormatError("ruraq: cannot compute effects for a nil IR module")
	}

	direct := make(map[*FunctionIR]EffectSummary, len(module.Functions))
	for _, function := range module.Functions {
		builder := effectBuilder{module: module, function: function}
		if function.Source != nil {
			builder.resolver.sizes = function.Source.TypesSizes
		}
		builder.resolver.module = module
		summary := newEffectSummary()
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if err := builder.addInstructionEffects(&summary, instruction); err != nil {
					return nil, err
				}
			}
		}
		direct[function] = summary
	}

	summaries := make(map[*FunctionIR]EffectSummary, len(module.Functions))
	for function, summary := range direct {
		summaries[function] = cloneEffectSummary(summary)
	}
	for pass := 0; pass <= len(module.Functions); pass++ {
		changed := false
		for _, function := range module.Functions {
			next := cloneEffectSummary(direct[function])
			for _, edge := range function.Calls {
				if edge.Callee == nil {
					if !knownCallEdgeEffect(module, edge) {
						next.Unknown = true
					}
					continue
				}
				builder := effectBuilder{module: module, function: function}
				if function.Source != nil {
					builder.resolver.sizes = function.Source.TypesSizes
				}
				builder.resolver.module = module
				if err := builder.substituteCallEffects(&next, edge, summaries[edge.Callee]); err != nil {
					return nil, err
				}
			}
			if !equalEffectSummary(summaries[function], next) {
				summaries[function] = next
				changed = true
			}
		}
		if !changed {
			result := make(map[*FunctionIR]EffectSummary, len(summaries))
			for function, summary := range summaries {
				function.Effects = cloneEffectSummary(summary)
				appendEffectSummaryProofs(module, function, summary)
				result[function] = cloneEffectSummary(summary)
			}
			return result, nil
		}
	}

	// A non-converging summary indicates an IR or propagation bug. Returning
	// unknown effects preserves safety while the compiler reports the failure.
	return nil, FormatError("ruraq: interprocedural effect analysis did not converge")
}

func appendEffectSummaryProofs(module *ModuleIR, function *FunctionIR, summary EffectSummary) {
	for _, effects := range []struct {
		mode     MemoryAccessMode
		accesses map[MemoryAccess]struct{}
	}{
		{mode: MemoryRead, accesses: summary.ReadAccesses},
		{mode: MemoryWrite, accesses: summary.WriteAccesses},
	} {
		for _, access := range sortedMemoryAccesses(effects.accesses) {
			origin := effectProofOrigin(access.Region, nil)
			appendUniqueMemoryProof(module,
				ProofWitness{
					Rule:            ProofMemoryRegion,
					Function:        qualifiedFunctionIR(function),
					Position:        function.Pos,
					Subject:         fmt.Sprintf("interprocedural %v through region %d", accessModeName(effects.mode), access.Region.Kind),
					Reason:          fmt.Sprintf("closed effect summary preserves region identity owned by %s", memoryRegionOwnerName(access.Region)),
					Origin:          origin,
					AccessMode:      effects.mode,
					MemoryAccess:    access,
					HasMemoryAccess: true,
					Target:          "BPF verifier memory model",
				},
			)
			appendUniqueMemoryProof(module,
				ProofWitness{
					Rule:            ProofMemoryRange,
					Function:        qualifiedFunctionIR(function),
					Position:        function.Pos,
					Subject:         fmt.Sprintf("interprocedural %v interval", accessModeName(effects.mode)),
					Reason:          memoryRangeWitnessReason(access.Range),
					Origin:          origin,
					AccessMode:      effects.mode,
					MemoryAccess:    access,
					HasMemoryAccess: true,
					Target:          "BPF verifier memory model",
				},
			)
		}
	}
	if summary.Unknown {
		appendUniqueMemoryProof(module, ProofWitness{
			Rule:     ProofMemoryUnknown,
			Function: qualifiedFunctionIR(function),
			Position: function.Pos,
			Subject:  "unknown interprocedural memory effect",
			Reason:   "an unresolved call or alias remains conservative and invalidates potentially affected facts",
			Target:   "BPF verifier memory model",
		})
	}
}

func accessModeName(mode MemoryAccessMode) string {
	if mode == MemoryWrite {
		return "write"
	}
	return "read"
}

func newEffectSummary() EffectSummary {
	return EffectSummary{
		ReadRegions:     make(map[MemoryRegion]struct{}),
		WriteRegions:    make(map[MemoryRegion]struct{}),
		ReadParameters:  make(map[int]struct{}),
		WriteParameters: make(map[int]struct{}),
		ReadCaptures:    make(map[int]struct{}),
		WriteCaptures:   make(map[int]struct{}),
		ReadAccesses:    make(map[MemoryAccess]struct{}),
		WriteAccesses:   make(map[MemoryAccess]struct{}),
	}
}

func cloneEffectSummary(summary EffectSummary) EffectSummary {
	copy := newEffectSummary()
	for region := range summary.ReadRegions {
		copy.ReadRegions[region] = struct{}{}
	}
	for region := range summary.WriteRegions {
		copy.WriteRegions[region] = struct{}{}
	}
	for index := range summary.ReadParameters {
		copy.ReadParameters[index] = struct{}{}
	}
	for index := range summary.WriteParameters {
		copy.WriteParameters[index] = struct{}{}
	}
	for index := range summary.ReadCaptures {
		copy.ReadCaptures[index] = struct{}{}
	}
	for index := range summary.WriteCaptures {
		copy.WriteCaptures[index] = struct{}{}
	}
	for access := range summary.ReadAccesses {
		copy.ReadAccesses[access] = struct{}{}
	}
	for access := range summary.WriteAccesses {
		copy.WriteAccesses[access] = struct{}{}
	}
	copy.EscapesValues = summary.EscapesValues
	copy.MayBlock = summary.MayBlock
	copy.MayGo = summary.MayGo
	copy.MayPanic = summary.MayPanic
	copy.Unknown = summary.Unknown
	return copy
}

func (builder effectBuilder) addInstructionEffects(summary *EffectSummary, instruction *InstructionIR) error {
	for _, ref := range instruction.Reads {
		addMemoryEffect(summary, ref, false)
	}
	for _, ref := range instruction.Writes {
		addMemoryEffect(summary, ref, true)
	}

	switch instruction.Operation {
	case IROpCall:
		if plan, ok := builder.module.BoundedRecursionIR[instruction]; ok && len(plan.results) != 0 {
			return nil
		}
		return builder.addCallEffects(summary, instruction.Call)
	case IROpGo:
		summary.MayGo = true
	case IROpSend:
		summary.MayBlock = true
	case IROpSelect:
		if instruction.Select != nil && instruction.Select.Blocking {
			summary.MayBlock = true
		}
	case IROpPanic:
		summary.MayPanic = true
	case IROpUnOp:
		if instruction.Token == token.ARROW {
			summary.MayBlock = true
		}
	case IROpBinOp:
		if instruction.Token == token.QUO || instruction.Token == token.REM {
			summary.MayPanic = true
		}
	case IROpIndex, IROpIndexAddr, IROpField, IROpFieldAddr:
		// Bounds and nil behavior are represented by proofs in the function
		// analysis; until one is attached, these operations may panic.
		summary.MayPanic = true
	case IROpTypeAssert:
		if !instruction.CommaOk {
			summary.MayPanic = true
		}
	case IROpReturn:
		for _, resultID := range instruction.Args {
			result := builder.function.Value(resultID)
			if result != nil && valueMayCarryReference(result.Type) && builder.referenceEscapes(result) {
				summary.EscapesValues = true
			}
		}
	case IROpStore:
		if len(instruction.Args) >= 2 {
			value := builder.function.Value(instruction.Args[1])
			address := builder.function.Value(instruction.Args[0])
			if value != nil && address != nil && valueMayCarryReference(value.Type) && builder.valueMayEscapeThrough(address) {
				summary.EscapesValues = true
			}
		}
	}
	return nil
}

func (builder effectBuilder) addCallEffects(summary *EffectSummary, call *CallCommonIR) error {
	if call == nil {
		return nil
	}
	if call.Builtin != "" {
		switch call.Builtin {
		case "copy":
			if len(call.Args) == 2 {
				addMemoryEffect(summary, builder.resolver.referenceIR(builder.function, call.Args[0]), true)
				addMemoryEffect(summary, builder.resolver.referenceIR(builder.function, call.Args[1]), false)
			}
		case "clear", "delete", "close":
			if len(call.Args) != 0 {
				addMemoryEffect(summary, builder.resolver.referenceIR(builder.function, call.Args[0]), true)
			}
		case "append":
			for index, argument := range call.Args {
				addMemoryEffect(summary, builder.resolver.referenceIR(builder.function, argument), index == 0)
			}
		case "panic":
			summary.MayPanic = true
		}
		return nil
	}
	callee := call.StaticExt
	if callee == nil {
		// Conservatively union effects across all external targets of a
		// multi-target indirect/interface call.
		for i, ext := range call.ExternalTargets {
			var res callResolution
			if i < len(call.TargetResolutions) {
				res = call.TargetResolutions[i]
			}
			builder.addExternalCallEffects(summary, call, ext, res)
		}
		return nil
	}
	builder.addExternalCallEffects(summary, call, callee, call.StaticResolution)
	return nil // Interprocedural effects are propagated from CallEdgeIR.
}

func (builder effectBuilder) addExternalCallEffects(summary *EffectSummary, call *CallCommonIR, callee *ExternalFunc, res callResolution) {
	if callee == nil {
		return
	}
	if res.contract == exactContractUnsafe && isUnsafeSliceDataExternal(callee) {
		return
	}
	if res.contract == exactContractSemanticOp {
		if operation, ok := syncAtomicOperationObject(callee.Object); ok && len(call.Args) != 0 {
			ref := builder.resolver.referenceIR(builder.function, call.Args[0])
			if operation != atomicStore {
				addMemoryEffect(summary, ref, false)
			}
			if operation != atomicLoad {
				addMemoryEffect(summary, ref, true)
			}
			return
		}
	}
	if res.contract == exactContractCompilerIntrinsic {
		if reads, writes, ok := effectMapOperationIR(callee, builder.module.SourcePackagePath); ok {
			if len(call.Args) != 0 {
				ref := builder.resolver.referenceIR(builder.function, call.Args[0])
				if writes {
					addMemoryEffect(summary, ref, true)
				}
				if reads {
					addMemoryEffect(summary, ref, false)
				}
			}
			return
		}
		if descriptor, registered := effectKernelCallIR(callee, builder.module.SourcePackagePath); registered && descriptor.Effects.writePacket {
			summary.WriteRegions[MemoryRegion{Kind: RegionPacket}] = struct{}{}
			return
		}
	}
}

func (builder effectBuilder) substituteCallEffects(destination *EffectSummary, edge *CallEdgeIR, source EffectSummary) error {
	mergeRegionEffects(destination, source)
	addCallAccessEffects(destination, edge, source, builder.resolver)
	for index := range source.ReadParameters {
		if hasParameterAccess(source.ReadAccesses, RegionBorrowed, index) {
			continue
		}
		if index >= len(edge.Arguments) {
			destination.Unknown = true
			continue
		}
		ref := builder.resolver.referenceIR(builder.function, edge.Arguments[index])
		addMemoryEffect(destination, ref, false)
	}
	for index := range source.WriteParameters {
		if hasParameterAccess(source.WriteAccesses, RegionBorrowed, index) {
			continue
		}
		if index >= len(edge.Arguments) {
			destination.Unknown = true
			continue
		}
		ref := builder.resolver.referenceIR(builder.function, edge.Arguments[index])
		addMemoryEffect(destination, ref, true)
	}
	for index := range source.ReadCaptures {
		if hasParameterAccess(source.ReadAccesses, RegionCaptured, index) {
			continue
		}
		if index >= len(edge.Captures) {
			destination.Unknown = true
			continue
		}
		ref := builder.resolver.referenceIR(builder.function, edge.Captures[index])
		addMemoryEffect(destination, ref, false)
	}
	for index := range source.WriteCaptures {
		if hasParameterAccess(source.WriteAccesses, RegionCaptured, index) {
			continue
		}
		if index >= len(edge.Captures) {
			destination.Unknown = true
			continue
		}
		ref := builder.resolver.referenceIR(builder.function, edge.Captures[index])
		addMemoryEffect(destination, ref, true)
	}
	return nil
}

func hasParameterAccess(accesses map[MemoryAccess]struct{}, kind RegionKind, index int) bool {
	for access := range accesses {
		switch kind {
		case RegionBorrowed:
			if access.Region.Kind == kind && access.Region.ParameterIndex == index {
				return true
			}
		case RegionCaptured:
			if access.Region.Kind == kind && access.Region.CaptureIndex == index {
				return true
			}
		}
	}
	return false
}

func addMemoryEffect(summary *EffectSummary, ref MemoryRef, write bool) {
	if ref.Unknown || len(ref.Regions) == 0 {
		summary.Unknown = true
		return
	}
	for _, region := range ref.Regions {
		access := MemoryAccess{Region: region, Range: ref.Range}
		if write {
			summary.WriteAccesses[access] = struct{}{}
		} else {
			summary.ReadAccesses[access] = struct{}{}
		}
		switch region.Kind {
		case RegionBorrowed:
			if write {
				summary.WriteParameters[region.ParameterIndex] = struct{}{}
			} else {
				summary.ReadParameters[region.ParameterIndex] = struct{}{}
			}
		case RegionCaptured:
			if write {
				summary.WriteCaptures[region.CaptureIndex] = struct{}{}
			} else {
				summary.ReadCaptures[region.CaptureIndex] = struct{}{}
			}
		case RegionUnknown:
			summary.Unknown = true
		default:
			if write {
				summary.WriteRegions[region] = struct{}{}
			} else {
				summary.ReadRegions[region] = struct{}{}
			}
		}
	}
}

func mergeRegionEffects(destination *EffectSummary, source EffectSummary) {
	for region := range source.ReadRegions {
		destination.ReadRegions[region] = struct{}{}
	}
	for region := range source.WriteRegions {
		destination.WriteRegions[region] = struct{}{}
	}
	for index := range source.ReadParameters {
		destination.ReadParameters[index] = struct{}{}
	}
	for index := range source.WriteParameters {
		destination.WriteParameters[index] = struct{}{}
	}
	for index := range source.ReadCaptures {
		destination.ReadCaptures[index] = struct{}{}
	}
	for index := range source.WriteCaptures {
		destination.WriteCaptures[index] = struct{}{}
	}
	destination.EscapesValues = destination.EscapesValues || source.EscapesValues
	destination.MayBlock = destination.MayBlock || source.MayBlock
	destination.MayGo = destination.MayGo || source.MayGo
	destination.MayPanic = destination.MayPanic || source.MayPanic
	destination.Unknown = destination.Unknown || source.Unknown
}

func addCallAccessEffects(destination *EffectSummary, edge *CallEdgeIR, source EffectSummary, resolver memoryRegionResolver) {
	for _, access := range sortedMemoryAccesses(source.ReadAccesses) {
		addCallAccessEffect(destination, edge, access, false, resolver)
	}
	for _, access := range sortedMemoryAccesses(source.WriteAccesses) {
		addCallAccessEffect(destination, edge, access, true, resolver)
	}
}

func addCallAccessEffect(destination *EffectSummary, edge *CallEdgeIR, access MemoryAccess, write bool, resolver memoryRegionResolver) {
	var value *ValueIR
	switch access.Region.Kind {
	case RegionBorrowed:
		if access.Region.ParameterIndex < 0 || access.Region.ParameterIndex >= len(edge.Arguments) {
			destination.Unknown = true
			return
		}
		value = edge.Caller.Value(edge.Arguments[access.Region.ParameterIndex])
	case RegionCaptured:
		if access.Region.CaptureIndex < 0 || access.Region.CaptureIndex >= len(edge.Captures) {
			destination.Unknown = true
			return
		}
		value = edge.Caller.Value(edge.Captures[access.Region.CaptureIndex])
	case RegionStack, RegionScratchpad, RegionSliceBacking, RegionLocalMap:
		// These regions are owned by the callee and cannot alias caller storage.
		return
	default:
		if write {
			destination.WriteAccesses[access] = struct{}{}
		} else {
			destination.ReadAccesses[access] = struct{}{}
		}
		appendCallAccessProofs(resolver.module, edge, memoryRegionOwnerValue(access.Region), access, write)
		return
	}
	if value == nil {
		destination.Unknown = true
		return
	}
	ref := resolver.referenceIR(edge.Caller, value.ID)
	if ref.Unknown || len(ref.Regions) == 0 {
		destination.Unknown = true
		appendUniqueMemoryProof(resolver.module, ProofWitness{
			Rule:       ProofMemoryUnknown,
			Function:   qualifiedFunctionIR(edge.Caller),
			Position:   edge.Position,
			Subject:    fmt.Sprintf("call to %s has unknown %s effect", edge.TargetName, accessModeName(memoryAccessMode(write))),
			Reason:     "argument region substitution failed; consumers must invalidate potentially aliased memory",
			Origin:     value,
			AccessMode: memoryAccessMode(write),
			Target:     "BPF verifier memory model",
		})
		return
	}
	accessRange := composeMemoryRanges(ref.Range, access.Range)
	for _, region := range ref.Regions {
		mapped := MemoryAccess{Region: region, Range: accessRange}
		if write {
			destination.WriteAccesses[mapped] = struct{}{}
		} else {
			destination.ReadAccesses[mapped] = struct{}{}
		}
		appendCallAccessProofs(resolver.module, edge, value, mapped, write)
	}
}

func appendCallAccessProofs(module *ModuleIR, edge *CallEdgeIR, origin *ValueIR, access MemoryAccess, write bool) {
	if module == nil || edge == nil || edge.Caller == nil {
		return
	}
	mode := memoryAccessMode(write)
	modeName := accessModeName(mode)
	target := edge.TargetName
	if target == "" && edge.Callee != nil {
		target = qualifiedFunctionIR(edge.Callee)
	}
	base := ProofWitness{
		Function:        qualifiedFunctionIR(edge.Caller),
		Position:        edge.Position,
		Origin:          origin,
		AccessMode:      mode,
		MemoryAccess:    access,
		HasMemoryAccess: true,
		Target:          "BPF verifier memory model",
	}
	regionProof := base
	regionProof.Rule = ProofMemoryRegion
	regionProof.Subject = fmt.Sprintf("call to %s substitutes %s region %d", target, modeName, access.Region.Kind)
	regionProof.Reason = fmt.Sprintf("callee effect is mapped to region owned by %s at this call site", memoryRegionOwnerName(access.Region))
	appendUniqueMemoryProof(module, regionProof)
	rangeProof := base
	rangeProof.Rule = ProofMemoryRange
	rangeProof.Subject = fmt.Sprintf("call to %s substitutes %s byte range", target, modeName)
	rangeProof.Reason = memoryRangeWitnessReason(access.Range)
	appendUniqueMemoryProof(module, rangeProof)
}

func memoryAccessMode(write bool) MemoryAccessMode {
	if write {
		return MemoryWrite
	}
	return MemoryRead
}

func sortedMemoryAccesses(accesses map[MemoryAccess]struct{}) []MemoryAccess {
	result := make([]MemoryAccess, 0, len(accesses))
	for access := range accesses {
		result = append(result, access)
	}
	sort.Slice(result, func(i, j int) bool { return memoryAccessLess(result[i], result[j]) })
	return result
}

func memoryAccessLess(left, right MemoryAccess) bool {
	leftRegion, rightRegion := left.Region, right.Region
	if leftRegion.Kind != rightRegion.Kind {
		return leftRegion.Kind < rightRegion.Kind
	}
	leftFunction, rightFunction := "", ""
	if leftRegion.Function != nil {
		leftFunction = qualifiedFunctionIR(leftRegion.Function)
	}
	if rightRegion.Function != nil {
		rightFunction = qualifiedFunctionIR(rightRegion.Function)
	}
	if leftFunction != rightFunction {
		return leftFunction < rightFunction
	}
	if leftRegion.ParameterIndex != rightRegion.ParameterIndex {
		return leftRegion.ParameterIndex < rightRegion.ParameterIndex
	}
	if leftRegion.CaptureIndex != rightRegion.CaptureIndex {
		return leftRegion.CaptureIndex < rightRegion.CaptureIndex
	}
	leftPosition, rightPosition := memoryRegionOwnerPosition(leftRegion), memoryRegionOwnerPosition(rightRegion)
	if leftPosition != rightPosition {
		return leftPosition < rightPosition
	}
	leftName, rightName := memoryRegionOwnerName(leftRegion), memoryRegionOwnerName(rightRegion)
	if leftName != rightName {
		return leftName < rightName
	}
	leftValue, rightValue := memoryRegionOwnerString(leftRegion), memoryRegionOwnerString(rightRegion)
	if leftValue != rightValue {
		return leftValue < rightValue
	}
	leftRange, rightRange := left.Range, right.Range
	if leftRange.OffsetKnown != rightRange.OffsetKnown {
		return leftRange.OffsetKnown
	}
	if leftRange.Offset != rightRange.Offset {
		return leftRange.Offset < rightRange.Offset
	}
	if leftRange.SizeKnown != rightRange.SizeKnown {
		return leftRange.SizeKnown
	}
	if leftRange.Size != rightRange.Size {
		return leftRange.Size < rightRange.Size
	}
	return !leftRange.ToEnd && rightRange.ToEnd
}

func qualifiedFunctionIR(function *FunctionIR) string {
	if function == nil {
		return "<unknown function>"
	}
	name := function.Name
	if name == "" {
		name = function.RelName
	}
	if function.PkgPath == "" {
		return name
	}
	return function.PkgPath + "." + name
}

func memoryRegionOwnerPosition(region MemoryRegion) token.Pos {
	if region.FunctionIR != nil && region.OwnerID != NoValue {
		if value := region.FunctionIR.Value(region.OwnerID); value != nil {
			return value.Pos
		}
	}
	if owner, ok := region.Owner.(interface{ Pos() token.Pos }); ok {
		return owner.Pos()
	}
	return token.NoPos
}

func memoryRegionOwnerString(region MemoryRegion) string {
	if region.FunctionIR != nil && region.OwnerID != NoValue {
		if value := region.FunctionIR.Value(region.OwnerID); value != nil {
			return value.String()
		}
	}
	if owner, ok := region.Owner.(interface{ String() string }); ok {
		return owner.String()
	}
	if region.Owner == nil {
		return ""
	}
	return fmt.Sprintf("%T", region.Owner)
}

func effectProofOrigin(region MemoryRegion, fallback *ValueIR) *ValueIR {
	if value := memoryRegionOwnerValue(region); value != nil {
		return value
	}
	return fallback
}

func composeMemoryRanges(base, nested MemoryAccessRange) MemoryAccessRange {
	const maxInt64 = int64(^uint64(0) >> 1)
	if !base.OffsetKnown || !nested.OffsetKnown || nested.Offset < 0 || base.Offset < 0 || nested.Offset > maxInt64-base.Offset {
		return MemoryAccessRange{}
	}
	if base.SizeKnown {
		if base.Size < 0 || nested.Offset > base.Size {
			return MemoryAccessRange{}
		}
		remaining := base.Size - nested.Offset
		if nested.SizeKnown && (nested.Size < 0 || nested.Size > remaining) {
			return MemoryAccessRange{}
		}
	}
	combined := nested
	combined.Offset += base.Offset
	if nested.ToEnd && base.SizeKnown {
		remaining := base.Size - nested.Offset
		if remaining < 0 {
			return MemoryAccessRange{}
		}
		combined.Size = remaining
		combined.SizeKnown = true
		combined.ToEnd = false
	} else if !nested.SizeKnown && !nested.ToEnd && base.SizeKnown {
		combined.Size = base.Size - nested.Offset
		if combined.Size < 0 {
			return MemoryAccessRange{}
		}
		combined.SizeKnown = true
		combined.ToEnd = false
	}
	return combined
}

func equalEffectSummary(left, right EffectSummary) bool {
	if left.EscapesValues != right.EscapesValues || left.MayBlock != right.MayBlock || left.MayGo != right.MayGo || left.MayPanic != right.MayPanic || left.Unknown != right.Unknown {
		return false
	}
	return equalEffectSet(left.ReadRegions, right.ReadRegions) &&
		equalEffectSet(left.WriteRegions, right.WriteRegions) &&
		equalEffectSet(left.ReadParameters, right.ReadParameters) &&
		equalEffectSet(left.WriteParameters, right.WriteParameters) &&
		equalEffectSet(left.ReadCaptures, right.ReadCaptures) &&
		equalEffectSet(left.WriteCaptures, right.WriteCaptures) &&
		equalEffectSet(left.ReadAccesses, right.ReadAccesses) &&
		equalEffectSet(left.WriteAccesses, right.WriteAccesses)
}

func equalEffectSet[T comparable](left, right map[T]struct{}) bool {
	if len(left) != len(right) {
		return false
	}
	for value := range left {
		if _, ok := right[value]; !ok {
			return false
		}
	}
	return true
}

func knownCallEdgeEffect(module *ModuleIR, edge *CallEdgeIR) bool {
	if edge == nil || edge.TargetName == "" {
		return true
	}
	if edge.CallSite == nil || edge.CallSite.Call == nil {
		return true
	}
	common := edge.CallSite.Call
	if common.Builtin != "" {
		return true // Builtin effects were handled directly.
	}
	function := common.StaticExt
	if function == nil {
		return false
	}
	if isSupportedTimeCallIR(function) {
		return true
	}
	if _, supported := resolveMathRandV2OperationIR(function); supported {
		return true
	}
	if _, supported := resolveFloatBitsOperation(function.Object); supported {
		return true
	}
	if _, supported := resolveByteAlgLeafIR(function); supported {
		return true
	}
	if _, _, supported := effectMapOperationIR(function, module.SourcePackagePath); supported {
		return true
	}
	if _, supported := effectKernelCallIR(function, module.SourcePackagePath); supported {
		return true
	}
	return function.PkgPath == module.SourcePackagePath && function.Object != nil && function.Object.Pkg() != nil && function.Object.Pkg().Path() == module.SourcePackagePath
}

func isUnsafeSliceDataExternal(function *ExternalFunc) bool {
	if function == nil || function.PkgPath != "unsafe" || function.Name != "SliceData" || function.Signature == nil {
		return false
	}
	signature := function.Signature
	return signature.Recv() == nil && signature.Params().Len() == 1 && signature.Results().Len() == 1
}

func effectKernelCallIR(function *ExternalFunc, packagePath string) (KernelCallSpec, bool) {
	if function == nil || function.PkgPath != packagePath || function.Signature == nil {
		return KernelCallSpec{}, false
	}
	receiverName := ""
	if receiver := function.Signature.Recv(); receiver != nil {
		typ := types.Unalias(receiver.Type())
		if pointer, ok := typ.Underlying().(*types.Pointer); ok {
			typ = types.Unalias(pointer.Elem())
		}
		named, ok := typ.(*types.Named)
		if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != packagePath {
			return KernelCallSpec{}, false
		}
		receiverName = named.Obj().Name()
	}
	name := function.Name
	if bracket := strings.IndexByte(name, '['); bracket >= 0 {
		name = name[:bracket]
	}
	return lookupKernelCallByGoName(receiverName, name)
}

func effectMapOperationIR(function *ExternalFunc, packagePath string) (reads, writes, ok bool) {
	if function == nil || function.PkgPath != packagePath || function.Signature == nil || function.Signature.Recv() == nil {
		return false, false, false
	}
	receiver := types.Unalias(function.Signature.Recv().Type())
	if pointer, ok := receiver.Underlying().(*types.Pointer); ok {
		receiver = types.Unalias(pointer.Elem())
	}
	named, ok := receiver.(*types.Named)
	if !ok {
		return false, false, false
	}
	kind, ok := resolveMapKind(named, packagePath)
	if !ok {
		return false, false, false
	}
	name := function.Name
	if bracket := strings.IndexByte(name, '['); bracket >= 0 {
		name = name[:bracket]
	}
	switch kind.name {
	case "HashMap", "PerCPUHashMap", "LRUHashMap", "LRUPerCPUHashMap", "LPMTrie":
		switch name {
		case "Lookup", "Match":
			return true, false, true
		case "Update", "Delete":
			return false, true, true
		}
	case "Array", "PerCPUArray":
		switch name {
		case "Lookup":
			return true, false, true
		case "Update":
			return false, true, true
		}
	case "DevMap", "DevMapHash", "CPUMap", "XSKMap":
		if name == "Redirect" {
			return true, false, true
		}
	case "Queue", "Stack":
		switch name {
		case "Push":
			return false, true, true
		case "Pop":
			return true, true, true
		case "Peek":
			return true, false, true
		}
	case "BloomFilter":
		switch name {
		case "Insert":
			return false, true, true
		case "Contains":
			return true, false, true
		}
	case "PerfEventArray", "StackTrace":
		if name == "Output" || name == "Capture" {
			return false, true, true
		}
	case "SockMap", "SockHash":
		if name == "RedirectSKB" || name == "RedirectMsg" {
			return true, false, true
		}
	case "TaskStorage":
		switch name {
		case "Lookup":
			return true, false, true
		case "LoadOrStore":
			return true, true, true
		case "Delete":
			return false, true, true
		}
	case "Arena":
		if name == "Alloc" || name == "AllocPages" || name == "Free" {
			return false, true, true
		}
	}
	return false, false, false
}

func isSupportedTimeCallIR(function *ExternalFunc) bool {
	if function == nil || function.PkgPath != "time" || function.Object == nil || function.Object.Pkg() == nil || function.Object.Pkg().Path() != "time" {
		return false
	}
	switch function.Object.Name() {
	case "Now", "Since", "Sub", "Add", "Before", "After", "Equal", "Nanoseconds", "Microseconds", "Milliseconds", "Seconds":
		return true
	default:
		return false
	}
}

func (builder effectBuilder) referenceEscapes(value *ValueIR) bool {
	if value == nil {
		return false
	}
	ref := builder.resolver.referenceIR(builder.function, value.ID)
	for _, region := range ref.Regions {
		if region.Kind == RegionStack || region.Kind == RegionScratchpad || region.Kind == RegionSliceBacking || region.Kind == RegionLocalMap || region.Kind == RegionChannel {
			return true
		}
	}
	return ref.Unknown && valueMayCarryReference(value.Type)
}

func (builder effectBuilder) valueMayEscapeThrough(address *ValueIR) bool {
	if address == nil {
		return false
	}
	ref := builder.resolver.referenceIR(builder.function, address.ID)
	for _, region := range ref.Regions {
		if region.Kind == RegionGlobal || region.Kind == RegionMapValue || region.Kind == RegionBorrowed {
			return true
		}
	}
	return ref.Unknown
}

func valueMayCarryReference(typ types.Type) bool {
	if typ == nil {
		return false
	}
	// ruraq lowers its supported closed error domain to a scalar tagged value,
	// not to an arbitrary Go interface payload. Keep other interfaces on the
	// conservative reference path.
	if isErrorType(typ) {
		return false
	}
	switch underlying := types.Unalias(typ).Underlying().(type) {
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Interface, *types.Signature:
		return true
	case *types.Array:
		return valueMayCarryReference(underlying.Elem())
	case *types.Struct:
		for index := range underlying.NumFields() {
			if valueMayCarryReference(underlying.Field(index).Type()) {
				return true
			}
		}
	}
	return false
}

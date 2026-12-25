// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"sort"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/mir"
)

// EffectKind identifies a single side-effect category tracked by static
// analysis.
type EffectKind uint32

// EffectNone represents the absence of any tracked side effect.
const EffectNone EffectKind = 0

const (
	EffectRead EffectKind = 1 << iota
	EffectWrite
	EffectMayPanic
	EffectAtomic
	EffectHelperCall
	EffectKfuncCall
	EffectMapOp
	EffectChannelOp
	EffectLockOp
	EffectMayBlock
	EffectMayGo
	EffectEscapesValues
	EffectUnknown
)

// EffectMask is a bitmask of EffectKind flags.
type EffectMask uint32

// Has reports whether kind is present in the mask.
func (m EffectMask) Has(kind EffectKind) bool {
	return kind != EffectNone && m&EffectMask(kind) == EffectMask(kind)
}

// Add sets kind in the mask and reports whether the mask changed.
func (m *EffectMask) Add(kind EffectKind) bool {
	next := *m | EffectMask(kind)
	if next == *m {
		return false
	}
	*m = next
	return true
}

// Union returns the bitwise union of two effect masks.
func (m EffectMask) Union(other EffectMask) EffectMask {
	return m | other
}

// Summary is a conservative, MIR-backed summary of memory and control effects
// for one function.
type Summary struct {
	Reads         map[mir.MemoryRegion]struct{}
	Writes        map[mir.MemoryRegion]struct{}
	ReadAccesses  map[mir.MemoryAccess]struct{}
	WriteAccesses map[mir.MemoryAccess]struct{}
	MayPanic      bool
	HasAtomic     bool
	HasHelperCall bool
	HasKfuncCall  bool
	HasMapOp      bool
	HasChannelOp  bool
	HasLockOp     bool
	EscapesValues bool
	MayBlock      bool
	MayGo         bool
	Unknown       bool
}

// NewSummary returns a Summary with initialized memory effect sets.
func NewSummary() Summary {
	return Summary{
		Reads:         make(map[mir.MemoryRegion]struct{}),
		Writes:        make(map[mir.MemoryRegion]struct{}),
		ReadAccesses:  make(map[mir.MemoryAccess]struct{}),
		WriteAccesses: make(map[mir.MemoryAccess]struct{}),
	}
}

// Clone returns a deep copy of s.
func (s Summary) Clone() Summary {
	return Summary{
		Reads:         maps.Clone(s.Reads),
		Writes:        maps.Clone(s.Writes),
		ReadAccesses:  maps.Clone(s.ReadAccesses),
		WriteAccesses: maps.Clone(s.WriteAccesses),
		MayPanic:      s.MayPanic,
		HasAtomic:     s.HasAtomic,
		HasHelperCall: s.HasHelperCall,
		HasKfuncCall:  s.HasKfuncCall,
		HasMapOp:      s.HasMapOp,
		HasChannelOp:  s.HasChannelOp,
		HasLockOp:     s.HasLockOp,
		EscapesValues: s.EscapesValues,
		MayBlock:      s.MayBlock,
		MayGo:         s.MayGo,
		Unknown:       s.Unknown,
	}
}

// Mask returns the compact EffectMask representation of s.
func (s Summary) Mask() EffectMask {
	var mask EffectMask
	if len(s.Reads) > 0 || len(s.ReadAccesses) > 0 {
		mask.Add(EffectRead)
	}
	if len(s.Writes) > 0 || len(s.WriteAccesses) > 0 {
		mask.Add(EffectWrite)
	}
	if s.MayPanic {
		mask.Add(EffectMayPanic)
	}
	if s.HasAtomic {
		mask.Add(EffectAtomic)
	}
	if s.HasHelperCall {
		mask.Add(EffectHelperCall)
	}
	if s.HasKfuncCall {
		mask.Add(EffectKfuncCall)
	}
	if s.HasMapOp {
		mask.Add(EffectMapOp)
	}
	if s.HasChannelOp {
		mask.Add(EffectChannelOp)
	}
	if s.HasLockOp {
		mask.Add(EffectLockOp)
	}
	if s.MayBlock {
		mask.Add(EffectMayBlock)
	}
	if s.MayGo {
		mask.Add(EffectMayGo)
	}
	if s.EscapesValues {
		mask.Add(EffectEscapesValues)
	}
	if s.Unknown {
		mask.Add(EffectUnknown)
	}
	return mask
}

// AddRead records a read of region and reports whether s changed.
func (s *Summary) AddRead(region mir.MemoryRegion) bool {
	if _, exists := s.Reads[region]; exists {
		return false
	}
	if s.Reads == nil {
		s.Reads = make(map[mir.MemoryRegion]struct{})
	}
	s.Reads[region] = struct{}{}
	return true
}

// AddWrite records a write to region and reports whether s changed.
func (s *Summary) AddWrite(region mir.MemoryRegion) bool {
	if _, exists := s.Writes[region]; exists {
		return false
	}
	if s.Writes == nil {
		s.Writes = make(map[mir.MemoryRegion]struct{})
	}
	s.Writes[region] = struct{}{}
	return true
}

// AddReadAccess records a ranged read access and reports whether s changed.
func (s *Summary) AddReadAccess(access mir.MemoryAccess) bool {
	if _, exists := s.ReadAccesses[access]; exists {
		return false
	}
	if s.ReadAccesses == nil {
		s.ReadAccesses = make(map[mir.MemoryAccess]struct{})
	}
	s.ReadAccesses[access] = struct{}{}
	return true
}

// AddWriteAccess records a ranged write access and reports whether s changed.
func (s *Summary) AddWriteAccess(access mir.MemoryAccess) bool {
	if _, exists := s.WriteAccesses[access]; exists {
		return false
	}
	if s.WriteAccesses == nil {
		s.WriteAccesses = make(map[mir.MemoryAccess]struct{})
	}
	s.WriteAccesses[access] = struct{}{}
	return true
}

// Merge joins other into s monotonically and reports whether s changed.
// Callers can invoke Merge in a fixpoint loop until no function summary
// changes.
func (s *Summary) Merge(other Summary) bool {
	changed := false

	for region := range other.Reads {
		if s.AddRead(region) {
			changed = true
		}
	}
	for region := range other.Writes {
		if s.AddWrite(region) {
			changed = true
		}
	}
	for access := range other.ReadAccesses {
		if s.AddReadAccess(access) {
			changed = true
		}
	}
	for access := range other.WriteAccesses {
		if s.AddWriteAccess(access) {
			changed = true
		}
	}

	if other.MayPanic && !s.MayPanic {
		s.MayPanic = true
		changed = true
	}
	if other.HasAtomic && !s.HasAtomic {
		s.HasAtomic = true
		changed = true
	}
	if other.HasHelperCall && !s.HasHelperCall {
		s.HasHelperCall = true
		changed = true
	}
	if other.HasKfuncCall && !s.HasKfuncCall {
		s.HasKfuncCall = true
		changed = true
	}
	if other.HasMapOp && !s.HasMapOp {
		s.HasMapOp = true
		changed = true
	}
	if other.HasChannelOp && !s.HasChannelOp {
		s.HasChannelOp = true
		changed = true
	}
	if other.HasLockOp && !s.HasLockOp {
		s.HasLockOp = true
		changed = true
	}
	if other.EscapesValues && !s.EscapesValues {
		s.EscapesValues = true
		changed = true
	}
	if other.MayBlock && !s.MayBlock {
		s.MayBlock = true
		changed = true
	}
	if other.MayGo && !s.MayGo {
		s.MayGo = true
		changed = true
	}
	if other.Unknown && !s.Unknown {
		s.Unknown = true
		changed = true
	}

	return changed
}

// EffectHooks supplies package-specific external call classifiers used by
// interprocedural effect analysis until those classifiers migrate to check.
type EffectHooks struct {
	AtomicEffect        func(obj *types.Func) (reads, writes, ok bool)
	MapEffect           func(callee *mir.ExternalFunc, packagePath string) (reads, writes, ok bool)
	KernelCallEffect    func(callee *mir.ExternalFunc, packagePath string) (writesPacket, ok bool)
	IsKnownExternalPure func(callee *mir.ExternalFunc) bool
}

type effectBuilder struct {
	module   *mir.Module
	function *mir.Func
	resolver mir.RegionResolver
	hooks    EffectHooks
}

// ComputeEffectSummaries computes direct memory effects and closes them over
// the statically known call graph. The result is conservative: unknown calls
// remain explicit, and pointer arguments are never treated as read-only
// without a summary that proves it.
func ComputeEffectSummaries(module *mir.Module, hooks EffectHooks) (map[*mir.Func]mir.EffectSummary, error) {
	if module == nil {
		return nil, diag.Errorf("ruraq: cannot compute effects for a nil IR module")
	}

	direct := make(map[*mir.Func]mir.EffectSummary, len(module.Functions))
	for _, function := range module.Functions {
		builder := effectBuilder{module: module, function: function, hooks: hooks}
		if function.Source != nil {
			builder.resolver.Sizes = function.Source.TypesSizes
		}
		builder.resolver.Module = module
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

	summaries := make(map[*mir.Func]mir.EffectSummary, len(module.Functions))
	for function, summary := range direct {
		summaries[function] = CloneEffectSummary(summary)
	}
	for pass := 0; pass <= len(module.Functions); pass++ {
		changed := false
		for _, function := range module.Functions {
			next := CloneEffectSummary(direct[function])
			for _, edge := range function.Calls {
				if edge.Callee == nil {
					if !knownCallEdgeEffect(module, edge, hooks) {
						next.Unknown = true
					}
					continue
				}
				builder := effectBuilder{module: module, function: function, hooks: hooks}
				if function.Source != nil {
					builder.resolver.Sizes = function.Source.TypesSizes
				}
				builder.resolver.Module = module
				if err := builder.substituteCallEffects(&next, edge, summaries[edge.Callee]); err != nil {
					return nil, err
				}
			}
			if !EqualEffectSummary(summaries[function], next) {
				summaries[function] = next
				changed = true
			}
		}
		if !changed {
			result := make(map[*mir.Func]mir.EffectSummary, len(summaries))
			for function, summary := range summaries {
				function.Effects = CloneEffectSummary(summary)
				appendEffectSummaryProofs(module, function, summary)
				result[function] = CloneEffectSummary(summary)
			}
			return result, nil
		}
	}

	// A non-converging summary indicates an IR or propagation bug. Returning
	// unknown effects preserves safety while the compiler reports the failure.
	return nil, diag.Errorf("ruraq: interprocedural effect analysis did not converge")
}

func appendEffectSummaryProofs(module *mir.Module, function *mir.Func, summary mir.EffectSummary) {
	for _, effects := range []struct {
		mode     mir.MemoryAccessMode
		accesses map[mir.MemoryAccess]struct{}
	}{
		{mode: mir.MemoryRead, accesses: summary.ReadAccesses},
		{mode: mir.MemoryWrite, accesses: summary.WriteAccesses},
	} {
		for _, access := range sortedMemoryAccesses(effects.accesses) {
			origin := effectProofOrigin(access.Region, nil)
			mir.AppendUniqueMemoryProof(module,
				mir.ProofWitness{
					Rule:            mir.ProofMemoryRegion,
					Function:        function.QualifiedName(),
					Position:        function.Pos,
					Subject:         fmt.Sprintf("interprocedural %v through region %d", accessModeName(effects.mode), access.Region.Kind),
					Reason:          fmt.Sprintf("closed effect summary preserves region identity owned by %s", mir.MemoryRegionOwnerName(access.Region)),
					Origin:          origin,
					AccessMode:      effects.mode,
					MemoryAccess:    access,
					HasMemoryAccess: true,
					Target:          "BPF verifier memory model",
				},
			)
			mir.AppendUniqueMemoryProof(module,
				mir.ProofWitness{
					Rule:            mir.ProofMemoryRange,
					Function:        function.QualifiedName(),
					Position:        function.Pos,
					Subject:         fmt.Sprintf("interprocedural %v interval", accessModeName(effects.mode)),
					Reason:          mir.MemoryRangeWitnessReason(access.Range),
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
		mir.AppendUniqueMemoryProof(module, mir.ProofWitness{
			Rule:     mir.ProofMemoryUnknown,
			Function: function.QualifiedName(),
			Position: function.Pos,
			Subject:  "unknown interprocedural memory effect",
			Reason:   "an unresolved call or alias remains conservative and invalidates potentially affected facts",
			Target:   "BPF verifier memory model",
		})
	}
}

func accessModeName(mode mir.MemoryAccessMode) string {
	if mode == mir.MemoryWrite {
		return "write"
	}
	return "read"
}

// NewEffectSummary returns an initialized mir.EffectSummary.
func NewEffectSummary() mir.EffectSummary {
	return newEffectSummary()
}

// AddCallEffects records the direct effects of call into summary.
func AddCallEffects(module *mir.Module, fn *mir.Func, resolver mir.RegionResolver, summary *mir.EffectSummary, call *mir.CallCommon, hooks EffectHooks) error {
	builder := effectBuilder{module: module, function: fn, resolver: resolver, hooks: hooks}
	return builder.addCallEffects(summary, call)
}

func newEffectSummary() mir.EffectSummary {
	return mir.EffectSummary{
		ReadRegions:     make(map[mir.MemoryRegion]struct{}),
		WriteRegions:    make(map[mir.MemoryRegion]struct{}),
		ReadParameters:  make(map[int]struct{}),
		WriteParameters: make(map[int]struct{}),
		ReadCaptures:    make(map[int]struct{}),
		WriteCaptures:   make(map[int]struct{}),
		ReadAccesses:    make(map[mir.MemoryAccess]struct{}),
		WriteAccesses:   make(map[mir.MemoryAccess]struct{}),
	}
}

// CloneEffectSummary returns a deep copy of summary.
func CloneEffectSummary(summary mir.EffectSummary) mir.EffectSummary {
	cloned := newEffectSummary()
	for region := range summary.ReadRegions {
		cloned.ReadRegions[region] = struct{}{}
	}
	for region := range summary.WriteRegions {
		cloned.WriteRegions[region] = struct{}{}
	}
	for index := range summary.ReadParameters {
		cloned.ReadParameters[index] = struct{}{}
	}
	for index := range summary.WriteParameters {
		cloned.WriteParameters[index] = struct{}{}
	}
	for index := range summary.ReadCaptures {
		cloned.ReadCaptures[index] = struct{}{}
	}
	for index := range summary.WriteCaptures {
		cloned.WriteCaptures[index] = struct{}{}
	}
	for access := range summary.ReadAccesses {
		cloned.ReadAccesses[access] = struct{}{}
	}
	for access := range summary.WriteAccesses {
		cloned.WriteAccesses[access] = struct{}{}
	}
	cloned.EscapesValues = summary.EscapesValues
	cloned.MayBlock = summary.MayBlock
	cloned.MayGo = summary.MayGo
	cloned.MayPanic = summary.MayPanic
	cloned.Unknown = summary.Unknown
	return cloned
}

func (builder effectBuilder) addInstructionEffects(summary *mir.EffectSummary, instruction *mir.Inst) error {
	for _, ref := range instruction.Reads {
		addMemoryEffect(summary, ref, false)
	}
	for _, ref := range instruction.Writes {
		addMemoryEffect(summary, ref, true)
	}

	switch instruction.Operation {
	case mir.OpCall:
		if plan, ok := builder.module.BoundedRecursionIR[instruction]; ok && len(plan.Results) != 0 {
			return nil
		}
		return builder.addCallEffects(summary, instruction.Call)
	case mir.OpGo:
		summary.MayGo = true
	case mir.OpSend:
		summary.MayBlock = true
	case mir.OpSelect:
		if instruction.Select != nil && instruction.Select.Blocking {
			summary.MayBlock = true
		}
	case mir.OpPanic:
		summary.MayPanic = true
	case mir.OpUnOp:
		if instruction.Token == token.ARROW {
			summary.MayBlock = true
		}
	case mir.OpBinOp:
		if instruction.Token == token.QUO || instruction.Token == token.REM {
			summary.MayPanic = true
		}
	case mir.OpIndex, mir.OpIndexAddr, mir.OpField, mir.OpFieldAddr:
		// Bounds and nil behavior are represented by proofs in the function
		// analysis; until one is attached, these operations may panic.
		summary.MayPanic = true
	case mir.OpTypeAssert:
		if !instruction.CommaOk {
			summary.MayPanic = true
		}
	case mir.OpReturn:
		for _, resultID := range instruction.Args {
			result := builder.function.Value(resultID)
			if result != nil && valueMayCarryReference(result.Type) && builder.referenceEscapes(result) {
				summary.EscapesValues = true
			}
		}
	case mir.OpStore:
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

func (builder effectBuilder) addCallEffects(summary *mir.EffectSummary, call *mir.CallCommon) error {
	if call == nil {
		return nil
	}
	if call.Builtin != "" {
		switch call.Builtin {
		case "copy":
			if len(call.Args) == 2 {
				addMemoryEffect(summary, builder.resolver.Reference(builder.function, call.Args[0]), true)
				addMemoryEffect(summary, builder.resolver.Reference(builder.function, call.Args[1]), false)
			}
		case "clear", "delete", "close":
			if len(call.Args) != 0 {
				addMemoryEffect(summary, builder.resolver.Reference(builder.function, call.Args[0]), true)
			}
		case "append":
			for index, argument := range call.Args {
				addMemoryEffect(summary, builder.resolver.Reference(builder.function, argument), index == 0)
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
			var res mir.CallResolution
			if i < len(call.TargetResolutions) {
				res = call.TargetResolutions[i]
			}
			builder.addExternalCallEffects(summary, call, ext, res)
		}
		return nil
	}
	builder.addExternalCallEffects(summary, call, callee, call.StaticResolution)
	return nil // Interprocedural effects are propagated from mir.CallEdge.
}

func (builder effectBuilder) addExternalCallEffects(summary *mir.EffectSummary, call *mir.CallCommon, callee *mir.ExternalFunc, res mir.CallResolution) {
	if callee == nil {
		return
	}
	if res.Contract == mir.ExactContractEnvTelemetry {
		return
	}
	if res.Contract == mir.ExactContractUnsafe && isUnsafeSliceDataExternal(callee) {
		return
	}
	if res.Contract == mir.ExactContractSemanticOp && builder.hooks.AtomicEffect != nil {
		if reads, writes, ok := builder.hooks.AtomicEffect(callee.Object); ok && len(call.Args) != 0 {
			ref := builder.resolver.Reference(builder.function, call.Args[0])
			if reads {
				addMemoryEffect(summary, ref, false)
			}
			if writes {
				addMemoryEffect(summary, ref, true)
			}
			return
		}
	}
	if res.Contract == mir.ExactContractCompilerIntrinsic {
		if builder.hooks.MapEffect != nil {
			if reads, writes, ok := builder.hooks.MapEffect(callee, builder.module.SourcePackagePath); ok {
				if len(call.Args) != 0 {
					ref := builder.resolver.Reference(builder.function, call.Args[0])
					if writes {
						addMemoryEffect(summary, ref, true)
					}
					if reads {
						addMemoryEffect(summary, ref, false)
					}
				}
				return
			}
		}
		if builder.hooks.KernelCallEffect != nil {
			if writesPacket, registered := builder.hooks.KernelCallEffect(callee, builder.module.SourcePackagePath); registered && writesPacket {
				summary.WriteRegions[mir.MemoryRegion{Kind: mir.RegionPacket}] = struct{}{}
				return
			}
		}
	}
}

func (builder effectBuilder) substituteCallEffects(destination *mir.EffectSummary, edge *mir.CallEdge, source mir.EffectSummary) error {
	mergeRegionEffects(destination, source)
	addCallAccessEffects(destination, edge, source, builder.resolver)
	for index := range source.ReadParameters {
		if hasParameterAccess(source.ReadAccesses, mir.RegionBorrowed, index) {
			continue
		}
		if index >= len(edge.Arguments) {
			destination.Unknown = true
			continue
		}
		ref := builder.resolver.Reference(builder.function, edge.Arguments[index])
		addMemoryEffect(destination, ref, false)
	}
	for index := range source.WriteParameters {
		if hasParameterAccess(source.WriteAccesses, mir.RegionBorrowed, index) {
			continue
		}
		if index >= len(edge.Arguments) {
			destination.Unknown = true
			continue
		}
		ref := builder.resolver.Reference(builder.function, edge.Arguments[index])
		addMemoryEffect(destination, ref, true)
	}
	for index := range source.ReadCaptures {
		if hasParameterAccess(source.ReadAccesses, mir.RegionCaptured, index) {
			continue
		}
		if index >= len(edge.Captures) {
			destination.Unknown = true
			continue
		}
		ref := builder.resolver.Reference(builder.function, edge.Captures[index])
		addMemoryEffect(destination, ref, false)
	}
	for index := range source.WriteCaptures {
		if hasParameterAccess(source.WriteAccesses, mir.RegionCaptured, index) {
			continue
		}
		if index >= len(edge.Captures) {
			destination.Unknown = true
			continue
		}
		ref := builder.resolver.Reference(builder.function, edge.Captures[index])
		addMemoryEffect(destination, ref, true)
	}
	return nil
}

func hasParameterAccess(accesses map[mir.MemoryAccess]struct{}, kind mir.RegionKind, index int) bool {
	for access := range accesses {
		switch kind {
		case mir.RegionBorrowed:
			if access.Region.Kind == kind && access.Region.ParameterIndex == index {
				return true
			}
		case mir.RegionCaptured:
			if access.Region.Kind == kind && access.Region.CaptureIndex == index {
				return true
			}
		}
	}
	return false
}

func addMemoryEffect(summary *mir.EffectSummary, ref mir.MemoryRef, write bool) {
	if ref.Unknown || len(ref.Regions) == 0 {
		summary.Unknown = true
		return
	}
	for _, region := range ref.Regions {
		access := mir.MemoryAccess{Region: region, Range: ref.Range}
		if write {
			summary.WriteAccesses[access] = struct{}{}
		} else {
			summary.ReadAccesses[access] = struct{}{}
		}
		switch region.Kind {
		case mir.RegionBorrowed:
			if write {
				summary.WriteParameters[region.ParameterIndex] = struct{}{}
			} else {
				summary.ReadParameters[region.ParameterIndex] = struct{}{}
			}
		case mir.RegionCaptured:
			if write {
				summary.WriteCaptures[region.CaptureIndex] = struct{}{}
			} else {
				summary.ReadCaptures[region.CaptureIndex] = struct{}{}
			}
		case mir.RegionUnknown:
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

func mergeRegionEffects(destination *mir.EffectSummary, source mir.EffectSummary) {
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

func addCallAccessEffects(destination *mir.EffectSummary, edge *mir.CallEdge, source mir.EffectSummary, resolver mir.RegionResolver) {
	for _, access := range sortedMemoryAccesses(source.ReadAccesses) {
		addCallAccessEffect(destination, edge, access, false, resolver)
	}
	for _, access := range sortedMemoryAccesses(source.WriteAccesses) {
		addCallAccessEffect(destination, edge, access, true, resolver)
	}
}

func addCallAccessEffect(destination *mir.EffectSummary, edge *mir.CallEdge, access mir.MemoryAccess, write bool, resolver mir.RegionResolver) {
	var value *mir.Value
	switch access.Region.Kind {
	case mir.RegionBorrowed:
		if access.Region.ParameterIndex < 0 || access.Region.ParameterIndex >= len(edge.Arguments) {
			destination.Unknown = true
			return
		}
		value = edge.Caller.Value(edge.Arguments[access.Region.ParameterIndex])
	case mir.RegionCaptured:
		if access.Region.CaptureIndex < 0 || access.Region.CaptureIndex >= len(edge.Captures) {
			destination.Unknown = true
			return
		}
		value = edge.Caller.Value(edge.Captures[access.Region.CaptureIndex])
	case mir.RegionStack, mir.RegionScratchpad, mir.RegionSliceBacking, mir.RegionLocalMap:
		// These regions are owned by the callee and cannot alias caller storage.
		return
	default:
		if write {
			destination.WriteAccesses[access] = struct{}{}
		} else {
			destination.ReadAccesses[access] = struct{}{}
		}
		appendCallAccessProofs(resolver.Module, edge, mir.MemoryRegionOwnerValue(access.Region), access, write)
		return
	}
	if value == nil {
		destination.Unknown = true
		return
	}
	ref := resolver.Reference(edge.Caller, value.ID)
	if ref.Unknown || len(ref.Regions) == 0 {
		destination.Unknown = true
		mir.AppendUniqueMemoryProof(resolver.Module, mir.ProofWitness{
			Rule:       mir.ProofMemoryUnknown,
			Function:   edge.Caller.QualifiedName(),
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
		mapped := mir.MemoryAccess{Region: region, Range: accessRange}
		if write {
			destination.WriteAccesses[mapped] = struct{}{}
		} else {
			destination.ReadAccesses[mapped] = struct{}{}
		}
		appendCallAccessProofs(resolver.Module, edge, value, mapped, write)
	}
}

func appendCallAccessProofs(module *mir.Module, edge *mir.CallEdge, origin *mir.Value, access mir.MemoryAccess, write bool) {
	if module == nil || edge == nil || edge.Caller == nil {
		return
	}
	mode := memoryAccessMode(write)
	modeName := accessModeName(mode)
	target := edge.TargetName
	if target == "" && edge.Callee != nil {
		target = edge.Callee.QualifiedName()
	}
	base := mir.ProofWitness{
		Function:        edge.Caller.QualifiedName(),
		Position:        edge.Position,
		Origin:          origin,
		AccessMode:      mode,
		MemoryAccess:    access,
		HasMemoryAccess: true,
		Target:          "BPF verifier memory model",
	}
	regionProof := base
	regionProof.Rule = mir.ProofMemoryRegion
	regionProof.Subject = fmt.Sprintf("call to %s substitutes %s region %d", target, modeName, access.Region.Kind)
	regionProof.Reason = fmt.Sprintf("callee effect is mapped to region owned by %s at this call site", mir.MemoryRegionOwnerName(access.Region))
	mir.AppendUniqueMemoryProof(module, regionProof)
	rangeProof := base
	rangeProof.Rule = mir.ProofMemoryRange
	rangeProof.Subject = fmt.Sprintf("call to %s substitutes %s byte range", target, modeName)
	rangeProof.Reason = mir.MemoryRangeWitnessReason(access.Range)
	mir.AppendUniqueMemoryProof(module, rangeProof)
}

func memoryAccessMode(write bool) mir.MemoryAccessMode {
	if write {
		return mir.MemoryWrite
	}
	return mir.MemoryRead
}

func sortedMemoryAccesses(accesses map[mir.MemoryAccess]struct{}) []mir.MemoryAccess {
	result := make([]mir.MemoryAccess, 0, len(accesses))
	for access := range accesses {
		result = append(result, access)
	}
	sort.Slice(result, func(i, j int) bool { return memoryAccessLess(result[i], result[j]) })
	return result
}

func memoryAccessLess(left, right mir.MemoryAccess) bool {
	leftRegion, rightRegion := left.Region, right.Region
	if leftRegion.Kind != rightRegion.Kind {
		return leftRegion.Kind < rightRegion.Kind
	}
	leftFunction, rightFunction := "", ""
	if leftRegion.Function != nil {
		leftFunction = leftRegion.Function.QualifiedName()
	}
	if rightRegion.Function != nil {
		rightFunction = rightRegion.Function.QualifiedName()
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
	leftName, rightName := mir.MemoryRegionOwnerName(leftRegion), mir.MemoryRegionOwnerName(rightRegion)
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

func memoryRegionOwnerPosition(region mir.MemoryRegion) token.Pos {
	if region.FunctionIR != nil && region.OwnerID != mir.NoValue {
		if value := region.FunctionIR.Value(region.OwnerID); value != nil {
			return value.Pos
		}
	}
	if owner, ok := region.Owner.(interface{ Pos() token.Pos }); ok {
		return owner.Pos()
	}
	return token.NoPos
}

func memoryRegionOwnerString(region mir.MemoryRegion) string {
	if region.FunctionIR != nil && region.OwnerID != mir.NoValue {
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

func effectProofOrigin(region mir.MemoryRegion, fallback *mir.Value) *mir.Value {
	if value := mir.MemoryRegionOwnerValue(region); value != nil {
		return value
	}
	return fallback
}

func composeMemoryRanges(base, nested mir.MemoryAccessRange) mir.MemoryAccessRange {
	const maxInt64 = int64(^uint64(0) >> 1)
	if !base.OffsetKnown || !nested.OffsetKnown || nested.Offset < 0 || base.Offset < 0 || nested.Offset > maxInt64-base.Offset {
		return mir.MemoryAccessRange{}
	}
	if base.SizeKnown {
		if base.Size < 0 || nested.Offset > base.Size {
			return mir.MemoryAccessRange{}
		}
		remaining := base.Size - nested.Offset
		if nested.SizeKnown && (nested.Size < 0 || nested.Size > remaining) {
			return mir.MemoryAccessRange{}
		}
	}
	combined := nested
	combined.Offset += base.Offset
	if nested.ToEnd && base.SizeKnown {
		remaining := base.Size - nested.Offset
		if remaining < 0 {
			return mir.MemoryAccessRange{}
		}
		combined.Size = remaining
		combined.SizeKnown = true
		combined.ToEnd = false
	} else if !nested.SizeKnown && !nested.ToEnd && base.SizeKnown {
		combined.Size = base.Size - nested.Offset
		if combined.Size < 0 {
			return mir.MemoryAccessRange{}
		}
		combined.SizeKnown = true
		combined.ToEnd = false
	}
	return combined
}

// EqualEffectSummary reports whether two interprocedural effect summaries are identical.
func EqualEffectSummary(left, right mir.EffectSummary) bool {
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

func knownCallEdgeEffect(module *mir.Module, edge *mir.CallEdge, hooks EffectHooks) bool {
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
	if common.StaticResolution.Contract == mir.ExactContractEnvTelemetry {
		return true
	}
	function := common.StaticExt
	if function == nil {
		return false
	}
	if mir.IsEnvTelemetrySignature(function.PkgPath, function.Signature) {
		return true
	}
	if isSupportedTimeCallIR(function) {
		return true
	}
	if hooks.IsKnownExternalPure != nil && hooks.IsKnownExternalPure(function) {
		return true
	}
	if hooks.MapEffect != nil {
		if _, _, supported := hooks.MapEffect(function, module.SourcePackagePath); supported {
			return true
		}
	}
	if hooks.KernelCallEffect != nil {
		if _, supported := hooks.KernelCallEffect(function, module.SourcePackagePath); supported {
			return true
		}
	}
	return function.PkgPath == module.SourcePackagePath && function.Object != nil && function.Object.Pkg() != nil && function.Object.Pkg().Path() == module.SourcePackagePath
}

func isUnsafeSliceDataExternal(function *mir.ExternalFunc) bool {
	if function == nil || function.PkgPath != "unsafe" || function.Name != "SliceData" || function.Signature == nil {
		return false
	}
	signature := function.Signature
	return signature.Recv() == nil && signature.Params().Len() == 1 && signature.Results().Len() == 1
}

func isSupportedTimeCallIR(function *mir.ExternalFunc) bool {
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

func (builder effectBuilder) referenceEscapes(value *mir.Value) bool {
	if value == nil {
		return false
	}
	ref := builder.resolver.Reference(builder.function, value.ID)
	for _, region := range ref.Regions {
		if region.Kind == mir.RegionStack || region.Kind == mir.RegionScratchpad || region.Kind == mir.RegionSliceBacking || region.Kind == mir.RegionLocalMap || region.Kind == mir.RegionChannel {
			return true
		}
	}
	return ref.Unknown && valueMayCarryReference(value.Type)
}

func (builder effectBuilder) valueMayEscapeThrough(address *mir.Value) bool {
	if address == nil {
		return false
	}
	ref := builder.resolver.Reference(builder.function, address.ID)
	for _, region := range ref.Regions {
		if region.Kind == mir.RegionGlobal || region.Kind == mir.RegionMapValue || region.Kind == mir.RegionBorrowed {
			return true
		}
	}
	return ref.Unknown
}

func isErrorType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	errObj := types.Universe.Lookup("error")
	if errObj == nil {
		return false
	}
	return types.Identical(types.Unalias(typ), errObj.Type())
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

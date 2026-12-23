// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"maps"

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

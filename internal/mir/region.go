// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package mir defines the middle-end intermediate representation descriptors
// shared across analysis, layout validation, kernel-call metadata, and lowering.
// It has no dependencies on go/packages or go/ssa.
package mir

import (
	"go/token"
	"go/types"

	"ruraq.dev/internal/isa"
)

// RegionKind identifies a storage lifetime or kernel-owned storage class.
type RegionKind uint8

const (
	RegionUnknown RegionKind = iota
	RegionStack
	RegionBorrowed
	RegionCaptured
	RegionGlobal
	RegionMapValue
	RegionLocalMap
	RegionChannel
	RegionSliceBacking
	RegionRegister
	RegionRodata
	RegionGlobalData
	RegionGlobalBSS
	RegionPacket
	RegionScratchpad
	RegionPacketRO
	RegionPacketRW
	RegionContext
	RegionOwnedObject
	RegionArena
	RegionKernel
)

// MemoryLifetimeKind identifies how long storage can remain valid. It is
// compiler metadata; it is never materialized as a runtime tag.
type MemoryLifetimeKind uint8

const (
	LifetimeUnknown MemoryLifetimeKind = iota
	LifetimeInstruction
	LifetimeFunction
	LifetimeBorrowed
	LifetimeCapture
	LifetimeProgram
	LifetimeMapValue
	LifetimeCallback
	LifetimeOwnedObject
)

// MemoryAccessMode classifies whether a memory access reads or writes storage.
type MemoryAccessMode uint8

const (
	MemoryRead MemoryAccessMode = iota + 1
	MemoryWrite
)

// MemoryOwner identifies the declaration or IR value that owns a memory region.
type MemoryOwner interface {
	Name() string
	Pos() token.Pos
	String() string
}

// MemoryLifetime records the owner whose lifetime bounds a memory reference.
type MemoryLifetime struct {
	Kind    MemoryLifetimeKind
	Owner   any
	OwnerID ValueID
}

// MemoryRegion is one possible backing object for a memory reference.
type MemoryRegion struct {
	Kind           RegionKind
	Owner          MemoryOwner
	OwnerID        ValueID
	ParameterIndex int
	CaptureIndex   int
	Trusted        bool
}

// MemoryAccessRange describes a byte interval relative to one region. ToEnd
// represents a slice access whose upper bound is the slice's runtime length.
// An unknown start or extent must be treated conservatively by consumers.
type MemoryAccessRange struct {
	Offset      int64
	Size        int64
	OffsetKnown bool
	SizeKnown   bool
	ToEnd       bool
	Align       uint8
}

// MemoryRef describes a typed access that may refer to one or more regions.
// An empty region set or Unknown=true means the analysis must assume aliases.
type MemoryRef struct {
	Origin       any
	OriginID     ValueID
	Regions      []MemoryRegion
	PointerClass isa.VerifierPointerClass
	Type         types.Type
	ValueType    types.Type
	Size         int64
	Range        MemoryAccessRange
	Alignment    int64
	Lifetime     MemoryLifetime
	Mutable      bool
	Nullable     bool
	Unknown      bool
}

// MemoryAccess ties one effect to a concrete region and byte interval.
type MemoryAccess struct {
	Region MemoryRegion
	Range  MemoryAccessRange
}

// MemRegion classifies the 8-region memory provenance lattice used across
// unsafe pointer/slice operations, Store, copy, clear, and subtle.XORBytes.
type MemRegion uint8

const (
	MemUnknown MemRegion = iota
	MemNull
	MemPacket
	MemRodata
	MemData
	MemMapVal
	MemStack
	MemScratch
)

// MemProvenance tracks the backing region, proven byte-offset bounds, total
// backing extent, and read-only status for a pointer, slice, or string value.
type MemProvenance struct {
	Region    MemRegion
	AllocID   int
	MinOff    int64
	MaxOff    int64
	MaxExtent int64
	ReadOnly  bool
}

// CanWriteProvenance reports whether writing width bytes at p is proven
// within bounds of a mutable backing region.
func CanWriteProvenance(p MemProvenance, width int64) bool {
	if p.ReadOnly || width < 0 || p.MinOff < 0 {
		return false
	}
	switch p.Region {
	case MemStack, MemScratch, MemData, MemMapVal:
		return p.MaxExtent > 0 && p.MaxOff+width <= p.MaxExtent
	default:
		return false
	}
}

// CanReadProvenance reports whether reading width bytes at p is proven
// within bounds of a readable backing region.
func CanReadProvenance(p MemProvenance, width int64) bool {
	if width < 0 || p.MinOff < 0 {
		return false
	}
	switch p.Region {
	case MemPacket:
		return true
	case MemStack, MemScratch, MemData, MemRodata, MemMapVal:
		return p.MaxExtent > 0 && p.MaxOff+width <= p.MaxExtent
	default:
		return false
	}
}

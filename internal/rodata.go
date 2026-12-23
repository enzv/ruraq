// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"encoding/binary"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"strings"

	"github.com/cilium/ebpf/asm"
)

const (
	minRodataTableBytes = 16
	maxRodataBlobBytes  = 256 * 1024
)

type rodataKey struct {
	align uint8
	bytes string
}

// rodataBuilder interns read-only constant strings and constant scalar arrays
// into a single naturally aligned, content-addressed .rodata section.
type rodataBuilder struct {
	buf       []byte
	maxAlign  uint64
	offsets   map[rodataKey]uint32
	variables []objectDataVariable
}

func newRodataBuilder(existing *objectDataSection) *rodataBuilder {
	b := &rodataBuilder{
		maxAlign: 1,
		offsets:  make(map[rodataKey]uint32),
	}
	if existing != nil && len(existing.data) > 0 {
		b.buf = append([]byte(nil), existing.data...)
		if existing.align > b.maxAlign {
			b.maxAlign = existing.align
		}
		b.variables = append([]objectDataVariable(nil), existing.variables...)
	}
	return b
}

func (b *rodataBuilder) intern(align uint8, raw []byte) (uint32, error) {
	if align == 0 {
		align = 1
	}
	payload := raw
	if len(payload) == 0 {
		payload = []byte{0}
	}
	key := rodataKey{align: align, bytes: string(payload)}
	if offset, ok := b.offsets[key]; ok {
		return offset, nil
	}
	if rem := len(b.buf) % int(align); rem != 0 {
		b.buf = append(b.buf, make([]byte, int(align)-rem)...)
	}
	if uint64(len(b.buf)) > math.MaxUint32 || uint64(len(b.buf))+uint64(len(payload)) > math.MaxUint32 {
		return 0, FormatError("ruraq: .rodata section exceeds the 32-bit BPF map value limit")
	}
	offset := uint32(len(b.buf))
	b.buf = append(b.buf, payload...)
	if uint64(align) > b.maxAlign {
		b.maxAlign = uint64(align)
	}
	b.offsets[key] = offset
	return offset, nil
}

func (b *rodataBuilder) section() (objectDataSection, bool) {
	if b == nil || len(b.buf) == 0 {
		return objectDataSection{}, false
	}
	return objectDataSection{
		name:      ".rodata",
		data:      b.buf,
		size:      uint64(len(b.buf)),
		align:     b.maxAlign,
		variables: b.variables,
	}, true
}

func rodataScalarElementSize(typ types.Type) (uint8, bool) {
	basic, ok := types.Unalias(typ).Underlying().(*types.Basic)
	if !ok {
		return 0, false
	}
	switch basic.Kind() {
	case types.Int8, types.Uint8:
		return 1, true
	case types.Int16, types.Uint16:
		return 2, true
	case types.Int32, types.Uint32:
		return 4, true
	case types.Int64, types.Uint64:
		return 8, true
	default:
		return 0, false
	}
}

func serializeRodataScalarArray(elemType types.Type, values []int64, byteOrder binary.ByteOrder) ([]byte, uint8, bool) {
	elemSize, ok := rodataScalarElementSize(elemType)
	if !ok {
		return nil, 0, false
	}
	if byteOrder == nil {
		byteOrder = binary.LittleEndian
	}
	out := make([]byte, len(values)*int(elemSize))
	for i, v := range values {
		off := i * int(elemSize)
		switch elemSize {
		case 1:
			out[off] = byte(v)
		case 2:
			byteOrder.PutUint16(out[off:off+2], uint16(v))
		case 4:
			byteOrder.PutUint32(out[off:off+4], uint32(v))
		case 8:
			byteOrder.PutUint64(out[off:off+8], uint64(v))
		}
	}
	return out, elemSize, true
}

type localRodataArray struct {
	offset   uint32
	length   int64
	stride   int64
	elemType types.Type
}

type localRodataPlan struct {
	omitted     map[*InstructionIR]bool
	readAddrs   map[*InstructionIR]localRodataArray
	readIndices map[*InstructionIR]localRodataArray
}

// planLocalRodataArraysIR promotes function-local constant-initialized scalar
// arrays ([N]T with N*sizeof(T) >= 16) that are proven immutable into the
// unified .rodata section, omitting stack allocation and init stores.
func planLocalRodataArraysIR(module *ModuleIR, byteOrder binary.ByteOrder, rodata *rodataBuilder) (*localRodataPlan, error) {
	plan := &localRodataPlan{
		omitted:     make(map[*InstructionIR]bool),
		readAddrs:   make(map[*InstructionIR]localRodataArray),
		readIndices: make(map[*InstructionIR]localRodataArray),
	}
	if module == nil || rodata == nil {
		return plan, nil
	}
	for _, fn := range module.Functions {
		if fn == nil {
			continue
		}
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst == nil || inst.Operation != IROpAlloc {
					continue
				}
				ptrType, ok := types.Unalias(inst.Type).Underlying().(*types.Pointer)
				if !ok {
					continue
				}
				arrType, ok := types.Unalias(ptrType.Elem()).Underlying().(*types.Array)
				if !ok || arrType.Len() <= 0 {
					continue
				}
				elemSize, ok := rodataScalarElementSize(arrType.Elem())
				if !ok {
					continue
				}
				totalBytes := arrType.Len() * int64(elemSize)
				if totalBytes < minRodataTableBytes || totalBytes > maxRodataBlobBytes {
					continue
				}
				allocVal := fn.Value(inst.ID)
				if allocVal == nil || len(allocVal.Users) == 0 {
					continue
				}

				values := make([]int64, arrType.Len())
				written := make([]bool, arrType.Len())
				var initBlock *BlockIR
				var zeroStores []*InstructionIR
				var initInstrs []*InstructionIR
				var readInstrs []*InstructionIR
				var readIndexInstrs []*InstructionIR
				var readPoints []*InstructionIR
				var omittedExtra []*InstructionIR
				eligible := true

				// collectPureArrayReads validates that every user of targetAlloc
				// (other than skipStore) is a pure element read, appending read
				// instructions and read points.
				collectPureArrayReads := func(targetAlloc *InstructionIR, skipStore *InstructionIR) bool {
					targetVal := fn.Value(targetAlloc.ID)
					if targetVal == nil {
						return false
					}
					for _, tu := range targetVal.Users {
						if tu == nil {
							return false
						}
						if tu == skipStore {
							continue
						}
						if tu.Operation == IROpUnOp && tu.Token == token.MUL && len(tu.Args) == 1 && tu.Args[0] == targetAlloc.ID {
							lv := fn.Value(tu.ID)
							if lv == nil || len(lv.Users) == 0 {
								return false
							}
							for _, lu := range lv.Users {
								if lu == nil || lu.Operation != IROpIndex || len(lu.Args) != 2 || lu.Args[0] != tu.ID {
									return false
								}
								readIndexInstrs = append(readIndexInstrs, lu)
							}
							readPoints = append(readPoints, tu)
							omittedExtra = append(omittedExtra, tu)
							continue
						}
						if tu.Operation != IROpIndexAddr || len(tu.Args) != 2 || tu.Args[0] != targetAlloc.ID {
							return false
						}
						av := fn.Value(tu.ID)
						if av == nil || len(av.Users) == 0 {
							return false
						}
						for _, au := range av.Users {
							if au == nil || au.Operation != IROpUnOp || au.Token != token.MUL ||
								len(au.Args) != 1 || au.Args[0] != tu.ID {
								return false
							}
							readPoints = append(readPoints, au)
						}
						readPoints = append(readPoints, tu)
						readInstrs = append(readInstrs, tu)
					}
					return true
				}

				for _, user := range allocVal.Users {
					if user == nil {
						eligible = false
						break
					}
					// Pattern 0: zero-initialization store (*alloc = [N]T{}) emitted by
					// go/ssa for composite literals in non-entry blocks.
					if user.Operation == IROpStore && len(user.Args) == 2 && user.Args[0] == inst.ID {
						val := fn.Value(user.Args[1])
						if val == nil || !val.IsConst() || val.Const != nil || user.Block == nil {
							eligible = false
							break
						}
						if initBlock == nil {
							initBlock = user.Block
						} else if initBlock != user.Block {
							eligible = false
							break
						}
						zeroStores = append(zeroStores, user)
						initInstrs = append(initInstrs, user)
						continue
					}
					// Pattern 1: value load (*alloc) used by IROpIndex(val, idx)
					// and/or copied into an immutable local var via IROpStore(destAlloc, val).
					if user.Operation == IROpUnOp && user.Token == token.MUL && len(user.Args) == 1 && user.Args[0] == inst.ID {
						loadVal := fn.Value(user.ID)
						if loadVal == nil || len(loadVal.Users) == 0 {
							eligible = false
							break
						}
						for _, loadUser := range loadVal.Users {
							if loadUser == nil {
								eligible = false
								break
							}
							if loadUser.Operation == IROpIndex && len(loadUser.Args) == 2 && loadUser.Args[0] == user.ID {
								readIndexInstrs = append(readIndexInstrs, loadUser)
								readPoints = append(readPoints, user)
								continue
							}
							if loadUser.Operation == IROpStore && len(loadUser.Args) == 2 && loadUser.Args[1] == user.ID {
								destVal := fn.Value(loadUser.Args[0])
								if destVal == nil || destVal.Def == nil || destVal.Def.Operation != IROpAlloc ||
									destVal.Def == inst || !types.Identical(types.Unalias(destVal.Type), types.Unalias(inst.Type)) {
									eligible = false
									break
								}
								if !collectPureArrayReads(destVal.Def, loadUser) {
									eligible = false
									break
								}
								if initBlock != nil && loadUser.Block != initBlock && !initBlock.Dominates(loadUser.Block) {
									eligible = false
									break
								}
								readPoints = append(readPoints, user)
								omittedExtra = append(omittedExtra, destVal.Def, loadUser)
								continue
							}
							eligible = false
							break
						}
						if !eligible {
							break
						}
						omittedExtra = append(omittedExtra, user)
						continue
					}
					// Pattern 2: IndexAddr(alloc, idx) for init store or pure element load.
					if user.Operation != IROpIndexAddr || len(user.Args) != 2 || user.Args[0] != inst.ID {
						eligible = false
						break
					}
					addrVal := fn.Value(user.ID)
					if addrVal == nil || len(addrVal.Users) == 0 {
						eligible = false
						break
					}
					// Check if this IndexAddr is an init store: single store of
					// a compile-time constant at a constant index in one init block.
					if len(addrVal.Users) == 1 && addrVal.Users[0] != nil &&
						addrVal.Users[0].Operation == IROpStore && len(addrVal.Users[0].Args) == 2 &&
						addrVal.Users[0].Args[0] == user.ID {
						store := addrVal.Users[0]
						if user.Block == nil || store.Block != user.Block {
							eligible = false
							break
						}
						if initBlock == nil {
							initBlock = store.Block
						} else if initBlock != store.Block {
							eligible = false
							break
						}
						idx, idxConst := constantInt64IR(fn, user.Args[1])
						val, valConst := constantInt64IR(fn, store.Args[1])
						if !idxConst || !valConst || idx < 0 || idx >= arrType.Len() || written[idx] {
							eligible = false
							break
						}
						written[idx] = true
						values[idx] = val
						initInstrs = append(initInstrs, user, store)
						continue
					}
					// Otherwise every user of this IndexAddr MUST be a pure load.
					for _, addrUser := range addrVal.Users {
						if addrUser == nil || addrUser.Operation != IROpUnOp || addrUser.Token != token.MUL ||
							len(addrUser.Args) != 1 || addrUser.Args[0] != user.ID {
							eligible = false
							break
						}
						readPoints = append(readPoints, addrUser)
					}
					if !eligible {
						break
					}
					readPoints = append(readPoints, user)
					readInstrs = append(readInstrs, user)
				}
				if !eligible || (len(readInstrs) == 0 && len(readIndexInstrs) == 0) {
					continue
				}
				// Verify every init store strictly precedes every read:
				// initBlock must dominate every read's block, and within
				// initBlock all init stores must precede all reads.
				if initBlock != nil {
					initPos := make(map[*InstructionIR]int, len(initBlock.Instructions))
					for pos, bi := range initBlock.Instructions {
						initPos[bi] = pos
					}
					maxZeroPos := -1
					for _, zs := range zeroStores {
						if p, ok := initPos[zs]; ok && p > maxZeroPos {
							maxZeroPos = p
						}
					}
					maxInitPos := -1
					minElemInitPos := math.MaxInt
					for _, initInst := range initInstrs {
						p, ok := initPos[initInst]
						if !ok {
							continue
						}
						if p > maxInitPos {
							maxInitPos = p
						}
						isZero := false
						for _, zs := range zeroStores {
							if zs == initInst {
								isZero = true
								break
							}
						}
						if !isZero && p < minElemInitPos {
							minElemInitPos = p
						}
					}
					if maxZeroPos >= 0 && minElemInitPos <= maxZeroPos {
						eligible = false
					}
					for _, rp := range readPoints {
						if rp == nil || rp.Block == nil {
							eligible = false
							break
						}
						if rp.Block == initBlock {
							if p, ok := initPos[rp]; !ok || p <= maxInitPos {
								eligible = false
								break
							}
						} else if !initBlock.Dominates(rp.Block) {
							eligible = false
							break
						}
					}
					if !eligible {
						continue
					}
				}
				raw, align, ok := serializeRodataScalarArray(arrType.Elem(), values, byteOrder)
				if !ok {
					continue
				}
				offset, err := rodata.intern(align, raw)
				if err != nil {
					return nil, err
				}
				plan.omitted[inst] = true
				for _, initInst := range initInstrs {
					plan.omitted[initInst] = true
				}
				for _, extraInst := range omittedExtra {
					plan.omitted[extraInst] = true
				}
				entry := localRodataArray{
					offset:   offset,
					length:   arrType.Len(),
					stride:   int64(elemSize),
					elemType: arrType.Elem(),
				}
				for _, readAddr := range readInstrs {
					plan.readAddrs[readAddr] = entry
				}
				for _, readIdx := range readIndexInstrs {
					plan.readIndices[readIdx] = entry
				}
			}
		}
	}
	return plan, nil
}

// globalRodataArrayForIndexAddr returns the .rodata table metadata if address
// indexes a package-level immutable scalar array stored in .rodata (size >= 16)
// and every user of address is a direct load (IROpUnOp MUL).
func (b *backend) globalRodataArrayForIndexAddr(address *InstructionIR) (localRodataArray, bool) {
	if b == nil || b.globals == nil || b.irFunction == nil || address == nil ||
		address.Operation != IROpIndexAddr || len(address.Args) != 2 {
		return localRodataArray{}, false
	}
	base := b.irFunction.Value(address.Args[0])
	if base == nil || base.Kind != ValGlobal || base.Global == nil {
		return localRodataArray{}, false
	}
	loc, found := b.globals.addressIR(base.Global)
	if !found || loc.section != ".rodata" || loc.offset < 0 || loc.offset > math.MaxUint32 {
		return localRodataArray{}, false
	}
	ptrType, ok := types.Unalias(base.Type).Underlying().(*types.Pointer)
	if !ok {
		return localRodataArray{}, false
	}
	arrType, ok := types.Unalias(ptrType.Elem()).Underlying().(*types.Array)
	if !ok || arrType.Len() <= 0 {
		return localRodataArray{}, false
	}
	elemSize, ok := rodataScalarElementSize(arrType.Elem())
	if !ok || arrType.Len()*int64(elemSize) < minRodataTableBytes {
		return localRodataArray{}, false
	}
	addrVal := b.irFunction.Value(address.ID)
	if addrVal == nil || len(addrVal.Users) == 0 {
		return localRodataArray{}, false
	}
	for _, user := range addrVal.Users {
		if user == nil || user.Operation != IROpUnOp || user.Token != token.MUL ||
			len(user.Args) != 1 || user.Args[0] != address.ID {
			return localRodataArray{}, false
		}
	}
	return localRodataArray{
		offset:   uint32(loc.offset),
		length:   arrType.Len(),
		stride:   int64(elemSize),
		elemType: arrType.Elem(),
	}, true
}

// rodataStructPtrGlobalForValueIR returns the global and metadata when val is a
// load (*global) of an immutable package-level struct pointer stored in .rodata,
// or a constant-indexed element of an immutable []*Struct .rodata slice.
func rodataStructPtrGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataStructPtrInfo, bool) {
	if fn == nil || val == nil || globals == nil || (len(globals.rodataStructPtrsIR) == 0 && len(globals.rodataStructPtrSlicesIR) == 0) {
		return nil, rodataStructPtrInfo{}, false
	}
	if val.Def == nil || val.Def.Operation != IROpUnOp || val.Def.Token != token.MUL || len(val.Def.Args) != 1 {
		return nil, rodataStructPtrInfo{}, false
	}
	op := fn.Value(val.Def.Args[0])
	if op == nil {
		return nil, rodataStructPtrInfo{}, false
	}
	if op.Kind == ValGlobal && op.Global != nil {
		info, ok := globals.rodataStructPtrsIR[op.Global]
		if !ok {
			return nil, rodataStructPtrInfo{}, false
		}
		return op.Global, info, true
	}
	if op.Def != nil && op.Def.Operation == IROpIndexAddr && len(op.Def.Args) == 2 {
		g, sliceInfo, ok := rodataStructPtrSliceGlobalForValueIR(fn, fn.Value(op.Def.Args[0]), globals)
		if !ok {
			return nil, rodataStructPtrInfo{}, false
		}
		idx, ok := rodataConstantInt64IR(fn, fn.Value(op.Def.Args[1]), globals)
		if !ok || idx < 0 || int(idx) >= len(sliceInfo.elems) {
			return nil, rodataStructPtrInfo{}, false
		}
		return g, sliceInfo.elems[idx], true
	}
	return nil, rodataStructPtrInfo{}, false
}

// rodataStructPtrSliceGlobalForValueIR returns the global and metadata when val
// is a load (*global) of an immutable package-level []*Struct slice stored in
// .rodata, or a constant subslice thereof.
func rodataStructPtrSliceGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataStructPtrSliceInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.rodataStructPtrSlicesIR) == 0 || val.Def == nil {
		return nil, rodataStructPtrSliceInfo{}, false
	}
	if val.Def.Operation == IROpSlice && len(val.Def.Args) >= 1 {
		g, baseInfo, ok := rodataStructPtrSliceGlobalForValueIR(fn, fn.Value(val.Def.Args[0]), globals)
		if !ok {
			return nil, rodataStructPtrSliceInfo{}, false
		}
		lo := int64(0)
		if len(val.Def.Args) >= 2 && val.Def.Args[1] != NoValue {
			v, ok := rodataConstantInt64IR(fn, fn.Value(val.Def.Args[1]), globals)
			if !ok || v < 0 || v > int64(len(baseInfo.elems)) {
				return nil, rodataStructPtrSliceInfo{}, false
			}
			lo = v
		}
		hi := int64(len(baseInfo.elems))
		if len(val.Def.Args) >= 3 && val.Def.Args[2] != NoValue {
			v, ok := rodataConstantInt64IR(fn, fn.Value(val.Def.Args[2]), globals)
			if !ok || v < lo || v > int64(len(baseInfo.elems)) {
				return nil, rodataStructPtrSliceInfo{}, false
			}
			hi = v
		}
		return g, rodataStructPtrSliceInfo{
			elemType: baseInfo.elemType,
			elems:    baseInfo.elems[lo:hi],
		}, true
	}
	if val.Def.Operation != IROpUnOp || val.Def.Token != token.MUL || len(val.Def.Args) != 1 {
		return nil, rodataStructPtrSliceInfo{}, false
	}
	op := fn.Value(val.Def.Args[0])
	if op == nil || op.Kind != ValGlobal || op.Global == nil {
		return nil, rodataStructPtrSliceInfo{}, false
	}
	info, ok := globals.rodataStructPtrSlicesIR[op.Global]
	if !ok {
		return nil, rodataStructPtrSliceInfo{}, false
	}
	return op.Global, info, true
}

// rodataStringSliceGlobalForValueIR returns the global and metadata when val is
// a load (*global) of an immutable package-level []string slice stored in
// .rodata, or a constant subslice thereof.
func rodataStringSliceGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataStringSliceInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.rodataStringSlicesIR) == 0 || val.Def == nil {
		return nil, rodataStringSliceInfo{}, false
	}
	if val.Def.Operation == IROpSlice && len(val.Def.Args) >= 1 {
		g, baseInfo, ok := rodataStringSliceGlobalForValueIR(fn, fn.Value(val.Def.Args[0]), globals)
		if !ok {
			return nil, rodataStringSliceInfo{}, false
		}
		lo := int64(0)
		if len(val.Def.Args) >= 2 && val.Def.Args[1] != NoValue {
			v, ok := rodataConstantInt64IR(fn, fn.Value(val.Def.Args[1]), globals)
			if !ok || v < 0 || v > int64(len(baseInfo.elems)) {
				return nil, rodataStringSliceInfo{}, false
			}
			lo = v
		}
		hi := int64(len(baseInfo.elems))
		if len(val.Def.Args) >= 3 && val.Def.Args[2] != NoValue {
			v, ok := rodataConstantInt64IR(fn, fn.Value(val.Def.Args[2]), globals)
			if !ok || v < lo || v > int64(len(baseInfo.elems)) {
				return nil, rodataStringSliceInfo{}, false
			}
			hi = v
		}
		return g, rodataStringSliceInfo{
			elemType: baseInfo.elemType,
			elems:    baseInfo.elems[lo:hi],
		}, true
	}
	if val.Def.Operation != IROpUnOp || val.Def.Token != token.MUL || len(val.Def.Args) != 1 {
		return nil, rodataStringSliceInfo{}, false
	}
	op := fn.Value(val.Def.Args[0])
	if op == nil || op.Kind != ValGlobal || op.Global == nil {
		return nil, rodataStringSliceInfo{}, false
	}
	info, ok := globals.rodataStringSlicesIR[op.Global]
	if !ok {
		return nil, rodataStringSliceInfo{}, false
	}
	return op.Global, info, true
}

// rodataStructValGlobalForValueIR returns the global and metadata when val is
// an immutable package-level struct value (or its address) stored in .rodata.
func rodataStructValGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataStructValInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.rodataStructValsIR) == 0 {
		return nil, rodataStructValInfo{}, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		info, ok := globals.rodataStructValsIR[val.Global]
		if ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == IROpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			info, ok := globals.rodataStructValsIR[op.Global]
			if ok {
				return op.Global, info, true
			}
		}
	}
	return nil, rodataStructValInfo{}, false
}

// rodataStructValFieldPtrForValueIR returns the canonical .rodata pointer field
// metadata when val loads a *T pointer field from an immutable .rodata struct
// value global (preserving Go pointer identity across distinct &T{...} literals).
func rodataStructValFieldPtrForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (rodataStructPtrFieldInfo, bool) {
	if fn == nil || val == nil || val.Def == nil || globals == nil || len(globals.rodataStructValsIR) == 0 {
		return rodataStructPtrFieldInfo{}, false
	}
	if val.Def.Operation == IROpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		fa := fn.Value(val.Def.Args[0])
		if fa != nil && fa.Def != nil && fa.Def.Operation == IROpFieldAddr && len(fa.Def.Args) == 1 {
			if _, info, ok := rodataStructValGlobalForValueIR(fn, fn.Value(fa.Def.Args[0]), globals); ok {
				pf, ok := info.ptrFields[fa.Def.FieldIdx]
				return pf, ok
			}
		}
	}
	if val.Def.Operation == IROpField && len(val.Def.Args) == 1 {
		if _, info, ok := rodataStructValGlobalForValueIR(fn, fn.Value(val.Def.Args[0]), globals); ok {
			pf, ok := info.ptrFields[val.Def.FieldIdx]
			return pf, ok
		}
	}
	return rodataStructPtrFieldInfo{}, false
}

// rodataUniqueHandleGlobalForValueIR returns the global and canonical .rodata
// handle metadata when val is a load (*global) of an immutable unique.Handle[T].
func rodataUniqueHandleGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataUniqueHandleInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.rodataUniqueHandlesIR) == 0 {
		return nil, rodataUniqueHandleInfo{}, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		info, ok := globals.rodataUniqueHandlesIR[val.Global]
		if ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == IROpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			info, ok := globals.rodataUniqueHandlesIR[op.Global]
			if ok {
				return op.Global, info, true
			}
		}
	}
	return nil, rodataUniqueHandleInfo{}, false
}

// rodataStructPtrScalarFieldForValueIR returns the compile-time constant value
// when val loads a scalar field of an immutable .rodata struct pointer global.
func rodataStructPtrScalarFieldForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (constant.Value, bool) {
	if fn == nil || val == nil || globals == nil || (len(globals.rodataStructPtrsIR) == 0 && len(globals.rodataStructPtrSlicesIR) == 0) {
		return nil, false
	}
	if val.Def == nil || val.Def.Operation != IROpUnOp || val.Def.Token != token.MUL || len(val.Def.Args) != 1 {
		return nil, false
	}
	fa := fn.Value(val.Def.Args[0])
	if fa == nil || fa.Def == nil || fa.Def.Operation != IROpFieldAddr || len(fa.Def.Args) != 1 {
		return nil, false
	}
	_, spInfo, ok := rodataStructPtrGlobalForValueIR(fn, fn.Value(fa.Def.Args[0]), globals)
	if !ok {
		return nil, false
	}
	cv, ok := spInfo.scalarFields[fa.Def.FieldIdx]
	return cv, ok
}

func rodataConstantInt64IR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (int64, bool) {
	if v, ok := constantInt64ValueIR(val); ok {
		return v, true
	}
	if cv, ok := rodataStructPtrScalarFieldForValueIR(fn, val, globals); ok && cv != nil && cv.Kind() == constant.Int {
		if v, ok := constant.Int64Val(cv); ok {
			return v, true
		}
	}
	return 0, false
}

// rodataSliceGlobalForValueIR returns the global and metadata when val is a
// load (*global) of an immutable package-level slice stored in .rodata, a slice
// field loaded from an immutable .rodata struct pointer, or a constant subslice
// of either.
func rodataSliceGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataSliceInfo, bool) {
	if fn == nil || val == nil || globals == nil || (len(globals.rodataSlicesIR) == 0 && len(globals.rodataStructPtrsIR) == 0 && len(globals.rodataStructPtrSlicesIR) == 0) {
		return nil, rodataSliceInfo{}, false
	}
	if val.Def == nil {
		return nil, rodataSliceInfo{}, false
	}
	if val.Def.Operation == IROpSlice && len(val.Def.Args) >= 1 {
		g, baseInfo, ok := rodataSliceGlobalForValueIR(fn, fn.Value(val.Def.Args[0]), globals)
		if !ok {
			return nil, rodataSliceInfo{}, false
		}
		lo := int64(0)
		if len(val.Def.Args) >= 2 && val.Def.Args[1] != NoValue {
			v, ok := rodataConstantInt64IR(fn, fn.Value(val.Def.Args[1]), globals)
			if !ok || v < 0 || v > baseInfo.length {
				return nil, rodataSliceInfo{}, false
			}
			lo = v
		}
		hi := baseInfo.length
		if len(val.Def.Args) >= 3 && val.Def.Args[2] != NoValue {
			v, ok := rodataConstantInt64IR(fn, fn.Value(val.Def.Args[2]), globals)
			if !ok || v < lo || v > baseInfo.length {
				return nil, rodataSliceInfo{}, false
			}
			hi = v
		}
		var subRaw []byte
		if len(baseInfo.raw) >= int(hi*baseInfo.stride) && lo >= 0 && hi >= lo {
			subRaw = baseInfo.raw[int(lo*baseInfo.stride):int(hi*baseInfo.stride)]
		}
		return g, rodataSliceInfo{
			elemType: baseInfo.elemType,
			length:   hi - lo,
			stride:   baseInfo.stride,
			align:    baseInfo.align,
			offset:   baseInfo.offset + lo*baseInfo.stride,
			raw:      subRaw,
		}, true
	}
	if val.Def.Operation != IROpUnOp || val.Def.Token != token.MUL || len(val.Def.Args) != 1 {
		return nil, rodataSliceInfo{}, false
	}
	op := fn.Value(val.Def.Args[0])
	if op == nil {
		return nil, rodataSliceInfo{}, false
	}
	if op.Kind == ValGlobal && op.Global != nil {
		info, ok := globals.rodataSlicesIR[op.Global]
		if !ok {
			return nil, rodataSliceInfo{}, false
		}
		return op.Global, info, true
	}
	if op.Def != nil && op.Def.Operation == IROpFieldAddr && len(op.Def.Args) == 1 {
		g, spInfo, ok := rodataStructPtrGlobalForValueIR(fn, fn.Value(op.Def.Args[0]), globals)
		if !ok {
			return nil, rodataSliceInfo{}, false
		}
		sliceInfo, ok := spInfo.sliceFields[op.Def.FieldIdx]
		if !ok {
			return nil, rodataSliceInfo{}, false
		}
		return g, sliceInfo, true
	}
	return nil, rodataSliceInfo{}, false
}

// rodataStringMapForLookupIR returns the global and entries when lookup queries
// an immutable package-level map[string]V constant table.
func rodataStringMapForLookupIR(fn *FunctionIR, lookup *InstructionIR, globals *globalLayout) (*GlobalIR, rodataStringMapInfo, bool) {
	if fn == nil || lookup == nil || lookup.Operation != IROpLookup || len(lookup.Args) != 2 ||
		globals == nil || len(globals.rodataStringMapsIR) == 0 {
		return nil, rodataStringMapInfo{}, false
	}
	mapVal := fn.Value(lookup.Args[0])
	if mapVal == nil || mapVal.Def == nil || mapVal.Def.Operation != IROpUnOp || mapVal.Def.Token != token.MUL || len(mapVal.Def.Args) != 1 {
		return nil, rodataStringMapInfo{}, false
	}
	op := fn.Value(mapVal.Def.Args[0])
	if op == nil || op.Kind != ValGlobal || op.Global == nil {
		return nil, rodataStringMapInfo{}, false
	}
	info, ok := globals.rodataStringMapsIR[op.Global]
	if !ok {
		return nil, rodataStringMapInfo{}, false
	}
	return op.Global, info, true
}

func (b *backend) lowerRodataStringMapLookupIR(lookup *InstructionIR, info rodataStringMapInfo) error {
	if lookup == nil || len(lookup.Args) != 2 || b.irFunction == nil {
		return FormatError("rodata string map lookup has invalid IR operands")
	}
	key := b.irFunction.Value(lookup.Args[1])
	if key == nil {
		return FormatError("rodata string map lookup key is missing")
	}
	maxKeyLen, hasMax := boundedStringLengthIR(key, b.analysis, make(map[*ValueIR]bool))

	valueResult, okResult := goMapLookupResults(lookup)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	if valueResult != NoValue {
		if err := b.storeIR(valueResult, asm.R0); err != nil {
			return err
		}
	}
	if okResult != NoValue {
		if err := b.storeIR(okResult, asm.R0); err != nil {
			return err
		}
	}

	byLen := make(map[int][]rodataStringMapEntry)
	var lengths []int
	for _, entry := range info.entries {
		n := len(entry.key)
		if hasMax && int64(n) > maxKeyLen {
			continue
		}
		if _, exists := byLen[n]; !exists {
			lengths = append(lengths, n)
		}
		byLen[n] = append(byLen[n], entry)
	}
	if len(lengths) == 0 {
		return nil
	}
	for i := 1; i < len(lengths); i++ {
		for j := i; j > 0 && lengths[j] < lengths[j-1]; j-- {
			lengths[j], lengths[j-1] = lengths[j-1], lengths[j]
		}
	}

	done := b.valueLabelIR(lookup.ID, "rodata_strmap_done")
	for _, length := range lengths {
		nextLen := b.valueLabelIR(lookup.ID, fmt.Sprintf("rodata_strmap_len_%d", length))
		if err := b.loadStringLength(key, asm.R3); err != nil {
			return err
		}
		b.emit(asm.JNE.Imm(asm.R3, int32(length), nextLen))
		entries := byLen[length]
		for idx, entry := range entries {
			nextEntry := b.valueLabelIR(lookup.ID, fmt.Sprintf("rodata_strmap_l%d_e%d", length, idx))
			for byteIdx := 0; byteIdx < length; byteIdx++ {
				if err := b.loadStringByte(key, int64(byteIdx), asm.R0); err != nil {
					return err
				}
				b.emit(asm.JNE.Imm(asm.R0, int32(entry.key[byteIdx]), nextEntry))
			}
			raw := int64(entry.value)
			if raw == int64(int32(raw)) {
				b.emit(asm.Mov.Imm(asm.R0, int32(raw)))
			} else {
				b.emit(asm.LoadImm(asm.R0, raw, asm.DWord))
			}
			b.normalize(asm.R0, info.valType)
			if valueResult != NoValue {
				if err := b.storeIR(valueResult, asm.R0); err != nil {
					return err
				}
			}
			if okResult != NoValue {
				b.emit(asm.Mov.Imm(asm.R0, 1))
				if err := b.storeIR(okResult, asm.R0); err != nil {
					return err
				}
			}
			b.emit(asm.Ja.Label(done))
			b.mark(nextEntry)
		}
		b.emit(asm.Ja.Label(done))
		b.mark(nextLen)
	}
	b.mark(done)
	return nil
}

// rodataSliceFieldAllNonZeroIR reports whether every element of an immutable
// .rodata struct slice has a non-zero scalar value at fieldIdx.
func rodataSliceFieldAllNonZeroIR(info rodataSliceInfo, fieldIdx int, sizes types.Sizes) bool {
	if sizes == nil || info.length <= 0 || info.stride <= 0 || len(info.raw) < int(info.length*info.stride) {
		return false
	}
	st, ok := types.Unalias(info.elemType).Underlying().(*types.Struct)
	if !ok || fieldIdx < 0 || fieldIdx >= st.NumFields() {
		return false
	}
	ft := st.Field(fieldIdx).Type()
	fSize := sizes.Sizeof(ft)
	if fSize <= 0 || fSize > 8 {
		return false
	}
	offsets := sizes.Offsetsof(structFields(st))
	fOff := offsets[fieldIdx]
	if fOff < 0 || fOff+fSize > info.stride {
		return false
	}
	for i := int64(0); i < info.length; i++ {
		base := int(i*info.stride + fOff)
		allZeroField := true
		for b := int64(0); b < fSize; b++ {
			if info.raw[base+int(b)] != 0 {
				allZeroField = false
				break
			}
		}
		if allZeroField {
			return false
		}
	}
	return true
}

// rodataSliceElementFieldNonZeroIR reports whether val loads a scalar field of
// an immutable .rodata struct slice element whose field is non-zero in every
// element of the slice.
func rodataSliceElementFieldNonZeroIR(fn *FunctionIR, val *ValueIR, globals *globalLayout, sizes types.Sizes) bool {
	if fn == nil || val == nil || val.Def == nil || globals == nil || sizes == nil {
		return false
	}
	resolveRodataIndexAddr := func(v *ValueIR) (rodataSliceInfo, bool) {
		if v == nil || v.Def == nil {
			return rodataSliceInfo{}, false
		}
		if v.Def.Operation == IROpIndexAddr && len(v.Def.Args) == 2 {
			_, info, ok := rodataSliceGlobalForValueIR(fn, fn.Value(v.Def.Args[0]), globals)
			return info, ok
		}
		// Local stack copy of a .rodata slice element (e.g. `range_ := ranges[m]`).
		if v.Def.Operation == IROpAlloc {
			var stored *ValueIR
			for _, u := range v.Users {
				if u != nil && u.Operation == IROpStore && len(u.Args) == 2 && u.Args[0] == v.ID {
					if stored != nil {
						return rodataSliceInfo{}, false
					}
					stored = fn.Value(u.Args[1])
				}
			}
			if stored != nil && stored.Def != nil {
				if stored.Def.Operation == IROpUnOp && stored.Def.Token == token.MUL && len(stored.Def.Args) == 1 {
					ia := fn.Value(stored.Def.Args[0])
					if ia != nil && ia.Def != nil && ia.Def.Operation == IROpIndexAddr && len(ia.Def.Args) == 2 {
						_, info, ok := rodataSliceGlobalForValueIR(fn, fn.Value(ia.Def.Args[0]), globals)
						return info, ok
					}
				}
				if stored.Def.Operation == IROpIndex && len(stored.Def.Args) == 2 {
					_, info, ok := rodataSliceGlobalForValueIR(fn, fn.Value(stored.Def.Args[0]), globals)
					return info, ok
				}
			}
		}
		return rodataSliceInfo{}, false
	}
	inst := val.Def
	switch inst.Operation {
	case IROpUnOp:
		if inst.Token != token.MUL || len(inst.Args) != 1 {
			return false
		}
		fa := fn.Value(inst.Args[0])
		if fa == nil || fa.Def == nil || fa.Def.Operation != IROpFieldAddr || len(fa.Def.Args) != 1 {
			return false
		}
		info, ok := resolveRodataIndexAddr(fn.Value(fa.Def.Args[0]))
		return ok && rodataSliceFieldAllNonZeroIR(info, fa.Def.FieldIdx, sizes)
	case IROpField:
		if len(inst.Args) != 1 {
			return false
		}
		load := fn.Value(inst.Args[0])
		if load == nil || load.Def == nil {
			return false
		}
		if load.Def.Operation == IROpUnOp && load.Def.Token == token.MUL && len(load.Def.Args) == 1 {
			info, ok := resolveRodataIndexAddr(fn.Value(load.Def.Args[0]))
			return ok && rodataSliceFieldAllNonZeroIR(info, inst.FieldIdx, sizes)
		}
		if load.Def.Operation == IROpIndex && len(load.Def.Args) == 2 {
			_, info, ok := rodataSliceGlobalForValueIR(fn, fn.Value(load.Def.Args[0]), globals)
			return ok && rodataSliceFieldAllNonZeroIR(info, inst.FieldIdx, sizes)
		}
	}
	return false
}

// rodataSliceScalarForIndexAddr returns .rodata table metadata when address
// indexes a read-only package-level scalar slice stored in .rodata and every
// user of address is a direct load (IROpUnOp MUL).
func (b *backend) rodataSliceScalarForIndexAddr(address *InstructionIR) (localRodataArray, bool) {
	if b == nil || b.globals == nil || b.irFunction == nil || address == nil ||
		address.Operation != IROpIndexAddr || len(address.Args) != 2 {
		return localRodataArray{}, false
	}
	base := b.irFunction.Value(address.Args[0])
	_, info, ok := rodataSliceGlobalForValueIR(b.irFunction, base, b.globals)
	if !ok || info.offset < 0 || info.offset > math.MaxUint32 {
		return localRodataArray{}, false
	}
	elemSize, ok := rodataScalarElementSize(info.elemType)
	if !ok {
		return localRodataArray{}, false
	}
	addrVal := b.irFunction.Value(address.ID)
	if addrVal == nil || len(addrVal.Users) == 0 {
		return localRodataArray{}, false
	}
	for _, u := range addrVal.Users {
		if u == nil || u.Operation != IROpUnOp || u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != address.ID {
			return localRodataArray{}, false
		}
	}
	return localRodataArray{
		offset:   uint32(info.offset),
		length:   info.length,
		stride:   int64(elemSize),
		elemType: info.elemType,
	}, true
}

// lowerRodataSliceIndexAddrIR computes &tbl[idx] for a read-only .rodata slice
// of aggregate elements (such as []struct), emitting a verifier-safe bounded
// BPF_PSEUDO_MAP_VALUE pointer into address's slot.
func (b *backend) lowerRodataSliceIndexAddrIR(address *InstructionIR, info rodataSliceInfo) error {
	if address == nil || len(address.Args) != 2 || info.stride <= 0 {
		return FormatError("rodata slice index address has invalid metadata")
	}
	if info.length <= 0 {
		// Unreachable dead-branch index into an empty .rodata slice.
		b.emit(asm.Mov.Imm(asm.R0, 0))
		return b.storeIR(address.ID, asm.R0)
	}
	idxVal := b.irFunction.Value(address.Args[1])
	if idxVal == nil {
		return FormatError("rodata slice index has no IR operand")
	}
	rIdx, rPtr := asm.R2, asm.R1
	if err := b.loadIR(idxVal.ID, rIdx); err != nil {
		return err
	}
	b.normalize(rIdx, idxVal.Type)
	if info.length > 0 && (info.length&(info.length-1)) == 0 && b.indexProvenInRodataRange(address, idxVal, info.length) {
		b.emit(asm.And.Imm(rIdx, int32(info.length-1)))
	} else {
		oobLabel := b.valueLabelIR(address.ID, "rodata_slice_oob")
		doneLabel := b.valueLabelIR(address.ID, "rodata_slice_ok")
		b.emit(asm.JGE.Imm(rIdx, int32(info.length), oobLabel))
		b.emit(asm.Ja.Label(doneLabel))
		b.emit(asm.Mov.Imm(rIdx, 0).WithSymbol(oobLabel))
		b.emit(asm.Mov.Reg(rIdx, rIdx).WithSymbol(doneLabel))
	}
	if info.stride > 1 {
		if info.stride&(info.stride-1) == 0 {
			shift := int32(0)
			for s := info.stride; s > 1; s >>= 1 {
				shift++
			}
			b.emit(asm.LSh.Imm(rIdx, shift))
		} else {
			b.emit(asm.Mul.Imm(rIdx, int32(info.stride)))
		}
	}
	b.emit(
		asm.Instruction{
			OpCode:   asm.LoadImmOp(asm.DWord),
			Dst:      rPtr,
			Src:      asm.PseudoMapValue,
			Constant: info.offset,
		}.WithReference(".rodata"),
		asm.Add.Reg(rPtr, rIdx),
	)
	return b.storeIR(address.ID, rPtr)
}

func rodataElementShift(stride int64) int32 {
	switch stride {
	case 2:
		return 1
	case 4:
		return 2
	case 8:
		return 3
	default:
		return 0
	}
}

// indexProvenInRodataRange reports whether indexValue is statically proven to
// satisfy 0 <= idx < length based on its Go type width or range analysis.
func (b *backend) indexProvenInRodataRange(instruction *InstructionIR, indexValue *ValueIR, length int64) bool {
	if indexValue == nil || length <= 0 {
		return false
	}
	if !isSigned(indexValue.Type) {
		width := scalarWidth(indexValue.Type)
		if width > 0 && width < 63 && (int64(1)<<width) <= length {
			return true
		}
	}
	if b.analysis != nil {
		rng := b.analysis.rangeBeforeIR(instruction, indexValue.ID)
		if rng.min != nil && rng.max != nil && rng.min.Sign() >= 0 && rng.max.IsInt64() && rng.max.Int64() < length {
			return true
		}
	}
	return false
}

// lowerRodataTableLoadIR lowers a lookup into a frozen .rodata table using
// BPF_PSEUDO_MAP_VALUE with consecutive LD_IMM64 + ADD64_REG + LDX so Linux
// 5.15+ verifiers prove bounded map-value dereferences in O(1) instructions.
func (b *backend) lowerRodataTableLoadIR(instruction *InstructionIR, tableOffset uint32, length int64, elemType types.Type, indexValue *ValueIR) error {
	if instruction == nil || indexValue == nil || length <= 0 || length > math.MaxInt32 {
		return FormatError("rodata table load has invalid operands")
	}
	elemSize, ok := rodataScalarElementSize(elemType)
	if !ok {
		return FormatError("rodata table element type %s is not a supported scalar integer", elemType)
	}
	stride := int64(elemSize)
	loadSize := b.scalarSize(elemType)

	// Compile-time constant index: direct offset load with zero arithmetic.
	if constIdx, isConst := constantInt64ValueIR(indexValue); isConst {
		if constIdx < 0 || constIdx >= length {
			return FormatError("constant rodata table index %d exceeds length %d", constIdx, length)
		}
		b.emit(
			asm.Instruction{
				OpCode:   asm.LoadImmOp(asm.DWord),
				Dst:      asm.R1,
				Src:      asm.PseudoMapValue,
				Constant: int64(tableOffset) + constIdx*stride,
			}.WithReference(".rodata"),
			asm.LoadMem(asm.R0, asm.R1, 0, loadSize),
		)
		b.normalize(asm.R0, elemType)
		return b.storeIR(instruction.ID, asm.R0)
	}

	if err := b.loadIR(indexValue.ID, asm.R2); err != nil {
		return err
	}
	shift := rodataElementShift(stride)

	// Fast path: power-of-two N and statically proven 0 <= idx < N (0 branches).
	if (length&(length-1)) == 0 && b.indexProvenInRodataRange(instruction, indexValue, length) {
		b.emit(asm.And.Imm(asm.R2, int32(length-1)))
		if shift > 0 {
			b.emit(asm.LSh.Imm(asm.R2, shift))
		}
		b.emit(
			asm.Instruction{
				OpCode:   asm.LoadImmOp(asm.DWord),
				Dst:      asm.R1,
				Src:      asm.PseudoMapValue,
				Constant: int64(tableOffset),
			}.WithReference(".rodata"),
			asm.Add.Reg(asm.R1, asm.R2),
			asm.LoadMem(asm.R0, asm.R1, 0, loadSize),
		)
		b.normalize(asm.R0, elemType)
		return b.storeIR(instruction.ID, asm.R0)
	}

	// General path: normalize signed/sub-64-bit index to 64-bit so negative
	// values wrap above N under unsigned JGE64_IMM, then emit consecutive
	// LD_IMM64 + ADD64_REG + LDX.
	b.normalize(asm.R2, indexValue.Type)
	oob := b.valueLabelIR(instruction.ID, "rodata_oob")
	done := b.valueLabelIR(instruction.ID, "rodata_done")
	b.emit(asm.JGE.Imm(asm.R2, int32(length), oob))
	if shift > 0 {
		b.emit(asm.LSh.Imm(asm.R2, shift))
	}
	b.emit(
		asm.Instruction{
			OpCode:   asm.LoadImmOp(asm.DWord),
			Dst:      asm.R1,
			Src:      asm.PseudoMapValue,
			Constant: int64(tableOffset),
		}.WithReference(".rodata"),
		asm.Add.Reg(asm.R1, asm.R2),
		asm.LoadMem(asm.R0, asm.R1, 0, loadSize),
		asm.Ja.Label(done),
	)
	b.mark(oob)
	b.emit(asm.Mov.Imm(asm.R0, 0))
	b.mark(done)
	b.normalize(asm.R0, elemType)
	return b.storeIR(instruction.ID, asm.R0)
}

func isConstantFoldedStringIndex(instruction *InstructionIR, function *FunctionIR, argIdx int) bool {
	if instruction == nil || function == nil || instruction.Operation != IROpIndex ||
		len(instruction.Args) != 2 || argIdx != 0 {
		return false
	}
	strVal := function.Value(instruction.Args[0])
	if strVal == nil || strVal.Kind != ValConst || strVal.Const == nil || strVal.Const.Kind() != constant.String {
		return false
	}
	idx, isConst := constantInt64ValueIR(function.Value(instruction.Args[1]))
	if !isConst {
		return false
	}
	literal := constant.StringVal(strVal.Const)
	return idx >= 0 && idx < int64(len(literal))
}

// splitEmbedPath splits an embed.FS path into directory, element, and isDir,
// matching upstream src/embed/embed.go's split().
func splitEmbedPath(name string) (dir, elem string, isDir bool) {
	if len(name) > 0 && name[len(name)-1] == '/' {
		isDir = true
		name = name[:len(name)-1]
	}
	i := strings.LastIndexByte(name, '/')
	if i < 0 {
		return ".", name, isDir
	}
	return name[:i], name[i+1:], isDir
}

// embedFileLess orders embed.FS entries in directory-grouped order matching
// upstream src/embed/embed.go so lookup() and readDir() binary search work.
func embedFileLess(x, y string) bool {
	xd, xe, _ := splitEmbedPath(x)
	yd, ye, _ := splitEmbedPath(y)
	return xd < yd || (xd == yd && xe < ye)
}

// freezeEmbedFS materializes an embedFileLess-sorted embed.FS tree into .rodata:
// deduplicated name/data strings, a contiguous [N]embed.file array (48 B each),
// and the []embed.file slice header (24 B) bound to embed.FS.files.
func freezeEmbedFS(entries []EmbedEntry, rodata *[]byte, rodataAlign *int, rodataDedup map[rodataKey]int64) RodataEmbedFSInfo {
	const embedFileSize = 48
	const sliceHeaderSize = 24

	type encodedEntry struct {
		name rodataStringEntry
		data rodataStringEntry
		hash [16]byte
	}
	encoded := make([]encodedEntry, len(entries))
	var maxFileLen int64
	for i, e := range entries {
		nameEntry := internRodataString(e.Name, rodata, rodataAlign, rodataDedup)
		var dataEntry rodataStringEntry
		if len(e.Data) > 0 {
			dataEntry = internRodataString(string(e.Data), rodata, rodataAlign, rodataDedup)
			if int64(len(e.Data)) > maxFileLen {
				maxFileLen = int64(len(e.Data))
			}
		}
		encoded[i] = encodedEntry{
			name: nameEntry,
			data: dataEntry,
			hash: e.Hash,
		}
	}

	*rodata = append(*rodata, make([]byte, alignTo(len(*rodata), 8)-len(*rodata))...)
	arrayOff := int64(len(*rodata))
	arrBuf := make([]byte, len(encoded)*embedFileSize)
	for i, e := range encoded {
		base := i * embedFileSize
		binary.LittleEndian.PutUint64(arrBuf[base+0:base+8], uint64(e.name.offset))
		binary.LittleEndian.PutUint64(arrBuf[base+8:base+16], uint64(e.name.length))
		binary.LittleEndian.PutUint64(arrBuf[base+16:base+24], uint64(e.data.offset))
		binary.LittleEndian.PutUint64(arrBuf[base+24:base+32], uint64(e.data.length))
		copy(arrBuf[base+32:base+48], e.hash[:])
	}
	*rodata = append(*rodata, arrBuf...)

	*rodata = append(*rodata, make([]byte, alignTo(len(*rodata), 8)-len(*rodata))...)
	sliceOff := int64(len(*rodata))
	hdr := make([]byte, sliceHeaderSize)
	binary.LittleEndian.PutUint64(hdr[0:8], uint64(arrayOff))
	binary.LittleEndian.PutUint64(hdr[8:16], uint64(len(encoded)))
	binary.LittleEndian.PutUint64(hdr[16:24], uint64(len(encoded)))
	*rodata = append(*rodata, hdr...)
	*rodataAlign = max(*rodataAlign, 8)

	return RodataEmbedFSInfo{
		FilesSliceOffset: sliceOff,
		FilesArrayOffset: arrayOff,
		Count:            int64(len(encoded)),
		MaxFileLen:       maxFileLen,
		Entries:          entries,
	}
}

// RodataStringGlobalForValueIR returns the global and .rodata string entry when
// val loads an immutable package-level embedded string global.
func RodataStringGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataStringEntry, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.rodataStringsIR) == 0 {
		return nil, rodataStringEntry{}, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		if info, ok := globals.rodataStringsIR[val.Global]; ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == IROpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if info, ok := globals.rodataStringsIR[op.Global]; ok {
				return op.Global, info, true
			}
		}
	}
	return nil, rodataStringEntry{}, false
}

// RodataEmbedFSGlobalForValueIR returns the global and materialized embed.FS
// metadata when val references an embedded embed.FS package global.
func RodataEmbedFSGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, RodataEmbedFSInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.rodataEmbedFSIR) == 0 {
		return nil, RodataEmbedFSInfo{}, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		if info, ok := globals.rodataEmbedFSIR[val.Global]; ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == IROpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if info, ok := globals.rodataEmbedFSIR[op.Global]; ok {
				return op.Global, info, true
			}
		}
	}
	return nil, RodataEmbedFSInfo{}, false
}

// DataSliceGlobalForValueIR returns the global and writable .data slice
// metadata when val loads a mutated //go:embed []byte global.
func DataSliceGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataSliceInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.dataSlicesIR) == 0 {
		return nil, rodataSliceInfo{}, false
	}
	if val.Def != nil && val.Def.Operation == IROpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if info, ok := globals.dataSlicesIR[op.Global]; ok {
				return op.Global, info, true
			}
		}
	}
	return nil, rodataSliceInfo{}, false
}

// RodataErrorSentinelForValueIR returns the global and canonical .rodata
// errorString metadata when val loads a package-global errors.New("...") sentinel.
func RodataErrorSentinelForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, RodataErrorSentinelInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.rodataErrorSentinelsIR) == 0 {
		return nil, RodataErrorSentinelInfo{}, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		if info, ok := globals.rodataErrorSentinelsIR[val.Global]; ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == IROpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if info, ok := globals.rodataErrorSentinelsIR[op.Global]; ok {
				return op.Global, info, true
			}
		}
	}
	return nil, RodataErrorSentinelInfo{}, false
}

// RodataMemPtrForValueIR returns the global and .rodata backing metadata when
// val loads a folded package-global *T pointer (such as crc32.ieeeTable8 or
// crc64.slicing8TableISO).
func RodataMemPtrForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataMemFieldInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.rodataMemPtrsIR) == 0 {
		return nil, rodataMemFieldInfo{}, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		if info, ok := globals.rodataMemPtrsIR[val.Global]; ok {
			return val.Global, info, true
		}
	}
	if val.Def != nil && val.Def.Operation == IROpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if info, ok := globals.rodataMemPtrsIR[op.Global]; ok {
				return op.Global, info, true
			}
		}
	}
	return nil, rodataMemFieldInfo{}, false
}

// HydratedFuncGlobalForValueIR returns the AST function expression bound to a
// package-global func variable populated by a folded sync.OnceFunc (such as
// crc32.updateIEEE).
func HydratedFuncGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, ast.Expr, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.hydratedFuncGlobalsIR) == 0 {
		return nil, nil, false
	}
	if val.Kind == ValGlobal && val.Global != nil {
		if expr, ok := globals.hydratedFuncGlobalsIR[val.Global]; ok {
			return val.Global, expr, true
		}
	}
	if val.Def != nil && val.Def.Operation == IROpUnOp && val.Def.Token == token.MUL && len(val.Def.Args) == 1 {
		op := fn.Value(val.Def.Args[0])
		if op != nil && op.Kind == ValGlobal && op.Global != nil {
			if expr, ok := globals.hydratedFuncGlobalsIR[op.Global]; ok {
				return op.Global, expr, true
			}
		}
	}
	return nil, nil, false
}

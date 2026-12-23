// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"encoding/binary"
	"go/constant"
	"go/token"
	"go/types"
	"math"

	"github.com/cilium/ebpf/asm"
)

const minRodataTableBytes = 16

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
				if totalBytes < minRodataTableBytes || totalBytes > maxStackBytes*8 {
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

// rodataSliceGlobalForValueIR returns the global and metadata when val is a
// load (*global) of an immutable package-level slice stored in .rodata.
func rodataSliceGlobalForValueIR(fn *FunctionIR, val *ValueIR, globals *globalLayout) (*GlobalIR, rodataSliceInfo, bool) {
	if fn == nil || val == nil || globals == nil || len(globals.rodataSlicesIR) == 0 {
		return nil, rodataSliceInfo{}, false
	}
	if val.Def == nil || val.Def.Operation != IROpUnOp || val.Def.Token != token.MUL || len(val.Def.Args) != 1 {
		return nil, rodataSliceInfo{}, false
	}
	op := fn.Value(val.Def.Args[0])
	if op == nil || op.Kind != ValGlobal || op.Global == nil {
		return nil, rodataSliceInfo{}, false
	}
	info, ok := globals.rodataSlicesIR[op.Global]
	if !ok {
		return nil, rodataSliceInfo{}, false
	}
	return op.Global, info, true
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
	if address == nil || len(address.Args) != 2 || info.length <= 0 || info.stride <= 0 {
		return FormatError("rodata slice index address has invalid metadata")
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

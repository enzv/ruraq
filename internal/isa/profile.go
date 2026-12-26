// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package isa

import (
	"bytes"
	"encoding/binary"
	"math/bits"
	"slices"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
)

const (
	MaxStackBytes                = 512
	MaxExtendedStackBytes        = 2048
	VMMemBase             uint64 = 0x100000

	s64   uint64 = 1 << 63
	u64          = ^uint64(0)
	u32          = uint64(^uint32(0))
	i64          = -1 << 63
	m64          = 1<<63 - 1
	invJT        = "\x00\x50\xb0\xa0\x40\x10\xd0\xc0\x80\x90\x30\x20\x70\x60"
	swpJT        = "\x00\x10\xa0\xb0\x40\x50\xc0\xd0\x80\x90\x20\x30\x60\x70"
)

const (
	PtrUninit PtrClass = iota
	PtrScalar
	PtrStack
	PtrMapVal
	PtrCtx
	PtrPkt
	PtrPktEnd
	PtrBTF
	PtrArena
	PtrUnknown
)

const (
	FlagNonNil ValFlags = 1 << iota
	FlagOffsetKnown
	FlagConst
	FlagTrusted
)

var (
	eVal, eVM, eStk = diag.Errorf("isa: invalid"), diag.Errorf("vm: fault"), diag.Errorf("vm: uninit stack")
	TnumUnknown     = Tnum{Mask: u64}
	botVal          = Val{Class: PtrScalar, UMin: 1, SMin: 1, VCount: 0xff}
	cc5             = CallConvention{0, []asm.Register{1, 2, 3, 4, 5}, []asm.Register{0, 1, 2, 3, 4, 5}}
	Current         = Target{
		ByteOrder: binary.LittleEndian,
		Instructions: InstructionForms{
			[]asm.ALUOp{0, 16, 32, 48, 144, 128, 64, 80, 96, 112, 192, 160, 176, 208},
			[]asm.JumpOp{16, 80, 160, 176, 32, 48, 192, 208, 96, 112},
			[]asm.Size{16, 8, 0, 24},
			[]asm.AtomicOp{0xf100, 0x0000, 0x0100, 0x5000, 0x5100, 0x4000, 0x4100, 0xe100},
			[]asm.BuiltinFunc{6, 14, 5, 8, 15, 16, 7, 113, 112, 27, 158, 175, 156, 157, 1, 2, 3, 87, 88, 89, 93, 94, 169, 170, 171, 130, 131, 132, 133, 25, 12, 23, 67, 51, 52, 72, 60, 71, 44, 188, 65, 194, 201},
			true, true, true, true, true, true,
		},
		Entry:         CallConvention{0, []asm.Register{1}, nil},
		Helper:        cc5,
		Subprogram:    cc5,
		MaxStackBytes: MaxStackBytes,
	}
)

type Target struct {
	ByteOrder    binary.ByteOrder
	Instructions InstructionForms

	Entry, Helper, Subprogram CallConvention

	MaxStackBytes       int16
	HasIterNum          bool
	HasRegPairRet16     bool
	HasArenaTags        bool
	HasKsockWQAndSendto bool
	HasUnwindInsns      bool
	HasSCEV             bool
}
type (
	Profile        struct{ HasAtomicBitwise, HasMOVSX, HasBSWAP, HasSignedDivMod, HasGOTOL bool }
	CallConvention struct {
		ResultRegister asm.Register

		ArgumentRegisters, ClobberedRegisters []asm.Register
	}
)

type InstructionForms struct {
	ALUOperations    []asm.ALUOp
	JumpOperations   []asm.JumpOp
	MemorySizes      []asm.Size
	AtomicOperations []asm.AtomicOp
	HelperFunctions  []asm.BuiltinFunc

	WideImmediateLoads, FunctionReferences, MapPointerLoads, HelperCalls, SubprogramCalls, Exit bool
}
type InsnEffect struct {
	MemSize uint8

	ReadsDst, ReadsSrc, WritesDst, WritesSrc, WritesR0, ReadsR0, Is32Bit, IsMemoryLoad, IsMemoryStore, IsAtomic, IsBranch, IsJump, IsCall, IsExit, ClobbersCallerSaved bool
}
type (
	Tnum     struct{ Val, Mask uint64 }
	PtrClass uint8
	ValFlags uint8
	Val      struct {
		Class      PtrClass
		Align      uint8
		Flags      ValFlags
		ID         uint32
		Off        int32
		UMin, UMax uint64
		SMin, SMax int64
		Bits       Tnum
		VSet       [4]uint64
		VCount     uint8
	}
)

type VMState struct {
	Regs  [11]uint64
	Stack [MaxStackBytes]byte
	Mem   []byte
	Steps int
}
type VMMap struct {
	Type ebpf.MapType
	Data map[string][]byte
	List [][]byte
	Raw  []byte
	lru  []string

	KeySize, ValueSize, MaxEntries uint32
}
type VMContext struct {
	MaxSteps, Steps int
	MaxStackBytes   int16
	HasRegPairRet16 bool
	RetHigh         uint64
	Target          *Target
	Data, Ctx       []byte
	Maps            map[string]*VMMap
	Helper          func(fn asm.BuiltinFunc, r1, r2, r3, r4, r5 uint64) (uint64, bool)
}
type vmReg struct {
	b      uint64
	d      []byte
	ro, al bool
	r      *VMMap
}
type vmFr struct {
	pc, mw int
	sv     [4]uint64
	sp     uint64
}
type vm struct {
	st     *VMState
	cx     *VMContext
	str    bool
	mw     int
	maxStk int
	stk    []byte
	nx     uint64
	si     [MaxExtendedStackBytes / 64]uint64
	fr     []vmFr
	rg     []vmReg
	ms     map[string][2]uint64
	hm     map[uint64]*VMMap
	it     map[uint64]*[2]int32
}

func sel[T any](c bool, a, b T) T {
	if c {
		return a
	}
	return b
}
func b16(c bool, v uint16) uint16       { return sel(c, v, 0) }
func has[T comparable](s []T, v T) bool { return slices.Contains(s, v) }
func loadSpec(b []byte) (*ebpf.CollectionSpec, error) {
	return ebpf.LoadCollectionSpecFromReader(bytes.NewReader(b))
}

func hasArenaTag(spec *btf.Spec) bool {
	for t, err := range spec.All() {
		if err != nil {
			break
		}
		if tt, ok := t.(*btf.TypeTag); ok && (tt.Value == "arena" || tt.Value == "__arena" || tt.Value == "bpf_arena") {
			return true
		}
	}
	return false
}

// TargetForBTF derives a Target from kernel BTF capabilities, starting from
// Current (portable 512-byte stack) and enabling features detected in spec.
func TargetForBTF(spec *btf.Spec) Target {
	t := Current
	if spec == nil {
		return t
	}
	hasName := func(name string) bool {
		_, err := spec.AnyTypeByName(name)
		return err == nil
	}
	t.HasIterNum = hasName("bpf_iter_num_new") && hasName("bpf_iter_num_next") && hasName("bpf_iter_num_destroy")
	t.HasKsockWQAndSendto = hasName("bpf_ksock_sendto")
	t.HasArenaTags = hasName("bpf_arena_alloc_pages") && hasArenaTag(spec)
	if t.HasKsockWQAndSendto {
		t.HasRegPairRet16 = true
		t.HasUnwindInsns = true
		t.HasSCEV = true
		t.MaxStackBytes = MaxExtendedStackBytes
	}
	if hasName("bpf_reg_pair_ret16") {
		t.HasRegPairRet16 = true
	}
	if hasName("bpf_unwind") || hasName("bpf_prog_unwind") {
		t.HasUnwindInsns = true
	}
	if hasName("bpf_verifier_scev") || hasName("bpf_scev") {
		t.HasSCEV = true
	}
	if hasName("bpf_stack_2048") || hasName("bpf_max_stack_2048") {
		t.MaxStackBytes = MaxExtendedStackBytes
	}
	return t
}

func ForKernel(maj, min int) Profile {
	g := maj > 6 || maj == 6 && min >= 6
	return Profile{maj > 5 || maj == 5 && min >= 12, g, g, g, g}
}

func (c CallConvention) Arguments(n int) ([]asm.Register, error) {
	if n < 0 || n > len(c.ArgumentRegisters) {
		return nil, eVal
	}
	return c.ArgumentRegisters[:n], nil
}

func (c CallConvention) ArgumentRegister(i int) (asm.Register, error) {
	if a, err := c.Arguments(i + 1); err == nil && i >= 0 {
		return a[i], nil
	}
	return 0, eVal
}

func (c CallConvention) ValidateEffects() error {
	for _, r := range c.ArgumentRegisters {
		if !has(c.ClobberedRegisters, r) {
			return eVal
		}
	}
	return sel(has(c.ClobberedRegisters, c.ResultRegister), error(nil), eVal)
}

func (f InstructionForms) Validate(i asm.Instruction) error {
	op, ok := i.OpCode, false
	c, sz, m := op.Class(), op.Size(), op.Mode()
	switch c {
	case 4, 7:
		a := op.ALUOp()
		ok = has(f.ALUOperations, a) && (a != 208 || i.Constant == 16 || i.Constant == 32 || i.Constant == 64)
	case 5, 6:
		j := op.JumpOp()
		ok = has(f.JumpOperations, j) || c == 5 && (j == 0 || j == 144 && f.Exit || j == 128 && (i.Reference() != "" && f.SubprogramCalls || i.Reference() == "" && f.HelperCalls && has(f.HelperFunctions, asm.BuiltinFunc(i.Constant))))
	case 0:
		ok = m == 0 && sz == 24 && (i.IsLoadFromMap() && f.MapPointerLoads || f.FunctionReferences && i.IsFunctionReference() && i.Src == 4 || f.WideImmediateLoads && i.IsConstantLoad(24))
	case 1, 2, 3:
		ok = has(f.MemorySizes, sz) && (m == 96 || c == 3 && m == 192 && (sz == 0 || sz == 24) && has(f.AtomicOperations, op.AtomicOp()))
	}
	return sel(ok, error(nil), eVal)
}

func (f InstructionForms) Effect(i asm.Instruction) InsnEffect {
	op := i.OpCode
	c, s, sz, m := op.Class(), op.Source() == 8, uint8(0), uint16(0)
	switch c {
	case 4, 7:
		a := op.ALUOp()
		m = 4 | b16(c == 4, 64) | b16(a != 176, 1) | b16(a != 128 && a != 208 && s, 2)
	case 0:
		m = 4
	case 1:
		m, sz = 0x86, uint8(op.Size().Sizeof())
	case 2, 3:
		m, sz = 0x101|b16(c == 3, 2), uint8(op.Size().Sizeof())
		if c == 3 && op.Mode() == 192 {
			ao := op.AtomicOp()
			m |= 0x280 | b16(ao == 0xf100, 48) | b16(ao != 0xf100 && ao&0x100 != 0, 8)
		}
	case 5, 6:
		j := op.JumpOp()
		m = sel(j == 144, uint16(0x2020), sel(j == 128, 0x5010, sel(j == 0, 0x800, 0x401|b16(c == 6, 64)|b16(s, 2))))
	}
	b := func(k uint) bool { return m&(1<<k) != 0 }
	return InsnEffect{sz, b(0), b(1), b(2), b(3), b(4), b(5), b(6), b(7), b(8), b(9), b(10), b(11), b(12), b(13), b(14)}
}
func RegMaskBit(r asm.Register) uint16 { return b16(r <= 10, 1<<uint(r)) }
func InsnReadMask(i asm.Instruction) uint16 {
	e := Current.Instructions.Effect(i)
	return b16(e.ReadsDst, RegMaskBit(i.Dst)) | b16(e.ReadsSrc, RegMaskBit(i.Src)) | b16(e.ReadsR0, 1) | b16(e.IsCall, 0x3e)
}

func InsnWriteMask(i asm.Instruction) uint16 {
	e := Current.Instructions.Effect(i)
	return b16(e.WritesDst, RegMaskBit(i.Dst)) | b16(e.WritesSrc, RegMaskBit(i.Src)) | b16(e.WritesR0, 1) | b16(e.ClobbersCallerSaved, 0x3f)
}
func TnumConst(v uint64) Tnum { return Tnum{Val: v} }
func TnumRange(lo, hi uint64) Tnum {
	if n := 64 - bits.LeadingZeros64(lo^hi); lo <= hi && n <= 63 {
		d := uint64(1)<<n - 1
		return Tnum{lo &^ d, d}
	}
	return TnumUnknown
}
func (a Tnum) IsConst() bool          { return a.Mask == 0 }
func (a Tnum) Contains(v uint64) bool { return v&^a.Mask == a.Val }
func (a Tnum) Trunc32() Tnum          { return Tnum{a.Val & u32, a.Mask & u32} }
func (a Tnum) Lsh(s uint8) Tnum       { return Tnum{a.Val << s, a.Mask << s} }
func (a Tnum) Rsh(s uint8) Tnum       { return Tnum{a.Val >> s, a.Mask >> s} }
func (a Tnum) Arsh(s uint8) Tnum {
	s = min(s, 63)
	return Tnum{uint64(int64(a.Val) >> s), uint64(int64(a.Mask) >> s)}
}

func (a Tnum) Add(b Tnum) Tnum {
	s := a.Val + b.Val
	m := ((a.Mask + b.Mask + s) ^ s) | a.Mask | b.Mask
	return Tnum{s &^ m, m}
}

func (a Tnum) Sub(b Tnum) Tnum {
	d := a.Val - b.Val
	m := ((d + a.Mask) ^ (d - b.Mask)) | a.Mask | b.Mask
	return Tnum{d &^ m, m}
}

func (a Tnum) And(b Tnum) Tnum {
	return Tnum{a.Val & b.Val, (a.Val | a.Mask) & (b.Val | b.Mask) &^ (a.Val & b.Val)}
}

func (a Tnum) Or(b Tnum) Tnum { return Tnum{a.Val | b.Val, (a.Mask | b.Mask) &^ (a.Val | b.Val)} }

func (a Tnum) Xor(b Tnum) Tnum { return Tnum{(a.Val ^ b.Val) &^ (a.Mask | b.Mask), a.Mask | b.Mask} }

func (a Tnum) Union(b Tnum) Tnum { m := a.Mask | b.Mask | (a.Val ^ b.Val); return Tnum{a.Val &^ m, m} }

func (a Tnum) Intersect(b Tnum) (Tnum, bool) {
	m := a.Mask & b.Mask
	return Tnum{(a.Val | b.Val) &^ m, m}, (a.Val^b.Val)&^(a.Mask|b.Mask) == 0
}

func (a Tnum) Mul(b Tnum) Tnum {
	v, m := a.Val*b.Val, Tnum{}
	for ; a.Val|a.Mask != 0; a, b = a.Rsh(1), b.Lsh(1) {
		if a.Val&1 != 0 {
			m = m.Add(Tnum{0, b.Mask})
		} else if a.Mask&1 != 0 {
			m = m.Add(Tnum{0, b.Val | b.Mask})
		}
	}
	return TnumConst(v).Add(m)
}

func ValConst(v uint64) Val {
	return Val{PtrScalar, 0, FlagConst, 0, 0, v, v, int64(v), int64(v), TnumConst(v), [4]uint64{v}, 1}
}

func ValUnknownScalar() Val {
	return Val{PtrScalar, 0, 0, 0, 0, 0, u64, i64, m64, TnumUnknown, [4]uint64{}, 0xff}
}

func ValRange(u0, u1 uint64, s0, s1 int64) Val {
	return Val{PtrScalar, 0, 0, 0, 0, u0, u1, s0, s1, TnumUnknown, [4]uint64{}, 0xff}.Normalize()
}

func ValPtr(c PtrClass, id uint32, off int32, f ValFlags) Val {
	v := ValUnknownScalar()
	v.Class, v.Flags, v.ID, v.Off = c, f, id, off
	if f&FlagOffsetKnown != 0 {
		v.UMax, v.SMin, v.SMax, v.Bits = 0, 0, 0, Tnum{}
	}
	return v
}

func (v Val) IsConst() (uint64, bool) {
	return sel(v.UMin == v.UMax, v.UMin, sel(v.Bits.IsConst(), v.Bits.Val, v.VSet[0])), v.Class == PtrScalar && (v.UMin == v.UMax || v.Bits.IsConst() || v.VCount == 1)
}

func (v Val) Normalize() Val {
	if v.Class != PtrScalar {
		return v
	}
	if v.VCount > 0 && v.VCount <= 4 {
		var n uint8
		r := Val{Class: PtrScalar, UMin: u64, SMin: m64, SMax: i64}
		for _, x := range v.VSet[:v.VCount] {
			if sx := int64(x); x >= v.UMin && x <= v.UMax && sx >= v.SMin && sx <= v.SMax && v.Bits.Contains(x) && !has(r.VSet[:n], x) {
				r.VSet[n], n = x, n+1
				r.UMin, r.UMax, r.SMin, r.SMax, r.Bits = min(r.UMin, x), max(r.UMax, x), min(r.SMin, sx), max(r.SMax, sx), sel(n == 1, TnumConst(x), r.Bits.Union(TnumConst(x)))
			}
		}
		r.VCount, r.Flags = n, sel(n == 1, FlagConst, 0)
		return sel(n == 0, botVal, r)
	}
	b, s := v.Bits, v.Bits.Mask&s64
	u0, u1, s0, s1 := max(v.UMin, b.Val), min(v.UMax, b.Val|b.Mask), max(v.SMin, int64(b.Val|s)), min(v.SMax, int64((b.Val|b.Mask)&^s))
	if s0 >= 0 || s1 < 0 {
		u0, u1 = max(u0, uint64(s0)), min(u1, uint64(s1))
	}
	if u1 <= m64 || u0 >= s64 {
		s0, s1 = max(s0, int64(u0)), min(s1, int64(u1))
	}
	nb, ok := b.Intersect(TnumRange(u0, u1))
	if u0 > u1 || s0 > s1 || !ok {
		return botVal
	}
	if u0, u1 = max(u0, nb.Val), min(u1, nb.Val|nb.Mask); u0 == u1 || s0 == s1 {
		return ValConst(sel(u0 == u1, u0, uint64(s0)))
	}
	return Val{PtrScalar, 0, 0, 0, 0, u0, u1, s0, s1, nb, [4]uint64{}, 0xff}
}

func (v Val) Trunc32() Val {
	if v.Class != PtrScalar {
		return ValRange(0, u32, 0, int64(u32))
	}
	sm := v.UMin>>32 == v.UMax>>32
	v.UMin, v.UMax, v.SMin, v.SMax, v.Bits = sel(sm, v.UMin&u32, 0), sel(sm, v.UMax&u32, u32), 0, int64(u32), v.Bits.Trunc32()
	if v.VCount <= 4 {
		for i := range v.VCount {
			v.VSet[i] &= u32
		}
	}
	return v.Normalize()
}

func evalALU(op asm.ALUOp, d, s uint64, is32, le bool) (r uint64, ok bool) {
	sh := s & sel(is32, uint64(31), 63)
	if is32 {
		d, s = d&u32, s&u32
	}
	switch op {
	case 0:
		r = d + s
	case 16:
		r = d - s
	case 32:
		r = d * s
	case 48, 144:
		if s != 0 {
			r = sel(op == 48, d/s, d%s)
		}
	case 128:
		r = -d
	case 64:
		r = d | s
	case 80:
		r = d & s
	case 96:
		r = d << sh
	case 112:
		r = d >> sh
	case 192:
		r = sel(is32, uint64(uint32(int32(d)>>sh)), uint64(int64(d)>>sh))
	case 160:
		r = d ^ s
	case 176:
		r = s
	case 208:
		return sel(le, d&(u64>>(64-s)), bits.ReverseBytes64(d)>>(64-s)), s == 16 || s == 32 || s == 64
	default:
		return 0, false
	}
	return sel(is32, r&u32, r), true
}

func (v Val) ALU(op asm.ALUOp, rhs Val, is32 bool) (Val, error) {
	un := op == 128 || op == 208
	if op == 176 {
		return sel(rhs.Class == 0, Val{}, sel(is32, rhs.Trunc32(), rhs)), sel(rhs.Class == 0, eVal, nil)
	}
	if v.Class == 0 || !un && rhs.Class == 0 {
		return Val{}, eVal
	}
	if v.Class != PtrScalar || !un && rhs.Class != PtrScalar {
		if is32 || op != 0 && op != 16 {
			return Val{}, eVal
		}
		if op == 0 && v.Class == PtrScalar {
			v, rhs = rhs, v
		}
		if v.Class >= PtrStack && rhs.Class == PtrScalar {
			c, ok := rhs.IsConst()
			if o := int64(v.Off) + sel(op == 16, -int64(c), int64(c)); ok && v.Flags&FlagOffsetKnown != 0 && int64(int32(o)) == o {
				v.Off = int32(o)
			} else {
				v.Flags &^= FlagOffsetKnown
			}
			return v, nil
		}
		if op == 16 && v.Class == rhs.Class && v.Class >= PtrStack && v.ID == rhs.ID {
			return sel(v.Flags&rhs.Flags&FlagOffsetKnown != 0, ValConst(uint64(int64(v.Off)-int64(rhs.Off))), ValUnknownScalar()), nil
		}
		return Val{}, eVal
	}
	a, b := v.Normalize(), rhs.Normalize()
	if op == 128 {
		op, a, b = 16, ValConst(0), a
	}
	if is32 {
		a, b = a.Trunc32(), sel(op == 208, b, b.Trunc32())
	}
	if (op == 48 || op == 144) && b.UMin == 0 {
		return Val{}, eVal
	}
	if x, k1 := a.IsConst(); k1 {
		if y, k2 := b.IsConst(); k2 {
			if r, ok := evalALU(op, x, y, is32, false); ok {
				return ValConst(r), nil
			}
		}
	}
	r := ValUnknownScalar()
	switch op {
	case 0:
		r.Bits = a.Bits.Add(b.Bits)
		if a.UMax <= u64-b.UMax {
			r.UMin, r.UMax = a.UMin+b.UMin, a.UMax+b.UMax
		}
	case 16:
		r.Bits = a.Bits.Sub(b.Bits)
		if a.UMin >= b.UMax {
			r.UMin, r.UMax = a.UMin-b.UMax, a.UMax-b.UMin
		}
	case 32:
		r.Bits = a.Bits.Mul(b.Bits)
		if hi, lo := bits.Mul64(a.UMax, b.UMax); hi == 0 {
			r.UMin, r.UMax = a.UMin*b.UMin, lo
		}
	case 48:
		r.UMin, r.UMax = a.UMin/b.UMax, a.UMax/b.UMin
	case 144:
		r.UMin, r.UMax = sel(a.UMax < b.UMin, a.UMin, 0), min(a.UMax, b.UMax-1)
	case 80:
		r.Bits, r.UMax = a.Bits.And(b.Bits), min(a.UMax, b.UMax)
	case 64:
		r.Bits, r.UMin = a.Bits.Or(b.Bits), max(a.UMin, b.UMin)
	case 160:
		r.Bits = a.Bits.Xor(b.Bits)
	case 96, 112, 192:
		if s, ok := b.IsConst(); ok {
			sh := uint8(s & sel(is32, uint64(31), 63))
			if op == 96 {
				r.Bits = a.Bits.Lsh(sh)
				if a.UMax <= u64>>sh {
					r.UMin, r.UMax = a.UMin<<sh, a.UMax<<sh
				}
			} else if op == 112 || is32 && a.UMax <= 0x7fffffff {
				r.Bits, r.UMin, r.UMax = a.Bits.Rsh(sh), a.UMin>>sh, a.UMax>>sh
			} else if !is32 {
				r.Bits, r.SMin, r.SMax = a.Bits.Arsh(sh), a.SMin>>sh, a.SMax>>sh
			}
		}
	case 208:
		if w, ok := b.IsConst(); ok && w < 64 {
			r.UMax = 1<<w - 1
		}
	default:
		return Val{}, eVal
	}
	return sel(is32, r.Trunc32(), r.Normalize()), nil
}

func (v Val) Join(o Val, w bool) (Val, bool) {
	if v.Class == 0 || o.Class == 0 || v == o {
		return sel(v.Class == 0, o, v), v.Class == 0 && o.Class != 0
	}
	if v.Class != o.Class {
		p, s := sel(v.Class == PtrScalar, o, v), sel(v.Class == PtrScalar, v, o)
		if c, ok := s.IsConst(); p.Class >= PtrStack && ok && c == 0 {
			p.Flags &^= FlagNonNil | FlagConst
			return p, p != v
		}
		r := ValUnknownScalar()
		r.Class = PtrUnknown
		return r, r != v
	}
	r := Val{v.Class, min(v.Align, o.Align), v.Flags & o.Flags, sel(o.ID == v.ID, v.ID, 0), v.Off, min(v.UMin, o.UMin), max(v.UMax, o.UMax), min(v.SMin, o.SMin), max(v.SMax, o.SMax), v.Bits.Union(o.Bits), [4]uint64{}, 0xff}
	if v.Class != PtrScalar && o.Off != v.Off {
		r.Flags &^= FlagOffsetKnown
	} else if v.Class == PtrScalar && !w && v.VCount > 0 && v.VCount <= 4 && o.VCount > 0 && o.VCount <= 4 {
		r.VSet, r.VCount = v.VSet, v.VCount
		for _, x := range o.VSet[:o.VCount] {
			if !has(r.VSet[:r.VCount], x) {
				if r.VCount == 4 {
					r.VCount = 0xff
					break
				}
				r.VSet[r.VCount], r.VCount = x, r.VCount+1
			}
		}
	}
	if w {
		r.UMin, r.UMax, r.SMin, r.SMax, r.Bits = sel(o.UMin < v.UMin, 0, r.UMin), sel(o.UMax > v.UMax, u64, r.UMax), sel(o.SMin < v.SMin, i64, r.SMin), sel(o.SMax > v.SMax, m64, r.SMax), sel(r.Bits != v.Bits, TnumUnknown, r.Bits)
	}
	r = r.Normalize()
	return r, r != v
}

func RefineBranch(op asm.JumpOp, is32, taken bool, l, r Val) (Val, Val, bool) {
	if int(op>>4) >= len(invJT) {
		return l, r, true
	}
	if r.Class == PtrPkt && l.Class == PtrPktEnd || r.Class >= PtrStack && l.Class == PtrScalar {
		nr, nl, ok := RefineBranch(asm.JumpOp(swpJT[op>>4]), is32, taken, r, l)
		return nl, nr, ok
	}
	eff := sel(!taken && op != 64, asm.JumpOp(invJT[op>>4]), op)
	if l.Class == PtrPkt && r.Class == PtrPktEnd {
		l.Flags |= sel(eff == 176 || eff == 160, FlagNonNil|FlagTrusted, 0)
		return l, r, true
	}
	if l.Class >= PtrStack {
		if c, ok := r.IsConst(); ok && c == 0 {
			if eff == 16 || eff == 176 {
				return ValConst(0), r, l.Flags&FlagNonNil == 0
			}
			l.Flags |= sel(eff == 80 || eff == 32, FlagNonNil, 0)
			return l, r, eff != 160
		}
		return l, r, true
	}
	if l.Class != PtrScalar || r.Class != PtrScalar {
		return l, r, true
	}
	if is32 {
		a, b := l.Trunc32(), r.Trunc32()
		if 0x30c0&(1<<(op>>4)) != 0 {
			x, kx := a.IsConst()
			y, ky := b.IsConst()
			return l, r, !(kx && ky) || evalJump(op, true, x, y) == taken
		}
		nl, nr, ok := RefineBranch(op, false, taken, a, b)
		return sel(l.UMax <= u32, nl, l), sel(r.UMax <= u32, nr, r), ok
	}
	if eff >= 160 && eff <= 208 {
		nr, nl, ok := RefineBranch(asm.JumpOp(swpJT[eff>>4]), false, true, r, l)
		return nl, nr, ok
	}
	l, r, ok := l.Normalize(), r.Normalize(), true
	switch eff {
	case 64:
		if ab := l.Bits.And(r.Bits); taken && ab.Val|ab.Mask == 0 || !taken && ab.Val != 0 {
			return l, r, false
		}
		if c, k := r.IsConst(); taken && k && bits.OnesCount64(c) == 1 {
			l.Bits, ok = l.Bits.Intersect(Tnum{c, ^c})
		} else if !taken && r.Bits.Val != 0 {
			l.Bits, ok = l.Bits.Intersect(Tnum{Mask: ^r.Bits.Val})
		}
	case 16:
		l.Bits, ok = l.Bits.Intersect(r.Bits)
		l.UMin, l.UMax, l.SMin, l.SMax = max(l.UMin, r.UMin), min(l.UMax, r.UMax), max(l.SMin, r.SMin), min(l.SMax, r.SMax)
		if l.VCount > 4 {
			l.VSet, l.VCount = r.VSet, r.VCount
		} else if r.VCount <= 4 {
			var n uint8
			for _, x := range l.VSet[:l.VCount] {
				if has(r.VSet[:r.VCount], x) {
					l.VSet[n], n = x, n+1
				}
			}
			l.VCount, ok = n, ok && n > 0
		}
		r = l
	case 80:
		for range 2 {
			if c, k := r.IsConst(); k {
				if l.UMin == c && l.UMax == c {
					return l, r, false
				}
				l.UMin, l.UMax = sel(l.UMin == c, l.UMin+1, l.UMin), sel(l.UMax == c, l.UMax-1, l.UMax)
				l.SMin, l.SMax = sel(l.SMin == int64(c), l.SMin+1, l.SMin), sel(l.SMax == int64(c), l.SMax-1, l.SMax)
				if l.VCount <= 4 {
					if i := slices.Index(l.VSet[:l.VCount], c); i >= 0 {
						l.VCount--
						l.VSet[i], ok = l.VSet[l.VCount], ok && l.VCount > 0
					}
				}
			}
			l, r = r, l
		}
	case 32, 48:
		d := sel(eff == 32, uint64(1), 0)
		if r.UMin > u64-d || l.UMax < r.UMin+d {
			return l, r, false
		}
		l.UMin, r.UMax = max(l.UMin, r.UMin+d), min(r.UMax, l.UMax-d)
	case 96, 112:
		d := sel(eff == 96, int64(1), 0)
		if r.SMin > m64-d || l.SMax < r.SMin+d {
			return l, r, false
		}
		l.SMin, r.SMax = max(l.SMin, r.SMin+d), min(r.SMax, l.SMax-d)
	}
	l, r = l.Normalize(), r.Normalize()
	return l, r, ok && l.UMin <= l.UMax && r.UMin <= r.UMax
}

func evalJump(op asm.JumpOp, is32 bool, d, s uint64) bool {
	if is32 {
		d, s = d&u32, s&u32
	}
	if op == 64 {
		return d&s != 0
	}
	lt := sel(0x30c0&(1<<(op>>4)) != 0, sel(is32, int32(d) < int32(s), int64(d) < int64(s)), d < s)
	return int(op>>4) < 14 && "\x00\x02\x04\x06\x00\x05\x04\x06\x00\x00\x01\x03\x01\x03"[op>>4]&sel(lt, byte(1), sel(d == s, byte(2), 4)) != 0
}

func (s *VMState) ResolveAddr(base uint64, off int16, sz int) ([]byte, error) {
	if a := int64(base) + int64(off); a >= 0 && a+int64(sz) <= MaxStackBytes {
		return s.Stack[a : a+int64(sz)], nil
	} else if r := a - int64(VMMemBase); r >= 0 && r+int64(sz) <= int64(len(s.Mem)) {
		return s.Mem[r : r+int64(sz)], nil
	}
	return nil, eVM
}

func ReadLE(b []byte) (v uint64) {
	for i := len(b) - 1; i >= 0; i-- {
		v = v<<8 | uint64(b[i])
	}
	return v
}

func WriteLE(b []byte, v uint64) {
	for i := range b {
		b[i] = byte(v >> (8 * i))
	}
}

func (e *vm) reg(b []byte, ro, al bool, rg *VMMap) uint64 {
	for _, r := range e.rg {
		if len(b) > 0 && len(r.d) == len(b) && &r.d[0] == &b[0] {
			return r.b
		}
	}
	p := e.nx
	e.rg, e.nx = append(e.rg, vmReg{p, b, ro, al, rg}), (p+uint64(max(len(b), 1))+0x1fff)&^0xfff
	return p
}

func (e *vm) res(base uint64, off int16, sz int, wr, atom bool) ([]byte, error) {
	if !e.str {
		return e.st.ResolveAddr(base, off, sz)
	}
	a := int64(base) + int64(off)
	stkLim := int64(e.maxStk)
	if a < 0 || (atom || a+int64(sz) <= stkLim) && sz > 1 && a%int64(sz) != 0 {
		return nil, eVM
	}
	if a+int64(sz) <= stkLim {
		for i := int(a); i < int(a)+sz; i++ {
			b := uint64(1) << uint(i&63)
			if wr {
				e.si[i>>6] |= b
			} else if e.si[i>>6]&b == 0 {
				return nil, eStk
			}
		}
		if wr {
			e.mw = min(e.mw, int(a))
		}
		return e.stk[a : a+int64(sz)], nil
	}
	for i := range e.rg {
		if r, u := &e.rg[i], uint64(a); u >= r.b && u+uint64(sz) <= r.b+uint64(len(r.d)) && (!wr || !r.ro) && (!r.al || sz <= 1 || (u-r.b)%uint64(sz) == 0) {
			return r.d[u-r.b : u-r.b+uint64(sz)], nil
		}
	}
	return nil, eVM
}

func (e *vm) callExt(in asm.Instruction) (uint64, error) {
	r := &e.st.Regs
	if in.IsKfuncCall() {
		p := r[1]
		switch in.Reference() {
		case "bpf_iter_num_new":
			if _, err := e.res(p, 0, 8, true, false); err != nil || p+8 > uint64(e.maxStk) {
				return 0, eVM
			}
			if s, en := int32(r[2]), int32(r[3]); s > en || int64(en)-int64(s) > 8<<20 {
				delete(e.it, p)
				return ^uint64(21), nil
			}
			e.it[p] = &[2]int32{int32(r[2]), int32(r[3])}
		case "bpf_iter_num_next":
			if it := e.it[p]; it != nil && it[0] < it[1] {
				WriteLE(e.stk[p:p+4], uint64(uint32(it[0])))
				it[0]++
				return p, nil
			}
		case "bpf_iter_num_destroy":
			delete(e.it, p)
		default:
			return 0, eVM
		}
		return 0, nil
	}
	fn := asm.BuiltinFunc(in.Constant)
	if e.cx.Helper != nil {
		if v, ok := e.cx.Helper(fn, r[1], r[2], r[3], r[4], r[5]); ok {
			return v, nil
		}
	}
	m := e.hm[r[1]]
	if m == nil && (fn <= 3 || fn >= 87 && fn <= 89 || fn == 130 || fn == 131) {
		return sel(fn == 1 || fn == 131, 0, u64), nil
	}
	rd := func(a uint64, n uint32, w bool) ([]byte, error) { return e.res(a, 0, int(n), w, false) }
	lru := func(k string, a bool) {
		if i := slices.Index(m.lru, k); i >= 0 {
			m.lru = slices.Delete(m.lru, i, i+1)
		}
		if a && (m.Type == ebpf.LRUHash || m.Type == ebpf.LRUCPUHash) {
			m.lru = append(m.lru, k)
		}
	}
	switch fn {
	case 1, 2, 3:
		k, err := rd(r[2], m.KeySize, false)
		if err != nil {
			return 0, err
		}
		if len(m.Raw) > 0 {
			vs, idx := uint64(m.ValueSize), ReadLE(k)
			if vs == 0 || idx >= uint64(len(m.Raw))/vs || fn == 3 || fn == 2 && r[4] == 1 {
				return sel(fn == 1, 0, u64), nil
			}
			o := idx * vs
			if fn == 1 {
				return e.reg(m.Raw[o:o+vs], false, false, nil), nil
			}
			v, err := rd(r[3], m.ValueSize, false)
			if err == nil {
				copy(m.Raw[o:o+vs], v)
			}
			return sel(err == nil, 0, u64), err
		}
		sk := string(k)
		cur, ex := m.Data[sk]
		if fn == 1 {
			if m.Type == ebpf.LPMTrie && len(k) >= 4 {
				qp, best := int(ReadLE(k[:4])), -1
				ex = false
				for ek, ev := range m.Data {
					if ep := int(ReadLE([]byte(ek[:min(4, len(ek))]))); len(ek) >= 4 && ep <= qp && ep > best && ep <= min(len(k), len(ek))*8-32 {
						b := 0
						for ; b < ep && (ek[4+b/8]^k[4+b/8])&(0x80>>uint(b&7)) == 0; b++ {
						}
						if b == ep {
							best, cur, ex = ep, ev, true
						}
					}
				}
			}
			if !ex {
				return 0, nil
			}
			lru(sk, true)
			return e.reg(cur, false, false, nil), nil
		}
		if fn == 3 {
			delete(m.Data, sk)
			lru(sk, false)
			return sel(ex, 0, u64), nil
		}
		v, err := rd(r[3], m.ValueSize, false)
		if err != nil || r[4] == 1 && ex || r[4] == 2 && !ex {
			return u64, err
		}
		if !ex && m.MaxEntries > 0 && uint32(len(m.Data)) >= m.MaxEntries {
			if len(m.lru) == 0 {
				return u64, nil
			}
			delete(m.Data, m.lru[0])
			m.lru = m.lru[1:]
		}
		m.Data[sk] = slices.Clone(v)
		lru(sk, true)
	case 87, 130:
		v, err := rd(r[2], sel(fn == 87, m.ValueSize, uint32(r[3])), false)
		if err != nil || fn == 87 && m.MaxEntries > 0 && uint32(len(m.List)) >= m.MaxEntries && (r[3]&2 == 0 || len(m.List) == 0) {
			return u64, err
		}
		if fn == 87 && m.MaxEntries > 0 && uint32(len(m.List)) >= m.MaxEntries {
			m.List = m.List[1:]
		}
		m.List = append(m.List, slices.Clone(v))
	case 88, 89:
		if len(m.List) == 0 {
			return u64, nil
		}
		i := sel(m.Type == ebpf.Stack, len(m.List)-1, 0)
		d, err := rd(r[2], m.ValueSize, true)
		if err != nil {
			return u64, err
		}
		copy(d, m.List[i])
		if fn == 88 {
			m.List = slices.Delete(m.List, i, i+1)
		}
	case 131:
		return sel(r[2] > 0, e.reg(make([]byte, r[2]), false, false, m), 0), nil
	case 132, 133:
		for i := range e.rg {
			if g := &e.rg[i]; g.b == r[1] && g.r != nil {
				if fn == 132 {
					g.r.List = append(g.r.List, g.d)
				}
				g.d, g.r = nil, nil
			}
		}
	default:
		return 0, eVM
	}
	return 0, nil
}

func (e *vm) exec(ins asm.Instructions, lim int) error {
	lbl, rp, ri := map[string]int{}, make([]int, len(ins)), map[int]int{}
	for i, w := 0, 0; i < len(ins); i++ {
		rp[i], ri[w], w = w, i, w+int(ins[i].Width())
		if s := ins[i].Symbol(); s != "" {
			lbl[s] = i
		}
	}
	for pc, r := 0, &e.st.Regs; pc >= 0 && pc < len(ins); {
		if e.st.Steps++; e.st.Steps > lim {
			return eVM
		}
		in := ins[pc]
		op, c := in.OpCode, in.OpCode.Class()
		if in.Dst > 10 || in.Src > 10 || (c == 0 || c == 1 || c == 4 || c == 7) && in.Dst > 9 {
			return eVM
		}
		sv := sel(op.Source() == 8, r[in.Src], uint64(int64(int32(in.Constant))))
		switch c {
		case 4, 7:
			v, ok := evalALU(op.ALUOp(), r[in.Dst], sv, c == 4, op.Endianness() == 0)
			if !ok {
				return eVM
			}
			r[in.Dst], pc = v, pc+1
		case 0:
			v := uint64(in.Constant)
			if e.str && (in.Src == 1 || in.Src == 2) {
				b := e.ms[in.Reference()][sel(in.Src == 2, 1, 0)]
				if b == 0 {
					return eVM
				}
				v = b + sel(in.Src == 2, uint64(uint32(v>>32)), 0)
			}
			r[in.Dst], pc = v, pc+1
		case 1, 2, 3:
			sz, atom := op.Size().Sizeof(), c == 3 && op.Mode() == 192
			b, err := e.res(sel(c == 1, r[in.Src], r[in.Dst]), in.Offset, sz, c != 1, atom)
			if err != nil {
				return err
			}
			if c == 1 {
				r[in.Dst] = ReadLE(b)
			} else if !atom {
				WriteLE(b, sel(c == 2, uint64(int64(int32(in.Constant))), r[in.Src]))
			} else {
				old, av, ao, mk := ReadLE(b), r[in.Src], op.AtomicOp(), sel(sz == 4, u32, u64)
				nx, ok := av&mk, true
				if ao == 0xf100 {
					nx, r[0] = sel(old&mk == r[0]&mk, nx, old), old&mk
				} else if ao != 0xe100 {
					nx, ok = evalALU(asm.ALUOp(ao>>8)&^1, old, av, sz == 4, false)
				}
				if !ok {
					return eVM
				}
				if ao&0x100 != 0 && ao != 0xf100 {
					r[in.Src] = old & mk
				}
				WriteLE(b, nx)
			}
			pc++
		case 5, 6:
			switch j := op.JumpOp(); j {
			case 144:
				if len(e.fr) == 0 {
					return nil
				}
				f := e.fr[len(e.fr)-1]
				e.fr = e.fr[:len(e.fr)-1]
				for i := range min(int(r[10]), e.maxStk) {
					e.si[i>>6] &^= 1 << uint(i&63)
				}
				r[6], r[7], r[8], r[9], r[10], e.mw, pc = f.sv[0], f.sv[1], f.sv[2], f.sv[3], f.sp, f.mw, f.pc
			case 128:
				if !e.str {
					return eVM
				}
				if in.IsFunctionCall() {
					t, ok := lbl[in.Reference()]
					if in.Reference() == "" {
						t, ok = ri[rp[pc]+1+int(in.Constant)]
					}
					if !ok || len(e.fr) >= 8 {
						return eVM
					}
					top := e.mw &^ 7
					e.fr, e.mw, r[10], pc = append(e.fr, vmFr{pc + 1, e.mw, [4]uint64{r[6], r[7], r[8], r[9]}, r[10]}), top, uint64(top), t
				} else if ret, err := e.callExt(in); err != nil {
					return err
				} else {
					r[0], pc = ret, pc+1
				}
			default:
				t := pc + 1 + int(in.Offset)
				if ref := in.Reference(); ref != "" {
					var ok bool
					if t, ok = lbl[ref]; !ok {
						return eVM
					}
				} else if idx, ok := ri[rp[pc]+int(in.Width())+int(in.Offset)]; ok {
					t = idx
				}
				pc = sel(j == 0 || evalJump(j, c == 6, r[in.Dst], sv), t, pc+1)
			}
		default:
			return eVM
		}
	}
	return nil
}

func Interpret(ins asm.Instructions, st *VMState, lim int) error {
	if st == nil {
		return eVM
	}
	return (&vm{st: st, mw: MaxStackBytes, maxStk: MaxStackBytes, stk: st.Stack[:]}).exec(ins, sel(lim > 0, lim, 10000))
}

func InterpretObject(elf []byte, en string, ctx *VMContext) (uint64, error) {
	sp, err := loadSpec(elf)
	if err != nil {
		return 0, err
	}
	p := sp.Programs[en]
	if p == nil {
		return 0, eVM
	}
	if ctx == nil {
		ctx = &VMContext{}
	}
	if ctx.Maps == nil {
		ctx.Maps = map[string]*VMMap{}
	}
	maxStk := MaxStackBytes
	if ctx.Target != nil && ctx.Target.MaxStackBytes > 0 {
		maxStk = int(ctx.Target.MaxStackBytes)
	}
	if ctx.MaxStackBytes > 0 {
		maxStk = int(ctx.MaxStackBytes)
	}
	if maxStk > MaxExtendedStackBytes {
		return 0, eVM
	}
	retPair16 := ctx.HasRegPairRet16 || (ctx.Target != nil && ctx.Target.HasRegPairRet16)
	st := &VMState{Regs: [11]uint64{10: uint64(maxStk)}}
	e := vm{st: st, cx: ctx, str: true, mw: maxStk, maxStk: maxStk, stk: make([]byte, maxStk), nx: VMMemBase, ms: map[string][2]uint64{}, hm: map[uint64]*VMMap{}, it: map[uint64]*[2]int32{}}
	cb, xdp := ctx.Ctx, p.Type == ebpf.XDP
	if cb == nil {
		cb = make([]byte, sel(xdp, 24, 256))
		if dl := uint64(len(ctx.Data)); dl > 0 {
			db, o := e.reg(ctx.Data, false, false, nil), sel(xdp, 0, 76)
			WriteLE(cb[o:o+4], db)
			WriteLE(cb[o+4:o+8], db+dl)
			WriteLE(cb[sel(xdp, 8, 0):][:4], sel(xdp, db, dl))
		}
	} else if len(ctx.Data) > 0 {
		e.reg(ctx.Data, false, false, nil)
	}
	st.Regs[1] = e.reg(cb, false, true, nil)
	hid := uint64(1 << 31)
	for name, ms := range sp.Maps {
		if ms == nil {
			continue
		}
		m := ctx.Maps[name]
		if m == nil {
			m = &VMMap{Type: ms.Type, KeySize: ms.KeySize, ValueSize: ms.ValueSize, MaxEntries: ms.MaxEntries}
			ctx.Maps[name] = m
		}
		if m.Data == nil {
			m.Data = map[string][]byte{}
		}
		ar := ms.Type == ebpf.Arena || ms.Type == ebpf.Array || ms.Type == ebpf.PerCPUArray
		if len(m.Raw) == 0 && ar {
			sz := int(max(ms.MaxEntries, 1)) * int(ms.ValueSize)
			m.Raw = make([]byte, sel(ms.Type == ebpf.Arena, max(sz, 4096), sz))
		}
		for _, kv := range ms.Contents {
			v, _ := kv.Value.([]byte)
			if k, ok := kv.Key.(uint32); ok && ar {
				o := int(k) * int(ms.ValueSize)
				if o+len(v) > len(m.Raw) {
					m.Raw = append(m.Raw, make([]byte, o+len(v)-len(m.Raw))...)
				}
				copy(m.Raw[o:], v)
			} else if kb, ok := kv.Key.([]byte); ok {
				m.Data[string(kb)] = slices.Clone(v)
			}
		}
		va := uint64(0)
		if len(m.Raw) > 0 {
			va = e.reg(m.Raw, strings.HasPrefix(name, ".rodata"), false, nil)
		}
		e.ms[name], e.hm[hid], hid = [2]uint64{hid, va}, m, hid+0x1000
	}
	err = e.exec(p.Instructions, sel(ctx.MaxSteps > 0, ctx.MaxSteps, 100000))
	ctx.Steps = st.Steps
	if retPair16 {
		ctx.RetHigh = st.Regs[asm.R2]
	} else {
		ctx.RetHigh = 0
	}
	return st.Regs[0], err
}

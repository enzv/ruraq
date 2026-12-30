// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"cmp"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"iter"
	"slices"
	"strings"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
)

// Value is a function-local SSA value whose dense ID indexes Func.Values.
type Value struct {
	ID       ValueID
	Kind     ValueKind
	Name     string
	Type     types.Type
	Pos      token.Pos
	Function *Func
	Def      *Inst
	Users    []*Inst

	Index   int
	Const   constant.Value
	Global  *Global
	Callee  *Func
	ExtFunc *ExternalFunc
	Builtin string
}

// IsConst reports whether v is a constant.
func (v *Value) IsConst() bool { return v != nil && v.Kind == ValConst }

// IsNil reports whether v is a typed nil constant.
func (v *Value) IsNil() bool { return v != nil && v.Kind == ValConst && v.Const == nil }

// Int64 returns the int64 value of a constant.
func (v *Value) Int64() int64 {
	if v == nil || v.Const == nil {
		return 0
	}
	n, _ := constant.Int64Val(constant.ToInt(v.Const))
	return n
}

// Uint64 returns the uint64 value of a constant.
func (v *Value) Uint64() uint64 {
	if v == nil || v.Const == nil {
		return 0
	}
	n, _ := constant.Uint64Val(constant.ToInt(v.Const))
	return n
}

// Float64 returns the float64 value of a constant.
func (v *Value) Float64() float64 {
	if v == nil || v.Const == nil {
		return 0
	}
	f, _ := constant.Float64Val(constant.ToFloat(v.Const))
	return f
}

// Complex128 returns the complex128 value of a constant.
func (v *Value) Complex128() complex128 {
	if v == nil || v.Const == nil {
		return 0
	}
	re, _ := constant.Float64Val(constant.ToFloat(constant.Real(v.Const)))
	im, _ := constant.Float64Val(constant.ToFloat(constant.Imag(v.Const)))
	return complex(re, im)
}

// String formats v for diagnostics and dumps.
func (v *Value) String() string {
	if v == nil {
		return "<nil>"
	}
	if v.Kind == ValConst && v.Const != nil {
		return v.Const.ExactString()
	}
	if v.Name != "" {
		return v.Name
	}
	return fmt.Sprintf("v%d", v.ID)
}

// Func records one reachable function and its values, blocks, calls, and analyses.
type Func struct {
	ID           int
	Name         string
	RelName      string
	PkgPath      string
	Signature    *types.Signature
	Object       *types.Func
	Pos          token.Pos
	Synthetic    string
	Origin       *Func
	OriginExt    *ExternalFunc
	TypeArgs     []types.Type
	TypeParams   *types.TypeParamList
	Parent       *Func
	Syntax       ast.Node
	Params       []ValueID
	FreeVars     []ValueID
	Values       []*Value
	Blocks       []*Block
	Recover      *Block
	Source       *SourcePackage
	Calls        []*CallEdge
	Effects      EffectSummary
	NoPanicDefer bool

	BoundedRecursionIR map[*Inst]BoundedRecursiveCall
}

// QualifiedName returns the package-qualified name of fn.
func (fn *Func) QualifiedName() string {
	if fn == nil {
		return "<unknown function>"
	}
	name := cmp.Or(fn.Name, fn.RelName)
	if fn.PkgPath == "" {
		return name
	}
	return fn.PkgPath + "." + name
}

// Value returns the value with id, or nil if out of range.
func (fn *Func) Value(id ValueID) *Value {
	if fn == nil || id == NoValue || int(id) >= len(fn.Values) {
		return nil
	}
	return fn.Values[id]
}

// NumValues returns len(fn.Values) for sizing ValueID slices.
func (fn *Func) NumValues() int {
	if fn == nil {
		return 0
	}
	return len(fn.Values)
}

// MaxValueID returns the highest ValueID in fn, or NoValue when empty.
func (fn *Func) MaxValueID() ValueID {
	if fn == nil || len(fn.Values) == 0 {
		return NoValue
	}
	return ValueID(len(fn.Values) - 1)
}

// IndexInsts assigns dense 0..N-1 indices to instructions in block order and returns N.
func (fn *Func) IndexInsts() int {
	if fn == nil {
		return 0
	}
	var n int32
	for _, b := range fn.Blocks {
		if b == nil {
			continue
		}
		for _, in := range b.Instructions {
			if in != nil {
				in.Index, n = n, n+1
			}
		}
	}
	return int(n)
}

// NewConst appends a constant to fn and returns its ValueID.
func (fn *Func) NewConst(value constant.Value, typ types.Type) ValueID {
	if fn == nil {
		return NoValue
	}
	if len(fn.Values) == 0 {
		fn.Values = []*Value{nil}
	}
	id := ValueID(len(fn.Values))
	fn.Values = append(fn.Values, &Value{ID: id, Kind: ValConst, Type: typ, Const: value, Function: fn})
	return id
}

// DomPreorder returns the dominator tree in deterministic preorder.
func (fn *Func) DomPreorder() []*Block {
	if fn == nil || len(fn.Blocks) == 0 {
		return nil
	}
	res, seen := make([]*Block, 0, len(fn.Blocks)), map[*Block]bool{}
	var visit func(*Block)
	visit = func(b *Block) {
		if b == nil || seen[b] {
			return
		}
		seen[b] = true
		res = append(res, b)
		for _, c := range b.Dominees {
			visit(c)
		}
	}
	visit(fn.Blocks[0])
	return res
}

// Block records a basic block's instructions, CFG edges, and dominators.
type Block struct {
	Function     *Func
	Index        int
	Instructions []*Inst
	Predecessors []*Block
	Successors   []*Block
	Idom         *Block
	Dominees     []*Block
	domPre       int
	domPost      int
}

// Dominates reports whether b dominates other in fn's CFG.
func (b *Block) Dominates(other *Block) bool {
	return b != nil && other != nil && b.Function == other.Function && b.domPre <= other.domPre && other.domPost <= b.domPost
}

// SetDomInterval sets the dominator DFS timestamps on b.
func (b *Block) SetDomInterval(pre, post int) {
	if b != nil {
		b.domPre, b.domPost = pre, post
	}
}

// DomPre returns the dominator DFS entry timestamp.
func (b *Block) DomPre() int {
	if b == nil {
		return 0
	}
	return b.domPre
}

// DomPost returns the dominator DFS exit timestamp.
func (b *Block) DomPost() int {
	if b == nil {
		return 0
	}
	return b.domPost
}

// Inst records one MIR instruction with operands, metadata, and memory refs.
type Inst struct {
	ID        ValueID
	Index     int32
	Args      []ValueID
	Token     token.Token
	CommaOk   bool
	FieldIdx  int
	Heap      bool
	ChanDir   types.ChanDir
	IsString  bool
	Asserted  types.Type
	Call      *CallCommon
	PhiEdges  []PhiEdge
	Select    *SelectData
	Targets   []*Block
	Operation Op
	Type      types.Type
	Position  token.Pos
	Block     *Block
	Reads     []MemoryRef
	Writes    []MemoryRef
}

// EvalValue evaluates step over the value DAG at root in O(V+E) using flat slices, returning onCycle on cycles.
func EvalValue[T any](fn *Func, root ValueID, onCycle T, step func(v *Value, rec func(ValueID) T) T) T {
	var zero T
	if fn == nil || step == nil || fn.Value(root) == nil {
		return zero
	}
	st, memo := make([]uint8, len(fn.Values)), make([]T, len(fn.Values))
	var rec func(ValueID) T
	rec = func(id ValueID) T {
		v := fn.Value(id)
		if v == nil {
			return zero
		}
		if st[id] == 2 {
			return memo[id]
		}
		if st[id] == 1 {
			return onCycle
		}
		st[id] = 1
		memo[id] = step(v, rec)
		st[id] = 2
		return memo[id]
	}
	return rec(root)
}

// Origins yields reachable leaf Values from root without allocating result slices, peeling OpChangeType, OpConvert, and OpPhi.
func Origins(fn *Func, root ValueID) iter.Seq[*Value] {
	return func(yield func(*Value) bool) {
		if fn == nil || fn.Value(root) == nil {
			return
		}
		seen := make([]uint64, (len(fn.Values)+63)/64)
		var walk func(ValueID) bool
		walk = func(id ValueID) bool {
			v := fn.Value(id)
			if v == nil || seen[id>>6]&(1<<(id&63)) != 0 {
				return true
			}
			seen[id>>6] |= 1 << (id & 63)
			if d := v.Def; d != nil {
				if (d.Operation == OpChangeType || d.Operation == OpConvert) && len(d.Args) > 0 {
					return walk(d.Args[0])
				}
				if d.Operation == OpPhi {
					if len(d.PhiEdges) > 0 {
						return !slices.ContainsFunc(d.PhiEdges, func(e PhiEdge) bool { return !walk(e.Value) })
					}
					if len(d.Args) > 0 {
						return !slices.ContainsFunc(d.Args, func(a ValueID) bool { return !walk(a) })
					}
				}
			}
			return yield(v)
		}
		walk(root)
	}
}

// SolveCFG runs RPO abstract interpretation over an n-node CFG with a circular worklist and saturating uint8 visit counts.
func SolveCFG[S any](n int, succs func(int) []int, entry int, init S, join func(dst *S, src S, visits uint8) bool, step func(blockIdx int, in S, emitEdge func(to int, out S)) error) ([]S, error) {
	if n <= 0 {
		return nil, nil
	}
	states := make([]S, n)
	if entry < 0 || entry >= n || step == nil {
		return states, nil
	}
	const fSeen, fReach, fQ = 1, 2, 4
	fl, vis, rank, q := make([]uint8, n), make([]uint8, n), make([]int, n), make([]int, n)
	for i := range rank {
		rank[i] = n
	}
	rank[entry] = 0
	if succs != nil {
		r := n
		var dfs func(int)
		dfs = func(b int) {
			fl[b] |= fSeen
			for _, nx := range succs(b) {
				if nx >= 0 && nx < n && fl[nx]&fSeen == 0 {
					dfs(nx)
				}
			}
			r--
			rank[b] = r
		}
		dfs(entry)
	}
	hd, tl, cnt := 0, 0, 0
	enq := func(b int) {
		if fl[b]&fQ != 0 {
			return
		}
		fl[b] |= fQ
		if cnt > 0 && rank[b] < rank[q[hd]] {
			hd = (hd + n - 1) % n
			q[hd] = b
		} else {
			q[tl], tl = b, (tl+1)%n
		}
		cnt++
	}
	emit := func(to int, out S) {
		if to < 0 || to >= n {
			return
		}
		if fl[to]&fReach == 0 {
			states[to], fl[to] = out, fl[to]|fReach
			enq(to)
		} else if join != nil && join(&states[to], out, vis[to]) {
			enq(to)
		}
	}
	states[entry], fl[entry] = init, fl[entry]|fReach
	for enq(entry); cnt > 0; {
		b := q[hd]
		hd, cnt, fl[b] = (hd+1)%n, cnt-1, fl[b]&^fQ
		if vis[b] < 255 {
			vis[b]++
		}
		if err := step(b, states[b], emit); err != nil {
			return nil, err
		}
	}
	return states, nil
}

// VerifyModule checks structural, SSA, dominator, call-graph, memory, effect, and escape invariants.
func VerifyModule(module *Module) error {
	v := verifier{m: module, funcs: map[*Func]bool{}, mem: map[memKey]bool{}, esc: map[escKey]bool{}}
	if !v.req(module != nil && module.Entry != nil && len(module.Functions) > 0 && module.Functions[0] == module.Entry, "bad entry") {
		return v.err
	}
	for _, p := range module.Proofs {
		switch p.Rule {
		case ProofMemoryUnknown, ProofMemoryRegion, ProofMemoryRange, ProofPointerClass:
			k := memKey{
				rule:   p.Rule,
				fn:     p.Function,
				pos:    p.Position,
				origin: p.Origin,
				mode:   p.AccessMode,
			}
			if p.Rule != ProofMemoryUnknown {
				k.hasAcc, k.acc = p.HasMemoryAccess, p.MemoryAccess
			}
			v.mem[k] = true
		case ProofEscapeAnalysis:
			v.esc[escKey{
				fn:     p.Function,
				subj:   p.Subject,
				reason: p.Reason,
				pos:    p.Position,
				origin: p.Origin,
			}] = true
		}
	}
	for _, fn := range module.Functions {
		if !v.req(fn != nil && !v.funcs[fn], "nil or dup func") {
			return v.err
		}
		v.funcs[fn] = true
		if v.funcIR(fn); v.err != nil {
			return v.err
		}
	}
	v.callEdges()
	return v.err
}

// Verify runs lightweight SSA dominance and CFG checks across m.
func (m *Module) Verify() error {
	if m == nil {
		return diag.Errorf("ruraq: nil ModuleIR")
	}
	errs := make([]error, 0, len(m.Functions))
	for _, fn := range m.Functions {
		errs = append(errs, fn.Verify())
	}
	return errors.Join(errs...)
}

// Verify runs lightweight SSA dominance and CFG checks on fn.
func (fn *Func) Verify() error {
	if fn == nil || len(fn.Blocks) == 0 {
		return nil
	}
	var errs []error
	add := func(f string, a ...any) { errs = append(errs, diag.Errorf(f, a...)) }
	def := make([]*Block, len(fn.Values))
	for _, v := range fn.Values {
		if v != nil && v.Def != nil && int(v.ID) < len(def) {
			def[v.ID] = v.Def.Block
		}
	}
	for i, b := range fn.Blocks {
		if b.Function != fn || b.Index != i {
			add("%s: b%d meta", fn.Name, i)
		}
		if slices.ContainsFunc(b.Successors, func(s *Block) bool { return !slices.Contains(s.Predecessors, b) }) {
			add("%s: b%d pred", fn.Name, b.Index)
		}
		nonPhi := false
		for _, in := range b.Instructions {
			if in.Block != b {
				add("%s: i%d blk", fn.Name, in.ID)
			}
			if in.Operation == OpPhi {
				if nonPhi || len(in.PhiEdges) != len(b.Predecessors) {
					add("%s: b%d phi", fn.Name, b.Index)
				}
				continue
			}
			nonPhi = true
			if slices.ContainsFunc(in.Args, func(a ValueID) bool { return int(a) < len(def) && def[a] != nil && !def[a].Dominates(b) }) {
				add("%s: b%d dom", fn.Name, b.Index)
			}
		}
	}
	return errors.Join(errs...)
}

type memKey struct {
	rule   ProofKind
	fn     string
	pos    token.Pos
	origin *Value
	mode   MemoryAccessMode
	hasAcc bool
	acc    MemoryAccess
}

type escKey struct {
	fn, subj, reason string
	pos              token.Pos
	origin           *Value
}

type verifier struct {
	m      *Module
	fn     *Func
	funcs  map[*Func]bool
	mem    map[memKey]bool
	esc    map[escKey]bool
	blocks map[*Block]bool
	ord    map[*Inst]int
	fnName string
	res    RegionResolver
	err    error
}

func (v *verifier) req(ok bool, msg string) bool {
	if !ok && v.err == nil {
		v.err = diag.Errorf("ruraq: compiler IR invariant failed: %s", msg)
	}
	return v.err == nil
}

func (v *verifier) has(k memKey, rules ...ProofKind) bool {
	for _, r := range rules {
		if k.rule = r; !v.mem[k] {
			return false
		}
	}
	return true
}

func (v *verifier) callEdges() {
	modE, fnE := map[*CallEdge]int{}, map[*CallEdge]int{}
	for _, e := range v.m.CallEdges {
		if !v.req(e != nil, "nil call") {
			return
		}
		modE[e]++
	}
	for _, fn := range v.m.Functions {
		for _, e := range fn.Calls {
			if !v.req(e != nil && e.Caller == fn, "bad call") {
				return
			}
			fnE[e]++
		}
	}
	for _, e := range v.m.CallEdges {
		c, cs, fp := e.Caller, e.CallSite, e.FunctionParameter
		badArg := func(id ValueID) bool { return c.Value(id) == nil }
		v.req(cs != nil && modE[e] == 1 && fnE[e] == 1 && v.funcs[c] &&
			(e.Callee == nil && e.External || e.Callee != nil && v.funcs[e.Callee] && !e.External) &&
			cs.Block != nil && cs.Block.Function == c && IsCallOperation(cs.Operation) && slices.Contains(cs.Block.Instructions, cs) &&
			(fp == nil || fp.Function == c && fp.Kind == ValParam) &&
			!slices.ContainsFunc(e.Arguments, badArg) && !slices.ContainsFunc(e.Captures, badArg), "bad call")
	}
	v.req(len(fnE) == len(modE), "missing call")
}

func (v *verifier) funcIR(fn *Func) {
	if !v.req(len(fn.Values) > 0 && fn.Values[0] == nil, "no ValueID 0") {
		return
	}
	v.fn, v.fnName, v.res = fn, fn.QualifiedName(), RegionResolver{Module: v.m}
	if fn.Source != nil {
		v.res.Sizes = fn.Source.TypesSizes
	}
	v.blocks, v.ord = map[*Block]bool{}, map[*Inst]int{}
	for i, b := range fn.Blocks {
		if !v.req(b != nil && !v.blocks[b] && b.Index == i && b.Function == fn, "bad blk") {
			return
		}
		v.blocks[b] = true
		for j, in := range b.Instructions {
			_, dup := v.ord[in]
			if !v.req(!dup && in != nil && in.Block == b && in.Operation != OpUnknown, "bad inst") {
				return
			}
			v.ord[in] = j
			wR, wW := InstructionMemoryOperands(in)
			v.memRefs(in, wR, in.Reads, MemoryRead)
			v.memRefs(in, wW, in.Writes, MemoryWrite)
		}
	}
	for i, val := range fn.Values[1:] {
		id := ValueID(i + 1)
		if !v.req(val != nil && val.Function == fn && val.ID == id, "bad id") {
			return
		}
		d, idx := val.Def, val.Index
		bad := val.Kind != ValInstr && d != nil
		switch val.Kind {
		case ValInstr:
			_, ok := v.ord[d]
			bad = !ok || d.ID != id
		case ValParam:
			bad = bad || idx < 0 || idx >= len(fn.Params) || fn.Params[idx] != id
		case ValFreeVar:
			bad = bad || idx < 0 || idx >= len(fn.FreeVars) || fn.FreeVars[idx] != id
		case ValConst:
			bad = bad || val.Type == nil
		case ValGlobal:
			bad = bad || val.Global == nil
		case ValFunc:
			bad = bad || val.Callee == nil && val.ExtFunc == nil
		case ValInvalid:
			bad = true
		}
		if bad {
			v.req(false, fmt.Sprintf("bad value %d (%s, kind %d) in %s", id, val.Name, val.Kind, v.fnName))
			return
		}
		seenU := map[*Inst]bool{}
		for _, u := range val.Users {
			if seenU[u] || u == nil || !v.blocks[u.Block] || !slices.Contains(u.Args, id) {
				v.req(false, fmt.Sprintf("bad user of value %d in %s: %v", id, v.fnName, u))
				return
			}
			seenU[u] = true
		}
	}
	for _, b := range fn.Blocks {
		v.req(!slices.ContainsFunc(b.Successors, func(s *Block) bool { return !v.blocks[s] || !slices.Contains(s.Predecessors, b) }) &&
			!slices.ContainsFunc(b.Predecessors, func(p *Block) bool { return !v.blocks[p] || !slices.Contains(p.Successors, b) }), "bad CFG")
		for _, in := range b.Instructions {
			v.instSSA(b, in)
		}
	}
	v.dom()
	for i, accs := range [2]map[MemoryAccess]struct{}{fn.Effects.ReadAccesses, fn.Effects.WriteAccesses} {
		k := memKey{fn: v.fnName, pos: fn.Pos, mode: MemoryRead + MemoryAccessMode(i), hasAcc: true}
		for acc := range accs {
			k.origin, k.acc = MemoryRegionOwnerValue(acc.Region), acc
			v.req(v.has(k, ProofMemoryRegion, ProofMemoryRange), "effect witness")
		}
	}
	v.escapes()
}

func (v *verifier) instSSA(b *Block, in *Inst) {
	fn := v.fn
	if in.ID != NoValue {
		val := fn.Value(in.ID)
		v.req(val != nil && val.Def == in && SameType(val.Type, in.Type), "bad res")
	}
	for _, a := range in.Args {
		if a != NoValue {
			val := fn.Value(a)
			v.req(val != nil && val.Type != nil && slices.Contains(val.Users, in) && (in.Operation == OpPhi || v.avail(val, b, in)), "bad arg")
		}
	}
	s, t := b.Successors, in.Targets
	switch in.Operation {
	case OpPhi:
		if !v.req(len(in.PhiEdges) == len(b.Predecessors) && len(in.Args) == len(in.PhiEdges) && len(t) == 0, "bad phi") {
			return
		}
		for i, e := range in.PhiEdges {
			val := fn.Value(e.Value)
			v.req(e.Pred == b.Predecessors[i] && val != nil && in.Args[i] == e.Value && SameType(val.Type, in.Type) && v.avail(val, e.Pred, nil), "bad phi")
		}
	case OpIf:
		v.req(len(t) == 2 && (len(s) == 2 && t[0] == s[0] && t[1] == s[1] || len(s) == 1 && t[0] == s[0] && t[1] == s[0]), "bad if")
	case OpJump:
		v.req(len(t) == 1 && len(s) == 1 && t[0] == s[0], "bad jump")
	default:
		v.req(len(t) == 0, "bad tgts")
	}
}

func (v *verifier) dom() {
	fn, blks := v.fn, v.blocks
	dp := fn.DomPreorder()
	if !v.req(len(dp) == len(fn.Blocks) && (len(fn.Blocks) == 0 || dp[0] == fn.Blocks[0] && fn.Blocks[0].Idom == nil) &&
		!slices.ContainsFunc(dp, func(b *Block) bool { return !blks[b] }), "bad dom") {
		return
	}
	par, pre, post := make([]int, len(fn.Blocks)), map[int]bool{}, map[int]bool{}
	for i, b := range fn.Blocks {
		if !v.req(b.domPre > 0 && b.domPost > b.domPre && !pre[b.domPre] && !post[b.domPost] &&
			(i == 0 || blks[b.Idom] && b.Idom.Dominates(b)), "bad dom") {
			return
		}
		pre[b.domPre], post[b.domPost] = true, true
		seenC := map[*Block]bool{}
		for _, c := range b.Dominees {
			if !v.req(!seenC[c] && blks[c] && c.Idom == b && b.domPre < c.domPre && c.domPost < b.domPost, "bad dom") {
				return
			}
			seenC[c] = true
			par[c.Index]++
		}
		if len(b.Dominees) > 1 {
			s := slices.Clone(b.Dominees)
			slices.SortFunc(s, func(x, y *Block) int { return cmp.Compare(x.domPre, y.domPre) })
			for j := 1; j < len(s); j++ {
				v.req(s[j-1].domPost < s[j].domPre, "bad dom")
			}
		}
	}
	for i, p := range par {
		v.req(i == 0 && p == 0 || i != 0 && p == 1, "bad dom")
	}
}

func (v *verifier) avail(val *Value, b *Block, use *Inst) bool {
	if val == nil || b == nil || val.Function != b.Function {
		return false
	}
	if val.Kind != ValInstr {
		return true
	}
	d := val.Def
	if d == nil || d.Block == nil {
		return false
	}
	if d.Block != b {
		return d.Block.Dominates(b)
	}
	di, ok := v.ord[d]
	return ok && (use == nil || di < v.ord[use])
}

func (v *verifier) memRefs(in *Inst, want []ValueID, refs []MemoryRef, mode MemoryAccessMode) {
	if !v.req(len(want) == len(refs), "mem count") {
		return
	}
	for i, id := range want {
		l, r := refs[i], v.res.Reference(v.fn, id)
		pc, vt, regs := l.PointerClass, l.ValueType, l.Regions
		var b *types.Basic
		if vt != nil {
			b, _ = types.Unalias(vt).Underlying().(*types.Basic)
		}
		if !v.req(l.Origin == r.Origin && pc == r.PointerClass && SameType(l.Type, r.Type) && SameType(vt, r.ValueType) &&
			l.Size == r.Size && l.Range == r.Range && l.Alignment == r.Alignment && l.Lifetime == r.Lifetime &&
			l.Mutable == r.Mutable && l.Nullable == r.Nullable && l.Unknown == r.Unknown && slices.Equal(regs, r.Regions) &&
			l.Size >= 0 && l.Alignment >= 0 && (!l.Range.SizeKnown || l.Range.Size >= 0) &&
			(!l.Unknown || len(regs) == 0) && (!l.Mutable || len(regs) > 0) &&
			(pc != isa.VerifierScalar || !IsPointerType(vt) && !IsSliceType(vt) && (b == nil || b.Kind() != types.String)), "bad mem") {
			return
		}
		k := memKey{fn: v.fnName, pos: in.Position, origin: MemoryRefOriginValue(l), mode: mode}
		if l.Unknown || len(regs) == 0 {
			v.req(v.has(k, ProofMemoryUnknown), "mem witness")
			continue
		}
		k.hasAcc = true
		for _, reg := range regs {
			v.req(reg.Kind != RegionUnknown && (reg.Owner != nil || reg.Global != nil), "bad region")
			k.acc = MemoryAccess{Region: reg, Range: l.Range}
			v.req(v.has(k, ProofMemoryRegion, ProofMemoryRange) &&
				(pc == isa.VerifierScalar || pc == isa.VerifierUnknownPointer || v.has(k, ProofPointerClass)), "mem witness")
		}
	}
}

func (v *verifier) escapes() {
	if len(v.m.EscapeSummaries) == 0 {
		return
	}
	fn := v.fn
	s, ok := v.m.EscapeSummaries[fn]
	if !v.req(ok, "no escape") {
		return
	}
	seenR, seenP, seenC := map[MemoryRegion]bool{}, map[int]bool{}, map[int]bool{}
	for f := range s.Facts {
		if !v.req(f.Origin != nil, "lifetime witness") {
			return
		}
		rg := f.Region
		seenR[rg] = true
		if rg.Kind == RegionBorrowed {
			seenP[rg.ParameterIndex] = true
		} else if rg.Kind == RegionCaptured {
			seenC[rg.CaptureIndex] = true
		}
		v.req(v.esc[escKey{
			fn:     v.fnName,
			subj:   fmt.Sprintf("%s rooted at %s crosses a lifetime boundary", f.Origin, MemoryRegionOwnerName(rg)),
			reason: f.Reason,
			pos:    f.Position,
			origin: f.Origin,
		}], "lifetime witness")
	}
	for r := range s.Regions {
		v.req(seenR[r], "esc region")
	}
	for i := range s.Parameters {
		v.req(i >= 0 && i < len(fn.Params) && seenP[i], "esc param")
	}
	for i := range s.Captures {
		v.req(i >= 0 && i < len(fn.FreeVars) && seenC[i], "esc cap")
	}
}

// IsCallOperation reports whether op is a direct, deferred, or async call.
func IsCallOperation(op Op) bool { return op == OpCall || op == OpGo || op == OpDefer }

// RangeFuncIteratorStopsOnFalse proves an iterator returns whenever yield returns false.
func RangeFuncIteratorStopsOnFalse(plan FunctionParameterPlan) bool {
	if plan.Parameter == nil || plan.Parameter.Function == nil || len(plan.Calls) == 0 {
		return false
	}
	fn, callBlks := plan.Parameter.Function, map[*Block]bool{}
	for _, c := range plan.Calls {
		if c == nil || c.Block == nil || !IsBool(c.Type) || c.ID == NoValue {
			return false
		}
		callBlks[c.Block] = true
	}
	st := map[*Block]uint8{}
	var allRet func(*Block) bool
	allRet = func(b *Block) bool {
		if b == nil || callBlks[b] || st[b] == 1 || len(b.Instructions) == 0 {
			return false
		}
		if st[b] == 2 || b.Instructions[len(b.Instructions)-1].Operation == OpReturn {
			st[b] = 2
			return true
		}
		st[b] = 1
		if len(b.Successors) == 0 || slices.ContainsFunc(b.Successors, func(s *Block) bool { return !allRet(s) }) {
			return false
		}
		st[b] = 2
		return true
	}
	for _, c := range plan.Calls {
		v := fn.Value(c.ID)
		if v == nil || len(v.Users) == 0 {
			return false
		}
		var tgt *Block
		for _, u := range v.Users {
			if u == nil || len(u.Args) != 1 || u.Args[0] != c.ID {
				return false
			}
			if u.Operation == OpIf && len(u.Targets) == 2 && u.Targets[1] != nil && tgt == nil {
				tgt = u.Targets[1]
				continue
			}
			neg := fn.Value(u.ID)
			if u.Operation != OpUnOp || u.Token != token.NOT || neg == nil || len(neg.Users) == 0 {
				return false
			}
			for _, k := range neg.Users {
				if k == nil || k.Operation != OpIf || len(k.Args) != 1 || k.Args[0] != u.ID || len(k.Targets) != 2 || k.Targets[0] == nil || tgt != nil {
					return false
				}
				tgt = k.Targets[0]
			}
		}
		if tgt == nil || !allRet(tgt) {
			return false
		}
	}
	return true
}

func forEachInstVal(fn *Func, f func(*Inst, *ValueID)) {
	for _, b := range fn.Blocks {
		for _, in := range b.Instructions {
			for i := range in.Args {
				f(in, &in.Args[i])
			}
			for i := range in.PhiEdges {
				f(in, &in.PhiEdges[i].Value)
			}
			if c := in.Call; c != nil {
				f(in, &c.Value)
				for i := range c.Args {
					f(in, &c.Args[i])
				}
			}
			if s := in.Select; s != nil {
				for i := range s.States {
					f(in, &s.States[i].Chan)
					f(in, &s.States[i].Send)
				}
			}
		}
	}
}

// ReplaceValueUses rewrites every use of oldID in fn to newID.
func ReplaceValueUses(fn *Func, oldID, newID ValueID) {
	if fn == nil || oldID == NoValue || newID == NoValue || oldID == newID {
		return
	}
	forEachInstVal(fn, func(_ *Inst, p *ValueID) {
		if *p == oldID {
			*p = newID
		}
	})
	for _, e := range fn.Calls {
		if e == nil {
			continue
		}
		for i, a := range e.Arguments {
			if a == oldID {
				e.Arguments[i] = newID
			}
		}
		for i, c := range e.Captures {
			if c == oldID {
				e.Captures[i] = newID
			}
		}
	}
}

// RebuildValueUsers recomputes every Value.Users slice in fn from its instructions.
func RebuildValueUsers(fn *Func) {
	if fn == nil {
		return
	}
	for _, block := range fn.Blocks {
		for _, in := range block.Instructions {
			if in.Operation == OpPhi {
				in.Args = in.Args[:0]
				for _, edge := range in.PhiEdges {
					in.Args = append(in.Args, edge.Value)
				}
			}
		}
	}
	for _, v := range fn.Values {
		if v != nil {
			v.Users = v.Users[:0]
		}
	}
	forEachInstVal(fn, func(inst *Inst, p *ValueID) {
		if v := fn.Value(*p); v != nil && !slices.Contains(v.Users, inst) {
			v.Users = append(v.Users, inst)
		}
	})
}

// RemoveCallEdgesForSites deletes call edges whose CallSite is in sites from fn and module.
func RemoveCallEdgesForSites(module *Module, fn *Func, sites map[*Inst]bool) {
	if module == nil || fn == nil || len(sites) == 0 {
		return
	}
	rem := map[*CallEdge]bool{}
	fn.Calls = slices.DeleteFunc(fn.Calls, func(e *CallEdge) bool {
		if e != nil && sites[e.CallSite] {
			rem[e] = true
			return true
		}
		return false
	})
	if len(rem) > 0 {
		module.CallEdges = slices.DeleteFunc(module.CallEdges, func(e *CallEdge) bool { return rem[e] })
	}
}

var opNames = strings.Fields("unknown alloc phi call go defer rundefers store unop binop convert changetype field fieldaddr index indexaddr slice makeslice makemap makechan makeclosure send select lookup mapupdate range next if jump return panic extract changeinterface makeinterface typeassert typeswitch multiconvert slicetoarrayptr")

// String returns the canonical mnemonic for op.
func (op Op) String() string {
	if int(op) < len(opNames) {
		return opNames[op]
	}
	return fmt.Sprintf("op(%d)", op)
}

// FormatModule returns a deterministic representation of m.
func FormatModule(m *Module) string {
	if m == nil {
		return "<nil module>"
	}
	out := make([]string, len(m.Functions))
	for i, fn := range m.Functions {
		out[i] = FormatFunc(fn)
	}
	return strings.Join(out, "\n")
}

// String formats m using FormatModule.
func (m *Module) String() string { return FormatModule(m) }

// FormatFunc returns a deterministic representation of fn.
func FormatFunc(fn *Func) string {
	if fn == nil {
		return "<nil func>"
	}
	var b strings.Builder
	fmt.Fprintf(&b, "func %s(", fn.QualifiedName())
	for i, pid := range fn.Params {
		if i > 0 {
			b.WriteString(", ")
		}
		if v := fn.Value(pid); v != nil {
			fmt.Fprintf(&b, "%s %v", v, v.Type)
		} else {
			fmt.Fprintf(&b, "v%d", pid)
		}
	}
	b.WriteString(") {\n")
	for _, bl := range fn.Blocks {
		if bl == nil {
			continue
		}
		fmt.Fprintf(&b, "b%d:\n", bl.Index)
		for _, in := range bl.Instructions {
			if in != nil {
				fmt.Fprintf(&b, "  %s\n", formatInst(fn, in))
			}
		}
	}
	b.WriteString("}\n")
	return b.String()
}

// String formats fn using FormatFunc.
func (fn *Func) String() string { return FormatFunc(fn) }

// String formats b as its block label.
func (b *Block) String() string {
	if b == nil {
		return "<nil block>"
	}
	return fmt.Sprintf("b%d", b.Index)
}

// String formats in deterministically.
func (in *Inst) String() string {
	if in == nil {
		return "<nil inst>"
	}
	if in.Block != nil {
		return formatInst(in.Block.Function, in)
	}
	return formatInst(nil, in)
}

func blkRef(b *Block) string {
	if b == nil {
		return "<nil>"
	}
	return b.String()
}

func formatInst(fn *Func, in *Inst) string {
	var b strings.Builder
	if in.ID != NoValue {
		fmt.Fprintf(&b, "%s = ", valRef(fn, in.ID))
	}
	b.WriteString(in.Operation.String())
	if in.Token != 0 {
		fmt.Fprintf(&b, " %s", in.Token)
	}
	sep := func(i int, p string) {
		if i == 0 {
			b.WriteString(p)
		} else {
			b.WriteString(", ")
		}
	}
	if in.Operation == OpPhi && len(in.PhiEdges) > 0 {
		for i, e := range in.PhiEdges {
			sep(i, " ")
			fmt.Fprintf(&b, "[%s: %s]", blkRef(e.Pred), valRef(fn, e.Value))
		}
	} else {
		for i, a := range in.Args {
			sep(i, " ")
			b.WriteString(valRef(fn, a))
		}
	}
	for i, t := range in.Targets {
		sep(i, " -> ")
		b.WriteString(blkRef(t))
	}
	return b.String()
}

func valRef(fn *Func, id ValueID) string {
	if id == NoValue {
		return "_"
	}
	if v := fn.Value(id); v != nil {
		return v.String()
	}
	return fmt.Sprintf("v%d", id)
}

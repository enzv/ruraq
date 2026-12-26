// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loader

import (
	"encoding/binary"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"hash/fnv"
	"maps"
	"math/big"
	"slices"
	"sort"
	"strings"
	"unicode/utf8"

	"golang.org/x/tools/go/ssa"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/mir"
	"ruraq.dev/internal/obj"
)

// GlobalPlanHooks supplies map-descriptor and netip initializer callbacks
// needed during static global freezing without importing sibling packages.
type GlobalPlanHooks struct {
	IsMapDescriptor       func(global *mir.Global, ruraqPackagePath string) bool
	IsMapDescriptorObject func(object *types.Var, pkg *SourcePackage, ruraqPackagePath string) bool
	ResolveNetipInit      func(layout *mir.GlobalLayout, global *mir.Global) (any, error)
	IsBPFArrayGlobal      func(global *mir.Global, ruraqPackagePath string) bool
}

const (
	maxFoldedOnceTableBytes = mir.MaxRodataBlobBytes
	maxPureEvalSteps        = 500000
	maxPureCallDepth        = 8
)

func unparen(e ast.Expr) ast.Expr {
	for {
		p, ok := e.(*ast.ParenExpr)
		if !ok {
			return e
		}
		e = p.X
	}
}

func underOf[T types.Type](t types.Type) (z T, ok bool) {
	if t != nil {
		z, ok = types.Unalias(t).Underlying().(T)
	}
	return
}

func isByteType(t types.Type) bool {
	b, ok := underOf[*types.Basic](t)
	return ok && (b.Kind() == types.Byte || b.Kind() == types.Uint8)
}
func isPointerType(t types.Type) bool { return mir.IsPointerType(t) }
func isZeroArray(t types.Type) bool   { a, ok := underOf[*types.Array](t); return ok && a.Len() == 0 }
func IsZeroSizedStructType(t types.Type) bool {
	s, ok := underOf[*types.Struct](t)
	return ok && s.NumFields() == 0
}
func IsSyncOnceType(t types.Type) bool { return isNamedType(t, "sync", "Once") }
func isGodebugPtr(t types.Type) bool   { return mir.IsNamedPointerType(t, "internal/godebug", "Setting") }
func isROSlice(t types.Type) bool {
	s, ok := underOf[*types.Slice](t)
	return ok && mir.IsMemoryType(s.Elem())
}
func isROStrSlice(t types.Type) bool {
	s, ok := underOf[*types.Slice](t)
	return ok && mir.IsStringType(s.Elem())
}
func isROStructPtrSlice(t types.Type) bool {
	s, ok := underOf[*types.Slice](t)
	return ok && IsReadOnlyStructPointerGlobalType(s.Elem())
}
func IsReadOnlyStringMapGlobalType(t types.Type) bool {
	m, ok := underOf[*types.Map](t)
	return ok && mir.IsStringType(m.Key()) && (mir.IsScalar(m.Elem()) || mir.IsStringType(m.Elem()))
}
func isROMemPtr(t types.Type) bool {
	p, ok := underOf[*types.Pointer](t)
	return ok && !isGodebugPtr(t) && !IsReadOnlyStructPointerGlobalType(t) && mir.IsMemoryType(p.Elem())
}
func isOnceFuncType(t types.Type) bool {
	s, ok := underOf[*types.Signature](t)
	return ok && s.Recv() == nil && s.Params().Len() == 0 && s.Results().Len() == 0
}
func isHydratedFuncType(t types.Type) bool {
	s, ok := underOf[*types.Signature](t)
	return ok && s.Recv() == nil && !isOnceFuncType(t)
}
func isLoadTimeVar(o *types.Var, rootPkg string) bool {
	return o != nil && o.Exported() && o.Pkg() != nil && rootPkg != "" && o.Pkg().Path() == rootPkg && mir.IsMemoryType(o.Type())
}

func IsUniqueHandleType(t types.Type) (types.Type, bool) {
	if !isNamedType(t, "unique", "Handle") {
		return nil, false
	}
	n, _ := types.Unalias(t).(*types.Named)
	if ta := n.TypeArgs(); ta != nil && ta.Len() == 1 {
		return ta.At(0), true
	}
	if st, ok := n.Underlying().(*types.Struct); ok && st.NumFields() == 1 {
		if p, ok := underOf[*types.Pointer](st.Field(0).Type()); ok {
			return p.Elem(), true
		}
	}
	return nil, false
}

func IsReadOnlyStructPointerGlobalType(t types.Type) bool {
	p, ok := underOf[*types.Pointer](t)
	if !ok {
		return false
	}
	st, ok := underOf[*types.Struct](p.Elem())
	if !ok || st.NumFields() == 0 {
		return false
	}
	hasSl := false
	for i := range st.NumFields() {
		if ft := st.Field(i).Type(); isROSlice(ft) {
			hasSl = true
		} else if !isZeroArray(ft) && !IsZeroSizedStructType(ft) && !mir.IsScalar(ft) {
			return false
		}
	}
	return hasSl
}

func isROStructVal(t types.Type) bool {
	if t == nil || mir.IsMemoryType(t) || mir.IsNetipType(t) || IsSyncOnceType(t) {
		return false
	}
	if _, ok := IsUniqueHandleType(t); ok {
		return false
	}
	seen := map[types.Type]bool{}
	var walk func(types.Type) bool
	walk = func(t types.Type) bool {
		if t == nil {
			return false
		}
		u := types.Unalias(t)
		st, ok := u.Underlying().(*types.Struct)
		if seen[u] || !ok || st.NumFields() == 0 {
			return false
		}
		seen[u] = true
		defer delete(seen, u)
		nonMem := false
		for i := range st.NumFields() {
			ft := st.Field(i).Type()
			if isZeroArray(ft) || IsZeroSizedStructType(ft) {
				nonMem = nonMem || !mir.IsMemoryType(ft)
			} else if mir.IsStringType(ft) || isPointerType(ft) || walk(ft) {
				nonMem = true
			} else if !mir.IsMemoryType(ft) {
				return false
			}
		}
		return nonMem
	}
	return walk(t)
}

func isSyncAtomicWrite(fn *types.Func) bool {
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "sync/atomic" {
		return false
	}
	sig, ok := fn.Type().(*types.Signature)
	if !ok {
		return false
	}
	ops := []string{"CompareAndSwap", "Add", "And", "Or", "Store", "Swap"}
	if r := sig.Recv(); r != nil {
		t := types.Unalias(r.Type())
		if p, ok := t.(*types.Pointer); ok {
			t = types.Unalias(p.Elem())
		}
		n, ok := t.(*types.Named)
		return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "sync/atomic" && n.Obj().Name() != "Pointer" && slices.Contains(ops, fn.Name())
	}
	for _, p := range ops {
		if s, ok := strings.CutPrefix(fn.Name(), p); ok {
			return slices.Contains([]string{"Int32", "Int64", "Uint32", "Uint64", "Uintptr", "Pointer"}, s)
		}
	}
	return false
}

func isDisabledFeatureVar(o *types.Var) bool {
	return o != nil && !o.IsField() && o.Pkg() != nil && o.Name() == "Enabled" && mir.IsBool(o.Type()) &&
		slices.Contains([]string{"internal/race", "internal/asan", "internal/msan", "crypto/internal/fips140"}, o.Pkg().Path())
}

func isRootedInInternalCPU(e ast.Expr, info *types.Info) bool {
	isCPU := func(o types.Object) bool { return o != nil && o.Pkg() != nil && o.Pkg().Path() == "internal/cpu" }
	for e != nil && info != nil {
		switch x := unparen(e).(type) {
		case *ast.Ident:
			return isCPU(info.Uses[x])
		case *ast.SelectorExpr:
			if isCPU(info.Uses[x.Sel]) {
				return true
			}
			if bt := info.TypeOf(x.X); bt != nil {
				t := types.Unalias(bt)
				if p, ok := t.(*types.Pointer); ok {
					t = types.Unalias(p.Elem())
				}
				if n, ok := t.(*types.Named); ok && isCPU(n.Obj()) {
					return true
				}
			}
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		default:
			return false
		}
	}
	return false
}

func HasOrdinaryPackageGlobalsIR(m *mir.Module, pkg string, h GlobalPlanHooks) bool {
	for g := range ReferencedPackageGlobalsIR(m) {
		if IsOrdinaryPackageGlobalIR(g, pkg, h) {
			return true
		}
	}
	return false
}
func IsOrdinaryPackageGlobalIR(g *mir.Global, pkg string, h GlobalPlanHooks) bool {
	if g == nil || g.Object == nil || IsZeroSizedStructType(g.Object.Type()) || (h.IsMapDescriptor != nil && h.IsMapDescriptor(g, pkg)) || mir.IsChannelType(g.Object.Type()) {
		return false
	}
	_, sent := SentinelErrorCodeObject(g.Object, pkg)
	return !sent
}
func GlobalDataSymbolName(v *types.Var, rootPkg string) string {
	if v.Pkg() == nil || v.Pkg().Path() == rootPkg {
		return v.Name()
	}
	return strings.NewReplacer("/", "_", ".", "_").Replace(v.Pkg().Path()) + "_" + v.Name()
}
func ReferencedPackageGlobalsIR(m *mir.Module) map[*mir.Global]bool {
	used := map[*mir.Global]bool{}
	if m != nil {
		for _, g := range m.Globals {
			if g != nil {
				used[g] = true
			}
		}
	}
	return used
}
func FirstUsedAnyGlobalIR(used map[*mir.Global]bool, pkg string, h GlobalPlanHooks) *mir.Global {
	var cs []*mir.Global
	for g := range used {
		if o := g.Object; o != nil && o.Pkg() != nil && !mir.IsChannelType(o.Type()) && (h.IsMapDescriptor == nil || !h.IsMapDescriptor(g, pkg)) {
			cs = append(cs, g)
		}
	}
	sort.Slice(cs, func(i, j int) bool {
		a, b := cs[i].Object, cs[j].Object
		if a.Pkg().Path() != b.Pkg().Path() {
			return a.Pkg().Path() < b.Pkg().Path()
		}
		return a.Pos() < b.Pos() || (a.Pos() == b.Pos() && a.Name() < b.Name())
	})
	if len(cs) == 0 {
		return nil
	}
	return cs[0]
}
func SentinelErrorCodeObject(o *types.Var, pkg string) (uint64, bool) {
	if o == nil || o.Pkg() == nil {
		return 0, false
	}
	switch o.Pkg().Path() + "." + o.Name() {
	case pkg + ".ErrEmpty":
		return mir.BPFSentinelErrEmpty, true
	case pkg + ".ErrUnavailable":
		return mir.BPFSentinelErrUnavailable, true
	case "io.ErrShortWrite":
		return mir.BPFSentinelErrShortWrite, true
	case "io.EOF":
		return mir.BPFSentinelErrEOF, true
	}
	if !mir.IsErrorType(o.Type()) {
		return 0, false
	}
	h := fnv.New32a()
	_, _ = h.Write([]byte(o.Pkg().Path() + "." + o.Name()))
	return mir.BPFErrorTagSentinel | uint64(max(h.Sum32(), 100)), true
}

// --- IR mutation & aliasing analysis ---

func irCallObj(c *mir.CallCommon) *types.Func {
	if c == nil {
		return nil
	}
	if c.StaticExt != nil {
		return c.StaticExt.Object
	}
	if c.StaticCallee != nil {
		return c.StaticCallee.Object
	}
	return nil
}

func GlobalOrParameterRootIR(fn *mir.Func, id mir.ValueID, vis map[mir.ValueID]bool) (*mir.Global, mir.ValueID, bool) {
	v := fn.Value(id)
	if v == nil || vis[id] {
		return nil, mir.NoValue, false
	}
	switch v.Kind {
	case mir.ValGlobal:
		return v.Global, mir.NoValue, v.Global != nil
	case mir.ValParam:
		return nil, id, true
	case mir.ValInstr:
		if v.Def == nil {
			return nil, mir.NoValue, false
		}
		vis[id] = true
		defer delete(vis, id)
		in := v.Def
		switch in.Operation {
		case mir.OpFieldAddr, mir.OpIndexAddr, mir.OpSlice, mir.OpChangeType, mir.OpConvert:
			if len(in.Args) != 0 {
				return GlobalOrParameterRootIR(fn, in.Args[0], vis)
			}
		case mir.OpUnOp:
			if in.Token == token.MUL && len(in.Args) != 0 {
				return GlobalOrParameterRootIR(fn, in.Args[0], vis)
			}
		case mir.OpPhi:
			var rg *mir.Global
			var rp mir.ValueID
			found := false
			for _, e := range in.PhiEdges {
				if g, p, ok := GlobalOrParameterRootIR(fn, e.Value, vis); ok {
					if found && (rg != g || rp != p) {
						return nil, mir.NoValue, false
					}
					rg, rp, found = g, p, true
				}
			}
			return rg, rp, found
		}
	}
	return nil, mir.NoValue, false
}

func ModifiedPackageGlobalsIR(fns []*mir.Func) map[*mir.Global]bool {
	mod, fnSet, wp := map[*mir.Global]bool{}, make(map[*mir.Func]bool, len(fns)), make(map[*mir.Func]map[mir.ValueID]bool, len(fns))
	for _, fn := range fns {
		fnSet[fn], wp[fn] = true, map[mir.ValueID]bool{}
	}
	mark := func(fn *mir.Func, id mir.ValueID) bool {
		g, p, ok := GlobalOrParameterRootIR(fn, id, map[mir.ValueID]bool{})
		if !ok {
			return false
		}
		if g != nil && !mod[g] {
			mod[g] = true
			return true
		}
		if p != mir.NoValue && !wp[fn][p] {
			wp[fn][p] = true
			return true
		}
		return false
	}
	for ch := true; ch; {
		ch = false
		for _, fn := range fns {
			for _, b := range fn.Blocks {
				for _, in := range b.Instructions {
					if in.Operation == mir.OpStore && len(in.Args) != 0 {
						ch = mark(fn, in.Args[0]) || ch
					} else if in.Operation == mir.OpCall && in.Call != nil {
						c := in.Call
						if isSyncAtomicWrite(irCallObj(c)) && len(c.Args) != 0 {
							ch = mark(fn, c.Args[0]) || ch
						} else if cal := c.StaticCallee; cal != nil && fnSet[cal] {
							for i, p := range cal.Params {
								if i < len(c.Args) && wp[cal][p] {
									ch = mark(fn, c.Args[i]) || ch
								}
							}
						} else {
							for _, a := range c.Args {
								if av := fn.Value(a); av != nil && isPointerType(av.Type) {
									ch = mark(fn, a) || ch
								}
							}
						}
					}
				}
			}
		}
	}
	return mod
}

func storedBPFArrayElemPtr(mod *mir.Module, target *mir.Global, pkg string, h GlobalPlanHooks) (*mir.Func, *mir.Inst) {
	if mod == nil || target == nil || h.IsBPFArrayGlobal == nil {
		return nil, nil
	}
	var isArr func(*mir.Func, mir.ValueID, map[mir.ValueID]bool) bool
	isArr = func(fn *mir.Func, id mir.ValueID, vis map[mir.ValueID]bool) bool {
		v := fn.Value(id)
		if v == nil || v.Kind != mir.ValInstr || v.Def == nil || vis[id] {
			return false
		}
		vis[id] = true
		defer delete(vis, id)
		in := v.Def
		switch in.Operation {
		case mir.OpIndexAddr:
			if len(in.Args) < 2 {
				return false
			}
			if g, _, ok := GlobalOrParameterRootIR(fn, in.Args[0], map[mir.ValueID]bool{}); ok && g != nil && h.IsBPFArrayGlobal(g, pkg) {
				return true
			}
			return isArr(fn, in.Args[0], vis)
		case mir.OpFieldAddr, mir.OpChangeType, mir.OpConvert:
			return len(in.Args) != 0 && isArr(fn, in.Args[0], vis)
		case mir.OpPhi:
			return len(in.PhiEdges) > 0 && !slices.ContainsFunc(in.PhiEdges, func(e mir.PhiEdge) bool { return !isArr(fn, e.Value, vis) })
		}
		return false
	}
	for _, fn := range mod.Functions {
		for _, b := range fn.Blocks {
			for _, in := range b.Instructions {
				if in != nil && in.Operation == mir.OpStore && len(in.Args) >= 2 {
					if g, _, ok := GlobalOrParameterRootIR(fn, in.Args[0], map[mir.ValueID]bool{}); ok && g == target && isArr(fn, in.Args[1], map[mir.ValueID]bool{}) {
						return fn, in
					}
				}
			}
		}
	}
	return nil, nil
}

func FindSyncOnceDoTargetsIR(fns []*mir.Func, used map[*mir.Global]bool) map[*mir.Global]*mir.Func {
	tgts, bad := map[*mir.Global]*mir.Func{}, map[*mir.Global]bool{}
	for _, fn := range fns {
		if fn == nil {
			continue
		}
		for _, b := range fn.Blocks {
			for _, in := range b.Instructions {
				if in == nil {
					continue
				}
				for _, a := range in.Args {
					v := fn.Value(a)
					if v == nil || v.Kind != mir.ValGlobal || v.Global == nil || !used[v.Global] || v.Global.Object == nil || !IsSyncOnceType(v.Global.Object.Type()) {
						continue
					}
					var cb *mir.Func
					if in.Operation == mir.OpCall && in.Call != nil && len(in.Call.Args) == 2 && in.Call.Args[0] == a {
						if o := irCallObj(in.Call); o != nil && o.Pkg() != nil && o.Pkg().Path() == "sync" && o.Name() == "Do" {
							if cv := fn.Value(in.Call.Args[1]); cv != nil {
								if cv.Kind == mir.ValFunc {
									cb = cv.Callee
								} else if cv.Def != nil && cv.Def.Operation == mir.OpMakeClosure && len(cv.Def.Args) == 1 {
									if fv := fn.Value(cv.Def.Args[0]); fv != nil && fv.Kind == mir.ValFunc {
										cb = fv.Callee
									}
								}
							}
						}
					}
					if cb == nil || (tgts[v.Global] != nil && tgts[v.Global] != cb) {
						bad[v.Global] = true
					} else {
						tgts[v.Global] = cb
					}
				}
			}
		}
	}
	for g := range bad {
		delete(tgts, g)
	}
	return tgts
}

type fnValKey struct {
	fn *mir.Func
	id mir.ValueID
}
type roModMode uint8

const (
	roModMap roModMode = iota
	roModStructPtr
	roModStructPtrSlice
	roModSlice
	roModAddr
)

func roModWalk(fns []*mir.Func, fn *mir.Func, id mir.ValueID, mode roModMode, seen map[fnValKey]bool) bool {
	if fn == nil || id == mir.NoValue || seen[fnValKey{fn, id}] {
		return false
	}
	seen[fnValKey{fn, id}] = true
	v := fn.Value(id)
	if v == nil {
		return false
	}
	onlyDeref := func(aid mir.ValueID, next roModMode, chk bool) bool {
		if av := fn.Value(aid); av != nil {
			for _, u := range av.Users {
				if u != nil && (u.Operation != mir.OpUnOp || u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != aid || (chk && roModWalk(fns, fn, u.ID, next, map[fnValKey]bool{}))) {
					return true
				}
			}
		}
		return false
	}
	for _, u := range v.Users {
		if u == nil {
			continue
		}
		if mode == roModMap {
			if (u.Operation == mir.OpLookup && len(u.Args) >= 1 && u.Args[0] == id) || (u.Operation == mir.OpCall && u.Call != nil && u.Call.Builtin == "len") {
				continue
			}
			return true
		}
		switch u.Operation {
		case mir.OpPhi:
			if roModWalk(fns, fn, u.ID, mode, seen) {
				return true
			}
		case mir.OpCall:
			if (mode == roModSlice || mode == roModStructPtrSlice) && u.Call != nil && (u.Call.Builtin == "len" || u.Call.Builtin == "cap" || (mode == roModSlice && u.Call.Builtin == "copy" && len(u.Call.Args) == 2 && u.Call.Args[1] == id && u.Call.Args[0] != id)) {
				continue
			}
			if u.Call == nil || u.Call.StaticCallee == nil || u.Call.IsInvoke {
				return true
			}
			for i, a := range u.Call.Args {
				if a == id && (i >= len(u.Call.StaticCallee.Params) || roModWalk(fns, u.Call.StaticCallee, u.Call.StaticCallee.Params[i], mode, seen)) {
					return true
				}
			}
		case mir.OpBinOp:
			if (mode != roModStructPtr && mode != roModAddr) || (u.Token != token.EQL && u.Token != token.NEQ) {
				return true
			}
		case mir.OpReturn:
			ri := slices.Index(u.Args, id)
			if (mode != roModSlice && mode != roModAddr) || ri < 0 {
				return true
			}
			for _, cr := range fns {
				if cr == nil {
					continue
				}
				for _, b := range cr.Blocks {
					for _, in := range b.Instructions {
						if in == nil || in.Operation != mir.OpCall || in.Call == nil || (in.Call.StaticCallee != fn && !slices.Contains(in.Call.StaticTargets, fn)) {
							continue
						}
						if len(u.Args) == 1 && roModWalk(fns, cr, in.ID, mode, seen) {
							return true
						}
						if len(u.Args) > 1 {
							if cv := cr.Value(in.ID); cv != nil {
								for _, cu := range cv.Users {
									if cu != nil && cu.Operation == mir.OpExtract && cu.FieldIdx == ri && roModWalk(fns, cr, cu.ID, mode, seen) {
										return true
									}
								}
							}
						}
					}
				}
			}
		case mir.OpUnOp:
			if mode != roModAddr || u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != id {
				return true
			}
		case mir.OpFieldAddr:
			if (mode == roModStructPtr && onlyDeref(u.ID, 0, false)) || (mode != roModStructPtr && (mode != roModAddr || len(u.Args) == 0 || u.Args[0] != id || roModWalk(fns, fn, u.ID, mode, seen))) {
				return true
			}
		case mir.OpIndexAddr:
			if len(u.Args) == 0 || u.Args[0] != id || mode == roModStructPtr ||
				(mode == roModStructPtrSlice && (len(u.Args) != 2 || onlyDeref(u.ID, roModStructPtr, true))) ||
				(mode == roModSlice && (len(u.Args) != 2 || roModWalk(fns, fn, u.ID, roModAddr, map[fnValKey]bool{}))) ||
				(mode == roModAddr && roModWalk(fns, fn, u.ID, mode, seen)) {
				return true
			}
		case mir.OpSlice:
			if (mode != roModSlice && mode != roModStructPtrSlice) || len(u.Args) == 0 || u.Args[0] != id || roModWalk(fns, fn, u.ID, mode, seen) {
				return true
			}
		case mir.OpConvert:
			if mode != roModSlice || !mir.IsStringType(u.Type) || len(u.Args) != 1 || u.Args[0] != id {
				return true
			}
		case mir.OpIndex:
			if mode != roModSlice || len(u.Args) != 2 || u.Args[0] != id {
				return true
			}
		default:
			return true
		}
	}
	return false
}

func roGlobalMod(fns []*mir.Func, t *mir.Global, op mir.Op, tok token.Token, m roModMode) bool {
	if t == nil {
		return false
	}
	seen := map[fnValKey]bool{}
	for _, f := range fns {
		if f == nil {
			continue
		}
		for _, b := range f.Blocks {
			for _, in := range b.Instructions {
				if in == nil || in.Operation != op || (op == mir.OpUnOp && in.Token != tok) || len(in.Args) != 1 {
					continue
				}
				if x := f.Value(in.Args[0]); x == nil || x.Kind != mir.ValGlobal || x.Global != t {
					continue
				}
				if op == mir.OpFieldAddr {
					if v := f.Value(in.ID); v != nil {
						for _, u := range v.Users {
							if u != nil && (u.Operation != mir.OpUnOp || u.Token != token.MUL || len(u.Args) != 1 || u.Args[0] != in.ID || (isPointerType(u.Type) && roModWalk(fns, f, u.ID, roModAddr, map[fnValKey]bool{}))) {
								return true
							}
						}
					}
				} else if roModWalk(fns, f, in.ID, m, seen) {
					return true
				}
			}
		}
	}
	return false
}
func RodataStringMapModifiedIR(fns []*mir.Func, t *mir.Global) bool {
	return roGlobalMod(fns, t, mir.OpUnOp, token.MUL, roModMap)
}

// --- Unified static value & scalar/constant helpers ---

type svalKind uint8

const (
	svNil svalKind = iota
	svScalar
	svMem
	svPtr
	svSlice
	svStruct
	svStrMap
	svUnique
	svErrSentinel
	svFunc
	svGodebug
	svOnceFunc
	svOnceVal
	svTuple
	svIter
)

type sval struct {
	kind             svalKind
	typ, elemType    types.Type
	cval             constant.Value
	bytes            []byte
	off, align       int
	sliceLen, stride int64
	slot             *sval
	elems            []sval
	strMap           *mir.RodataStringMapInfo
	key              string
	funcExpr         ast.Expr
	mirFunc          *mir.Func
	iterPos          *int
	isNil, zeroSz    bool
	ownerGlob        *mir.Global
}

func mkSc(t types.Type, cv constant.Value) sval { return sval{kind: svScalar, typ: t, cval: cv} }
func isSvalNil(v sval) bool {
	return v.kind == svNil || v.isNil || (v.kind == svPtr && v.bytes == nil && v.slot == nil) ||
		(v.kind == svStrMap && v.strMap == nil) || (v.kind == svFunc && v.funcExpr == nil && v.mirFunc == nil)
}
func zeroConst(t types.Type) constant.Value {
	if mir.IsBool(t) {
		return constant.MakeBool(false)
	}
	return constant.MakeInt64(0)
}
func zeroSval(t types.Type, sizes types.Sizes) sval {
	switch {
	case t == nil:
		return sval{kind: svNil, isNil: true}
	case mir.IsScalar(t):
		return mkSc(t, zeroConst(t))
	case mir.IsStringType(t):
		return mkSc(t, constant.MakeString(""))
	case mir.IsMemoryType(t):
		return sval{kind: svMem, typ: t, bytes: make([]byte, max(0, int(sizes.Sizeof(t))))}
	case isPointerType(t):
		p, _ := underOf[*types.Pointer](t)
		return sval{kind: svPtr, typ: t, elemType: p.Elem(), isNil: true}
	case isROSlice(t):
		sl, _ := underOf[*types.Slice](t)
		return sval{kind: svSlice, typ: t, elemType: sl.Elem(), stride: sizes.Sizeof(sl.Elem()), isNil: true}
	case isROStrSlice(t) || isROStructPtrSlice(t):
		sl, _ := underOf[*types.Slice](t)
		return sval{kind: svSlice, typ: t, elemType: sl.Elem(), isNil: true}
	case IsReadOnlyStringMapGlobalType(t):
		return sval{kind: svStrMap, typ: t, isNil: true}
	case isHydratedFuncType(t) || isOnceFuncType(t):
		return sval{kind: svFunc, typ: t, isNil: true}
	}
	return sval{kind: svNil, typ: t, isNil: true}
}

func NormalizeStaticConstant(val constant.Value, typ types.Type, sizes types.Sizes) constant.Value {
	b, ok := underOf[*types.Basic](typ)
	if !ok || val == nil || val.Kind() != constant.Int || b.Info()&types.IsUntyped != 0 || b.Info()&types.IsInteger == 0 {
		return val
	}
	w := map[types.BasicKind]int{types.Int8: 8, types.Uint8: 8, types.Int16: 16, types.Uint16: 16, types.Int32: 32, types.Uint32: 32, types.Int64: 64, types.Uint64: 64}[b.Kind()]
	if w == 0 && sizes != nil && (b.Kind() == types.Int || b.Kind() == types.Uint || b.Kind() == types.Uintptr) {
		w = int(sizes.Sizeof(typ) * 8)
	}
	var n *big.Int
	switch x := constant.Val(constant.ToInt(val)).(type) {
	case int64:
		n = big.NewInt(x)
	case *big.Int:
		n = new(big.Int).Set(x)
	default:
		return val
	}
	if w <= 0 {
		return val
	}
	mod := new(big.Int).Lsh(big.NewInt(1), uint(w))
	n.Mod(n, mod)
	if b.Info()&types.IsUnsigned == 0 && n.Cmp(new(big.Int).Rsh(new(big.Int).Set(mod), 1)) >= 0 {
		n.Sub(n, mod)
	}
	return constant.Make(n)
}

func scalarBits(val constant.Value, typ types.Type, sizes types.Sizes) (uint64, error) {
	val = NormalizeStaticConstant(val, typ, sizes)
	b, ok := underOf[*types.Basic](typ)
	if !ok {
		return 0, diag.Errorf("non-basic scalar %s", typ)
	}
	if b.Info()&types.IsBoolean != 0 {
		if val.Kind() != constant.Bool {
			return 0, diag.Errorf("non-bool %s", val)
		}
		if constant.BoolVal(val) {
			return 1, nil
		}
		return 0, nil
	}
	if b.Info()&types.IsUnsigned != 0 {
		if bits, ok := constant.Uint64Val(constant.ToInt(val)); ok {
			return bits, nil
		}
		return 0, diag.Errorf("unsigned %s overflow", val)
	}
	if iv, ok := constant.Int64Val(constant.ToInt(val)); ok {
		return uint64(iv), nil
	}
	return 0, diag.Errorf("signed %s overflow", val)
}

func WriteGlobalScalar(data []byte, off int, typ types.Type, val constant.Value, sizes types.Sizes) error {
	sz := int(sizes.Sizeof(typ))
	if sz <= 0 || sz > 8 || off < 0 || off+sz > len(data) {
		return diag.Errorf("scalar size %d unsupported", sz)
	}
	bits, err := scalarBits(val, typ, sizes)
	if err != nil {
		return err
	}
	for i := range sz {
		data[off+i] = byte(bits >> (8 * i))
	}
	return nil
}

func readMemScalar(raw []byte, off int, typ types.Type, sizes types.Sizes) (constant.Value, error) {
	sz, b, ok := int(sizes.Sizeof(typ)), (*types.Basic)(nil), false
	b, ok = underOf[*types.Basic](typ)
	if !ok || sz <= 0 || sz > 8 || off < 0 || off+sz > len(raw) {
		return nil, diag.Errorf("scalar read OOB")
	}
	var bits uint64
	for i := range sz {
		bits |= uint64(raw[off+i]) << (8 * i)
	}
	if b.Info()&types.IsBoolean != 0 {
		return constant.MakeBool(bits != 0), nil
	}
	if b.Info()&types.IsUnsigned != 0 {
		return constant.MakeUint64(bits), nil
	}
	s := 64 - sz*8
	return constant.MakeInt64(int64(bits<<s) >> s), nil
}

func evalBinaryConst(op token.Token, l, r constant.Value, typ types.Type, sizes types.Sizes) (constant.Value, error) {
	switch op {
	case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
		return constant.MakeBool(constant.Compare(l, op, r)), nil
	case token.SHL, token.SHR:
		sh, ok := constant.Uint64Val(constant.ToInt(r))
		if !ok || sh > 64 {
			return nil, diag.Errorf("invalid shift")
		}
		return NormalizeStaticConstant(constant.Shift(l, op, uint(sh)), typ, sizes), nil
	case token.QUO, token.REM:
		if r.Kind() == constant.Int && constant.Sign(r) == 0 {
			return nil, diag.Errorf("division by zero")
		}
		if op == token.QUO && l.Kind() == constant.Int && r.Kind() == constant.Int {
			if li, ok1 := constant.Int64Val(l); ok1 {
				if ri, ok2 := constant.Int64Val(r); ok2 {
					return NormalizeStaticConstant(constant.MakeInt64(li/ri), typ, sizes), nil
				}
			}
			if lu, ok1 := constant.Uint64Val(l); ok1 {
				if ru, ok2 := constant.Uint64Val(r); ok2 {
					return NormalizeStaticConstant(constant.MakeUint64(lu/ru), typ, sizes), nil
				}
			}
		}
	case token.AND_NOT:
		if lu, ok1 := constant.Uint64Val(constant.ToInt(l)); ok1 {
			if ru, ok2 := constant.Uint64Val(constant.ToInt(r)); ok2 {
				return NormalizeStaticConstant(constant.MakeUint64(lu&^ru), typ, sizes), nil
			}
		}
		if li, ok1 := constant.Int64Val(constant.ToInt(l)); ok1 {
			if ri, ok2 := constant.Int64Val(constant.ToInt(r)); ok2 {
				return NormalizeStaticConstant(constant.MakeInt64(li&^ri), typ, sizes), nil
			}
		}
		return nil, diag.Errorf("unsupported &^")
	}
	return NormalizeStaticConstant(constant.BinaryOp(l, op, r), typ, sizes), nil
}

func EvalStaticInitializer(expr ast.Expr, info *types.Info, globals map[*types.Var]constant.Value) (constant.Value, error) {
	expr = unparen(expr)
	if tv, ok := info.Types[expr]; ok && tv.Value != nil {
		return tv.Value, nil
	}
	norm := func(v constant.Value) constant.Value {
		if tv, ok := info.Types[expr]; ok {
			return NormalizeStaticConstant(v, tv.Type, nil)
		}
		return v
	}
	switch e := expr.(type) {
	case *ast.Ident:
		switch o := info.Uses[e].(type) {
		case *types.Const:
			return o.Val(), nil
		case *types.Var:
			if v, ok := globals[o]; ok {
				return v, nil
			}
			if isDisabledFeatureVar(o) || (o.Pkg() != nil && o.Pkg().Path() == "internal/cpu" && mir.IsBool(o.Type())) {
				return constant.MakeBool(false), nil
			}
		}
	case *ast.SelectorExpr:
		if o, ok := info.Uses[e.Sel].(*types.Var); ok {
			if v, ok := globals[o]; ok {
				return v, nil
			}
			if isDisabledFeatureVar(o) {
				return constant.MakeBool(false), nil
			}
		}
		if mir.IsBool(info.TypeOf(e)) && isRootedInInternalCPU(e, info) {
			return constant.MakeBool(false), nil
		}
	case *ast.UnaryExpr:
		if v, err := EvalStaticInitializer(e.X, info, globals); err == nil && (e.Op == token.ADD || e.Op == token.SUB || e.Op == token.NOT || e.Op == token.XOR) {
			return norm(constant.UnaryOp(e.Op, v, 0)), nil
		}
	case *ast.BinaryExpr:
		l, err := EvalStaticInitializer(e.X, info, globals)
		if err != nil {
			return nil, err
		}
		r, err := EvalStaticInitializer(e.Y, info, globals)
		if err != nil {
			return nil, err
		}
		if e.Op == token.LAND || e.Op == token.LOR {
			if l.Kind() != constant.Bool || r.Kind() != constant.Bool {
				return nil, diag.Errorf("logical %s requires bool", e.Op)
			}
			return constant.MakeBool((e.Op == token.LAND && constant.BoolVal(l) && constant.BoolVal(r)) || (e.Op == token.LOR && (constant.BoolVal(l) || constant.BoolVal(r)))), nil
		}
		v, err := evalBinaryConst(e.Op, l, r, info.TypeOf(e), nil)
		if err != nil {
			return nil, err
		}
		return norm(v), nil
	case *ast.CallExpr:
		if sel, ok := unparen(e.Fun).(*ast.SelectorExpr); ok && len(e.Args) == 0 && sel.Sel.Name == "Value" && (isGodebugPtr(info.TypeOf(sel.X)) || isNamedFunc(info.Uses[sel.Sel], "internal/godebug", "Value")) {
			return constant.MakeString(""), nil
		}
		if fn, ok := resolveCalledFunc(e, info); ok && fn.Pkg() != nil && mir.IsEnvTelemetryPackage(fn.Pkg().Path()) {
			if sig, ok := fn.Type().(*types.Signature); ok && sig.Results().Len() == 1 {
				if rt := sig.Results().At(0).Type(); mir.IsBool(rt) {
					return constant.MakeBool(false), nil
				} else if fn.Pkg().Path() == "internal/godebug" && mir.IsStringType(rt) {
					return constant.MakeString(""), nil
				}
			}
		}
		if len(e.Args) == 1 {
			if id, ok := unparen(e.Fun).(*ast.Ident); ok && info.Uses[id] == types.Universe.Lookup("len") {
				if a, err := EvalStaticInitializer(e.Args[0], info, globals); err == nil && a != nil && a.Kind() == constant.String {
					return constant.MakeInt64(int64(len(constant.StringVal(a)))), nil
				}
			}
			if info.Types[e.Fun].IsType() {
				if v, err := EvalStaticInitializer(e.Args[0], info, globals); err == nil {
					return norm(v), nil
				}
			}
		}
	}
	return nil, diag.Errorf("initializer %T is not a constant expression", expr)
}

func isNamedFunc(o types.Object, pkg, name string) bool {
	fn, ok := o.(*types.Func)
	return ok && fn.Pkg() != nil && fn.Pkg().Path() == pkg && fn.Name() == name
}

func lookupVarRef(e ast.Expr, info *types.Info) (*types.Var, bool) {
	if e == nil || info == nil {
		return nil, false
	}
	if id, ok := unparen(e).(*ast.Ident); ok {
		v, ok := info.Uses[id].(*types.Var)
		return v, ok
	}
	if sel, ok := unparen(e).(*ast.SelectorExpr); ok {
		v, ok := info.Uses[sel.Sel].(*types.Var)
		return v, ok
	}
	return nil, false
}

func canonicalValueBytes(t types.Type, raw []byte, sizes types.Sizes) []byte {
	var out []byte
	var walk func(types.Type, int)
	walk = func(t types.Type, base int) {
		if t == nil || isZeroArray(t) || IsZeroSizedStructType(t) {
			return
		}
		switch u := types.Unalias(t).Underlying().(type) {
		case *types.Array:
			s := int(sizes.Sizeof(u.Elem()))
			for i := range u.Len() {
				walk(u.Elem(), base+int(i)*s)
			}
		case *types.Struct:
			if u.NumFields() > 0 {
				offs := sizes.Offsetsof(mir.StructFields(u))
				for i := range u.NumFields() {
					walk(u.Field(i).Type(), base+int(offs[i]))
				}
			}
		default:
			if sz := int(sizes.Sizeof(t)); sz > 0 && base >= 0 && base+sz <= len(raw) {
				out = append(out, raw[base:base+sz]...)
			}
		}
	}
	walk(t, 0)
	return out
}

func canonicalStructKey(elem types.Type, sv sval, sizes types.Sizes) string {
	st, _ := underOf[*types.Struct](elem)
	var b strings.Builder
	b.WriteString(types.TypeString(types.Unalias(elem), func(p *types.Package) string { return p.Path() }) + "{")
	for i := range st.NumFields() {
		if i > 0 {
			b.WriteByte(',')
		}
		ft, fv := st.Field(i).Type(), sv.elems[i]
		switch {
		case isZeroArray(ft) || IsZeroSizedStructType(ft):
		case mir.IsScalar(ft) && fv.cval != nil:
			if bits, err := scalarBits(fv.cval, ft, sizes); err == nil {
				fmt.Fprintf(&b, "%d:%x", i, bits)
			}
		case mir.IsStringType(ft) && fv.cval != nil:
			s := constant.StringVal(fv.cval)
			fmt.Fprintf(&b, "%d:s%d:%s", i, len(s), s)
		case mir.IsMemoryType(ft):
			raw := canonicalValueBytes(ft, fv.bytes, sizes)
			fmt.Fprintf(&b, "%d:m%d:%x", i, len(raw), raw)
		case fv.kind == svStruct:
			fmt.Fprintf(&b, "%d:%s", i, canonicalStructKey(ft, fv, sizes))
		}
	}
	b.WriteByte('}')
	return b.String()
}

// --- Unified EvalMIR interpreter & SSA->MIR bridge ---

// EvalMIRVal is a value passed into or returned from EvalMIR.
type EvalMIRVal struct {
	Type        types.Type
	Const       constant.Value
	Bytes       []byte
	Len, Stride int64
	Strings     []string
	StrMap      *mir.RodataStringMapInfo
	IsNil       bool
}

// EvalMIROptions configures EvalMIR execution and optional mir.Image freezing.
type EvalMIROptions struct {
	Sizes              types.Sizes
	Image              *mir.Image
	RootPkgPath        string
	Globals            map[*mir.Global][]byte
	GlobalSlots        map[*mir.Global]*sval
	Args               []EvalMIRVal
	Written            map[*mir.Global]bool
	FoldedSyncOnce     map[*types.Var]bool
	ErrPos             token.Pos
	MaxSteps, MaxDepth int
}

type mirExec struct {
	opts              *EvalMIROptions
	steps, maxS, maxD int
	order             []*mir.Global
}

// EvalMIR interprets a pure MIR function, tracking global writes and freezing
// written globals directly into opts.Image when opts.Image is non-nil.
func EvalMIR(fn *mir.Func, opts *EvalMIROptions) ([]EvalMIRVal, error) {
	if fn == nil || len(fn.Blocks) == 0 {
		return nil, diag.Errorf("EvalMIR: empty function")
	}
	if opts == nil {
		opts = &EvalMIROptions{}
	}
	if opts.Sizes == nil {
		opts.Sizes = types.SizesFor("gc", "amd64")
	}
	if opts.Globals == nil {
		opts.Globals = map[*mir.Global][]byte{}
	}
	if opts.GlobalSlots == nil {
		opts.GlobalSlots = map[*mir.Global]*sval{}
	}
	if opts.Written == nil {
		opts.Written = map[*mir.Global]bool{}
	}
	if opts.FoldedSyncOnce == nil {
		opts.FoldedSyncOnce = map[*types.Var]bool{}
	}
	ex := &mirExec{opts: opts, maxS: opts.MaxSteps, maxD: opts.MaxDepth}
	if ex.maxS <= 0 {
		ex.maxS = maxPureEvalSteps
	}
	if ex.maxD <= 0 {
		ex.maxD = maxPureCallDepth
	}
	args := make([]sval, len(opts.Args))
	for i, a := range opts.Args {
		switch {
		case a.IsNil:
			args[i] = sval{kind: svNil, typ: a.Type, isNil: true}
		case a.Const != nil:
			args[i] = mkSc(a.Type, a.Const)
		case a.StrMap != nil:
			args[i] = sval{kind: svStrMap, typ: a.Type, strMap: a.StrMap}
		case a.Strings != nil:
			es := make([]sval, len(a.Strings))
			for j, s := range a.Strings {
				es[j] = mkSc(types.Typ[types.String], constant.MakeString(s))
			}
			args[i] = sval{kind: svSlice, typ: a.Type, elemType: types.Typ[types.String], elems: es, sliceLen: int64(len(es))}
		case a.Stride > 0:
			sl, _ := underOf[*types.Slice](a.Type)
			var et types.Type
			if sl != nil {
				et = sl.Elem()
			}
			args[i] = sval{kind: svSlice, typ: a.Type, elemType: et, bytes: slices.Clone(a.Bytes), sliceLen: a.Len, stride: a.Stride}
		default:
			args[i] = sval{kind: svMem, typ: a.Type, bytes: slices.Clone(a.Bytes)}
		}
	}
	rets, err := ex.run(fn, args, 0)
	if err != nil {
		return nil, err
	}
	if opts.Image != nil {
		ex.freezeImage(opts.Image)
	}
	out := make([]EvalMIRVal, len(rets))
	for i, r := range rets {
		switch r.kind {
		case svScalar:
			out[i] = EvalMIRVal{Type: r.typ, Const: r.cval}
		case svMem, svPtr:
			out[i] = EvalMIRVal{Type: r.typ, Bytes: slices.Clone(r.bytes), IsNil: isSvalNil(r)}
		case svSlice:
			if mir.IsStringType(r.elemType) {
				ss := make([]string, len(r.elems))
				for j, e := range r.elems {
					if e.cval != nil {
						ss[j] = constant.StringVal(e.cval)
					}
				}
				out[i] = EvalMIRVal{Type: r.typ, Strings: ss, Len: int64(len(ss)), IsNil: r.isNil}
			} else {
				out[i] = EvalMIRVal{Type: r.typ, Bytes: slices.Clone(r.bytes), Len: r.sliceLen, Stride: r.stride, IsNil: r.isNil}
			}
		case svStrMap:
			out[i] = EvalMIRVal{Type: r.typ, StrMap: r.strMap, IsNil: r.isNil}
		default:
			out[i] = EvalMIRVal{Type: r.typ, IsNil: true}
		}
	}
	return out, nil
}

func (ex *mirExec) globalElem(g *mir.Global) types.Type {
	if g.Object != nil {
		return g.Object.Type()
	}
	if p, ok := underOf[*types.Pointer](g.Type); ok {
		return p.Elem()
	}
	return g.Type
}
func (ex *mirExec) markWritten(g *mir.Global) {
	if g != nil && !ex.opts.Written[g] {
		ex.opts.Written[g], ex.order = true, append(ex.order, g)
	}
}
func (ex *mirExec) ensureGlobal(g *mir.Global) (sval, error) {
	et := ex.globalElem(g)
	if mir.IsMemoryType(et) {
		raw, ok := ex.opts.Globals[g]
		if !ok {
			if sz := ex.opts.Sizes.Sizeof(et); sz < 0 || sz > maxFoldedOnceTableBytes {
				return sval{}, diag.Errorf("global %s size %d exceeds limit", g.Name, sz)
			} else {
				raw = make([]byte, int(sz))
				ex.opts.Globals[g] = raw
			}
		}
		return sval{kind: svPtr, typ: types.NewPointer(et), elemType: et, bytes: raw, ownerGlob: g}, nil
	}
	sl, ok := ex.opts.GlobalSlots[g]
	if !ok {
		z := zeroSval(et, ex.opts.Sizes)
		sl = &z
		ex.opts.GlobalSlots[g] = sl
	}
	return sval{kind: svPtr, typ: types.NewPointer(et), elemType: et, slot: sl, ownerGlob: g}, nil
}

func (ex *mirExec) loadAddr(a sval) (sval, error) {
	if a.kind != svPtr || isSvalNil(a) {
		return sval{}, diag.Errorf("EvalMIR: nil deref")
	}
	if a.slot != nil && a.bytes == nil {
		return *a.slot, nil
	}
	if mir.IsScalar(a.elemType) {
		cv, err := readMemScalar(a.bytes, a.off, a.elemType, ex.opts.Sizes)
		return mkSc(a.elemType, cv), err
	}
	sz := int(ex.opts.Sizes.Sizeof(a.elemType))
	if a.off < 0 || a.off+sz > len(a.bytes) {
		return sval{}, diag.Errorf("EvalMIR: load OOB")
	}
	return sval{kind: svMem, typ: a.elemType, bytes: slices.Clone(a.bytes[a.off : a.off+sz]), ownerGlob: a.ownerGlob}, nil
}

func (ex *mirExec) storeAddr(a, val sval) error {
	if a.kind != svPtr || isSvalNil(a) {
		return diag.Errorf("EvalMIR: nil store")
	}
	if a.ownerGlob != nil && mir.IsChannelType(ex.globalElem(a.ownerGlob)) {
		return nil
	}
	if a.slot != nil && a.bytes == nil {
		*a.slot = val
		ex.markWritten(a.ownerGlob)
		return nil
	}
	if mir.IsScalar(a.elemType) {
		if val.kind != svScalar {
			return diag.Errorf("EvalMIR: non-scalar store")
		}
		if err := WriteGlobalScalar(a.bytes, a.off, a.elemType, val.cval, ex.opts.Sizes); err != nil {
			return err
		}
		ex.markWritten(a.ownerGlob)
		return nil
	}
	sz := int(ex.opts.Sizes.Sizeof(a.elemType))
	if val.kind != svMem || len(val.bytes) != sz || a.off < 0 || a.off+sz > len(a.bytes) {
		return diag.Errorf("EvalMIR: store size mismatch")
	}
	copy(a.bytes[a.off:a.off+sz], val.bytes)
	ex.markWritten(a.ownerGlob)
	return nil
}

func (ex *mirExec) run(fn *mir.Func, args []sval, depth int) ([]sval, error) {
	if depth > ex.maxD || fn == nil || len(fn.Blocks) == 0 {
		return nil, diag.Errorf("EvalMIR: call depth or empty body")
	}
	vals, sz := make([]sval, len(fn.Values)), ex.opts.Sizes
	for i, pid := range fn.Params {
		if i < len(args) && int(pid) < len(vals) {
			vals[pid] = args[i]
		}
	}
	var err error
	valOf := func(id mir.ValueID) sval {
		if err != nil {
			return sval{}
		}
		v := fn.Value(id)
		if v == nil {
			err = diag.Errorf("EvalMIR: missing value %d", id)
			return sval{}
		}
		switch v.Kind {
		case mir.ValConst:
			if v.Const == nil {
				return sval{kind: svNil, typ: v.Type, isNil: true}
			}
			return mkSc(v.Type, NormalizeStaticConstant(v.Const, v.Type, sz))
		case mir.ValGlobal:
			var sv sval
			sv, err = ex.ensureGlobal(v.Global)
			return sv
		case mir.ValFunc:
			var fe ast.Expr
			if lit, ok := v.Callee.Syntax.(*ast.FuncLit); ok {
				fe = lit
			} else if fd, ok := v.Callee.Syntax.(*ast.FuncDecl); ok && fd.Name != nil {
				fe = fd.Name
			}
			return sval{kind: svFunc, typ: v.Type, mirFunc: v.Callee, funcExpr: fe}
		case mir.ValParam, mir.ValInstr:
			return vals[id]
		}
		err = diag.Errorf("EvalMIR: bad value kind %d", v.Kind)
		return sval{}
	}
	idxOf := func(id mir.ValueID) int64 {
		v := valOf(id)
		if err != nil {
			return 0
		}
		n, ok := int64(0), false
		if v.kind == svScalar {
			n, ok = constant.Int64Val(constant.ToInt(v.cval))
		}
		if !ok || n < 0 {
			err = diag.Errorf("EvalMIR: invalid index")
		}
		return n
	}

	var prev *mir.Block
	for cur := fn.Blocks[0]; cur != nil; {
		var next *mir.Block
		for _, in := range cur.Instructions {
			ex.steps++
			if ex.steps > ex.maxS {
				return nil, diag.Errorf("EvalMIR: exceeded %d steps", ex.maxS)
			}
			var res sval
			hasRes := in.ID != mir.NoValue
			switch in.Operation {
			case mir.OpPhi:
				if i := slices.IndexFunc(in.PhiEdges, func(e mir.PhiEdge) bool { return e.Pred == prev }); i < 0 {
					err = diag.Errorf("EvalMIR: phi pred")
				} else {
					res = valOf(in.PhiEdges[i].Value)
				}
			case mir.OpAlloc:
				p, ok := underOf[*types.Pointer](in.Type)
				if !ok {
					err = diag.Errorf("EvalMIR: alloc")
				} else if mir.IsMemoryType(p.Elem()) {
					if n := sz.Sizeof(p.Elem()); n < 0 || n > maxFoldedOnceTableBytes {
						err = diag.Errorf("EvalMIR: alloc size")
					} else {
						res = sval{kind: svPtr, typ: in.Type, elemType: p.Elem(), bytes: make([]byte, int(n))}
					}
				} else {
					z := zeroSval(p.Elem(), sz)
					res = sval{kind: svPtr, typ: in.Type, elemType: p.Elem(), slot: &z}
				}
			case mir.OpStore:
				a, v := valOf(in.Args[0]), valOf(in.Args[1])
				if err == nil {
					err = ex.storeAddr(a, v)
				}
				hasRes = false
			case mir.OpUnOp:
				if x := valOf(in.Args[0]); err == nil {
					if in.Token == token.MUL {
						res, err = ex.loadAddr(x)
					} else if x.kind == svScalar {
						res = mkSc(in.Type, NormalizeStaticConstant(constant.UnaryOp(in.Token, x.cval, 0), in.Type, sz))
					} else {
						err = diag.Errorf("EvalMIR: unary %s", in.Token)
					}
				}
			case mir.OpBinOp:
				l, r := valOf(in.Args[0]), valOf(in.Args[1])
				if err == nil {
					if (in.Token == token.EQL || in.Token == token.NEQ) && (l.kind == svNil || r.kind == svNil) {
						res = mkSc(types.Typ[types.Bool], constant.MakeBool((isSvalNil(l) == isSvalNil(r)) == (in.Token == token.EQL)))
					} else if l.kind == svScalar && r.kind == svScalar {
						var cv constant.Value
						cv, err = evalBinaryConst(in.Token, l.cval, r.cval, in.Type, sz)
						res = mkSc(in.Type, cv)
					} else {
						err = diag.Errorf("EvalMIR: binary %s", in.Token)
					}
				}
			case mir.OpConvert, mir.OpChangeType, mir.OpMultiConvert, mir.OpMakeInterface, mir.OpChangeInterface:
				if x := valOf(in.Args[0]); err == nil {
					res, err = convertSval(x, in.Type, sz)
				}
			case mir.OpFieldAddr:
				b := valOf(in.Args[0])
				if st, ok := underOf[*types.Struct](b.elemType); err == nil && b.kind == svPtr && b.bytes != nil && ok && in.FieldIdx >= 0 && in.FieldIdx < st.NumFields() {
					res = sval{kind: svPtr, typ: in.Type, elemType: st.Field(in.FieldIdx).Type(), bytes: b.bytes, off: b.off + int(sz.Offsetsof(mir.StructFields(st))[in.FieldIdx]), ownerGlob: b.ownerGlob}
				} else if err == nil {
					err = diag.Errorf("EvalMIR: FieldAddr")
				}
			case mir.OpField:
				b := valOf(in.Args[0])
				if st, ok := underOf[*types.Struct](b.typ); err == nil && b.kind == svMem && ok {
					off, ft := int(sz.Offsetsof(mir.StructFields(st))[in.FieldIdx]), st.Field(in.FieldIdx).Type()
					if mir.IsScalar(ft) {
						var cv constant.Value
						cv, err = readMemScalar(b.bytes, off, ft, sz)
						res = mkSc(ft, cv)
					} else {
						res = sval{kind: svMem, typ: ft, bytes: slices.Clone(b.bytes[off : off+int(sz.Sizeof(ft))])}
					}
				} else if err == nil {
					err = diag.Errorf("EvalMIR: Field")
				}
			case mir.OpIndexAddr:
				b, idx := valOf(in.Args[0]), idxOf(in.Args[1])
				if err == nil {
					if arr, ok := underOf[*types.Array](b.elemType); b.kind == svPtr && ok && idx < arr.Len() {
						res = sval{kind: svPtr, typ: in.Type, elemType: arr.Elem(), bytes: b.bytes, off: b.off + int(idx)*int(sz.Sizeof(arr.Elem())), ownerGlob: b.ownerGlob}
					} else if b.kind == svSlice && b.elems != nil && int(idx) < len(b.elems) {
						res = sval{kind: svPtr, typ: in.Type, elemType: b.elemType, slot: &b.elems[idx], ownerGlob: b.ownerGlob}
					} else if b.kind == svSlice && b.elems == nil && idx < b.sliceLen {
						res = sval{kind: svPtr, typ: in.Type, elemType: b.elemType, bytes: b.bytes, off: int(idx * b.stride), ownerGlob: b.ownerGlob}
					} else {
						err = diag.Errorf("EvalMIR: IndexAddr OOB")
					}
				}
			case mir.OpIndex:
				b, idx := valOf(in.Args[0]), idxOf(in.Args[1])
				if err == nil {
					if b.kind == svScalar && b.cval.Kind() == constant.String && int(idx) < len(constant.StringVal(b.cval)) {
						res = mkSc(types.Typ[types.Byte], constant.MakeUint64(uint64(constant.StringVal(b.cval)[idx])))
					} else if b.kind == svSlice && b.elems != nil && int(idx) < len(b.elems) {
						res = b.elems[idx]
					} else if arr, ok := underOf[*types.Array](b.typ); b.kind == svMem && ok && idx < arr.Len() {
						if s := int(sz.Sizeof(arr.Elem())); mir.IsScalar(arr.Elem()) {
							var cv constant.Value
							cv, err = readMemScalar(b.bytes, int(idx)*s, arr.Elem(), sz)
							res = mkSc(arr.Elem(), cv)
						} else {
							res = sval{kind: svMem, typ: arr.Elem(), bytes: slices.Clone(b.bytes[int(idx)*s : int(idx+1)*s])}
						}
					} else {
						err = diag.Errorf("EvalMIR: Index OOB")
					}
				}
			case mir.OpSlice:
				if b := valOf(in.Args[0]); err == nil {
					var n int64
					n, err = svalLen(b)
					lo, hi := int64(0), n
					if err == nil && len(in.Args) > 1 && in.Args[1] != mir.NoValue {
						lo = idxOf(in.Args[1])
					}
					if err == nil && len(in.Args) > 2 && in.Args[2] != mir.NoValue {
						hi = idxOf(in.Args[2])
					}
					if err == nil && (lo < 0 || hi < lo || hi > n) {
						err = diag.Errorf("EvalMIR: slice OOB")
					}
					if err == nil {
						switch {
						case b.kind == svScalar:
							res = mkSc(in.Type, constant.MakeString(constant.StringVal(b.cval)[lo:hi]))
						case b.kind == svSlice && b.elems != nil:
							res = sval{kind: svSlice, typ: in.Type, elemType: b.elemType, elems: b.elems[lo:hi], sliceLen: hi - lo, ownerGlob: b.ownerGlob}
						case b.kind == svSlice:
							res = sval{kind: svSlice, typ: in.Type, elemType: b.elemType, bytes: b.bytes[lo*b.stride : hi*b.stride], sliceLen: hi - lo, stride: b.stride, ownerGlob: b.ownerGlob}
						case b.kind == svPtr:
							arr, _ := underOf[*types.Array](b.elemType)
							st := sz.Sizeof(arr.Elem())
							off := int64(b.off) + lo*st
							res = sval{kind: svSlice, typ: in.Type, elemType: arr.Elem(), bytes: b.bytes[off : off+(hi-lo)*st], sliceLen: hi - lo, stride: st, ownerGlob: b.ownerGlob}
						}
					}
				}
			case mir.OpSliceToArrayPointer:
				x := valOf(in.Args[0])
				p, _ := underOf[*types.Pointer](in.Type)
				arr, _ := underOf[*types.Array](p.Elem())
				if err == nil && x.kind == svSlice && x.sliceLen >= arr.Len() {
					res = sval{kind: svPtr, typ: in.Type, elemType: p.Elem(), bytes: x.bytes, ownerGlob: x.ownerGlob}
				} else if err == nil {
					err = diag.Errorf("EvalMIR: SliceToArrayPointer")
				}
			case mir.OpMakeSlice:
				sl, ok := underOf[*types.Slice](in.Type)
				n := idxOf(in.Args[0])
				if err == nil {
					if ok && mir.IsStringType(sl.Elem()) && n <= 4096 {
						es := make([]sval, int(n))
						for i := range es {
							es[i] = mkSc(types.Typ[types.String], constant.MakeString(""))
						}
						res = sval{kind: svSlice, typ: in.Type, elemType: sl.Elem(), elems: es, sliceLen: n}
					} else if ok && mir.IsMemoryType(sl.Elem()) {
						if st := sz.Sizeof(sl.Elem()); st > 0 && n <= maxFoldedOnceTableBytes/st {
							res = sval{kind: svSlice, typ: in.Type, elemType: sl.Elem(), bytes: make([]byte, int(n*st)), sliceLen: n, stride: st}
						} else {
							err = diag.Errorf("EvalMIR: MakeSlice size")
						}
					} else {
						err = diag.Errorf("EvalMIR: MakeSlice")
					}
				}
			case mir.OpMakeMap:
				if m, ok := underOf[*types.Map](in.Type); ok && IsReadOnlyStringMapGlobalType(in.Type) {
					res = sval{kind: svStrMap, typ: in.Type, strMap: &mir.RodataStringMapInfo{ValType: m.Elem()}}
				} else {
					err = diag.Errorf("EvalMIR: MakeMap")
				}
			case mir.OpMakeChan:
				res = sval{kind: svNil, typ: in.Type, isNil: true}
			case mir.OpMapUpdate:
				mv, kv, vv := valOf(in.Args[0]), valOf(in.Args[1]), valOf(in.Args[2])
				if err == nil && mv.kind == svStrMap && mv.strMap != nil && kv.kind == svScalar && kv.cval.Kind() == constant.String && vv.kind == svScalar {
					if err = setStringMapEntry(mv.strMap, constant.StringVal(kv.cval), vv.cval, sz); err == nil {
						ex.markWritten(mv.ownerGlob)
					}
				} else if err == nil {
					err = diag.Errorf("EvalMIR: MapUpdate")
				}
				hasRes = false
			case mir.OpLookup:
				mv, kv := valOf(in.Args[0]), valOf(in.Args[1])
				if err == nil && mv.kind == svStrMap && kv.kind == svScalar && kv.cval.Kind() == constant.String {
					v, ok := lookupStringMapEntry(mv.strMap, constant.StringVal(kv.cval), sz)
					if in.CommaOk {
						res = sval{kind: svTuple, typ: in.Type, elems: []sval{v, mkSc(types.Typ[types.Bool], constant.MakeBool(ok))}}
					} else {
						res = v
					}
				} else if err == nil {
					err = diag.Errorf("EvalMIR: Lookup")
				}
			case mir.OpRange:
				if x := valOf(in.Args[0]); err == nil && x.kind == svScalar && x.cval.Kind() == constant.String {
					p := 0
					res = sval{kind: svIter, cval: x.cval, iterPos: &p}
				} else if err == nil {
					err = diag.Errorf("EvalMIR: OpRange")
				}
			case mir.OpNext:
				if it := valOf(in.Args[0]); err == nil && it.kind == svIter && it.iterPos != nil {
					s, pos, ok, r := constant.StringVal(it.cval), *it.iterPos, false, rune(0)
					if pos < len(s) {
						var n int
						r, n = utf8.DecodeRuneInString(s[pos:])
						*it.iterPos, ok = pos+n, true
					}
					res = sval{kind: svTuple, typ: in.Type, elems: []sval{
						mkSc(types.Typ[types.Bool], constant.MakeBool(ok)),
						mkSc(types.Typ[types.Int], constant.MakeInt64(int64(pos))),
						mkSc(types.Typ[types.Rune], constant.MakeInt64(int64(r))),
					}}
				} else if err == nil {
					err = diag.Errorf("EvalMIR: OpNext")
				}
			case mir.OpMakeClosure:
				res = valOf(in.Args[0])
			case mir.OpExtract:
				if tup := valOf(in.Args[0]); err == nil && tup.kind == svTuple && in.FieldIdx >= 0 && in.FieldIdx < len(tup.elems) {
					res = tup.elems[in.FieldIdx]
				} else if err == nil {
					err = diag.Errorf("EvalMIR: Extract")
				}
			case mir.OpCall:
				if in.Call == nil {
					err = diag.Errorf("EvalMIR: nil call")
				} else {
					c := in.Call
					cargs := make([]sval, len(c.Args))
					for i, a := range c.Args {
						cargs[i] = valOf(a)
					}
					var cv sval
					if err == nil && c.StaticCallee == nil && c.StaticExt == nil && c.Builtin == "" && !c.IsInvoke && c.Value != mir.NoValue {
						cv = valOf(c.Value)
					}
					if err == nil {
						var rets []sval
						rets, err = ex.evalCall(c, cv, cargs, depth)
						if len(rets) == 0 {
							hasRes = false
						} else if len(rets) == 1 {
							res = rets[0]
						} else {
							res = sval{kind: svTuple, typ: in.Type, elems: rets}
						}
					}
				}
			case mir.OpIf:
				if cond := valOf(in.Args[0]); err == nil && cond.kind == svScalar && cond.cval.Kind() == constant.Bool {
					if constant.BoolVal(cond.cval) {
						next = in.Targets[0]
					} else {
						next = in.Targets[1]
					}
				} else if err == nil {
					err = diag.Errorf("EvalMIR: OpIf")
				}
				hasRes = false
			case mir.OpJump:
				next, hasRes = in.Targets[0], false
			case mir.OpReturn:
				rets := make([]sval, len(in.Args))
				for i, a := range in.Args {
					rets[i] = valOf(a)
				}
				if err != nil {
					if ex.opts.ErrPos == token.NoPos && in.Position.IsValid() {
						ex.opts.ErrPos = in.Position
					}
					return nil, err
				}
				return rets, nil
			default:
				err = diag.Errorf("EvalMIR: unsupported op %d", in.Operation)
			}
			if err != nil {
				if ex.opts.ErrPos == token.NoPos && in.Position.IsValid() {
					ex.opts.ErrPos = in.Position
				}
				return nil, err
			}
			if hasRes && int(in.ID) < len(vals) {
				vals[in.ID] = res
			}
		}
		prev, cur = cur, next
	}
	return nil, nil
}

func (ex *mirExec) evalCall(c *mir.CallCommon, cv sval, args []sval, depth int) ([]sval, error) {
	switch c.Builtin {
	case "len", "cap":
		n, err := svalLen(args[0])
		return []sval{mkSc(types.Typ[types.Int], constant.MakeInt64(n))}, err
	case "copy":
		if len(args) != 2 || args[0].kind != svSlice || args[0].elems != nil {
			return nil, diag.Errorf("EvalMIR: copy")
		}
		dst, src, n := args[0], args[1], int64(0)
		if src.kind == svScalar && src.cval.Kind() == constant.String && isByteType(dst.elemType) {
			s := constant.StringVal(src.cval)
			k := min(int(dst.sliceLen), len(s))
			copy(dst.bytes[:k], s[:k])
			n = int64(k)
		} else if src.kind == svSlice && src.elems == nil && dst.stride == src.stride {
			n = min(dst.sliceLen, src.sliceLen)
			copy(dst.bytes[:n*dst.stride], src.bytes[:n*dst.stride])
		} else {
			return nil, diag.Errorf("EvalMIR: copy source")
		}
		ex.markWritten(dst.ownerGlob)
		return []sval{mkSc(types.Typ[types.Int], constant.MakeInt64(n))}, nil
	case "append":
		if len(args) == 2 && args[0].kind == svSlice && args[1].kind == svSlice && args[0].elems == nil && args[1].elems == nil && args[0].stride == args[1].stride {
			if b := append(slices.Clone(args[0].bytes), args[1].bytes...); int64(len(b)) <= maxFoldedOnceTableBytes {
				return []sval{{kind: svSlice, typ: args[0].typ, elemType: args[0].elemType, bytes: b, sliceLen: args[0].sliceLen + args[1].sliceLen, stride: args[0].stride}}, nil
			}
		}
	}
	if o := irCallObj(c); o != nil && o.Pkg() != nil {
		pkg := o.Pkg().Path()
		if mir.IsEnvTelemetryPackage(pkg) {
			sig, _ := o.Type().(*types.Signature)
			if sig == nil || sig.Results().Len() == 0 {
				return nil, nil
			}
			rt := sig.Results().At(0).Type()
			switch {
			case mir.IsBool(rt):
				return []sval{mkSc(rt, constant.MakeBool(false))}, nil
			case pkg == "internal/godebug" && mir.IsStringType(rt):
				return []sval{mkSc(rt, constant.MakeString(""))}, nil
			case isGodebugPtr(rt):
				return []sval{{kind: svGodebug, typ: rt}}, nil
			}
			return []sval{{kind: svNil, typ: rt, isNil: true}}, nil
		}
		if pkg == "sync/atomic" && o.Name() == "Store" && len(args) == 2 && args[0].kind == svPtr {
			return nil, ex.storeAddr(args[0], args[1])
		}
		if pkg == "sync" && o.Name() == "Do" && len(args) == 2 && args[0].ownerGlob != nil && args[0].ownerGlob.Object != nil && args[1].mirFunc != nil {
			if ov := args[0].ownerGlob.Object; !ex.opts.FoldedSyncOnce[ov] {
				if _, err := ex.run(args[1].mirFunc, nil, depth+1); err != nil {
					return nil, err
				}
				ex.opts.FoldedSyncOnce[ov] = true
			}
			return nil, nil
		}
	}
	if cv.kind == svOnceVal {
		return slices.Clone(cv.elems), nil
	}
	if cv.kind == svFunc && cv.mirFunc != nil && len(cv.mirFunc.Blocks) > 0 {
		return ex.run(cv.mirFunc, args, depth+1)
	}
	if c.StaticCallee != nil && len(c.StaticCallee.Blocks) > 0 {
		return ex.run(c.StaticCallee, args, depth+1)
	}
	name := "dynamic"
	if o := irCallObj(c); o != nil {
		name = o.FullName()
	}
	return nil, diag.Errorf("external call %s not allowed in pure init", name)
}

func (ex *mirExec) freezeImage(img *mir.Image) {
	for _, g := range ex.order {
		et, ltv := ex.globalElem(g), isLoadTimeVar(g.Object, ex.opts.RootPkgPath)
		if raw, ok := ex.opts.Globals[g]; ok {
			al, b := max(1, int(ex.opts.Sizes.Alignof(et))), raw
			if len(b) == 0 {
				b = []byte{0}
			}
			img.AddFrozen(g, mir.FrozenSym{Section: ".rodata", Offset: img.AllocRodata(b, al), Size: int64(len(raw)), Align: int64(al), LoadTimeVar: ltv})
			continue
		}
		sl := ex.opts.GlobalSlots[g]
		if sl == nil {
			continue
		}
		var hdr []byte
		var rels []mir.FrozenReloc
		var elemN int64
		switch sl.kind {
		case svScalar:
			if !mir.IsStringType(et) || sl.cval == nil || sl.cval.Kind() != constant.String {
				continue
			}
			se := internRodataStr(img, constant.StringVal(sl.cval))
			if se.Length > 0 {
				rels = []mir.FrozenReloc{{AtOffset: 0, TargetSec: ".rodata", TargetOffset: se.Offset}}
			}
			hdr, elemN = make([]byte, 16), se.Length
			binary.LittleEndian.PutUint64(hdr[0:], uint64(se.Offset))
			binary.LittleEndian.PutUint64(hdr[8:], uint64(se.Length))
		case svSlice:
			do := int64(0)
			if len(sl.bytes) > 0 {
				do = img.InternRodata(sl.bytes, max(1, int(ex.opts.Sizes.Alignof(sl.elemType))))
				rels = []mir.FrozenReloc{{AtOffset: 0, TargetSec: ".rodata", TargetOffset: do}}
			}
			hdr, elemN = make([]byte, 24), sl.sliceLen
			binary.LittleEndian.PutUint64(hdr[0:], uint64(do))
			binary.LittleEndian.PutUint64(hdr[8:], uint64(sl.sliceLen))
			binary.LittleEndian.PutUint64(hdr[16:], uint64(sl.sliceLen))
		case svStrMap:
			if sl.strMap != nil {
				kvs := staticTableFromStringMap(sl.strMap, img)
				img.AddFrozen(g, mir.FrozenSym{Section: ".rodata", ElemCount: int64(len(kvs)), StaticTable: kvs})
			}
			continue
		case svPtr:
			if isSvalNil(*sl) || len(sl.bytes) == 0 {
				continue
			}
			to := img.InternRodata(sl.bytes, max(1, int(ex.opts.Sizes.Alignof(sl.elemType))))
			hdr, rels = make([]byte, 8), []mir.FrozenReloc{{AtOffset: 0, TargetSec: ".rodata", TargetOffset: to}}
			binary.LittleEndian.PutUint64(hdr, uint64(to))
		default:
			continue
		}
		img.AddFrozen(g, mir.FrozenSym{Section: ".rodata", Offset: img.AllocRodata(hdr, 8), Size: int64(len(hdr)), Align: 8, ElemCount: elemN, Relocs: rels})
	}
}

func convertSval(v sval, dst types.Type, sizes types.Sizes) (sval, error) {
	if sl, ok := underOf[*types.Slice](dst); ok && isByteType(sl.Elem()) && v.kind == svScalar && v.cval.Kind() == constant.String {
		b := []byte(constant.StringVal(v.cval))
		return sval{kind: svSlice, typ: dst, elemType: sl.Elem(), bytes: b, sliceLen: int64(len(b)), stride: 1}, nil
	}
	if mir.IsStringType(dst) {
		if v.kind == svSlice && v.elems == nil && isByteType(v.elemType) {
			return mkSc(dst, constant.MakeString(string(v.bytes))), nil
		}
		if v.kind == svScalar && v.cval.Kind() == constant.Int {
			if r, ok := constant.Int64Val(v.cval); ok {
				return mkSc(dst, constant.MakeString(string(rune(r)))), nil
			}
		}
	}
	if v.kind == svScalar {
		return mkSc(dst, NormalizeStaticConstant(v.cval, dst, sizes)), nil
	}
	if v.kind == svPtr || v.kind == svMem || v.kind == svSlice || v.kind == svNil || v.kind == svStrMap {
		v.typ = dst
		return v, nil
	}
	return sval{}, diag.Errorf("unsupported conversion to %s", dst)
}

func svalLen(v sval) (int64, error) {
	switch v.kind {
	case svScalar:
		if v.cval != nil && v.cval.Kind() == constant.String {
			return int64(len(constant.StringVal(v.cval))), nil
		}
	case svSlice:
		if v.elems != nil {
			return int64(len(v.elems)), nil
		}
		return v.sliceLen, nil
	case svStrMap:
		if v.strMap != nil {
			return int64(len(v.strMap.Entries)), nil
		}
		return 0, nil
	case svMem, svPtr:
		bt := v.typ
		if v.kind == svPtr {
			bt = v.elemType
		}
		if arr, ok := underOf[*types.Array](bt); ok {
			return arr.Len(), nil
		}
	}
	return 0, diag.Errorf("unsupported len/cap")
}

func setStringMapEntry(sm *mir.RodataStringMapInfo, key string, val constant.Value, sizes types.Sizes) error {
	e := mir.RodataStringMapEntry{Key: key}
	if mir.IsStringType(sm.ValType) {
		if val.Kind() != constant.String {
			return diag.Errorf("map value not string")
		}
		e.StrValue = constant.StringVal(val)
	} else {
		var err error
		if e.Value, err = scalarBits(val, sm.ValType, sizes); err != nil {
			return err
		}
	}
	for i := range sm.Entries {
		if sm.Entries[i].Key == key {
			sm.Entries[i] = e
			return nil
		}
	}
	sm.Entries = append(sm.Entries, e)
	return nil
}

func lookupStringMapEntry(sm *mir.RodataStringMapInfo, key string, sizes types.Sizes) (sval, bool) {
	if sm != nil {
		for _, e := range sm.Entries {
			if e.Key == key {
				if mir.IsStringType(sm.ValType) {
					return mkSc(sm.ValType, constant.MakeString(e.StrValue)), true
				}
				var b [8]byte
				binary.LittleEndian.PutUint64(b[:], e.Value)
				cv, _ := readMemScalar(b[:], 0, sm.ValType, sizes)
				return mkSc(sm.ValType, cv), true
			}
		}
	}
	return zeroSval(sm.ValType, sizes), false
}

func buildEvalMIRFromAST(src *SourcePackage, sources SourcePackageMap, body *ast.BlockStmt, ft *ast.FuncType, sig *types.Signature, pos token.Pos, named *types.Func) (*mir.Module, error) {
	if src == nil || src.Fset == nil || src.Types == nil || src.TypesInfo == nil {
		return nil, diag.Errorf("missing source metadata")
	}
	strip := func(s *SourcePackage, info *types.Info) []*ast.File {
		var out []*ast.File
		for _, f := range s.Syntax {
			if f == nil {
				continue
			}
			var decls []ast.Decl
			for _, d := range f.Decls {
				switch dd := d.(type) {
				case *ast.FuncDecl:
					if !(dd.Recv == nil && dd.Name != nil && dd.Name.Name == "init") {
						decls = append(decls, dd)
					}
				case *ast.GenDecl:
					if dd.Tok == token.VAR {
						var specs []ast.Spec
						for _, sp := range dd.Specs {
							if vs, ok := sp.(*ast.ValueSpec); ok {
								specs = append(specs, &ast.ValueSpec{Names: vs.Names, Type: vs.Type})
							}
						}
						decls = append(decls, &ast.GenDecl{Tok: token.VAR, Specs: specs})
					} else {
						decls = append(decls, dd)
					}
				}
			}
			nf := &ast.File{Name: f.Name, Decls: decls}
			if v, ok := s.FileVersions[f]; ok && info != nil {
				info.FileVersions[nf] = v
			}
			out = append(out, nf)
		}
		return out
	}
	prog, created := ssa.NewProgram(src.Fset, ssa.InstantiateGenerics), map[*types.Package]*ssa.Package{}
	var ensure func(*types.Package) *ssa.Package
	ensure = func(p *types.Package) *ssa.Package {
		if sp, ok := created[p]; ok {
			return sp
		}
		for _, imp := range p.Imports() {
			ensure(imp)
		}
		var sp *ssa.Package
		if ds := sources[p]; ds != nil && ds.Fset == src.Fset && ds.TypesInfo != nil {
			ic := *ds.TypesInfo
			ic.InitOrder, ic.FileVersions = nil, maps.Clone(ds.TypesInfo.FileVersions)
			if ic.FileVersions == nil {
				ic.FileVersions = map[*ast.File]string{}
			}
			sp = prog.CreatePackage(p, strip(ds, &ic), &ic, true)
		} else {
			sp = prog.CreatePackage(p, nil, nil, true)
		}
		created[p] = sp
		return sp
	}
	for _, imp := range src.Types.Imports() {
		ensure(imp)
	}
	ic := *src.TypesInfo
	ic.InitOrder, ic.Defs, ic.FileVersions = nil, maps.Clone(src.TypesInfo.Defs), maps.Clone(src.TypesInfo.FileVersions)
	if ic.FileVersions == nil {
		ic.FileVersions = map[*ast.File]string{}
	}
	files, entryName := strip(src, &ic), "__ruraq_static_eval"
	if named != nil && named.Pkg() == src.Types {
		entryName = named.Name()
	} else {
		id := &ast.Ident{NamePos: pos, Name: entryName}
		if sig == nil {
			sig = types.NewSignatureType(nil, nil, nil, nil, nil, false)
		}
		if ft == nil {
			ft = &ast.FuncType{}
		}
		ic.Defs[id] = types.NewFunc(pos, src.Types, entryName, sig)
		sf := &ast.File{Name: ast.NewIdent(src.Types.Name()), Decls: []ast.Decl{&ast.FuncDecl{Name: id, Type: ft, Body: body}}}
		if len(src.Syntax) > 0 {
			if v, ok := src.FileVersions[src.Syntax[0]]; ok {
				ic.FileVersions[sf] = v
			}
		}
		files = append(files, sf)
	}
	sp := prog.CreatePackage(src.Types, files, &ic, true)
	created[src.Types] = sp
	entry := sp.Func(entryName)
	if entry == nil {
		return nil, diag.Errorf("SSA function %s missing", entryName)
	}
	built, seen := map[*ssa.Package]bool{sp: true}, map[*ssa.Function]bool{}
	sp.Build()
	var fns []*ssa.Function
	for q := []*ssa.Function{entry}; len(q) > 0 && len(fns) < 64; {
		f := q[0]
		q = q[1:]
		if f == nil || seen[f] {
			continue
		}
		seen[f] = true
		if f.Blocks == nil && f.Pkg != nil && !built[f.Pkg] {
			built[f.Pkg] = true
			f.Pkg.Build()
		}
		if f.Blocks == nil {
			continue
		}
		fns, q = append(fns, f), append(q, f.AnonFuncs...)
		for _, b := range f.Blocks {
			for _, ins := range b.Instrs {
				if ci, ok := ins.(ssa.CallInstruction); ok {
					if cal := ci.Common().StaticCallee(); cal != nil && !seen[cal] {
						q = append(q, cal)
					}
				}
				if mc, ok := ins.(*ssa.MakeClosure); ok {
					if cf, ok := mc.Fn.(*ssa.Function); ok && !seen[cf] {
						q = append(q, cf)
					}
				}
			}
		}
	}
	return BuildModuleIRWithOptions(fns, sources, "", true, BuildHooks{})
}

func runEvalMIROnPlan(plan *pkgInitPlan, mod *mir.Module, sizes types.Sizes) ([]sval, token.Pos, error) {
	globs, slots := map[*mir.Global][]byte{}, map[*mir.Global]*sval{}
	for _, g := range mod.Globals {
		if g == nil || g.Object == nil {
			continue
		}
		sv, ok := plan.vals[g.Object]
		if !ok {
			sv, ok = plan.shared.vals[g.Object]
		}
		if !ok {
			if cv, ok := plan.consts[g.Object]; ok && mir.IsScalar(g.Object.Type()) {
				if sz := sizes.Sizeof(g.Object.Type()); sz > 0 && sz <= 8 {
					b := make([]byte, int(sz))
					if WriteGlobalScalar(b, 0, g.Object.Type(), cv, sizes) == nil {
						globs[g] = b
					}
				}
			}
			continue
		}
		if sv.kind == svMem && mir.IsMemoryType(g.Object.Type()) {
			globs[g] = slices.Clone(sv.bytes)
		} else {
			cp := sv
			slots[g] = &cp
		}
	}
	opts := &EvalMIROptions{Sizes: sizes, Globals: globs, GlobalSlots: slots, Written: map[*mir.Global]bool{}, FoldedSyncOnce: maps.Clone(plan.foldedSyncOnce)}
	ex := &mirExec{opts: opts, maxS: maxPureEvalSteps, maxD: maxPureCallDepth}
	rets, err := ex.run(mod.Entry, nil, 0)
	if err != nil {
		return nil, opts.ErrPos, err
	}
	for g := range opts.Written {
		if g.Object == nil {
			continue
		}
		if raw, ok := opts.Globals[g]; ok {
			sv := sval{kind: svMem, typ: g.Object.Type(), bytes: slices.Clone(raw)}
			if mir.IsScalar(g.Object.Type()) {
				if cv, err := readMemScalar(raw, 0, g.Object.Type(), sizes); err == nil {
					sv.cval = NormalizeStaticConstant(cv, g.Object.Type(), sizes)
					plan.consts[g.Object], plan.shared.consts[g.Object] = sv.cval, sv.cval
				}
			}
			plan.vals[g.Object], plan.shared.vals[g.Object] = sv, sv
			delete(plan.unsupported, g.Object)
		} else if sl := opts.GlobalSlots[g]; sl != nil {
			v := *sl
			if v.kind == svPtr && v.slot == nil && v.bytes != nil && isROMemPtr(g.Object.Type()) {
				v.align = max(1, int(sizes.Alignof(v.elemType)))
				v.slot = &sval{kind: svMem, typ: v.elemType, bytes: slices.Clone(v.bytes), align: v.align}
			}
			plan.vals[g.Object], plan.shared.vals[g.Object] = v, v
			delete(plan.unsupported, g.Object)
		}
	}
	maps.Copy(plan.foldedSyncOnce, opts.FoldedSyncOnce)
	return rets, token.NoPos, nil
}

// --- Compact fail-closed AST backward slicer ---

func collectPkgFuncs(src *SourcePackage) (map[*types.Func]*ast.FuncDecl, []*ast.FuncDecl) {
	local := map[*types.Func]*ast.FuncDecl{}
	var inits []*ast.FuncDecl
	if src == nil || src.TypesInfo == nil {
		return local, nil
	}
	files := slices.Clone(src.Syntax)
	if src.Fset != nil {
		sort.SliceStable(files, func(i, j int) bool {
			a, b := src.Fset.Position(files[i].Pos()), src.Fset.Position(files[j].Pos())
			return a.Filename < b.Filename || (a.Filename == b.Filename && a.Offset < b.Offset)
		})
	}
	for _, f := range files {
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Body != nil && fd.Name != nil {
				if fd.Recv == nil && fd.Name.Name == "init" {
					inits = append(inits, fd)
				} else if fn, ok := src.TypesInfo.Defs[fd.Name].(*types.Func); ok {
					local[fn] = fd
				}
			}
		}
	}
	return local, inits
}

func resolveCalledFunc(c *ast.CallExpr, info *types.Info) (*types.Func, bool) {
	if c == nil || info == nil {
		return nil, false
	}
	f := unparen(c.Fun)
	if x, ok := f.(*ast.IndexExpr); ok {
		f = unparen(x.X)
	} else if x, ok := f.(*ast.IndexListExpr); ok {
		f = unparen(x.X)
	}
	if x, ok := f.(*ast.Ident); ok {
		fn, ok := info.Uses[x].(*types.Func)
		return fn, ok
	}
	if x, ok := f.(*ast.SelectorExpr); ok {
		fn, ok := info.Uses[x.Sel].(*types.Func)
		return fn, ok
	}
	return nil, false
}

type initSlice struct {
	keptInitOrder []bool
	initFuncs     []*ast.FuncDecl
	keptStmts     [][]bool
}

func computeInitSlice(src *SourcePackage, liveVars map[*types.Var]bool) *initSlice {
	res := &initSlice{}
	if src == nil || src.Types == nil || src.TypesInfo == nil {
		return res
	}
	info, pkg := src.TypesInfo, src.Types
	local, inits := collectPkgFuncs(src)
	res.initFuncs, res.keptInitOrder, res.keptStmts = inits, make([]bool, len(info.InitOrder)), make([][]bool, len(inits))
	rel := map[*types.Var]bool{}
	for v := range liveVars {
		if v != nil && !v.IsField() && v.Pkg() == pkg && v.Parent() == pkg.Scope() {
			rel[v] = true
		}
	}
	for i, fn := range inits {
		res.keptStmts[i] = make([]bool, len(fn.Body.List))
	}
	varOf := func(id *ast.Ident) *types.Var {
		if v, ok := info.Defs[id].(*types.Var); ok {
			return v
		}
		v, _ := info.Uses[id].(*types.Var)
		return v
	}
	isRef := func(t types.Type) bool {
		if t == nil {
			return false
		}
		switch u := types.Unalias(t).Underlying().(type) {
		case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Interface, *types.Signature:
			return true
		case *types.Basic:
			return u.Kind() == types.UnsafePointer
		}
		return false
	}
	mentionsRel := func(n ast.Node) bool {
		hit := false
		ast.Inspect(n, func(x ast.Node) bool {
			if !hit {
				var v *types.Var
				if id, ok := x.(*ast.Ident); ok {
					v, _ = info.Uses[id].(*types.Var)
				} else if sel, ok := x.(*ast.SelectorExpr); ok {
					v, _ = info.Uses[sel.Sel].(*types.Var)
				}
				hit = v != nil && !v.IsField() && rel[v]
			}
			return !hit
		})
		return hit
	}
	analyze := func(root ast.Node) (writes, reads map[*types.Var]bool, fc, hasRet bool) {
		writes, reads = map[*types.Var]bool{}, map[*types.Var]bool{}
		seenFn := map[*types.Func]bool{}
		rec := func(v *types.Var, m map[*types.Var]bool) {
			if v != nil && !v.IsField() && v.Pkg() == pkg {
				m[v] = true
			}
		}
		var writeTgt func(ast.Expr)
		writeTgt = func(e ast.Expr) {
			switch l := unparen(e).(type) {
			case *ast.Ident:
				if l.Name != "_" {
					rec(varOf(l), writes)
				}
			case *ast.StarExpr:
				fc = fc || mentionsRel(l.X)
				if v, ok := lookupVarRef(l.X, info); ok {
					rec(v, writes)
				}
			case *ast.SelectorExpr:
				if v, ok := info.Uses[l.Sel].(*types.Var); ok && !v.IsField() {
					rec(v, writes)
				} else if isPointerType(info.TypeOf(l.X)) {
					fc = fc || mentionsRel(l.X)
				} else {
					writeTgt(l.X)
				}
			case *ast.IndexExpr:
				if _, ok := underOf[*types.Array](info.TypeOf(l.X)); ok {
					writeTgt(l.X)
				} else {
					fc = fc || mentionsRel(l.X)
					if v, ok := lookupVarRef(l.X, info); ok {
						rec(v, writes)
					}
				}
			default:
				fc = true
			}
		}
		var walk func(ast.Node, bool)
		walk = func(node ast.Node, top bool) {
			if node == nil {
				return
			}
			callCB := func(arg ast.Expr) {
				arg = unparen(arg)
				if lit, ok := arg.(*ast.FuncLit); ok && lit.Body != nil {
					walk(lit.Body, false)
				} else if id, ok := arg.(*ast.Ident); ok {
					if fn, ok := info.Uses[id].(*types.Func); ok && local[fn] != nil && !seenFn[fn] {
						seenFn[fn] = true
						walk(local[fn].Body, false)
					}
				}
			}
			lhsPure := map[*ast.Ident]bool{}
			ast.Inspect(node, func(n ast.Node) bool {
				switch s := n.(type) {
				case *ast.FuncLit:
					return false
				case *ast.ReturnStmt:
					hasRet = hasRet || top
				case *ast.ValueSpec:
					for i, nm := range s.Names {
						v := varOf(nm)
						rec(v, writes)
						if v != nil && isRef(v.Type()) && i < len(s.Values) && mentionsRel(s.Values[i]) {
							rel[v] = true
						}
					}
				case *ast.AssignStmt:
					for i, l := range s.Lhs {
						writeTgt(l)
						if id, ok := unparen(l).(*ast.Ident); ok && (s.Tok == token.ASSIGN || s.Tok == token.DEFINE) {
							lhsPure[id] = true
							if v := varOf(id); v != nil && isRef(v.Type()) && i < len(s.Rhs) && mentionsRel(s.Rhs[i]) {
								rel[v] = true
							}
						}
					}
				case *ast.IncDecStmt:
					writeTgt(s.X)
				case *ast.RangeStmt:
					if s.Key != nil {
						writeTgt(s.Key)
					}
					if s.Value != nil {
						writeTgt(s.Value)
					}
				case *ast.CallExpr:
					if info.Types[s.Fun].IsType() {
						return true
					}
					if id, ok := unparen(s.Fun).(*ast.Ident); ok {
						if b, ok := info.Uses[id].(*types.Builtin); ok {
							if len(s.Args) >= 1 && (b.Name() == "copy" || b.Name() == "clear" || b.Name() == "delete") {
								writeTgt(s.Args[0])
							}
							return true
						}
					}
					if lit, ok := unparen(s.Fun).(*ast.FuncLit); ok && lit.Body != nil {
						walk(lit.Body, false)
						return true
					}
					if fn, ok := resolveCalledFunc(s, info); ok {
						if fd := local[fn]; fd != nil {
							if !seenFn[fn] {
								seenFn[fn] = true
								walk(fd.Body, false)
							}
							for _, a := range s.Args {
								fc = fc || (isRef(info.TypeOf(a)) && mentionsRel(a))
							}
							return true
						}
						if fn.Pkg() != nil && mir.IsEnvTelemetryPackage(fn.Pkg().Path()) {
							return true
						}
						if fn.Pkg() != nil && fn.Pkg().Path() == "sync" && len(s.Args) == 1 && (fn.Name() == "Do" || fn.Name() == "OnceFunc" || fn.Name() == "OnceValue" || fn.Name() == "OnceValues") {
							if fn.Name() == "Do" {
								if sel, ok := unparen(s.Fun).(*ast.SelectorExpr); ok {
									writeTgt(sel.X)
								}
							}
							callCB(s.Args[0])
							return true
						}
						if isSyncAtomicWrite(fn) {
							if sel, ok := unparen(s.Fun).(*ast.SelectorExpr); ok && info.Selections[sel] != nil {
								writeTgt(sel.X)
							} else if len(s.Args) >= 1 {
								writeTgt(s.Args[0])
							}
							return true
						}
					}
					for _, a := range s.Args {
						callCB(a)
						fc = fc || mentionsRel(a)
					}
					if sel, ok := unparen(s.Fun).(*ast.SelectorExpr); ok && info.Selections[sel] != nil {
						fc = fc || mentionsRel(sel.X)
					}
				case *ast.Ident:
					if !lhsPure[s] {
						if v, ok := info.Uses[s].(*types.Var); ok {
							rec(v, reads)
						}
					}
				}
				return true
			})
		}
		walk(root, true)
		return
	}
	for ch := true; ch; {
		ch = false
		for i, ie := range info.InitOrder {
			if res.keptInitOrder[i] {
				continue
			}
			w, r, fc, _ := analyze(ie.Rhs)
			hit := fc || slices.ContainsFunc(ie.Lhs, func(v *types.Var) bool { return rel[v] })
			for v := range w {
				hit = hit || rel[v]
			}
			if hit {
				res.keptInitOrder[i], ch = true, true
				for v := range r {
					rel[v] = true
				}
			}
		}
		for fi, fn := range inits {
			hasLater := false
			for si := len(fn.Body.List) - 1; si >= 0; si-- {
				if res.keptStmts[fi][si] {
					hasLater = true
					continue
				}
				w, r, fc, hasRet := analyze(fn.Body.List[si])
				keep := fc || (hasLater && hasRet)
				for v := range w {
					keep = keep || rel[v]
				}
				if keep {
					res.keptStmts[fi][si], hasLater, ch = true, true, true
					for v := range r {
						rel[v] = true
					}
				}
			}
		}
	}
	return res
}

func pkgInitDeps(src *SourcePackage, liveVars map[*types.Var]bool) map[*types.Package]map[*types.Var]bool {
	if src == nil || src.Types == nil || src.TypesInfo == nil {
		return nil
	}
	deps, visFn := map[*types.Package]map[*types.Var]bool{}, map[*types.Func]bool{}
	local, inits := collectPkgFuncs(src)
	var insp func(ast.Node)
	insp = func(node ast.Node) {
		if node == nil {
			return
		}
		ast.Inspect(node, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if v, ok := src.TypesInfo.Uses[id].(*types.Var); ok && !v.IsField() && v.Pkg() != nil && v.Pkg() != src.Types && v.Pkg().Path() != "internal/cpu" && !mir.IsEnvTelemetryPackage(v.Pkg().Path()) {
					if deps[v.Pkg()] == nil {
						deps[v.Pkg()] = map[*types.Var]bool{}
					}
					deps[v.Pkg()][v] = true
				}
				if fn, ok := src.TypesInfo.Uses[id].(*types.Func); ok && !visFn[fn] && local[fn] != nil {
					visFn[fn] = true
					insp(local[fn].Body)
				}
			}
			return true
		})
	}
	if liveVars == nil {
		for _, ie := range src.TypesInfo.InitOrder {
			insp(ie.Rhs)
		}
		for _, fn := range inits {
			insp(fn.Body)
		}
		return deps
	}
	sl := computeInitSlice(src, liveVars)
	for i, ie := range src.TypesInfo.InitOrder {
		if sl.keptInitOrder[i] {
			insp(ie.Rhs)
		}
	}
	for fi, fn := range sl.initFuncs {
		for si, st := range fn.Body.List {
			if sl.keptStmts[fi][si] {
				insp(st)
			}
		}
	}
	return deps
}

func orderInitPkgs(root *types.Package, needed map[*types.Package]bool, sources SourcePackageMap, live map[*types.Package]map[*types.Var]bool) []*types.Package {
	var pkgs []*types.Package
	for p := range needed {
		pkgs = append(pkgs, p)
	}
	sort.Slice(pkgs, func(i, j int) bool { return pkgs[i].Path() < pkgs[j].Path() })
	if i := slices.Index(pkgs, root); i > 0 {
		pkgs[0], pkgs[i] = pkgs[i], pkgs[0]
	}
	st, out := map[*types.Package]uint8{}, make([]*types.Package, 0, len(pkgs))
	var visit func(*types.Package)
	visit = func(p *types.Package) {
		if p == nil || !needed[p] || st[p] != 0 {
			return
		}
		st[p] = 1
		if src := sources[p]; src != nil {
			var lv map[*types.Var]bool
			if p != root {
				if lv = live[p]; lv == nil {
					lv = map[*types.Var]bool{}
				}
			}
			var ds []*types.Package
			for d := range pkgInitDeps(src, lv) {
				ds = append(ds, d)
			}
			sort.Slice(ds, func(i, j int) bool { return ds[i].Path() < ds[j].Path() })
			for _, d := range ds {
				visit(d)
			}
		}
		st[p] = 2
		out = append(out, p)
	}
	for _, p := range pkgs {
		visit(p)
	}
	return out
}

// --- Unified InitOrder evaluator & EvalMIR driver ---

type (
	initShared struct {
		sources SourcePackageMap
		vals    map[*types.Var]sval
		consts  map[*types.Var]constant.Value
	}
	pkgInitPlan struct {
		shared          *initShared
		vals            map[*types.Var]sval
		consts          map[*types.Var]constant.Value
		foldedSyncOnce  map[*types.Var]bool
		unsupported     map[*types.Var]string
		unsupportedInit string
		unsupportedPos  token.Pos
	}
)

func lookupPlanVal(plan *pkgInitPlan, v *types.Var) (sval, bool) {
	if sv, ok := plan.vals[v]; ok {
		return sv, true
	}
	sv, ok := plan.shared.vals[v]
	return sv, ok
}

func evalIndexedLit(elts []ast.Expr, maxN int64, info *types.Info, consts map[*types.Var]constant.Value, fn func(int64, ast.Expr) error) (int64, error) {
	var next, hi int64
	has := false
	for _, elt := range elts {
		idx, ve := next, elt
		if kv, ok := elt.(*ast.KeyValueExpr); ok {
			cv, err := EvalStaticInitializer(kv.Key, info, consts)
			if err != nil {
				return 0, err
			}
			var ok bool
			if idx, ok = constant.Int64Val(constant.ToInt(cv)); !ok {
				return 0, diag.Errorf("literal index not int64")
			}
			ve = kv.Value
		}
		if idx < 0 || (maxN > 0 && idx >= maxN) {
			return 0, diag.Errorf("literal index %d OOB", idx)
		}
		if err := fn(idx, ve); err != nil {
			return 0, err
		}
		if !has || idx > hi {
			hi, has = idx, true
		}
		next = idx + 1
	}
	if !has {
		return 0, nil
	}
	return hi + 1, nil
}

func evalStructLitFields(st *types.Struct, lit *ast.CompositeLit, info *types.Info, fn func(int, types.Type, ast.Expr) error) error {
	pos := 0
	for _, elt := range lit.Elts {
		idx, ve := pos, elt
		if kv, ok := elt.(*ast.KeyValueExpr); ok {
			id, ok := unparen(kv.Key).(*ast.Ident)
			if !ok {
				return diag.Errorf("struct key must be ident")
			}
			f, ok := info.Uses[id].(*types.Var)
			if !ok {
				return diag.Errorf("struct key %q unresolved", id.Name)
			}
			idx = -1
			for i := range st.NumFields() {
				if st.Field(i) == f {
					idx = i
					break
				}
			}
			ve = kv.Value
		} else {
			pos++
		}
		if idx < 0 || idx >= st.NumFields() {
			return diag.Errorf("struct field index %d OOB", idx)
		}
		if err := fn(idx, st.Field(idx).Type(), ve); err != nil {
			return err
		}
	}
	return nil
}

func encodeMemLit(data []byte, base int, typ types.Type, expr ast.Expr, info *types.Info, sizes types.Sizes, consts map[*types.Var]constant.Value) error {
	if expr == nil {
		return nil
	}
	expr = unparen(expr)
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Basic:
		if u.Info()&(types.IsBoolean|types.IsInteger) == 0 {
			return diag.Errorf("initializer %s not bool/int", typ)
		}
		cv, err := EvalStaticInitializer(expr, info, consts)
		if err != nil {
			return err
		}
		return WriteGlobalScalar(data, base, typ, cv, sizes)
	case *types.Array:
		if u.Len() == 0 {
			return nil
		}
		lit, ok := expr.(*ast.CompositeLit)
		if !ok {
			return diag.Errorf("array init must be composite lit")
		}
		st := sizes.Sizeof(u.Elem())
		_, err := evalIndexedLit(lit.Elts, u.Len(), info, consts, func(i int64, ve ast.Expr) error {
			return encodeMemLit(data, base+int(i*st), u.Elem(), ve, info, sizes, consts)
		})
		return err
	case *types.Struct:
		lit, ok := expr.(*ast.CompositeLit)
		if !ok {
			return diag.Errorf("struct init must be composite lit")
		}
		offs := sizes.Offsetsof(mir.StructFields(u))
		return evalStructLitFields(u, lit, info, func(i int, ft types.Type, ve ast.Expr) error {
			if isZeroArray(ft) || IsZeroSizedStructType(ft) {
				return nil
			}
			return encodeMemLit(data, base+int(offs[i]), ft, ve, info, sizes, consts)
		})
	}
	return diag.Errorf("unsupported init %s", typ)
}

func evalOnceCallbackMIR(plan *pkgInitPlan, arg ast.Expr, src *SourcePackage) ([]sval, error) {
	arg = unparen(arg)
	var body *ast.BlockStmt
	var ft *ast.FuncType
	var sig *types.Signature
	var named *types.Func
	tSrc := src
	if lit, ok := arg.(*ast.FuncLit); ok && lit.Body != nil {
		body, ft = lit.Body, lit.Type
		sig, _ = src.TypesInfo.TypeOf(lit).(*types.Signature)
	} else {
		var fn *types.Func
		if id, ok := arg.(*ast.Ident); ok {
			fn, _ = src.TypesInfo.Uses[id].(*types.Func)
		} else if sel, ok := arg.(*ast.SelectorExpr); ok {
			fn, _ = src.TypesInfo.Uses[sel.Sel].(*types.Func)
		}
		if fn == nil {
			return nil, diag.Errorf("sync.Once callback must be static func")
		}
		named = fn
		if fn.Pkg() != nil && fn.Pkg() != src.Types {
			tSrc = plan.shared.sources[fn.Pkg()]
		}
	}
	mod, err := buildEvalMIRFromAST(tSrc, plan.shared.sources, body, ft, sig, arg.Pos(), named)
	if err != nil {
		return nil, err
	}
	rets, _, err := runEvalMIROnPlan(plan, mod, tSrc.TypesSizes)
	return rets, err
}

func evalInit(plan *pkgInitPlan, t types.Type, expr ast.Expr, src *SourcePackage) (sval, error) {
	ex, info, sizes := unparen(expr), src.TypesInfo, src.TypesSizes
	if mir.IsErrorType(t) {
		var arg ast.Expr
		if c, ok := ex.(*ast.CallExpr); ok && len(c.Args) == 1 {
			if fn, ok := resolveCalledFunc(c, info); ok && isNamedFunc(fn, "errors", "New") {
				arg = c.Args[0]
			}
		} else if u, ok := ex.(*ast.UnaryExpr); ok && u.Op == token.AND {
			if lit, ok := unparen(u.X).(*ast.CompositeLit); ok && len(lit.Elts) == 1 && isNamedType(info.TypeOf(lit), "errors", "errorString") {
				arg = lit.Elts[0]
				if kv, ok := arg.(*ast.KeyValueExpr); ok {
					arg = kv.Value
				}
			}
		}
		if arg != nil {
			if cv, err := EvalStaticInitializer(arg, info, plan.consts); err == nil && cv != nil && cv.Kind() == constant.String {
				return sval{kind: svErrSentinel, typ: t, key: constant.StringVal(cv)}, nil
			}
		}
		return sval{}, diag.Errorf("error global not constant errors.New")
	}
	if isGodebugPtr(t) {
		if c, ok := ex.(*ast.CallExpr); ok && len(c.Args) == 1 {
			if fn, ok := resolveCalledFunc(c, info); ok && isNamedFunc(fn, "internal/godebug", "New") {
				return sval{kind: svGodebug, typ: t}, nil
			}
		}
		return sval{}, diag.Errorf("godebug.Setting must be godebug.New")
	}
	if c, ok := ex.(*ast.CallExpr); ok && len(c.Args) == 1 {
		if fn, ok := resolveCalledFunc(c, info); ok && fn.Pkg() != nil && fn.Pkg().Path() == "sync" {
			if fn.Name() == "OnceFunc" && isOnceFuncType(t) {
				_, err := evalOnceCallbackMIR(plan, c.Args[0], src)
				return sval{kind: svOnceFunc, typ: t}, err
			}
			if fn.Name() == "OnceValue" || fn.Name() == "OnceValues" {
				arity := 1
				if fn.Name() == "OnceValues" {
					arity = 2
				}
				sig, _ := underOf[*types.Signature](t)
				rets, err := evalOnceCallbackMIR(plan, c.Args[0], src)
				if err != nil || sig == nil || len(rets) != arity || sig.Results().Len() != arity {
					if err != nil {
						return sval{}, err
					}
					return sval{}, diag.Errorf("sync.%s signature mismatch", fn.Name())
				}
				for i, r := range rets {
					rt := sig.Results().At(i).Type()
					switch {
					case mir.IsScalar(rt) && r.kind == svScalar:
						norm := NormalizeStaticConstant(r.cval, rt, sizes)
						b := make([]byte, int(sizes.Sizeof(rt)))
						if err := WriteGlobalScalar(b, 0, rt, norm, sizes); err != nil {
							return sval{}, err
						}
						rets[i] = sval{kind: svScalar, typ: rt, cval: norm, bytes: b, align: int(sizes.Alignof(rt))}
					case mir.IsStringType(rt) && r.kind == svScalar && r.cval != nil && r.cval.Kind() == constant.String:
						rets[i] = sval{kind: svScalar, typ: rt, cval: r.cval, bytes: []byte(constant.StringVal(r.cval)), align: 1}
					case mir.IsErrorType(rt) && r.kind == svNil:
						rets[i] = sval{kind: svNil, typ: rt, isNil: true}
					case mir.IsMemoryType(rt) && r.kind == svMem && int64(len(r.bytes)) == sizes.Sizeof(rt) && int64(len(r.bytes)) <= maxFoldedOnceTableBytes:
						rets[i] = sval{kind: svMem, typ: rt, bytes: slices.Clone(r.bytes), align: int(sizes.Alignof(rt))}
					case isROMemPtr(rt):
						p, _ := underOf[*types.Pointer](rt)
						rets[i] = sval{kind: svPtr, typ: rt, elemType: p.Elem(), bytes: slices.Clone(r.bytes), align: max(1, int(sizes.Alignof(p.Elem()))), isNil: isSvalNil(r)}
					case isROSlice(rt):
						sl, _ := underOf[*types.Slice](rt)
						rets[i] = sval{kind: svSlice, typ: rt, elemType: sl.Elem(), bytes: slices.Clone(r.bytes), sliceLen: r.sliceLen, stride: sizes.Sizeof(sl.Elem()), align: int(sizes.Alignof(sl.Elem())), isNil: isSvalNil(r)}
					case isROStrSlice(rt):
						rets[i] = sval{kind: svSlice, typ: rt, elemType: types.Typ[types.String], elems: slices.Clone(r.elems), isNil: isSvalNil(r)}
					case IsReadOnlyStringMapGlobalType(rt):
						rets[i] = sval{kind: svStrMap, typ: rt, strMap: r.strMap, isNil: isSvalNil(r)}
					default:
						return sval{}, diag.Errorf("type %s not freezeable in sync.%s", rt, fn.Name())
					}
				}
				return sval{kind: svOnceVal, typ: t, elems: rets}, nil
			}
		}
	}
	if elem, ok := IsUniqueHandleType(t); ok {
		if rv, ok := lookupVarRef(ex, info); ok {
			if sv, ok := lookupPlanVal(plan, rv); ok && sv.kind == svUnique {
				return sv, nil
			}
		}
		if lit, ok := ex.(*ast.CompositeLit); ok && len(lit.Elts) == 0 {
			return sval{kind: svUnique, typ: t, elemType: elem, isNil: true}, nil
		}
		c, ok := ex.(*ast.CallExpr)
		fn, hfn := resolveCalledFunc(c, info)
		if !ok || len(c.Args) != 1 || !hfn || !isNamedFunc(fn, "unique", "Make") {
			return sval{}, diag.Errorf("unique.Handle must be unique.Make")
		}
		tn := types.TypeString(types.Unalias(elem), func(p *types.Package) string { return p.Path() })
		if isZeroArray(elem) || IsZeroSizedStructType(elem) || (mir.IsMemoryType(elem) && sizes.Sizeof(elem) == 0) {
			return sval{kind: svUnique, typ: t, elemType: elem, key: tn + ":zero", align: 8, zeroSz: true}, nil
		}
		v, err := evalInit(plan, elem, c.Args[0], src)
		if err != nil {
			return sval{}, err
		}
		switch {
		case mir.IsMemoryType(elem):
			return sval{kind: svUnique, typ: t, elemType: elem, key: fmt.Sprintf("%s:mem:%x", tn, canonicalValueBytes(elem, v.bytes, sizes)), bytes: v.bytes, align: int(sizes.Alignof(elem))}, nil
		case mir.IsStringType(elem) && v.cval != nil && v.cval.Kind() == constant.String:
			s := constant.StringVal(v.cval)
			return sval{kind: svUnique, typ: t, elemType: elem, key: fmt.Sprintf("%s:str:%d:%s", tn, len(s), s), bytes: []byte(s), align: 1}, nil
		case v.kind == svStruct:
			return sval{kind: svUnique, typ: t, elemType: elem, key: canonicalStructKey(elem, v, sizes), align: 1, slot: &v}, nil
		}
		return sval{}, diag.Errorf("unique.Make %s unsupported", elem)
	}
	if mir.IsStringType(t) {
		cv, err := EvalStaticInitializer(ex, info, plan.consts)
		if err != nil || cv == nil || cv.Kind() != constant.String {
			return sval{}, diag.Errorf("string init not constant")
		}
		return mkSc(t, cv), nil
	}
	if p, ok := underOf[*types.Pointer](t); ok {
		if id, ok := ex.(*ast.Ident); ok && id.Name == "nil" {
			return sval{kind: svPtr, typ: t, elemType: p.Elem(), isNil: true}, nil
		}
		if rv, ok := lookupVarRef(ex, info); ok {
			if sv, ok := lookupPlanVal(plan, rv); ok && sv.kind == svPtr {
				return sv, nil
			}
		}
		if u, ok := ex.(*ast.UnaryExpr); ok && u.Op == token.AND {
			inner := unparen(u.X)
			if mir.IsMemoryType(p.Elem()) {
				if sz, al := sizes.Sizeof(p.Elem()), int(sizes.Alignof(p.Elem())); sz >= 0 && sz <= 64*1024 && al > 0 && al <= 8 {
					raw := make([]byte, int(sz))
					if sz == 0 || encodeMemLit(raw, 0, p.Elem(), inner, info, sizes, plan.consts) == nil {
						return sval{kind: svPtr, typ: t, elemType: p.Elem(), bytes: raw, align: al, slot: &sval{kind: svMem, typ: p.Elem(), bytes: raw, align: al}}, nil
					}
				}
			} else if st, ok := underOf[*types.Struct](p.Elem()); ok {
				if IsReadOnlyStructPointerGlobalType(t) {
					v, err := evalStructInit(plan, p.Elem(), st, inner, src)
					return sval{kind: svPtr, typ: t, elemType: p.Elem(), align: 1, slot: &v}, err
				}
				if lit, ok := inner.(*ast.CompositeLit); ok {
					if len(lit.Elts) > 0 && isROStructVal(p.Elem()) {
						if _, err := evalStructInit(plan, p.Elem(), st, lit, src); err != nil {
							return sval{}, err
						}
					}
					return sval{kind: svPtr, typ: t, elemType: p.Elem(), align: 1, slot: &sval{kind: svMem, typ: p.Elem(), align: 1}}, nil
				}
			}
		}
		if isROMemPtr(t) {
			sig := types.NewSignatureType(nil, nil, nil, nil, types.NewTuple(types.NewVar(ex.Pos(), src.Types, "", t)), false)
			mod, err := buildEvalMIRFromAST(src, plan.shared.sources, &ast.BlockStmt{List: []ast.Stmt{&ast.ReturnStmt{Results: []ast.Expr{ex}}}}, &ast.FuncType{}, sig, ex.Pos(), nil)
			if err != nil {
				return sval{}, err
			}
			rets, _, err := runEvalMIROnPlan(plan, mod, sizes)
			if err != nil || len(rets) != 1 || rets[0].kind != svPtr || rets[0].bytes == nil {
				if err != nil {
					return sval{}, err
				}
				return sval{}, diag.Errorf("ptr init not constant")
			}
			al, raw := max(1, int(sizes.Alignof(p.Elem()))), slices.Clone(rets[0].bytes)
			return sval{kind: svPtr, typ: t, elemType: p.Elem(), bytes: raw, align: al, slot: &sval{kind: svMem, typ: p.Elem(), bytes: raw, align: al}}, nil
		}
		return sval{}, diag.Errorf("ptr target %s not immutable", p.Elem())
	}
	if IsReadOnlyStringMapGlobalType(t) {
		m, _ := underOf[*types.Map](t)
		lit, ok := ex.(*ast.CompositeLit)
		if !ok || len(lit.Elts) > 256 {
			return sval{}, diag.Errorf("string map must be bounded composite lit")
		}
		sm := &mir.RodataStringMapInfo{ValType: m.Elem(), Entries: make([]mir.RodataStringMapEntry, 0, len(lit.Elts))}
		for _, elt := range lit.Elts {
			kv, ok := elt.(*ast.KeyValueExpr)
			if !ok {
				return sval{}, diag.Errorf("string map requires Key: value")
			}
			kc, kerr := EvalStaticInitializer(kv.Key, info, plan.consts)
			vc, verr := EvalStaticInitializer(kv.Value, info, plan.consts)
			if kerr != nil || verr != nil || kc == nil || kc.Kind() != constant.String {
				return sval{}, diag.Errorf("string map entry not const")
			}
			if err := setStringMapEntry(sm, constant.StringVal(kc), vc, sizes); err != nil {
				return sval{}, err
			}
		}
		return sval{kind: svStrMap, typ: t, strMap: sm}, nil
	}
	if arr, isArr := underOf[*types.Array](t); (isArr && mir.IsStringType(arr.Elem())) || isROStrSlice(t) || isROStructPtrSlice(t) {
		var elem types.Type
		maxN := int64(4096)
		if isArr {
			elem, maxN = arr.Elem(), arr.Len()
		} else {
			sl, _ := underOf[*types.Slice](t)
			elem = sl.Elem()
			if isROStructPtrSlice(t) {
				maxN = 1024
			}
			if rv, ok := lookupVarRef(ex, info); ok {
				if sv, ok := lookupPlanVal(plan, rv); ok && sv.kind == svSlice && len(sv.elems) > 0 {
					return sval{kind: svSlice, typ: t, elemType: elem, elems: slices.Clone(sv.elems), sliceLen: int64(len(sv.elems))}, nil
				}
			}
		}
		lit, ok := ex.(*ast.CompositeLit)
		if !ok || maxN <= 0 || maxN > 4096 {
			return sval{}, diag.Errorf("slice/array lit invalid")
		}
		byIdx := map[int64]sval{}
		n, err := evalIndexedLit(lit.Elts, maxN, info, plan.consts, func(i int64, ve ast.Expr) error {
			ev, err := evalInit(plan, elem, ve, src)
			byIdx[i] = ev
			return err
		})
		if err != nil {
			return sval{}, err
		}
		if isArr {
			n = arr.Len()
		}
		elems := make([]sval, int(n))
		for i := range elems {
			if ev, ok := byIdx[int64(i)]; ok {
				elems[i] = ev
			} else if isROStructPtrSlice(t) {
				return sval{}, diag.Errorf("struct ptr slice has nil")
			} else {
				elems[i] = mkSc(elem, constant.MakeString(""))
			}
		}
		return sval{kind: svSlice, typ: t, elemType: elem, elems: elems, sliceLen: n}, nil
	}
	if sl, ok := underOf[*types.Slice](t); ok && mir.IsMemoryType(sl.Elem()) {
		if id, ok := ex.(*ast.Ident); ok && id.Name == "nil" {
			return sval{kind: svSlice, typ: t, elemType: sl.Elem(), stride: sizes.Sizeof(sl.Elem()), isNil: true}, nil
		}
		if rv, ok := lookupVarRef(ex, info); ok {
			if sv, ok := lookupPlanVal(plan, rv); ok && sv.kind == svSlice && sv.sliceLen > 0 {
				cp := sv
				cp.typ, cp.bytes = t, slices.Clone(sv.bytes)
				return cp, nil
			}
		}
		if isByteType(sl.Elem()) {
			if c, ok := ex.(*ast.CallExpr); ok && len(c.Args) == 1 {
				if cv, err := EvalStaticInitializer(c.Args[0], info, plan.consts); err == nil && cv != nil && cv.Kind() == constant.String && len(constant.StringVal(cv)) > 0 {
					s := constant.StringVal(cv)
					return sval{kind: svSlice, typ: t, elemType: sl.Elem(), bytes: []byte(s), sliceLen: int64(len(s)), stride: 1}, nil
				}
				if in, ok := unparen(c.Args[0]).(*ast.CallExpr); ok && len(in.Args) == 1 && mir.IsStringType(info.TypeOf(in)) {
					if cv, err := EvalStaticInitializer(in.Args[0], info, plan.consts); err == nil && cv != nil && cv.Kind() == constant.Int {
						if r, ok := constant.Int64Val(cv); ok {
							s := string(rune(r))
							return sval{kind: svSlice, typ: t, elemType: sl.Elem(), bytes: []byte(s), sliceLen: int64(len(s)), stride: 1}, nil
						}
					}
				}
			}
		}
		lit, ok := ex.(*ast.CompositeLit)
		st := sizes.Sizeof(sl.Elem())
		if !ok || st <= 0 {
			return sval{}, diag.Errorf("slice init must be composite lit")
		}
		type pair struct {
			i int64
			e ast.Expr
		}
		var ps []pair
		n, err := evalIndexedLit(lit.Elts, (1<<20)/st, info, plan.consts, func(i int64, ve ast.Expr) error {
			ps = append(ps, pair{i, ve})
			return nil
		})
		if err != nil {
			return sval{}, err
		}
		buf := make([]byte, int(n*st))
		for _, p := range ps {
			if err := encodeMemLit(buf, int(p.i*st), sl.Elem(), p.e, info, sizes, plan.consts); err != nil {
				return sval{}, err
			}
		}
		return sval{kind: svSlice, typ: t, elemType: sl.Elem(), bytes: buf, sliceLen: n, stride: st}, nil
	}
	if isROStructVal(t) {
		st, _ := underOf[*types.Struct](t)
		return evalStructInit(plan, t, st, ex, src)
	}
	if mir.IsMemoryType(t) {
		sz := sizes.Sizeof(t)
		if sz <= 0 || sz > int64(^uint(0)>>1) {
			return sval{}, diag.Errorf("init size %d unsupported", sz)
		}
		raw := make([]byte, int(sz))
		if err := encodeMemLit(raw, 0, t, ex, info, sizes, plan.consts); err != nil {
			return sval{}, err
		}
		sv := sval{kind: svMem, typ: t, bytes: raw}
		if mir.IsScalar(t) {
			if cv, err := readMemScalar(raw, 0, t, sizes); err == nil {
				sv.cval = NormalizeStaticConstant(cv, t, sizes)
			}
		}
		return sv, nil
	}
	return sval{}, diag.Errorf("unsupported init %s", t)
}

func evalStructInit(plan *pkgInitPlan, t types.Type, st *types.Struct, expr ast.Expr, src *SourcePackage) (sval, error) {
	ex := unparen(expr)
	if rv, ok := lookupVarRef(ex, src.TypesInfo); ok {
		if sv, ok := lookupPlanVal(plan, rv); ok && sv.kind == svStruct {
			return sv, nil
		}
	}
	lit, ok := ex.(*ast.CompositeLit)
	if !ok {
		return sval{}, diag.Errorf("struct init must be composite lit")
	}
	fields := make([]sval, st.NumFields())
	for i := range st.NumFields() {
		ft := st.Field(i).Type()
		if isROStructVal(ft) {
			nst, _ := underOf[*types.Struct](ft)
			fields[i], _ = evalStructInit(plan, ft, nst, &ast.CompositeLit{}, src)
		} else {
			fields[i] = zeroSval(ft, src.TypesSizes)
		}
	}
	return sval{kind: svStruct, typ: t, elems: fields}, evalStructLitFields(st, lit, src.TypesInfo, func(i int, ft types.Type, ve ast.Expr) error {
		if isZeroArray(ft) || IsZeroSizedStructType(ft) {
			return nil
		}
		if mir.IsScalar(ft) {
			cv, err := EvalStaticInitializer(ve, src.TypesInfo, plan.consts)
			if err == nil {
				fields[i] = mkSc(ft, NormalizeStaticConstant(cv, ft, src.TypesSizes))
			}
			return err
		}
		fv, err := evalInit(plan, ft, ve, src)
		fields[i] = fv
		return err
	})
}

func planPackageInits(src *SourcePackage, shared *initShared, usedVars map[*types.Var]bool) *pkgInitPlan {
	plan := &pkgInitPlan{shared: shared, vals: map[*types.Var]sval{}, consts: shared.consts, foldedSyncOnce: map[*types.Var]bool{}, unsupported: map[*types.Var]string{}}
	if src == nil || src.Types == nil || src.TypesInfo == nil || src.TypesSizes == nil {
		return plan
	}
	for _, ie := range src.TypesInfo.InitOrder {
		if len(ie.Lhs) != 1 {
			for _, v := range ie.Lhs {
				plan.unsupported[v] = "initializer produces multiple values"
			}
			continue
		}
		v := ie.Lhs[0]
		if sv, err := evalInit(plan, v.Type(), ie.Rhs, src); err != nil {
			plan.unsupported[v] = err.Error()
		} else {
			plan.vals[v], shared.vals[v] = sv, sv
			if mir.IsScalar(v.Type()) && sv.cval != nil {
				plan.consts[v], shared.consts[v] = sv.cval, sv.cval
			}
		}
	}
	for _, nm := range src.Types.Scope().Names() {
		if v, ok := src.Types.Scope().Lookup(nm).(*types.Var); ok && !v.IsField() && mir.IsScalar(v.Type()) && plan.unsupported[v] == "" {
			if _, ok := plan.consts[v]; !ok {
				plan.consts[v] = zeroConst(v.Type())
			}
		}
	}
	runInit := func(stmts []ast.Stmt, pos token.Pos) bool {
		if len(stmts) == 0 {
			return true
		}
		mod, err := buildEvalMIRFromAST(src, shared.sources, &ast.BlockStmt{List: stmts}, &ast.FuncType{}, nil, pos, nil)
		if err != nil {
			plan.unsupportedInit, plan.unsupportedPos = err.Error(), pos
			return false
		}
		if _, epos, err := runEvalMIROnPlan(plan, mod, src.TypesSizes); err != nil {
			if !epos.IsValid() {
				epos = pos
			}
			plan.unsupportedInit, plan.unsupportedPos = err.Error(), epos
			return false
		}
		return true
	}
	if usedVars == nil {
		_, inits := collectPkgFuncs(src)
		for _, fn := range inits {
			if !runInit(fn.Body.List, fn.Pos()) {
				return plan
			}
		}
		return plan
	}
	sl := computeInitSlice(src, usedVars)
	for fi, fn := range sl.initFuncs {
		var kept []ast.Stmt
		for si, st := range fn.Body.List {
			if sl.keptStmts[fi][si] {
				kept = append(kept, st)
			}
		}
		if len(kept) > 0 && !runInit(kept, kept[0].Pos()) {
			return plan
		}
	}
	return plan
}

// --- mir.Image serialization & PlanGlobalDataIR ---

func internRodataStr(img *mir.Image, s string) mir.RodataStringEntry {
	if len(s) == 0 {
		return mir.RodataStringEntry{}
	}
	return mir.RodataStringEntry{Value: s, Offset: img.InternRodata([]byte(s), 1), Length: int64(len(s))}
}
func ensureRodata(img *mir.Image) {
	if len(img.Rodata) == 0 {
		img.AllocRodata([]byte{0}, 1)
	}
}
func staticTableFromStringMap(sm *mir.RodataStringMapInfo, img *mir.Image) []mir.StaticKV {
	kvs := make([]mir.StaticKV, len(sm.Entries))
	for i, e := range sm.Entries {
		var val []byte
		if mir.IsStringType(sm.ValType) {
			sm.Entries[i].StrOffset = internRodataStr(img, e.StrValue).Offset
			val = []byte(e.StrValue)
		} else {
			var b [8]byte
			binary.LittleEndian.PutUint64(b[:], e.Value)
			val = b[:]
		}
		kvs[i] = mir.StaticKV{Key: []byte(e.Key), Val: val}
	}
	return kvs
}

func serializeStructPtr(sv sval, sizes types.Sizes, img *mir.Image) (mir.RodataStructPtrInfo, []mir.FrozenReloc) {
	st, _ := underOf[*types.Struct](sv.typ)
	info := mir.RodataStructPtrInfo{StructType: st, ScalarFields: map[int]constant.Value{}, SliceFields: map[int]mir.RodataSliceInfo{}}
	var rels []mir.FrozenReloc
	offs := sizes.Offsetsof(mir.StructFields(st))
	for i := range st.NumFields() {
		ft, fv := st.Field(i).Type(), sv.elems[i]
		if mir.IsScalar(ft) {
			info.ScalarFields[i] = fv.cval
		} else if sl, ok := underOf[*types.Slice](ft); ok {
			al, off := max(1, int(sizes.Alignof(sl.Elem()))), int64(0)
			if fv.sliceLen > 0 && len(fv.bytes) > 0 {
				off = img.InternRodata(fv.bytes, al)
				rels = append(rels, mir.FrozenReloc{AtOffset: offs[i], TargetSec: ".rodata", TargetOffset: off})
			}
			info.SliceFields[i] = mir.RodataSliceInfo{ElemType: sl.Elem(), Length: fv.sliceLen, Stride: sizes.Sizeof(sl.Elem()), Align: al, Offset: off, Raw: fv.bytes}
		}
	}
	return info, rels
}

func serializeStructVal(sv sval, sizes types.Sizes, img *mir.Image, ptrOffs map[*sval]int64) (mir.RodataStructValInfo, []mir.FrozenReloc) {
	st, _ := underOf[*types.Struct](sv.typ)
	info := mir.RodataStructValInfo{
		StructType: st, ScalarFields: map[int]constant.Value{}, StringFields: map[int]mir.RodataStringEntry{},
		PtrFields: map[int]mir.RodataStructPtrFieldInfo{}, NestedFields: map[int]mir.RodataStructValInfo{}, MemFields: map[int]mir.RodataMemFieldInfo{},
	}
	var rels []mir.FrozenReloc
	offs := sizes.Offsetsof(mir.StructFields(st))
	for i := range st.NumFields() {
		ft, fv := st.Field(i).Type(), sv.elems[i]
		switch {
		case isZeroArray(ft) || IsZeroSizedStructType(ft):
		case mir.IsScalar(ft):
			info.ScalarFields[i] = fv.cval
		case mir.IsStringType(ft):
			se := internRodataStr(img, constant.StringVal(fv.cval))
			info.StringFields[i] = se
			if se.Length > 0 {
				rels = append(rels, mir.FrozenReloc{AtOffset: offs[i], TargetSec: ".rodata", TargetOffset: se.Offset})
			}
		case isPointerType(ft):
			p, _ := underOf[*types.Pointer](ft)
			if fv.slot == nil || fv.isNil {
				info.PtrFields[i] = mir.RodataStructPtrFieldInfo{ElemType: p.Elem(), IsNil: true}
				continue
			}
			off, ok := ptrOffs[fv.slot]
			if !ok {
				b := fv.slot.bytes
				if len(b) == 0 {
					b = []byte{0}
				}
				off = img.AllocRodata(b, max(1, fv.align))
				ptrOffs[fv.slot] = off
			}
			rels = append(rels, mir.FrozenReloc{AtOffset: offs[i], TargetSec: ".rodata", TargetOffset: off})
			var spInfo *mir.RodataStructPtrInfo
			if fv.slot.kind == svStruct {
				v, sr := serializeStructPtr(*fv.slot, sizes, img)
				spInfo, rels = &v, append(rels, sr...)
			}
			info.PtrFields[i] = mir.RodataStructPtrFieldInfo{ElemType: p.Elem(), Offset: off, Size: int64(len(fv.slot.bytes)), StructPtr: spInfo}
		case mir.IsMemoryType(ft):
			al, off := max(1, int(sizes.Alignof(ft))), int64(0)
			if len(fv.bytes) > 0 {
				off = img.InternRodata(fv.bytes, al)
			}
			info.MemFields[i] = mir.RodataMemFieldInfo{Type: ft, Offset: off, Size: int64(len(fv.bytes)), Raw: fv.bytes}
		case fv.kind == svStruct:
			nv, nr := serializeStructVal(fv, sizes, img, ptrOffs)
			info.NestedFields[i], rels = nv, append(rels, nr...)
		}
	}
	return info, rels
}

func freezeEmbedFS(entries []EmbedEntry, img *mir.Image) (mir.RodataEmbedFSInfo, []mir.FrozenReloc) {
	const fileSz = 48
	buf, maxLen := make([]byte, len(entries)*fileSz), int64(0)
	for i, e := range entries {
		ne, de := internRodataStr(img, e.Name), mir.RodataStringEntry{}
		if len(e.Data) > 0 {
			de = internRodataStr(img, string(e.Data))
			maxLen = max(maxLen, int64(len(e.Data)))
		}
		b := i * fileSz
		binary.LittleEndian.PutUint64(buf[b+0:], uint64(ne.Offset))
		binary.LittleEndian.PutUint64(buf[b+8:], uint64(ne.Length))
		binary.LittleEndian.PutUint64(buf[b+16:], uint64(de.Offset))
		binary.LittleEndian.PutUint64(buf[b+24:], uint64(de.Length))
		copy(buf[b+32:b+48], e.Hash[:])
	}
	arrOff := img.AllocRodata(buf, 8)
	hdr := make([]byte, 24)
	binary.LittleEndian.PutUint64(hdr[0:], uint64(arrOff))
	binary.LittleEndian.PutUint64(hdr[8:], uint64(len(entries)))
	binary.LittleEndian.PutUint64(hdr[16:], uint64(len(entries)))
	return mir.RodataEmbedFSInfo{FilesSliceOffset: img.AllocRodata(hdr, 8), FilesArrayOffset: arrOff, Count: int64(len(entries)), MaxFileLen: maxLen, Entries: entries},
		[]mir.FrozenReloc{{AtOffset: 0, TargetSec: ".rodata", TargetOffset: arrOff}}
}

func globalErr(sources SourcePackageMap, g *mir.Global, msg string) error {
	err := diag.Errorf("%s", msg)
	if g != nil && g.Object != nil {
		if s := sources[g.Object.Pkg()]; s != nil {
			return wrapDirectiveSourceError(s.Fset, g.Pos, err)
		}
	}
	return err
}

func PlanGlobalDataFromModuleIR(sources SourcePackageMap, mod *mir.Module, pkgMod map[*types.Var]bool, ruraqPkg string, hooks GlobalPlanHooks) (*mir.GlobalLayout, error) {
	layout := mir.NewGlobalLayout()
	var root *SourcePackage
	for _, s := range sources {
		if s.Root {
			root = s
			break
		}
	}
	layout.BindModuleGlobals(mod)
	layout.UsedIR = ReferencedPackageGlobalsIR(mod)
	for g := range layout.UsedIR {
		layout.MarkUsed(g)
	}
	if root == nil || root.Types == nil || root.TypesInfo == nil || root.TypesSizes == nil {
		if len(layout.UsedIR) != 0 {
			return nil, diag.Errorf("ruraq: package global layout is unavailable")
		}
		return layout, nil
	}
	return PlanGlobalDataIR(layout, mod, pkgMod, sources, root, ruraqPkg, hooks)
}

func PlanGlobalDataIR(layout *mir.GlobalLayout, mod *mir.Module, pkgMod map[*types.Var]bool, sources SourcePackageMap, root *SourcePackage, ruraqPkg string, hooks GlobalPlanHooks) (*mir.GlobalLayout, error) {
	if layout == nil {
		layout = mir.NewGlobalLayout()
	}
	if len(layout.UsedIR) == 0 {
		return layout, nil
	}
	var fns []*mir.Func
	if mod != nil {
		fns = mod.Functions
	}
	syncOnceTgts := FindSyncOnceDoTargetsIR(fns, layout.UsedIR)
	nonOnce := fns
	if len(syncOnceTgts) > 0 {
		oset := map[*mir.Func]bool{}
		for _, cb := range syncOnceTgts {
			oset[cb] = true
		}
		nonOnce = slices.DeleteFunc(slices.Clone(fns), func(fn *mir.Func) bool { return oset[fn] })
	}
	computeMod := func(fs []*mir.Func) map[*mir.Global]bool {
		m := ModifiedPackageGlobalsIR(fs)
		for o, ch := range pkgMod {
			if ch && o != nil {
				if g := layout.GlobalForObject(o); g != nil {
					m[g] = true
				}
			}
		}
		return m
	}
	modified := computeMod(nonOnce)

	embedCache := map[*types.Package]map[*types.Var]EmbedVarPlan{}
	getEmbeds := func(p *types.Package) (map[*types.Var]EmbedVarPlan, error) {
		if p == nil {
			return nil, nil
		}
		if c, ok := embedCache[p]; ok {
			return c, nil
		}
		s := sources[p]
		if s == nil || len(s.Syntax) == 0 || s.Fset == nil || s.TypesInfo == nil {
			embedCache[p] = nil
			return nil, nil
		}
		ep, err := ParsePackageEmbeds(s.Syntax, s.Fset, s.TypesInfo)
		if err != nil {
			return nil, err
		}
		embedCache[p] = ep
		return ep, nil
	}
	isSupported := func(g *mir.Global, o *types.Var, ep *EmbedVarPlan, isMod bool) bool {
		t := o.Type()
		if mir.IsMemoryType(t) || (ep != nil && (ep.Kind == EmbedBytes || !isMod)) || (IsSyncOnceType(t) && (syncOnceTgts[g] != nil || !isMod)) {
			return true
		}
		if isMod {
			return false
		}
		_, isUH := IsUniqueHandleType(t)
		return isUH || isROMemPtr(t) || isGodebugPtr(t) || isOnceFuncType(t) || isHydratedFuncType(t) ||
			((isROSlice(t) || isROStrSlice(t)) && !roGlobalMod(nonOnce, g, mir.OpUnOp, token.MUL, roModSlice)) ||
			(IsReadOnlyStructPointerGlobalType(t) && !roGlobalMod(nonOnce, g, mir.OpUnOp, token.MUL, roModStructPtr)) ||
			(isROStructPtrSlice(t) && !roGlobalMod(nonOnce, g, mir.OpUnOp, token.MUL, roModStructPtrSlice)) ||
			(isROStructVal(t) && !roGlobalMod(nonOnce, g, mir.OpFieldAddr, 0, 0)) ||
			(IsReadOnlyStringMapGlobalType(t) && !RodataStringMapModifiedIR(nonOnce, g))
	}

	usedByPkg, needed := map[*types.Package]map[*types.Var]bool{}, map[*types.Package]bool{root.Types: true}
	addUsed := func(o *types.Var) {
		needed[o.Pkg()] = true
		if usedByPkg[o.Pkg()] == nil {
			usedByPkg[o.Pkg()] = map[*types.Var]bool{}
		}
		usedByPkg[o.Pkg()][o] = true
	}
	for g := range layout.UsedIR {
		o := g.Object
		if o != nil && IsZeroSizedStructType(o.Type()) {
			layout.SetAddress(g, mir.GlobalAddress{})
			continue
		}
		if o == nil || (hooks.IsMapDescriptor != nil && hooks.IsMapDescriptor(g, ruraqPkg)) || mir.IsChannelType(o.Type()) {
			continue
		}
		if _, sent := SentinelErrorCodeObject(o, ruraqPkg); sent && !modified[g] {
			if s := sources[o.Pkg()]; s != nil && s.TypesInfo != nil && s.TypesSizes != nil {
				addUsed(o)
			}
			continue
		}
		if mir.IsNetipType(o.Type()) {
			if hooks.ResolveNetipInit == nil {
				return nil, globalErr(sources, g, "netip global requires MustParse initializer")
			}
			v, err := hooks.ResolveNetipInit(layout, g)
			if err != nil {
				return nil, globalErr(sources, g, err.Error())
			}
			layout.NetipValuesIR[g] = v
			layout.SetAddress(g, mir.GlobalAddress{})
			continue
		}
		if mir.IsErrorType(o.Type()) {
			return nil, globalErr(sources, g, fmt.Sprintf("ordinary package variable %s has unsupported global storage type %s", g.Name, o.Type()))
		}
		if isPointerType(o.Type()) {
			if fn, in := storedBPFArrayElemPtr(mod, g, ruraqPkg, hooks); in != nil {
				const msg = "BPF array element address cannot escape"
				if fn != nil && fn.Source != nil && fn.Source.Fset != nil {
					return nil, directiveSourceError(fn.Source.Fset, in.Position, msg)
				}
				return nil, diag.Errorf("%s: %s", fn.QualifiedName(), msg)
			}
		}
		src := sources[o.Pkg()]
		if src == nil || src.TypesInfo == nil || src.TypesSizes == nil {
			if mir.IsScalar(o.Type()) && !modified[g] && root.TypesSizes.Sizeof(o.Type()) > 0 && root.TypesSizes.Alignof(o.Type()) <= 8 {
				continue
			}
			return nil, globalErr(sources, g, fmt.Sprintf("ordinary package variable %s has no source metadata", g.Name))
		}
		addUsed(o)
		embeds, err := getEmbeds(o.Pkg())
		if err != nil {
			return nil, err
		}
		var ep *EmbedVarPlan
		if e, ok := embeds[o]; ok {
			ep = &e
		}
		if !isSupported(g, o, ep, modified[g]) {
			msg := fmt.Sprintf("ordinary package variable %s has unsupported global storage type %s", g.Name, o.Type())
			if isPointerType(o.Type()) {
				msg += "; pointer retention would require unsupported heap allocation"
			}
			return nil, globalErr(sources, g, msg)
		}
	}

	live, inQ, vis := make(map[*types.Package]map[*types.Var]bool, len(usedByPkg)), map[*types.Package]bool{}, map[*types.Package]bool{}
	var q []*types.Package
	for p, vs := range usedByPkg {
		live[p] = maps.Clone(vs)
	}
	for p := range needed {
		q, inQ[p] = append(q, p), true
	}
	for len(q) > 0 {
		p := q[len(q)-1]
		q, vis[p] = q[:len(q)-1], true
		delete(inQ, p)
		src := sources[p]
		if src == nil {
			continue
		}
		var lv map[*types.Var]bool
		if p != root.Types {
			if lv = live[p]; lv == nil {
				lv = map[*types.Var]bool{}
			}
		}
		for dp, vs := range pkgInitDeps(src, lv) {
			added := !needed[dp]
			needed[dp] = true
			if dp != root.Types {
				if live[dp] == nil {
					live[dp] = map[*types.Var]bool{}
				}
				for v := range vs {
					if !live[dp][v] {
						live[dp][v], added = true, true
					}
				}
			}
			if (added || !vis[dp]) && !inQ[dp] {
				q, inQ[dp] = append(q, dp), true
			}
		}
	}

	ordered := orderInitPkgs(root.Types, needed, sources, live)
	shared := &initShared{sources: sources, vals: map[*types.Var]sval{}, consts: map[*types.Var]constant.Value{}}
	plans := make(map[*types.Package]*pkgInitPlan, len(ordered))
	for _, p := range ordered {
		if src := sources[p]; src != nil {
			var flt map[*types.Var]bool
			if p != root.Types {
				if flt = live[p]; flt == nil {
					flt = map[*types.Var]bool{}
				}
			}
			plans[p] = planPackageInits(src, shared, flt)
		}
	}
	foldedCBs := map[*mir.Func]bool{}
	for og, cb := range syncOnceTgts {
		if og != nil && og.Object != nil && cb != nil && len(cb.Blocks) > 0 && cb.Source != nil && cb.Source.TypesSizes != nil {
			if plan := plans[og.Object.Pkg()]; plan != nil {
				if _, _, err := runEvalMIROnPlan(plan, &mir.Module{Entry: cb, Functions: fns, Globals: mod.Globals}, cb.Source.TypesSizes); err == nil {
					layout.FoldedSyncOnceIR[og], foldedCBs[cb] = true, true
					layout.SetAddress(og, mir.GlobalAddress{})
				}
			}
		}
	}
	for _, p := range ordered {
		if plan := plans[p]; plan != nil {
			for ov := range plan.foldedSyncOnce {
				if g := layout.GlobalForObject(ov); g != nil {
					layout.FoldedSyncOnceIR[g] = true
					layout.SetAddress(g, mir.GlobalAddress{})
				}
			}
		}
	}
	for g := range layout.UsedIR {
		if g != nil && g.Object != nil && IsSyncOnceType(g.Object.Type()) && !layout.FoldedSyncOnceIR[g] {
			return nil, globalErr(sources, g, fmt.Sprintf("ordinary package variable %s has unsupported global storage type %s", g.Name, g.Object.Type()))
		}
	}
	if len(foldedCBs) > 0 {
		modified = computeMod(slices.DeleteFunc(slices.Clone(fns), func(fn *mir.Func) bool { return foldedCBs[fn] }))
	}
	for _, p := range ordered {
		plan := plans[p]
		if plan == nil {
			continue
		}
		for v := range usedByPkg[p] {
			if r := plan.unsupported[v]; r != "" {
				return nil, globalErr(sources, layout.GlobalForObject(v), fmt.Sprintf("package variable %s initializer is not reproducible: %s", v.Name(), r))
			}
		}
		if plan.unsupportedInit != "" {
			msg := fmt.Sprintf("package init function for %s cannot be reproduced before attachment: %s", p.Path(), plan.unsupportedInit)
			if s := sources[p]; s != nil && plan.unsupportedPos.IsValid() {
				return nil, directiveSourceError(s.Fset, plan.unsupportedPos, msg)
			}
			return nil, globalErr(sources, FirstUsedAnyGlobalIR(layout.UsedIR, ruraqPkg, hooks), msg)
		}
	}

	type initItem struct {
		g                                   *mir.Global
		o                                   *types.Var
		val                                 sval
		ep                                  *EmbedVarPlan
		embedMut, explicit, zSz, isOrdSlice bool
		size, al                            int
	}
	var items []initItem
	for _, p := range ordered {
		src := sources[p]
		if !needed[p] || src == nil || src.Types == nil || src.TypesInfo == nil || src.TypesSizes == nil {
			continue
		}
		plan := plans[p]
		embeds, err := getEmbeds(p)
		if err != nil {
			return nil, err
		}
		for _, nm := range src.Types.Scope().Names() {
			o, ok := src.Types.Scope().Lookup(nm).(*types.Var)
			if !ok || o.IsField() {
				continue
			}
			g := layout.GlobalForObject(o)
			if IsZeroSizedStructType(o.Type()) || layout.FoldedSyncOnceIR[g] {
				continue
			}
			if ep, ok := embeds[o]; ok {
				if layout.IsUsed(g) {
					cp := ep
					items = append(items, initItem{g: g, o: o, ep: &cp, embedMut: ep.Kind == EmbedBytes && (modified[g] || roGlobalMod(nonOnce, g, mir.OpUnOp, token.MUL, roModSlice)), explicit: true})
				}
				continue
			}
			sv, hasVal := plan.vals[o]
			if hasVal && sv.kind == svErrSentinel && !modified[g] {
				if layout.IsUsed(g) {
					items = append(items, initItem{g: g, o: o, val: sv, explicit: true})
				}
				continue
			}
			isROMap := IsReadOnlyStringMapGlobalType(o.Type()) && !modified[g] && !RodataStringMapModifiedIR(nonOnce, g)
			if (hooks.IsMapDescriptor != nil && hooks.IsMapDescriptor(g, ruraqPkg)) || (!isROMap && hooks.IsMapDescriptorObject != nil && hooks.IsMapDescriptorObject(o, src, ruraqPkg)) ||
				mir.IsChannelType(o.Type()) || mir.IsErrorType(o.Type()) || mir.IsNetipType(o.Type()) {
				continue
			}
			if _, sent := SentinelErrorCodeObject(o, ruraqPkg); sent && !modified[g] {
				continue
			}
			if !mir.IsMemoryType(o.Type()) {
				if !layout.IsUsed(g) || modified[g] {
					continue
				}
				if elem, isUH := IsUniqueHandleType(o.Type()); isUH {
					if !hasVal || sv.kind != svUnique {
						sv = sval{kind: svUnique, typ: o.Type(), elemType: elem, isNil: true}
					}
					items = append(items, initItem{g: g, o: o, val: sv, explicit: true})
					continue
				}
				if !hasVal {
					if !isSupported(g, o, nil, false) {
						continue
					}
					return nil, globalErr(sources, g, fmt.Sprintf("package variable %s initializer is not reproducible: %s", nm, plan.unsupported[o]))
				}
				if sv.kind == svSlice && sv.elems == nil {
					sl, _ := underOf[*types.Slice](o.Type())
					st, al := src.TypesSizes.Sizeof(sl.Elem()), int(src.TypesSizes.Alignof(sl.Elem()))
					if sv.sliceLen <= 0 || st <= 0 || al <= 0 || al > 8 {
						return nil, globalErr(sources, g, fmt.Sprintf("global %s unsupported slice", nm))
					}
					items = append(items, initItem{g: g, o: o, val: sv, explicit: true, size: len(sv.bytes), al: al, isOrdSlice: true})
					continue
				}
				if (sv.kind == svSlice && len(sv.elems) == 0) || (sv.kind == svStrMap && (sv.strMap == nil || len(sv.strMap.Entries) == 0)) {
					return nil, globalErr(sources, g, fmt.Sprintf("package variable %s initializer is empty", nm))
				}
				items = append(items, initItem{g: g, o: o, val: sv, explicit: true})
				continue
			}
			sz, al := src.TypesSizes.Sizeof(o.Type()), int(src.TypesSizes.Alignof(o.Type()))
			zSz := sz == 0 && mir.IsMemoryType(o.Type())
			if sz < 0 || sz > int64(^uint(0)>>1) || al <= 0 || al > 8 || (sz == 0 && !zSz) {
				if layout.IsUsed(g) {
					return nil, globalErr(sources, g, fmt.Sprintf("global %s unsupported size %d or align %d", nm, sz, al))
				}
				continue
			}
			var raw []byte
			if hasVal && sv.kind == svMem {
				raw = slices.Clone(sv.bytes)
			} else if r := plan.unsupported[o]; r != "" {
				if layout.IsUsed(g) {
					return nil, globalErr(sources, g, fmt.Sprintf("package variable %s initializer is not reproducible: %s", nm, r))
				}
				continue
			} else {
				raw, hasVal = make([]byte, int(sz)), false
			}
			items = append(items, initItem{g: g, o: o, val: sval{kind: svMem, typ: o.Type(), bytes: raw}, explicit: hasVal, zSz: zSz, size: int(sz), al: al})
		}
	}
	for g := range layout.UsedIR {
		if g != nil && g.Object != nil && mir.IsScalar(g.Object.Type()) && !modified[g] && layout.Locations[g].Section == "" {
			if s := sources[g.Object.Pkg()]; s == nil || s.TypesInfo == nil || s.TypesSizes == nil {
				if sz, al := root.TypesSizes.Sizeof(g.Object.Type()), int(root.TypesSizes.Alignof(g.Object.Type())); sz > 0 && al > 0 && al <= 8 {
					items = append(items, initItem{g: g, o: g.Object, val: sval{kind: svMem, typ: g.Object.Type(), bytes: make([]byte, int(sz))}, explicit: true, size: int(sz), al: al})
				}
			}
		}
	}
	sort.Slice(items, func(i, j int) bool {
		ls, rs := sources[items[i].o.Pkg()], sources[items[j].o.Pkg()]
		if ls == nil || ls.Fset == nil || rs == nil || rs.Fset == nil {
			return items[i].o.Pkg().Path() < items[j].o.Pkg().Path() || (items[i].o.Pkg().Path() == items[j].o.Pkg().Path() && items[i].o.Name() < items[j].o.Name())
		}
		lp, rp := ls.Fset.Position(items[i].o.Pos()), rs.Fset.Position(items[j].o.Pos())
		return lp.Filename < rp.Filename || (lp.Filename == rp.Filename && (lp.Offset < rp.Offset || (lp.Offset == rp.Offset && items[i].o.Name() < items[j].o.Name())))
	})

	img, ptrOffs, uhDedup, uhZeroOff, rootPath := mir.NewImage(), map[*sval]int64{}, map[string]int64{}, int64(-1), root.Types.Path()
	emit := func(g *mir.Global, sym mir.FrozenSym) {
		img.AddFrozen(g, sym)
		layout.SetAddress(g, mir.GlobalAddress{Section: sym.Section, Offset: sym.Offset, Size: sym.Size, Alignment: int(sym.Align)})
	}
	for _, it := range items {
		sizes := root.TypesSizes
		if s := sources[it.o.Pkg()]; s != nil && s.TypesSizes != nil {
			sizes = s.TypesSizes
		}
		if it.ep != nil {
			switch it.ep.Kind {
			case EmbedString:
				se := internRodataStr(img, string(it.ep.Entries[0].Data))
				ensureRodata(img)
				layout.RodataStringsIR[it.g] = se
				emit(it.g, mir.FrozenSym{Section: ".rodata", Offset: se.Offset, Size: se.Length, Align: 1, ElemCount: se.Length})
			case EmbedBytes:
				raw, sec, off := slices.Clone(it.ep.Entries[0].Data), ".rodata", int64(0)
				if !it.embedMut {
					if len(raw) > 0 {
						off = img.InternRodata(raw, 1)
					} else {
						ensureRodata(img)
					}
					layout.RodataSlicesIR[it.g] = mir.RodataSliceInfo{ElemType: types.Typ[types.Byte], Length: int64(len(raw)), Stride: 1, Align: 1, Offset: off, Raw: raw}
				} else {
					sec = ".data"
					b := raw
					if len(b) == 0 {
						b = []byte{0}
					}
					off = img.AllocData(b, 1)
					layout.DataSlicesIR[it.g] = mir.RodataSliceInfo{ElemType: types.Typ[types.Byte], Length: int64(len(raw)), Stride: 1, Align: 1, Offset: off, Raw: raw}
				}
				emit(it.g, mir.FrozenSym{Section: sec, Offset: off, Size: int64(len(raw)), Align: 1, ElemCount: int64(len(raw))})
			case EmbedFS:
				fi, rels := freezeEmbedFS(it.ep.Entries, img)
				ensureRodata(img)
				layout.RodataEmbedFSIR[it.g] = fi
				emit(it.g, mir.FrozenSym{Section: ".rodata", Offset: fi.FilesSliceOffset, Size: 24, Align: 8, ElemCount: fi.Count, Relocs: rels})
			}
			continue
		}
		if it.val.kind != svMem && !it.isOrdSlice {
			switch it.val.kind {
			case svErrSentinel:
				se := internRodataStr(img, it.val.key)
				buf := make([]byte, 16)
				binary.LittleEndian.PutUint64(buf[0:], uint64(se.Offset))
				binary.LittleEndian.PutUint64(buf[8:], uint64(se.Length))
				off := img.AllocRodata(buf, 8)
				layout.RodataErrorSentinelsIR[it.g] = mir.RodataErrorSentinelInfo{Message: it.val.key, StrOffset: se.Offset, StrLen: se.Length, ObjOffset: off}
				emit(it.g, mir.FrozenSym{Section: ".rodata", Offset: off, Size: 16, Align: 8, Relocs: []mir.FrozenReloc{{AtOffset: 0, TargetSec: ".rodata", TargetOffset: se.Offset}}})
			case svFunc:
				layout.HydratedFuncGlobalsIR[it.g] = it.val.funcExpr
				layout.SetAddress(it.g, mir.GlobalAddress{})
			case svGodebug:
				layout.SetAddress(it.g, mir.GlobalAddress{})
			case svOnceFunc:
				layout.FoldedOnceFuncsIR[it.g] = true
				layout.SetAddress(it.g, mir.GlobalAddress{})
			case svPtr:
				if it.val.slot != nil && it.val.slot.kind == svStruct {
					info, rels := serializeStructPtr(*it.val.slot, sizes, img)
					ensureRodata(img)
					layout.RodataStructPtrsIR[it.g] = info
					emit(it.g, mir.FrozenSym{Section: ".rodata", Relocs: rels})
					continue
				}
				al, raw, off := max(1, it.val.align), it.val.bytes, int64(0)
				if len(raw) > 0 {
					off = img.InternRodata(raw, al)
				} else {
					ensureRodata(img)
				}
				layout.RodataMemPtrsIR[it.g] = mir.RodataMemFieldInfo{Type: it.val.elemType, Offset: off, Size: int64(len(raw)), Raw: raw}
				emit(it.g, mir.FrozenSym{Section: ".rodata", Offset: off, Size: int64(len(raw)), Align: int64(al)})
			case svOnceVal:
				res, usesRO := make([]mir.FoldedOnceValueResult, len(it.val.elems)), false
				var rels []mir.FrozenReloc
				var tbl []mir.StaticKV
				for i, e := range it.val.elems {
					switch {
					case e.kind == svNil:
						res[i] = mir.FoldedOnceValueResult{Kind: mir.FoldedOnceValueNil, Type: e.typ, IsNil: true}
					case e.kind == svScalar && mir.IsStringType(e.typ):
						usesRO, res[i] = true, mir.FoldedOnceValueResult{Kind: mir.FoldedOnceValueString, Type: e.typ, String: internRodataStr(img, string(e.bytes)), Align: 1}
					case e.kind == svScalar:
						var bits uint64
						for bi, bv := range e.bytes {
							bits |= uint64(bv) << (8 * bi)
						}
						res[i] = mir.FoldedOnceValueResult{Kind: mir.FoldedOnceValueScalar, Type: e.typ, Scalar: e.cval, ScalarBits: bits, Align: max(1, e.align)}
					case e.kind == svMem:
						al, off := max(1, e.align), int64(0)
						if len(e.bytes) > 0 {
							off, usesRO = img.InternRodata(e.bytes, al), true
						}
						res[i] = mir.FoldedOnceValueResult{Kind: mir.FoldedOnceValueMem, Type: e.typ, Align: al, Mem: mir.RodataMemFieldInfo{Type: e.typ, Offset: off, Size: int64(len(e.bytes)), Raw: slices.Clone(e.bytes)}}
					case e.kind == svPtr:
						al, off := max(1, e.align), int64(0)
						if !e.isNil {
							off, usesRO = img.InternRodata(e.bytes, al), true
							rels = append(rels, mir.FrozenReloc{AtOffset: int64(i * 8), TargetSec: ".rodata", TargetOffset: off})
						}
						res[i] = mir.FoldedOnceValueResult{Kind: mir.FoldedOnceValuePtr, Type: e.typ, IsNil: e.isNil, Align: al, Mem: mir.RodataMemFieldInfo{Type: e.elemType, Offset: off, Size: int64(len(e.bytes)), Raw: slices.Clone(e.bytes)}}
					case e.kind == svSlice && e.elems != nil:
						var es []mir.RodataStringEntry
						if !e.isNil {
							es, usesRO = make([]mir.RodataStringEntry, len(e.elems)), true
							for j, x := range e.elems {
								es[j] = internRodataStr(img, constant.StringVal(x.cval))
							}
						}
						res[i] = mir.FoldedOnceValueResult{Kind: mir.FoldedOnceValueStringSlice, Type: e.typ, IsNil: e.isNil, StringSlice: mir.RodataStringSliceInfo{ElemType: types.Typ[types.String], Elems: es}}
					case e.kind == svSlice:
						al, off := max(1, e.align), int64(0)
						if !e.isNil {
							if len(e.bytes) > 0 {
								off = img.InternRodata(e.bytes, al)
							}
							usesRO, rels = true, append(rels, mir.FrozenReloc{AtOffset: int64(i * 24), TargetSec: ".rodata", TargetOffset: off})
						}
						res[i] = mir.FoldedOnceValueResult{Kind: mir.FoldedOnceValueSlice, Type: e.typ, IsNil: e.isNil, Align: al, Slice: mir.RodataSliceInfo{ElemType: e.elemType, Length: e.sliceLen, Stride: e.stride, Align: al, Offset: off, Raw: slices.Clone(e.bytes)}}
					case e.kind == svStrMap:
						var sm mir.RodataStringMapInfo
						if !e.isNil && e.strMap != nil {
							sm = mir.RodataStringMapInfo{ValType: e.strMap.ValType, Entries: slices.Clone(e.strMap.Entries)}
							tbl, usesRO = staticTableFromStringMap(&sm, img), usesRO || mir.IsStringType(sm.ValType)
						}
						res[i] = mir.FoldedOnceValueResult{Kind: mir.FoldedOnceValueStringMap, Type: e.typ, IsNil: e.isNil || e.strMap == nil, StringMap: sm}
					}
				}
				layout.FoldedOnceValuesIR[it.g] = mir.FoldedOnceValueInfo{Results: res}
				sec := ""
				if usesRO {
					ensureRodata(img)
					sec = ".rodata"
				}
				emit(it.g, mir.FrozenSym{Section: sec, Relocs: rels, StaticTable: tbl})
			case svStrMap:
				sm := mir.RodataStringMapInfo{ValType: it.val.strMap.ValType, Entries: slices.Clone(it.val.strMap.Entries)}
				kvs := staticTableFromStringMap(&sm, img)
				if mir.IsStringType(sm.ValType) {
					ensureRodata(img)
				}
				layout.RodataStringMapsIR[it.g] = sm
				img.AddFrozen(it.g, mir.FrozenSym{Section: ".rodata", ElemCount: int64(len(kvs)), StaticTable: kvs})
				layout.SetAddress(it.g, mir.GlobalAddress{})
			case svSlice:
				var rels []mir.FrozenReloc
				if mir.IsStringType(it.val.elemType) {
					es := make([]mir.RodataStringEntry, len(it.val.elems))
					for i, x := range it.val.elems {
						es[i] = internRodataStr(img, constant.StringVal(x.cval))
						if es[i].Length > 0 {
							rels = append(rels, mir.FrozenReloc{AtOffset: int64(i * 16), TargetSec: ".rodata", TargetOffset: es[i].Offset})
						}
					}
					layout.RodataStringSlicesIR[it.g] = mir.RodataStringSliceInfo{ElemType: types.Typ[types.String], Elems: es}
				} else {
					es := make([]mir.RodataStructPtrInfo, len(it.val.elems))
					for i, x := range it.val.elems {
						var r []mir.FrozenReloc
						es[i], r = serializeStructPtr(*x.slot, sizes, img)
						rels = append(rels, r...)
					}
					layout.RodataStructPtrSlicesIR[it.g] = mir.RodataStructPtrSliceInfo{ElemType: it.val.elemType, Elems: es}
				}
				ensureRodata(img)
				emit(it.g, mir.FrozenSym{Section: ".rodata", ElemCount: int64(len(it.val.elems)), Relocs: rels})
			case svStruct:
				info, rels := serializeStructVal(it.val, sizes, img, ptrOffs)
				ensureRodata(img)
				layout.RodataStructValsIR[it.g] = info
				emit(it.g, mir.FrozenSym{Section: ".rodata", Relocs: rels})
			case svUnique:
				if it.val.isNil {
					layout.RodataUniqueHandlesIR[it.g] = mir.RodataUniqueHandleInfo{ElemType: it.val.elemType, IsNil: true}
					layout.SetAddress(it.g, mir.GlobalAddress{})
					continue
				}
				var off int64
				if it.val.zeroSz {
					if uhZeroOff < 0 {
						uhZeroOff = img.AllocRodata(make([]byte, 8), 8)
					}
					off = uhZeroOff
				} else if prev, ok := uhDedup[it.val.key]; ok {
					off = prev
				} else {
					b := it.val.bytes
					if len(b) == 0 {
						b = []byte{0}
					}
					off = img.AllocRodata(b, max(1, it.val.align))
					uhDedup[it.val.key] = off
				}
				var svInfo *mir.RodataStructValInfo
				var rels []mir.FrozenReloc
				if it.val.slot != nil && it.val.slot.kind == svStruct {
					v, r := serializeStructVal(*it.val.slot, sizes, img, ptrOffs)
					svInfo, rels = &v, r
				}
				layout.RodataUniqueHandlesIR[it.g] = mir.RodataUniqueHandleInfo{ElemType: it.val.elemType, Offset: off, Size: int64(len(it.val.bytes)), CanonicalKey: it.val.key, StructVal: svInfo}
				emit(it.g, mir.FrozenSym{Section: ".rodata", Offset: off, Size: int64(len(it.val.bytes)), Align: int64(max(1, it.val.align)), Relocs: rels})
			}
			continue
		}
		sec := ".bss"
		if slices.ContainsFunc(it.val.bytes, func(x byte) bool { return x != 0 }) {
			sec = ".data"
		}
		if it.explicit && !modified[it.g] {
			sec = ".rodata"
		}
		raw := it.val.bytes
		if it.zSz {
			raw = []byte{0}
		}
		var off int64
		switch sec {
		case ".rodata":
			off = img.AllocRodata(raw, it.al)
		case ".data":
			off = img.AllocData(raw, it.al)
		default:
			off = img.AllocBSS(int64(len(raw)), it.al)
		}
		btfTyp, err := obj.BTFTypeForGo(it.o.Type(), ruraqPkg, sizes)
		if err != nil {
			return nil, globalErr(sources, it.g, err.Error())
		}
		img.AddVariable(sec, obj.DataVariable{
			Name: GlobalDataSymbolName(it.o, rootPath), Offset: uint32(off), Size: uint32(it.size),
			TypeName: types.TypeString(it.o.Type(), func(p *types.Package) string { return p.Path() }), Type: btfTyp,
		})
		sym := mir.FrozenSym{Section: sec, Offset: off, Size: int64(it.size), Align: int64(it.al), LoadTimeVar: sec == ".rodata" && !it.isOrdSlice && isLoadTimeVar(it.o, rootPath)}
		if it.isOrdSlice {
			sym.ElemCount = it.val.sliceLen
			layout.RodataSlicesIR[it.g] = mir.RodataSliceInfo{ElemType: it.val.elemType, Length: it.val.sliceLen, Stride: it.val.stride, Align: it.al, Offset: off, Raw: it.val.bytes}
		}
		emit(it.g, sym)
	}
	layout.Image = img
	layout.Sections = img.Sections()
	return layout, nil
}

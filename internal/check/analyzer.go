// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"cmp"
	"errors"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/cilium/ebpf"
	"golang.org/x/tools/go/analysis"

	"ruraq.dev/internal/mir"
)

// AnalyzerHooks supplies frontend/loader callbacks for RunAnalyzer.
type AnalyzerHooks struct {
	SourcePackagePath       string
	SourcePackages          func(pass *analysis.Pass) map[*types.Package]*SourcePackage
	BuildModuleIR           func(pass *analysis.Pass, entry *types.Func, sources map[*types.Package]*SourcePackage, packagePath string) (*ModuleIR, error)
	ParsePackageDirectives  func(pkg *SourcePackage, packagePath string) (map[*types.Func]Contract, error)
	EntryContext            func(fn *types.Func, packagePath string) string
	InferProgramForFunction func(context, section string, fn *types.Func, packagePath string) (Contract, error)
	ValidateEntrySignature  func(fn *types.Func, contract *Contract, context, packagePath string) error
}

type aFix = analysis.SuggestedFix

const (
	errPkgLevel    = "ruraq: BPF resources must be allocated at package-level"
	hostLayoutHint = "; add `_ structs.HostLayout` to enforce C-ABI layout"
)

func un(t types.Type) types.Type { return types.Unalias(t) }

func aErr(f string, a ...any) error { return FormatError(f, a...) }

func defOf(fn *FunctionIR, id ValueID) *InstructionIR {
	if v := fn.Value(id); v != nil {
		return v.Def
	}
	return nil
}

// RunAnalyzer executes the ruraq static analyzer pass using hooks.
func RunAnalyzer(pass *analysis.Pass, hooks AnalyzerHooks) (any, error) {
	path := cmp.Or(hooks.SourcePackagePath, "ruraq.dev")
	if pass.Pkg != nil && pass.Pkg.Path() == path+"/internal/testdata" || !pkgHasRuraq(pass, path) {
		return nil, nil
	}
	srcs := hooks.SourcePackages(pass)
	src := srcs[pass.Pkg]
	if src == nil || src.Types == nil {
		return nil, aErr("ruraq: analyzer source package is unavailable")
	}
	seen := map[token.Pos]bool{}
	report := func(pos token.Pos, err error) {
		if err == nil {
			return
		}
		msg := err.Error()
		var d *diagnosticError
		if errors.As(err, &d) {
			pos, msg = cmp.Or(d.Pos, pos), d.Message
		}
		if pos.IsValid() && !seen[pos] {
			seen[pos] = true
			pass.Report(analysis.Diagnostic{Pos: pos, Message: msg, SuggestedFixes: analyzerFixes(pass, pos, msg)})
		}
	}
	var dir map[*types.Func]Contract
	if hooks.ParsePackageDirectives != nil {
		var err error
		dir, err = hooks.ParsePackageDirectives(src, path)
		report(token.NoPos, err)
	}
	report(token.NoPos, validateKernelProjectionDeclarations(pass.Pkg, pass.Fset, path))
	exports := validateExternalABILayouts(pass, src, path, report)

	var roots []*types.Func
	for _, nm := range pass.Pkg.Scope().Names() {
		if fn, ok := pass.Pkg.Scope().Lookup(nm).(*types.Func); ok && fn.Exported() {
			if sig, ok := fn.Type().(*types.Signature); ok && sig.Recv() == nil && sig.Params().Len() > 0 {
				if _, ok := dir[fn]; ok || hooks.EntryContext(fn, path) != "" {
					roots = append(roots, fn)
				}
			}
		}
	}
	isExp := len(roots) == 0
	if isExp {
		roots = exports
	}
	if len(roots) == 0 || hooks.BuildModuleIR == nil {
		return nil, nil
	}
	mod, err := hooks.BuildModuleIR(pass, roots[0], srcs, path)
	if err != nil {
		for _, r := range roots {
			report(r.Pos(), err)
		}
		return nil, nil
	}
	fns := make(map[*types.Func]*FunctionIR, len(mod.Functions))
	for _, fn := range mod.Functions {
		if fn.Object != nil {
			fns[fn.Object] = fn
		}
	}
	for _, o := range roots {
		entry := fns[o]
		if entry == nil {
			if !isExp {
				report(o.Pos(), aErr("ruraq: analyzer entry %s is missing from ModuleIR", o.Name()))
			}
			continue
		}
		var c programContract
		if !isExp {
			ctx := hooks.EntryContext(o, path)
			var ok bool
			if c, ok = dir[o]; !ok {
				if c, err = hooks.InferProgramForFunction(ctx, "", o, path); err != nil {
					report(o.Pos(), err)
					continue
				}
			}
			if !c.HasEntryABI && !(ok && (c.ABI == externalABITrampoline || c.TargetKind == targetFreplace || c.Kind == ebpf.StructOps)) {
				if err := hooks.ValidateEntrySignature(o, &c, ctx, path); err != nil {
					report(o.Pos(), err)
					continue
				}
			}
		}
		analyzeEntryIR(mod, entry, c, path, srcs, pass.Fset, report)
	}
	return nil, nil
}

func docHasDir(g *ast.CommentGroup, tool, name, opt string) bool {
	if g == nil {
		return false
	}
	for _, c := range g.List {
		d, ok := ast.ParseDirective(c.Slash, c.Text)
		if !ok || d.Tool != tool || (name != "" && d.Name != name) {
			continue
		}
		if opt == "" {
			return true
		}
		if args, err := d.ParseArgs(); err == nil {
			for _, a := range args {
				for p := range strings.SplitSeq(a.Arg, ",") {
					if strings.TrimSpace(p) == opt {
						return true
					}
				}
			}
		}
	}
	return false
}

func pkgHasRuraq(pass *analysis.Pass, path string) bool {
	if pass == nil || pass.Pkg == nil {
		return false
	}
	if slices.ContainsFunc(pass.Pkg.Imports(), func(p *types.Package) bool { return p.Path() == path }) {
		return true
	}
	for _, nm := range pass.Pkg.Scope().Names() {
		if fn, ok := pass.Pkg.Scope().Lookup(nm).(*types.Func); ok && fn.Exported() {
			if sig, ok := fn.Type().(*types.Signature); ok && sig.Params().Len() > 0 {
				if p, ok := un(sig.Params().At(0).Type()).(*types.Pointer); ok {
					if n, ok := un(p.Elem()).(*types.Named); ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == path {
						return true
					}
				}
			}
		}
	}
	return slices.ContainsFunc(pass.Files, func(f *ast.File) bool {
		return slices.ContainsFunc(f.Comments, func(g *ast.CommentGroup) bool { return docHasDir(g, "ruraq", "", "") })
	})
}

func analyzeEntryIR(mod *ModuleIR, entry *FunctionIR, c programContract, path string, srcs sourcePackageMap, fset *token.FileSet, report func(token.Pos, error)) {
	fns := reachableAnalyzerFunctionsIR(mod, entry)
	view, inV := *mod, make(map[*FunctionIR]bool, len(fns))
	view.Entry, view.Functions, view.CallEdges = entry, fns, nil
	for _, fn := range fns {
		inV[fn] = true
	}
	for _, e := range mod.CallEdges {
		if e != nil && inV[e.Caller] && (e.Callee == nil || inV[e.Callee]) {
			view.CallEdges = append(view.CallEdges, e)
		}
	}
	res := map[string]mapResource{}
	for _, g := range view.Globals {
		if isMapDescriptorIR(g, path) {
			if r, err := describeMap(g, srcs, path); err != nil {
				report(g.Pos, err)
			} else {
				res[r.Name] = r
			}
		}
	}
	report(entry.Pos, validateAnalyzerResourcePlanIR(&view, srcs, path))

	var entryKernels map[*ValueIR]kernelPointerProof
	if c.HasCurrentTaskParam && c.CurrentTaskParam >= 0 && c.CurrentTaskParam < len(entry.Params) {
		if param := entry.Value(entry.Params[c.CurrentTaskParam]); param != nil && param.Kind == ValParam {
			entryKernels = map[*ValueIR]kernelPointerProof{
				param: {Projection: &taskProjection, Trusted: true, NonNil: true},
			}
		}
	}
	flows := make(map[*FunctionIR]*functionAnalysis, len(fns))
	for _, fn := range fns {
		report(fn.Pos, validateKernelProjectionSignature(fn.Signature, path))
		if fn.Source == nil {
			report(fn.Pos, aErr("source type information for %s is unavailable", fn.RelName))
			continue
		}
		if info := fn.Source.TypesInfo; fn.Object != nil && info != nil {
			if fd, ok := findNode(func(d *ast.FuncDecl) bool { return d.Body != nil && info.Defs[d.Name] == fn.Object }, fn.Source.Syntax...); ok {
				ast.Inspect(fd.Body, func(n ast.Node) bool {
					if cl, ok := n.(*ast.CallExpr); ok {
						if id, ok := cl.Fun.(*ast.Ident); ok {
							if b, ok := info.Uses[id].(*types.Builtin); ok && b.Name() == "make" && nativeResourceType(info.TypeOf(cl), path) {
								report(cl.Pos(), aErr(errPkgLevel))
							}
						}
					}
					return true
				})
			}
		}
		var initKernels map[*ValueIR]kernelPointerProof
		if fn == entry {
			initKernels = entryKernels
		}
		if flow, err := newFunctionAnalysisIR(fn, path, fn.Source.TypesSizes, fn.Source.TypesInfo, nil, nil, initKernels, view.InterfaceParamIR, nil); err != nil {
			report(fn.Pos, err)
		} else {
			flow.FunctionParameterIR, flows[fn] = view.FunctionParameterIR, flow
		}
	}
	if len(entryKernels) != 0 {
		derivedKernels := deriveKernelParameterProofsIR(&view, flows)
		for _, fn := range fns {
			if fn == entry || len(derivedKernels[fn]) == 0 {
				continue
			}
			if flow, err := newFunctionAnalysisIR(fn, path, fn.Source.TypesSizes, fn.Source.TypesInfo, nil, nil, derivedKernels[fn], view.InterfaceParamIR, nil); err == nil {
				flow.FunctionParameterIR, flows[fn] = view.FunctionParameterIR, flow
			}
		}
	}
	if _, err := specializePacketParametersIR(fns, flows, path); err != nil {
		report(entry.Pos, err)
	}
	for _, fn := range fns {
		flow := flows[fn]
		report(fn.Pos, validateAnalyzerMutexFlowIR(fn, flow, res, path, fset, c))
		if flow == nil {
			continue
		}
		report(fn.Pos, planPacketsIR(flow, fn, c, fn == entry, fset))
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				analyzeInstIR(fn, inst, flow, c, fn == entry, path, report)
			}
		}
	}
	if _, err := planArenaOwnership(&view, res, path, true); err != nil {
		report(entry.Pos, err)
	}
	if _, err := planDynamicObjectOwnership(&view, res, path, true); err != nil {
		report(entry.Pos, err)
	}
}

func analyzeInstIR(fn *FunctionIR, inst *InstructionIR, flow *functionAnalysis, c programContract, isEntry bool, path string, report func(token.Pos, error)) {
	errf := func(f string, a ...any) { report(inst.Position, aErr(f, a...)) }
	isCh := func(id ValueID) bool {
		if v := fn.Value(id); v != nil {
			_, ok := un(v.Type).(*types.Chan)
			return ok
		}
		return false
	}
	switch inst.Operation {
	case IROpMakeMap, IROpMakeSlice, IROpMakeChan:
		if inst.Type != nil && nativeResourceType(inst.Type, path) {
			errf(errPkgLevel)
		}
	case IROpStore:
		if d := defOf(fn, firstIRArg(inst)); d != nil && d.Operation == IROpFieldAddr {
			if b := fn.Value(firstIRArg(d)); b != nil && isKernelTypeProjectionType(b.Type, path) {
				errf("KernelType projection fields are read-only")
			}
		}
	case IROpReturn:
		if isEntry && c.ReturnsErrno && len(inst.Args) == 1 {
			id := inst.Args[0]
			for d := defOf(fn, id); d != nil && (d.Operation == IROpConvert || d.Operation == IROpChangeType) && len(d.Args) == 1; d = defOf(fn, id) {
				id = d.Args[0]
			}
			if !semanticErrnoResultIR(fn, id, map[ValueID]bool{}) {
				errf("entry error must be nil or syscall.Errno")
			}
		}
	case IROpSend:
		if isCh(firstIRArg(inst)) {
			errf("blocking channel send requires select with default")
		}
	case IROpUnOp:
		if inst.Token == token.ARROW && isCh(firstIRArg(inst)) {
			errf("blocking channel receive requires select with default")
		}
	case IROpSelect:
		if inst.Select != nil && inst.Select.Blocking && slices.ContainsFunc(inst.Select.States, func(s SelectStateIR) bool { return isCh(s.Chan) }) {
			errf("blocking select requires default")
		}
	case IROpCall:
		call := inst.Call
		if call == nil {
			return
		}
		callee := objectCalleeForCall(nil, fn, inst)
		pkg, nm := callee.PkgPath, callee.Name
		if pkg == path && nm == "FieldExists" {
			report(inst.Position, validateFieldExistsCallIR(inst, path))
			return
		}
		if pkg == path && nm == "TypeMatches" {
			report(inst.Position, validateTypeMatchesCallIR(inst, path))
			return
		}
		if m := attachSpecificMethodViolationIR(callee, c, path); m != "" {
			errf("%s", m)
		}
		switch {
		case pkg == "os" && call.StaticResolution.Contract != exactContractTaskIdentity, pkg == "fmt", pkg == "log", pkg == "net/http", pkg == "crypto/tls":
			errf("%s.%s requires userspace", pkg, nm)
		case pkg == "log/slog" && nm == "SetDefault":
			errf("log/slog.SetDefault mutates process-wide runtime state; use a local logger from slog.New")
		case pkg == "time" && nm != "AfterFunc":
			if _, ok := resolveTimeStdlibOperationIR(call.StaticExt); !ok {
				errf("time.%s requires Go runtime semantics because eBPF has no wall-clock calendar semantics", nm)
			}
		case call.StaticResolution.Contract == exactContractNetip && strings.HasPrefix(nm, "MustParse"):
			_, err := parseNetipConstantIR(inst)
			report(inst.Position, err)
		}
		if pkg == "log/slog" {
			if op, ok := resolveSlogOperationIR(call.StaticExt); ok {
				if _, err := planSlogCallIR(inst, op, flow); err != nil {
					if r, ok := strings.CutPrefix(err.Error(), `log/slog attribute "`); ok {
						if raw, ok := strings.CutSuffix(r, `" has unsupported type []byte`); ok {
							if k, uerr := strconv.Unquote(`"` + raw + `"`); uerr == nil && slices.ContainsFunc(inst.Block.Instructions, func(in *InstructionIR) bool {
								if in.Operation != IROpMakeInterface {
									return false
								}
								v := fn.Value(firstIRArg(in))
								if v == nil || !isStringType(v.Type) || v.Def == nil || v.Def.Operation != IROpConvert {
									return false
								}
								s := fn.Value(firstIRArg(v.Def))
								return s != nil && isByteSliceType(s.Type)
							}) {
								err = aErr("log/slog string attribute %q has no fixed bound of at most 2048 bytes", k)
							}
						}
					}
					report(inst.Position, err)
				}
			}
		}
		if call.Builtin == "print" || call.Builtin == "println" {
			report(inst.Position, validateDebugPrintIR(fn, inst, call.Builtin))
		}
	}
}

func reachableAnalyzerFunctionsIR(mod *ModuleIR, entry *FunctionIR) []*FunctionIR {
	if mod == nil || entry == nil {
		return nil
	}
	cb := map[*ValueIR][]*FunctionIR{}
	var walk func(*FunctionIR, ValueID, map[ValueID]bool, func(*FunctionIR))
	walk = func(fn *FunctionIR, id ValueID, seen map[ValueID]bool, emit func(*FunctionIR)) {
		v := fn.Value(id)
		if v == nil || seen[id] {
			return
		}
		seen[id] = true
		if v.Kind == ValFunc && v.Callee != nil {
			emit(v.Callee)
		} else if v.Kind == ValParam {
			for _, t := range cb[v] {
				emit(t)
			}
		}
		if d := v.Def; d != nil {
			switch d.Operation {
			case IROpMakeClosure, IROpChangeType, IROpConvert:
				walk(fn, firstIRArg(d), seen, emit)
			case IROpPhi:
				for _, e := range d.PhiEdges {
					walk(fn, e.Value, seen, emit)
				}
			}
		}
	}
	eachCall := func(fn *FunctionIR, f func(*CallCommonIR)) {
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst.Operation == IROpCall && inst.Call != nil {
					f(inst.Call)
				}
			}
		}
	}
	var fwd [][2]*ValueIR
	for _, fn := range mod.Functions {
		eachCall(fn, func(c *CallCommonIR) {
			if c.StaticCallee == nil {
				return
			}
			for i, pid := range c.StaticCallee.Params[:min(len(c.StaticCallee.Params), len(c.Args))] {
				if p, a := c.StaticCallee.Value(pid), fn.Value(c.Args[i]); p != nil && a != nil {
					walk(fn, c.Args[i], map[ValueID]bool{}, func(t *FunctionIR) { cb[p] = appendUniqueFunctionIR(cb[p], t) })
					if a.Kind == ValParam {
						fwd = append(fwd, [2]*ValueIR{p, a})
					}
				}
			}
		})
	}
	for ch := true; ch; {
		ch = false
		for _, p := range fwd {
			for _, t := range cb[p[1]] {
				if !slices.Contains(cb[p[0]], t) {
					cb[p[0]], ch = append(cb[p[0]], t), true
				}
			}
		}
	}
	seen, res := map[*FunctionIR]bool{entry: true}, []*FunctionIR{entry}
	add := func(t *FunctionIR) {
		if t != nil && !seen[t] {
			seen[t], res = true, append(res, t)
		}
	}
	for i := 0; i < len(res); i++ {
		fn := res[i]
		eachCall(fn, func(c *CallCommonIR) {
			add(c.StaticCallee)
			for _, id := range c.Args {
				walk(fn, id, map[ValueID]bool{}, add)
			}
			walk(fn, c.Value, map[ValueID]bool{}, add)
		})
	}
	return res
}

func appendUniqueFunctionIR(fns []*FunctionIR, fn *FunctionIR) []*FunctionIR {
	if fn == nil || slices.Contains(fns, fn) {
		return fns
	}
	return append(fns, fn)
}

func validateFieldExistsCallIR(inst *InstructionIR, pkgPath string) error {
	if inst == nil || inst.Call == nil || len(inst.Call.Args) != 1 || inst.Block == nil || inst.Block.Function == nil {
		return aErr("FieldExists requires one constant field path and a KernelType type argument")
	}
	arg := inst.Block.Function.Value(inst.Call.Args[0])
	if arg == nil || !arg.IsConst() || arg.Const == nil || arg.Const.Kind() != constant.String {
		return aErr("FieldExists field path must be a compile-time constant string")
	}
	if !validKernelBTFPath(constant.StringVal(arg.Const), false) {
		return aErr("FieldExists requires a valid BTF field path")
	}
	if inst.Call.StaticExt == nil || len(inst.Call.StaticExt.TypeArgs) != 1 {
		return aErr("FieldExists requires one KernelType type argument")
	}
	_, err := kernelProjectionFromGoType(inst.Call.StaticExt.TypeArgs[0], pkgPath, types.SizesFor("gc", "amd64"))
	return err
}

func validateTypeMatchesCallIR(inst *InstructionIR, pkgPath string) error {
	if inst == nil || inst.Call == nil || len(inst.Call.Args) != 0 || inst.Block == nil || inst.Block.Function == nil {
		return aErr("TypeMatches requires no arguments and one KernelType type argument")
	}
	if inst.Call.StaticExt == nil || len(inst.Call.StaticExt.TypeArgs) != 1 {
		return aErr("TypeMatches requires one KernelType type argument")
	}
	_, err := kernelProjectionFromGoType(inst.Call.StaticExt.TypeArgs[0], pkgPath, types.SizesFor("gc", "amd64"))
	return err
}

func validateDebugPrintIR(fn *FunctionIR, inst *InstructionIR, builtin string) error {
	return validateDebugPrintIRWithLimit(fn, inst, builtin, 3)
}

func validateDebugPrintIRWithLimit(fn *FunctionIR, inst *InstructionIR, builtin string, maxArgs int) error {
	if inst == nil || inst.Call == nil {
		return aErr("print has no call arguments")
	}
	nb, ni := 0, 0
	for i, id := range inst.Call.Args {
		v := fn.Value(id)
		if v == nil {
			return aErr("print has an unsupported argument")
		}
		switch {
		case isStringType(v.Type):
			if !v.IsConst() || v.Const == nil || v.Const.Kind() != constant.String {
				if v.Def != nil && v.Def.Operation == IROpConvert && len(v.Def.Args) == 1 {
					if src := fn.Value(v.Def.Args[0]); src != nil && isInteger(src.Type) {
						if ni++; ni > maxArgs {
							return aErr("print supports at most three integer arguments")
						}
						nb += 2
						break
					}
				}
				return aErr("print requires a constant string")
			}
			lit := constant.StringVal(v.Const)
			if !utf8.ValidString(lit) || strings.IndexByte(lit, 0) >= 0 {
				return aErr("print requires valid UTF-8 without NUL bytes")
			}
			nb += len(strings.ReplaceAll(lit, "%", "%%"))
		case isInteger(v.Type):
			if ni++; ni > maxArgs {
				return aErr("print supports at most three integer arguments")
			}
			nb += 4
		default:
			return aErr("print supports only constant strings and integers")
		}
		if builtin == "println" && i > 0 {
			nb++
		}
	}
	if builtin == "println" {
		nb++
	}
	if nb > 95 {
		return aErr("print format exceeds 95 bytes")
	}
	return nil
}

func findNode[T, R ast.Node](match func(T) bool, roots ...R) (res T, ok bool) {
	for _, r := range roots {
		ast.Inspect(r, func(n ast.Node) bool {
			if !ok {
				if x, is := n.(T); is && match(x) {
					res, ok = x, true
					return false
				}
			}
			return !ok
		})
		if ok {
			return res, true
		}
	}
	return res, false
}

func callTarget(e ast.Expr) (ast.Expr, string) {
	c, ok := e.(*ast.CallExpr)
	if !ok {
		return nil, ""
	}
	for x := c.Fun; x != nil; {
		switch t := x.(type) {
		case *ast.SelectorExpr:
			return t.X, t.Sel.Name
		case *ast.IndexExpr:
			x = t.X
		case *ast.IndexListExpr:
			x = t.X
		default:
			return nil, ""
		}
	}
	return nil, ""
}

type fixCtx struct {
	pass *analysis.Pass
	pos  token.Pos
}

func (x fixCtx) covers(n ast.Node) bool { return n.Pos() <= x.pos && x.pos <= n.End() }

func (x fixCtx) fn() (*ast.FuncDecl, bool) {
	return findNode(func(d *ast.FuncDecl) bool { return d.Body != nil && x.covers(d) }, x.pass.Files...)
}

func (x fixCtx) one(msg string, s, e token.Pos, text string) []aFix {
	return []aFix{{Message: msg, TextEdits: []analysis.TextEdit{{Pos: s, End: e, NewText: []byte(text)}}}}
}

func (x fixCtx) span(n ast.Node) ([]byte, string, int, int, bool) {
	s, e := x.pass.Fset.Position(n.Pos()), x.pass.Fset.Position(n.End())
	if s.Filename == "" || s.Filename != e.Filename || s.Offset < 0 || e.Offset < s.Offset {
		return nil, "", 0, 0, false
	}
	src, err := x.pass.ReadFile(s.Filename)
	if err != nil || e.Offset > len(src) {
		return nil, "", 0, 0, false
	}
	return src, string(src[s.Offset:e.Offset]), s.Offset, e.Offset, true
}

func indentAt(src []byte, off int, leading bool) string {
	s := off
	for s > 0 && src[s-1] != '\n' {
		s--
	}
	if leading {
		e := s
		for e < len(src) && (src[e] == ' ' || src[e] == '\t') {
			e++
		}
		return string(src[s:e])
	}
	if ind := string(src[s:off]); strings.Trim(ind, " \t") == "" {
		return ind
	}
	return ""
}

func analyzerFixes(pass *analysis.Pass, pos token.Pos, msg string) []aFix {
	if pass == nil || pass.ReadFile == nil || !pos.IsValid() {
		return nil
	}
	x, has := fixCtx{pass, pos}, func(s string) bool { return strings.Contains(msg, s) }
	switch {
	case has("BPF spin lock is held on a function exit path"):
		return x.spinUnlock()
	case has("require pointer values"):
		return x.mutexPtr()
	case has("arena allocation is not freed") || has("arena allocation may reach a function exit"):
		return x.arenaFree()
	case (strings.HasPrefix(msg, "fmt.") || strings.HasPrefix(msg, "log.")) && has(" requires userspace"):
		return x.fmtPrint()
	case has("stale packet view after resize") || has("stale packet length after resize"):
		return x.packetRefresh()
	case has("blocking channel send") || has("blocking channel receive"):
		return x.chanSelect(has("blocking channel send"))
	}
	return nil
}

func (x fixCtx) spinUnlock() []aFix {
	fn, ok := x.fn()
	if !ok {
		return nil
	}
	var stmt *ast.ExprStmt
	var src []byte
	var recv string
	unlocked := false
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if es, ok := n.(*ast.ExprStmt); ok && es.Pos() < x.pos {
			if rx, nm := callTarget(es.X); nm == "Lock" {
				if f, r, _, _, ok := x.span(rx); ok {
					stmt, src, recv, unlocked = es, f, r, false
				}
			}
		} else if c, ok := n.(*ast.CallExpr); ok && stmt != nil && c.Pos() > stmt.Pos() && c.Pos() < x.pos {
			if rx, nm := callTarget(c); nm == "Unlock" {
				if _, t, _, _, ok := x.span(rx); ok && t == recv {
					unlocked = true
				}
			}
		}
		return true
	})
	if stmt == nil || unlocked {
		return nil
	}
	if _, _, _, end, ok := x.span(stmt); ok {
		return x.one("defer the matching spin unlock", stmt.End(), stmt.End(), "\n"+indentAt(src, end, true)+"defer "+recv+".Unlock()")
	}
	return nil
}

func (x fixCtx) mutexPtr() []aFix {
	vs, ok := findNode(func(s *ast.ValueSpec) bool { return x.covers(s) }, x.pass.Files...)
	if !ok {
		return nil
	}
	for _, init := range vs.Values {
		c, ok := init.(*ast.CallExpr)
		if !ok {
			continue
		}
		te := c.Fun
		if id, ok := c.Fun.(*ast.Ident); ok && id.Name == "make" && len(c.Args) > 0 {
			te = c.Args[0]
		}
		var tgt ast.Expr
		if m, ok := te.(*ast.MapType); ok {
			tgt = m.Value
		} else if ix, ok := te.(*ast.IndexListExpr); ok {
			if s, ok := ix.X.(*ast.SelectorExpr); ok && s.Sel.Name == "HashMap" && len(ix.Indices) > 0 {
				tgt = ix.Indices[len(ix.Indices)-1]
			}
		}
		if tgt != nil {
			if _, old, _, _, ok := x.span(tgt); ok && !strings.HasPrefix(strings.TrimSpace(old), "*") {
				return x.one("store spin-locked map values by pointer", tgt.Pos(), tgt.End(), "*"+old)
			}
		}
	}
	return nil
}

func (x fixCtx) arenaFree() []aFix {
	fn, ok := x.fn()
	if !ok {
		return nil
	}
	var alloc *ast.CallExpr
	var recv ast.Expr
	var name string
	var guard *ast.IfStmt
	isID := func(e ast.Expr, w string) bool { id, ok := e.(*ast.Ident); return ok && id.Name == w }
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if guard != nil {
			return false
		}
		if as, ok := n.(*ast.AssignStmt); ok && alloc == nil && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
			id, ok1 := as.Lhs[0].(*ast.Ident)
			if c, ok2 := as.Rhs[0].(*ast.CallExpr); ok1 && ok2 && c.Pos() < x.pos {
				if rx, nm := callTarget(c); nm == "Alloc" {
					alloc, recv, name = c, rx, id.Name
				}
			}
		} else if g, ok := n.(*ast.IfStmt); ok && alloc != nil && g.Pos() > alloc.End() && g.Pos() < x.pos {
			if cmp, ok := g.Cond.(*ast.BinaryExpr); ok && cmp.Op == token.EQL &&
				((isID(cmp.X, name) && isID(cmp.Y, "nil")) || (isID(cmp.Y, name) && isID(cmp.X, "nil"))) &&
				slices.ContainsFunc(g.Body.List, func(s ast.Stmt) bool { _, ok := s.(*ast.ReturnStmt); return ok }) {
				guard = g
				return false
			}
		}
		return true
	})
	if guard == nil {
		return nil
	}
	src, rt, _, _, ok1 := x.span(recv)
	if _, _, gs, _, ok2 := x.span(guard); ok1 && ok2 {
		return x.one("Defer the arena allocation release", guard.End(), guard.End(), "\n"+indentAt(src, gs, false)+"defer "+rt+".Free("+name+")")
	}
	return nil
}

func (x fixCtx) packetRefresh() []aFix {
	type bind struct {
		name string
		recv ast.Expr
	}
	for _, f := range x.pass.Files {
		var stmt ast.Stmt
		binds := map[*types.Var]bind{}
		ast.Inspect(f, func(n ast.Node) bool {
			if s, ok := n.(ast.Stmt); ok && x.covers(s) && (stmt == nil || s.End()-s.Pos() < stmt.End()-stmt.Pos()) {
				stmt = s
			}
			if as, ok := n.(*ast.AssignStmt); ok && as.Tok == token.DEFINE && len(as.Lhs) == len(as.Rhs) {
				for i, lhs := range as.Lhs {
					if id, ok := lhs.(*ast.Ident); ok {
						if c, ok := as.Rhs[i].(*ast.CallExpr); ok && len(c.Args) == 0 {
							v, ok1 := x.pass.TypesInfo.Defs[id].(*types.Var)
							if rx, nm := callTarget(c); ok1 && nm == "Bytes" {
								binds[v] = bind{id.Name, rx}
							}
						}
					}
				}
			}
			return true
		})
		if stmt == nil {
			continue
		}
		var found bind
		findNode(func(id *ast.Ident) bool {
			if v, ok := x.pass.TypesInfo.Uses[id].(*types.Var); ok {
				if b, ok := binds[v]; ok {
					found = b
					return true
				}
			}
			return false
		}, stmt)
		if found.name == "" {
			continue
		}
		src, _, ss, _, ok1 := x.span(stmt)
		if _, rt, _, _, ok2 := x.span(found.recv); ok1 && ok2 && x.pass.Fset.Position(found.recv.Pos()).Filename == x.pass.Fset.Position(stmt.Pos()).Filename {
			return x.one("refresh packet bytes after resize", stmt.Pos(), stmt.Pos(), found.name+" = "+rt+".Bytes()\n"+indentAt(src, ss, false))
		}
		return nil
	}
	return nil
}

func (x fixCtx) chanSelect(isSend bool) []aFix {
	op, ok := findNode(func(n ast.Node) bool {
		if !x.covers(n) {
			return false
		}
		if isSend {
			_, ok := n.(*ast.SendStmt)
			return ok
		}
		es, ok := n.(*ast.ExprStmt)
		if !ok {
			return false
		}
		u, ok := es.X.(*ast.UnaryExpr)
		return ok && u.Op == token.ARROW
	}, x.pass.Files...)
	if !ok {
		return nil
	}
	if src, orig, s, _, ok := x.span(op); ok {
		ind := indentAt(src, s, false)
		return x.one("Wrap in a non-blocking select", op.Pos(), op.End(), "select {\n"+ind+"\tcase "+orig+":\n"+ind+"\tdefault:\n"+ind+"}")
	}
	return nil
}

func (x fixCtx) fmtPrint() []aFix {
	call, ok := findNode(func(c *ast.CallExpr) bool {
		if !x.covers(c) {
			return false
		}
		rx, nm := callTarget(c)
		id, ok := rx.(*ast.Ident)
		return ok && (id.Name == "fmt" || id.Name == "log") && (nm == "Print" || nm == "Println" || nm == "Printf")
	}, x.pass.Files...)
	if !ok {
		return nil
	}
	var out []string
	ints, info := 0, x.pass.TypesInfo
	push := func(s string) {
		if s == "" {
			return
		}
		if n := len(out); n > 0 && out[n-1][0] == '"' {
			if p, err := strconv.Unquote(out[n-1]); err == nil {
				out[n-1] = strconv.Quote(p + s)
				return
			}
		}
		out = append(out, strconv.Quote(s))
	}
	cStr := func(e ast.Expr) (string, bool) {
		if tv, ok := info.Types[e]; ok && tv.Value != nil && tv.Value.Kind() == constant.String {
			return constant.StringVal(tv.Value), true
		}
		return "", false
	}
	pushInt := func(e ast.Expr) bool {
		if !isInteger(info.TypeOf(e)) || ints >= 3 {
			return false
		}
		if _, t, _, _, ok := x.span(e); ok {
			ints, out = ints+1, append(out, t)
			return true
		}
		return false
	}
	_, fnName := callTarget(call)
	args := call.Args
	if fnName == "Printf" {
		if len(args) == 0 {
			return nil
		}
		ft, ok := cStr(args[0])
		if !ok || !utf8.ValidString(ft) || strings.IndexByte(ft, 0) >= 0 {
			return nil
		}
		var cur strings.Builder
		ai := 1
		for i := 0; i < len(ft); i++ {
			if ft[i] != '%' {
				cur.WriteByte(ft[i])
				continue
			}
			if i++; i >= len(ft) {
				return nil
			}
			if ft[i] == '%' {
				cur.WriteByte('%')
				continue
			}
			if ai >= len(args) {
				return nil
			}
			a := args[ai]
			ai++
			if ft[i] == 's' {
				if s, ok := cStr(a); isStringType(info.TypeOf(a)) && ok {
					cur.WriteString(s)
					continue
				}
				return nil
			}
			push(cur.String())
			cur.Reset()
			if (ft[i] != 'd' && ft[i] != 'v') || !pushInt(a) {
				return nil
			}
		}
		if ai != len(args) {
			return nil
		}
		if push(cur.String()); len(out) == 0 {
			out = []string{`""`}
		}
	} else {
		prevInt := false
		for _, a := range args {
			if isStringType(info.TypeOf(a)) {
				s, ok := cStr(a)
				if !ok {
					return nil
				}
				push(s)
				prevInt = false
			} else {
				if fnName == "Print" && prevInt {
					push(" ")
				}
				if !pushInt(a) {
					return nil
				}
				prevInt = true
			}
		}
	}
	b := "print"
	if fnName == "Println" {
		b = "println"
	}
	return x.one("Use the BPF debug builtin", call.Pos(), call.End(), b+"("+strings.Join(out, ", ")+")")
}

// Dataflow configures a generic forward dataflow analysis over a FunctionIR CFG.
type Dataflow[S any] struct {
	Init     func(fn *FunctionIR) S
	Clone    func(S) S
	Join     func(dst *S, src S) (changed bool)
	Transfer func(blk *BlockIR, state *S)
	Edge     func(from, to *BlockIR, state *S) (feasible bool)
}

// SolveDataflow runs a worklist-based forward fixed-point dataflow analysis on fn.
func SolveDataflow[S any](fn *FunctionIR, df Dataflow[S]) (in, out map[*BlockIR]S) {
	if fn == nil || len(fn.Blocks) == 0 {
		return map[*BlockIR]S{}, map[*BlockIR]S{}
	}
	in, out = make(map[*BlockIR]S, len(fn.Blocks)), make(map[*BlockIR]S, len(fn.Blocks))
	q, inQ := []*BlockIR{fn.Blocks[0]}, map[*BlockIR]struct{}{fn.Blocks[0]: {}}
	in[fn.Blocks[0]] = df.Init(fn)
	for len(q) != 0 {
		blk := q[0]
		q = q[1:]
		delete(inQ, blk)
		st := df.Clone(in[blk])
		df.Transfer(blk, &st)
		out[blk] = st
		for _, succ := range blk.Successors {
			if succ == nil {
				continue
			}
			es := df.Clone(st)
			if df.Edge != nil && !df.Edge(blk, succ, &es) {
				continue
			}
			if cur, seen := in[succ]; !seen {
				in[succ] = es
			} else if df.Join(&cur, es) {
				in[succ] = cur
			} else {
				continue
			}
			if _, queued := inQ[succ]; !queued {
				inQ[succ], q = struct{}{}, append(q, succ)
			}
		}
	}
	return in, out
}

func validateExternalABILayouts(pass *analysis.Pass, src *SourcePackage, pkgPath string, report func(token.Pos, error)) []*types.Func {
	if pass == nil || pass.Pkg == nil || pass.TypesInfo == nil {
		return nil
	}
	info, pkg, sizes := pass.TypesInfo, pass.Pkg, cmp.Or(pass.TypesSizes, types.SizesFor("gc", "amd64"))
	var mapDirs map[*types.Var]mapDirectiveBinding
	if src != nil {
		if dirs, err := collectPackageMapDirectives(src, pkgPath); err == nil {
			mapDirs = dirs
		}
	}
	audit := func(t types.Type, label string, pos token.Pos) bool {
		if t == nil {
			return false
		}
		el := un(t)
		if p, ok := el.Underlying().(*types.Pointer); ok {
			el = un(p.Elem())
		}
		if _, ok := el.Underlying().(*types.Struct); !ok || isKernelTypeProjectionType(el, pkgPath) {
			return false
		}
		err := checkABIStruct(el, label, sizes)
		report(pos, err)
		return err != nil
	}
	var exports []*types.Func
	seenExp := map[*types.Func]bool{}
	stdPkg := []string{pkgPath, "sync", "sync/atomic", "embed", "unique", "net/netip", "time"}
	for _, f := range pass.Files {
		for _, decl := range f.Decls {
			if gd, ok := decl.(*ast.GenDecl); ok && gd.Tok == token.VAR {
				for _, sp := range gd.Specs {
					vs, ok := sp.(*ast.ValueSpec)
					if !ok {
						continue
					}
					doc := vs.Doc
					if !gd.Lparen.IsValid() {
						doc = gd.Doc
					}
					s1 := doc != nil && len(vs.Names) == 1
					dPin, skip := s1 && docHasDir(doc, "ruraq", "map", "pin"), s1 && (docHasDir(doc, "go", "embed", "") || docHasDir(doc, "ruraq", "structopstable", ""))
					for _, id := range vs.Names {
						if id.Name == "_" {
							continue
						}
						v, ok := info.Defs[id].(*types.Var)
						if !ok || v.Pkg() != pkg {
							continue
						}
						pinned := dPin
						if mapDirs != nil {
							pinned = mapDirs[v].Pin
						}
						if pinned {
							auditPinnedMap(v, id.Pos(), pkgPath, audit)
							continue
						}
						if !v.Exported() || skip {
							continue
						}
						u := un(v.Type())
						if st, ok := u.Underlying().(*types.Struct); !ok || st.NumFields() == 0 || isKernelTypeProjectionType(u, pkgPath) {
							continue
						}
						if n, ok := u.(*types.Named); ok && n.Obj() != nil && n.Obj().Pkg() != nil && slices.Contains(stdPkg, n.Obj().Pkg().Path()) {
							continue
						}
						report(id.Pos(), checkABIStruct(v.Type(), "exported global "+v.Name(), sizes))
					}
				}
			} else if fd, ok := decl.(*ast.FuncDecl); ok && fd.Recv == nil && fd.Name != nil && docHasDir(fd.Doc, "ruraq", "export", "") {
				fn, ok := info.Defs[fd.Name].(*types.Func)
				if !ok || fn.Pkg() != pkg {
					continue
				}
				if !seenExp[fn] {
					seenExp[fn], exports = true, append(exports, fn)
				}
				sig, ok := fn.Type().(*types.Signature)
				if !ok {
					continue
				}
				for i := range sig.Params().Len() {
					p := sig.Params().At(i)
					if pt := un(p.Type()); !isContextPointerType(pt, pkgPath) && !isKernelTypeProjectionType(pt, pkgPath) {
						lbl := "exported function " + fn.Name() + " parameter"
						if p.Name() != "" {
							lbl += " " + p.Name()
						}
						audit(pt, lbl, cmp.Or(p.Pos(), fd.Name.Pos()))
					}
				}
			}
		}
	}
	return exports
}

func auditPinnedMap(v *types.Var, pos token.Pos, pkgPath string, audit func(types.Type, string, token.Pos) bool) {
	chk := func(t types.Type, role string) bool {
		if t == nil {
			return false
		}
		u := un(t)
		return !isKernelTaskPointerType(u, pkgPath) && !isKernelCgroupPointerType(u, pkgPath) && !isNetipPrefixType(u) && !isNetInterfaceType(u) && !isNetConnType(u) &&
			audit(u, "pinned map "+v.Name()+" "+role, pos)
	}
	switch u := un(v.Type()).Underlying().(type) {
	case *types.Map:
		if !chk(u.Key(), "key") {
			chk(u.Elem(), "value")
		}
	case *types.Array:
		chk(u.Elem(), "value")
	case *types.Chan:
		chk(u.Elem(), "element")
	case *types.Slice:
		chk(u.Elem(), "element")
	}
}

func checkABIStruct(typ types.Type, boundary string, sizes types.Sizes) error {
	st, ok := un(typ).Underlying().(*types.Struct)
	if !ok {
		return nil
	}
	if p, bad, flat := scanCABIType(st, "", map[types.Type]bool{}); bad != nil {
		return aErr("%s struct %s field %q has Go runtime descriptor type %s with no direct C-ABI representation", boundary, typ, p, bad)
	} else if !flat || mir.HasHostLayout(st) {
		return nil
	}
	goSz := sizes.Sizeof(st)
	cSz, cOffs := cABILayout(st, sizes)
	if goSz != cSz {
		return aErr("%s struct %s has Go size %d vs C-ABI size %d"+hostLayoutHint, boundary, typ, goSz, cSz)
	}
	goOffs := sizes.Offsetsof(structFields(st))
	for i := range st.NumFields() {
		if i < len(goOffs) && i < len(cOffs) && goOffs[i] != cOffs[i] {
			return aErr("%s struct %s field %q has Go offset %d vs C-ABI offset %d"+hostLayoutHint, boundary, typ, st.Field(i).Name(), goOffs[i], cOffs[i])
		}
	}
	return nil
}

func scanCABIType(typ types.Type, path string, seen map[types.Type]bool) (string, types.Type, bool) {
	if typ == nil {
		return "", nil, false
	}
	if isScalar(typ) || isComplex(typ) {
		return "", nil, true
	}
	switch t := un(typ).Underlying().(type) {
	case *types.Basic:
		if t.Kind() == types.String || t.Kind() == types.UntypedString {
			return path, typ, false
		}
	case *types.Slice, *types.Interface, *types.Chan, *types.Map, *types.Signature:
		return path, typ, false
	case *types.Array:
		if t.Len() == 0 {
			return "", nil, true
		}
		return scanCABIType(t.Elem(), path+"[]", seen)
	case *types.Struct:
		if seen[t] {
			return "", nil, false
		}
		seen[t] = true
		defer delete(seen, t)
		flat := true
		for i := range t.NumFields() {
			f := t.Field(i)
			if isZeroSizedMarkerField(f.Type(), nil) {
				continue
			}
			fp := f.Name()
			if path != "" {
				fp = path + "." + fp
			}
			bp, bt, fl := scanCABIType(f.Type(), fp, seen)
			if bt != nil {
				return bp, bt, false
			}
			flat = flat && fl
		}
		return "", nil, flat
	}
	return "", nil, false
}

func cABILayout(t types.Type, sz types.Sizes) (int64, []int64) {
	if t == nil || sz == nil {
		return 0, nil
	}
	switch u := un(t).Underlying().(type) {
	case *types.Array:
		if u.Len() == 0 {
			return 0, nil
		}
		s, _ := cABILayout(u.Elem(), sz)
		return u.Len() * s, nil
	case *types.Struct:
		offs, off, ma := make([]int64, u.NumFields()), int64(0), int64(1)
		for i := range offs {
			ft := u.Field(i).Type()
			a := max(1, sz.Alignof(ft))
			ma, off = max(ma, a), (off+a-1)&^(a-1)
			offs[i] = off
			s, _ := cABILayout(ft, sz)
			off += s
		}
		if off == 0 {
			return 0, offs
		}
		return (off + ma - 1) &^ (ma - 1), offs
	}
	return sz.Sizeof(t), nil
}

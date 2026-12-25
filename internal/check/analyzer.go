// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"bytes"
	"errors"
	"go/ast"
	"go/constant"
	"go/format"
	"go/token"
	"go/types"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/cilium/ebpf"
	"golang.org/x/tools/go/analysis"

	"ruraq.dev/internal/obj"
)

// AnalyzerHooks supplies the frontend/loader callbacks needed by RunAnalyzer
// so package check stays decoupled from internal/loader, go/ssa, and go/packages.
type AnalyzerHooks struct {
	SourcePackagePath       string
	SourcePackages          func(pass *analysis.Pass) map[*types.Package]*SourcePackage
	BuildModuleIR           func(pass *analysis.Pass, entry *types.Func, sources map[*types.Package]*SourcePackage, packagePath string) (*ModuleIR, error)
	ParsePackageDirectives  func(pkg *SourcePackage, packagePath string) (map[*types.Func]ContractView, error)
	EntryContext            func(fn *types.Func, packagePath string) string
	InferProgramForFunction func(context, section string, fn *types.Func, packagePath string) (ContractView, error)
	ValidateEntrySignature  func(fn *types.Func, contract *ContractView, context, packagePath string) error
}

// RunAnalyzer executes the ruraq static analyzer pass using hooks.
func RunAnalyzer(pass *analysis.Pass, hooks AnalyzerHooks) (any, error) {
	path := hooks.SourcePackagePath
	if path == "" {
		path = "ruraq.dev"
	}
	if pass.Pkg != nil && pass.Pkg.Path() == path+"/internal/testdata" {
		return nil, nil
	}
	if !analyzerPackageImportsRuraq(pass, path) && !analyzerPackageHasRuraqDirectives(pass) {
		return nil, nil
	}
	sources := hooks.SourcePackages(pass)
	source := sources[pass.Pkg]
	if source == nil || source.Types == nil {
		return nil, FormatError("ruraq: analyzer source package is unavailable")
	}
	reported := make(map[token.Pos]bool)
	report := func(pos token.Pos, err error) {
		if err == nil {
			return
		}
		message := err.Error()
		var diagnostic *diagnosticError
		if errors.As(err, &diagnostic) {
			if diagnostic.Pos.IsValid() {
				pos = diagnostic.Pos
			}
			message = diagnostic.Message
		}
		if !pos.IsValid() || reported[pos] {
			return
		}
		reported[pos] = true
		item := analysis.Diagnostic{Pos: pos, Message: message}
		item.SuggestedFixes = analyzerSuggestedFixes(pass, pos, message)
		pass.Report(item)
	}

	directedEntries, err := hooks.ParsePackageDirectives(source, path)
	if err != nil {
		report(token.NoPos, err)
	}
	if err := validateKernelProjectionDeclarations(pass.Pkg, pass.Fset, path); err != nil {
		report(token.NoPos, err)
	}
	validateExternalABILayouts(pass, path, report)
	entries := analyzerEntryObjects(pass.Pkg, directedEntries, path, hooks.EntryContext)
	if len(entries) != 0 {
		module, err := hooks.BuildModuleIR(pass, entries[0], sources, path)
		if err != nil {
			for _, entry := range entries {
				report(entry.Pos(), err)
			}
		} else {
			functions := make(map[*types.Func]*FunctionIR, len(module.Functions))
			for _, function := range module.Functions {
				if function.Object != nil {
					functions[function.Object] = function
				}
			}
			for _, object := range entries {
				entry := functions[object]
				if entry == nil {
					report(object.Pos(), FormatError("ruraq: analyzer entry %s is missing from ModuleIR", object.Name()))
					continue
				}
				context := hooks.EntryContext(object, path)
				contract, directed := directedEntries[object]
				if !directed {
					contract, err = hooks.InferProgramForFunction(context, "", object, path)
					if err != nil {
						report(object.Pos(), err)
						continue
					}
				}
				if !contract.HasEntryABI && !(directed && (contract.ABI == externalABITrampoline || contract.TargetKind == targetFreplace || contract.Kind == ebpf.StructOps)) {
					if err := hooks.ValidateEntrySignature(object, &contract, context, path); err != nil {
						report(object.Pos(), err)
						continue
					}
				}
				analyzeEntryIR(module, entry, contract, path, sources, pass.Fset, report)
			}
		}
	} else if exportRoots := analyzerExportLibraryObjects(pass); len(exportRoots) != 0 && hooks.BuildModuleIR != nil {
		module, err := hooks.BuildModuleIR(pass, exportRoots[0], sources, path)
		if err != nil {
			for _, root := range exportRoots {
				report(root.Pos(), err)
			}
		} else {
			functions := make(map[*types.Func]*FunctionIR, len(module.Functions))
			for _, function := range module.Functions {
				if function.Object != nil {
					functions[function.Object] = function
				}
			}
			for _, object := range exportRoots {
				entry := functions[object]
				if entry == nil {
					continue
				}
				analyzeEntryIR(module, entry, programContract{}, path, sources, pass.Fset, report)
			}
		}
	}
	return nil, nil
}

func analyzerPackageHasRuraqDirectives(pass *analysis.Pass) bool {
	if pass == nil {
		return false
	}
	for _, file := range pass.Files {
		if file == nil {
			continue
		}
		for _, group := range file.Comments {
			if group == nil {
				continue
			}
			for _, comment := range group.List {
				if dir, ok := ast.ParseDirective(comment.Slash, comment.Text); ok && dir.Tool == "ruraq" {
					return true
				}
			}
		}
	}
	return false
}

func analyzerExportLibraryObjects(pass *analysis.Pass) []*types.Func {
	if pass == nil || pass.Pkg == nil || pass.TypesInfo == nil {
		return nil
	}
	var out []*types.Func
	seen := make(map[*types.Func]bool)
	for _, file := range pass.Files {
		if file == nil {
			continue
		}
		for _, decl := range file.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok || fd.Recv != nil || fd.Name == nil || fd.Doc == nil {
				continue
			}
			hasExport := false
			for _, comment := range fd.Doc.List {
				if dir, ok := ast.ParseDirective(comment.Slash, comment.Text); ok && dir.Tool == "ruraq" && dir.Name == "export" {
					hasExport = true
					break
				}
			}
			if !hasExport {
				continue
			}
			if fn, ok := pass.TypesInfo.Defs[fd.Name].(*types.Func); ok && fn != nil && fn.Pkg() == pass.Pkg && !seen[fn] {
				seen[fn] = true
				out = append(out, fn)
			}
		}
	}
	return out
}

func analyzerPackageImportsRuraq(pass *analysis.Pass, packagePath string) bool {
	for _, imported := range pass.Pkg.Imports() {
		if imported.Path() == packagePath {
			return true
		}
	}
	for _, name := range pass.Pkg.Scope().Names() {
		function, ok := pass.Pkg.Scope().Lookup(name).(*types.Func)
		if !ok || !function.Exported() {
			continue
		}
		signature, ok := function.Type().(*types.Signature)
		if !ok || signature.Params().Len() == 0 {
			continue
		}
		pointer, ok := types.Unalias(signature.Params().At(0).Type()).(*types.Pointer)
		if !ok {
			continue
		}
		named, ok := types.Unalias(pointer.Elem()).(*types.Named)
		if ok && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == packagePath {
			return true
		}
	}
	return false
}

func analyzerEntryObjects(pkg *types.Package, directedEntries map[*types.Func]ContractView, packagePath string, entryContextFn func(*types.Func, string) string) []*types.Func {
	var entries []*types.Func
	for _, name := range pkg.Scope().Names() {
		function, ok := pkg.Scope().Lookup(name).(*types.Func)
		if !ok || !function.Exported() {
			continue
		}
		signature, ok := function.Type().(*types.Signature)
		if !ok || signature.Recv() != nil || signature.Params().Len() == 0 {
			continue
		}
		_, directed := directedEntries[function]
		if directed || entryContextFn(function, packagePath) != "" {
			entries = append(entries, function)
		}
	}
	return entries
}

func analyzeEntryIR(module *ModuleIR, entry *FunctionIR, contract programContract, path string, sources sourcePackageMap, fset *token.FileSet, report func(token.Pos, error)) {
	functions := reachableAnalyzerFunctionsIR(module, entry)
	view := reachableAnalyzerModuleIR(module, entry, functions)
	resources := make(map[string]mapResource)
	// Keep valid resource metadata when an unrelated declaration is invalid so
	// later analyzer checks can still inspect maps and arenas independently.
	for _, global := range view.Globals {
		if !isMapDescriptorIR(global, path) {
			continue
		}
		resource, err := describeMap(global, sources, path)
		if err != nil {
			report(global.Pos, err)
			continue
		}
		resources[resource.Name] = resource
	}
	if err := validateAnalyzerResourcePlanIR(view, sources, path); err != nil {
		report(entry.Pos, err)
	}

	analyses := make(map[*FunctionIR]*functionAnalysis, len(functions))
	for _, function := range functions {
		if err := validateKernelProjectionSignature(function.Signature, path); err != nil {
			report(function.Pos, err)
		}
		analyzerReportLocalResourceAllocationsIR(function, path, report)
		if function.Source == nil {
			report(function.Pos, FormatError("source type information for %s is unavailable", function.RelName))
			continue
		}
		flow, err := newFunctionAnalysisIR(function, path, function.Source.TypesSizes, function.Source.TypesInfo, nil, nil, nil, view.InterfaceParamIR, nil)
		if err != nil {
			report(function.Pos, err)
			continue
		}
		flow.FunctionParameterIR = view.FunctionParameterIR
		analyses[function] = flow
	}
	if _, err := specializePacketParametersIR(functions, analyses, path); err != nil {
		report(entry.Pos, err)
	}
	for _, function := range functions {
		flow := analyses[function]
		if err := validateAnalyzerMutexFlowIR(function, flow, resources, path, fset, contract); err != nil {
			report(function.Pos, err)
		}
		if flow == nil {
			continue
		}
		if err := planPacketsIR(flow, function, contract, function == entry, fset); err != nil {
			report(function.Pos, err)
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if (instruction.Operation == IROpMakeMap || instruction.Operation == IROpMakeSlice || instruction.Operation == IROpMakeChan) &&
					instruction.Type != nil && nativeResourceType(instruction.Type, path) {
					report(instruction.Position, FormatError("ruraq: BPF resources must be allocated at package-level"))
				}
				if instruction.Operation == IROpStore && len(instruction.Args) >= 1 {
					address := function.Value(instruction.Args[0])
					if address != nil && address.Def != nil && address.Def.Operation == IROpFieldAddr && len(address.Def.Args) != 0 {
						base := function.Value(address.Def.Args[0])
						if base != nil && isKernelTypeProjectionType(base.Type, path) {
							report(instruction.Position, FormatError("KernelType projection fields are read-only"))
						}
					}
				}
				if instruction.Operation == IROpReturn && function == entry && contract.ReturnsErrno && len(instruction.Args) == 1 &&
					!errnoResultIR(function, instruction.Args[0], make(map[ValueID]bool)) {
					report(instruction.Position, FormatError("entry error must be nil or syscall.Errno"))
				}
				if instruction.Operation == IROpSend && len(instruction.Args) != 0 {
					channel := function.Value(instruction.Args[0])
					if channel != nil && analyzerBPFChannel(channel.Type, path) {
						report(instruction.Position, FormatError("blocking channel send requires select with default"))
					}
				}
				if instruction.Operation == IROpUnOp && instruction.Token == token.ARROW && len(instruction.Args) != 0 {
					channel := function.Value(instruction.Args[0])
					if channel != nil && analyzerBPFChannel(channel.Type, path) {
						report(instruction.Position, FormatError("blocking channel receive requires select with default"))
					}
				}
				if instruction.Operation == IROpSelect && instruction.Select != nil && instruction.Select.Blocking {
					for _, state := range instruction.Select.States {
						channel := function.Value(state.Chan)
						if channel != nil && analyzerBPFChannel(channel.Type, path) {
							report(instruction.Position, FormatError("blocking select requires default"))
							break
						}
					}
				}
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				call := instruction.Call
				packageName, name, _ := analyzerIRCallTarget(call)
				if packageName == path && name == "FieldExists" {
					if err := validateFieldExistsCallIR(instruction, path); err != nil {
						report(instruction.Position, err)
					}
					continue
				}
				if message := analyzerAttachMethodViolationIR(call, contract, path); message != "" {
					report(instruction.Position, FormatError("%s", message))
				}
				switch {
				case (packageName == "os" && call.StaticResolution.Contract != exactContractTaskIdentity) || packageName == "fmt" || packageName == "log" || packageName == "net/http" || packageName == "crypto/tls":
					report(instruction.Position, FormatError("%s.%s requires userspace", packageName, name))
				case packageName == "log/slog" && (name == "New" || name == "SetDefault"):
					report(instruction.Position, FormatError("log/slog.%s requires Go runtime semantics", name))
				case packageName == "time" && name != "AfterFunc":
					if _, supported := resolveTimeStdlibOperationIR(call.StaticExt); !supported {
						report(instruction.Position, FormatError("time.%s requires Go runtime semantics because eBPF has no wall-clock calendar semantics", name))
					}
				case call.StaticResolution.Contract == exactContractNetip && strings.HasPrefix(name, "MustParse"):
					_, err := parseNetipConstantIR(instruction)
					report(instruction.Position, err)
				}
				if packageName == "log/slog" {
					if operation, supported := resolveSlogOperationIR(call.StaticExt); supported {
						if _, err := planSlogCallIR(instruction, operation, flow); err != nil {
							if strings.Contains(err.Error(), "has unsupported type []byte") {
								if key, unbounded := analyzerUnboundedSlogStringAttributeIR(function, instruction); unbounded {
									err = FormatError("log/slog string attribute %q has no fixed bound of at most 2048 bytes", key)
								}
							}
							report(instruction.Position, err)
						}
					}
				}
				if call.Builtin == "print" || call.Builtin == "println" {
					if err := validateDebugPrintIR(function, instruction, call.Builtin); err != nil {
						report(instruction.Position, err)
					}
				}
			}
		}
	}
	if _, err := planArenaOwnership(view, resources, path, true); err != nil {
		report(entry.Pos, err)
	}
	if _, err := planDynamicObjectOwnership(view, resources, path, true); err != nil {
		report(entry.Pos, err)
	}
}

func analyzerReportLocalResourceAllocationsIR(function *FunctionIR, packagePath string, report func(token.Pos, error)) {
	if function == nil || function.Object == nil || function.Source == nil || function.Source.TypesInfo == nil {
		return
	}
	pkg := function.Source
	for _, file := range pkg.Syntax {
		for _, declaration := range file.Decls {
			functionDecl, ok := declaration.(*ast.FuncDecl)
			if !ok || functionDecl.Body == nil || pkg.TypesInfo.Defs[functionDecl.Name] != function.Object {
				continue
			}
			ast.Inspect(functionDecl.Body, func(node ast.Node) bool {
				call, ok := node.(*ast.CallExpr)
				if !ok {
					return true
				}
				builtinName, ok := call.Fun.(*ast.Ident)
				if !ok {
					return true
				}
				builtin, ok := pkg.TypesInfo.Uses[builtinName].(*types.Builtin)
				if !ok || builtin.Name() != "make" || !nativeResourceType(pkg.TypesInfo.TypeOf(call), packagePath) {
					return true
				}
				report(call.Pos(), FormatError("ruraq: BPF resources must be allocated at package-level"))
				return true
			})
		}
	}
}

func analyzerUnboundedSlogStringAttributeIR(function *FunctionIR, instruction *InstructionIR) (string, bool) {
	if function == nil || instruction == nil || instruction.Call == nil || len(instruction.Call.Args) == 0 || instruction.Call.StaticExt == nil ||
		function.Source == nil || function.Source.TypesInfo == nil {
		return "", false
	}
	pkg := function.Source
	for _, file := range pkg.Syntax {
		for _, declaration := range file.Decls {
			functionDecl, ok := declaration.(*ast.FuncDecl)
			if !ok || functionDecl.Body == nil || pkg.TypesInfo.Defs[functionDecl.Name] != function.Object {
				continue
			}
			var key string
			found := false
			message, hasMessage := slogConstantStringIR(function.Value(instruction.Call.Args[0]))
			ast.Inspect(functionDecl.Body, func(node ast.Node) bool {
				candidate, ok := node.(*ast.CallExpr)
				if !ok || len(candidate.Args) == 0 {
					return true
				}
				var object *types.Func
				switch fun := candidate.Fun.(type) {
				case *ast.SelectorExpr:
					object, _ = pkg.TypesInfo.Uses[fun.Sel].(*types.Func)
				case *ast.Ident:
					object, _ = pkg.TypesInfo.Uses[fun].(*types.Func)
				}
				candidateMessage := pkg.TypesInfo.Types[candidate.Args[0]]
				if object != instruction.Call.StaticExt.Object || !hasMessage || candidateMessage.Value == nil ||
					candidateMessage.Value.Kind() != constant.String || constant.StringVal(candidateMessage.Value) != message || len(candidate.Args) < 3 {
					return true
				}
				for index := 1; index+1 < len(candidate.Args); index += 2 {
					keyInfo := pkg.TypesInfo.Types[candidate.Args[index]]
					if keyInfo.Value == nil || keyInfo.Value.Kind() != constant.String ||
						!analyzerStringConversionOfByteSlice(pkg.TypesInfo, functionDecl.Body, candidate.Args[index+1], make(map[types.Object]bool)) {
						continue
					}
					key, found = constant.StringVal(keyInfo.Value), true
					return false
				}
				return true
			})
			if found {
				return key, true
			}
		}
	}
	return "", false
}

func analyzerStringConversionOfByteSlice(info *types.Info, body *ast.BlockStmt, expression ast.Expr, seen map[types.Object]bool) bool {
	conversion, ok := expression.(*ast.CallExpr)
	if ok && len(conversion.Args) == 1 {
		typeInfo, typeOK := info.Types[conversion.Fun]
		if typeOK && typeInfo.IsType() && isStringType(typeInfo.Type) && isByteSliceType(info.TypeOf(conversion.Args[0])) {
			return true
		}
	}
	identifier, ok := expression.(*ast.Ident)
	if !ok {
		return false
	}
	object := info.Uses[identifier]
	if object == nil {
		object = info.Defs[identifier]
	}
	if object == nil || seen[object] {
		return false
	}
	seen[object] = true
	found := false
	ast.Inspect(body, func(node ast.Node) bool {
		switch declaration := node.(type) {
		case *ast.AssignStmt:
			if len(declaration.Lhs) != len(declaration.Rhs) {
				return true
			}
			for index, left := range declaration.Lhs {
				leftIdent, ok := left.(*ast.Ident)
				if ok && info.Defs[leftIdent] == object && analyzerStringConversionOfByteSlice(info, body, declaration.Rhs[index], seen) {
					found = true
					return false
				}
			}
		case *ast.ValueSpec:
			for index, name := range declaration.Names {
				if info.Defs[name] != object || len(declaration.Values) == 0 {
					continue
				}
				rhsIndex := index
				if len(declaration.Values) == 1 {
					rhsIndex = 0
				}
				if rhsIndex < len(declaration.Values) && analyzerStringConversionOfByteSlice(info, body, declaration.Values[rhsIndex], seen) {
					found = true
					return false
				}
			}
		}
		return !found
	})
	return found
}

func reachableAnalyzerModuleIR(module *ModuleIR, entry *FunctionIR, functions []*FunctionIR) *ModuleIR {
	view := *module
	view.Entry = entry
	view.Functions = functions
	allowed := make(map[*FunctionIR]bool, len(functions))
	for _, function := range functions {
		allowed[function] = true
	}
	view.CallEdges = nil
	for _, edge := range module.CallEdges {
		if edge != nil && allowed[edge.Caller] && (edge.Callee == nil || allowed[edge.Callee]) {
			view.CallEdges = append(view.CallEdges, edge)
		}
	}
	return &view
}

func reachableAnalyzerFunctionsIR(module *ModuleIR, entry *FunctionIR) []*FunctionIR {
	if module == nil || entry == nil {
		return nil
	}
	callbackTargets := make(map[*ValueIR][]*FunctionIR)
	var forwarded []struct{ parameter, source *ValueIR }
	for _, caller := range module.Functions {
		for _, block := range caller.Blocks {
			for _, instruction := range block.Instructions {
				call := instruction.Call
				if instruction.Operation != IROpCall || call == nil || call.StaticCallee == nil {
					continue
				}
				for index, parameterID := range call.StaticCallee.Params {
					if index >= len(call.Args) {
						break
					}
					parameter, argument := call.StaticCallee.Value(parameterID), caller.Value(call.Args[index])
					if parameter == nil || argument == nil {
						continue
					}
					for _, target := range analyzerFunctionTargetsIR(caller, argument, callbackTargets, make(map[ValueID]bool)) {
						callbackTargets[parameter] = appendUniqueFunctionIR(callbackTargets[parameter], target)
					}
					if argument.Kind == ValParam {
						forwarded = append(forwarded, struct{ parameter, source *ValueIR }{parameter, argument})
					}
				}
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, flow := range forwarded {
			for _, target := range callbackTargets[flow.source] {
				if !containsFunctionIR(callbackTargets[flow.parameter], target) {
					callbackTargets[flow.parameter] = append(callbackTargets[flow.parameter], target)
					changed = true
				}
			}
		}
	}
	seen := map[*FunctionIR]bool{entry: true}
	result := []*FunctionIR{entry}
	for index := 0; index < len(result); index++ {
		function := result[index]
		add := func(target *FunctionIR) {
			if target != nil && !seen[target] {
				seen[target] = true
				result = append(result, target)
			}
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil {
					continue
				}
				call := instruction.Call
				add(call.StaticCallee)
				for _, id := range call.Args {
					for _, target := range analyzerFunctionTargetsIR(function, function.Value(id), callbackTargets, make(map[ValueID]bool)) {
						add(target)
					}
				}
				for _, target := range analyzerFunctionTargetsIR(function, function.Value(call.Value), callbackTargets, make(map[ValueID]bool)) {
					add(target)
				}
			}
		}
	}
	return result
}

func analyzerFunctionTargetsIR(function *FunctionIR, value *ValueIR, parameters map[*ValueIR][]*FunctionIR, seen map[ValueID]bool) []*FunctionIR {
	if value == nil || seen[value.ID] {
		return nil
	}
	seen[value.ID] = true
	var result []*FunctionIR
	add := func(target *FunctionIR) { result = appendUniqueFunctionIR(result, target) }
	switch value.Kind {
	case ValFunc:
		add(value.Callee)
	case ValParam:
		for _, target := range parameters[value] {
			add(target)
		}
	}
	if value.Def == nil {
		return result
	}
	instruction := value.Def
	switch instruction.Operation {
	case IROpMakeClosure:
		if len(instruction.Args) != 0 {
			for _, target := range analyzerFunctionTargetsIR(function, function.Value(instruction.Args[0]), parameters, seen) {
				add(target)
			}
		}
	case IROpChangeType, IROpConvert:
		if len(instruction.Args) != 0 {
			for _, target := range analyzerFunctionTargetsIR(function, function.Value(instruction.Args[0]), parameters, seen) {
				add(target)
			}
		}
	case IROpPhi:
		for _, edge := range instruction.PhiEdges {
			for _, target := range analyzerFunctionTargetsIR(function, function.Value(edge.Value), parameters, seen) {
				add(target)
			}
		}
	}
	return result
}

func appendUniqueFunctionIR(functions []*FunctionIR, candidate *FunctionIR) []*FunctionIR {
	if candidate == nil || containsFunctionIR(functions, candidate) {
		return functions
	}
	return append(functions, candidate)
}

func containsFunctionIR(functions []*FunctionIR, candidate *FunctionIR) bool {
	for _, function := range functions {
		if function == candidate {
			return true
		}
	}
	return false
}

func analyzerIRCallTarget(call *CallCommonIR) (string, string, *types.Signature) {
	if call == nil {
		return "", "", nil
	}
	if call.StaticCallee != nil {
		return call.StaticCallee.PkgPath, call.StaticCallee.Name, call.StaticCallee.Signature
	}
	if call.StaticExt != nil {
		return call.StaticExt.PkgPath, call.StaticExt.Name, call.StaticExt.Signature
	}
	return "", "", nil
}

func analyzerAttachMethodViolationIR(call *CallCommonIR, contract programContract, packagePath string) string {
	pkg, name, signature := analyzerIRCallTarget(call)
	if pkg != packagePath || signature == nil || signature.Recv() == nil {
		return ""
	}
	receiver := signature.Recv().Type()
	if contract.Context == "SockAddr" && isContextType(receiver, packagePath, "SockAddr") && name == "SetAddrPort" {
		switch contract.ID {
		case contractCgroupBind4, contractCgroupBind6, contractCgroupConnect4, contractCgroupConnect6,
			contractCgroupSendMsg4, contractCgroupSendMsg6, contractCgroupRecvMsg4, contractCgroupRecvMsg6:
			return ""
		default:
			return "SetAddrPort is not writable in //ruraq:section " + contract.Section
		}
	}
	if contract.Context == "SockOpt" && isContextType(receiver, packagePath, "SockOpt") && name == "SetRetVal" && contract.ID != contractCgroupGetSockOpt {
		return "SetRetVal is only valid in //ruraq:section cgroup/getsockopt"
	}
	return ""
}

func validateFieldExistsCallIR(instruction *InstructionIR, packagePath string) error {
	if instruction == nil || instruction.Call == nil || len(instruction.Call.Args) != 1 || instruction.Block == nil || instruction.Block.Function == nil {
		return FormatError("FieldExists requires one constant field path and a KernelType type argument")
	}
	function := instruction.Block.Function
	argument := function.Value(instruction.Call.Args[0])
	if argument == nil || !argument.IsConst() || argument.Const == nil || argument.Const.Kind() != constant.String {
		return FormatError("FieldExists field path must be a compile-time constant string")
	}
	fieldPath := constant.StringVal(argument.Const)
	if !validKernelBTFPath(fieldPath, false) {
		return FormatError("FieldExists requires a valid BTF field path")
	}
	var typeArgs []types.Type
	if instruction.Call.StaticExt != nil {
		typeArgs = instruction.Call.StaticExt.TypeArgs
	}
	if len(typeArgs) != 1 {
		return FormatError("FieldExists requires one KernelType type argument")
	}
	_, err := kernelProjectionFromGoType(typeArgs[0], packagePath, types.SizesFor("gc", "amd64"))
	return err
}

func errnoResultIR(function *FunctionIR, id ValueID, seen map[ValueID]bool) bool {
	if id == NoValue || seen[id] {
		return id != NoValue
	}
	seen[id] = true
	value := function.Value(id)
	if value == nil {
		return false
	}
	if value.Kind == ValConst {
		return value.Const == nil
	}
	if value.Def == nil {
		return false
	}
	switch value.Def.Operation {
	case IROpMakeInterface:
		if len(value.Def.Args) != 1 {
			return false
		}
		concrete := function.Value(value.Def.Args[0])
		return concrete != nil && isSyscallErrnoType(concrete.Type)
	case IROpUnOp:
		if value.Def.Token != token.MUL || len(value.Def.Args) != 1 {
			return false
		}
		slot := function.Value(value.Def.Args[0])
		if slot == nil || slot.Def == nil || slot.Def.Operation != IROpAlloc || slot.Def.Heap {
			return false
		}
		for _, use := range slot.Users {
			switch use.Operation {
			case IROpStore:
				if len(use.Args) != 2 || use.Args[0] != slot.ID || !errnoResultIR(function, use.Args[1], seen) {
					return false
				}
			case IROpUnOp:
				if use.Token != token.MUL {
					return false
				}
			default:
				return false
			}
		}
		return true
	case IROpPhi:
		if len(value.Def.PhiEdges) == 0 {
			return false
		}
		for _, edge := range value.Def.PhiEdges {
			if !errnoResultIR(function, edge.Value, seen) {
				return false
			}
		}
		return true
	case IROpConvert, IROpChangeType:
		if len(value.Def.Args) != 1 {
			return false
		}
		return errnoResultIR(function, value.Def.Args[0], seen)
	default:
		return false
	}
}

func validateDebugPrintIR(function *FunctionIR, instruction *InstructionIR, builtin string) error {
	if instruction == nil || instruction.Call == nil {
		return FormatError("print has no call arguments")
	}
	formatBytes, integerArgs := 0, 0
	for index, id := range instruction.Call.Args {
		value := function.Value(id)
		if value == nil {
			return FormatError("print has an unsupported argument")
		}
		switch {
		case isStringType(value.Type):
			if !value.IsConst() || value.Const == nil || value.Const.Kind() != constant.String {
				return FormatError("print requires a constant string")
			}
			literal := constant.StringVal(value.Const)
			if !utf8.ValidString(literal) || strings.IndexByte(literal, 0) >= 0 {
				return FormatError("print requires valid UTF-8 without NUL bytes")
			}
			formatBytes += len(strings.ReplaceAll(literal, "%", "%%"))
		case isInteger(value.Type):
			integerArgs++
			if integerArgs > 3 {
				return FormatError("print supports at most three integer arguments")
			}
			formatBytes += 4
		default:
			return FormatError("print supports only constant strings and integers")
		}
		if builtin == "println" && index > 0 {
			formatBytes++
		}
	}
	if builtin == "println" {
		formatBytes++
	}
	if formatBytes > 95 {
		return FormatError("print format exceeds 95 bytes")
	}
	return nil
}

func analyzerBPFChannel(typ types.Type, packagePath string) bool {
	_, ok := types.Unalias(typ).(*types.Chan)
	return ok
}

func analyzerPacketRefreshFix(pass *analysis.Pass, pos token.Pos) *analysis.SuggestedFix {
	if pass == nil || pass.ReadFile == nil || !pos.IsValid() {
		return nil
	}
	for _, file := range pass.Files {
		var statement ast.Stmt
		ast.Inspect(file, func(node ast.Node) bool {
			candidate, ok := node.(ast.Stmt)
			if !ok || candidate.Pos() > pos || pos > candidate.End() {
				return statement == nil
			}
			if statement == nil || candidate.End()-candidate.Pos() < statement.End()-statement.Pos() {
				statement = candidate
			}
			return true
		})
		if statement == nil {
			continue
		}
		bindings := make(map[*types.Var]struct {
			name     string
			receiver ast.Expr
		})
		ast.Inspect(file, func(node ast.Node) bool {
			switch declaration := node.(type) {
			case *ast.AssignStmt:
				if declaration.Tok != token.DEFINE || len(declaration.Lhs) != len(declaration.Rhs) {
					break
				}
				for index, left := range declaration.Lhs {
					identifier, ok := left.(*ast.Ident)
					if !ok {
						continue
					}
					variable, ok := pass.TypesInfo.Defs[identifier].(*types.Var)
					if !ok {
						continue
					}
					if receiver, ok := analyzerPacketBytesReceiver(declaration.Rhs[index]); ok {
						bindings[variable] = struct {
							name     string
							receiver ast.Expr
						}{identifier.Name, receiver}
					}
				}
			}
			return true
		})
		var variable *types.Var
		var binding struct {
			name     string
			receiver ast.Expr
		}
		ast.Inspect(statement, func(node ast.Node) bool {
			identifier, ok := node.(*ast.Ident)
			if !ok {
				return true
			}
			candidate, ok := pass.TypesInfo.Uses[identifier].(*types.Var)
			if !ok {
				return true
			}
			if value, ok := bindings[candidate]; ok {
				variable, binding = candidate, value
				return false
			}
			return true
		})
		if variable == nil || binding.name == "" || binding.receiver == nil {
			continue
		}
		statementPosition := pass.Fset.Position(statement.Pos())
		receiverStart := pass.Fset.Position(binding.receiver.Pos())
		receiverEnd := pass.Fset.Position(binding.receiver.End())
		if statementPosition.Filename == "" || receiverStart.Filename != statementPosition.Filename || receiverEnd.Filename != statementPosition.Filename {
			return nil
		}
		source, err := pass.ReadFile(statementPosition.Filename)
		if err != nil || statementPosition.Offset < 0 || receiverStart.Offset < 0 || receiverEnd.Offset > len(source) || receiverStart.Offset > receiverEnd.Offset {
			return nil
		}
		lineStart := statementPosition.Offset
		for lineStart > 0 && source[lineStart-1] != '\n' {
			lineStart--
		}
		indent := string(source[lineStart:statementPosition.Offset])
		if strings.Trim(indent, " \t") != "" {
			indent = ""
		}
		text := binding.name + " = " + string(source[receiverStart.Offset:receiverEnd.Offset]) + ".Bytes()\n" + indent
		return &analysis.SuggestedFix{
			Message: "refresh packet bytes after resize",
			TextEdits: []analysis.TextEdit{{
				Pos:     statement.Pos(),
				End:     statement.Pos(),
				NewText: []byte(text),
			}},
		}
	}
	return nil
}

func analyzerPacketBytesReceiver(expression ast.Expr) (ast.Expr, bool) {
	call, ok := expression.(*ast.CallExpr)
	if !ok || len(call.Args) != 0 {
		return nil, false
	}
	selector, ok := call.Fun.(*ast.SelectorExpr)
	if !ok || selector.Sel.Name != "Bytes" {
		return nil, false
	}
	return selector.X, true
}

func analyzerSuggestedFixes(pass *analysis.Pass, pos token.Pos, message string) []analysis.SuggestedFix {
	if strings.Contains(message, "BPF spin lock is held on a function exit path") {
		if fix := analyzerSpinUnlockFix(pass, pos); fix != nil {
			return []analysis.SuggestedFix{*fix}
		}
	}
	if strings.Contains(message, "require pointer values") {
		if fix := analyzerMutexPointerValueFix(pass, pos); fix != nil {
			return []analysis.SuggestedFix{*fix}
		}
	}
	if strings.Contains(message, "arena allocation is not freed") || strings.Contains(message, "arena allocation may reach a function exit") {
		if fix := analyzerArenaReleaseFix(pass, pos); fix != nil {
			return []analysis.SuggestedFix{*fix}
		}
	}
	if (strings.HasPrefix(message, "fmt.") || strings.HasPrefix(message, "log.")) && strings.Contains(message, " requires userspace") {
		if fix := analyzerFmtPrintFix(pass, pos); fix != nil {
			return []analysis.SuggestedFix{*fix}
		}
	}
	if strings.Contains(message, "stale packet view after resize") || strings.Contains(message, "stale packet length after resize") {
		if fix := analyzerPacketRefreshFix(pass, pos); fix != nil {
			return []analysis.SuggestedFix{*fix}
		}
	}
	if pass == nil || pass.ReadFile == nil ||
		!strings.Contains(message, "blocking channel send") && !strings.Contains(message, "blocking channel receive") {
		return nil
	}
	for _, file := range pass.Files {
		var operation ast.Node
		ast.Inspect(file, func(node ast.Node) bool {
			if strings.Contains(message, "blocking channel send") {
				candidate, ok := node.(*ast.SendStmt)
				if ok && candidate.Pos() <= pos && pos <= candidate.End() {
					operation = candidate
					return false
				}
				return operation == nil
			}
			candidate, ok := node.(*ast.ExprStmt)
			if !ok || candidate.Pos() > pos || pos > candidate.End() {
				return operation == nil
			}
			if receive, ok := candidate.X.(*ast.UnaryExpr); ok && receive.Op == token.ARROW {
				operation = candidate
				return false
			}
			return operation == nil
		})
		if operation == nil {
			continue
		}
		filePosition := pass.Fset.Position(operation.Pos())
		endPosition := pass.Fset.Position(operation.End())
		if filePosition.Filename == "" || filePosition.Offset < 0 || endPosition.Offset < filePosition.Offset {
			return nil
		}
		source, err := pass.ReadFile(filePosition.Filename)
		if err != nil || endPosition.Offset > len(source) {
			return nil
		}
		lineStart := filePosition.Offset
		for lineStart > 0 && source[lineStart-1] != '\n' {
			lineStart--
		}
		indent := string(source[lineStart:filePosition.Offset])
		if strings.Trim(indent, " \t") != "" {
			indent = ""
		}
		original := string(source[filePosition.Offset:endPosition.Offset])
		replacement := "select {\n" + indent + "\tcase " + original + ":\n" + indent + "\tdefault:\n" + indent + "}"
		return []analysis.SuggestedFix{{
			Message: "Wrap in a non-blocking select",
			TextEdits: []analysis.TextEdit{{
				Pos: operation.Pos(), End: operation.End(), NewText: []byte(replacement),
			}},
		}}
	}
	return nil
}

func analyzerSpinUnlockFix(pass *analysis.Pass, pos token.Pos) *analysis.SuggestedFix {
	if pass == nil || pass.ReadFile == nil || !pos.IsValid() {
		return nil
	}
	for _, file := range pass.Files {
		var function *ast.FuncDecl
		ast.Inspect(file, func(node ast.Node) bool {
			candidate, ok := node.(*ast.FuncDecl)
			if ok && candidate.Pos() <= pos && pos <= candidate.End() {
				function = candidate
				return false
			}
			return function == nil
		})
		if function == nil || function.Body == nil {
			continue
		}
		var lock *ast.CallExpr
		ast.Inspect(function.Body, func(node ast.Node) bool {
			call, ok := node.(*ast.CallExpr)
			if !ok || call.Pos() >= pos {
				return true
			}
			selector, ok := call.Fun.(*ast.SelectorExpr)
			if ok && selector.Sel.Name == "Lock" && (lock == nil || lock.Pos() < call.Pos()) {
				lock = call
			}
			return true
		})
		if lock == nil {
			continue
		}
		selector, ok := lock.Fun.(*ast.SelectorExpr)
		if !ok {
			continue
		}
		var lockStatement *ast.ExprStmt
		var alreadyUnlocked bool
		ast.Inspect(function.Body, func(node ast.Node) bool {
			switch node := node.(type) {
			case *ast.ExprStmt:
				if node.X == lock {
					lockStatement = node
				}
			case *ast.CallExpr:
				if node.Pos() <= lock.Pos() || node.Pos() >= pos {
					return true
				}
				unlock, ok := node.Fun.(*ast.SelectorExpr)
				if ok && unlock.Sel.Name == "Unlock" && analyzerSameExpression(selector.X, unlock.X) {
					alreadyUnlocked = true
				}
			}
			return true
		})
		if lockStatement == nil || alreadyUnlocked {
			continue
		}
		position := pass.Fset.Position(lockStatement.End())
		receiverStart := pass.Fset.Position(selector.X.Pos())
		receiverEnd := pass.Fset.Position(selector.X.End())
		if position.Filename == "" || receiverStart.Filename != position.Filename || receiverEnd.Filename != position.Filename ||
			position.Offset < 0 || receiverStart.Offset < 0 || receiverEnd.Offset < receiverStart.Offset {
			continue
		}
		source, err := pass.ReadFile(position.Filename)
		if err != nil || position.Offset > len(source) || receiverEnd.Offset > len(source) {
			continue
		}
		lineStart := position.Offset
		for lineStart > 0 && source[lineStart-1] != '\n' {
			lineStart--
		}
		indentEnd := lineStart
		for indentEnd < len(source) && (source[indentEnd] == ' ' || source[indentEnd] == '\t') {
			indentEnd++
		}
		indent := string(source[lineStart:indentEnd])
		receiver := string(source[receiverStart.Offset:receiverEnd.Offset])
		insert := "\n" + indent + "defer " + receiver + ".Unlock()"
		return &analysis.SuggestedFix{
			Message: "defer the matching spin unlock",
			TextEdits: []analysis.TextEdit{{
				Pos: lockStatement.End(), End: lockStatement.End(), NewText: []byte(insert),
			}},
		}
	}
	return nil
}

func analyzerMutexPointerValueFix(pass *analysis.Pass, pos token.Pos) *analysis.SuggestedFix {
	if pass == nil || pass.ReadFile == nil || !pos.IsValid() {
		return nil
	}
	for _, file := range pass.Files {
		var valueSpec *ast.ValueSpec
		ast.Inspect(file, func(node ast.Node) bool {
			spec, ok := node.(*ast.ValueSpec)
			if ok && spec.Pos() <= pos && pos <= spec.End() {
				valueSpec = spec
				return false
			}
			return valueSpec == nil
		})
		if valueSpec == nil {
			continue
		}
		for _, initializer := range valueSpec.Values {
			call, ok := initializer.(*ast.CallExpr)
			if !ok {
				continue
			}
			typeExpression := call.Fun
			if builtin, ok := call.Fun.(*ast.Ident); ok && builtin.Name == "make" && len(call.Args) != 0 {
				typeExpression = call.Args[0]
			}
			var target ast.Expr
			switch typ := typeExpression.(type) {
			case *ast.MapType:
				target = typ.Value
			case *ast.IndexListExpr:
				if !analyzerNamedType(typ.X, "HashMap") || len(typ.Indices) == 0 {
					continue
				}
				target = typ.Indices[len(typ.Indices)-1]
			default:
				continue
			}
			if target == nil {
				continue
			}
			start, end := pass.Fset.Position(target.Pos()), pass.Fset.Position(target.End())
			if start.Filename == "" || start.Filename != end.Filename || start.Offset < 0 || end.Offset < start.Offset {
				continue
			}
			source, err := pass.ReadFile(start.Filename)
			if err != nil || end.Offset > len(source) {
				continue
			}
			oldType := string(source[start.Offset:end.Offset])
			if strings.HasPrefix(strings.TrimSpace(oldType), "*") {
				continue
			}
			return &analysis.SuggestedFix{
				Message: "store spin-locked map values by pointer",
				TextEdits: []analysis.TextEdit{{
					Pos: target.Pos(), End: target.End(), NewText: []byte("*" + oldType),
				}},
			}
		}
	}
	return nil
}

func analyzerNamedType(expression ast.Expr, names ...string) bool {
	selector, ok := expression.(*ast.SelectorExpr)
	if !ok {
		return false
	}
	for _, name := range names {
		if selector.Sel.Name == name {
			return true
		}
	}
	return false
}

func analyzerSameExpression(left, right ast.Expr) bool {
	if left == nil || right == nil {
		return false
	}
	var leftText, rightText bytes.Buffer
	if format.Node(&leftText, token.NewFileSet(), left) != nil || format.Node(&rightText, token.NewFileSet(), right) != nil {
		return false
	}
	return leftText.String() == rightText.String()
}

func analyzerFmtPrintFix(pass *analysis.Pass, pos token.Pos) *analysis.SuggestedFix {
	if pass == nil || pass.ReadFile == nil {
		return nil
	}
	for _, file := range pass.Files {
		var call *ast.CallExpr
		ast.Inspect(file, func(node ast.Node) bool {
			candidate, ok := node.(*ast.CallExpr)
			if !ok || candidate.Pos() > pos || pos > candidate.End() {
				return call == nil
			}
			selector := analyzerCallSelector(candidate.Fun)
			if selector == nil || selector.Sel.Name != "Print" && selector.Sel.Name != "Println" && selector.Sel.Name != "Printf" {
				return true
			}
			packageName, ok := selector.X.(*ast.Ident)
			if !ok || packageName.Name != "fmt" && packageName.Name != "log" {
				return true
			}
			switch selector.Sel.Name {
			case "Println":
				if !simpleDebugPrintArguments(pass, candidate.Args) {
					return true
				}
			case "Print":
				if !simpleDebugPrintArguments(pass, candidate.Args) || !simpleFmtPrintArguments(pass, candidate.Args) {
					return true
				}
			case "Printf":
				// The format and arguments are validated after the source file is read.
			}
			call = candidate
			return false
		})
		if call == nil {
			continue
		}
		position := pass.Fset.Position(call.Pos())
		end := pass.Fset.Position(call.End())
		if position.Filename == "" || position.Offset < 0 || end.Offset < position.Offset {
			return nil
		}
		source, err := pass.ReadFile(position.Filename)
		if err != nil || end.Offset > len(source) {
			return nil
		}
		selector := analyzerCallSelector(call.Fun)
		if selector == nil {
			return nil
		}
		arguments, ok := analyzerFmtPrintArguments(pass, call, source)
		if !ok {
			return nil
		}
		builtin := "print"
		if selector.Sel.Name == "Println" {
			builtin = "println"
		}
		replacement := builtin + "(" + strings.Join(arguments, ", ") + ")"
		return &analysis.SuggestedFix{
			Message: "Use the BPF debug builtin",
			TextEdits: []analysis.TextEdit{{
				Pos: call.Pos(), End: call.End(), NewText: []byte(replacement),
			}},
		}
	}
	return nil
}

func analyzerFmtPrintArguments(pass *analysis.Pass, call *ast.CallExpr, source []byte) ([]string, bool) {
	selector := analyzerCallSelector(call.Fun)
	if selector == nil {
		return nil, false
	}
	switch selector.Sel.Name {
	case "Println":
		return analyzerSourceArguments(pass, call.Args, source)
	case "Print":
		var output []string
		previousInteger := false
		for _, argument := range call.Args {
			typ := pass.TypesInfo.TypeOf(argument)
			if isStringType(typ) {
				value, ok := pass.TypesInfo.Types[argument]
				if !ok || value.Value == nil || value.Value.Kind() != constant.String {
					return nil, false
				}
				output = appendAnalyzerString(output, constant.StringVal(value.Value))
				previousInteger = false
				continue
			}
			if !isInteger(typ) {
				return nil, false
			}
			if previousInteger {
				output = appendAnalyzerString(output, " ")
			}
			text, ok := analyzerSourceExpression(pass, argument, source)
			if !ok {
				return nil, false
			}
			output = append(output, text)
			previousInteger = true
		}
		return output, true
	case "Printf":
		return simpleFmtPrintfArguments(pass, call.Args, source)
	default:
		return nil, false
	}
}

func analyzerSourceArguments(pass *analysis.Pass, arguments []ast.Expr, source []byte) ([]string, bool) {
	output := make([]string, 0, len(arguments))
	for _, argument := range arguments {
		if isStringType(pass.TypesInfo.TypeOf(argument)) {
			value, ok := pass.TypesInfo.Types[argument]
			if !ok || value.Value == nil || value.Value.Kind() != constant.String {
				return nil, false
			}
			output = appendAnalyzerString(output, constant.StringVal(value.Value))
			continue
		}
		text, ok := analyzerSourceExpression(pass, argument, source)
		if !ok {
			return nil, false
		}
		output = append(output, text)
	}
	return output, true
}

func analyzerSourceExpression(pass *analysis.Pass, expression ast.Expr, source []byte) (string, bool) {
	start := pass.Fset.Position(expression.Pos()).Offset
	stop := pass.Fset.Position(expression.End()).Offset
	if start < 0 || stop < start || stop > len(source) {
		return "", false
	}
	return string(source[start:stop]), true
}

func appendAnalyzerString(arguments []string, literal string) []string {
	if literal == "" {
		return arguments
	}
	if len(arguments) > 0 && strings.HasPrefix(arguments[len(arguments)-1], "\"") {
		previous, err := strconv.Unquote(arguments[len(arguments)-1])
		if err == nil {
			arguments[len(arguments)-1] = strconv.Quote(previous + literal)
			return arguments
		}
	}
	return append(arguments, strconv.Quote(literal))
}

func simpleFmtPrintArguments(pass *analysis.Pass, arguments []ast.Expr) bool {
	for _, argument := range arguments {
		typ := pass.TypesInfo.TypeOf(argument)
		if isInteger(typ) {
			continue
		}
		if !isStringType(typ) {
			return false
		}
		value, ok := pass.TypesInfo.Types[argument]
		if !ok || value.Value == nil || value.Value.Kind() != constant.String {
			return false
		}
	}
	return true
}

func simpleFmtPrintfArguments(pass *analysis.Pass, arguments []ast.Expr, source []byte) ([]string, bool) {
	if len(arguments) == 0 {
		return nil, false
	}
	formatValue, ok := pass.TypesInfo.Types[arguments[0]]
	if !ok || formatValue.Value == nil || formatValue.Value.Kind() != constant.String {
		return nil, false
	}
	formatText := constant.StringVal(formatValue.Value)
	if !utf8.ValidString(formatText) || strings.ContainsRune(formatText, '\x00') {
		return nil, false
	}
	var current strings.Builder
	var output []string
	argumentIndex := 1
	integerCount := 0
	for index := 0; index < len(formatText); index++ {
		if formatText[index] != '%' {
			current.WriteByte(formatText[index])
			continue
		}
		if index+1 >= len(formatText) {
			return nil, false
		}
		verb := formatText[index+1]
		if verb == '%' {
			current.WriteByte('%')
			index++
			continue
		}
		if argumentIndex >= len(arguments) {
			return nil, false
		}
		argument := arguments[argumentIndex]
		argumentIndex++
		typ := pass.TypesInfo.TypeOf(argument)
		switch verb {
		case 'd', 'v':
			if !isInteger(typ) {
				return nil, false
			}
			integerCount++
			if integerCount > 3 {
				return nil, false
			}
		case 's':
			if !isStringType(typ) {
				return nil, false
			}
			value, constantString := pass.TypesInfo.Types[argument]
			if !constantString || value.Value == nil || value.Value.Kind() != constant.String {
				return nil, false
			}
			current.WriteString(constant.StringVal(value.Value))
			index++
			continue
		default:
			return nil, false
		}
		if current.Len() > 0 {
			output = appendAnalyzerString(output, current.String())
		}
		current.Reset()
		text, valid := analyzerSourceExpression(pass, argument, source)
		if !valid {
			return nil, false
		}
		output = append(output, text)
		index++
	}
	if argumentIndex != len(arguments) {
		return nil, false
	}
	if current.Len() > 0 {
		output = appendAnalyzerString(output, current.String())
	}
	if len(output) == 0 {
		output = append(output, `""`)
	}
	if len(output) > 0 && output[0] == "" {
		output = output[1:]
	}
	return output, true
}

func simpleDebugPrintArguments(pass *analysis.Pass, arguments []ast.Expr) bool {
	integerArguments := 0
	for _, argument := range arguments {
		typ := pass.TypesInfo.TypeOf(argument)
		if isStringType(typ) {
			value, ok := pass.TypesInfo.Types[argument]
			if !ok || value.Value == nil || value.Value.Kind() != constant.String {
				return false
			}
			continue
		}
		if !isInteger(typ) {
			return false
		}
		integerArguments++
	}
	return integerArguments <= 3
}

func analyzerArenaReleaseFix(pass *analysis.Pass, pos token.Pos) *analysis.SuggestedFix {
	if pass == nil || pass.ReadFile == nil {
		return nil
	}
	for _, file := range pass.Files {
		var function *ast.FuncDecl
		ast.Inspect(file, func(node ast.Node) bool {
			candidate, ok := node.(*ast.FuncDecl)
			if ok && candidate.Body != nil && candidate.Pos() <= pos && pos <= candidate.End() {
				function = candidate
				return false
			}
			return function == nil
		})
		if function == nil {
			continue
		}
		var allocation *ast.CallExpr
		var receiver ast.Expr
		var valueName string
		ast.Inspect(function.Body, func(node ast.Node) bool {
			assignment, ok := node.(*ast.AssignStmt)
			if !ok || len(assignment.Lhs) != 1 || len(assignment.Rhs) != 1 {
				return allocation == nil
			}
			identifier, ok := assignment.Lhs[0].(*ast.Ident)
			if !ok {
				return allocation == nil
			}
			call, ok := assignment.Rhs[0].(*ast.CallExpr)
			if !ok || call.Pos() >= pos {
				return allocation == nil
			}
			selector := analyzerCallSelector(call.Fun)
			if selector == nil || selector.Sel.Name != "Alloc" && selector.Sel.Name != "AllocPages" {
				return allocation == nil
			}
			allocation, receiver, valueName = call, selector.X, identifier.Name
			return false
		})
		if allocation == nil {
			continue
		}
		var nilGuard *ast.IfStmt
		ast.Inspect(function.Body, func(node ast.Node) bool {
			guard, ok := node.(*ast.IfStmt)
			if !ok || guard.Pos() <= allocation.End() || guard.Pos() >= pos || !analyzerNilGuard(guard, valueName) {
				return nilGuard == nil
			}
			for _, statement := range guard.Body.List {
				if _, returns := statement.(*ast.ReturnStmt); returns {
					nilGuard = guard
					return false
				}
			}
			return nilGuard == nil
		})
		if nilGuard == nil {
			continue
		}
		start := pass.Fset.Position(receiver.Pos())
		stop := pass.Fset.Position(receiver.End())
		guardEnd := pass.Fset.Position(nilGuard.End())
		if start.Filename == "" || start.Filename != guardEnd.Filename || start.Offset < 0 || stop.Offset < start.Offset {
			return nil
		}
		source, err := pass.ReadFile(start.Filename)
		if err != nil || stop.Offset > len(source) || guardEnd.Offset < 0 || guardEnd.Offset > len(source) {
			return nil
		}
		lineStart := pass.Fset.Position(nilGuard.Pos()).Offset
		for lineStart > 0 && source[lineStart-1] != '\n' {
			lineStart--
		}
		indent := string(source[lineStart:pass.Fset.Position(nilGuard.Pos()).Offset])
		if strings.Trim(indent, " \t") != "" {
			indent = ""
		}
		receiverText := string(source[start.Offset:stop.Offset])
		replacement := "\n" + indent + "defer " + receiverText + ".Free(" + valueName + ")"
		return &analysis.SuggestedFix{
			Message: "Defer the arena allocation release",
			TextEdits: []analysis.TextEdit{{
				Pos: nilGuard.End(), End: nilGuard.End(), NewText: []byte(replacement),
			}},
		}
	}
	return nil
}

func analyzerCallSelector(expression ast.Expr) *ast.SelectorExpr {
	switch expression := expression.(type) {
	case *ast.SelectorExpr:
		return expression
	case *ast.IndexExpr:
		return analyzerCallSelector(expression.X)
	case *ast.IndexListExpr:
		return analyzerCallSelector(expression.X)
	default:
		return nil
	}
}

func analyzerNilGuard(statement *ast.IfStmt, variable string) bool {
	comparison, ok := statement.Cond.(*ast.BinaryExpr)
	if !ok || comparison.Op != token.EQL {
		return false
	}
	left, leftIdent := comparison.X.(*ast.Ident)
	leftNil := isNilASTExpr(comparison.X)
	right, rightIdent := comparison.Y.(*ast.Ident)
	rightNil := isNilASTExpr(comparison.Y)
	return leftIdent && left.Name == variable && rightNil || rightIdent && right.Name == variable && leftNil
}

func isNilASTExpr(expression ast.Expr) bool {
	identifier, ok := expression.(*ast.Ident)
	return ok && identifier.Name == "nil"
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
	in = make(map[*BlockIR]S, len(fn.Blocks))
	out = make(map[*BlockIR]S, len(fn.Blocks))
	if fn == nil || len(fn.Blocks) == 0 {
		return in, out
	}

	var wl worklist[*BlockIR]
	in[fn.Blocks[0]] = df.Init(fn)
	wl.push(fn.Blocks[0])

	for blk, ok := wl.pop(); ok; blk, ok = wl.pop() {
		state := df.Clone(in[blk])
		df.Transfer(blk, &state)
		out[blk] = state
		for _, succ := range blk.Successors {
			if succ == nil {
				continue
			}
			edgeState := df.Clone(state)
			if df.Edge != nil && !df.Edge(blk, succ, &edgeState) {
				continue
			}
			cur, seen := in[succ]
			if !seen {
				in[succ] = edgeState
				wl.push(succ)
			} else if df.Join(&cur, edgeState) {
				in[succ] = cur
				wl.push(succ)
			}
		}
	}
	return in, out
}

type worklist[T comparable] struct {
	queue []T
	inQ   map[T]struct{}
}

func (w *worklist[T]) push(item T) {
	if w.inQ == nil {
		w.inQ = make(map[T]struct{})
	}
	if _, ok := w.inQ[item]; ok {
		return
	}
	w.inQ[item] = struct{}{}
	w.queue = append(w.queue, item)
}

// validateExternalABILayouts audits struct types crossing explicit external
// BPF ABI boundaries (pinned maps, //ruraq:export parameters, and exported
// package-level data globals) for Go runtime descriptors and Go-vs-C layout
// divergence.
func validateExternalABILayouts(pass *analysis.Pass, packagePath string, report func(token.Pos, error)) {
	if pass == nil || pass.Pkg == nil || pass.TypesInfo == nil {
		return
	}
	sizes := pass.TypesSizes
	if sizes == nil {
		sizes = types.SizesFor("gc", "amd64")
	}

	for _, file := range pass.Files {
		if file == nil {
			continue
		}
		docOwners := make(map[*ast.CommentGroup]ast.Decl)
		varSpecOwners := make(map[*ast.CommentGroup]*ast.ValueSpec)
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Doc != nil {
					docOwners[d.Doc] = d
				}
			case *ast.GenDecl:
				if d.Doc != nil {
					docOwners[d.Doc] = d
				}
				if d.Tok == token.VAR && d.Lparen.IsValid() {
					for _, spec := range d.Specs {
						if vs, ok := spec.(*ast.ValueSpec); ok && vs.Doc != nil {
							varSpecOwners[vs.Doc] = vs
						}
					}
				}
			}
		}

		pinnedMaps := make(map[*types.Var]bool)
		structOpsTables := make(map[*types.Var]bool)
		embedVars := make(map[*types.Var]bool)
		exportedFuncs := make(map[*types.Func]bool)

		for _, group := range file.Comments {
			if group == nil {
				continue
			}
			for _, comment := range group.List {
				dir, ok := ast.ParseDirective(comment.Slash, comment.Text)
				if !ok {
					continue
				}
				if dir.Tool == "go" && dir.Name == "embed" {
					if vs := analyzerCommentValueSpec(group, docOwners, varSpecOwners); vs != nil && len(vs.Names) == 1 {
						if v, ok := pass.TypesInfo.Defs[vs.Names[0]].(*types.Var); ok && v != nil {
							embedVars[v] = true
						}
					}
					continue
				}
				if dir.Tool != "ruraq" {
					continue
				}
				args, err := dir.ParseArgs()
				if err != nil {
					continue
				}
				switch dir.Name {
				case "map":
					if directiveHasOption(args, "pin") {
						if vs := analyzerCommentValueSpec(group, docOwners, varSpecOwners); vs != nil && len(vs.Names) == 1 && vs.Names[0].Name != "_" {
							if v, ok := pass.TypesInfo.Defs[vs.Names[0]].(*types.Var); ok && v != nil && v.Pkg() == pass.Pkg {
								pinnedMaps[v] = true
							}
						}
					}
				case "structopstable":
					if vs := analyzerCommentValueSpec(group, docOwners, varSpecOwners); vs != nil && len(vs.Names) == 1 {
						if v, ok := pass.TypesInfo.Defs[vs.Names[0]].(*types.Var); ok && v != nil {
							structOpsTables[v] = true
						}
					}
				case "export":
					if owner, attached := docOwners[group]; attached {
						if fd, isFunc := owner.(*ast.FuncDecl); isFunc && fd.Recv == nil && fd.Name != nil {
							if fn, ok := pass.TypesInfo.Defs[fd.Name].(*types.Func); ok && fn != nil && fn.Pkg() == pass.Pkg {
								exportedFuncs[fn] = true
							}
						}
					}
				}
			}
		}

		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.GenDecl:
				if d.Tok != token.VAR {
					continue
				}
				for _, spec := range d.Specs {
					vs, ok := spec.(*ast.ValueSpec)
					if !ok {
						continue
					}
					for _, ident := range vs.Names {
						if ident == nil || ident.Name == "_" {
							continue
						}
						v, ok := pass.TypesInfo.Defs[ident].(*types.Var)
						if !ok || v == nil || v.Pkg() != pass.Pkg {
							continue
						}
						if pinnedMaps[v] {
							auditPinnedMapABILayout(v, ident.Pos(), packagePath, sizes, report)
							continue
						}
						if !v.Exported() || structOpsTables[v] || embedVars[v] {
							continue
						}
						if isExternalGlobalStructBoundary(v.Type(), packagePath) {
							if err := checkExternalABIStructLayout(v.Type(), "exported global "+v.Name(), sizes); err != nil {
								report(ident.Pos(), err)
							}
						}
					}
				}
			case *ast.FuncDecl:
				if d.Recv != nil || d.Name == nil {
					continue
				}
				fn, ok := pass.TypesInfo.Defs[d.Name].(*types.Func)
				if !ok || !exportedFuncs[fn] {
					continue
				}
				sig, ok := fn.Type().(*types.Signature)
				if !ok || sig.Params() == nil {
					continue
				}
				for i := range sig.Params().Len() {
					param := sig.Params().At(i)
					if param == nil {
						continue
					}
					pt := types.Unalias(param.Type())
					if isContextPointerType(pt, packagePath) || isKernelTypeProjectionType(pt, packagePath) {
						continue
					}
					elem := pt
					if ptr, isPtr := pt.Underlying().(*types.Pointer); isPtr {
						elem = types.Unalias(ptr.Elem())
					}
					if isKernelTypeProjectionType(elem, packagePath) {
						continue
					}
					if _, isStruct := elem.Underlying().(*types.Struct); !isStruct {
						continue
					}
					pos := param.Pos()
					if !pos.IsValid() {
						pos = d.Name.Pos()
					}
					label := "exported function " + fn.Name() + " parameter"
					if param.Name() != "" {
						label += " " + param.Name()
					}
					if err := checkExternalABIStructLayout(elem, label, sizes); err != nil {
						report(pos, err)
					}
				}
			}
		}
	}
}

func analyzerCommentValueSpec(group *ast.CommentGroup, docOwners map[*ast.CommentGroup]ast.Decl, varSpecOwners map[*ast.CommentGroup]*ast.ValueSpec) *ast.ValueSpec {
	if vs, ok := varSpecOwners[group]; ok {
		return vs
	}
	if owner, attached := docOwners[group]; attached {
		genDecl, isGen := owner.(*ast.GenDecl)
		if !isGen || genDecl.Tok != token.VAR || genDecl.Lparen.IsValid() || len(genDecl.Specs) != 1 {
			return nil
		}
		if vs, ok := genDecl.Specs[0].(*ast.ValueSpec); ok {
			return vs
		}
	}
	return nil
}

func directiveHasOption(args []ast.DirectiveArg, option string) bool {
	for _, arg := range args {
		for _, part := range strings.Split(arg.Arg, ",") {
			if strings.TrimSpace(part) == option {
				return true
			}
		}
	}
	return false
}

func auditPinnedMapABILayout(v *types.Var, pos token.Pos, packagePath string, sizes types.Sizes, report func(token.Pos, error)) {
	if v == nil {
		return
	}
	checkElem := func(typ types.Type, role string) bool {
		if typ == nil {
			return false
		}
		elem := types.Unalias(typ)
		if isKernelTaskPointerType(elem, packagePath) || isNetipPrefixType(elem) || isNetInterfaceType(elem) || isNetConnType(elem) {
			return false
		}
		if ptr, isPtr := elem.Underlying().(*types.Pointer); isPtr {
			elem = types.Unalias(ptr.Elem())
		}
		if isKernelTypeProjectionType(elem, packagePath) {
			return false
		}
		if _, isStruct := elem.Underlying().(*types.Struct); !isStruct {
			return false
		}
		if err := checkExternalABIStructLayout(elem, "pinned map "+v.Name()+" "+role, sizes); err != nil {
			report(pos, err)
			return true
		}
		return false
	}

	switch u := types.Unalias(v.Type()).Underlying().(type) {
	case *types.Map:
		if !checkElem(u.Key(), "key") {
			checkElem(u.Elem(), "value")
		}
	case *types.Array:
		checkElem(u.Elem(), "value")
	case *types.Chan:
		checkElem(u.Elem(), "element")
	case *types.Slice:
		checkElem(u.Elem(), "element")
	}
}

func isExternalGlobalStructBoundary(typ types.Type, packagePath string) bool {
	if typ == nil {
		return false
	}
	unaliased := types.Unalias(typ)
	st, ok := unaliased.Underlying().(*types.Struct)
	if !ok || st.NumFields() == 0 {
		return false
	}
	if isKernelTypeProjectionType(unaliased, packagePath) {
		return false
	}
	if named, ok := unaliased.(*types.Named); ok && named.Obj() != nil && named.Obj().Pkg() != nil {
		switch named.Obj().Pkg().Path() {
		case packagePath, "sync", "sync/atomic", "embed", "unique", "net/netip", "time":
			return false
		}
	}
	return true
}

func checkExternalABIStructLayout(typ types.Type, boundary string, sizes types.Sizes) error {
	if typ == nil {
		return nil
	}
	st, ok := types.Unalias(typ).Underlying().(*types.Struct)
	if !ok {
		return nil
	}
	if fieldPath, badType, found := findGoRuntimeDescriptorField(st, "", make(map[types.Type]bool)); found {
		return FormatError("%s struct %s field %q has Go runtime descriptor type %s with no direct C-ABI representation", boundary, typ, fieldPath, badType)
	}
	if !isFlatCABIMemoryType(st, make(map[types.Type]bool)) {
		return nil
	}
	if obj.HasHostLayout(st) {
		return nil
	}
	goSize := sizes.Sizeof(st)
	cSize := cABITypeSizeof(st, sizes)
	goOffsets := sizes.Offsetsof(structFields(st))
	cOffsets := cABIStructOffsets(st, sizes)
	if goSize != cSize {
		return FormatError("%s struct %s has Go size %d vs C-ABI size %d; add `_ structs.HostLayout` to enforce C-ABI layout", boundary, typ, goSize, cSize)
	}
	for i := range st.NumFields() {
		if i < len(goOffsets) && i < len(cOffsets) && goOffsets[i] != cOffsets[i] {
			return FormatError("%s struct %s field %q has Go offset %d vs C-ABI offset %d; add `_ structs.HostLayout` to enforce C-ABI layout", boundary, typ, st.Field(i).Name(), goOffsets[i], cOffsets[i])
		}
	}
	return nil
}

func findGoRuntimeDescriptorField(st *types.Struct, prefix string, seen map[types.Type]bool) (string, types.Type, bool) {
	if st == nil || seen[st] {
		return "", nil, false
	}
	seen[st] = true
	defer delete(seen, st)
	for i := range st.NumFields() {
		f := st.Field(i)
		ft := f.Type()
		if obj.IsZeroSizedMarkerField(ft, nil) {
			continue
		}
		path := f.Name()
		if prefix != "" {
			path = prefix + "." + path
		}
		if fp, bad, found := findGoRuntimeDescriptorType(ft, path, seen); found {
			return fp, bad, true
		}
	}
	return "", nil, false
}

func findGoRuntimeDescriptorType(typ types.Type, path string, seen map[types.Type]bool) (string, types.Type, bool) {
	if typ == nil {
		return "", nil, false
	}
	u := types.Unalias(typ).Underlying()
	switch t := u.(type) {
	case *types.Basic:
		if t.Kind() == types.String || t.Kind() == types.UntypedString {
			return path, typ, true
		}
		return "", nil, false
	case *types.Slice, *types.Interface, *types.Chan, *types.Map, *types.Signature:
		return path, typ, true
	case *types.Array:
		if t.Len() == 0 {
			return "", nil, false
		}
		return findGoRuntimeDescriptorType(t.Elem(), path+"[]", seen)
	case *types.Struct:
		return findGoRuntimeDescriptorField(t, path, seen)
	default:
		return "", nil, false
	}
}

func isFlatCABIMemoryType(typ types.Type, seen map[types.Type]bool) bool {
	if typ == nil {
		return false
	}
	if isScalar(typ) || isComplex(typ) {
		return true
	}
	u := types.Unalias(typ).Underlying()
	if seen[u] {
		return false
	}
	switch t := u.(type) {
	case *types.Array:
		if t.Len() == 0 {
			return true
		}
		return isFlatCABIMemoryType(t.Elem(), seen)
	case *types.Struct:
		seen[u] = true
		defer delete(seen, u)
		for i := range t.NumFields() {
			ft := t.Field(i).Type()
			if obj.IsZeroSizedMarkerField(ft, nil) {
				continue
			}
			if !isFlatCABIMemoryType(ft, seen) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func cABITypeSizeof(typ types.Type, sizes types.Sizes) int64 {
	if typ == nil || sizes == nil {
		return 0
	}
	switch u := types.Unalias(typ).Underlying().(type) {
	case *types.Array:
		if u.Len() == 0 {
			return 0
		}
		return u.Len() * cABITypeSizeof(u.Elem(), sizes)
	case *types.Struct:
		var offset int64
		maxAlign := int64(1)
		for i := range u.NumFields() {
			ft := u.Field(i).Type()
			align := sizes.Alignof(ft)
			if align <= 0 {
				align = 1
			}
			if align > maxAlign {
				maxAlign = align
			}
			offset = (offset + align - 1) &^ (align - 1)
			offset += cABITypeSizeof(ft, sizes)
		}
		if offset == 0 {
			return 0
		}
		return (offset + maxAlign - 1) &^ (maxAlign - 1)
	default:
		return sizes.Sizeof(typ)
	}
}

func cABIStructOffsets(st *types.Struct, sizes types.Sizes) []int64 {
	if st == nil || sizes == nil {
		return nil
	}
	n := st.NumFields()
	if n == 0 {
		return nil
	}
	offsets := make([]int64, n)
	var offset int64
	for i := range n {
		ft := st.Field(i).Type()
		align := sizes.Alignof(ft)
		if align <= 0 {
			align = 1
		}
		offset = (offset + align - 1) &^ (align - 1)
		offsets[i] = offset
		offset += cABITypeSizeof(ft, sizes)
	}
	return offsets
}

func (w *worklist[T]) pop() (T, bool) {
	var zero T
	if len(w.queue) == 0 {
		return zero, false
	}
	item := w.queue[0]
	w.queue = w.queue[1:]
	delete(w.inQ, item)
	return item, true
}

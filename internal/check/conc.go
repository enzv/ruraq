// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package check

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"hash/fnv"
	"maps"
	"math"
	"path/filepath"
	"sort"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/mir"
)

const (
	bpfResSpinLockTypeName = "bpf_res_spin_lock"
	bpfResLockKfunc        = mir.BPFResLockKfunc
	bpfResUnlockKfunc      = mir.BPFResUnlockKfunc
	channelDiagnosticsMap  = "ruraq_cdiag"

	channelLockOffset          = 0
	channelHeadOffset          = mir.ChannelHeadOffset
	channelTailOffset          = mir.ChannelTailOffset
	channelCountOffset         = mir.ChannelCountOffset
	channelSlotsOffset         = mir.ChannelSlotsOffset
	localChannelClosedOffset   = mir.LocalChannelClosedOffset
	localChannelSlotsOffset    = mir.LocalChannelSlotsOffset
	maxChannelBufferBytes      = mir.MaxChannelBufferBytes
	maxChannelDiagnostics      = 4096
	channelMapReadOnlyUser     = 1 << 3 // BPF_F_RDONLY: userspace cannot mutate channel state.
	localChannelCapacityOffset = mir.LocalChannelCapacityOffset
)

var channelResSpinLockBTF = &btf.Struct{
	Name: bpfResSpinLockTypeName,
	Size: 4,
	Members: []btf.Member{{
		Name: "val", Type: &btf.Int{Name: "int32", Size: 4, Encoding: btf.Signed}, Offset: 0,
	}},
}

type channelResource = mir.ChannelResource

type localChannelResource = mir.LocalChannelResource

type channelResolution = mir.ChannelResolution

type channelSelect = mir.ChannelSelect

type channelCase = mir.ChannelCase

type channelCompilation = mir.ChannelCompilation

type channelPlanner struct {
	*channelCompilation
}

// ChannelResolveIR resolves a MIR channel value to its planned channel resource.
func ChannelResolveIR(channels *channelCompilation, fn *FunctionIR, id ValueID) channelResolution {
	if channels == nil {
		return channelResolution{}
	}
	return (&channelPlanner{channels}).ResolveIR(fn, id)
}

func channelIdentityDescriptionIR(function *FunctionIR, id ValueID, channels *channelCompilation) string {
	if function == nil {
		return "unknown channel operand"
	}
	resolution := ChannelResolveIR(channels, function, id)
	if resolution.Nil {
		return "nil channel"
	}
	if resolution.Resource != nil && resolution.Resource.Global != nil {
		return fmt.Sprintf("persistent channel %s", resolution.Resource.Global.Name())
	}
	if resolution.Local != nil {
		return fmt.Sprintf("invocation-local channel from make(chan %s, capacity %d)",
			types.TypeString(resolution.Local.Element, nil), resolution.Local.Capacity)
	}
	value := function.Value(id)
	if value == nil {
		return "unknown channel operand"
	}
	name := value.Name
	if name == "" {
		name = value.String()
	}
	return fmt.Sprintf("channel operand %s (%s) with unresolved identity", name, types.TypeString(value.Type, nil))
}

func channelBlockingDiagnosticIR(operation string, function *FunctionIR, value ValueID, channels *channelCompilation, readiness, witness string) string {
	if channel := blockingSelectForChannelIR(function, value, channels); channel != nil {
		return channelBlockingSelectDiagnosticIR(function, channel, channels)
	}
	if channelBlockingSelectInSourceIR(function, value, channels) {
		identity := channelIdentityDescriptionIR(function, value, channels)
		return fmt.Sprintf("blocking select requires channel suspension; communications: %s on %s; there is no default; channel identity: %s; proof witness: no communication is statically guaranteed ready",
			operation, identity, identity)
	}
	diagnostic := fmt.Sprintf("channel %s may block unless %s; channel identity: %s; proof witness: %s",
		operation, readiness, channelIdentityDescriptionIR(function, value, channels), witness)
	switch operation {
	case "send":
		return diagnostic + "; blocking send is unsupported without that proof"
	case "receive":
		return diagnostic + "; cannot receive without that proof"
	default:
		return diagnostic
	}
}

func channelBlockingSelectInSourceIR(function *FunctionIR, value ValueID, channels *channelCompilation) bool {
	if function == nil || function.Syntax == nil || function.Source == nil || function.Source.TypesInfo == nil {
		return false
	}
	wanted := ChannelResolveIR(channels, function, value)
	if !wanted.Ok || wanted.Resource == nil {
		return false
	}
	blocking := false
	ast.Inspect(function.Syntax, func(node ast.Node) bool {
		selectStmt, ok := node.(*ast.SelectStmt)
		if !ok || blocking {
			return !blocking
		}
		hasDefault := false
		matches := false
		for _, clauseNode := range selectStmt.Body.List {
			clause, ok := clauseNode.(*ast.CommClause)
			if !ok {
				continue
			}
			if clause.Comm == nil {
				hasDefault = true
				continue
			}
			channelExpression := channelSelectCommunicationExpr(clause.Comm)
			object := channelGlobalObject(function.Source, channelExpression)
			if object == nil {
				continue
			}
			candidate := (&channelPlanner{channels}).resolveGlobal(object, make(map[*types.Var]bool))
			if candidate.Ok && sameChannelResolution(wanted, candidate) {
				matches = true
			}
		}
		blocking = matches && !hasDefault
		return !blocking
	})
	return blocking
}

func channelSelectCommunicationExpr(statement ast.Stmt) ast.Expr {
	switch statement := statement.(type) {
	case *ast.SendStmt:
		return statement.Chan
	case *ast.ExprStmt:
		if receive, ok := statement.X.(*ast.UnaryExpr); ok && receive.Op == token.ARROW {
			return receive.X
		}
	case *ast.AssignStmt:
		for _, expression := range statement.Rhs {
			if receive, ok := expression.(*ast.UnaryExpr); ok && receive.Op == token.ARROW {
				return receive.X
			}
		}
	}
	return nil
}

func blockingSelectForChannelIR(function *FunctionIR, value ValueID, channels *channelCompilation) *InstructionIR {
	if function == nil || value == NoValue {
		return nil
	}
	wanted := ChannelResolveIR(channels, function, value)
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpSelect || instruction.Select == nil || !instruction.Select.Blocking {
				continue
			}
			for _, state := range instruction.Select.States {
				if state.Chan == value {
					return instruction
				}
				candidate := ChannelResolveIR(channels, function, state.Chan)
				if wanted.Ok && candidate.Ok && sameChannelResolution(wanted, candidate) {
					return instruction
				}
			}
		}
	}
	return nil
}

func channelBlockingSelectDiagnosticIR(function *FunctionIR, instruction *InstructionIR, channels *channelCompilation) string {
	communications := make([]string, 0)
	identity := "no channel communication"
	if function != nil && instruction != nil && instruction.Select != nil {
		for _, state := range instruction.Select.States {
			operation := "receive"
			if state.Dir == types.SendOnly {
				operation = "send"
			}
			channel := channelIdentityDescriptionIR(function, state.Chan, channels)
			if len(communications) == 0 {
				identity = channel
			}
			communications = append(communications, fmt.Sprintf("%s on %s", operation, channel))
		}
	}
	if len(communications) == 0 {
		communications = append(communications, "no communication cases")
	}
	return fmt.Sprintf("blocking select requires channel suspension; communications: %s; there is no default; channel identity: %s; proof witness: no communication is statically guaranteed ready",
		strings.Join(communications, "; "), identity)
}

func channelAmbiguousIdentityDiagnosticIR(function *FunctionIR, id ValueID, channels *channelCompilation) string {
	identity := channelIdentityDescriptionIR(function, id, channels)
	switch channelIdentityAmbiguityIR(function, id, make(map[ValueID]bool)) {
	case "phi":
		return fmt.Sprintf("channel Phi must preserve one static channel identity; channel identity: %s; proof witness: incoming Phi values resolve to different channels", identity)
	case "parameter":
		return fmt.Sprintf("select channel must resolve to one static buffered channel identity; channel identity: %s; proof witness: reachable call sites do not agree on one channel", identity)
	default:
		return "select channel must resolve to one static buffered channel identity"
	}
}

func channelIdentityAmbiguityIR(function *FunctionIR, id ValueID, seen map[ValueID]bool) string {
	if function == nil || id == NoValue || seen[id] {
		return ""
	}
	seen[id] = true
	value := function.Value(id)
	if value == nil {
		return ""
	}
	if value.Kind == ValParam {
		return "parameter"
	}
	if value.Kind != ValInstr || value.Def == nil {
		return ""
	}
	instruction := value.Def
	switch instruction.Operation {
	case IROpPhi:
		return "phi"
	case IROpChangeType, IROpConvert, IROpMultiConvert:
		if len(instruction.Args) == 1 {
			return channelIdentityAmbiguityIR(function, instruction.Args[0], seen)
		}
	case IROpUnOp:
		if instruction.Token == token.MUL && len(instruction.Args) == 1 {
			address := instruction.Args[0]
			for _, block := range function.Blocks {
				for _, candidate := range block.Instructions {
					if candidate.Operation == IROpStore && len(candidate.Args) == 2 && candidate.Args[0] == address {
						if ambiguity := channelIdentityAmbiguityIR(function, candidate.Args[1], seen); ambiguity != "" {
							return ambiguity
						}
					}
				}
			}
		}
	}
	return ""
}

func channelCallPathIR(module *ModuleIR, target *FunctionIR) []*FunctionIR {
	if module == nil || module.Entry == nil || target == nil {
		return nil
	}
	if module.Entry == target {
		return []*FunctionIR{target}
	}
	children := make(map[*FunctionIR][]*FunctionIR)
	for _, edge := range module.CallEdges {
		if edge != nil && edge.Caller != nil && edge.Callee != nil {
			children[edge.Caller] = append(children[edge.Caller], edge.Callee)
		}
	}
	queue := []*FunctionIR{module.Entry}
	parent := map[*FunctionIR]*FunctionIR{module.Entry: nil}
	for len(queue) != 0 {
		function := queue[0]
		queue = queue[1:]
		for _, callee := range children[function] {
			if _, seen := parent[callee]; seen {
				continue
			}
			parent[callee] = function
			if callee == target {
				var path []*FunctionIR
				for current := target; current != nil; current = parent[current] {
					path = append(path, current)
				}
				for left, right := 0, len(path)-1; left < right; left, right = left+1, right-1 {
					path[left], path[right] = path[right], path[left]
				}
				return path
			}
			queue = append(queue, callee)
		}
	}
	return nil
}

func wrapChannelCallPathIR(module *ModuleIR, function *FunctionIR, packageSources sourcePackageMap, sourcePackagePath string, err error) error {
	if err == nil {
		return nil
	}
	return withCallPathIR(channelCallPathIR(module, function), packageSources, sourcePackagePath, err)
}

type channelDeclaration = mir.ChannelDeclaration

type channelMutation = mir.ChannelMutation

// CompileChannelsIR recognizes channel operations whose storage and identity can
// be represented by one persistent kernel map value. It adds those generated
// maps before asynchronous work items are allocated, so both paths reference
// the same collection resources.
func CompileChannelsIR(
	module *ModuleIR,
	packageSources sourcePackageMap,
	sourcePackagePath string,
	programType ebpf.ProgramType,
	resources map[string]mapResource,
	mapSpecs map[string]*ebpf.MapSpec,
	analyses map[*FunctionIR]*functionAnalysis,
	persistent *persistentResourcePlan,
) (*channelCompilation, error) {
	if module == nil {
		return nil, FormatError("ruraq: channel planning requires a module")
	}
	if module.SourcePackagePath != "" && sourcePackagePath != "" && module.SourcePackagePath != sourcePackagePath {
		return nil, FormatError("ruraq: channel planning source package %q does not match module package %q", sourcePackagePath, module.SourcePackagePath)
	}
	result := &channelPlanner{channelCompilation: &channelCompilation{
		ModuleIR:            module,
		SourcePath:          sourcePackagePath,
		ByGlobal:            make(map[*types.Var]*channelResource),
		ByLocalIR:           make(map[*InstructionIR]*localChannelResource),
		SelectsIR:           make(map[*InstructionIR]channelSelect),
		RangeReceivesIR:     make(map[*InstructionIR]channelResolution),
		UserRingBufRangesIR: make(map[*InstructionIR]string),
		ReadySendsIR:        make(map[*InstructionIR]channelResolution),
		PanicSendsIR:        make(map[*InstructionIR]channelResolution),
		ReadyReceivesIR:     make(map[*InstructionIR]channelResolution),
		LengthsIR:           make(map[*InstructionIR]channelResolution),
		CloseOpsIR:          make(map[*InstructionIR]channelResolution),
		ClosedReceivesIR:    make(map[*InstructionIR]channelResolution),
		Decls:               make(map[*types.Var]channelDeclaration),
		Mutations:           make(map[*types.Var]channelMutation),
		IndexedPackages:     make(map[*types.Package]bool),
		Sources:             packageSources,
		Resolving:           make(map[*types.Var]bool),
		Resolved:            make(map[*types.Var]channelResolution),
		ResolutionErrors:    make(map[*types.Var]error),
		UsedNames:           make(map[string]*types.Var),
		DiagnosticIDsIR:     make(map[*InstructionIR]uint32),
		DiagnosticSites:     make(map[uint32]string),
	}}
	result.FunctionsIR = append(result.FunctionsIR, module.Functions...)
	analysisByFunction := make(map[*FunctionIR]*functionAnalysis, len(analyses))
	for function, analysis := range analyses {
		if function != nil && analysis != nil {
			analysisByFunction[function] = analysis
		}
	}
	for _, function := range result.FunctionsIR {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpMakeChan || !result.localChannelHasSupportedUseIR(function, instruction) {
					continue
				}
				analysis := analysisByFunction[function]
				local, err := result.localResourceIR(function, instruction, analysis)
				if err != nil {
					pkg := function.Source
					if pkg == nil {
						return nil, wrapChannelCallPathIR(module, function, packageSources, sourcePackagePath, err)
					}
					return nil, wrapChannelCallPathIR(module, function, packageSources, sourcePackagePath,
						wrapSemanticError(pkg.Fset, instruction.Position, rejectProof, err))
				}
				result.ByLocalIR[instruction] = local
			}
		}
	}
	if err := result.validateLocalChannelBoundaries(); err != nil {
		return nil, err
	}

	needed, err := result.planIRChannelOperations(persistent)
	if err != nil {
		return nil, err
	}
	if err := result.validateLocalChannelCloses(); err != nil {
		return nil, err
	}
	if err := result.validateClosedLocalChannelReceives(); err != nil {
		return nil, err
	}
	if err := result.validateReadyLocalChannelOperations(); err != nil {
		return nil, err
	}
	if len(needed) != 0 && !supportsChannelSpinLock(programType) {
		for _, function := range result.FunctionsIR {
			if function == nil {
				continue
			}
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if selection, supported := result.SelectsIR[instruction]; supported && selectionHasBufferedChannel(selection) {
						return nil, channelSemanticError(function.Source, instruction.Position, rejectTarget, "buffered channel operations require an XDP or TC program because this target cannot use BPF spin locks")
					}
					if resolution := result.LengthsIR[instruction]; instruction.Call != nil && instruction.Call.Builtin == "len" && resolution.Resource != nil {
						return nil, channelSemanticError(function.Source, instruction.Position, rejectTarget, "len of a buffered channel requires an XDP or TC program because this target cannot use BPF spin locks")
					}
				}
			}
		}
	}

	globals := make([]*types.Var, 0, len(needed))
	for global := range needed {
		globals = append(globals, global)
	}
	sort.Slice(globals, func(i, j int) bool {
		return channelGlobalName(globals[i]) < channelGlobalName(globals[j])
	})
	identities := make(map[uint64]*types.Var, len(globals))
	for _, global := range globals {
		resolution := needed[global]
		resource, err := result.resourceFor(resolution.Resource)
		if err != nil {
			return nil, err
		}
		identity := channelIdentity(resolution.Resource.IdentityKey)
		if previous := identities[identity]; previous != nil && previous != global {
			pkg := packageSources[global.Pkg()]
			return nil, sourceError(pkg.Fset, global.Pos(), fmt.Sprintf("channel identity hash collides with %s", channelGlobalName(previous)))
		}
		identities[identity] = global
		resource.Identity = identity
		result.ByGlobal[global] = resource
	}
	canonical := func(resolution channelResolution) channelResolution {
		if resolution.Resource == nil {
			return resolution
		}
		if resource := result.ByGlobal[resolution.Resource.Global]; resource != nil {
			resolution.Resource = resource
		}
		return resolution
	}
	for global := range result.Resolved {
		result.Resolved[global] = canonical(result.Resolved[global])
	}
	for selectStmt, selection := range result.SelectsIR {
		for index := range selection.Cases {
			selection.Cases[index].Channel = canonical(selection.Cases[index].Channel)
		}
		result.SelectsIR[selectStmt] = selection
	}
	for call, resolution := range result.LengthsIR {
		result.LengthsIR[call] = canonical(resolution)
	}
	if err := result.assignDiagnosticIDs(); err != nil {
		return nil, err
	}

	for _, resource := range result.ByGlobal {
		name := resource.MapResource.Name
		if previous := resources[name]; previous.Name != "" {
			pkg := packageSources[resource.Global.Pkg()]
			return nil, sourceError(pkg.Fset, resource.Global.Pos(), fmt.Sprintf("generated channel map name %q conflicts with another map", name))
		}
		resources[name] = resource.MapResource
		mapSpecs[name] = &ebpf.MapSpec{
			Name:       name,
			Type:       ebpf.Array,
			KeySize:    4,
			ValueSize:  uint32(resource.MapResource.ValueSize),
			MaxEntries: 1,
			Flags:      channelMapReadOnlyUser,
			Key:        resource.MapResource.KeyBTF,
			Value:      resource.MapResource.ValueBTF,
		}
	}
	if len(result.DiagnosticIDsIR) != 0 {
		if previous := resources[channelDiagnosticsMap]; previous.Name != "" {
			return nil, FormatError("ruraq: generated channel diagnostic map name %q conflicts with another map", channelDiagnosticsMap)
		}
		first := result.ByGlobal[globals[0]]
		keyType := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
		valueType := &btf.Int{Name: "int32", Size: 4, Encoding: btf.Signed}
		resource := mapResource{
			Name:                   channelDiagnosticsMap,
			Kind:                   ebpf.Hash,
			Sizes:                  first.MapResource.Sizes,
			KeyType:                types.Typ[types.Uint32],
			ValueType:              types.Typ[types.Int32],
			KeySize:                4,
			ValueSize:              4,
			MaxEntries:             maxChannelDiagnostics,
			ChannelDiagnosticSites: maps.Clone(result.DiagnosticSites),
			KeyBTF:                 keyType,
			ValueBTF:               valueType,
		}
		result.DiagnosticMap = &resource
		resources[resource.Name] = resource
		mapSpecs[resource.Name] = &ebpf.MapSpec{
			Name:       resource.Name,
			Type:       ebpf.Hash,
			KeySize:    4,
			ValueSize:  4,
			MaxEntries: maxChannelDiagnostics,
			Key:        resource.KeyBTF,
			Value:      resource.ValueBTF,
		}
	}
	return result.channelCompilation, nil
}

// planIRChannelOperations discovers channel operations from the canonical MIR.
func (channels *channelPlanner) planIRChannelOperations(persistent *persistentResourcePlan) (map[*types.Var]channelResolution, error) {
	needed := make(map[*types.Var]channelResolution)
	for _, function := range channels.FunctionsIR {
		if function == nil {
			continue
		}
		pkg := function.Source
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				switch instruction.Operation {
				case IROpSelect:
					if instruction.Select == nil {
						continue
					}
					if instruction.Select.Blocking {
						err := channelSemanticError(pkg, instruction.Position, rejectRuntime,
							channelBlockingSelectDiagnosticIR(function, instruction, channels.channelCompilation))
						return nil, wrapChannelCallPathIR(channels.ModuleIR, function, channels.Sources, channels.SourcePath, err)
					}
					if PersistentHandlesIR(persistent, instruction) {
						continue
					}
					selection := channelSelect{HasDefault: true, Cases: make([]channelCase, 0, len(instruction.Select.States))}
					receiveIndex := 0
					valid := true
					for caseIndex, state := range instruction.Select.States {
						channelValue := function.Value(state.Chan)
						if channelValue == nil {
							valid = false
							break
						}
						resolution := channels.ResolveIR(function, state.Chan)
						if !resolution.Ok {
							if err := channels.globalResolutionErrorIR(function, state.Chan); err != nil {
								return nil, err
							}
							if edge, escapes := channels.localChannelArgumentToParameterIR(function, state.Chan); escapes {
								err := channelSemanticError(edge.Caller.Source, edge.CallSite.Position, rejectProof,
									"local channel identity cannot cross a function call; its backing is owned by the creating invocation")
								return nil, wrapChannelCallPathIR(channels.ModuleIR, edge.Caller, channels.Sources, channels.SourcePath, err)
							}
							err := channelSemanticError(pkg, state.Pos, rejectProof,
								channelAmbiguousIdentityDiagnosticIR(function, state.Chan, channels.channelCompilation))
							return nil, wrapChannelCallPathIR(channels.ModuleIR, function, channels.Sources, channels.SourcePath, err)
						}
						channelType, ok := channelTypeOf(channelValue.Type)
						if !ok {
							valid = false
							break
						}
						valueType := channelType.Elem()
						caseReceiveIndex := -1
						switch state.Dir {
						case types.SendOnly:
							sendValue := function.Value(state.Send)
							if sendValue == nil || !types.AssignableTo(sendValue.Type, valueType) {
								valid = false
							}
						case types.RecvOnly:
							caseReceiveIndex = receiveIndex
							receiveIndex++
						default:
							valid = false
						}
						if !valid {
							break
						}
						selection.Cases = append(selection.Cases, channelCase{
							Channel: resolution, State: state, Value: valueType,
							CaseIndex: caseIndex, ReceiveIndex: caseReceiveIndex,
						})
						if resolution.Resource != nil {
							needed[resolution.Resource.Global] = resolution
						}
					}
					if valid {
						channels.SelectsIR[instruction] = selection
					}

				case IROpCall:
					if instruction.Call == nil || instruction.Call.Builtin == "" || len(instruction.Call.Args) != 1 {
						continue
					}
					builtin := instruction.Call.Builtin
					argument := function.Value(instruction.Call.Args[0])
					if argument == nil {
						continue
					}
					if builtin == "close" && isChannelType(argument.Type) {
						resolution := channels.ResolveIR(function, argument.ID)
						if resolution.Local == nil {
							if pkg == nil {
								return nil, FormatError("close is supported only for a proven invocation-local buffered channel")
							}
							return nil, semanticError(pkg.Fset, instruction.Position, rejectRuntime, "close is supported only for a proven invocation-local buffered channel")
						}
						channels.CloseOpsIR[instruction] = resolution
						continue
					}
					if builtin != "len" && builtin != "cap" || !isChannelType(argument.Type) {
						continue
					}
					resolution := channels.ResolveIR(function, argument.ID)
					if !resolution.Ok {
						if err := channels.globalResolutionErrorIR(function, argument.ID); err != nil {
							return nil, err
						}
						continue
					}
					channels.LengthsIR[instruction] = resolution
					if builtin == "len" && resolution.Resource != nil {
						needed[resolution.Resource.Global] = resolution
					}
				}
			}
		}
	}
	return needed, nil
}

func (channels *channelPlanner) validateLocalChannelBoundaries() error {
	for _, function := range channels.FunctionsIR {
		if function == nil {
			continue
		}
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				localUseError := func(id ValueID, position token.Pos, boundary string) error {
					value := function.Value(id)
					if value == nil || !isChannelType(value.Type) {
						return nil
					}
					resolution := channels.ResolveIR(function, id)
					if resolution.Local == nil {
						return nil
					}
					if !position.IsValid() && resolution.Local.IrMake != nil {
						position = resolution.Local.IrMake.Position
					}
					return channelSemanticError(function.Source, position, rejectProof, "local channel identity cannot cross "+boundary+"; its backing is owned by the creating invocation")
				}
				checkArguments := func(arguments []ValueID, boundary string) error {
					for _, argument := range arguments {
						if err := localUseError(argument, instruction.Position, boundary); err != nil {
							return err
						}
					}
					return nil
				}
				switch instruction.Operation {
				case IROpCall:
					if instruction.Call == nil {
						continue
					}
					if instruction.Call.Builtin == "len" || instruction.Call.Builtin == "cap" || instruction.Call.Builtin == "close" {
						continue
					}
					if err := checkArguments(instruction.Call.Args, "a function call"); err != nil {
						return err
					}
				case IROpGo:
					if instruction.Call != nil {
						if err := checkArguments(instruction.Call.Args, "an asynchronous callback"); err != nil {
							return err
						}
					}
				case IROpDefer:
					if instruction.Call != nil {
						if err := checkArguments(instruction.Call.Args, "a deferred call"); err != nil {
							return err
						}
					}
				case IROpReturn:
					if err := checkArguments(instruction.Args, "a return value"); err != nil {
						return err
					}
				case IROpStore:
					if len(instruction.Args) != 2 {
						continue
					}
					value := function.Value(instruction.Args[1])
					if value == nil || !isChannelType(value.Type) || channels.ResolveIR(function, value.ID).Local == nil {
						continue
					}
					address := function.Value(instruction.Args[0])
					allocation := (*InstructionIR)(nil)
					if address != nil {
						allocation = address.Def
					}
					if allocation == nil || allocation.Operation != IROpAlloc || allocation.Heap || allocation.Block == nil || allocation.Block.Function != function {
						return channelSemanticError(function.Source, instruction.Position, rejectProof, "local channel identity may only be copied into a nonescaping local channel variable")
					}
				case IROpMakeClosure:
					if len(instruction.Args) > 1 {
						if err := checkArguments(instruction.Args[1:], "a closure capture"); err != nil {
							return err
						}
					}
				case IROpMakeInterface:
					if len(instruction.Args) == 1 {
						if err := localUseError(instruction.Args[0], instruction.Position, "an interface value"); err != nil {
							return err
						}
					}
				}
			}
		}
	}
	return nil
}

func (channels *channelPlanner) validateLocalChannelCloses() error {
	closeByChannel := make(map[*localChannelResource]*InstructionIR)
	for call, resolution := range channels.CloseOpsIR {
		var pkg *SourcePackage
		if call.Block != nil && call.Block.Function != nil {
			pkg = call.Block.Function.Source
		}
		if resolution.Nil || resolution.Local == nil {
			return channelSemanticError(pkg, call.Position, rejectRuntime, "closing a nil or non-local channel requires Go panic/runtime semantics")
		}
		if call.Block != nil && blockHasCycleIR(call.Block, call.Block.Function.Blocks) {
			return channelSemanticError(pkg, call.Position, rejectProof, "local channel close may execute more than once through a loop")
		}
		if previous := closeByChannel[resolution.Local]; previous != nil {
			return channelSemanticError(pkg, call.Position, rejectRuntime, "multiple close sites for one local channel require Go panic/recovery semantics")
		}
		closeByChannel[resolution.Local] = call
	}
	for selectStmt, selection := range channels.SelectsIR {
		for _, communication := range selection.Cases {
			if communication.State.Dir != types.SendOnly || communication.Channel.Local == nil {
				continue
			}
			closeCall := closeByChannel[communication.Channel.Local]
			if closeCall == nil {
				continue
			}
			beforeClose := instructionIRDominates(selectStmt, closeCall)
			if !beforeClose {
				return channelSemanticError(selectStmt.Block.Function.Source, closeCall.Position, rejectRuntime, "a send select may run after close and requires Go panic/recovery semantics")
			}
		}
	}
	return nil
}

func channelSemanticError(pkg *SourcePackage, position token.Pos, reason rejectionReason, message string) error {
	if pkg != nil && pkg.Fset != nil {
		return semanticError(pkg.Fset, position, reason, message)
	}
	return FormatError("ruraq: %v: %s", reason, message)
}

func instructionIRDominates(dominator, instruction *InstructionIR) bool {
	if dominator == nil || instruction == nil || dominator.Block == nil || instruction.Block == nil || dominator.Block.Function != instruction.Block.Function {
		return false
	}
	if dominator.Block == instruction.Block {
		return instructionIRPrecedes(dominator, instruction)
	}
	return dominator.Block.Dominates(instruction.Block)
}

// validateClosedLocalChannelReceives admits a receive only when one proven
// close dominates it. The receive can then drain the bounded local buffer and
// observe the closed, empty state without suspending the BPF invocation.
func (channels *channelPlanner) validateClosedLocalChannelReceives() error {
	closeByChannel := make(map[*localChannelResource]*InstructionIR, len(channels.CloseOpsIR))
	for call, resolution := range channels.CloseOpsIR {
		if resolution.Local != nil {
			closeByChannel[resolution.Local] = call
		}
	}
	for _, function := range channels.FunctionsIR {
		if function == nil {
			continue
		}
		pkg := function.Source
		if pkg != nil && pkg.TypesInfo != nil {
			var rangeErrorPos token.Pos
			if syntax := function.Syntax; syntax != nil {
				ast.Inspect(syntax, func(node ast.Node) bool {
					rangeStmt, ok := node.(*ast.RangeStmt)
					if !ok {
						return true
					}
					if isChannelType(pkg.TypesInfo.TypeOf(rangeStmt.X)) {
						var receive *InstructionIR
						for _, block := range function.Blocks {
							for _, instruction := range block.Instructions {
								if instruction.Operation == IROpUnOp && instruction.Token == token.ARROW && instruction.CommaOk && instruction.Position == rangeStmt.For {
									receive = instruction
									break
								}
							}
							if receive != nil {
								break
							}
						}
						resolution := channelResolution{}
						var closeCall *InstructionIR
						if receive != nil {
							if len(receive.Args) == 1 {
								resolution = channels.ResolveIR(function, receive.Args[0])
							}
							if resolution.Local != nil {
								closeCall = closeByChannel[resolution.Local]
							}
						}
						if receive != nil && len(receive.Args) == 1 {
							if global := globalIRFromValue(function, receive.Args[0], make(map[ValueID]bool)); global != nil && global.NativeMapKind == ebpf.UserRingbuf {
								if rangeHasEnclosingLoop(syntax, rangeStmt) {
									rangeErrorPos = rangeStmt.For
									return false
								}
								channels.UserRingBufRangesIR[receive] = global.Name
								return true
							}
						}
						if receive == nil || resolution.Local == nil || closeCall == nil || !instructionIRDominates(closeCall, receive) {
							rangeErrorPos = rangeStmt.For
							return false
						}
						if rangeHasEnclosingLoop(syntax, rangeStmt) {
							rangeErrorPos = rangeStmt.For
							return false
						}
						channels.RangeReceivesIR[receive] = resolution
					}
					return true
				})
			}
			if rangeErrorPos.IsValid() {
				return channelSemanticError(pkg, rangeErrorPos, rejectRuntime, "range over channels requires a single-pass invocation-local buffered channel closed before iteration")
			}
		}
		for _, block := range function.Blocks {
			for _, receive := range block.Instructions {
				if receive.Operation != IROpUnOp || receive.Token != token.ARROW || len(receive.Args) != 1 {
					continue
				}
				channelValue := function.Value(receive.Args[0])
				if channelValue == nil || !isChannelType(channelValue.Type) {
					continue
				}
				resolution := channels.ResolveIR(function, receive.Args[0])
				if !resolution.Ok || resolution.Local == nil {
					continue
				}
				closeCall := closeByChannel[resolution.Local]
				if closeCall != nil && instructionIRDominates(closeCall, receive) {
					channels.ClosedReceivesIR[receive] = resolution
				}
			}
		}
	}
	return nil
}

// validateReadyLocalChannelOperations proves a linear queue state for direct
// operations on an invocation-local channel. The proof is deliberately narrow:
// all sends, receives, and close operations for a channel must execute in one
// non-looping block, and that channel must not also participate in select or a
// channel range. This admits only operations whose readiness is statically
// certain on every path reaching them.
func (channels *channelPlanner) validateReadyLocalChannelOperations() error {
	type operation struct {
		instruction *InstructionIR
		position    int
	}
	for _, function := range channels.FunctionsIR {
		if function == nil {
			continue
		}
		operations := make(map[*localChannelResource][]operation)
		selectUses := make(map[*localChannelResource]token.Pos)
		rangeUses := make(map[*localChannelResource]token.Pos)
		closeCalls := make(map[*localChannelResource]*InstructionIR)
		for _, block := range function.Blocks {
			for position, instruction := range block.Instructions {
				switch instruction.Operation {
				case IROpSend:
					if len(instruction.Args) != 2 {
						continue
					}
					resolution := channels.ResolveIR(function, instruction.Args[0])
					if resolution.Local != nil {
						operations[resolution.Local] = append(operations[resolution.Local], operation{instruction: instruction, position: position})
					}
				case IROpUnOp:
					if instruction.Token != token.ARROW || len(instruction.Args) != 1 {
						continue
					}
					channelValue := function.Value(instruction.Args[0])
					if channelValue == nil || !isChannelType(channelValue.Type) {
						continue
					}
					resolution := channels.ResolveIR(function, instruction.Args[0])
					if resolution.Local == nil {
						continue
					}
					if channels.RangeReceivesIR[instruction].Ok {
						rangeUses[resolution.Local] = instruction.Position
						continue
					}
					operations[resolution.Local] = append(operations[resolution.Local], operation{instruction: instruction, position: position})
				case IROpSelect:
					selection := channels.SelectsIR[instruction]
					for _, communication := range selection.Cases {
						if communication.Channel.Local != nil {
							selectUses[communication.Channel.Local] = instruction.Position
						}
					}
				case IROpCall:
					if resolution := channels.CloseOpsIR[instruction]; resolution.Local != nil {
						closeCalls[resolution.Local] = instruction
					}
				}
			}
		}

		for local, channelOperations := range operations {
			pkg := function.Source
			if selectPos, ok := selectUses[local]; ok {
				return channelSemanticError(pkg, selectPos, rejectProof, "direct channel operations cannot share a channel with select because readiness is not statically fixed")
			}
			if rangePos, ok := rangeUses[local]; ok {
				return channelSemanticError(pkg, rangePos, rejectProof, "direct channel operations cannot share a channel with range because occupancy is not statically fixed")
			}
			block := channelOperations[0].instruction.Block
			if block == nil || blockHasCycleIR(block, function.Blocks) {
				return channelSemanticError(pkg, channelOperations[0].instruction.Position, rejectProof, "direct channel operations require a non-looping occupancy proof")
			}
			for _, operation := range channelOperations {
				if operation.instruction.Block != block || local.IrMake == nil || !instructionIRDominates(local.IrMake, operation.instruction) {
					return channelSemanticError(pkg, operation.instruction.Position, rejectProof, "direct channel operations require one dominating allocation and a single linear control-flow block")
				}
			}
			closeCall := closeCalls[local]
			if closeCall != nil && closeCall.Block != block {
				return channelSemanticError(pkg, closeCall.Position, rejectProof, "direct channel operations and close must share one linear control-flow block")
			}

			if local.Minimum == 0 {
				return channelSemanticError(pkg, channelOperations[0].instruction.Position, rejectProof, "direct channel operations require a proven positive buffered capacity")
			}
			queued := uint32(0)
			closed := false
			for _, instruction := range block.Instructions {
				if channels.CloseOpsIR[instruction].Local == local {
					closed = true
				}
				switch instruction.Operation {
				case IROpSend:
					if len(instruction.Args) != 2 {
						continue
					}
					resolution := channels.ResolveIR(function, instruction.Args[0])
					if resolution.Local != local {
						continue
					}
					if closed {
						if _, supported := planClosedChannelSendRecoveryIR(function, function.Blocks, instruction); !supported {
							return channelSemanticError(pkg, instruction.Position, rejectRuntime, "send to a closed channel requires one statically proven recovery defer that updates a named scalar result")
						}
						resolution := channelResolution{Local: local, Ok: true}
						channels.PanicSendsIR[instruction] = resolution
						continue
					}
					if queued >= local.Minimum {
						return channelSemanticError(pkg, instruction.Position, rejectRuntime, channelBlockingDiagnosticIR(
							"send", function, instruction.Args[0], channels.channelCompilation,
							"a local buffered channel has proven free capacity",
							"free capacity is not proven on every reachable path",
						))
					}
					resolution = channelResolution{Local: local, Ok: true}
					channels.ReadySendsIR[instruction] = resolution
					queued++
				case IROpUnOp:
					if instruction.Token != token.ARROW || len(instruction.Args) != 1 {
						continue
					}
					channelValue := function.Value(instruction.Args[0])
					if channelValue == nil || !isChannelType(channelValue.Type) {
						continue
					}
					resolution := channels.ResolveIR(function, instruction.Args[0])
					if resolution.Local != local || channels.RangeReceivesIR[instruction].Ok {
						continue
					}
					if queued != 0 {
						resolution = channelResolution{Local: local, Ok: true}
						channels.ReadyReceivesIR[instruction] = resolution
						queued--
						continue
					}
					if !closed {
						return channelSemanticError(pkg, instruction.Position, rejectRuntime, channelBlockingDiagnosticIR(
							"receive", function, instruction.Args[0], channels.channelCompilation,
							"a local buffered channel has proven queued data or closed state",
							"queued data or closed state is not proven on every reachable path",
						))
					}
					resolution = channelResolution{Local: local, Ok: true}
					channels.ClosedReceivesIR[instruction] = resolution
				}
			}
		}
	}
	return nil
}

func rangeHasEnclosingLoop(root ast.Node, target *ast.RangeStmt) bool {
	var ancestors []ast.Node
	var repeated bool
	ast.Inspect(root, func(node ast.Node) bool {
		if node == nil {
			if len(ancestors) != 0 {
				ancestors = ancestors[:len(ancestors)-1]
			}
			return true
		}
		if node == target {
			for _, ancestor := range ancestors {
				switch ancestor.(type) {
				case *ast.ForStmt, *ast.RangeStmt:
					repeated = true
					return false
				}
			}
			return false
		}
		ancestors = append(ancestors, node)
		return !repeated
	})
	return repeated
}

func (channels *channelPlanner) localChannelHasSupportedUseIR(function *FunctionIR, allocation *InstructionIR) bool {
	if function == nil || allocation == nil || allocation.Operation != IROpMakeChan {
		return false
	}
	worklist := []ValueID{allocation.ID}
	seen := make(map[ValueID]bool)
	for len(worklist) != 0 {
		id := worklist[len(worklist)-1]
		worklist = worklist[:len(worklist)-1]
		value := function.Value(id)
		if value == nil || seen[id] {
			continue
		}
		seen[id] = true
		for _, instruction := range value.Users {
			switch instruction.Operation {
			case IROpSelect:
				if instruction.Select == nil {
					continue
				}
				for _, state := range instruction.Select.States {
					if state.Chan == id {
						return true
					}
				}
			case IROpCall:
				if instruction.Call == nil {
					continue
				}
				if instruction.Call.Builtin != "len" && instruction.Call.Builtin != "cap" && instruction.Call.Builtin != "close" {
					for _, argument := range instruction.Call.Args {
						if argument == id {
							return true
						}
					}
					continue
				}
				for _, argument := range instruction.Call.Args {
					if argument == id {
						return true
					}
				}
			case IROpMakeInterface:
				if len(instruction.Args) == 1 && instruction.Args[0] == id {
					return true
				}
			case IROpUnOp:
				if instruction.Token == token.ARROW && len(instruction.Args) == 1 && instruction.Args[0] == id {
					return true
				}
				if instruction.Token == token.MUL {
					worklist = append(worklist, instruction.ID)
				}
			case IROpSend:
				if len(instruction.Args) != 0 && instruction.Args[0] == id {
					return true
				}
			case IROpStore:
				if len(instruction.Args) == 2 && instruction.Args[1] == id {
					worklist = append(worklist, instruction.Args[0])
				}
			case IROpPhi, IROpChangeType, IROpConvert, IROpMultiConvert:
				worklist = append(worklist, instruction.ID)
			}
		}
	}
	return false
}

func (channels *channelPlanner) assignDiagnosticIDs() error {
	type diagnosticSite struct {
		instruction *InstructionIR
		key         string
	}
	var sites []diagnosticSite
	for selectStmt, selection := range channels.SelectsIR {
		if !selectionHasPersistentChannel(selection) {
			continue
		}
		sites = append(sites, diagnosticSite{
			instruction: selectStmt,
			key:         channelDiagnosticSiteKeyIR(selectStmt),
		})
	}
	for call, resolution := range channels.LengthsIR {
		if call.Call == nil || call.Call.Builtin != "len" || resolution.Resource == nil {
			continue
		}
		sites = append(sites, diagnosticSite{
			instruction: call,
			key:         channelDiagnosticSiteKeyIR(call),
		})
	}
	sort.Slice(sites, func(i, j int) bool { return sites[i].key < sites[j].key })
	if len(sites) > maxChannelDiagnostics {
		return FormatError("ruraq: channel diagnostics require %d entries; the target limit is %d", len(sites), maxChannelDiagnostics)
	}
	ids := make(map[uint32]string, len(sites))
	for _, site := range sites {
		hash := fnv.New32a()
		_, _ = hash.Write([]byte(site.key))
		id := hash.Sum32()
		if previous, exists := ids[id]; exists && previous != site.key {
			var pkg *SourcePackage
			if site.instruction.Block != nil && site.instruction.Block.Function != nil {
				pkg = site.instruction.Block.Function.Source
			}
			if pkg == nil {
				return FormatError("ruraq: channel diagnostic identity collides with %s", previous)
			}
			return sourceError(pkg.Fset, site.instruction.Position, fmt.Sprintf("channel diagnostic identity collides with %s", previous))
		}
		ids[id] = site.key
		channels.DiagnosticIDsIR[site.instruction] = id
		channels.DiagnosticSites[id] = site.key
	}
	return nil
}

func channelDiagnosticSiteKeyIR(instruction *InstructionIR) string {
	if instruction == nil || instruction.Block == nil || instruction.Block.Function == nil {
		return "unknown-channel-operation"
	}
	function := instruction.Block.Function
	if function.Source == nil || function.Source.Fset == nil {
		return fmt.Sprintf("%s:%d", function.RelName, instruction.Position)
	}
	location := function.Source.Fset.Position(instruction.Position)
	return fmt.Sprintf("%s.%s:%s:%09d", function.PkgPath, function.Signature.String(), filepath.Base(location.Filename), location.Offset)
}

func supportsChannelSpinLock(programType ebpf.ProgramType) bool {
	return programType == ebpf.XDP || programType == ebpf.SchedCLS
}

func supportsMapSpinLock(programType ebpf.ProgramType) bool {
	switch programType {
	case ebpf.CGroupDevice, ebpf.CGroupSKB, ebpf.CGroupSock, ebpf.CGroupSockopt,
		ebpf.CGroupSockAddr, ebpf.CGroupSysctl, ebpf.FlowDissector, ebpf.LSM,
		ebpf.LWTIn, ebpf.LWTOut, ebpf.LWTXmit, ebpf.LWTSeg6Local,
		ebpf.Netfilter, ebpf.SchedACT, ebpf.SchedCLS, ebpf.SkLookup,
		ebpf.SkMsg, ebpf.SkReuseport, ebpf.SkSKB, ebpf.SockOps,
		ebpf.StructOps, ebpf.Syscall, ebpf.Tracing, ebpf.XDP:
		return true
	default:
		return false
	}
}

func selectionHasBufferedChannel(selection channelSelect) bool {
	for _, communication := range selection.Cases {
		if communication.Channel.Resource != nil || communication.Channel.Local != nil {
			return true
		}
	}
	return false
}

func selectionHasPersistentChannel(selection channelSelect) bool {
	for _, communication := range selection.Cases {
		if communication.Channel.Resource != nil {
			return true
		}
	}
	return false
}

func channelResolutionCapacity(resolution channelResolution) uint32 {
	if resolution.Resource != nil {
		return resolution.Resource.Capacity
	}
	if resolution.Local != nil {
		return resolution.Local.Capacity
	}
	return 0
}

func channelResolutionElement(resolution channelResolution) (types.Type, int, int) {
	if resolution.Resource != nil {
		return resolution.Resource.Element, resolution.Resource.ElementSize, resolution.Resource.ElementAlign
	}
	if resolution.Local != nil {
		return resolution.Local.Element, resolution.Local.ElementSize, resolution.Local.ElementAlign
	}
	return nil, 0, 0
}

func (channels *channelPlanner) indexDeclarations(typesPackage *types.Package) {
	if typesPackage == nil || channels.IndexedPackages[typesPackage] {
		return
	}
	channels.IndexedPackages[typesPackage] = true
	pkg := channels.Sources[typesPackage]
	if pkg == nil || pkg.TypesInfo == nil {
		return
	}
	for _, file := range pkg.Syntax {
		for _, declaration := range file.Decls {
			group, ok := declaration.(*ast.GenDecl)
			if !ok || group.Tok != token.VAR {
				continue
			}
			for _, specification := range group.Specs {
				valueSpec, ok := specification.(*ast.ValueSpec)
				if !ok {
					continue
				}
				for index, name := range valueSpec.Names {
					object, ok := pkg.TypesInfo.Defs[name].(*types.Var)
					if !ok {
						continue
					}
					if _, ok := channelTypeOf(object.Type()); !ok {
						continue
					}
					var initializer ast.Expr
					if len(valueSpec.Values) == len(valueSpec.Names) {
						initializer = valueSpec.Values[index]
					} else if len(valueSpec.Values) == 1 && len(valueSpec.Names) == 1 {
						initializer = valueSpec.Values[0]
					} else if len(valueSpec.Values) != 0 {
						initializer = valueSpec.Values[0]
					}
					channels.Decls[object] = channelDeclaration{Object: object, Initializer: initializer, Pkg: pkg}
				}
			}
		}
		ast.Inspect(file, func(node ast.Node) bool {
			switch node := node.(type) {
			case *ast.AssignStmt:
				for _, left := range node.Lhs {
					channels.recordChannelMutation(pkg, left)
				}
			case *ast.RangeStmt:
				if node.Tok == token.ASSIGN {
					channels.recordChannelMutation(pkg, node.Key)
					channels.recordChannelMutation(pkg, node.Value)
				}
			case *ast.UnaryExpr:
				if node.Op == token.AND {
					channels.recordChannelMutation(pkg, node.X)
				}
			}
			return true
		})
	}
}

func (channels *channelPlanner) recordChannelMutation(pkg *SourcePackage, expression ast.Expr) {
	object := channelGlobalObject(pkg, expression)
	if object == nil {
		return
	}
	if _, exists := channels.Mutations[object]; exists {
		return
	}
	channels.Mutations[object] = channelMutation{Pkg: pkg, Pos: expression.Pos()}
}

func channelGlobalObject(pkg *SourcePackage, expression ast.Expr) *types.Var {
	if pkg == nil || pkg.TypesInfo == nil || expression == nil {
		return nil
	}
	var object types.Object
	switch expression := unparen(expression).(type) {
	case *ast.Ident:
		object = pkg.TypesInfo.Uses[expression]
		if object == nil {
			object = pkg.TypesInfo.Defs[expression]
		}
	case *ast.SelectorExpr:
		object = pkg.TypesInfo.Uses[expression.Sel]
	}
	variable, ok := object.(*types.Var)
	if !ok || variable.Pkg() == nil || variable.Parent() != variable.Pkg().Scope() || !isChannelType(variable.Type()) {
		return nil
	}
	return variable
}

func (channels *channelPlanner) ResolveIR(function *FunctionIR, value ValueID) channelResolution {
	return channels.resolveIRValue(function, value, make(map[*ValueIR]bool))
}

// resolveIRValue follows channel identity through the sealed function IR. It
// keeps lowering independent of the frontend value table and covers constants,
// globals, conversions, phi nodes, local slots, calls, and parameters.
func (channels *channelPlanner) resolveIRValue(function *FunctionIR, id ValueID, visiting map[*ValueIR]bool) channelResolution {
	if function == nil {
		return channelResolution{}
	}
	value := function.Value(id)
	if value == nil || visiting[value] || !isChannelType(value.Type) {
		return channelResolution{}
	}
	visiting[value] = true
	defer delete(visiting, value)

	switch value.Kind {
	case ValConst:
		if value.IsNil() {
			return channelResolution{Nil: true, Ok: true}
		}
	case ValGlobal:
		if value.Global != nil {
			return channels.resolveGlobal(value.Global.Object, make(map[*types.Var]bool))
		}
	case ValParam:
		return channels.resolveIRParameter(function, value, visiting)
	case ValInstr:
		instruction := value.Def
		if instruction == nil {
			return channelResolution{}
		}
		switch instruction.Operation {
		case IROpMakeChan:
			if local := channels.ByLocalIR[instruction]; local != nil {
				return channelResolution{Local: local, Ok: true}
			}
		case IROpChangeType, IROpConvert, IROpMultiConvert:
			if len(instruction.Args) == 1 {
				return channels.resolveIRValue(function, instruction.Args[0], visiting)
			}
		case IROpPhi:
			var resolved channelResolution
			found := false
			for _, edge := range instruction.PhiEdges {
				if edge.Value == instruction.ID {
					continue
				}
				candidate := channels.resolveIRValue(function, edge.Value, visiting)
				if !candidate.Ok || found && !sameChannelResolution(resolved, candidate) {
					return channelResolution{}
				}
				resolved, found = candidate, true
			}
			if found {
				return resolved
			}
		case IROpUnOp:
			if instruction.Token == token.MUL && len(instruction.Args) == 1 {
				return channels.resolveIRLoad(function, instruction, instruction.Args[0], visiting)
			}
		case IROpCall:
			return channels.resolveIRCallResult(instruction, visiting)
		}
	}
	return channelResolution{}
}

func (channels *channelPlanner) resolveIRLoad(function *FunctionIR, load *InstructionIR, addressID ValueID, visiting map[*ValueIR]bool) channelResolution {
	address := function.Value(addressID)
	if address == nil {
		return channelResolution{}
	}
	if address.Kind == ValGlobal && address.Global != nil {
		return channels.resolveGlobal(address.Global.Object, make(map[*types.Var]bool))
	}
	allocation := address.Def
	if allocation == nil || allocation.Operation != IROpAlloc || allocation.Heap || allocation.Block == nil {
		return channelResolution{}
	}
	var store *InstructionIR
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpStore || len(instruction.Args) != 2 || instruction.Args[0] != addressID {
				continue
			}
			if store != nil {
				return channelResolution{}
			}
			store = instruction
		}
	}
	if store == nil {
		return channelResolution{Nil: true, Ok: true}
	}
	if store.Block != load.Block || !instructionIRPrecedes(store, load) {
		return channelResolution{}
	}
	return channels.resolveIRValue(function, store.Args[1], visiting)
}

func instructionIRPrecedes(left, right *InstructionIR) bool {
	if left == nil || right == nil || left.Block == nil || left.Block != right.Block {
		return false
	}
	seenLeft := false
	for _, instruction := range left.Block.Instructions {
		if instruction == left {
			seenLeft = true
			continue
		}
		if instruction == right {
			return seenLeft
		}
	}
	return false
}

func (channels *channelPlanner) resolveIRParameter(function *FunctionIR, parameter *ValueIR, visiting map[*ValueIR]bool) channelResolution {
	index := -1
	for candidate, id := range function.Params {
		if id == parameter.ID {
			index = candidate
			break
		}
	}
	if index < 0 {
		return channelResolution{}
	}
	var resolved channelResolution
	found := false
	for _, caller := range channels.FunctionsIR {
		for _, edge := range caller.Calls {
			if edge.Callee != function || edge.CallSite == nil || edge.CallSite.Call == nil {
				continue
			}
			arguments := edge.CallSite.Call.Args
			if index >= len(arguments) {
				return channelResolution{}
			}
			candidate := channels.resolveIRValue(caller, arguments[index], visiting)
			if !candidate.Ok || candidate.Local != nil || found && !sameChannelResolution(resolved, candidate) {
				return channelResolution{}
			}
			resolved, found = candidate, true
		}
	}
	if found {
		return resolved
	}
	return channelResolution{}
}

func (channels *channelPlanner) localChannelArgumentToParameterIR(function *FunctionIR, parameterID ValueID) (*CallEdgeIR, bool) {
	if function == nil {
		return nil, false
	}
	index := -1
	for candidate, id := range function.Params {
		if id == parameterID {
			index = candidate
			break
		}
	}
	if index < 0 {
		return nil, false
	}
	for _, edge := range channels.ModuleIR.CallEdges {
		if edge == nil || edge.Callee != function || edge.Caller == nil || edge.CallSite == nil || index >= len(edge.Arguments) {
			continue
		}
		resolution := channels.ResolveIR(edge.Caller, edge.Arguments[index])
		if resolution.Ok && resolution.Local != nil {
			return edge, true
		}
	}
	return nil, false
}

func (channels *channelPlanner) resolveIRCallResult(call *InstructionIR, visiting map[*ValueIR]bool) channelResolution {
	if call == nil || call.Call == nil || call.Call.StaticCallee == nil {
		return channelResolution{}
	}
	callee := call.Call.StaticCallee
	var resolved channelResolution
	found := false
	for _, block := range callee.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpReturn || len(instruction.Args) != 1 {
				continue
			}
			candidate := channels.resolveIRValue(callee, instruction.Args[0], visiting)
			if !candidate.Ok || candidate.Local != nil || found && !sameChannelResolution(resolved, candidate) {
				return channelResolution{}
			}
			resolved, found = candidate, true
		}
	}
	if found {
		return resolved
	}
	return channelResolution{}
}

func (channels *channelPlanner) resolveGlobal(object *types.Var, visiting map[*types.Var]bool) channelResolution {
	if cached, ok := channels.Resolved[object]; ok {
		return cached
	}
	if visiting[object] || channels.Resolving[object] {
		return channelResolution{}
	}
	channels.indexDeclarations(object.Pkg())
	declaration, ok := channels.Decls[object]
	if !ok || declaration.Pkg == nil {
		return channelResolution{}
	}
	visiting[object] = true
	channels.Resolving[object] = true
	defer delete(visiting, object)
	defer delete(channels.Resolving, object)
	if mutation, mutated := channels.Mutations[object]; mutated {
		channels.ResolutionErrors[object] = sourceError(
			mutation.Pkg.Fset,
			mutation.Pos,
			"ruraq: channel global mutation is unsupported because package initialization and later assignments are not modeled",
		)
		channels.Resolved[object] = channelResolution{}
		return channelResolution{}
	}

	resolution, err := channels.resolveGlobalInitializer(declaration)
	if err != nil {
		channels.ResolutionErrors[object] = err
		channels.Resolved[object] = channelResolution{}
		return channelResolution{}
	}
	channels.Resolved[object] = resolution
	return resolution
}

func (channels *channelPlanner) globalResolutionErrorIR(function *FunctionIR, id ValueID) error {
	if function == nil {
		return nil
	}
	value := function.Value(id)
	if value == nil {
		return nil
	}
	var object *types.Var
	if value.Kind == ValGlobal && value.Global != nil {
		object = value.Global.Object
	} else if value.Kind == ValInstr && value.Def != nil && value.Def.Operation == IROpUnOp && value.Def.Token == token.MUL && len(value.Def.Args) == 1 {
		address := function.Value(value.Def.Args[0])
		if address != nil && address.Kind == ValGlobal && address.Global != nil {
			object = address.Global.Object
		}
	}
	if object == nil {
		return nil
	}
	channels.resolveGlobal(object, make(map[*types.Var]bool))
	return channels.ResolutionErrors[object]
}

func (channels *channelPlanner) resolveGlobalInitializer(declaration channelDeclaration) (channelResolution, error) {
	initializer := unparen(declaration.Initializer)
	if initializer == nil || declaration.Pkg.TypesInfo.Types[initializer].IsNil() || isNilChannelExpression(initializer) {
		return channelResolution{Nil: true, Ok: true}, nil
	}
	switch initializer := initializer.(type) {
	case *ast.CallExpr:
		builtin, ok := declaration.Pkg.TypesInfo.Uses[identifierOf(initializer.Fun)].(*types.Builtin)
		if !ok || builtin.Name() != "make" || len(initializer.Args) != 2 {
			return channelResolution{}, channelGlobalError(declaration, "channel global must be initialized by make(chan T, positiveConstant) or another channel global")
		}
		channelType, ok := channelTypeOf(declaration.Object.Type())
		if !ok {
			return channelResolution{}, channelGlobalError(declaration, "channel global has an invalid channel type")
		}
		capacityValue := declaration.Pkg.TypesInfo.Types[initializer.Args[1]].Value
		if capacityValue == nil || capacityValue.Kind() != constant.Int {
			return channelResolution{}, channelGlobalError(declaration, "channel capacity must be a positive compile-time integer constant")
		}
		capacity, ok := constant.Uint64Val(capacityValue)
		if !ok || capacity == 0 || capacity > math.MaxInt32 {
			return channelResolution{}, channelGlobalError(declaration, "channel capacity must be a positive integer no larger than 2147483647")
		}
		element := channelType.Elem()
		if !isMemoryType(element) {
			return channelResolution{}, channelGlobalError(declaration, "channel elements must be fixed-size values without pointers, slices, maps, interfaces, or channels")
		}
		sizes := declaration.Pkg.TypesSizes
		elementSize, elementAlign := int(sizes.Sizeof(element)), int(sizes.Alignof(element))
		if elementSize < 0 || elementAlign <= 0 || elementAlign > 8 || elementSize > math.MaxInt16 || capacity > uint64((maxChannelBufferBytes-channelSlotsOffset)/max(1, elementSize)) {
			return channelResolution{}, channelGlobalError(declaration, "channel buffer layout exceeds the supported BPF map value size or alignment")
		}
		resource, err := channels.makeResource(declaration.Object, uint32(capacity), element, elementSize, elementAlign, sizes)
		if err != nil {
			return channelResolution{}, channelGlobalError(declaration, err.Error())
		}
		return channelResolution{Resource: resource, Ok: true}, nil
	case *ast.Ident, *ast.SelectorExpr:
		object := channelGlobalObject(declaration.Pkg, initializer)
		if object == nil {
			return channelResolution{}, channelGlobalError(declaration, "channel global initializer is not a static channel alias")
		}
		resolution := channels.resolveGlobal(object, make(map[*types.Var]bool))
		if !resolution.Ok {
			return channelResolution{}, channelGlobalError(declaration, "channel global alias does not resolve to one static buffered allocation")
		}
		return resolution, nil
	default:
		return channelResolution{}, channelGlobalError(declaration, "channel global must be initialized by make(chan T, positiveConstant), nil, or another channel global")
	}
}

func sameChannelResolution(left, right channelResolution) bool {
	if !left.Ok || !right.Ok || left.Nil != right.Nil {
		return false
	}
	if left.Nil {
		return true
	}
	if left.Resource != nil || right.Resource != nil {
		return left.Resource != nil && right.Resource != nil && left.Resource.Global == right.Resource.Global
	}
	return left.Local != nil && left.Local == right.Local
}

func (channels *channelPlanner) localResourceIR(function *FunctionIR, irMake *InstructionIR, analysis *functionAnalysis) (*localChannelResource, error) {
	if function == nil || irMake == nil || irMake.Operation != IROpMakeChan || irMake.Block == nil || irMake.Block.Function != function {
		return nil, FormatError("local channel allocation has no function-local IR identity")
	}
	if blockHasCycleIR(irMake.Block, function.Blocks) {
		return nil, FormatError("local channel allocation is repeated by a loop and requires a per-iteration identity plan")
	}
	channelType, ok := channelTypeOf(irMake.Type)
	if !ok {
		return nil, FormatError("local channel allocation has an invalid channel type")
	}
	if len(irMake.Args) != 1 || irMake.Args[0] == NoValue {
		return nil, FormatError("make chan without a positive buffer capacity is unbuffered and unsupported")
	}
	capacityValue := function.Value(irMake.Args[0])
	if capacityValue == nil {
		return nil, FormatError("local buffered channel capacity has no IR value")
	}
	capacity, isConstant := int64(0), false
	if capacityValue.Kind == ValConst && capacityValue.Const != nil {
		capacity, isConstant = constant.Int64Val(constant.ToInt(capacityValue.Const))
	}
	if isConstant && capacity <= 0 {
		return nil, FormatError("make chan without a positive buffer capacity is unbuffered and unsupported")
	}
	minimum := capacity
	dynamic := false
	if !isConstant {
		if analysis == nil || analysis.IrFunction != function {
			return nil, FormatError("local buffered channel capacity has no range analysis")
		}
		capacityRange := analysis.RangeBeforeIR(irMake, capacityValue.ID)
		if !capacityRange.Valid {
			return nil, FormatError("local buffered channel capacity has no flow-state proof")
		}
		if !capacityRange.IsInt64() {
			return nil, FormatError("local buffered channel capacity must have a statically proven positive bounded integer range")
		}
		if capacityRange.IsZero() {
			return nil, FormatError("make chan without a positive buffer capacity is unbuffered and unsupported")
		}
		minimum, capacity = capacityRange.Min, capacityRange.Max
		dynamic = true
	}
	if minimum <= 0 || capacity < minimum || capacity > math.MaxInt32 {
		return nil, FormatError("local buffered channel capacity must have a statically proven range within 1..2147483647; got %d..%d", minimum, capacity)
	}
	element := channelType.Elem()
	if !isMemoryType(element) {
		return nil, FormatError("local channel elements must be fixed-size values without pointers, slices, maps, interfaces, or channels")
	}
	source := function.Source
	if source == nil || source.TypesSizes == nil {
		return nil, FormatError("local channel has no source type layout")
	}
	elementSize := source.TypesSizes.Sizeof(element)
	elementAlign := source.TypesSizes.Alignof(element)
	if elementSize < 0 || elementAlign <= 0 || elementAlign > 8 || elementSize > math.MaxInt16 || capacity > int64((maxChannelBufferBytes-localChannelSlotsOffset)/max(1, int(elementSize))) {
		return nil, FormatError("local channel buffer layout exceeds the supported size or alignment")
	}
	identityKey := channelDiagnosticSiteKeyIR(irMake)
	return &localChannelResource{
		IrMake:       irMake,
		IrFunction:   function,
		Identity:     channelIdentity(identityKey),
		Capacity:     uint32(capacity),
		Minimum:      uint32(minimum),
		Dynamic:      dynamic,
		Element:      element,
		ElementSize:  int(elementSize),
		ElementAlign: int(elementAlign),
	}, nil
}

func (channels *channelPlanner) resourceFor(source *channelResource) (*channelResource, error) {
	if source == nil || source.Global == nil {
		return nil, FormatError("ruraq: channel allocation has no static package identity")
	}
	resource := *source
	resource.Global = source.Global
	if resource.IdentityKey == "" {
		return nil, FormatError("ruraq: channel %s has no canonical allocation identity", channelGlobalName(resource.Global))
	}
	name := generatedChannelMapName(resource.IdentityKey)
	if previous := channels.UsedNames[name]; previous != nil && previous != resource.Global {
		pkg := channels.Sources[resource.Global.Pkg()]
		return nil, sourceError(pkg.Fset, resource.Global.Pos(), fmt.Sprintf("generated channel map name %q collides with %s", name, channelGlobalName(previous)))
	}
	channels.UsedNames[name] = resource.Global
	resource.MapResource.Name = name
	resource.MapResource.Kind = ebpf.Array
	resource.MapResource.ChannelIdentity = resource.IdentityKey
	return &resource, nil
}

func (channels *channelPlanner) makeResource(global *types.Var, capacity uint32, element types.Type, elementSize, elementAlign int, sizes types.Sizes) (*channelResource, error) {
	identityKey := channels.canonicalIdentity(global)
	elementBTF, err := btfTypeForGo(element, channels.sourcePackagePath(global), sizes)
	if err != nil {
		return nil, WrapError("channel element BTF", err)
	}
	valueSize := channelSlotsOffset + int(capacity)*elementSize
	if valueSize < channelSlotsOffset || valueSize > maxChannelBufferBytes {
		return nil, FormatError("channel buffer layout exceeds %d bytes", maxChannelBufferBytes)
	}
	uint32Type := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	intType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	fields := []btf.Member{
		{Name: "lock", Type: channelResSpinLockBTF, Offset: btf.Bits(channelLockOffset * 8)},
		{Name: "head", Type: uint32Type, Offset: btf.Bits(channelHeadOffset * 8)},
		{Name: "tail", Type: uint32Type, Offset: btf.Bits(channelTailOffset * 8)},
		{Name: "count", Type: uint32Type, Offset: btf.Bits(channelCountOffset * 8)},
	}
	if elementSize != 0 {
		fields = append(fields, btf.Member{
			Name:   "slots",
			Type:   &btf.Array{Index: intType, Type: elementBTF, Nelems: capacity},
			Offset: btf.Bits(channelSlotsOffset * 8),
		})
	}
	valueType := &btf.Struct{Name: generatedChannelValueName(identityKey), Size: uint32(valueSize), Members: fields}
	keyType := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	mapResource := mapResource{
		Name:            generatedChannelMapName(identityKey),
		Kind:            ebpf.Array,
		ChannelIdentity: identityKey,
		Sizes:           sizes,
		KeyType:         types.Typ[types.Uint32],
		KeySize:         4,
		ValueSize:       valueSize,
		MaxEntries:      1,
		KeyBTF:          keyType,
		ValueBTF:        valueType,
	}
	return &channelResource{
		Global:       global,
		IdentityKey:  identityKey,
		Capacity:     capacity,
		Element:      element,
		ElementSize:  elementSize,
		ElementAlign: elementAlign,
		MapResource:  mapResource,
	}, nil
}

// ChannelKfuncBTFTypes returns synthetic BTF types for channel spin-lock kfuncs.
func ChannelKfuncBTFTypes(channels *channelCompilation) []btf.Type {
	if channels == nil || len(channels.ByGlobal) == 0 {
		return nil
	}
	lockPtr := btfPtr(channelResSpinLockBTF)
	flagsPtr := btfPtr(&btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned})
	p := []btf.FuncParam{{Name: "lock", Type: lockPtr}, {Name: "flags__irq_flag", Type: flagsPtr}}
	return []btf.Type{btfExternFunc(bpfResLockKfunc, btfInt32, p...), btfExternFunc(bpfResUnlockKfunc, btfVoid, p...)}
}

func (channels *channelPlanner) sourcePackagePath(global *types.Var) string {
	if global != nil && global.Pkg() != nil {
		return global.Pkg().Path()
	}
	return ""
}

func (channels *channelPlanner) canonicalIdentity(global *types.Var) string {
	if global == nil || global.Pkg() == nil {
		return ""
	}

	owner := global.Pkg().Path()
	file, offset := "", 0
	if source := channels.Sources[global.Pkg()]; source != nil && source.Fset != nil {
		position := source.Fset.Position(global.Pos())
		file, offset = filepath.Base(position.Filename), position.Offset
		if source.Dir != "" {
			if relative, err := filepath.Rel(source.Dir, position.Filename); err == nil && relative != ".." && !strings.HasPrefix(relative, ".."+string(filepath.Separator)) {
				file = filepath.ToSlash(relative)
			}
		}
	}
	typeName := types.TypeString(types.Unalias(global.Type()), func(pkg *types.Package) string {
		return pkg.Path()
	})
	return fmt.Sprintf("%s:%s:%s:%d:%s", owner, global.Name(), file, offset, typeName)
}

func channelGlobalError(declaration channelDeclaration, message string) error {
	return sourceError(declaration.Pkg.Fset, declaration.Object.Pos(), "ruraq: "+message)
}

func channelGlobalName(object *types.Var) string {
	if object == nil || object.Pkg() == nil {
		return ""
	}
	return object.Pkg().Path() + "." + object.Name()
}

func channelIdentity(canonicalKey string) uint64 {
	hash := fnv.New64a()
	_, _ = hash.Write([]byte(canonicalKey))
	identity := hash.Sum64()
	if identity == 0 {
		return 1
	}
	return identity
}

func generatedChannelMapName(identity string) string {
	hash := fnv.New64a()
	_, _ = hash.Write([]byte(identity))
	return fmt.Sprintf("obc_%011x", hash.Sum64()&0x7ffffffffff)
}

func generatedChannelValueName(identity string) string {
	hash := fnv.New64a()
	_, _ = hash.Write([]byte(identity))
	return fmt.Sprintf("obcv_%011x", hash.Sum64()&0x7ffffffffff)
}

func unparen(expression ast.Expr) ast.Expr {
	for {
		parenthesized, ok := expression.(*ast.ParenExpr)
		if !ok {
			return expression
		}
		expression = parenthesized.X
	}
}

func identifierOf(expression ast.Expr) *ast.Ident {
	identifier, _ := unparen(expression).(*ast.Ident)
	return identifier
}

func isNilChannelExpression(expression ast.Expr) bool {
	identifier, ok := unparen(expression).(*ast.Ident)
	return ok && identifier.Name == "nil"
}

func channelTypeOf(typ types.Type) (*types.Chan, bool) {
	if typ == nil {
		return nil, false
	}
	channel, ok := types.Unalias(typ).Underlying().(*types.Chan)
	return channel, ok
}

func isChannelType(typ types.Type) bool {
	_, ok := channelTypeOf(typ)
	return ok
}

const (
	// MaxWorkqueueItems is the maximum workqueue item slots in one callback map.
	MaxWorkqueueItems  = mir.MaxWorkqueueItems
	asyncWorkItemCount = mir.AsyncWorkItemCount
	asyncStateOffset   = mir.AsyncStateOffset
	asyncPayloadOffset = 24

	asyncStateUninitialized = mir.AsyncStateUninitialized
	asyncStateInitializing  = mir.AsyncStateInitializing
	asyncStateIdle          = mir.AsyncStateIdle
	asyncStateBusy          = mir.AsyncStateBusy
	asyncStateDead          = mir.AsyncStateDead
)

const (
	bpfWQInitKfunc          = "bpf_wq_init"
	bpfWQSetCallbackKfunc   = "bpf_wq_set_callback"
	bpfWQSetCallbackImpl    = "bpf_wq_set_callback_impl"
	bpfWQStartKfunc         = "bpf_wq_start"
	bpfWQCallbackTypeName   = "ruraq_bpf_wq_callback"
	bpfWQCallbackMapArg     = "map"
	bpfWQCallbackKeyArg     = "key"
	bpfWQCallbackValueArg   = "value"
	bpfWQCallbackReturn     = "int"
	bpfWQCallbackStruct     = "bpf_wq"
	asyncMapValuePrefix     = "ruraq_async_value_"
	asyncMapNamePrefix      = "ruraqw_"
	asyncCallbackNamePrefix = "ruraq_async_cb_"
)

type asyncArgument = mir.AsyncArgument

const (
	asyncWorkqueueSite = mir.AsyncWorkqueueSite
	asyncTimerSite     = mir.AsyncTimerSite
)

type asyncSite = mir.AsyncSite

type asyncCompilation = mir.AsyncCompilation

// CompileAsyncSitesIR plans asynchronous launches from the canonical module IR.
func CompileAsyncSitesIR(module *ModuleIR, packageSources sourcePackageMap, ruraqPackagePath string, programType ebpf.ProgramType, resources map[string]mapResource, mapSpecs map[string]*ebpf.MapSpec) (*asyncCompilation, error) {
	if module == nil || module.Entry == nil {
		return nil, FormatError("ruraq: asynchronous planning requires a non-empty module IR")
	}
	result := &asyncCompilation{
		ByLaunchIR:         make(map[*InstructionIR]*asyncSite),
		ByTimerCallIR:      make(map[*InstructionIR]*asyncSite),
		CapturedValues:     make(map[*ValueIR]struct{}),
		FailureFunctionsIR: make(map[*FunctionIR]bool, len(module.Functions)),
	}
	if programType != ebpf.XDP && programType != ebpf.SchedCLS {
		for _, function := range module.Functions {
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if instruction.Operation == IROpGo {
						pkg := asyncSourcePackage(function, packageSources)
						if pkg == nil {
							return nil, FormatError("ruraq: source package for %s is unavailable", asyncQualifiedFunction(function))
						}
						return nil, semanticError(pkg.Fset, instruction.Position, rejectTarget, "asynchronous work requires an XDP or TC entry so resource exhaustion can be returned as a packet drop")
					}
				}
			}
		}
	}

	usedCaptures := make(map[*ValueIR]token.Pos)
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpGo || instruction.Call == nil {
					continue
				}
				pkg := asyncSourcePackage(function, packageSources)
				if pkg == nil {
					return nil, FormatError("ruraq: source package for %s is unavailable", asyncQualifiedFunction(function))
				}
				target, closure, err := asyncLaunchTargetIR(function, instruction.Call)
				if err != nil {
					return nil, wrapSemanticError(pkg.Fset, instruction.Position, rejectProof, err)
				}
				if target.PkgPath == ruraqPackagePath {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, "go target must be a Go function with a BPF-compatible body")
				}
				if target.Signature == nil || target.Signature.Recv() != nil || target.Signature.Variadic() || typeContainsTypeParam(target.Signature, make(map[types.Type]bool)) {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, "asynchronous targets must be non-generic functions without receivers or variadic parameters")
				}
				if target.Signature.Results().Len() != 0 {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, "asynchronous targets must not return values")
				}
				if target.Syntax == nil || len(target.Blocks) == 0 {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, fmt.Sprintf("source body for asynchronous target %s is unavailable", asyncQualifiedFunction(target)))
				}
				if len(instruction.Call.Args) != target.Signature.Params().Len() {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "asynchronous call arguments do not match the statically resolved function")
				}
				if closure != nil && !supportedAsyncClosureIR(function, closure, target) {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "asynchronous closure must have one statically known launch and scalar local captures")
				}
				if closure == nil && len(target.FreeVars) != 0 {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "asynchronous function has free variables but no statically known closure")
				}
				registerCount := len(instruction.Call.Args) + len(target.FreeVars)
				if registerCount > len(currentBPF.Subprogram.ArgumentRegisters) {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, fmt.Sprintf("asynchronous target needs %d BPF argument registers; the limit is %d", registerCount, len(currentBPF.Subprogram.ArgumentRegisters)))
				}
				for index, argumentID := range instruction.Call.Args {
					argument := function.Value(argumentID)
					parameter := target.Signature.Params().At(index).Type()
					if argument == nil || !types.AssignableTo(argument.Type, parameter) || !isScalar(parameter) {
						return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, fmt.Sprintf("asynchronous argument %d must be assignable to a boolean or integer scalar parameter", index+1))
					}
				}

				site := &asyncSite{
					Kind:                  asyncWorkqueueSite,
					LaunchIR:              instruction,
					ParentIR:              function,
					TargetIR:              target,
					CallbackArgumentCount: len(instruction.Call.Args),
					CallbackSymbol:        fmt.Sprintf("ruraq_async_cb_%04x", len(result.Sites)),
					Arguments:             make([]asyncArgument, 0, registerCount),
				}
				valueOffset := asyncPayloadOffset
				for index, argumentID := range instruction.Call.Args {
					parameterType := target.Signature.Params().At(index).Type()
					valueOffset = alignTo(valueOffset, min(8, scalarWidth(parameterType)/8))
					site.Arguments = append(site.Arguments, asyncArgument{
						ValueID: argumentID,
						Typ:     parameterType,
						Offset:  int16(valueOffset),
					})
					valueOffset += max(1, scalarWidth(parameterType)/8)
				}
				if closure != nil {
					if asyncHasControlFlowCycle(function.Blocks) {
						return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "captured asynchronous closures inside loops cannot prove per-launch variable lifetime")
					}
					for index, bindingID := range asyncClosureBindings(closure) {
						binding := function.Value(bindingID)
						freevar := target.Value(target.FreeVars[index])
						freevarPointer, ok := types.Unalias(freevar.Type).Underlying().(*types.Pointer)
						allocOK := binding != nil && binding.Def != nil && binding.Def.Operation == IROpAlloc
						bindingPointer, bindingOK := types.Unalias(binding.Type).Underlying().(*types.Pointer)
						if !ok || !allocOK || !bindingOK || !isScalar(freevarPointer.Elem()) ||
							!types.Identical(types.Unalias(freevarPointer.Elem()), types.Unalias(bindingPointer.Elem())) {
							return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "asynchronous closures may capture only scalar values in local variables")
						}
						if err := validateAsyncCaptureIR(binding, instruction); err != nil {
							return nil, wrapSemanticError(pkg.Fset, instruction.Position, rejectProof, err)
						}
						if previous, exists := usedCaptures[binding]; exists && previous != instruction.Position {
							return nil, semanticError(pkg.Fset, instruction.Position, rejectProof, "one local variable cannot back multiple asynchronous closures")
						}
						usedCaptures[binding] = instruction.Position
						result.CapturedValues[binding] = struct{}{}
						valueOffset = alignTo(valueOffset, min(8, scalarWidth(freevarPointer.Elem())/8))
						site.Arguments = append(site.Arguments, asyncArgument{
							ValueID: bindingID,
							Typ:     freevarPointer.Elem(),
							Offset:  int16(valueOffset),
							Capture: true,
						})
						valueOffset += max(1, scalarWidth(freevarPointer.Elem())/8)
					}
					if err := validateAsyncClosureReadOnlyIR(target); err != nil {
						return nil, wrapSemanticError(pkg.Fset, instruction.Position, rejectProof, err)
					}
				}
				if valueOffset > int(^uint16(0)>>1) {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, "asynchronous capture record is too large")
				}
				site.ValueSize = alignTo(valueOffset, 8)
				if site.ValueSize > maxStackBytes*4 {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectImplementation, "asynchronous capture record exceeds the supported BPF map value size")
				}
				if err := addAsyncMap(site, resources, mapSpecs, packageSources, ruraqPackagePath); err != nil {
					return nil, wrapSemanticError(pkg.Fset, instruction.Position, rejectImplementation, err)
				}
				result.Sites = append(result.Sites, site)
				result.ByLaunchIR[instruction] = site
			}
		}
	}
	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpCall || instruction.Call == nil || !isTimeAfterFuncCallIR(function, instruction.Call) {
					continue
				}
				pkg := asyncSourcePackage(function, packageSources)
				if pkg == nil {
					return nil, FormatError("ruraq: source package for %s is unavailable", asyncQualifiedFunction(function))
				}
				if programType != ebpf.XDP && programType != ebpf.SchedCLS {
					return nil, semanticError(pkg.Fset, instruction.Position, rejectTarget, "time.AfterFunc requires an XDP or TC entry so timer admission failure can be returned as a packet drop")
				}
				site, err := compileAfterFuncSiteIR(instruction, function, len(result.Sites), resources, mapSpecs, packageSources, ruraqPackagePath)
				if err != nil {
					return nil, wrapSemanticError(pkg.Fset, instruction.Position, rejectProof, err)
				}
				result.Sites = append(result.Sites, site)
				result.ByTimerCallIR[instruction] = site
			}
		}
	}
	if len(result.Sites) == 0 {
		return result, nil
	}

	for _, function := range module.Functions {
		for _, block := range function.Blocks {
			for _, instruction := range block.Instructions {
				if result.ByLaunchIR[instruction] != nil || result.ByTimerCallIR[instruction] != nil {
					result.FailureFunctionsIR[function] = true
				}
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, function := range module.Functions {
			if result.FailureFunctionsIR[function] {
				continue
			}
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if instruction.Operation != IROpCall && instruction.Operation != IROpDefer {
						continue
					}
					callee := instruction.Call
					if callee != nil && callee.StaticCallee != nil && result.FailureFunctionsIR[callee.StaticCallee] {
						result.FailureFunctionsIR[function] = true
						changed = true
						break
					}
				}
				if result.FailureFunctionsIR[function] {
					break
				}
			}
		}
	}
	for _, site := range result.Sites {
		if result.FailureFunctionsIR[site.TargetIR] {
			pkg := asyncSourcePackage(site.ParentIR, packageSources)
			return nil, semanticError(pkg.Fset, site.Position(), rejectTarget, "an asynchronous callback cannot launch further asynchronous work because it has no packet entry to report admission failure")
		}
	}
	entry := module.Entry
	for function := range result.FailureFunctionsIR {
		if function == entry {
			continue
		}
		registers := signatureArgumentRegisterCount(function.Signature) + len(function.FreeVars) + 1
		if registers > len(currentBPF.Subprogram.ArgumentRegisters) {
			pkg := asyncSourcePackage(function, packageSources)
			return nil, semanticError(pkg.Fset, function.Pos, rejectImplementation, fmt.Sprintf("asynchronous admission reporting needs one hidden BPF argument; %s uses %d of %d argument registers", asyncQualifiedFunction(function), registers, len(currentBPF.Subprogram.ArgumentRegisters)))
		}
	}
	return result, nil
}

func asyncSourcePackage(function *FunctionIR, packageSources sourcePackageMap) *SourcePackage {
	if function == nil {
		return nil
	}
	if function.Source != nil {
		return function.Source
	}
	if function.Object != nil && function.Object.Pkg() != nil {
		return packageSources[function.Object.Pkg()]
	}
	return nil
}

func asyncQualifiedFunction(function *FunctionIR) string {
	if function == nil {
		return "<nil>"
	}
	if function.RelName != "" {
		return function.RelName
	}
	return function.Name
}

func asyncLaunchTargetIR(parent *FunctionIR, call *CallCommonIR) (*FunctionIR, *InstructionIR, error) {
	if parent == nil || call == nil || call.IsInvoke {
		return nil, nil, FormatError("go target must be a statically resolved direct function or function literal")
	}
	value := parent.Value(call.Value)
	if value != nil && value.Def != nil && value.Def.Operation == IROpMakeClosure {
		closure := value.Def
		if len(closure.Args) == 0 {
			return nil, nil, FormatError("go closure target is not statically resolved")
		}
		functionValue := parent.Value(closure.Args[0])
		if functionValue == nil || functionValue.Kind != ValFunc || functionValue.Callee == nil {
			return nil, nil, FormatError("go closure target is not statically resolved")
		}
		return functionValue.Callee, closure, nil
	}
	if call.StaticCallee != nil {
		return call.StaticCallee, nil, nil
	}
	if value != nil && value.Kind == ValFunc && value.Callee != nil {
		return value.Callee, nil, nil
	}
	return nil, nil, FormatError("go target must be a statically resolved direct function or function literal")
}

func asyncClosureBindings(closure *InstructionIR) []ValueID {
	if closure == nil || closure.Operation != IROpMakeClosure || len(closure.Args) < 2 {
		return nil
	}
	return closure.Args[1:]
}

func supportedAsyncClosureIR(parent *FunctionIR, closure *InstructionIR, target *FunctionIR) bool {
	if parent == nil || closure == nil || target == nil || closure.Operation != IROpMakeClosure || len(closure.Args) == 0 {
		return false
	}
	if _, ok := target.Syntax.(*ast.FuncLit); !ok || len(asyncClosureBindings(closure)) != len(target.FreeVars) {
		return false
	}
	functionValue := parent.Value(closure.Args[0])
	if functionValue == nil || functionValue.Kind != ValFunc || functionValue.Callee != target {
		return false
	}
	for _, freeVarID := range target.FreeVars {
		freeVar := target.Value(freeVarID)
		if freeVar == nil {
			return false
		}
		pointer, ok := types.Unalias(freeVar.Type).Underlying().(*types.Pointer)
		if !ok || !isScalar(pointer.Elem()) {
			return false
		}
	}
	closureValue := parent.Value(closure.ID)
	if closureValue == nil {
		return false
	}
	for _, user := range closureValue.Users {
		if user.Call == nil || user.Call.Value != closure.ID || user.Call.StaticCallee != target {
			return false
		}
		if user.Operation != IROpCall && user.Operation != IROpGo && user.Operation != IROpDefer {
			return false
		}
	}
	return true
}

func asyncHasControlFlowCycle(blocks []*BlockIR) bool {
	state := make(map[*BlockIR]uint8, len(blocks))
	var visit func(*BlockIR) bool
	visit = func(block *BlockIR) bool {
		if state[block] == 1 {
			return true
		}
		if state[block] == 2 {
			return false
		}
		state[block] = 1
		for _, successor := range block.Successors {
			if visit(successor) {
				return true
			}
		}
		state[block] = 2
		return false
	}
	for _, block := range blocks {
		if state[block] == 0 && visit(block) {
			return true
		}
	}
	return false
}

func compileAfterFuncSiteIR(call *InstructionIR, parent *FunctionIR, index int, resources map[string]mapResource, mapSpecs map[string]*ebpf.MapSpec, packageSources sourcePackageMap, ruraqPackagePath string) (*asyncSite, error) {
	if call == nil || call.Call == nil || parent == nil || len(call.Call.Args) != 2 {
		return nil, FormatError("time.AfterFunc requires a duration and one callback")
	}
	if err := validateAfterFuncResultDiscardedIR(parent, call); err != nil {
		return nil, err
	}
	delay := parent.Value(call.Call.Args[0])
	if delay == nil || !delay.IsConst() || delay.Const == nil {
		return nil, FormatError("time.AfterFunc duration must be a constant nanosecond value")
	}
	delayNanos, representable := constant.Int64Val(delay.Const)
	if !representable {
		return nil, FormatError("time.AfterFunc duration must fit in int64 nanoseconds")
	}
	if delayNanos < 0 {
		delayNanos = 0
	}
	target, closure, ok := asyncStaticFunctionArgument(parent, call.Call.Args[1])
	if !ok || closure != nil && len(asyncClosureBindings(closure)) != 0 || target == nil || target.Signature == nil {
		return nil, FormatError("time.AfterFunc callback must be one statically known function with no captures")
	}
	if target.PkgPath == ruraqPackagePath || target.Signature.Recv() != nil || target.Signature.Variadic() ||
		typeContainsTypeParam(target.Signature, make(map[types.Type]bool)) ||
		target.Signature.Params().Len() != 0 || target.Signature.Results().Len() != 0 {
		return nil, FormatError("time.AfterFunc callback must be a non-generic Go function with no arguments or results")
	}
	if len(target.FreeVars) != 0 || target.Syntax == nil || len(target.Blocks) == 0 {
		return nil, FormatError("time.AfterFunc callback must have a source body and no closure captures")
	}
	if asyncFunctionHasNestedLaunchIR(target) {
		return nil, FormatError("an asynchronous callback cannot schedule nested asynchronous work")
	}
	site := &asyncSite{
		Kind:           asyncTimerSite,
		TimerCallIR:    call,
		ParentIR:       parent,
		TargetIR:       target,
		DelayNanos:     delayNanos,
		CallbackSymbol: fmt.Sprintf("ruraq_async_cb_%04x", index),
		ValueSize:      alignTo(asyncPayloadOffset, 8),
	}
	if err := addAsyncMap(site, resources, mapSpecs, packageSources, ruraqPackagePath); err != nil {
		return nil, err
	}
	return site, nil
}

func asyncStaticFunctionArgument(parent *FunctionIR, id ValueID) (*FunctionIR, *InstructionIR, bool) {
	value := parent.Value(id)
	if value == nil {
		return nil, nil, false
	}
	if value.Def != nil && value.Def.Operation == IROpMakeClosure {
		target, closure, err := asyncLaunchTargetIR(parent, &CallCommonIR{Value: id})
		return target, closure, err == nil
	}
	if value.Kind == ValFunc && value.Callee != nil {
		return value.Callee, nil, true
	}
	return nil, nil, false
}

func validateAfterFuncResultDiscardedIR(function *FunctionIR, call *InstructionIR) error {
	if function == nil || call == nil {
		return FormatError("time.AfterFunc call is unavailable")
	}
	if call.ID == NoValue {
		return nil
	}
	value := function.Value(call.ID)
	if value == nil {
		return FormatError("time.AfterFunc result has no IR value")
	}
	if len(value.Users) != 0 {
		return FormatError("time.AfterFunc timer result must be discarded until timer lifecycle operations are supported")
	}
	return nil
}

func asyncFunctionHasNestedLaunchIR(function *FunctionIR) bool {
	if function == nil {
		return false
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpGo || instruction.Operation == IROpCall && instruction.Call != nil && isTimeAfterFuncCallIR(function, instruction.Call) {
				return true
			}
		}
	}
	return false
}

func isTimeAfterFuncCallIR(function *FunctionIR, call *CallCommonIR) bool {
	if call == nil {
		return false
	}
	external := call.StaticExt
	if external == nil && function != nil {
		if value := function.Value(call.Value); value != nil {
			external = value.ExtFunc
		}
	}
	return isTimeAfterFuncExternal(external)
}

// ValidateAsyncBTFABIIR validates async callback BTF ABI compatibility.
func ValidateAsyncBTFABIIR(module *ModuleIR, entry *FunctionIR, packageSources sourcePackageMap, sourcePackagePath string) error {
	if module == nil {
		return FormatError("ruraq: asynchronous work requires BTF-compatible source function signatures")
	}
	for _, function := range module.Functions {
		if function == nil || function.Signature == nil {
			return FormatError("ruraq: asynchronous work requires BTF-compatible source function signatures")
		}
		pkg := asyncSourcePackage(function, packageSources)
		if pkg == nil {
			return FormatError("ruraq: source package for %s is unavailable", asyncQualifiedFunction(function))
		}
		signature := function.Signature
		if signature.Recv() != nil && !asyncBTFValueType(signature.Recv().Type()) {
			return sourceError(pkg.Fset, function.Pos, "asynchronous entries require BTF-compatible scalar method receivers")
		}
		for index, parameterID := range function.Params {
			parameter := function.Value(parameterID)
			if function == entry && parameter != nil && isContextPointerType(parameter.Type, sourcePackagePath) {
				continue
			}
			if parameter == nil || !asyncBTFValueType(parameter.Type) {
				return FormatError("ruraq: asynchronous work cannot preserve BPF function metadata for %s parameter %d of type %s", asyncQualifiedFunction(function), index+1, signature.Params().At(index).Type())
			}
		}
		if signature.Results().Len() > 1 || signature.Results().Len() == 1 && !isScalar(signature.Results().At(0).Type()) {
			return FormatError("ruraq: asynchronous work cannot preserve BPF function metadata for the result of %s", asyncQualifiedFunction(function))
		}
		for _, freeVarID := range function.FreeVars {
			freevar := function.Value(freeVarID)
			if freevar == nil || !asyncBTFValueType(freevar.Type) {
				return sourceError(pkg.Fset, function.Pos, "asynchronous closure requires BTF-compatible scalar captures")
			}
		}
	}
	return nil
}

func asyncBTFValueType(typ types.Type) bool {
	if isScalar(typ) {
		return true
	}
	pointer, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	return ok && isScalar(pointer.Elem())
}

func validateAsyncCaptureIR(allocation *ValueIR, launch *InstructionIR) error {
	if allocation == nil || allocation.Def == nil || allocation.Def.Operation != IROpAlloc || launch == nil {
		return FormatError("asynchronous closure capture has no provable local storage")
	}
	launchIndex := instructionIndexIR(launch)
	if launchIndex < 0 {
		return FormatError("asynchronous closure launch has no source block")
	}
	for _, user := range allocation.Users {
		switch user.Operation {
		case IROpMakeClosure:
			continue
		case IROpUnOp:
			if user.Token != token.MUL || len(user.Args) == 0 || user.Args[0] != allocation.ID || !isScalar(user.Type) {
				return FormatError("asynchronous closure capture must be read as one scalar value")
			}
		case IROpStore:
			if len(user.Args) < 2 || user.Args[0] != allocation.ID || !isScalar(valueType(allocation.Function, user.Args[1])) {
				return FormatError("asynchronous closure capture cannot be used as mutable or aggregate storage")
			}
			if user.Block != launch.Block || instructionIndexIR(user) >= launchIndex {
				return FormatError("asynchronous closure capture is written outside the launch's straight-line block")
			}
		default:
			return FormatError("asynchronous closure capture escapes its launch or has an unsupported use")
		}
	}
	return nil
}

func validateAsyncClosureReadOnlyIR(function *FunctionIR) error {
	if function == nil {
		return nil
	}
	freeVars := make(map[ValueID]bool, len(function.FreeVars))
	for _, id := range function.FreeVars {
		freeVars[id] = true
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpStore && len(instruction.Args) > 0 && freeVars[instruction.Args[0]] {
				return FormatError("asynchronous closure captures must be read-only")
			}
		}
	}
	return nil
}

func instructionIndexIR(instruction *InstructionIR) int {
	if instruction == nil || instruction.Block == nil {
		return -1
	}
	for index, candidate := range instruction.Block.Instructions {
		if candidate == instruction {
			return index
		}
	}
	return -1
}

func valueType(function *FunctionIR, id ValueID) types.Type {
	if function != nil {
		if value := function.Value(id); value != nil {
			return value.Type
		}
	}
	return nil
}

func addAsyncMap(site *asyncSite, resources map[string]mapResource, mapSpecs map[string]*ebpf.MapSpec, packageSources sourcePackageMap, sourcePackagePath string) error {
	index := len(resources) + len(site.CallbackSymbol)
	for {
		name := fmt.Sprintf("%s%08x", asyncMapNamePrefix, index)
		if _, exists := resources[name]; !exists {
			site.MapName = name
			break
		}
		index++
	}
	if len(site.MapName) > 15 {
		return FormatError("generated asynchronous map name exceeds the kernel's 15-byte limit")
	}
	keyType := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	valueType, err := asyncMapValueBTF(site, packageSources, sourcePackagePath)
	if err != nil {
		return err
	}
	resource := mapResource{
		Name:       site.MapName,
		Kind:       ebpf.Array,
		KeyType:    types.Typ[types.Uint32],
		ValueType:  nil,
		KeySize:    4,
		ValueSize:  site.ValueSize,
		MaxEntries: asyncWorkItemCount,
		KeyBTF:     keyType,
		ValueBTF:   valueType,
	}
	site.MapResource = resource
	site.ValueType = valueType
	site.MapSpec = &ebpf.MapSpec{
		Name:       site.MapName,
		Type:       ebpf.Array,
		KeySize:    4,
		ValueSize:  uint32(site.ValueSize),
		MaxEntries: asyncWorkItemCount,
		Key:        keyType,
		Value:      valueType,
	}
	resources[site.MapName] = resource
	mapSpecs[site.MapName] = site.MapSpec
	return nil
}

func asyncMapValueBTF(site *asyncSite, packageSources sourcePackageMap, sourcePackagePath string) (*btf.Struct, error) {
	uint64Type := &btf.Int{Name: "uint64", Size: 8, Encoding: btf.Unsigned}
	intType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	stateType := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
	specialTypeName := bpfWQCallbackStruct
	specialFieldName := "work"
	if site.Kind == asyncTimerSite {
		specialTypeName = "bpf_timer"
		specialFieldName = "timer"
	}
	specialType := &btf.Struct{
		Name: specialTypeName,
		Size: 16,
		Members: []btf.Member{{
			Name:   "__opaque",
			Type:   &btf.Array{Index: intType, Type: uint64Type, Nelems: 2},
			Offset: 0,
		}},
	}
	members := []btf.Member{
		{Name: specialFieldName, Type: specialType, Offset: 0},
		{Name: "state", Type: stateType, Offset: btf.Bits(asyncStateOffset * 8)},
		{Name: "_reserved", Type: stateType, Offset: btf.Bits((asyncStateOffset + 4) * 8)},
	}
	for index, argument := range site.Arguments {
		pkg := asyncSourcePackage(site.ParentIR, packageSources)
		argumentType, err := btfTypeForGo(argument.Typ, sourcePackagePath, pkg.TypesSizes)
		if err != nil {
			return nil, WrapError("asynchronous argument type", err)
		}
		members = append(members, btf.Member{
			Name:   fmt.Sprintf("arg_%d", index),
			Type:   argumentType,
			Offset: btf.Bits(uint32(argument.Offset) * 8),
		})
	}
	return &btf.Struct{Name: fmt.Sprintf("%s%s", asyncMapValuePrefix, site.MapName), Size: uint32(site.ValueSize), Members: members}, nil
}

// AsyncCallbackMetadata returns the BTF function signature for an async callback site.
func AsyncCallbackMetadata(site *asyncSite) *btf.Func {
	intType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	keyType := intType
	valueType := &btf.Pointer{Target: &btf.Void{}}
	if site.Kind == asyncTimerSite {
		keyType = &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
		valueType = &btf.Pointer{Target: site.ValueType}
	}
	voidPointer := &btf.Pointer{Target: &btf.Void{}}
	return &btf.Func{
		Name:    site.CallbackSymbol,
		Linkage: btf.StaticFunc,
		Type: &btf.FuncProto{
			Return: intType,
			Params: []btf.FuncParam{
				{Name: bpfWQCallbackMapArg, Type: voidPointer},
				{Name: bpfWQCallbackKeyArg, Type: &btf.Pointer{Target: keyType}},
				{Name: bpfWQCallbackValueArg, Type: valueType},
			},
		},
	}
}

// AsyncKfuncBTFTypes returns the synthetic BTF types for async kfuncs.
func AsyncKfuncBTFTypes(async *asyncCompilation) []btf.Type {
	if async == nil || len(async.Sites) == 0 {
		return nil
	}
	usesWorkqueues := false
	for _, site := range async.Sites {
		if site.Kind == asyncWorkqueueSite {
			usesWorkqueues = true
			break
		}
	}
	if !usesWorkqueues {
		return nil
	}
	var types []btf.Type
	for _, function := range WorkqueueKfuncMetadata() {
		types = append(types, function)
	}
	return types
}

// WorkqueueKfuncMetadataForImplicitArgs returns the BTF function metadata for
// workqueue kfuncs, using the 3-argument KF_IMPLICIT_ARGS prototype for
// bpf_wq_set_callback_impl when implicitArgs is true.
func WorkqueueKfuncMetadataForImplicitArgs(implicitArgs bool) []*btf.Func {
	uInt := &btf.Int{Name: "unsigned int", Size: 4, Encoding: btf.Unsigned}
	u64 := &btf.Int{Name: "unsigned long long", Size: 8, Encoding: btf.Unsigned}
	wqPtr := btfPtr(&btf.Struct{Name: bpfWQCallbackStruct, Size: 16, Members: []btf.Member{{
		Name: "__opaque", Type: &btf.Array{Index: btfInt32, Type: u64, Nelems: 2}, Offset: 0,
	}}})
	cbPtr := btfPtr(&btf.FuncProto{Return: btfInt32, Params: []btf.FuncParam{
		{Name: "map", Type: btfVoidPtr}, {Name: "key", Type: btfPtr(btfInt32)}, {Name: "value", Type: btfVoidPtr},
	}})
	implParams := []btf.FuncParam{
		{Name: "wq", Type: wqPtr},
		{Name: "callback_fn", Type: cbPtr},
		{Name: "flags", Type: uInt},
	}
	if !implicitArgs {
		implParams = append(implParams, btf.FuncParam{Name: "aux", Type: btfVoidPtr})
	}
	return []*btf.Func{
		btfExternFunc(bpfWQInitKfunc, btfInt32, btf.FuncParam{Name: "wq", Type: wqPtr}, btf.FuncParam{Name: "p__const_map", Type: btfVoidPtr}, btf.FuncParam{Name: "flags", Type: uInt}),
		btfExternFunc(bpfWQSetCallbackKfunc, btfInt32, btf.FuncParam{Name: "wq", Type: wqPtr}, btf.FuncParam{Name: "callback_fn", Type: cbPtr}, btf.FuncParam{Name: "flags", Type: uInt}),
		btfExternFunc(bpfWQStartKfunc, btfInt32, btf.FuncParam{Name: "wq", Type: wqPtr}, btf.FuncParam{Name: "flags", Type: uInt}),
		btfExternFunc(bpfWQSetCallbackImpl, btfInt32, implParams...),
	}
}

// WorkqueueKfuncMetadata returns the BTF function metadata for workqueue kfuncs.
func WorkqueueKfuncMetadata() []*btf.Func {
	return WorkqueueKfuncMetadataForImplicitArgs(false)
}

type asyncKfuncIDs = mir.AsyncKfuncIDs

// ResolveAsyncKfuncIDs resolves kernel BTF type IDs for workqueue kfuncs.
func ResolveAsyncKfuncIDs(kernelTypes *btf.Spec) (AsyncKfuncIDs, error) {
	lookup := func(name string) (btf.TypeID, error) {
		var function *btf.Func
		if err := kernelTypes.TypeByName(name, &function); err != nil {
			return 0, WrapError(fmt.Sprintf("look up %s", name), err)
		}
		return kernelTypes.TypeID(function)
	}
	initID, err := lookup(bpfWQInitKfunc)
	if err != nil {
		return asyncKfuncIDs{}, err
	}
	setCallbackName := bpfWQSetCallbackKfunc
	setCallbackID, err := lookup(setCallbackName)
	if errors.Is(err, btf.ErrNotFound) {
		setCallbackName = bpfWQSetCallbackImpl
		setCallbackID, err = lookup(setCallbackName)
	}
	if err != nil {
		return asyncKfuncIDs{}, err
	}
	startID, err := lookup(bpfWQStartKfunc)
	if err != nil {
		return asyncKfuncIDs{}, err
	}
	return asyncKfuncIDs{Init: initID, SetCallback: setCallbackID, SetCallbackName: setCallbackName, Start: startID}, nil
}

var (
	btfVoid    = &btf.Void{}
	btfVoidPtr = &btf.Pointer{Target: btfVoid}
	btfInt32   = &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	btfUint32  = &btf.Int{Name: "u32", Size: 4, Encoding: btf.Unsigned}
	btfUint64  = &btf.Int{Name: "u64", Size: 8, Encoding: btf.Unsigned}
)

func btfPtr(t btf.Type) *btf.Pointer { return &btf.Pointer{Target: t} }

func btfExternFunc(name string, ret btf.Type, params ...btf.FuncParam) *btf.Func {
	return &btf.Func{Name: name, Linkage: btf.ExternFunc, Type: &btf.FuncProto{Return: ret, Params: params}}
}

func resolveTimeOperationExternal(fn *ExternalFunc) (string, bool) {
	if fn == nil || fn.PkgPath != "time" || fn.Signature == nil {
		return "", false
	}
	name := fn.Name
	if fn.Object != nil {
		name = fn.Object.Name()
	}
	if recv := fn.Signature.Recv(); recv != nil {
		typ := types.Unalias(recv.Type())
		if ptr, ok := typ.(*types.Pointer); ok {
			typ = types.Unalias(ptr.Elem())
		}
		named, ok := typ.(*types.Named)
		if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "time" {
			return "", false
		}
		switch named.Obj().Name() {
		case "Time":
			switch name {
			case "Unix", "UnixNano", "UnixMicro", "Year", "Month", "Day", "Hour", "Minute", "Second", "Format", "UTC", "Local", "In":
				return "time.Time." + name + " requires wall-clock calendar semantics; eBPF provides monotonic uptime only", true
			}
		case "Timer":
			if name == "Stop" || name == "Reset" {
				return "time.Timer." + name + " requires Go timer lifecycle and in-flight callback semantics", true
			}
		case "Ticker":
			if name == "Stop" {
				return "time.Ticker.Stop requires Go timer lifecycle semantics", true
			}
		}
		return "", false
	}
	switch name {
	case "AfterFunc":
		return "time.AfterFunc requires independent persistent timer storage and Go timer lifecycle semantics", true
	case "After", "Tick", "NewTimer", "NewTicker":
		return "time." + name + " requires Go runtime timer and channel semantics", true
	case "Sleep":
		return "time.Sleep requires goroutine suspension", true
	}
	return "", false
}

func isTimeAfterFuncExternal(fn *ExternalFunc) bool {
	return fn != nil && fn.PkgPath == "time" && fn.Name == "AfterFunc"
}

// Linear resource typestate engine (kptr, Task, KernelSocket, Arena, dynptr).

type kptrMethodKind uint8

const (
	kptrMethodNone kptrMethodKind = iota
	kptrMethodAcquire
	kptrMethodStore
	kptrMethodSwap
	kptrMethodSet
	kptrMethodClear
)

type kernelSocketOpKind uint8

const (
	ksockOpNone kernelSocketOpKind = iota
	ksockOpDialUDP
	ksockOpWrite
	ksockOpSendTo
	ksockOpRelease
)

type (
	objectCallee                = mir.ObjectCallee
	kptrSlotTarget              = mir.KptrSlotTarget
	dynamicObjectCallKind       = mir.DynamicObjectCallKind
	dynamicObjectCall           = mir.DynamicObjectCall
	objectOwnershipFunctionPlan = mir.ObjectOwnershipFunctionPlan
	dynamicObjectCompilation    = mir.DynamicObjectCompilation
	arenaOperation              = mir.ArenaOperation
	arenaFunctionPlan           = mir.ArenaFunctionPlan
	arenaCompilation            = mir.ArenaCompilation
)

const (
	taskAcquireKfunc            = "bpf_task_acquire"
	taskReleaseKfunc            = "bpf_task_release"
	dynamicObjectAllocate       = mir.DynamicObjectAllocate
	dynamicObjectRelease        = mir.DynamicObjectRelease
	dynamicObjectKptrAcquire    = mir.DynamicObjectKptrAcquire
	dynamicObjectKptrSwap       = mir.DynamicObjectKptrSwap
	dynamicObjectKptrStore      = mir.DynamicObjectKptrStore
	dynamicObjectKptrSet        = mir.DynamicObjectKptrSet
	dynamicObjectKptrClear      = mir.DynamicObjectKptrClear
	dynamicObjectDialUDP        = mir.DynamicObjectDialUDP
	dynamicObjectSocketWrite    = mir.DynamicObjectSocketWrite
	dynamicObjectSocketRelease  = mir.DynamicObjectSocketRelease
	dynamicObjectFragmentReader = mir.DynamicObjectFragmentReader
	dynamicObjectBinaryFile     = mir.DynamicObjectBinaryFile
	dynamicObjectFileReadAt     = mir.DynamicObjectFileReadAt
	arenaAllocatePages          = mir.ArenaAllocatePages
	arenaFree                   = mir.ArenaFree
)

type objectLifeState uint8

const (
	objectLifeAbsent objectLifeState = 1 << iota
	objectLifeNil
	objectLifeOwned
	objectLifeDeferred
	objectLifeReleased
	objectLifeTransferred
)

type linearOpKind uint8

const (
	linearOpNone linearOpKind = iota
	linearOpAcquire
	linearOpUse
	linearOpRelease
	linearOpTransfer
	linearOpDeferRelease
)

type linearFlowMessages struct {
	deferNotOwned, deferDup, deferReleased string
	deferTransferred                       string
	reacquire, releaseNotOwned             string
	releaseDefer, releaseDup               string
	useNotLive, transferDefer              string
	transferNotOwned                       string
	nilCheckOutside, derefNotLive          string
	returnLeak, panicLeak                  string
	exitLeak, tailCallLive                 string
}

type linearFlowSpec struct {
	resource        mir.ResourceKind
	classify        func(*InstructionIR) linearOpKind
	uses            func(*InstructionIR) bool
	split           func(objectLifeState, ValueID) (objectLifeState, objectLifeState)
	skipDerefCheck  func(*InstructionIR) bool
	checkCallDeref  func(*InstructionIR) bool
	checkTailCall   bool
	panicOnDeferred bool
	autoRelease     bool
	msgs            linearFlowMessages
}

// solveFuncCFG runs mir.SolveCFG over blocks of fn (defaulting to fn.Blocks).
func solveFuncCFG[S any](
	fn *FunctionIR,
	blocks []*BlockIR,
	init S,
	join func(dst *S, src S, visits uint8) bool,
	step func(blk *BlockIR, in S, emit func(to *BlockIR, out S)) error,
) ([]S, error) {
	if len(blocks) == 0 && fn != nil {
		blocks = fn.Blocks
	}
	n := len(blocks)
	if n == 0 {
		return nil, nil
	}
	idx := make(map[*BlockIR]int, n)
	for i, b := range blocks {
		idx[b] = i
	}
	succs := func(bi int) []int {
		out := make([]int, 0, len(blocks[bi].Successors))
		for _, s := range blocks[bi].Successors {
			if si, ok := idx[s]; ok {
				out = append(out, si)
			}
		}
		return out
	}
	return mir.SolveCFG(n, succs, 0, init, join, func(bi int, in S, emitEdge func(int, S)) error {
		return step(blocks[bi], in, func(to *BlockIR, out S) {
			if ti, ok := idx[to]; ok {
				emitEdge(ti, out)
			}
		})
	})
}

// opSpecLifecycle classifies a kfunc via mir.OpSpec.Lifecycle/Resource.
func opSpecLifecycle(kfunc string) (mir.LifecycleKind, mir.ResourceKind, bool) {
	if spec, ok := mir.LookupOpByKfunc(kfunc); ok {
		return spec.Lifecycle, spec.Resource, true
	}
	return mir.LifecycleNone, mir.ResNone, false
}

func lifecycleToLinearOp(lc mir.LifecycleKind) linearOpKind {
	switch lc {
	case mir.LifecycleAcquire, mir.LifecycleInitSlot:
		return linearOpAcquire
	case mir.LifecycleBorrow:
		return linearOpUse
	case mir.LifecycleRelease, mir.LifecycleReleaseSlot:
		return linearOpRelease
	default:
		return linearOpNone
	}
}

// typestateSolver runs unified linear-resource typestate verification over mir.SolveCFG.
type typestateSolver struct {
	fn    *FunctionIR
	alloc *InstructionIR
	spec  linearFlowSpec
}

func (ts typestateSolver) verify() error {
	fn, alloc, spec := ts.fn, ts.alloc, ts.spec
	if fn == nil || len(fn.Blocks) == 0 || alloc == nil {
		if fn != nil && len(fn.Blocks) == 0 && alloc != nil && spec.resource == mir.ResArena {
			return resourceSourceError(fn, alloc.Position, "arena allocation has no reachable control-flow graph")
		}
		return nil
	}
	inStates, _ := solveFuncCFG(fn, fn.Blocks, objectLifeAbsent,
		func(dst *objectLifeState, src objectLifeState, _ uint8) bool {
			if merged := *dst | src; merged != *dst {
				*dst = merged
				return true
			}
			return false
		},
		func(blk *BlockIR, s objectLifeState, emit func(*BlockIR, objectLifeState)) error {
			for _, inst := range blk.Instructions {
				switch spec.classify(inst) {
				case linearOpAcquire:
					s = objectLifeNil | objectLifeOwned
				case linearOpDeferRelease:
					s &^= objectLifeOwned
					s |= objectLifeDeferred
				case linearOpRelease:
					s &^= objectLifeOwned
					s |= objectLifeReleased
				case linearOpTransfer:
					if s&objectLifeOwned != 0 {
						s &^= objectLifeOwned
						s |= objectLifeTransferred
					}
				}
			}
			var br *InstructionIR
			if n := len(blk.Instructions); n != 0 {
				if last := blk.Instructions[n-1]; last.Operation == IROpIf && len(last.Args) >= 1 && len(last.Targets) == 2 {
					br = last
				}
			}
			for _, succ := range blk.Successors {
				edge := s
				if br != nil {
					tState, fState := spec.split(s, br.Args[0])
					switch succ {
					case br.Targets[0]:
						edge = tState
					case br.Targets[1]:
						edge = fState
					}
				}
				if edge != 0 {
					emit(succ, edge)
				}
			}
			return nil
		},
	)
	m := spec.msgs
	for bi, blk := range fn.Blocks {
		state := inStates[bi]
		if state == 0 {
			continue
		}
		for _, inst := range blk.Instructions {
			if spec.checkTailCall && inst.Operation == IROpCall && callTargetName(inst.Call) == "TailCall" && state&(objectLifeOwned|objectLifeDeferred) != 0 {
				return resourceSourceError(fn, inst.Position, m.tailCallLive)
			}
			switch spec.classify(inst) {
			case linearOpDeferRelease:
				if state != objectLifeOwned {
					msg := m.deferNotOwned
					switch {
					case state&objectLifeDeferred != 0:
						msg = m.deferDup
					case state&objectLifeReleased != 0:
						msg = m.deferReleased
					case state&objectLifeTransferred != 0 && m.deferTransferred != "":
						msg = m.deferTransferred
					}
					return resourceSourceError(fn, inst.Position, msg)
				}
				state = objectLifeDeferred
				continue
			case linearOpAcquire:
				if !spec.autoRelease && state&(objectLifeOwned|objectLifeDeferred) != 0 {
					return resourceSourceError(fn, inst.Position, m.reacquire)
				}
				state = objectLifeNil | objectLifeOwned
				continue
			case linearOpRelease:
				if state != objectLifeOwned {
					msg := m.releaseNotOwned
					if state&objectLifeDeferred != 0 {
						msg = m.releaseDefer
					} else if state&objectLifeReleased != 0 {
						msg = m.releaseDup
					}
					return resourceSourceError(fn, inst.Position, msg)
				}
				state = objectLifeReleased
				continue
			case linearOpUse:
				if state != objectLifeOwned && state != objectLifeDeferred && state != (objectLifeOwned|objectLifeDeferred) {
					return resourceSourceError(fn, inst.Position, m.useNotLive)
				}
				continue
			case linearOpTransfer:
				if state != objectLifeOwned {
					if state&objectLifeDeferred != 0 {
						return resourceSourceError(fn, inst.Position, m.transferDefer)
					}
					return resourceSourceError(fn, inst.Position, m.transferNotOwned)
				}
				state = objectLifeTransferred
				continue
			}
			if spec.uses(inst) {
				switch inst.Operation {
				case IROpBinOp:
					if state&(objectLifeReleased|objectLifeAbsent) != 0 {
						return resourceSourceError(fn, inst.Position, m.nilCheckOutside)
					}
				case IROpFieldAddr, IROpIndexAddr, IROpUnOp:
					if spec.skipDerefCheck != nil && spec.skipDerefCheck(inst) {
						continue
					}
					if state != objectLifeOwned && state != objectLifeDeferred {
						return resourceSourceError(fn, inst.Position, m.derefNotLive)
					}
				case IROpCall:
					if spec.checkCallDeref != nil && spec.checkCallDeref(inst) && state != objectLifeOwned && state != objectLifeDeferred {
						return resourceSourceError(fn, inst.Position, m.derefNotLive)
					}
				}
			}
			if !spec.autoRelease && inst.Operation == IROpReturn && state&objectLifeOwned != 0 {
				return resourceSourceError(fn, inst.Position, m.returnLeak)
			}
			panicMask := objectLifeOwned
			if spec.panicOnDeferred {
				panicMask |= objectLifeDeferred
			}
			if !spec.autoRelease && inst.Operation == IROpPanic && state&panicMask != 0 {
				return resourceSourceError(fn, inst.Position, m.panicLeak)
			}
		}
		if !spec.autoRelease && len(blk.Successors) == 0 && state&objectLifeOwned != 0 {
			return resourceSourceError(fn, alloc.Position, m.exitLeak)
		}
	}
	return nil
}

func splitNilCheck(fn *FunctionIR, state objectLifeState, cond ValueID, match func(ValueID) bool, nonNilMask objectLifeState) (objectLifeState, objectLifeState, bool) {
	val := fn.Value(cond)
	if val == nil || val.Def == nil || val.Def.Operation != IROpBinOp ||
		(val.Def.Token != token.EQL && val.Def.Token != token.NEQ) || len(val.Def.Args) < 2 {
		return state, state, false
	}
	l, r := val.Def.Args[0], val.Def.Args[1]
	if !((match(l) && isNilIRValue(fn, r)) || (match(r) && isNilIRValue(fn, l))) {
		return state, state, false
	}
	nilS, nonNilS := state&objectLifeNil, state&nonNilMask
	if val.Def.Token == token.EQL {
		return nilS, nonNilS, true
	}
	return nonNilS, nilS, true
}

func resourceSourceError(fn *FunctionIR, pos token.Pos, msg string) error {
	formatted := diag.WrapCode(diag.CodeOwnership, FormatError("%s", msg))
	if fn != nil && fn.Source != nil && fn.Source.Fset != nil {
		return wrapSourceError(fn.Source.Fset, pos, formatted)
	}
	return formatted
}

func objectCalleeForCall(module *ModuleIR, fn *FunctionIR, inst *InstructionIR) objectCallee {
	if inst == nil || inst.Call == nil {
		return objectCallee{}
	}
	call := inst.Call
	if ext := call.StaticExt; ext != nil {
		orig := ext.Name
		if ext.Origin != nil {
			orig = ext.Origin.Name
		}
		return objectCallee{PkgPath: ext.PkgPath, Name: ext.Name, OriginName: orig, Signature: ext.Signature, Object: ext.Object, TypeArgs: ext.TypeArgs}
	}
	if c := call.StaticCallee; c != nil {
		orig := c.Name
		if c.Origin != nil {
			orig = c.Origin.Name
		}
		return objectCallee{PkgPath: c.PkgPath, Name: c.Name, OriginName: orig, Signature: c.Signature, Object: c.Object, TypeArgs: c.TypeArgs}
	}
	if call.IsInvoke && call.Method != nil {
		if recv := objectConcreteType(module, fn, call.Value, nil); recv != nil {
			if obj, _, _ := types.LookupFieldOrMethod(recv, true, nil, call.Method.Name()); obj != nil {
				if m, ok := obj.(*types.Func); ok {
					return objectCallee{PkgPath: objectPackagePath(m), Name: m.Name(), OriginName: m.Name(), Signature: m.Signature(), Object: m}
				}
			}
		}
		return objectCallee{Name: call.Method.Name(), OriginName: call.Method.Name(), Signature: call.Method.Signature(), Object: call.Method, PkgPath: objectPackagePath(call.Method)}
	}
	return objectCallee{}
}

func objectPackagePath(fn *types.Func) string {
	if fn == nil || fn.Pkg() == nil {
		return ""
	}
	return fn.Pkg().Path()
}

func objectConcreteType(module *ModuleIR, fn *FunctionIR, id ValueID, _ map[ValueID]bool) types.Type {
	return mir.EvalValue(fn, id, types.Type(nil), func(v *ValueIR, rec func(ValueID) types.Type) types.Type {
		if v.Kind == ValParam && module != nil {
			if concrete := module.InterfaceParamIR[v]; concrete != nil {
				return concrete
			}
		}
		if d := v.Def; d != nil {
			switch d.Operation {
			case IROpMakeInterface, IROpChangeInterface, IROpChangeType:
				if len(d.Args) != 0 {
					if c := fn.Value(d.Args[0]); c != nil {
						return c.Type
					}
				}
			case IROpCall:
				callee := objectCalleeForCall(module, fn, d)
				if isObjectBinaryFile(callee, callee.PkgPath) && callee.Object != nil && callee.Object.Pkg() != nil {
					if kf := callee.Object.Pkg().Scope().Lookup("kernelFile"); kf != nil {
						return types.NewPointer(kf.Type())
					}
				}
			case IROpUnOp:
				if d.Token == token.MUL && len(d.Args) != 0 {
					if st := fn.Value(d.Args[0]); st != nil && st.Def != nil && st.Def.Operation == IROpAlloc && !st.Def.Heap {
						var concrete types.Type
						for _, u := range st.Users {
							if u.Operation != IROpStore || len(u.Args) < 2 || u.Args[0] != st.ID {
								continue
							}
							if sv := fn.Value(u.Args[1]); sv != nil && sv.IsNil() {
								continue
							}
							cand := rec(u.Args[1])
							if cand == nil || (concrete != nil && !types.Identical(types.Unalias(concrete), types.Unalias(cand))) {
								return nil
							}
							concrete = cand
						}
						if concrete != nil {
							return concrete
						}
					}
				}
			case IROpPhi:
				var concrete types.Type
				for _, e := range d.PhiEdges {
					cand := rec(e.Value)
					if cand == nil || (concrete != nil && !types.Identical(types.Unalias(concrete), types.Unalias(cand))) {
						return nil
					}
					concrete = cand
				}
				if concrete != nil {
					return concrete
				}
			}
		}
		if _, ok := types.Unalias(v.Type).Underlying().(*types.Interface); ok {
			return nil
		}
		return v.Type
	})
}

func resolveKptrMethodIR(fn objectCallee, pkgPath string) (kptrMethodKind, types.Type, bool) {
	if fn.Name == "" || fn.PkgPath != "sync/atomic" || fn.Signature == nil || fn.Signature.Recv() == nil {
		return kptrMethodNone, nil, false
	}
	recvPtr, ok := types.Unalias(fn.Signature.Recv().Type()).Underlying().(*types.Pointer)
	if !ok {
		return kptrMethodNone, nil, false
	}
	elem, ok := kptrElementType(recvPtr.Elem(), pkgPath)
	if !ok {
		return kptrMethodNone, nil, false
	}
	np, nr := fn.Signature.Params().Len(), fn.Signature.Results().Len()
	switch objectCallTargetName(fn) {
	case "Load":
		if np == 0 && nr == 1 {
			return kptrMethodAcquire, elem, true
		}
	case "Store":
		if np == 1 && nr == 0 {
			return kptrMethodStore, elem, true
		}
	case "Swap":
		if np == 1 && nr == 1 {
			return kptrMethodSwap, elem, true
		}
	}
	return kptrMethodNone, nil, false
}

func resolveKernelSocketOpIR(fn objectCallee, pkgPath string) (kernelSocketOpKind, bool) {
	if fn.Name == "" || fn.PkgPath != "net" || fn.Signature == nil {
		return ksockOpNone, false
	}
	recv, p, r := fn.Signature.Recv(), fn.Signature.Params(), fn.Signature.Results()
	if recv == nil {
		if objectCallTargetName(fn) == "DialUDP" && p.Len() == 3 &&
			types.Identical(types.Unalias(p.At(0).Type()), types.Typ[types.String]) &&
			r.Len() == 2 && isKernelSocketPointerType(r.At(0).Type(), pkgPath) && isErrorType(r.At(1).Type()) {
			return ksockOpDialUDP, true
		}
		return ksockOpNone, false
	}
	if !isKernelSocketPointerType(recv.Type(), pkgPath) {
		return ksockOpNone, false
	}
	switch objectCallTargetName(fn) {
	case "Write":
		if p.Len() == 1 && isByteSliceType(p.At(0).Type()) && r.Len() == 2 &&
			types.Identical(types.Unalias(r.At(0).Type()), types.Typ[types.Int]) && isErrorType(r.At(1).Type()) {
			return ksockOpWrite, true
		}
	case "WriteToUDPAddrPort":
		if p.Len() == 2 && isByteSliceType(p.At(0).Type()) && isNetipAddrPortType(p.At(1).Type()) &&
			r.Len() == 2 && types.Identical(types.Unalias(r.At(0).Type()), types.Typ[types.Int]) && isErrorType(r.At(1).Type()) {
			return ksockOpSendTo, true
		}
	case "Close":
		if p.Len() == 0 && r.Len() == 1 && isErrorType(r.At(0).Type()) {
			return ksockOpRelease, true
		}
	}
	return ksockOpNone, false
}

func isDynamicObjectIntrinsicIR(fn objectCallee, pkgPath string) bool {
	if _, _, ok := resolveKptrMethodIR(fn, pkgPath); ok {
		return true
	}
	if _, ok := resolveKernelSocketOpIR(fn, pkgPath); ok {
		return true
	}
	return isObjectFileReaderIntrinsic(fn, pkgPath) ||
		isObjectFunctionIntrinsic(fn, pkgPath, "NewObject") ||
		isObjectFunctionIntrinsic(fn, pkgPath, "DropObject") ||
		isObjectFunctionIntrinsic(fn, pkgPath, "TaskFromVPID") ||
		isObjectFunctionIntrinsic(fn, pkgPath, "CgroupFromID")
}

func isObjectFunctionIntrinsic(fn objectCallee, pkgPath, name string) bool {
	return objectCallTargetName(fn) == name && fn.PkgPath == pkgPath && fn.Signature != nil && fn.Signature.Recv() == nil
}

func kptrElementType(typ types.Type, _ string) (types.Type, bool) {
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync/atomic" ||
		named.Obj().Name() != "Pointer" || named.TypeArgs().Len() != 1 {
		return nil, false
	}
	return named.TypeArgs().At(0), true
}

func objectCallArg(fn *FunctionIR, call *InstructionIR, idx int) *ValueIR {
	if fn == nil {
		return nil
	}
	args := objectCallExplicitArgs(call)
	if idx < 0 || idx >= len(args) {
		return nil
	}
	return fn.Value(args[idx])
}

func objectCallReceiver(fn *FunctionIR, call *InstructionIR) *ValueIR {
	if fn == nil || call == nil || call.Call == nil {
		return nil
	}
	if call.Call.IsInvoke {
		if call.Call.Value == NoValue {
			return nil
		}
		return fn.Value(call.Call.Value)
	}
	callee := objectCalleeForCall(nil, fn, call)
	if callee.Signature == nil || callee.Signature.Recv() == nil || len(call.Call.Args) == 0 {
		return nil
	}
	return fn.Value(call.Call.Args[0])
}

func objectCallExplicitArgs(call *InstructionIR) []ValueID {
	if call == nil || call.Call == nil {
		return nil
	}
	if call.Call.IsInvoke {
		return call.Call.Args
	}
	if callee := objectCalleeForCall(nil, nil, call); callee.Signature != nil && callee.Signature.Recv() != nil && len(call.Call.Args) != 0 {
		return call.Call.Args[1:]
	}
	return call.Call.Args
}

func objectCallTargetName(c objectCallee) string {
	if c.OriginName != "" {
		return c.OriginName
	}
	return c.Name
}

func isObjectWriteString(c objectCallee) bool {
	return c.PkgPath == "io" && c.Name == "WriteString" && c.Signature != nil && c.Signature.Recv() == nil
}

func isObjectReaderAt(c objectCallee, pkgPath string) bool {
	if c.Name != "ReadAt" || c.PkgPath != pkgPath || c.Signature == nil || c.Signature.Recv() == nil {
		return false
	}
	recv := c.Signature.Recv().Type()
	if !isContextType(recv, pkgPath, "XDP") && !isKernelFilePointerType(recv, pkgPath) {
		return false
	}
	p, r := c.Signature.Params(), c.Signature.Results()
	if p.Len() != 2 || r.Len() != 2 {
		return false
	}
	buf, ok := types.Unalias(p.At(0).Type()).Underlying().(*types.Slice)
	return ok && types.Identical(types.Unalias(buf.Elem()), types.Typ[types.Byte]) &&
		types.Identical(types.Unalias(p.At(1).Type()), types.Typ[types.Int64]) &&
		types.Identical(types.Unalias(r.At(0).Type()), types.Typ[types.Int]) && isErrorType(r.At(1).Type())
}

func isObjectBinaryFile(c objectCallee, pkgPath string) bool {
	if c.Name != "File" || c.PkgPath != pkgPath || c.Signature == nil || c.Signature.Recv() == nil ||
		c.Signature.Params().Len() != 0 || c.Signature.Results().Len() != 1 || !isIOReaderAtType(c.Signature.Results().At(0).Type()) {
		return false
	}
	ptr, ok := types.Unalias(c.Signature.Recv().Type()).Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == pkgPath && named.Obj().Name() == "BinaryParameters"
}

func isObjectFileReaderIntrinsic(c objectCallee, pkgPath string) bool {
	return isObjectBinaryFile(c, pkgPath) || isObjectReaderAt(c, pkgPath)
}

func objectConcreteValueType(module *ModuleIR, fn *FunctionIR, id ValueID) types.Type {
	if fn == nil || id == NoValue {
		return nil
	}
	v := fn.Value(id)
	if v == nil {
		return nil
	}
	if c := objectConcreteType(module, fn, id, nil); c != nil {
		return c
	}
	return v.Type
}

func planDynamicObjectOwnership(module *ModuleIR, resources map[string]mapResource, pkgPath string, objectOutput bool) (*dynamicObjectCompilation, error) {
	if module == nil || module.Entry == nil {
		return nil, FormatError("ruraq: dynamic object analysis requires a verified module IR")
	}
	comp := &dynamicObjectCompilation{FunctionIRs: make(map[*FunctionIR]*objectOwnershipFunctionPlan)}
	for _, fn := range module.Functions {
		var calls, defers []*InstructionIR
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst.Call == nil {
					continue
				}
				if inst.Operation == IROpCall {
					if err := rejectKptrMapMutation(fn, inst, resources, pkgPath); err != nil {
						return nil, err
					}
				}
				callee := objectCalleeForCall(module, fn, inst)
				if inst.Operation == IROpCall && (isDynamicObjectIntrinsicIR(callee, pkgPath) || isObjectWriteString(callee) || isObjectFileReaderIntrinsic(callee, pkgPath)) {
					calls = append(calls, inst)
				} else if inst.Operation == IROpDefer && isDynamicObjectIntrinsicIR(callee, pkgPath) {
					defers = append(defers, inst)
				}
			}
		}
		if len(calls) == 0 && len(defers) == 0 {
			continue
		}
		var pos token.Pos
		if len(calls) != 0 {
			pos = calls[0].Position
		} else {
			pos = defers[0].Position
		}
		if !objectOutput {
			return nil, resourceSourceError(fn, pos, "dynamic object ownership and kernel file readers require CompileObject so local BTF type-ID relocations and kfunc references remain intact")
		}
		if fn.Source == nil || fn.Source.Fset == nil || fn.Source.TypesSizes == nil {
			return nil, resourceSourceError(fn, pos, "dynamic object layout requires source metadata and target Go type sizes")
		}
		plan := &objectOwnershipFunctionPlan{
			CallsIR:            make(map[*InstructionIR]dynamicObjectCall),
			DeferredReleasesIR: make(map[*InstructionIR]dynamicObjectCall),
		}
		comp.FunctionIRs[fn] = plan

		// Pass 1: acquisition / allocation producers.
		for _, call := range calls {
			callee := objectCalleeForCall(module, fn, call)
			socketOp, isSocket := resolveKernelSocketOpIR(callee, pkgPath)
			kptrMethod, _, isKptr := resolveKptrMethodIR(callee, pkgPath)
			switch {
			case isSocket && socketOp == ksockOpDialUDP:
				ptr, errV := findTupleExtractsIR(call)
				res, _ := lookupKernelResourceContract("KernelSocket")
				plan.CallsIR[call] = dynamicObjectCall{Kind: dynamicObjectDialUDP, Kfunc: res.ReleaseKfunc, PtrExtractIR: ptr, ErrExtractIR: errV}
				plan.Allocations = append(plan.Allocations, call)
				comp.HasKernelSocket = true
			case isKptr && kptrMethod == kptrMethodAcquire:
				slot, err := validateKptrSlot(module, fn, objectCallReceiver(fn, call), resources, pkgPath)
				if err != nil {
					return nil, resourceSourceError(fn, call.Position, "atomic.Pointer.Load: "+err.Error())
				}
				if !slot.IsKernel || slot.Resource.AcquireKfunc == "" {
					return nil, resourceSourceError(fn, call.Position, fmt.Sprintf("atomic.Pointer.Load: no independent acquisition operation for atomic.Pointer[%s]", slot.ObjectType))
				}
				autoRel := slot.IsKernel && (slot.Resource.GoTypeName == "Task" || slot.Resource.GoTypeName == "Cgroup")
				plan.CallsIR[call] = dynamicObjectCall{
					Kind:         dynamicObjectKptrAcquire,
					Object:       slot.ObjectType,
					Kfunc:        slot.Resource.AcquireKfunc,
					ReleaseKfunc: slot.Resource.ReleaseKfunc,
					Slot:         slot,
					PtrExtractIR: call,
					AutoRelease:  autoRel,
				}
				plan.Allocations = append(plan.Allocations, call)
				comp.HasTaskOwnership = comp.HasTaskOwnership || slot.Resource.AcquireKfunc == taskAcquireKfunc
				comp.HasKernelSocket = comp.HasKernelSocket || slot.Resource.GoTypeName == "KernelSocket"
				comp.HasRCU = comp.HasRCU || slot.Resource.RequiresRCUOnKptrAcq
			case isObjectFunctionIntrinsic(callee, pkgPath, "TaskFromVPID"):
				plan.CallsIR[call] = dynamicObjectCall{
					Kind:         dynamicObjectAllocate,
					Kfunc:        "bpf_task_from_vpid",
					ReleaseKfunc: taskReleaseKfunc,
					PtrExtractIR: call,
					AutoRelease:  true,
				}
				plan.Allocations = append(plan.Allocations, call)
				comp.HasTaskOwnership = true
			case isObjectFunctionIntrinsic(callee, pkgPath, "CgroupFromID"):
				plan.CallsIR[call] = dynamicObjectCall{
					Kind:         dynamicObjectAllocate,
					Kfunc:        "bpf_cgroup_from_id",
					ReleaseKfunc: "bpf_cgroup_release",
					PtrExtractIR: call,
					AutoRelease:  true,
				}
				plan.Allocations = append(plan.Allocations, call)
			case isObjectFunctionIntrinsic(callee, pkgPath, "NewObject"):
				if len(objectCallExplicitArgs(call)) != 0 || call.ID == NoValue {
					return nil, resourceSourceError(fn, call.Position, "NewObject requires no arguments and a pointer result")
				}
				objType, err := dynamicObjectType(call.Type)
				if err != nil {
					return nil, resourceSourceError(fn, call.Position, err.Error())
				}
				if opaqueName, opaque := isOpaqueNonAllocatableType(objType, pkgPath); opaque {
					return nil, resourceSourceError(fn, call.Position, fmt.Sprintf("NewObject cannot allocate opaque kernel type %s", opaqueName))
				}
				objBTF, err := btfDynamicObjectType(objType, pkgPath, fn.Source.TypesSizes)
				if err != nil {
					return nil, resourceSourceError(fn, call.Position, err.Error())
				}
				plan.CallsIR[call] = dynamicObjectCall{Kind: dynamicObjectAllocate, Object: objType, BTF: objBTF}
				plan.Allocations = append(plan.Allocations, call)
			}
		}

		// Pass 2: uses, transfers, and releases.
		for _, call := range calls {
			callee := objectCalleeForCall(module, fn, call)
			if isObjectWriteString(callee) {
				w := objectCallArg(fn, call, 0)
				if w == nil {
					return nil, resourceSourceError(fn, call.Position, "io.WriteString requires a live owned KernelSocket")
				}
				origin := dynamicObjectOrigin(fn, w.ID, plan)
				if !isKernelSocketPointerType(objectConcreteValueType(module, fn, w.ID), pkgPath) || origin == nil {
					return nil, resourceSourceError(fn, call.Position, "io.WriteString requires a live owned *net.UDPConn")
				}
				plan.CallsIR[call] = dynamicObjectCall{Kind: dynamicObjectSocketWrite, Kfunc: "bpf_ksock_send", Origin: origin}
				comp.HasKernelSocket = true
				continue
			}
			if call.Call.IsInvoke && call.Call.Method != nil && call.Call.Method.Name() == "Write" {
				origin := dynamicObjectOrigin(fn, call.Call.Value, plan)
				if origin == nil {
					return nil, resourceSourceError(fn, call.Position, "io.Writer.Write on KernelSocket requires a live owned socket reference")
				}
				plan.CallsIR[call] = dynamicObjectCall{Kind: dynamicObjectSocketWrite, Kfunc: "bpf_ksock_send", Origin: origin}
				comp.HasKernelSocket = true
				continue
			}
			if isObjectBinaryFile(callee, pkgPath) {
				plan.CallsIR[call] = dynamicObjectCall{Kind: dynamicObjectBinaryFile}
				comp.HasFileReader = true
				continue
			}
			if isObjectReaderAt(callee, pkgPath) {
				kfunc := "bpf_dynptr_from_file"
				if callee.Signature != nil && callee.Signature.Recv() != nil && isContextType(callee.Signature.Recv().Type(), pkgPath, "XDP") {
					kfunc = "bpf_dynptr_from_xdp"
					comp.HasFragmentReader = true
				} else {
					comp.HasFileReader = true
				}
				plan.CallsIR[call] = dynamicObjectCall{Kind: dynamicObjectFileReadAt, Kfunc: kfunc}
				continue
			}
			if socketOp, ok := resolveKernelSocketOpIR(callee, pkgPath); ok && (socketOp == ksockOpWrite || socketOp == ksockOpSendTo || socketOp == ksockOpRelease) {
				recv := objectCallReceiver(fn, call)
				origin := (*InstructionIR)(nil)
				if recv != nil {
					origin = dynamicObjectOrigin(fn, recv.ID, plan)
				}
				if origin == nil {
					return nil, resourceSourceError(fn, call.Position, "KernelSocket operation requires a live owned socket reference")
				}
				kind, kfunc := dynamicObjectSocketWrite, "bpf_ksock_send"
				switch socketOp {
				case ksockOpSendTo:
					kfunc = "bpf_ksock_sendto"
				case ksockOpRelease:
					kind, kfunc = dynamicObjectSocketRelease, "bpf_ksock_release"
				default:
				}
				plan.CallsIR[call] = dynamicObjectCall{Kind: kind, Kfunc: kfunc, Origin: origin}
				comp.HasKernelSocket = true
				continue
			}
			if kptrMethod, _, ok := resolveKptrMethodIR(callee, pkgPath); ok && (kptrMethod == kptrMethodStore || kptrMethod == kptrMethodSwap) {
				slot, err := validateKptrSlot(module, fn, objectCallReceiver(fn, call), resources, pkgPath)
				if err != nil {
					return nil, resourceSourceError(fn, call.Position, fmt.Sprintf("atomic.Pointer.%s: %v", objectCallTargetName(callee), err))
				}
				var objBTF btf.Type
				if !slot.IsKernel {
					if objBTF, err = btfDynamicObjectType(slot.ObjectType, pkgPath, fn.Source.TypesSizes); err != nil {
						return nil, resourceSourceError(fn, call.Position, err.Error())
					}
				}
				input := objectCallArg(fn, call, 0)
				inputNil := input == nil || input.IsNil()
				if kptrMethod == kptrMethodStore && inputNil {
					op := dynamicObjectCall{Kind: dynamicObjectKptrClear, Slot: slot, InputNil: true}
					if slot.IsKernel {
						op.Kfunc = slot.Resource.ReleaseKfunc
						comp.HasKernelSocket = comp.HasKernelSocket || slot.Resource.GoTypeName == "KernelSocket"
					} else {
						op.Object, op.BTF = slot.ObjectType, objBTF
					}
					plan.CallsIR[call] = op
					continue
				}
				var origin *InstructionIR
				var acquireKfunc string
				if !inputNil {
					origin = dynamicObjectOrigin(fn, input.ID, plan)
					if origin == nil && kptrMethod == kptrMethodStore && input.Def != nil && input.Def.Operation == IROpAlloc {
						if slot.IsKernel {
							return nil, resourceSourceError(fn, call.Position, fmt.Sprintf("atomic.Pointer.Store cannot initialize opaque kernel type %s from a local allocation; use an owned reference", slot.ObjectType))
						}
						plan.CallsIR[call] = dynamicObjectCall{Kind: dynamicObjectKptrSet, Object: slot.ObjectType, BTF: objBTF, Slot: slot}
						continue
					}
					if origin == nil && slot.IsKernel && slot.Resource.AcquireKfunc != "" &&
						(slot.Resource.GoTypeName == "Task" || slot.Resource.GoTypeName == "Cgroup") {
						acquireKfunc = slot.Resource.AcquireKfunc
						comp.HasTaskOwnership = comp.HasTaskOwnership || acquireKfunc == taskAcquireKfunc
					} else if origin == nil {
						return nil, resourceSourceError(fn, call.Position, fmt.Sprintf("atomic.Pointer.%s input must be nil or a live reference owned by this invocation", objectCallTargetName(callee)))
					}
				}
				relKfunc := ""
				if slot.IsKernel {
					relKfunc = slot.Resource.ReleaseKfunc
					comp.HasKernelSocket = comp.HasKernelSocket || slot.Resource.GoTypeName == "KernelSocket"
				}
				op := dynamicObjectCall{
					Object:       slot.ObjectType,
					BTF:          objBTF,
					Origin:       origin,
					Kfunc:        relKfunc,
					AcquireKfunc: acquireKfunc,
					ReleaseKfunc: relKfunc,
					Slot:         slot,
					InputNil:     inputNil,
				}
				if kptrMethod == kptrMethodStore {
					op.Kind = dynamicObjectKptrStore
				} else {
					op.Kind, op.PtrExtractIR = dynamicObjectKptrSwap, call
					op.AutoRelease = slot.IsKernel && (slot.Resource.GoTypeName == "Task" || slot.Resource.GoTypeName == "Cgroup")
					plan.Allocations = append(plan.Allocations, call)
				}
				plan.CallsIR[call] = op
				continue
			}
			if objectCallTargetName(callee) != "DropObject" {
				continue
			}
			arg := objectCallArg(fn, call, 0)
			if arg == nil {
				return nil, resourceSourceError(fn, call.Position, "DropObject requires exactly one owned object pointer")
			}
			objType, err := dynamicObjectType(arg.Type)
			if err != nil {
				return nil, resourceSourceError(fn, call.Position, err.Error())
			}
			objBTF, err := btfDynamicObjectType(objType, pkgPath, fn.Source.TypesSizes)
			if err != nil {
				return nil, resourceSourceError(fn, call.Position, err.Error())
			}
			origin := dynamicObjectOrigin(fn, arg.ID, plan)
			if origin == nil {
				return nil, resourceSourceError(fn, call.Position, "DropObject requires the original local result of NewObject; ownership transfer through aliases or parameters is not proven")
			}
			oi, _ := plan.Call(origin)
			if oi.Kfunc == taskAcquireKfunc {
				return nil, resourceSourceError(fn, call.Position, "task reference acquired by Acquire requires task Close")
			}
			if !types.Identical(types.Unalias(oi.Object), types.Unalias(objType)) {
				return nil, resourceSourceError(fn, call.Position, "DropObject argument type differs from its NewObject allocation type")
			}
			plan.CallsIR[call] = dynamicObjectCall{Kind: dynamicObjectRelease, Object: objType, BTF: objBTF, Origin: origin}
		}

		// Pass 3: deferred releases.
		for _, def := range defers {
			callee := objectCalleeForCall(module, fn, def)
			if socketOp, ok := resolveKernelSocketOpIR(callee, pkgPath); ok && socketOp == ksockOpRelease {
				recv := objectCallReceiver(fn, def)
				origin := (*InstructionIR)(nil)
				if recv != nil {
					origin = dynamicObjectOrigin(fn, recv.ID, plan)
				}
				if origin == nil {
					return nil, resourceSourceError(fn, def.Position, "deferred KernelSocket.Close requires a live owned socket reference")
				}
				plan.DeferredReleasesIR[def] = dynamicObjectCall{Kind: dynamicObjectSocketRelease, Kfunc: "bpf_ksock_release", Origin: origin}
				comp.HasKernelSocket = true
				continue
			}
			if objectCallTargetName(callee) == "DropObject" && len(def.Call.Args) == 1 {
				origin := dynamicObjectOrigin(fn, def.Call.Args[0], plan)
				if origin == nil {
					return nil, resourceSourceError(fn, def.Position, "deferred DropObject requires a live owned object reference")
				}
				oi, _ := plan.Call(origin)
				plan.DeferredReleasesIR[def] = dynamicObjectCall{Kind: dynamicObjectRelease, Object: oi.Object, BTF: oi.BTF, Origin: origin}
				continue
			}
			return nil, resourceSourceError(fn, def.Position, fmt.Sprintf("deferred %s is not a supported consuming release operation", objectCallTargetName(callee)))
		}

		for _, alloc := range plan.Allocations {
			if err := validateDynamicObjectUses(fn, plan, alloc); err != nil {
				return nil, err
			}
			target := "bpf_obj_new_impl / bpf_obj_drop_impl"
			if ai, _ := plan.Call(alloc); ai.Kfunc == taskAcquireKfunc {
				target = taskAcquireKfunc + " / " + taskReleaseKfunc
			}
			proof := ProofWitness{
				Rule: ProofOwnership, Function: qualifiedFunctionIR(fn), Position: alloc.Position,
				Subject: "owned BPF object lifetime", Reason: "the nullable allocation is checked before memory access, does not escape the invocation, and every reachable exit releases a live reference exactly once",
				Origin: fn.Value(alloc.ID), Target: target,
			}
			plan.Proofs = append(plan.Proofs, proof)
			module.Proofs = append(module.Proofs, proof)
		}
		plan.MaxLive = max(plan.MaxLive, len(plan.Allocations))
	}
	if len(comp.FunctionIRs) == 0 {
		return nil, nil
	}
	return comp, nil
}

func rejectKptrMapMutation(fn *FunctionIR, call *InstructionIR, resources map[string]mapResource, pkgPath string) error {
	if fn == nil || call == nil || call.Call == nil || len(call.Call.Args) == 0 {
		return nil
	}
	method := mapOperationFunctionIR(call.Call)
	op, ok := resolveMapOperationIR(method, pkgPath)
	if !ok || method == nil || (op.Op != mapOpUpdate && op.Op != mapOpDelete) {
		return nil
	}
	global := globalIRFromValue(fn, call.Call.Args[0], make(map[ValueID]bool))
	if global == nil {
		return nil
	}
	if res, ok := resources[global.Name]; ok && res.HasKptr {
		return resourceSourceError(fn, call.Position, "map "+method.Name+" is unavailable for values containing Kptr fields")
	}
	return nil
}

func dynamicObjectType(typ types.Type) (types.Type, error) {
	if typ == nil {
		return nil, FormatError("dynamic object type is unavailable")
	}
	ptr, ok := types.Unalias(typ).Underlying().(*types.Pointer)
	if !ok {
		return nil, FormatError("dynamic object operation requires a pointer to a concrete struct type")
	}
	objType := types.Unalias(ptr.Elem())
	named, ok := objType.(*types.Named)
	if !ok {
		return nil, FormatError("dynamic object type must be a named struct type")
	}
	if typeContainsTypeParam(objType, make(map[types.Type]bool)) {
		return nil, FormatError("dynamic object type must be fully instantiated")
	}
	if _, ok := named.Underlying().(*types.Struct); !ok {
		return nil, FormatError("dynamic object type %s must have struct underlying type", objType)
	}
	return objType, nil
}

func validateKptrSlot(module *ModuleIR, fn *FunctionIR, slot *ValueIR, resources map[string]mapResource, pkgPath string) (kptrSlotTarget, error) {
	if slot == nil {
		return kptrSlotTarget{}, FormatError("slot argument is missing")
	}
	slotPtr, ok := types.Unalias(slot.Type).Underlying().(*types.Pointer)
	if !ok {
		return kptrSlotTarget{}, FormatError("slot argument must point to a Kptr")
	}
	objType, ok := kptrElementType(slotPtr.Elem(), pkgPath)
	if !ok {
		return kptrSlotTarget{}, FormatError("slot argument must point to ruraq.Kptr[T]")
	}
	resContract, isKernel := resolveKernelResourceType(objType, pkgPath)
	if isKernel && !resContract.KptrSupported {
		return kptrSlotTarget{}, FormatError("Kptr[%s] is not supported for persistent map storage", objType)
	}
	if slot.Kind == ValGlobal && slot.Global != nil {
		res, ok := resources[slot.Global.Name]
		if !ok || !res.IsGlobalKptr {
			return kptrSlotTarget{}, FormatError("global %q is not a persistent Kptr resource", slot.Global.Name)
		}
		if !types.Identical(types.Unalias(res.KptrElemType), types.Unalias(objType)) {
			return kptrSlotTarget{}, FormatError("Kptr slot element type does not match its global declaration")
		}
		return kptrSlotTarget{IsGlobal: true, MapName: slot.Global.Name, ObjectType: objType, Resource: resContract, IsKernel: isKernel}, nil
	}
	field := slot.Def
	if field == nil || field.Operation != IROpFieldAddr || len(field.Args) == 0 {
		return kptrSlotTarget{}, diag.WrapCode(diag.CodeOwnership, FormatError("slot must be a package-level Kptr variable or the address of a top-level Kptr field in a map value"))
	}
	lv := fn.Value(field.Args[0])
	if lv == nil || lv.Def == nil {
		return kptrSlotTarget{}, FormatError("slot must be a package-level Kptr variable in a map Lookup result")
	}
	lookup := lv.Def
	var global *GlobalIR
	switch lookup.Operation {
	case IROpIndexAddr, IROpLookup:
		if len(lookup.Args) > 0 {
			global = globalIRFromValue(fn, lookup.Args[0], make(map[ValueID]bool))
		}
	case IROpExtract:
		if lookup.FieldIdx == 0 && len(lookup.Args) == 1 {
			if src := fn.Value(lookup.Args[0]); src != nil && src.Def != nil && src.Def.Operation == IROpLookup && len(src.Def.Args) > 0 {
				global = globalIRFromValue(fn, src.Def.Args[0], make(map[ValueID]bool))
			}
		}
	case IROpCall:
		callee := objectCalleeForCall(module, fn, lookup)
		if lookup.Call == nil || callee.PkgPath != pkgPath || callee.Name != "Lookup" || callee.Signature == nil || callee.Signature.Recv() == nil || lookup.Call.Value == NoValue {
			return kptrSlotTarget{}, FormatError("slot must be a package-level Kptr variable in a map Lookup result")
		}
		recv := objectCallReceiver(fn, lookup)
		if recv == nil {
			return kptrSlotTarget{}, FormatError("Kptr field map must be a static package-level declaration")
		}
		global = globalIRFromValue(fn, recv.ID, make(map[ValueID]bool))
	default:
		return kptrSlotTarget{}, FormatError("slot must be a package-level Kptr variable in a map Lookup result")
	}
	if global == nil {
		return kptrSlotTarget{}, FormatError("Kptr field map must be a static package-level declaration")
	}
	res, ok := resources[global.Name]
	if !ok || !res.HasKptr || (res.Kind != ebpf.Hash && res.Kind != ebpf.Array) {
		return kptrSlotTarget{}, FormatError("Kptr slot requires a HashMap or Array value with a BTF-tagged Kptr field")
	}
	mapPtr, ok := types.Unalias(lookup.Type).Underlying().(*types.Pointer)
	if !ok || !types.Identical(types.Unalias(mapPtr.Elem()), types.Unalias(res.ValueType)) {
		return kptrSlotTarget{}, FormatError("Kptr field does not belong to the declared map value type")
	}
	st, ok := types.Unalias(mapPtr.Elem()).Underlying().(*types.Struct)
	if !ok || field.FieldIdx < 0 || field.FieldIdx >= st.NumFields() {
		return kptrSlotTarget{}, FormatError("Kptr field index is outside the map value layout")
	}
	fieldObjType, ok := kptrElementType(st.Field(field.FieldIdx).Type(), pkgPath)
	if !ok || !types.Identical(types.Unalias(fieldObjType), types.Unalias(objType)) {
		return kptrSlotTarget{}, FormatError("selected map field is not a Kptr[T] matching the object type")
	}
	return kptrSlotTarget{MapName: global.Name, ObjectType: objType, Resource: resContract, IsKernel: isKernel, FieldIndex: field.FieldIdx}, nil
}

func btfDynamicObjectType(typ types.Type, pkgPath string, sizes types.Sizes) (btf.Type, error) {
	named, ok := types.Unalias(typ).(*types.Named)
	if !ok || sizes == nil {
		return nil, FormatError("dynamic object requires a named struct and target type sizes")
	}
	if !dynamicObjectFieldsSupported(named.Underlying(), make(map[types.Type]bool)) {
		return nil, FormatError("dynamic object %s may contain only fixed scalar, array, and struct fields; pointer-bearing or runtime-sized fields are unsupported", typ)
	}
	converted, err := btfTypeForGo(named.Underlying(), pkgPath, sizes)
	if err != nil {
		return nil, WrapError(fmt.Sprintf("dynamic object %s BTF layout", typ), err)
	}
	st, ok := converted.(*btf.Struct)
	if !ok {
		return nil, FormatError("dynamic object %s did not produce a BTF struct", typ)
	}
	cp := *st
	if cp.Size == 0 {
		return nil, FormatError("dynamic object %s must have non-zero size", typ)
	}
	identity := types.TypeString(named, func(pkg *types.Package) string {
		if pkg == nil {
			return ""
		}
		return pkg.Path()
	})
	digest := sha256.Sum256([]byte(identity))
	cp.Name = "ruraq_obj_" + hex.EncodeToString(digest[:8])
	return &cp, nil
}

func dynamicObjectFieldsSupported(typ types.Type, seen map[types.Type]bool) bool {
	typ = types.Unalias(typ)
	if seen[typ] {
		return false
	}
	seen[typ] = true
	defer delete(seen, typ)
	switch u := typ.Underlying().(type) {
	case *types.Basic:
		return isScalar(typ)
	case *types.Array:
		return dynamicObjectFieldsSupported(u.Elem(), seen)
	case *types.Struct:
		for i := range u.NumFields() {
			if !dynamicObjectFieldsSupported(u.Field(i).Type(), seen) {
				return false
			}
		}
		return true
	}
	return false
}

func findTupleExtractsIR(call *InstructionIR) (ptr, errVal *InstructionIR) {
	if call == nil || call.ID == NoValue || call.Block == nil || call.Block.Function == nil {
		return nil, nil
	}
	v := call.Block.Function.Value(call.ID)
	if v == nil {
		return nil, nil
	}
	for _, u := range v.Users {
		if u.Operation != IROpExtract || len(u.Args) == 0 || u.Args[0] != call.ID {
			continue
		}
		if u.FieldIdx == 0 {
			ptr = u
		} else if u.FieldIdx == 1 {
			errVal = u
		}
	}
	return ptr, errVal
}

func isOwnershipProducerKind(k dynamicObjectCallKind) bool {
	return k == dynamicObjectAllocate || k == dynamicObjectKptrAcquire || k == dynamicObjectKptrSwap || k == dynamicObjectDialUDP
}

func dynamicObjectOrigin(fn *FunctionIR, id ValueID, plan *objectOwnershipFunctionPlan) *InstructionIR {
	if plan == nil {
		return nil
	}
	return mir.EvalValue(fn, id, (*InstructionIR)(nil), func(v *ValueIR, rec func(ValueID) *InstructionIR) *InstructionIR {
		d := v.Def
		if d == nil {
			return nil
		}
		switch d.Operation {
		case IROpCall:
			if op, _ := plan.Call(d); isOwnershipProducerKind(op.Kind) {
				return d
			}
		case IROpExtract:
			if d.FieldIdx == 0 && len(d.Args) != 0 {
				return rec(d.Args[0])
			}
		case IROpMakeInterface, IROpChangeInterface, IROpChangeType, IROpConvert:
			if len(d.Args) != 0 {
				return rec(d.Args[0])
			}
		case IROpFieldAddr:
			if d.FieldIdx == 0 && len(d.Args) != 0 && isKernelSocketPointerType(d.Type, "") {
				return rec(d.Args[0])
			}
		case IROpUnOp:
			if d.Token == token.MUL && len(d.Args) != 0 {
				if loaded := fn.Value(d.Args[0]); loaded != nil && loaded.Def != nil && loaded.Def.Operation == IROpAlloc {
					return localStoredObjectOrigin(fn, loaded.ID, rec)
				}
				return rec(d.Args[0])
			}
		case IROpPhi:
			var origin *InstructionIR
			for _, e := range d.PhiEdges {
				cand := rec(e.Value)
				if cand == nil || (origin != nil && origin != cand) {
					return nil
				}
				origin = cand
			}
			return origin
		}
		return nil
	})
}

func localStoredObjectOrigin(fn *FunctionIR, storage ValueID, rec func(ValueID) *InstructionIR) *InstructionIR {
	v := fn.Value(storage)
	if v == nil || v.Def == nil || v.Def.Operation != IROpAlloc || v.Def.Heap {
		return nil
	}
	var origin *InstructionIR
	for _, u := range v.Users {
		if u.Operation != IROpStore || len(u.Args) < 2 || u.Args[0] != storage {
			continue
		}
		if sv := fn.Value(u.Args[1]); sv != nil && sv.IsNil() {
			continue
		}
		cand := rec(u.Args[1])
		if cand == nil || (origin != nil && origin != cand) {
			return nil
		}
		origin = cand
	}
	return origin
}

func isObjectAllocationValue(fn *FunctionIR, id ValueID, alloc *InstructionIR, plan *objectOwnershipFunctionPlan) bool {
	return id != NoValue && (id == allocationTokenValue(alloc, plan) || dynamicObjectOrigin(fn, id, plan) == alloc)
}

func allocationTokenValue(alloc *InstructionIR, plan *objectOwnershipFunctionPlan) ValueID {
	if plan != nil {
		if info, ok := plan.Call(alloc); ok && info.PtrExtractIR != nil {
			return info.PtrExtractIR.ID
		}
	}
	if alloc == nil {
		return NoValue
	}
	return alloc.ID
}

func instructionUsesAllocation(fn *FunctionIR, inst, alloc *InstructionIR, plan *objectOwnershipFunctionPlan) bool {
	if inst == nil || alloc == nil {
		return false
	}
	if inst == alloc {
		return true
	}
	tok := allocationTokenValue(alloc, plan)
	match := func(id ValueID) bool { return id == tok || dynamicObjectOrigin(fn, id, plan) == alloc }
	for _, id := range inst.Args {
		if match(id) {
			return true
		}
	}
	if inst.Call != nil {
		if match(inst.Call.Value) {
			return true
		}
		for _, id := range inst.Call.Args {
			if match(id) {
				return true
			}
		}
	}
	return false
}

// DynamicObjectKfuncBTFTypes returns synthetic BTF types for dynamic object kfuncs.
func DynamicObjectKfuncBTFTypes() []btf.Type {
	return []btf.Type{
		btfExternFunc("bpf_obj_new_impl", btfVoidPtr, btf.FuncParam{Name: "local_type_id__k", Type: btfUint64}, btf.FuncParam{Name: "meta__ign", Type: btfVoidPtr}),
		btfExternFunc("bpf_obj_drop_impl", btfVoid, btf.FuncParam{Name: "p__alloc", Type: btfVoidPtr}, btf.FuncParam{Name: "meta__ign", Type: btfVoidPtr}),
	}
}

// TaskOwnershipBTFTypes returns the synthetic BTF types for task ownership kfuncs.
func TaskOwnershipBTFTypes() []btf.Type {
	task := btfPtr(taskProjection.Root)
	p := btf.FuncParam{Name: "p", Type: task}
	return []btf.Type{
		btfExternFunc("bpf_task_from_vpid", task, btf.FuncParam{Name: "vpid", Type: btfInt32}),
		btfExternFunc(taskAcquireKfunc, task, p),
		btfExternFunc(taskReleaseKfunc, btfVoid, p),
	}
}

// KsockKfuncBTFTypes returns the synthetic BTF types for kernel socket kfuncs.
func KsockKfuncBTFTypes() []btf.Type {
	ks := btfPtr(&btf.Struct{Name: "bpf_ksock"})
	cOpts := btfPtr(&btf.Const{Type: &btf.Struct{Name: "bpf_ksock_create_opts"}})
	cAddr := btfPtr(&btf.Const{Type: &btf.Union{Name: "bpf_ksock_addr"}})
	cVoid := btfPtr(&btf.Const{Type: btfVoid})
	return []btf.Type{
		btfExternFunc("bpf_ksock_create", ks, btf.FuncParam{Name: "opts", Type: cOpts}, btf.FuncParam{Name: "opts__sz", Type: btfUint32}, btf.FuncParam{Name: "err__uninit", Type: btfPtr(btfInt32)}),
		btfExternFunc("bpf_ksock_connect", btfInt32, btf.FuncParam{Name: "ks", Type: ks}, btf.FuncParam{Name: "addr", Type: cAddr}, btf.FuncParam{Name: "addr__sz", Type: btfUint32}),
		btfExternFunc("bpf_ksock_acquire", ks, btf.FuncParam{Name: "ks", Type: ks}),
		btfExternFunc("bpf_ksock_send", btfInt32, btf.FuncParam{Name: "ks", Type: ks}, btf.FuncParam{Name: "data", Type: cVoid}, btf.FuncParam{Name: "data__sz", Type: btfUint32}),
		btfExternFunc("bpf_ksock_sendto", btfInt32, btf.FuncParam{Name: "ks", Type: ks}, btf.FuncParam{Name: "data", Type: cVoid}, btf.FuncParam{Name: "data__sz", Type: btfUint32}, btf.FuncParam{Name: "addr", Type: cAddr}, btf.FuncParam{Name: "addr__sz", Type: btfUint32}),
		btfExternFunc("bpf_ksock_release", btfVoid, btf.FuncParam{Name: "ks", Type: ks}),
	}
}

// FileDynptrKfuncBTFTypes returns the synthetic BTF types for file dynptr kfuncs.
func FileDynptrKfuncBTFTypes() []btf.Type {
	dp := btfPtr(&btf.Struct{Name: "bpf_dynptr"})
	return []btf.Type{
		btfExternFunc("bpf_dynptr_from_file", btfInt32, btf.FuncParam{Name: "file", Type: btfPtr(&btf.Struct{Name: "file"})}, btf.FuncParam{Name: "flags", Type: btfUint32}, btf.FuncParam{Name: "ptr__uninit", Type: dp}),
		btfExternFunc("bpf_dynptr_file_discard", btfInt32, btf.FuncParam{Name: "dynptr", Type: dp}),
	}
}

// RCUKfuncBTFTypes returns the synthetic BTF types for RCU kfuncs.
func RCUKfuncBTFTypes() []btf.Type {
	return []btf.Type{btfExternFunc("bpf_rcu_read_lock", btfVoid), btfExternFunc("bpf_rcu_read_unlock", btfVoid)}
}

// FragmentDynptrBTF returns the synthetic BTF function for fragment dynptr operations.
func FragmentDynptrBTF() *btf.Func {
	return btfExternFunc("bpf_dynptr_from_xdp", btfInt32,
		btf.FuncParam{Name: "xdp", Type: btfPtr(&btf.Struct{Name: "xdp_md"})},
		btf.FuncParam{Name: "flags", Type: &btf.Int{Name: "u64", Size: 8}},
		btf.FuncParam{Name: "ptr__uninit", Type: btfPtr(&btf.Struct{Name: "bpf_dynptr"})},
	)
}

// ArenaKfuncBTFTypes returns the synthetic BTF types for BPF arena kfuncs.
func ArenaKfuncBTFTypes() []btf.Type {
	return []btf.Type{
		btfExternFunc("bpf_arena_alloc_pages", btfVoidPtr,
			btf.FuncParam{Name: "p__map", Type: btfVoidPtr}, btf.FuncParam{Name: "addr__ign", Type: btfVoidPtr},
			btf.FuncParam{Name: "page_cnt", Type: btfUint32}, btf.FuncParam{Name: "node_id", Type: btfInt32}, btf.FuncParam{Name: "flags", Type: btfUint64}),
		btfExternFunc("bpf_arena_free_pages", btfVoid,
			btf.FuncParam{Name: "p__map", Type: btfVoidPtr}, btf.FuncParam{Name: "ptr__ign", Type: btfVoidPtr}, btf.FuncParam{Name: "page_cnt", Type: btfUint32}),
	}
}

func validateDynamicObjectUses(fn *FunctionIR, plan *objectOwnershipFunctionPlan, alloc *InstructionIR) error {
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if !instructionUsesAllocation(fn, inst, alloc, plan) {
				continue
			}
			if err := validateDynamicObjectUse(fn, plan, alloc, inst); err != nil {
				return err
			}
		}
	}
	return validateDynamicObjectFlow(fn, plan, alloc)
}

func validateDynamicObjectUse(fn *FunctionIR, plan *objectOwnershipFunctionPlan, alloc, inst *InstructionIR) error {
	if inst == nil || alloc == nil || inst == alloc {
		return nil
	}
	tok := allocationTokenValue(alloc, plan)
	switch inst.Operation {
	case IROpExtract:
		if len(inst.Args) != 0 && inst.Args[0] == alloc.ID {
			return nil
		}
	case IROpMakeInterface:
		if len(inst.Args) != 0 && dynamicObjectOrigin(fn, inst.Args[0], plan) == alloc && supportedStaticInterfaceValueIR(fn, inst) {
			return nil
		}
	case IROpBinOp:
		if (inst.Token == token.EQL || inst.Token == token.NEQ) && len(inst.Args) >= 2 &&
			((isObjectAllocationValue(fn, inst.Args[0], alloc, plan) && isNilIRValue(fn, inst.Args[1])) ||
				(isObjectAllocationValue(fn, inst.Args[1], alloc, plan) && isNilIRValue(fn, inst.Args[0]))) {
			return nil
		}
	case IROpFieldAddr, IROpIndexAddr:
		if len(inst.Args) != 0 && (dynamicObjectOrigin(fn, inst.Args[0], plan) == alloc || arenaValueHasOrigin(fn, inst.Args[0], tok, nil)) {
			return nil
		}
	case IROpStore:
		if len(inst.Args) >= 2 && arenaValueHasOrigin(fn, inst.Args[0], tok, nil) && !arenaValueHasOrigin(fn, inst.Args[1], tok, nil) {
			return nil
		}
		if len(inst.Args) >= 2 && (isObjectAllocationValue(fn, inst.Args[1], alloc, plan) || dynamicObjectOrigin(fn, inst.Args[1], plan) == alloc) {
			if st := fn.Value(inst.Args[0]); st != nil && st.Def != nil {
				if st.Def.Operation == IROpAlloc && !st.Def.Heap {
					return nil
				}
				if st.Def.Operation == IROpFieldAddr {
					writeOnly := true
					for _, du := range st.Users {
						if du != nil && (du.Operation != IROpStore || len(du.Args) != 2 || du.Args[0] != st.ID) {
							writeOnly = false
							break
						}
					}
					if writeOnly {
						return nil
					}
				}
			}
		}
	case IROpUnOp:
		if inst.Token == token.MUL && len(inst.Args) != 0 &&
			(dynamicObjectOrigin(fn, inst.Args[0], plan) == alloc || arenaValueHasOrigin(fn, inst.Args[0], tok, nil) ||
				localStoredObjectOrigin(fn, inst.Args[0], func(id ValueID) *InstructionIR { return dynamicObjectOrigin(fn, id, plan) }) == alloc) {
			return nil
		}
	case IROpCall:
		if oc, ok := plan.Call(inst); ok && oc.Origin == alloc {
			switch oc.Kind {
			case dynamicObjectRelease, dynamicObjectKptrStore, dynamicObjectKptrSwap, dynamicObjectSocketWrite, dynamicObjectSocketRelease:
				return nil
			}
		}
		if inst.Call != nil && len(inst.Call.Args) >= 1 {
			name := callTargetName(inst.Call)
			if dynamicObjectOrigin(fn, inst.Call.Args[0], plan) == alloc && isManagedKernelBorrowMethod(name) {
				return nil
			}
			if len(inst.Call.Args) >= 2 && name == "UnderCgroup" && dynamicObjectOrigin(fn, inst.Call.Args[1], plan) == alloc {
				return nil
			}
		}
	case IROpDefer:
		if def, ok := plan.DeferredRelease(inst); ok && def.Origin == alloc {
			return nil
		}
	}
	return resourceSourceError(fn, inst.Position,
		"owned object pointer may only be nil-checked, accessed while live, and passed to its matching release or transfer operation; aliases, returns, stores, callbacks, and ordinary calls are not proven safe")
}

func isNilIRValue(fn *FunctionIR, id ValueID) bool {
	v := fn.Value(id)
	return v != nil && v.IsNil()
}

func supportedStaticInterfaceValueIR(fn *FunctionIR, inst *InstructionIR) bool {
	if fn == nil || inst == nil || inst.Operation != IROpMakeInterface || len(inst.Args) == 0 {
		return false
	}
	c := fn.Value(inst.Args[0])
	if c == nil || !supportedInterfaceConcreteValue(c.Type) {
		return false
	}
	if v := fn.Value(inst.ID); v != nil && len(v.Users) == 0 {
		return true
	}
	return staticInterfaceValueUsedOnlyByCallsIR(fn, inst.ID) || staticInterfaceValueHasPlannedAssertionIR(fn, inst)
}

func staticInterfaceValueUsedOnlyByCallsIR(fn *FunctionIR, id ValueID) bool {
	return mir.EvalValue(fn, id, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		foundCall := false
		for _, u := range v.Users {
			if u == nil {
				return false
			}
			switch u.Operation {
			case IROpCall:
				call := u.Call
				if call == nil {
					return false
				}
				if staticInterfaceArgumentToResolvedCallIR(fn, v.ID, call) ||
					(isObjectWriteString(objectCalleeForCall(nil, fn, u)) && len(call.Args) > 0 && call.Args[0] == v.ID) ||
					(call.IsInvoke && call.Value == v.ID && call.Method != nil &&
						((call.Method.Name() == "Write" && isIOWriterType(v.Type)) || (call.Method.Name() == "ReadAt" && isIOReaderAtType(v.Type)))) {
					foundCall = true
					continue
				}
				return false
			case IROpPhi:
				hasVal := false
				for _, e := range u.PhiEdges {
					if e.Value == v.ID {
						hasVal = true
						break
					}
				}
				if !hasVal || !rec(u.ID) {
					return false
				}
				foundCall = true
			case IROpStore:
				if len(u.Args) == 2 && u.Args[1] == v.ID {
					if dst := fn.Value(u.Args[0]); dst != nil && dst.Def != nil &&
						(dst.Def.Operation == IROpFieldAddr || dst.Def.Operation == IROpAlloc) {
						writeOnly := true
						for _, du := range dst.Users {
							if du != nil && (du.Operation != IROpStore || len(du.Args) != 2 || du.Args[0] != dst.ID) {
								writeOnly = false
								break
							}
						}
						if writeOnly {
							continue
						}
					}
				}
				return false
			default:
				return false
			}
		}
		return foundCall
	})
}

func staticInterfaceArgumentToResolvedCallIR(fn *FunctionIR, id ValueID, call *CallCommonIR) bool {
	if fn == nil || id == NoValue || call == nil || call.IsInvoke || call.StaticCallee == nil || call.StaticCallee.Signature == nil {
		return false
	}
	concrete := objectConcreteType(nil, fn, id, nil)
	if concrete == nil {
		return false
	}
	sig := call.StaticCallee.Signature
	off := 0
	if sig.Recv() != nil {
		off = 1
	}
	for i, arg := range call.Args {
		if arg != id {
			continue
		}
		pi := i - off
		if pi < 0 || pi >= sig.Params().Len() {
			return false
		}
		pt := sig.Params().At(pi).Type()
		if _, ok := types.Unalias(pt).Underlying().(*types.Interface); ok && types.AssignableTo(concrete, pt) {
			return true
		}
	}
	return false
}

func isIOWriterType(typ types.Type) bool {
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "io" && named.Obj().Name() == "Writer"
}

var dynamicObjectFlowMsgs = linearFlowMessages{
	deferNotOwned:    "deferred release requires a live owned reference",
	deferDup:         "deferred release registered more than once for the same reference",
	deferReleased:    "cannot defer release of an already released reference",
	deferTransferred: "cannot defer release of a transferred reference",
	reacquire:        "allocation may execute again while a previous object from this allocation site is still owned",
	releaseNotOwned:  "release requires a nil-check that proves the object is live and owned",
	releaseDefer:     "manual release conflicts with scheduled deferred release",
	releaseDup:       "release the same object more than once",
	useNotLive:       "KernelSocket.Write requires a live owned socket reference",
	transferDefer:    "reference was transferred on the successful path; deferred Close would consume it again",
	transferNotOwned: "Kptr transfer requires a live owned input reference",
	nilCheckOutside:  "owned object nil-check occurs outside its live allocation",
	derefNotLive:     "owned object dereference requires a preceding non-nil check and a live ownership reference",
	returnLeak:       "owned object is not released on this return path",
	panicLeak:        "owned object is not released on this panic path",
	exitLeak:         "owned object may reach a function exit without its matching release",
	tailCallLive:     "tail call cannot execute while owned or deferred references are live",
}

var arenaFlowMsgs = linearFlowMessages{
	deferNotOwned:   "deferred Arena.Free requires a nil-check proving the allocation is live",
	deferDup:        "deferred Arena.Free may be registered more than once for the same allocation",
	deferReleased:   "cannot defer Arena.Free for an already released allocation",
	reacquire:       "Arena.Alloc may execute again while an earlier allocation from this site is live",
	releaseNotOwned: "Arena.Free requires a nil-check proving the allocation is live",
	releaseDefer:    "Arena.Free conflicts with a deferred release of the same allocation",
	releaseDup:      "Arena.Free may release the same allocation more than once",
	nilCheckOutside: "arena nil-check occurs outside its live allocation",
	derefNotLive:    "arena dereference requires a non-nil check and a live allocation",
	returnLeak:      "arena allocation is not freed on this return path",
	panicLeak:       "arena allocation is not freed on this panic path",
	exitLeak:        "arena allocation may reach a function exit without Arena.Free or defer Arena.Free",
}

func isManagedKernelBorrowMethod(name string) bool {
	switch name {
	case "Comm", "Registers", "ReadUser", "UnderCgroup", "Threads", "VMAs", "Schedule", "Signal", "SignalGroup", "Tasks", "Descendants":
		return true
	default:
		return false
	}
}

func validateDynamicObjectFlow(fn *FunctionIR, plan *objectOwnershipFunctionPlan, alloc *InstructionIR) error {
	res := mir.ResKptr
	autoRel := false
	if ai, ok := plan.Call(alloc); ok {
		autoRel = ai.AutoRelease
		if ai.Kfunc != "" {
			if _, r, ok := opSpecLifecycle(ai.Kfunc); ok && r != mir.ResNone {
				res = r
			}
		}
	}
	return typestateSolver{fn: fn, alloc: alloc, spec: linearFlowSpec{
		resource: res,
		classify: func(inst *InstructionIR) linearOpKind {
			if inst.Operation == IROpDefer {
				if def, ok := plan.DeferredRelease(inst); ok && def.Origin == alloc {
					return linearOpDeferRelease
				}
			}
			if inst.Operation != IROpCall {
				return linearOpNone
			}
			if inst == alloc {
				return linearOpAcquire
			}
			if oc, ok := plan.Call(inst); ok && oc.Origin == alloc {
				if oc.Kind == dynamicObjectKptrStore || oc.Kind == dynamicObjectKptrSwap {
					return linearOpTransfer
				}
				if lc, _, ok := opSpecLifecycle(oc.Kfunc); ok {
					return lifecycleToLinearOp(lc)
				}
				if oc.Kind == dynamicObjectRelease {
					return linearOpRelease
				}
			}
			return linearOpNone
		},
		uses: func(inst *InstructionIR) bool { return instructionUsesAllocation(fn, inst, alloc, plan) },
		split: func(s objectLifeState, cond ValueID) (objectLifeState, objectLifeState) {
			return splitObjectLife(fn, s, cond, alloc, plan)
		},
		skipDerefCheck: func(inst *InstructionIR) bool {
			return inst.Operation == IROpFieldAddr && inst.FieldIdx == 0 && isKernelSocketPointerType(inst.Type, "")
		},
		checkCallDeref:  func(inst *InstructionIR) bool { return isManagedKernelBorrowMethod(callTargetName(inst.Call)) },
		checkTailCall:   true,
		panicOnDeferred: true,
		autoRelease:     autoRel,
		msgs:            dynamicObjectFlowMsgs,
	}}.verify()
}

func callTargetName(call *CallCommonIR) string {
	if call == nil {
		return ""
	}
	if call.StaticCallee != nil {
		return call.StaticCallee.Name
	}
	if call.StaticExt != nil {
		if call.StaticExt.Origin != nil && call.StaticExt.Origin.Name != "" {
			return call.StaticExt.Origin.Name
		}
		return call.StaticExt.Name
	}
	if call.Method != nil {
		return call.Method.Name()
	}
	return call.Builtin
}

func splitObjectLife(fn *FunctionIR, state objectLifeState, cond ValueID, alloc *InstructionIR, plan *objectOwnershipFunctionPlan) (objectLifeState, objectLifeState) {
	const nonNil = objectLifeOwned | objectLifeDeferred | objectLifeReleased | objectLifeTransferred | objectLifeAbsent
	if ts, fs, ok := splitNilCheck(fn, state, cond, func(id ValueID) bool { return isObjectAllocationValue(fn, id, alloc, plan) }, nonNil); ok {
		return ts, fs
	}
	val := fn.Value(cond)
	if val == nil || val.Def == nil || val.Def.Operation != IROpBinOp ||
		(val.Def.Token != token.EQL && val.Def.Token != token.NEQ) || len(val.Def.Args) < 2 {
		return state, state
	}
	l, r, op := val.Def.Args[0], val.Def.Args[1], val.Def.Token
	isEqNil := func(id ValueID) bool {
		return id != NoValue && ((l == id && isNilIRValue(fn, r)) || (r == id && isNilIRValue(fn, l)))
	}
	allocCall, _ := plan.Call(alloc)
	if (allocCall.Kind == dynamicObjectDialUDP || allocCall.Kind == dynamicObjectKptrAcquire) && allocCall.ErrExtractIR != nil && isEqNil(allocCall.ErrExtractIR.ID) {
		okS, errS := state&nonNil, state&objectLifeNil
		if op == token.EQL {
			return okS, errS
		}
		return errS, okS
	}
	if allocCall.Kind == dynamicObjectKptrSwap && allocCall.ErrExtractIR != nil && isEqNil(allocCall.ErrExtractIR.ID) {
		errS := state & objectLifeNil
		if op == token.EQL {
			return state, errS
		}
		return errS, state
	}
	for _, blk := range fn.Blocks {
		for _, cand := range blk.Instructions {
			ci, ok := plan.Call(cand)
			if !ok || ci.Origin != alloc {
				continue
			}
			var errVal ValueID
			if ci.Kind == dynamicObjectKptrStore {
				errVal = cand.ID
			} else if ci.Kind == dynamicObjectKptrSwap && ci.ErrExtractIR != nil {
				errVal = ci.ErrExtractIR.ID
			}
			if !isEqNil(errVal) {
				continue
			}
			trS := state & (objectLifeTransferred | objectLifeNil | objectLifeAbsent)
			owS := state & (objectLifeOwned | objectLifeDeferred | objectLifeNil | objectLifeAbsent)
			if op == token.EQL {
				return trS, owS
			}
			return owS, trS
		}
	}
	return state, state
}

func isArenaResourceMethod(target any, pkgPath string) bool {
	var sig *types.Signature
	var name string
	switch t := target.(type) {
	case *CallCommonIR:
		if t == nil {
			return false
		}
		name, sig = arenaCallMethodName(t), arenaCallSignature(t)
	case interface {
		Name() string
		Type() types.Type
	}:
		name = t.Name()
		sig, _ = t.Type().(*types.Signature)
	default:
		return false
	}
	if sig == nil || sig.Recv() == nil {
		return false
	}
	if i := strings.IndexByte(name, '['); i >= 0 {
		name = name[:i]
	}
	if name != "Alloc" && name != "Free" {
		return false
	}
	recv := types.Unalias(sig.Recv().Type())
	if ptr, ok := recv.(*types.Pointer); ok {
		recv = types.Unalias(ptr.Elem())
	}
	named, ok := recv.(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == pkgPath && named.Obj().Name() == "Arena"
}

func planArenaOwnership(module *ModuleIR, resources map[string]mapResource, pkgPath string, objectOutput bool) (*arenaCompilation, error) {
	if module == nil || module.Entry == nil {
		return nil, FormatError("ruraq: arena analysis requires a verified module IR")
	}
	comp := &arenaCompilation{Functions: make(map[*FunctionIR]*arenaFunctionPlan)}
	for _, fn := range module.Functions {
		var calls, defers []*InstructionIR
		for _, blk := range fn.Blocks {
			for _, inst := range blk.Instructions {
				if inst.Call == nil || !isArenaResourceMethod(inst.Call, pkgPath) {
					continue
				}
				if inst.Operation == IROpCall {
					calls = append(calls, inst)
				} else if inst.Operation == IROpDefer {
					defers = append(defers, inst)
				}
			}
		}
		if len(calls) == 0 && len(defers) == 0 {
			continue
		}
		var firstPos token.Pos
		if len(calls) != 0 {
			firstPos = calls[0].Position
		} else {
			firstPos = defers[0].Position
		}
		if !objectOutput {
			return nil, resourceSourceError(fn, firstPos, "Arena allocation requires CompileObject so the BPF_MAP_TYPE_ARENA map and kfunc references remain intact")
		}
		if fn.Source == nil || fn.Source.TypesSizes == nil || fn.Source.Fset == nil {
			return nil, resourceSourceError(fn, firstPos, "arena layout requires source metadata and target Go type sizes")
		}
		fp := &arenaFunctionPlan{Function: fn, Calls: make(map[*InstructionIR]arenaOperation), Defers: make(map[*InstructionIR]arenaOperation)}
		comp.Functions[fn] = fp
		resolveArenaGlobal := func(inst *InstructionIR) (*GlobalIR, mapResource, error) {
			if len(inst.Call.Args) == 0 {
				return nil, mapResource{}, resourceSourceError(fn, inst.Position, "Arena methods require a package-level Arena declaration")
			}
			g := arenaGlobalFromValue(fn, inst.Call.Args[0])
			if g == nil {
				return nil, mapResource{}, resourceSourceError(fn, inst.Position, "Arena receiver must be a static package-level declaration")
			}
			res, ok := resources[g.Name]
			if !ok || res.Kind != ebpf.Arena {
				return nil, mapResource{}, resourceSourceError(fn, inst.Position, "Arena declaration was not discovered as a BPF arena map")
			}
			return g, res, nil
		}
		for _, call := range calls {
			g, res, err := resolveArenaGlobal(call)
			if err != nil {
				return nil, err
			}
			mName := arenaCallMethodName(call.Call)
			if mName == "Alloc" {
				if len(call.Call.Args) != 1 || arenaCallResults(call.Call) != 1 {
					return nil, resourceSourceError(fn, call.Position, "Arena.Alloc requires a pointer result")
				}
				objType, err := dynamicObjectType(call.Type)
				if err != nil {
					return nil, resourceSourceError(fn, call.Position, "Arena.Alloc: "+err.Error())
				}
				if !dynamicObjectFieldsSupported(objType, make(map[types.Type]bool)) {
					return nil, resourceSourceError(fn, call.Position, "Arena.Alloc supports only fixed scalar, array, and struct fields")
				}
				objSize := fn.Source.TypesSizes.Sizeof(objType)
				if objSize <= 0 {
					return nil, resourceSourceError(fn, call.Position, "Arena.Alloc element layout must have positive size")
				}
				pages64 := max(uint64(1), (uint64(objSize)+4095)/4096)
				if pages64 > uint64(res.MaxEntries) || pages64 > uint64(^uint32(0)) {
					return nil, resourceSourceError(fn, call.Position, "Arena.Alloc element layout exceeds arena MaxPages capacity")
				}
				pages := uint32(pages64)
				fp.Calls[call] = arenaOperation{Kind: arenaAllocatePages, MapName: res.Name, MapGlobal: g, ValueType: objType, Pages: pages, Instruction: call}
				fp.Allocations = append(fp.Allocations, call)
				continue
			}
			if mName != "Free" || len(call.Call.Args) != 2 || arenaCallResults(call.Call) != 0 {
				return nil, resourceSourceError(fn, call.Position, "Arena.Free requires an owned pointer")
			}
			op, err := planArenaFree(fn, fp, g, res, call.Call.Args[1], call.Position, call)
			if err != nil {
				return nil, err
			}
			fp.Calls[call] = op
		}
		for _, def := range defers {
			if arenaCallMethodName(def.Call) != "Free" || len(def.Call.Args) != 2 || arenaCallResults(def.Call) != 0 {
				return nil, resourceSourceError(fn, def.Position, "deferred Arena.Free requires an owned pointer")
			}
			g, res, err := resolveArenaGlobal(def)
			if err != nil {
				return nil, err
			}
			op, err := planArenaFree(fn, fp, g, res, def.Call.Args[1], def.Position, def)
			if err != nil {
				return nil, err
			}
			fp.Defers[def] = op
		}
		for _, alloc := range fp.Allocations {
			if err := validateArenaLifetime(fn, fp, alloc); err != nil {
				return nil, err
			}
			proof := ProofWitness{
				Rule: ProofOwnership, Function: qualifiedFunctionIR(fn), Position: alloc.Position,
				Subject: "BPF arena allocation lifetime",
				Reason:  "the nullable arena pointer is checked before access, accesses remain within the typed element, and every reachable exit frees the matching page allocation exactly once",
				Origin:  fn.Value(alloc.ID), Target: "bpf_arena_alloc_pages / bpf_arena_free_pages",
			}
			fp.Proofs = append(fp.Proofs, proof)
			module.Proofs = append(module.Proofs, proof)
		}
	}
	if len(comp.Functions) == 0 {
		return nil, nil
	}
	return comp, nil
}

func planArenaFree(fn *FunctionIR, plan *arenaFunctionPlan, g *GlobalIR, res mapResource, ptr ValueID, pos token.Pos, inst *InstructionIR) (arenaOperation, error) {
	origin := ArenaAllocationOrigin(fn, ptr, plan)
	if origin == nil {
		return arenaOperation{}, resourceSourceError(fn, pos, "Arena.Free requires the original local result of Arena.Alloc")
	}
	alloc := plan.Calls[origin]
	pv, ov := fn.Value(ptr), fn.Value(origin.ID)
	if alloc.MapGlobal != g || pv == nil || ov == nil || !types.Identical(types.Unalias(ov.Type), types.Unalias(pv.Type)) {
		return arenaOperation{}, resourceSourceError(fn, pos, "Arena.Free receiver and pointer type must match the originating allocation")
	}
	return arenaOperation{Kind: arenaFree, MapName: res.Name, MapGlobal: g, ValueType: alloc.ValueType, Pages: alloc.Pages, Origin: origin, Instruction: inst}, nil
}

// ArenaAllocationOrigin returns the arena allocation instruction for val.
func ArenaAllocationOrigin(fn *FunctionIR, val ValueID, plan *arenaFunctionPlan) *InstructionIR {
	if fn == nil || plan == nil {
		return nil
	}
	if v := fn.Value(val); v != nil && v.Def != nil && plan.Calls[v.Def].Kind == arenaAllocatePages {
		return v.Def
	}
	return nil
}

func arenaValueHasOrigin(fn *FunctionIR, val, alloc ValueID, _ map[ValueID]bool) bool {
	if val == NoValue {
		return false
	}
	if val == alloc {
		return true
	}
	return mir.EvalValue(fn, val, false, func(v *ValueIR, rec func(ValueID) bool) bool {
		if v.ID == alloc {
			return true
		}
		if v.Def == nil {
			return false
		}
		switch v.Def.Operation {
		case IROpFieldAddr, IROpIndexAddr, IROpConvert, IROpChangeType, IROpChangeInterface, IROpMakeInterface:
			return len(v.Def.Args) != 0 && rec(v.Def.Args[0])
		case IROpMakeClosure:
			for _, b := range v.Def.Args[1:] {
				if rec(b) {
					return true
				}
			}
		case IROpPhi:
			for _, e := range v.Def.PhiEdges {
				if rec(e.Value) {
					return true
				}
			}
		}
		return false
	})
}

func arenaInstructionUsesOrigin(fn *FunctionIR, inst *InstructionIR, alloc ValueID) bool {
	for _, op := range inst.Args {
		if arenaValueHasOrigin(fn, op, alloc, nil) {
			return true
		}
	}
	return false
}

func validateArenaLifetime(fn *FunctionIR, plan *arenaFunctionPlan, alloc *InstructionIR) error {
	for _, blk := range fn.Blocks {
		for _, inst := range blk.Instructions {
			if !arenaInstructionUsesOrigin(fn, inst, alloc.ID) {
				continue
			}
			switch inst.Operation {
			case IROpBinOp:
				if ArenaIsNilComparison(fn, inst, alloc.ID) {
					continue
				}
			case IROpFieldAddr, IROpIndexAddr:
				if len(inst.Args) > 0 && arenaValueHasOrigin(fn, inst.Args[0], alloc.ID, nil) {
					continue
				}
			case IROpStore:
				if len(inst.Args) > 1 && arenaValueHasOrigin(fn, inst.Args[0], alloc.ID, nil) && !arenaValueHasOrigin(fn, inst.Args[1], alloc.ID, nil) {
					continue
				}
			case IROpUnOp:
				if inst.Token == token.MUL && len(inst.Args) != 0 && arenaValueHasOrigin(fn, inst.Args[0], alloc.ID, nil) {
					continue
				}
			case IROpCall:
				if op, ok := plan.Calls[inst]; ok && op.Kind == arenaFree && op.Origin == alloc {
					continue
				}
				if inst.Call != nil && inst.Call.StaticExt != nil && inst.Call.StaticExt.PkgPath == "sync/atomic" {
					continue
				}
			case IROpDefer:
				if op, ok := plan.Defers[inst]; ok && op.Origin == alloc {
					continue
				}
			}
			return resourceSourceError(fn, inst.Position, "arena pointer may only be nil-checked, accessed while live, and released with Arena.Free or defer Arena.Free; aliases, returns, stores, callbacks, and ordinary calls are not proven safe")
		}
	}
	return typestateSolver{fn: fn, alloc: alloc, spec: linearFlowSpec{
		resource: mir.ResArena,
		classify: func(inst *InstructionIR) linearOpKind {
			if inst.Operation == IROpDefer {
				if op, ok := plan.Defers[inst]; ok && op.Origin == alloc {
					return linearOpDeferRelease
				}
			}
			if inst.Operation == IROpCall {
				if inst == alloc {
					return linearOpAcquire
				}
				if op, ok := plan.Calls[inst]; ok && op.Kind == arenaFree && op.Origin == alloc {
					return linearOpRelease
				}
			}
			return linearOpNone
		},
		uses: func(inst *InstructionIR) bool { return arenaInstructionUsesOrigin(fn, inst, alloc.ID) },
		split: func(s objectLifeState, cond ValueID) (objectLifeState, objectLifeState) {
			return SplitArenaLife(fn, s, cond, alloc.ID)
		},
		msgs: arenaFlowMsgs,
	}}.verify()
}

// SplitArenaLife refines arena typestate across a nil-check branch.
func SplitArenaLife(fn *FunctionIR, state ObjectLifeState, cond, alloc ValueID) (ObjectLifeState, ObjectLifeState) {
	ts, fs, _ := splitNilCheck(fn, state, cond, func(id ValueID) bool { return id == alloc }, objectLifeOwned|objectLifeDeferred|objectLifeReleased|objectLifeAbsent)
	return ts, fs
}

// ArenaIsNilComparison reports whether inst compares alloc against nil.
func ArenaIsNilComparison(fn *FunctionIR, inst *InstructionIR, alloc ValueID) bool {
	if (inst.Token != token.EQL && inst.Token != token.NEQ) || len(inst.Args) != 2 {
		return false
	}
	l, r := inst.Args[0], inst.Args[1]
	return (l == alloc && isNilIRValue(fn, r)) || (r == alloc && isNilIRValue(fn, l))
}

func arenaGlobalFromValue(fn *FunctionIR, id ValueID) *GlobalIR {
	return mir.GlobalFromValue(fn, id, nil)
}

func arenaCallMethodName(call *CallCommonIR) string {
	if call == nil {
		return ""
	}
	name := ""
	if call.StaticCallee != nil {
		name = call.StaticCallee.Name
	} else if call.StaticExt != nil {
		name = call.StaticExt.Name
	}
	if i := strings.IndexByte(name, '['); i >= 0 {
		name = name[:i]
	}
	return name
}

func arenaCallResults(call *CallCommonIR) int {
	if sig := arenaCallSignature(call); sig != nil {
		return sig.Results().Len()
	}
	return -1
}

func arenaCallSignature(call *CallCommonIR) *types.Signature {
	if call == nil {
		return nil
	}
	if call.StaticCallee != nil {
		return call.StaticCallee.Signature
	}
	if call.StaticExt != nil {
		return call.StaticExt.Signature
	}
	return nil
}

// Exported concurrency, kptr, dynamic object ownership, and arena API for root package internal.
type (
	ChannelCompilation          = channelCompilation
	ChannelResource             = channelResource
	LocalChannelResource        = localChannelResource
	ChannelSelect               = channelSelect
	ChannelCase                 = channelCase
	ChannelResolution           = channelResolution
	AsyncCompilation            = asyncCompilation
	AsyncSite                   = asyncSite
	AsyncKfuncIDs               = asyncKfuncIDs
	DynamicObjectCompilation    = dynamicObjectCompilation
	ObjectOwnershipFunctionPlan = objectOwnershipFunctionPlan
	DynamicObjectCall           = dynamicObjectCall
	ObjectCallee                = objectCallee
	ArenaCompilation            = arenaCompilation
	ArenaFunctionPlan           = arenaFunctionPlan
	ArenaOperation              = arenaOperation
	ObjectLifeState             = objectLifeState
)

const (
	AsyncWorkItemCount          = asyncWorkItemCount
	AsyncStateOffset            = asyncStateOffset
	AsyncStateUninitialized     = asyncStateUninitialized
	AsyncStateInitializing      = asyncStateInitializing
	AsyncStateIdle              = asyncStateIdle
	AsyncStateBusy              = asyncStateBusy
	AsyncStateDead              = asyncStateDead
	AsyncTimerSite              = asyncTimerSite
	BPFResLockKfunc             = bpfResLockKfunc
	BPFResUnlockKfunc           = bpfResUnlockKfunc
	BPFWQInitKfunc              = bpfWQInitKfunc
	BPFWQSetCallbackKfunc       = bpfWQSetCallbackKfunc
	BPFWQSetCallbackImpl        = bpfWQSetCallbackImpl
	BPFWQStartKfunc             = bpfWQStartKfunc
	ChannelHeadOffset           = channelHeadOffset
	ChannelTailOffset           = channelTailOffset
	ChannelCountOffset          = channelCountOffset
	ChannelSlotsOffset          = channelSlotsOffset
	LocalChannelClosedOffset    = localChannelClosedOffset
	LocalChannelCapacityOffset  = localChannelCapacityOffset
	LocalChannelSlotsOffset     = localChannelSlotsOffset
	MaxChannelBufferBytes       = maxChannelBufferBytes
	MaxChannelDiagnostics       = maxChannelDiagnostics
	ChannelDiagnosticsMap       = channelDiagnosticsMap
	ChannelMapReadOnlyUser      = channelMapReadOnlyUser
	BPFResSpinLockTypeName      = bpfResSpinLockTypeName
	AsyncMapNamePrefix          = asyncMapNamePrefix
	AsyncPayloadOffset          = asyncPayloadOffset
	DynamicObjectAllocate       = dynamicObjectAllocate
	DynamicObjectRelease        = dynamicObjectRelease
	DynamicObjectKptrSet        = dynamicObjectKptrSet
	DynamicObjectKptrClear      = dynamicObjectKptrClear
	DynamicObjectKptrSwap       = dynamicObjectKptrSwap
	DynamicObjectKptrStore      = dynamicObjectKptrStore
	DynamicObjectKptrAcquire    = dynamicObjectKptrAcquire
	DynamicObjectDialUDP        = dynamicObjectDialUDP
	DynamicObjectSocketWrite    = dynamicObjectSocketWrite
	DynamicObjectSocketRelease  = dynamicObjectSocketRelease
	DynamicObjectBinaryFile     = dynamicObjectBinaryFile
	DynamicObjectFileReadAt     = dynamicObjectFileReadAt
	DynamicObjectFragmentReader = dynamicObjectFragmentReader
	KsockOpWrite                = ksockOpWrite
	KsockOpSendTo               = ksockOpSendTo
	TaskAcquireKfunc            = taskAcquireKfunc
	TaskReleaseKfunc            = taskReleaseKfunc
	ArenaAllocatePages          = arenaAllocatePages
	ArenaFree                   = arenaFree
	ObjectLifeNil               = objectLifeNil
	ObjectLifeOwned             = objectLifeOwned
)

// IsChannelType reports whether t is a Go channel type.
func IsChannelType(t types.Type) bool { return isChannelType(t) }

func ChannelResolutionCapacity(r channelResolution) uint32 { return channelResolutionCapacity(r) }

func ChannelResolutionElement(r channelResolution) (types.Type, int, int) {
	return channelResolutionElement(r)
}

func SelectionHasBufferedChannel(s channelSelect) bool { return selectionHasBufferedChannel(s) }

// SelectionHasPersistentChannel reports whether s selects over a persistent channel.
func SelectionHasPersistentChannel(s channelSelect) bool { return selectionHasPersistentChannel(s) }

// AsyncQualifiedFunction returns the qualified name of async function fn.
func AsyncQualifiedFunction(fn *FunctionIR) string { return asyncQualifiedFunction(fn) }

func AsyncLaunchTargetIR(p *FunctionIR, c *CallCommonIR) (*FunctionIR, *InstructionIR, error) {
	return asyncLaunchTargetIR(p, c)
}

func AsyncClosureBindings(c *InstructionIR) []ValueID { return asyncClosureBindings(c) }

func SupportedAsyncClosureIR(p *FunctionIR, c *InstructionIR, t *FunctionIR) bool {
	return supportedAsyncClosureIR(p, c, t)
}

func AsyncStaticFunctionArgument(p *FunctionIR, id ValueID) (*FunctionIR, *InstructionIR, bool) {
	return asyncStaticFunctionArgument(p, id)
}

func IsTimeAfterFuncCallIR(fn *FunctionIR, c *CallCommonIR) bool { return isTimeAfterFuncCallIR(fn, c) }

func ResolveTimeOperationExternal(fn *ExternalFunc) (string, bool) {
	return resolveTimeOperationExternal(fn)
}

func IsTimeAfterFuncExternal(fn *ExternalFunc) bool { return isTimeAfterFuncExternal(fn) }

func PlanDynamicObjectOwnership(m *ModuleIR, r map[string]mapResource, p string, al bool) (*dynamicObjectCompilation, error) {
	return planDynamicObjectOwnership(m, r, p, al)
}

func PlanArenaOwnership(m *ModuleIR, r map[string]mapResource, p string, al bool) (*arenaCompilation, error) {
	return planArenaOwnership(m, r, p, al)
}

func ObjectCalleeForCall(m *ModuleIR, fn *FunctionIR, i *InstructionIR) objectCallee {
	return objectCalleeForCall(m, fn, i)
}

func ObjectConcreteType(m *ModuleIR, fn *FunctionIR, id ValueID, s map[ValueID]bool) types.Type {
	return objectConcreteType(m, fn, id, s)
}

func ObjectConcreteValueType(m *ModuleIR, fn *FunctionIR, id ValueID) types.Type {
	return objectConcreteValueType(m, fn, id)
}

func IsDynamicObjectIntrinsicIR(c objectCallee, p string) bool {
	return isDynamicObjectIntrinsicIR(c, p)
}

func IsObjectFileReaderIntrinsic(c objectCallee, p string) bool {
	return isObjectFileReaderIntrinsic(c, p)
}

// IsObjectReaderAt reports whether c is an io.ReaderAt method call.
func IsObjectReaderAt(c objectCallee, p string) bool { return isObjectReaderAt(c, p) }

// IsObjectWriteString reports whether c is a WriteString method call.
func IsObjectWriteString(c objectCallee) bool { return isObjectWriteString(c) }

func IsArenaResourceMethod(c *CallCommonIR, p string) bool { return isArenaResourceMethod(c, p) }

func ResolveKptrMethodIR(c objectCallee, p string) (kptrMethodKind, types.Type, bool) {
	return resolveKptrMethodIR(c, p)
}

func ResolveKernelSocketOpIR(c objectCallee, p string) (kernelSocketOpKind, bool) {
	return resolveKernelSocketOpIR(c, p)
}

func ArenaValueHasOrigin(fn *FunctionIR, v, a ValueID, s map[ValueID]bool) bool {
	return arenaValueHasOrigin(fn, v, a, s)
}

const (
	maxExplicitPanicDefers = 3
	maxRepeatedDefers      = 8
)

type deferSourceLocation struct {
	statement *ast.DeferStmt
	loop      *ast.ForStmt
	loopCount int
}

type deferSourceVisitor struct {
	path      []ast.Node
	locations []deferSourceLocation
	root      ast.Node
}

func (v *deferSourceVisitor) Visit(node ast.Node) ast.Visitor {
	if node == nil {
		if len(v.path) != 0 {
			v.path = v.path[:len(v.path)-1]
		}
		return v
	}
	if _, ok := node.(*ast.FuncLit); ok && node != v.root {
		return nil
	}
	v.path = append(v.path, node)
	statement, ok := node.(*ast.DeferStmt)
	if !ok {
		return v
	}
	location := deferSourceLocation{statement: statement}
	for _, parent := range v.path[:len(v.path)-1] {
		switch loop := parent.(type) {
		case *ast.ForStmt:
			location.loop = loop
			location.loopCount++
		case *ast.RangeStmt:
			location.loopCount++
		}
	}
	v.locations = append(v.locations, location)
	return v
}

func functionBodySyntax(node ast.Node) *ast.BlockStmt {
	switch syntax := node.(type) {
	case *ast.FuncDecl:
		return syntax.Body
	case *ast.FuncLit:
		return syntax.Body
	default:
		return nil
	}
}

func alignDeferOffset(offset, alignment int64) int64 {
	if alignment <= 1 {
		return offset
	}
	return (offset + alignment - 1) / alignment * alignment
}

// ExplicitPanicRecoveryPlanIR describes the bounded recovery form using only
// values and instructions from the compiler IR.
type ExplicitPanicRecoveryPlanIR struct {
	Defers  []*InstructionIR
	Panic   *InstructionIR
	Send    *InstructionIR
	Site    *InstructionIR
	Result  *InstructionIR
	Recover *InstructionIR
}

func planExplicitPanicRecoveryIR(function *FunctionIR, blocks []*BlockIR) (ExplicitPanicRecoveryPlanIR, bool) {
	if function == nil {
		return ExplicitPanicRecoveryPlanIR{}, false
	}
	var panicSite *InstructionIR
	for _, block := range blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpPanic {
				continue
			}
			if panicSite != nil {
				return ExplicitPanicRecoveryPlanIR{}, false
			}
			panicSite = instruction
		}
	}
	if panicSite == nil {
		return ExplicitPanicRecoveryPlanIR{}, false
	}
	return planPanicRecoveryAtSiteIR(function, blocks, panicSite)
}

func planClosedChannelSendRecoveryIR(function *FunctionIR, blocks []*BlockIR, send *InstructionIR) (ExplicitPanicRecoveryPlanIR, bool) {
	if send == nil || send.Operation != IROpSend {
		return ExplicitPanicRecoveryPlanIR{}, false
	}
	return planPanicRecoveryAtSiteIR(function, blocks, send)
}

func planPanicRecoveryAtSiteIR(function *FunctionIR, blocks []*BlockIR, site *InstructionIR) (ExplicitPanicRecoveryPlanIR, bool) {
	var plan ExplicitPanicRecoveryPlanIR
	if function == nil || function.Signature == nil || len(function.Blocks) == 0 ||
		function.Signature.Recv() != nil || function.Signature.Params().Len() > 5 ||
		function.Signature.Results().Len() != 1 || len(blocks) == 0 || site == nil ||
		site.Block == nil || site.Block.Function != function {
		return plan, false
	}
	for index := range function.Signature.Params().Len() {
		if !isScalar(function.Signature.Params().At(index).Type()) {
			return plan, false
		}
	}
	orderedBlocks, ok := topologicalUnwindBlocksIR(function, blocks)
	if !ok {
		return plan, false
	}
	resultType := function.Signature.Results().At(0).Type()
	resultName := function.Signature.Results().At(0).Name()
	if resultName == "" || !isScalar(resultType) {
		return plan, false
	}

	var allocations []*InstructionIR
	var closures []*InstructionIR
	var payload *InstructionIR
	var explicitPanics []*InstructionIR
	var sends []*InstructionIR
	siteFound := false
	for _, block := range orderedBlocks {
		for _, instruction := range block.Instructions {
			if instruction == site {
				siteFound = true
			}
			switch instruction.Operation {
			case IROpAlloc:
				// SSA gives this allocation the named result variable's source
				// position. IR preserves that position without needing the SSA
				// allocation comment.
				if instruction.Position != function.Signature.Results().At(0).Pos() {
					return plan, false
				}
				allocations = append(allocations, instruction)
			case IROpMakeClosure:
				closures = append(closures, instruction)
			case IROpMakeInterface:
				if payload != nil {
					return plan, false
				}
				payload = instruction
			case IROpDefer:
				plan.Defers = append(plan.Defers, instruction)
			case IROpPanic:
				explicitPanics = append(explicitPanics, instruction)
			case IROpSend:
				sends = append(sends, instruction)
			}
		}
	}
	if !siteFound || len(allocations) != 1 || len(plan.Defers) == 0 ||
		len(plan.Defers) > maxExplicitPanicDefers || len(closures) != len(plan.Defers) {
		return ExplicitPanicRecoveryPlanIR{}, false
	}
	switch site.Operation {
	case IROpPanic:
		if len(explicitPanics) != 1 || explicitPanics[0] != site || payload == nil ||
			!instructionDominatesIR(payload, site) || len(site.Block.Successors) != 0 ||
			len(site.Args) != 1 || site.Args[0] != payload.ID ||
			len(payload.Args) != 1 || !constantPanicPayloadIR(function.Value(payload.Args[0])) {
			return ExplicitPanicRecoveryPlanIR{}, false
		}
		plan.Panic = site
	case IROpSend:
		if len(blocks) != 1 || len(explicitPanics) != 0 || len(sends) != 1 || sends[0] != site ||
			payload != nil || site.Block == nil || len(site.Block.Successors) != 0 {
			return ExplicitPanicRecoveryPlanIR{}, false
		}
		plan.Send = site
	default:
		return ExplicitPanicRecoveryPlanIR{}, false
	}
	plan.Site = site
	plan.Result = allocations[0]
	resultPointer, ok := types.Unalias(plan.Result.Type).Underlying().(*types.Pointer)
	if !ok || !types.Identical(types.Unalias(resultPointer.Elem()), types.Unalias(resultType)) {
		return ExplicitPanicRecoveryPlanIR{}, false
	}
	closureSet := make(map[*InstructionIR]bool, len(closures))
	for _, closure := range closures {
		closureSet[closure] = true
	}
	recoverIndex := -1
	for index, deferred := range plan.Defers {
		if !instructionDominatesIR(deferred, site) || deferred.Call == nil {
			return ExplicitPanicRecoveryPlanIR{}, false
		}
		closure, callee, ok := closureForDeferredCallIR(function, deferred.Call)
		if !ok || !closureSet[closure] || !instructionDominatesIR(closure, deferred) ||
			len(deferred.Call.Args) != 0 || len(closure.Args) != 2 ||
			closure.Args[1] != plan.Result.ID || len(callee.FreeVars) != 1 {
			return ExplicitPanicRecoveryPlanIR{}, false
		}
		freeVar := callee.Value(callee.FreeVars[0])
		if freeVar == nil || !types.Identical(types.Unalias(freeVar.Type), types.Unalias(plan.Result.Type)) {
			return ExplicitPanicRecoveryPlanIR{}, false
		}
		delete(closureSet, closure)
		recoverCall, valid := explicitDeferredResultClosureIR(callee, resultType)
		if !valid {
			return ExplicitPanicRecoveryPlanIR{}, false
		}
		if recoverCall != nil {
			if plan.Recover != nil {
				return ExplicitPanicRecoveryPlanIR{}, false
			}
			plan.Recover = recoverCall
			recoverIndex = index
		}
	}
	if len(closureSet) != 0 || plan.Recover == nil || recoverIndex != len(plan.Defers)-1 {
		return ExplicitPanicRecoveryPlanIR{}, false
	}
	return plan, true
}

func topologicalUnwindBlocksIR(function *FunctionIR, blocks []*BlockIR) ([]*BlockIR, bool) {
	reachable := make(map[*BlockIR]bool, len(blocks))
	for _, block := range blocks {
		if block == nil || block.Function != function {
			return nil, false
		}
		reachable[block] = true
	}
	if function == nil || len(function.Blocks) == 0 || !reachable[function.Blocks[0]] {
		return nil, false
	}
	indegree := make(map[*BlockIR]int, len(blocks))
	for _, block := range blocks {
		for _, predecessor := range block.Predecessors {
			if reachable[predecessor] {
				indegree[block]++
			}
		}
	}
	ready := make([]*BlockIR, 0, len(blocks))
	for _, block := range blocks {
		if indegree[block] == 0 {
			ready = append(ready, block)
		}
	}
	less := func(i, j int) bool { return ready[i].Index < ready[j].Index }
	sort.Slice(ready, less)
	ordered := make([]*BlockIR, 0, len(blocks))
	for len(ready) != 0 {
		block := ready[0]
		ready = ready[1:]
		ordered = append(ordered, block)
		for _, successor := range block.Successors {
			if !reachable[successor] {
				continue
			}
			indegree[successor]--
			if indegree[successor] == 0 {
				ready = append(ready, successor)
				sort.Slice(ready, less)
			}
		}
	}
	if len(ordered) != len(blocks) {
		return nil, false
	}
	return ordered, true
}

func instructionDominatesIR(dominator, instruction *InstructionIR) bool {
	if dominator == nil || instruction == nil || dominator.Block == nil || instruction.Block == nil ||
		dominator.Block.Function != instruction.Block.Function {
		return false
	}
	if dominator.Block != instruction.Block {
		return dominator.Block.Dominates(instruction.Block)
	}
	for _, candidate := range dominator.Block.Instructions {
		if candidate == dominator {
			return true
		}
		if candidate == instruction {
			return false
		}
	}
	return false
}

func constantPanicPayloadIR(value *ValueIR) bool {
	return value != nil && value.Kind == ValConst && value.Const != nil && value.Const.Kind() != constant.Unknown
}

func closureForDeferredCallIR(function *FunctionIR, call *CallCommonIR) (*InstructionIR, *FunctionIR, bool) {
	if function == nil || call == nil || call.StaticCallee == nil {
		return nil, nil, false
	}
	value := function.Value(call.Value)
	if value == nil || value.Def == nil || value.Def.Operation != IROpMakeClosure ||
		len(value.Def.Args) == 0 || call.StaticCallee != closureTargetIR(function, value.Def) {
		return nil, nil, false
	}
	return value.Def, call.StaticCallee, true
}

func closureTargetIR(function *FunctionIR, closure *InstructionIR) *FunctionIR {
	if function == nil || closure == nil || closure.Operation != IROpMakeClosure || len(closure.Args) == 0 {
		return nil
	}
	value := function.Value(closure.Args[0])
	if value == nil || value.Kind != ValFunc {
		return nil
	}
	return value.Callee
}

func explicitDeferredResultClosureIR(function *FunctionIR, resultType types.Type) (*InstructionIR, bool) {
	if function == nil || function.Signature == nil || function.Signature.Recv() != nil ||
		function.Signature.Params().Len() != 0 || function.Signature.Results().Len() != 0 ||
		len(function.FreeVars) != 1 || len(function.Blocks) != 1 || len(function.Blocks[0].Successors) != 0 {
		return nil, false
	}
	block := function.Blocks[0]
	var store *InstructionIR
	var recoverCall *InstructionIR
	storePosition, recoverPosition, returnPosition := -1, -1, -1
	for index, instruction := range block.Instructions {
		switch instruction.Operation {
		case IROpStore:
			if store != nil || len(instruction.Args) != 2 || instruction.Args[0] != function.FreeVars[0] {
				return nil, false
			}
			value := function.Value(instruction.Args[1])
			if value == nil || !isScalar(value.Type) || !types.AssignableTo(value.Type, resultType) ||
				!explicitResultExpressionIR(instruction.Args[1], function, resultType, make(map[ValueID]bool)) {
				return nil, false
			}
			store, storePosition = instruction, index
		case IROpCall:
			if !isRecoverBuiltinCallIR(instruction) || recoverCall != nil || !recoverResultIsDiscardedIR(function, instruction) {
				return nil, false
			}
			recoverCall, recoverPosition = instruction, index
		case IROpReturn:
			if len(instruction.Args) != 0 || returnPosition >= 0 {
				return nil, false
			}
			returnPosition = index
		case IROpBinOp, IROpUnOp:
			if !explicitResultExpressionIR(instruction.ID, function, resultType, make(map[ValueID]bool)) {
				return nil, false
			}
		default:
			return nil, false
		}
	}
	if store == nil || returnPosition < 0 || returnPosition != len(block.Instructions)-1 ||
		storePosition < 0 || storePosition >= returnPosition {
		return nil, false
	}
	if recoverCall != nil && (storePosition >= recoverPosition || recoverPosition >= returnPosition) {
		return nil, false
	}
	return recoverCall, true
}

func explicitResultExpressionIR(id ValueID, function *FunctionIR, resultType types.Type, seen map[ValueID]bool) bool {
	if id == NoValue || seen[id] {
		return id != NoValue
	}
	seen[id] = true
	value := function.Value(id)
	if value == nil {
		return false
	}
	if value.Kind == ValConst {
		return value.Const != nil && isScalar(value.Type) && types.AssignableTo(value.Type, resultType)
	}
	if !isScalar(value.Type) || !types.AssignableTo(value.Type, resultType) || value.Def == nil {
		return false
	}
	switch value.Def.Operation {
	case IROpUnOp:
		return value.Def.Token == token.MUL && len(value.Def.Args) == 1 &&
			value.Def.Args[0] == function.FreeVars[0] &&
			types.Identical(types.Unalias(value.Type), types.Unalias(resultType))
	case IROpBinOp:
		if len(value.Def.Args) != 2 {
			return false
		}
		switch value.Def.Token {
		case token.ADD, token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT:
		default:
			return false
		}
		left := function.Value(value.Def.Args[0])
		right := function.Value(value.Def.Args[1])
		return left != nil && right != nil && types.AssignableTo(left.Type, resultType) &&
			types.AssignableTo(right.Type, resultType) &&
			explicitResultExpressionIR(left.ID, function, resultType, seen) &&
			explicitResultExpressionIR(right.ID, function, resultType, seen)
	default:
		return false
	}
}

func recoverResultIsDiscardedIR(function *FunctionIR, call *InstructionIR) bool {
	if function == nil || call == nil || call.ID == NoValue {
		return false
	}
	value := function.Value(call.ID)
	return value != nil && len(value.Users) == 0
}

func recoverCallHasExplicitPanicPlanIR[T any](call *InstructionIR, functions map[*FunctionIR]T) bool {
	if !isRecoverBuiltinCallIR(call) || call.Block == nil || call.Block.Function == nil {
		return false
	}
	closure := call.Block.Function
	parent := closure.Parent
	if parent == nil {
		return false
	}
	if _, reachable := functions[parent]; !reachable {
		return false
	}
	plan, ok := planExplicitPanicRecoveryIR(parent, parent.Blocks)
	if !ok {
		for _, block := range parent.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpSend {
					continue
				}
				if candidate, supported := planClosedChannelSendRecoveryIR(parent, parent.Blocks, instruction); supported && candidate.Recover == call {
					plan, ok = candidate, true
					break
				}
			}
			if ok {
				break
			}
		}
	}
	if !ok || plan.Recover != call {
		return false
	}
	for _, deferred := range plan.Defers {
		if deferred.Call != nil && deferred.Call.StaticCallee == closure {
			return true
		}
	}
	return false
}

func isRecoverBuiltinCallIR(call *InstructionIR) bool {
	return call != nil && call.Operation == IROpCall && call.Call != nil && call.Call.Builtin == "recover"
}

func recoverAlwaysReturnsNilIR[T any](call *InstructionIR, functions map[*FunctionIR]T) bool {
	if !isRecoverBuiltinCallIR(call) || call.Block == nil || call.Block.Function == nil {
		return false
	}
	target := call.Block.Function
	for caller := range functions {
		if caller == nil {
			continue
		}
		for _, block := range caller.Blocks {
			for _, instruction := range block.Instructions {
				if instruction.Operation != IROpDefer || instruction.Call == nil {
					continue
				}
				if instruction.Call.StaticCallee == target {
					return false
				}
				value := caller.Value(instruction.Call.Value)
				if value != nil && value.Def != nil && closureTargetIR(caller, value.Def) == target {
					return false
				}
			}
		}
	}
	return true
}

func recoverTypeAssertAlwaysFailsIR[T any](assertion *InstructionIR, functions map[*FunctionIR]T) bool {
	if assertion == nil || assertion.Operation != IROpTypeAssert || !assertion.CommaOk || !isScalar(assertion.Asserted) ||
		assertion.Block == nil || assertion.Block.Function == nil || len(assertion.Args) != 1 {
		return false
	}
	value := assertion.Block.Function.Value(assertion.Args[0])
	return value != nil && value.Def != nil && recoverAlwaysReturnsNilIR(value.Def, functions)
}

func recoverNilComparisonIR[T any](operation *InstructionIR, functions map[*FunctionIR]T) (bool, bool) {
	if operation == nil || operation.Operation != IROpBinOp ||
		operation.Token != token.EQL && operation.Token != token.NEQ || len(operation.Args) != 2 ||
		operation.Block == nil || operation.Block.Function == nil {
		return false, false
	}
	call, nilID := recoverComparisonOperandsIR(operation)
	if call == nil || !isNilIRConstant(operation.Block.Function.Value(nilID)) || !recoverAlwaysReturnsNilIR(call, functions) {
		return false, false
	}
	return operation.Token == token.EQL, true
}

func recoverComparisonOperandsIR(operation *InstructionIR) (*InstructionIR, ValueID) {
	if operation == nil || operation.Block == nil || operation.Block.Function == nil || len(operation.Args) != 2 {
		return nil, NoValue
	}
	function := operation.Block.Function
	for index, id := range operation.Args {
		value := function.Value(id)
		if value != nil && value.Def != nil && isRecoverBuiltinCallIR(value.Def) {
			return value.Def, operation.Args[1-index]
		}
	}
	return nil, NoValue
}

func isNilIRConstant(value *ValueIR) bool {
	return value != nil && value.Kind == ValConst && value.Const == nil
}

func recoverResultUsesSupportedOperationsIR[T any](call *InstructionIR, functions map[*FunctionIR]T) bool {
	if call == nil || call.Block == nil || call.Block.Function == nil {
		return false
	}
	value := call.Block.Function.Value(call.ID)
	if value == nil {
		return false
	}
	for _, referrer := range value.Users {
		switch referrer.Operation {
		case IROpBinOp:
			if _, ok := recoverNilComparisonIR(referrer, functions); !ok {
				return false
			}
		case IROpTypeAssert:
			if len(referrer.Args) != 1 || referrer.Args[0] != call.ID {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// RepeatedDeferPlanIR is the ValueID-based form of repeatedDeferPlan.
type RepeatedDeferPlanIR struct {
	MaxCalls      int
	Arguments     []ValueID
	ArgumentTypes []types.Type
	ArgumentSizes []int64
	ArgumentAlign []int64
	ArgumentSlots []int64
	RecordOffset  int64
	RecordSize    int64
	CountOffset   int64
	TotalSize     int64
	Alignment     int64
}

func deferredCallsForAnalysisIR(function *FunctionIR, analysis *functionAnalysis) ([]*InstructionIR, bool) {
	if function == nil || analysis == nil {
		return nil, false
	}
	// A recovered explicit panic has no ordinary RunDefers edge in its panic
	// block. Its verified plan already proves that every registered defer is
	// ordered before the panic and that the final closure recovers it, so use
	// that plan for semantic validation and lowering as well as panic handling.
	if unwind, ok := planExplicitPanicRecoveryIR(function, function.Blocks); ok {
		return unwind.Defers, true
	}
	if deferred, ok := deferredCallsForBlocksIR(function, function.Blocks); ok {
		return deferred, true
	}
	if len(analysis.DeferLoopPlansIR) != 1 {
		return nil, false
	}
	var repeated *InstructionIR
	for candidate := range analysis.DeferLoopPlansIR {
		repeated = candidate
	}
	count := 0
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation == IROpDefer {
				count++
			}
		}
	}
	if repeated == nil || count != 1 || analysis.DeferLoopPlansIR[repeated].MaxCalls <= 0 {
		return nil, false
	}
	return []*InstructionIR{repeated}, true
}

func deferredCallsForBlocksIR(function *FunctionIR, blocks []*BlockIR) ([]*InstructionIR, bool) {
	if function == nil || len(blocks) == 0 {
		return nil, false
	}
	orderedBlocks, ok := topologicalUnwindBlocksIR(function, blocks)
	if !ok {
		return deferredCallsWithLoopsIR(function, blocks)
	}
	const (
		deferRun0 uint8 = 1 << iota
		deferRun1
	)
	var (
		ordered    []*InstructionIR
		seenReturn bool
		errAbort   = FormatError("defer")
	)
	_, err := solveFuncCFG(function, orderedBlocks, deferRun0,
		func(dst *uint8, src, _ uint8) bool {
			if merged := *dst | src; merged != *dst {
				*dst = merged
				return true
			}
			return false
		},
		func(block *BlockIR, state uint8, emit func(*BlockIR, uint8)) error {
			blockReturns := false
			for _, instruction := range block.Instructions {
				switch instruction.Operation {
				case IROpDefer:
					if state != deferRun0 {
						return errAbort
					}
					ordered = append(ordered, instruction)
				case IROpRunDefers:
					if state != deferRun0 {
						return errAbort
					}
					state = deferRun1
				case IROpReturn:
					seenReturn, blockReturns = true, true
					if state != deferRun1 {
						return errAbort
					}
				case IROpPanic:
					if len(block.Successors) != 0 {
						return errAbort
					}
					blockReturns = true
				default:
				}
			}
			if len(block.Successors) == 0 && !blockReturns {
				return errAbort
			}
			for _, succ := range block.Successors {
				emit(succ, state)
			}
			return nil
		},
	)
	if err != nil || len(ordered) == 0 || !seenReturn {
		return nil, false
	}
	return ordered, true
}

// deferredCallsWithLoopsIR handles non-loop defer statements in functions whose
// CFG contains loops elsewhere. Every defer and RunDefers site must lie outside
// all cycles, execute at most once before normal return, and obey a unique
// dominance order so LIFO execution is statically unambiguous.
func deferredCallsWithLoopsIR(function *FunctionIR, blocks []*BlockIR) ([]*InstructionIR, bool) {
	if function == nil || len(blocks) == 0 {
		return nil, false
	}
	reachable := make(map[*BlockIR]bool, len(blocks))
	for _, block := range blocks {
		reachable[block] = true
	}
	canReach := func(src, dst *BlockIR) bool {
		if src == nil || dst == nil {
			return false
		}
		visited := make(map[*BlockIR]bool, len(blocks))
		queue := make([]*BlockIR, 0, len(src.Successors))
		for _, succ := range src.Successors {
			if reachable[succ] && !visited[succ] {
				visited[succ] = true
				queue = append(queue, succ)
			}
		}
		for len(queue) > 0 {
			cur := queue[0]
			queue = queue[1:]
			if cur == dst {
				return true
			}
			for _, succ := range cur.Successors {
				if reachable[succ] && !visited[succ] {
					visited[succ] = true
					queue = append(queue, succ)
				}
			}
		}
		return false
	}

	var defers []*InstructionIR
	var runs []*InstructionIR
	instIndex := make(map[*InstructionIR]int)
	seenReturn := false
	for _, block := range blocks {
		seenRunInBlock := false
		blockReturns := false
		for idx, inst := range block.Instructions {
			instIndex[inst] = idx
			switch inst.Operation {
			case IROpDefer:
				if seenRunInBlock || canReach(block, block) {
					return nil, false
				}
				defers = append(defers, inst)
			case IROpRunDefers:
				if seenRunInBlock || canReach(block, block) {
					return nil, false
				}
				seenRunInBlock = true
				runs = append(runs, inst)
			case IROpReturn:
				seenReturn = true
				blockReturns = true
				if !seenRunInBlock {
					return nil, false
				}
			case IROpPanic:
				if len(block.Successors) != 0 {
					return nil, false
				}
				blockReturns = true
			}
		}
		if len(block.Successors) == 0 && !blockReturns {
			return nil, false
		}
	}
	if len(defers) == 0 || !seenReturn {
		return nil, false
	}
	for _, run := range runs {
		for _, d := range defers {
			if canReach(run.Block, d.Block) {
				return nil, false
			}
		}
		for _, otherRun := range runs {
			if canReach(run.Block, otherRun.Block) {
				return nil, false
			}
		}
	}
	if len(defers) > 1 {
		// Require a strict total dominance order across all defer sites.
		for i := 0; i < len(defers); i++ {
			for j := i + 1; j < len(defers); j++ {
				a, b := defers[i], defers[j]
				if a.Block == b.Block {
					continue
				}
				if !a.Block.Dominates(b.Block) && !b.Block.Dominates(a.Block) {
					return nil, false
				}
			}
		}
		sort.SliceStable(defers, func(i, j int) bool {
			a, b := defers[i], defers[j]
			if a.Block == b.Block {
				return instIndex[a] < instIndex[b]
			}
			return a.Block.Dominates(b.Block)
		})
	}
	return defers, true
}

func planRepeatedDeferDetailsIR(function *FunctionIR, info *types.Info, blocks []*BlockIR, sizes types.Sizes, packagePath string) map[*InstructionIR]RepeatedDeferPlanIR {
	if function == nil || info == nil || sizes == nil {
		return nil
	}
	body := functionBodySyntax(function.Syntax)
	if body == nil {
		return nil
	}
	visitor := &deferSourceVisitor{root: function.Syntax}
	ast.Walk(visitor, body)
	if len(visitor.locations) != 1 {
		return nil
	}
	location := visitor.locations[0]
	if location.loop == nil || location.loopCount != 1 {
		return nil
	}
	var deferred *InstructionIR
	for _, block := range blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpDefer || instruction.Position != location.statement.Defer {
				continue
			}
			if deferred != nil {
				return nil
			}
			deferred = instruction
		}
	}
	if deferred == nil || deferred.Call == nil || deferred.Block == nil {
		return nil
	}
	var loopPlan LoopPlan
	enclosingLoops := 0
	for _, nl := range PlanFunctionLoopsIR(function, nil) {
		if nl != nil && nl.BodyBlocks[deferred.Block] {
			enclosingLoops++
			if nl.Proven {
				loopPlan = nl.Plan
			}
		}
	}
	if enclosingLoops != 1 || !loopPlan.HasStaticMaximum || loopPlan.MaximumIterations <= 0 || loopPlan.MaximumIterations > maxRepeatedDefers {
		return nil
	}
	_, _, _, valArgIdx, ok := matchEndianWriteCalleeIR(deferred.Call.StaticCallee)
	if !ok || valArgIdx >= len(deferred.Call.Args) {
		return nil
	}
	arguments := make([]ValueID, 0, 1)
	if value := function.Value(deferred.Call.Args[valArgIdx]); value != nil && value.Kind != ValConst {
		arguments = append(arguments, deferred.Call.Args[valArgIdx])
	}
	plan := RepeatedDeferPlanIR{
		MaxCalls:      loopPlan.MaximumIterations,
		Arguments:     arguments,
		ArgumentTypes: make([]types.Type, len(arguments)),
		ArgumentSizes: make([]int64, len(arguments)),
		ArgumentAlign: make([]int64, len(arguments)),
		ArgumentSlots: make([]int64, len(arguments)),
		Alignment:     8,
		CountOffset:   0,
		RecordOffset:  8,
	}
	for index, id := range plan.Arguments {
		value := function.Value(id)
		if value == nil {
			return nil
		}
		typ := types.Unalias(value.Type)
		if !isInteger(typ) {
			return nil
		}
		size := sizes.Sizeof(typ)
		alignment := sizes.Alignof(typ)
		if size <= 0 || size > 8 || alignment <= 0 || alignment > 8 {
			return nil
		}
		plan.ArgumentTypes[index] = typ
		plan.ArgumentSizes[index] = size
		plan.ArgumentAlign[index] = alignment
		plan.RecordSize = alignDeferOffset(plan.RecordSize, alignment)
		plan.ArgumentSlots[index] = plan.RecordSize
		plan.RecordSize += size
		if alignment > plan.Alignment {
			plan.Alignment = alignment
		}
	}
	plan.RecordSize = alignDeferOffset(plan.RecordSize, plan.Alignment)
	plan.TotalSize = plan.RecordOffset + int64(plan.MaxCalls)*plan.RecordSize
	if plan.TotalSize <= 0 || plan.TotalSize > maxStackBytes {
		return nil
	}
	return map[*InstructionIR]RepeatedDeferPlanIR{deferred: plan}
}

func repeatedDeferStorageBytesIR(plans map[*InstructionIR]RepeatedDeferPlanIR) (int, error) {
	var total int64
	for _, plan := range plans {
		if plan.TotalSize < 0 || total > int64(maxStackBytes)-plan.TotalSize {
			return 0, FormatError("repeated defer stack reservation exceeds the BPF stack budget")
		}
		total += plan.TotalSize
	}
	return int(total), nil
}

func PlanExplicitPanicRecoveryIR(function *FunctionIR, blocks []*BlockIR) (ExplicitPanicRecoveryPlanIR, bool) {
	return planExplicitPanicRecoveryIR(function, blocks)
}

func PlanClosedChannelSendRecoveryIR(function *FunctionIR, blocks []*BlockIR, send *InstructionIR) (ExplicitPanicRecoveryPlanIR, bool) {
	return planClosedChannelSendRecoveryIR(function, blocks, send)
}

func PlanRepeatedDeferDetailsIR(function *FunctionIR, info *types.Info, blocks []*BlockIR, sizes types.Sizes, packagePath string) map[*InstructionIR]RepeatedDeferPlanIR {
	return planRepeatedDeferDetailsIR(function, info, blocks, sizes, packagePath)
}

func planRepeatedDefersIR(function *FunctionIR, info *types.Info, blocks []*BlockIR, sizes types.Sizes, packagePath string) map[*InstructionIR]RepeatedDeferPlan {
	raw := planRepeatedDeferDetailsIR(function, info, blocks, sizes, packagePath)
	if len(raw) == 0 {
		return nil
	}
	out := make(map[*InstructionIR]RepeatedDeferPlan, len(raw))
	for k, v := range raw {
		out[k] = RepeatedDeferPlan{MaxCalls: v.MaxCalls, Raw: v}
	}
	return out
}

func RepeatedDeferStorageBytesIR(plans map[*InstructionIR]RepeatedDeferPlan) (int, error) {
	rawPlans := make(map[*InstructionIR]RepeatedDeferPlanIR, len(plans))
	for k, v := range plans {
		if rp, ok := v.Raw.(RepeatedDeferPlanIR); ok {
			rawPlans[k] = rp
		}
	}
	return repeatedDeferStorageBytesIR(rawPlans)
}

func DeferredCallsForAnalysisIR(function *FunctionIR, analysis *functionAnalysis) ([]*InstructionIR, bool) {
	return deferredCallsForAnalysisIR(function, analysis)
}

func RecoverTypeAssertAlwaysFailsIR[T any](assertion *InstructionIR, functions map[*FunctionIR]T) bool {
	return recoverTypeAssertAlwaysFailsIR(assertion, functions)
}

func RecoverNilComparisonIR[T any](operation *InstructionIR, functions map[*FunctionIR]T) (bool, bool) {
	return recoverNilComparisonIR(operation, functions)
}

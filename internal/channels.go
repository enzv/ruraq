// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Buffered channels and select
//
// Package-level [ruraq.Channel] values initialized with make lower to
// compiler-generated array maps with a FIFO ring buffer and a bpf_res_spin_lock.
// Channel-state maps are marked BPF_F_RDONLY for userspace. Multi-channel select
// statements acquire locks in stable identity order and release in reverse order.
// Element type T must have a fixed pointer-free layout.
//
// Invocation-local buffered channels use stack storage sized to a constant or
// control-flow-proven positive maximum capacity.
//
// Supported operations in XDP and TC programs (when kernel BTF exposes resilient-lock
// types and kfuncs) consist of nonblocking select statements with send or receive
// cases plus default. Send operands evaluate before selection, and default leaves
// receive targets unchanged. len reads occupancy under lock; cap returns capacity; a
// nil channel has zero length and capacity and is never ready.
//
// Invocation-local buffered channels also support close, capacity-bounded range
// (when a dominating close precedes the range outside nested loops), and direct send
// or receive inside a single linear block where occupancy is statically proven at every
// operation.
//
// # Persistent channel resources
//
// [ruraq.Channel], [ruraq.Queue], and [ruraq.RingBuffer] are defined over Go channels. Initialize
// each resource at package scope with make and a positive constant capacity. Native Go
// tests use ordinary buffered channels.
//
// [ruraq.Channel] lowers to a bounded FIFO map with a kernel spin lock. [ruraq.Queue] lowers
// to BPF_MAP_TYPE_QUEUE and exposes Peek() (T, bool) as an intrinsic.
// [ruraq.RingBuffer] lowers to BPF_MAP_TYPE_RINGBUF. Its capacity counts events and the
// compiler rounds the storage to the required page size.
//
// Use nonblocking select statements with default for BPF sends and receives. The
// compiler lowers a ring-buffer send to reserve, write, and submit operations. The
// compiler rejects ring-buffer receives. The kernel cannot block a BPF invocation on a
// full or empty resource.
//
//	var events = make(ruraq.RingBuffer[DropEvent], 64)
//
//	func emit(event DropEvent) {
//		select {
//		case events <- event:
//		default:
//		}
//	}
package internal

import (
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
)

const (
	bpfResSpinLockTypeName = "bpf_res_spin_lock"
	bpfResLockKfunc        = "bpf_res_spin_lock_irqsave"
	bpfResUnlockKfunc      = "bpf_res_spin_unlock_irqrestore"
	channelDiagnosticsMap  = "ruraq_cdiag"

	channelLockOffset          = 0
	channelHeadOffset          = 4
	channelTailOffset          = 8
	channelCountOffset         = 12
	channelSlotsOffset         = 16
	localChannelClosedOffset   = 16
	localChannelSlotsOffset    = 20
	maxChannelBufferBytes      = 1 << 20
	maxChannelDiagnostics      = 4096
	channelMapReadOnlyUser     = 1 << 3 // BPF_F_RDONLY: userspace cannot mutate channel state.
	localChannelCapacityOffset = 0
)

var channelResSpinLockBTF = &btf.Struct{
	Name: bpfResSpinLockTypeName,
	Size: 4,
	Members: []btf.Member{{
		Name: "val", Type: &btf.Int{Name: "int32", Size: 4, Encoding: btf.Signed}, Offset: 0,
	}},
}

type channelResource struct {
	global       *types.Var
	identityKey  string
	identity     uint64
	capacity     uint32
	element      types.Type
	elementSize  int
	elementAlign int
	mapResource  mapResource
}

// localChannelResource describes one invocation-owned buffered channel. Its
// queue state lives in a verifier-visible stack region and never crosses the
// entry invocation that created it.
type localChannelResource struct {
	irMake       *InstructionIR
	irFunction   *FunctionIR
	identity     uint64
	capacity     uint32 // Maximum proven capacity; determines the stack backing size.
	minimum      uint32
	dynamic      bool
	element      types.Type
	elementSize  int
	elementAlign int
}

type channelResolution struct {
	resource *channelResource
	local    *localChannelResource
	nil      bool
	ok       bool
}

type channelSelect struct {
	cases      []channelCase
	hasDefault bool
}

type channelCase struct {
	channel      channelResolution
	state        SelectStateIR
	value        types.Type
	caseIndex    int
	receiveIndex int
}

type channelScratch struct {
	key           int16
	diagnosticKey int16
	value         int16
	flags         int16
	errno         int16
}

type channelMapLockScratch struct {
	resource *channelResource
	value    int16
	flags    int16
}

type channelSelectScratch struct {
	key           int16
	diagnosticKey int16
	chosen        int16
	best          int16
	errno         int16
	priorities    []int16
	locks         []channelMapLockScratch
	sendValues    []int16
}

type channelCompilation struct {
	moduleIR         *ModuleIR
	sourcePath       string
	byGlobal         map[*types.Var]*channelResource
	byLocalIR        map[*InstructionIR]*localChannelResource
	selectsIR        map[*InstructionIR]channelSelect
	rangeReceivesIR  map[*InstructionIR]channelResolution
	readySendsIR     map[*InstructionIR]channelResolution
	panicSendsIR     map[*InstructionIR]channelResolution
	readyReceivesIR  map[*InstructionIR]channelResolution
	lengthsIR        map[*InstructionIR]channelResolution
	closeOpsIR       map[*InstructionIR]channelResolution
	closedReceivesIR map[*InstructionIR]channelResolution
	decls            map[*types.Var]channelDeclaration
	mutations        map[*types.Var]channelMutation
	indexedPackages  map[*types.Package]bool
	sources          sourcePackageMap
	functionsIR      []*FunctionIR
	resolving        map[*types.Var]bool
	resolved         map[*types.Var]channelResolution
	resolutionErrors map[*types.Var]error
	usedNames        map[string]*types.Var
	diagnosticMap    *mapResource
	diagnosticIDsIR  map[*InstructionIR]uint32
	diagnosticSites  map[uint32]string
}

func channelIdentityDescriptionIR(function *FunctionIR, id ValueID, channels *channelCompilation) string {
	if function == nil {
		return "unknown channel operand"
	}
	resolution := channels.resolveIR(function, id)
	if resolution.nil {
		return "nil channel"
	}
	if resolution.resource != nil && resolution.resource.global != nil {
		return fmt.Sprintf("persistent channel %s", resolution.resource.global.Name())
	}
	if resolution.local != nil {
		return fmt.Sprintf("invocation-local channel from make(chan %s, capacity %d)",
			types.TypeString(resolution.local.element, nil), resolution.local.capacity)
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
	wanted := channels.resolveIR(function, value)
	if !wanted.ok || wanted.resource == nil {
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
			candidate := channels.resolveGlobal(object, make(map[*types.Var]bool))
			if candidate.ok && sameChannelResolution(wanted, candidate) {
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
	wanted := channels.resolveIR(function, value)
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpSelect || instruction.Select == nil || !instruction.Select.Blocking {
				continue
			}
			for _, state := range instruction.Select.States {
				if state.Chan == value {
					return instruction
				}
				candidate := channels.resolveIR(function, state.Chan)
				if wanted.ok && candidate.ok && sameChannelResolution(wanted, candidate) {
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

type channelDeclaration struct {
	object      *types.Var
	initializer ast.Expr
	pkg         *SourcePackage
}

type channelMutation struct {
	pkg *SourcePackage
	pos token.Pos
}

// compileChannels recognizes channel operations whose storage and identity can
// be represented by one persistent kernel map value. It adds those generated
// maps before asynchronous work items are allocated, so both paths reference
// the same collection resources.
func compileChannelsIR(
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
	result := &channelCompilation{
		moduleIR:         module,
		sourcePath:       sourcePackagePath,
		byGlobal:         make(map[*types.Var]*channelResource),
		byLocalIR:        make(map[*InstructionIR]*localChannelResource),
		selectsIR:        make(map[*InstructionIR]channelSelect),
		rangeReceivesIR:  make(map[*InstructionIR]channelResolution),
		readySendsIR:     make(map[*InstructionIR]channelResolution),
		panicSendsIR:     make(map[*InstructionIR]channelResolution),
		readyReceivesIR:  make(map[*InstructionIR]channelResolution),
		lengthsIR:        make(map[*InstructionIR]channelResolution),
		closeOpsIR:       make(map[*InstructionIR]channelResolution),
		closedReceivesIR: make(map[*InstructionIR]channelResolution),
		decls:            make(map[*types.Var]channelDeclaration),
		mutations:        make(map[*types.Var]channelMutation),
		indexedPackages:  make(map[*types.Package]bool),
		sources:          packageSources,
		resolving:        make(map[*types.Var]bool),
		resolved:         make(map[*types.Var]channelResolution),
		resolutionErrors: make(map[*types.Var]error),
		usedNames:        make(map[string]*types.Var),
		diagnosticIDsIR:  make(map[*InstructionIR]uint32),
		diagnosticSites:  make(map[uint32]string),
	}
	result.functionsIR = append(result.functionsIR, module.Functions...)
	analysisByFunction := make(map[*FunctionIR]*functionAnalysis, len(analyses))
	for function, analysis := range analyses {
		if function != nil && analysis != nil {
			analysisByFunction[function] = analysis
		}
	}
	for _, function := range result.functionsIR {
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
				result.byLocalIR[instruction] = local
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
		for _, function := range result.functionsIR {
			if function == nil {
				continue
			}
			for _, block := range function.Blocks {
				for _, instruction := range block.Instructions {
					if selection, supported := result.selectsIR[instruction]; supported && selectionHasBufferedChannel(selection) {
						return nil, channelSemanticError(function.Source, instruction.Position, rejectTarget, "buffered channel operations require an XDP or TC program because this target cannot use BPF spin locks")
					}
					if resolution := result.lengthsIR[instruction]; instruction.Call != nil && instruction.Call.Builtin == "len" && resolution.resource != nil {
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
		resource, err := result.resourceFor(resolution.resource)
		if err != nil {
			return nil, err
		}
		identity := channelIdentity(resolution.resource.identityKey)
		if previous := identities[identity]; previous != nil && previous != global {
			pkg := packageSources[global.Pkg()]
			return nil, sourceError(pkg.Fset, global.Pos(), fmt.Sprintf("channel identity hash collides with %s", channelGlobalName(previous)))
		}
		identities[identity] = global
		resource.identity = identity
		result.byGlobal[global] = resource
	}
	canonical := func(resolution channelResolution) channelResolution {
		if resolution.resource == nil {
			return resolution
		}
		if resource := result.byGlobal[resolution.resource.global]; resource != nil {
			resolution.resource = resource
		}
		return resolution
	}
	for global := range result.resolved {
		result.resolved[global] = canonical(result.resolved[global])
	}
	for selectStmt, selection := range result.selectsIR {
		for index := range selection.cases {
			selection.cases[index].channel = canonical(selection.cases[index].channel)
		}
		result.selectsIR[selectStmt] = selection
	}
	for call, resolution := range result.lengthsIR {
		result.lengthsIR[call] = canonical(resolution)
	}
	if err := result.assignDiagnosticIDs(); err != nil {
		return nil, err
	}

	for _, resource := range result.byGlobal {
		name := resource.mapResource.name
		if previous := resources[name]; previous.name != "" {
			pkg := packageSources[resource.global.Pkg()]
			return nil, sourceError(pkg.Fset, resource.global.Pos(), fmt.Sprintf("generated channel map name %q conflicts with another map", name))
		}
		resources[name] = resource.mapResource
		mapSpecs[name] = &ebpf.MapSpec{
			Name:       name,
			Type:       ebpf.Array,
			KeySize:    4,
			ValueSize:  uint32(resource.mapResource.valueSize),
			MaxEntries: 1,
			Flags:      channelMapReadOnlyUser,
			Key:        resource.mapResource.keyBTF,
			Value:      resource.mapResource.valueBTF,
		}
	}
	if len(result.diagnosticIDsIR) != 0 {
		if previous := resources[channelDiagnosticsMap]; previous.name != "" {
			return nil, FormatError("ruraq: generated channel diagnostic map name %q conflicts with another map", channelDiagnosticsMap)
		}
		first := result.byGlobal[globals[0]]
		keyType := &btf.Int{Name: "uint32", Size: 4, Encoding: btf.Unsigned}
		valueType := &btf.Int{Name: "int32", Size: 4, Encoding: btf.Signed}
		resource := mapResource{
			name:                   channelDiagnosticsMap,
			kind:                   ebpf.Hash,
			sizes:                  first.mapResource.sizes,
			keyType:                types.Typ[types.Uint32],
			valueType:              types.Typ[types.Int32],
			keySize:                4,
			valueSize:              4,
			maxEntries:             maxChannelDiagnostics,
			channelDiagnosticSites: maps.Clone(result.diagnosticSites),
			keyBTF:                 keyType,
			valueBTF:               valueType,
		}
		result.diagnosticMap = &resource
		resources[resource.name] = resource
		mapSpecs[resource.name] = &ebpf.MapSpec{
			Name:       resource.name,
			Type:       ebpf.Hash,
			KeySize:    4,
			ValueSize:  4,
			MaxEntries: maxChannelDiagnostics,
			Key:        resource.keyBTF,
			Value:      resource.valueBTF,
		}
	}
	return result, nil
}

// planIRChannelOperations discovers channel operations from the canonical MIR.
func (channels *channelCompilation) planIRChannelOperations(persistent *persistentResourcePlan) (map[*types.Var]channelResolution, error) {
	needed := make(map[*types.Var]channelResolution)
	for _, function := range channels.functionsIR {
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
							channelBlockingSelectDiagnosticIR(function, instruction, channels))
						return nil, wrapChannelCallPathIR(channels.moduleIR, function, channels.sources, channels.sourcePath, err)
					}
					if persistent.handlesIR(instruction) {
						continue
					}
					selection := channelSelect{hasDefault: true, cases: make([]channelCase, 0, len(instruction.Select.States))}
					receiveIndex := 0
					valid := true
					for caseIndex, state := range instruction.Select.States {
						channelValue := function.Value(state.Chan)
						if channelValue == nil {
							valid = false
							break
						}
						resolution := channels.resolveIR(function, state.Chan)
						if !resolution.ok {
							if err := channels.globalResolutionErrorIR(function, state.Chan); err != nil {
								return nil, err
							}
							if edge, escapes := channels.localChannelArgumentToParameterIR(function, state.Chan); escapes {
								err := channelSemanticError(edge.Caller.Source, edge.CallSite.Position, rejectProof,
									"local channel identity cannot cross a function call; its backing is owned by the creating invocation")
								return nil, wrapChannelCallPathIR(channels.moduleIR, edge.Caller, channels.sources, channels.sourcePath, err)
							}
							err := channelSemanticError(pkg, state.Pos, rejectProof,
								channelAmbiguousIdentityDiagnosticIR(function, state.Chan, channels))
							return nil, wrapChannelCallPathIR(channels.moduleIR, function, channels.sources, channels.sourcePath, err)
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
						selection.cases = append(selection.cases, channelCase{
							channel: resolution, state: state, value: valueType,
							caseIndex: caseIndex, receiveIndex: caseReceiveIndex,
						})
						if resolution.resource != nil {
							needed[resolution.resource.global] = resolution
						}
					}
					if valid {
						channels.selectsIR[instruction] = selection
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
						resolution := channels.resolveIR(function, argument.ID)
						if resolution.local == nil {
							if pkg == nil {
								return nil, FormatError("close is supported only for a proven invocation-local buffered channel")
							}
							return nil, semanticError(pkg.Fset, instruction.Position, rejectRuntime, "close is supported only for a proven invocation-local buffered channel")
						}
						channels.closeOpsIR[instruction] = resolution
						continue
					}
					if builtin != "len" && builtin != "cap" || !isChannelType(argument.Type) {
						continue
					}
					resolution := channels.resolveIR(function, argument.ID)
					if !resolution.ok {
						if err := channels.globalResolutionErrorIR(function, argument.ID); err != nil {
							return nil, err
						}
						continue
					}
					channels.lengthsIR[instruction] = resolution
					if builtin == "len" && resolution.resource != nil {
						needed[resolution.resource.global] = resolution
					}
				}
			}
		}
	}
	return needed, nil
}

func (channels *channelCompilation) validateLocalChannelBoundaries() error {
	for _, function := range channels.functionsIR {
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
					resolution := channels.resolveIR(function, id)
					if resolution.local == nil {
						return nil
					}
					if !position.IsValid() && resolution.local.irMake != nil {
						position = resolution.local.irMake.Position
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
					if value == nil || !isChannelType(value.Type) || channels.resolveIR(function, value.ID).local == nil {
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

func (channels *channelCompilation) validateLocalChannelCloses() error {
	closeByChannel := make(map[*localChannelResource]*InstructionIR)
	for call, resolution := range channels.closeOpsIR {
		var pkg *SourcePackage
		if call.Block != nil && call.Block.Function != nil {
			pkg = call.Block.Function.Source
		}
		if resolution.nil || resolution.local == nil {
			return channelSemanticError(pkg, call.Position, rejectRuntime, "closing a nil or non-local channel requires Go panic/runtime semantics")
		}
		if call.Block != nil && blockHasCycleIR(call.Block, call.Block.Function.Blocks) {
			return channelSemanticError(pkg, call.Position, rejectProof, "local channel close may execute more than once through a loop")
		}
		if previous := closeByChannel[resolution.local]; previous != nil {
			return channelSemanticError(pkg, call.Position, rejectRuntime, "multiple close sites for one local channel require Go panic/recovery semantics")
		}
		closeByChannel[resolution.local] = call
	}
	for selectStmt, selection := range channels.selectsIR {
		for _, communication := range selection.cases {
			if communication.state.Dir != types.SendOnly || communication.channel.local == nil {
				continue
			}
			closeCall := closeByChannel[communication.channel.local]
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
func (channels *channelCompilation) validateClosedLocalChannelReceives() error {
	closeByChannel := make(map[*localChannelResource]*InstructionIR, len(channels.closeOpsIR))
	for call, resolution := range channels.closeOpsIR {
		if resolution.local != nil {
			closeByChannel[resolution.local] = call
		}
	}
	for _, function := range channels.functionsIR {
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
								resolution = channels.resolveIR(function, receive.Args[0])
							}
							if resolution.local != nil {
								closeCall = closeByChannel[resolution.local]
							}
						}
						if receive == nil || resolution.local == nil || closeCall == nil || !instructionIRDominates(closeCall, receive) {
							rangeErrorPos = rangeStmt.For
							return false
						}
						if rangeHasEnclosingLoop(syntax, rangeStmt) {
							rangeErrorPos = rangeStmt.For
							return false
						}
						channels.rangeReceivesIR[receive] = resolution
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
				resolution := channels.resolveIR(function, receive.Args[0])
				if !resolution.ok || resolution.local == nil {
					continue
				}
				closeCall := closeByChannel[resolution.local]
				if closeCall != nil && instructionIRDominates(closeCall, receive) {
					channels.closedReceivesIR[receive] = resolution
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
func (channels *channelCompilation) validateReadyLocalChannelOperations() error {
	type operation struct {
		instruction *InstructionIR
		position    int
	}
	for _, function := range channels.functionsIR {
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
					resolution := channels.resolveIR(function, instruction.Args[0])
					if resolution.local != nil {
						operations[resolution.local] = append(operations[resolution.local], operation{instruction: instruction, position: position})
					}
				case IROpUnOp:
					if instruction.Token != token.ARROW || len(instruction.Args) != 1 {
						continue
					}
					channelValue := function.Value(instruction.Args[0])
					if channelValue == nil || !isChannelType(channelValue.Type) {
						continue
					}
					resolution := channels.resolveIR(function, instruction.Args[0])
					if resolution.local == nil {
						continue
					}
					if channels.rangeReceivesIR[instruction].ok {
						rangeUses[resolution.local] = instruction.Position
						continue
					}
					operations[resolution.local] = append(operations[resolution.local], operation{instruction: instruction, position: position})
				case IROpSelect:
					selection := channels.selectsIR[instruction]
					for _, communication := range selection.cases {
						if communication.channel.local != nil {
							selectUses[communication.channel.local] = instruction.Position
						}
					}
				case IROpCall:
					if resolution := channels.closeOpsIR[instruction]; resolution.local != nil {
						closeCalls[resolution.local] = instruction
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
				if operation.instruction.Block != block || local.irMake == nil || !instructionIRDominates(local.irMake, operation.instruction) {
					return channelSemanticError(pkg, operation.instruction.Position, rejectProof, "direct channel operations require one dominating allocation and a single linear control-flow block")
				}
			}
			closeCall := closeCalls[local]
			if closeCall != nil && closeCall.Block != block {
				return channelSemanticError(pkg, closeCall.Position, rejectProof, "direct channel operations and close must share one linear control-flow block")
			}

			if local.minimum == 0 {
				return channelSemanticError(pkg, channelOperations[0].instruction.Position, rejectProof, "direct channel operations require a proven positive buffered capacity")
			}
			queued := uint32(0)
			closed := false
			for _, instruction := range block.Instructions {
				if channels.closeOpsIR[instruction].local == local {
					closed = true
				}
				switch instruction.Operation {
				case IROpSend:
					if len(instruction.Args) != 2 {
						continue
					}
					resolution := channels.resolveIR(function, instruction.Args[0])
					if resolution.local != local {
						continue
					}
					if closed {
						if _, supported := planClosedChannelSendRecoveryIR(function, function.Blocks, instruction); !supported {
							return channelSemanticError(pkg, instruction.Position, rejectRuntime, "send to a closed channel requires one statically proven recovery defer that updates a named scalar result")
						}
						resolution := channelResolution{local: local, ok: true}
						channels.panicSendsIR[instruction] = resolution
						continue
					}
					if queued >= local.minimum {
						return channelSemanticError(pkg, instruction.Position, rejectRuntime, channelBlockingDiagnosticIR(
							"send", function, instruction.Args[0], channels,
							"a local buffered channel has proven free capacity",
							"free capacity is not proven on every reachable path",
						))
					}
					resolution = channelResolution{local: local, ok: true}
					channels.readySendsIR[instruction] = resolution
					queued++
				case IROpUnOp:
					if instruction.Token != token.ARROW || len(instruction.Args) != 1 {
						continue
					}
					channelValue := function.Value(instruction.Args[0])
					if channelValue == nil || !isChannelType(channelValue.Type) {
						continue
					}
					resolution := channels.resolveIR(function, instruction.Args[0])
					if resolution.local != local || channels.rangeReceivesIR[instruction].ok {
						continue
					}
					if queued != 0 {
						resolution = channelResolution{local: local, ok: true}
						channels.readyReceivesIR[instruction] = resolution
						queued--
						continue
					}
					if !closed {
						return channelSemanticError(pkg, instruction.Position, rejectRuntime, channelBlockingDiagnosticIR(
							"receive", function, instruction.Args[0], channels,
							"a local buffered channel has proven queued data or closed state",
							"queued data or closed state is not proven on every reachable path",
						))
					}
					resolution = channelResolution{local: local, ok: true}
					channels.closedReceivesIR[instruction] = resolution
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

func (channels *channelCompilation) localChannelHasSupportedUseIR(function *FunctionIR, allocation *InstructionIR) bool {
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

func (channels *channelCompilation) assignDiagnosticIDs() error {
	type diagnosticSite struct {
		instruction *InstructionIR
		key         string
	}
	var sites []diagnosticSite
	for selectStmt, selection := range channels.selectsIR {
		if !selectionHasPersistentChannel(selection) {
			continue
		}
		sites = append(sites, diagnosticSite{
			instruction: selectStmt,
			key:         channelDiagnosticSiteKeyIR(selectStmt),
		})
	}
	for call, resolution := range channels.lengthsIR {
		if call.Call == nil || call.Call.Builtin != "len" || resolution.resource == nil {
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
		channels.diagnosticIDsIR[site.instruction] = id
		channels.diagnosticSites[id] = site.key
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
	for _, communication := range selection.cases {
		if communication.channel.resource != nil || communication.channel.local != nil {
			return true
		}
	}
	return false
}

func selectionHasPersistentChannel(selection channelSelect) bool {
	for _, communication := range selection.cases {
		if communication.channel.resource != nil {
			return true
		}
	}
	return false
}

func channelResolutionCapacity(resolution channelResolution) uint32 {
	if resolution.resource != nil {
		return resolution.resource.capacity
	}
	if resolution.local != nil {
		return resolution.local.capacity
	}
	return 0
}

func channelResolutionElement(resolution channelResolution) (types.Type, int, int) {
	if resolution.resource != nil {
		return resolution.resource.element, resolution.resource.elementSize, resolution.resource.elementAlign
	}
	if resolution.local != nil {
		return resolution.local.element, resolution.local.elementSize, resolution.local.elementAlign
	}
	return nil, 0, 0
}

func (channels *channelCompilation) indexDeclarations(typesPackage *types.Package) {
	if typesPackage == nil || channels.indexedPackages[typesPackage] {
		return
	}
	channels.indexedPackages[typesPackage] = true
	pkg := channels.sources[typesPackage]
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
					channels.decls[object] = channelDeclaration{object: object, initializer: initializer, pkg: pkg.mirSource()}
				}
			}
		}
		ast.Inspect(file, func(node ast.Node) bool {
			switch node := node.(type) {
			case *ast.AssignStmt:
				for _, left := range node.Lhs {
					channels.recordChannelMutation(pkg.mirSource(), left)
				}
			case *ast.RangeStmt:
				if node.Tok == token.ASSIGN {
					channels.recordChannelMutation(pkg.mirSource(), node.Key)
					channels.recordChannelMutation(pkg.mirSource(), node.Value)
				}
			case *ast.UnaryExpr:
				if node.Op == token.AND {
					channels.recordChannelMutation(pkg.mirSource(), node.X)
				}
			}
			return true
		})
	}
}

func (channels *channelCompilation) recordChannelMutation(pkg *SourcePackage, expression ast.Expr) {
	object := channelGlobalObject(pkg, expression)
	if object == nil {
		return
	}
	if _, exists := channels.mutations[object]; exists {
		return
	}
	channels.mutations[object] = channelMutation{pkg: pkg, pos: expression.Pos()}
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

func (channels *channelCompilation) resolveIR(function *FunctionIR, value ValueID) channelResolution {
	return channels.resolveIRValue(function, value, make(map[*ValueIR]bool))
}

// resolveIRValue follows channel identity through the sealed function IR. It
// keeps lowering independent of the frontend value table and covers constants,
// globals, conversions, phi nodes, local slots, calls, and parameters.
func (channels *channelCompilation) resolveIRValue(function *FunctionIR, id ValueID, visiting map[*ValueIR]bool) channelResolution {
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
			return channelResolution{nil: true, ok: true}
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
			if local := channels.byLocalIR[instruction]; local != nil {
				return channelResolution{local: local, ok: true}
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
				if !candidate.ok || found && !sameChannelResolution(resolved, candidate) {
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

func (channels *channelCompilation) resolveIRLoad(function *FunctionIR, load *InstructionIR, addressID ValueID, visiting map[*ValueIR]bool) channelResolution {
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
		return channelResolution{nil: true, ok: true}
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

func (channels *channelCompilation) resolveIRParameter(function *FunctionIR, parameter *ValueIR, visiting map[*ValueIR]bool) channelResolution {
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
	for _, caller := range channels.functionsIR {
		for _, edge := range caller.Calls {
			if edge.Callee != function || edge.CallSite == nil || edge.CallSite.Call == nil {
				continue
			}
			arguments := edge.CallSite.Call.Args
			if index >= len(arguments) {
				return channelResolution{}
			}
			candidate := channels.resolveIRValue(caller, arguments[index], visiting)
			if !candidate.ok || candidate.local != nil || found && !sameChannelResolution(resolved, candidate) {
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

func (channels *channelCompilation) localChannelArgumentToParameterIR(function *FunctionIR, parameterID ValueID) (*CallEdgeIR, bool) {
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
	for _, edge := range channels.moduleIR.CallEdges {
		if edge == nil || edge.Callee != function || edge.Caller == nil || edge.CallSite == nil || index >= len(edge.Arguments) {
			continue
		}
		resolution := channels.resolveIR(edge.Caller, edge.Arguments[index])
		if resolution.ok && resolution.local != nil {
			return edge, true
		}
	}
	return nil, false
}

func (channels *channelCompilation) resolveIRCallResult(call *InstructionIR, visiting map[*ValueIR]bool) channelResolution {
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
			if !candidate.ok || candidate.local != nil || found && !sameChannelResolution(resolved, candidate) {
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

func (channels *channelCompilation) resolveGlobal(object *types.Var, visiting map[*types.Var]bool) channelResolution {
	if cached, ok := channels.resolved[object]; ok {
		return cached
	}
	if visiting[object] || channels.resolving[object] {
		return channelResolution{}
	}
	channels.indexDeclarations(object.Pkg())
	declaration, ok := channels.decls[object]
	if !ok || declaration.pkg == nil {
		return channelResolution{}
	}
	visiting[object] = true
	channels.resolving[object] = true
	defer delete(visiting, object)
	defer delete(channels.resolving, object)
	if mutation, mutated := channels.mutations[object]; mutated {
		channels.resolutionErrors[object] = sourceError(
			mutation.pkg.Fset,
			mutation.pos,
			"ruraq: channel global mutation is unsupported because package initialization and later assignments are not modeled",
		)
		channels.resolved[object] = channelResolution{}
		return channelResolution{}
	}

	resolution, err := channels.resolveGlobalInitializer(declaration)
	if err != nil {
		channels.resolutionErrors[object] = err
		channels.resolved[object] = channelResolution{}
		return channelResolution{}
	}
	channels.resolved[object] = resolution
	return resolution
}

func (channels *channelCompilation) globalResolutionErrorIR(function *FunctionIR, id ValueID) error {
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
	return channels.resolutionErrors[object]
}

func (channels *channelCompilation) resolveGlobalInitializer(declaration channelDeclaration) (channelResolution, error) {
	initializer := unparen(declaration.initializer)
	if initializer == nil || declaration.pkg.TypesInfo.Types[initializer].IsNil() || isNilChannelExpression(initializer) {
		return channelResolution{nil: true, ok: true}, nil
	}
	switch initializer := initializer.(type) {
	case *ast.CallExpr:
		builtin, ok := declaration.pkg.TypesInfo.Uses[identifierOf(initializer.Fun)].(*types.Builtin)
		if !ok || builtin.Name() != "make" || len(initializer.Args) != 2 {
			return channelResolution{}, channelGlobalError(declaration, "channel global must be initialized by make(chan T, positiveConstant) or another channel global")
		}
		channelType, ok := channelTypeOf(declaration.object.Type())
		if !ok {
			return channelResolution{}, channelGlobalError(declaration, "channel global has an invalid channel type")
		}
		capacityValue := declaration.pkg.TypesInfo.Types[initializer.Args[1]].Value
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
		sizes := declaration.pkg.TypesSizes
		elementSize, elementAlign := int(sizes.Sizeof(element)), int(sizes.Alignof(element))
		if elementSize < 0 || elementAlign <= 0 || elementAlign > 8 || elementSize > math.MaxInt16 || capacity > uint64((maxChannelBufferBytes-channelSlotsOffset)/max(1, elementSize)) {
			return channelResolution{}, channelGlobalError(declaration, "channel buffer layout exceeds the supported BPF map value size or alignment")
		}
		resource, err := channels.makeResource(declaration.object, uint32(capacity), element, elementSize, elementAlign, sizes)
		if err != nil {
			return channelResolution{}, channelGlobalError(declaration, err.Error())
		}
		return channelResolution{resource: resource, ok: true}, nil
	case *ast.Ident, *ast.SelectorExpr:
		object := channelGlobalObject(declaration.pkg, initializer)
		if object == nil {
			return channelResolution{}, channelGlobalError(declaration, "channel global initializer is not a static channel alias")
		}
		resolution := channels.resolveGlobal(object, make(map[*types.Var]bool))
		if !resolution.ok {
			return channelResolution{}, channelGlobalError(declaration, "channel global alias does not resolve to one static buffered allocation")
		}
		return resolution, nil
	default:
		return channelResolution{}, channelGlobalError(declaration, "channel global must be initialized by make(chan T, positiveConstant), nil, or another channel global")
	}
}

func sameChannelResolution(left, right channelResolution) bool {
	if !left.ok || !right.ok || left.nil != right.nil {
		return false
	}
	if left.nil {
		return true
	}
	if left.resource != nil || right.resource != nil {
		return left.resource != nil && right.resource != nil && left.resource.global == right.resource.global
	}
	return left.local != nil && left.local == right.local
}

func (channels *channelCompilation) localResourceIR(function *FunctionIR, irMake *InstructionIR, analysis *functionAnalysis) (*localChannelResource, error) {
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
		if analysis == nil || analysis.irFunction != function {
			return nil, FormatError("local buffered channel capacity has no range analysis")
		}
		capacityRange := analysis.rangeBeforeIR(irMake, capacityValue.ID)
		if capacityRange.min == nil || capacityRange.max == nil {
			return nil, FormatError("local buffered channel capacity has no flow-state proof")
		}
		if capacityRange.min == nil || capacityRange.max == nil || !capacityRange.min.IsInt64() || !capacityRange.max.IsInt64() {
			return nil, FormatError("local buffered channel capacity must have a statically proven positive bounded integer range")
		}
		if capacityRange.min.Sign() == 0 && capacityRange.max.Sign() == 0 {
			return nil, FormatError("make chan without a positive buffer capacity is unbuffered and unsupported")
		}
		minimum, capacity = capacityRange.min.Int64(), capacityRange.max.Int64()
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
		irMake:       irMake,
		irFunction:   function,
		identity:     channelIdentity(identityKey),
		capacity:     uint32(capacity),
		minimum:      uint32(minimum),
		dynamic:      dynamic,
		element:      element,
		elementSize:  int(elementSize),
		elementAlign: int(elementAlign),
	}, nil
}

func (channels *channelCompilation) resourceFor(source *channelResource) (*channelResource, error) {
	if source == nil || source.global == nil {
		return nil, FormatError("ruraq: channel allocation has no static package identity")
	}
	resource := *source
	resource.global = source.global
	if resource.identityKey == "" {
		return nil, FormatError("ruraq: channel %s has no canonical allocation identity", channelGlobalName(resource.global))
	}
	name := generatedChannelMapName(resource.identityKey)
	if previous := channels.usedNames[name]; previous != nil && previous != resource.global {
		pkg := channels.sources[resource.global.Pkg()]
		return nil, sourceError(pkg.Fset, resource.global.Pos(), fmt.Sprintf("generated channel map name %q collides with %s", name, channelGlobalName(previous)))
	}
	channels.usedNames[name] = resource.global
	resource.mapResource.name = name
	resource.mapResource.kind = ebpf.Array
	resource.mapResource.channelIdentity = resource.identityKey
	return &resource, nil
}

func (channels *channelCompilation) makeResource(global *types.Var, capacity uint32, element types.Type, elementSize, elementAlign int, sizes types.Sizes) (*channelResource, error) {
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
		name:            generatedChannelMapName(identityKey),
		kind:            ebpf.Array,
		channelIdentity: identityKey,
		sizes:           sizes,
		keyType:         types.Typ[types.Uint32],
		keySize:         4,
		valueSize:       valueSize,
		maxEntries:      1,
		keyBTF:          keyType,
		valueBTF:        valueType,
	}
	return &channelResource{
		global:       global,
		identityKey:  identityKey,
		capacity:     capacity,
		element:      element,
		elementSize:  elementSize,
		elementAlign: elementAlign,
		mapResource:  mapResource,
	}, nil
}

func channelKfuncBTFTypes(channels *channelCompilation) []btf.Type {
	if channels == nil || len(channels.byGlobal) == 0 {
		return nil
	}
	intType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	unsignedLongType := &btf.Int{Name: "unsigned long", Size: 8, Encoding: btf.Unsigned}
	lockPointer := &btf.Pointer{Target: channelResSpinLockBTF}
	flagsPointer := &btf.Pointer{Target: unsignedLongType}
	return []btf.Type{
		&btf.Func{
			Name:    bpfResLockKfunc,
			Linkage: btf.ExternFunc,
			Type: &btf.FuncProto{Return: intType, Params: []btf.FuncParam{
				{Name: "lock", Type: lockPointer},
				{Name: "flags__irq_flag", Type: flagsPointer},
			}},
		},
		&btf.Func{
			Name:    bpfResUnlockKfunc,
			Linkage: btf.ExternFunc,
			Type: &btf.FuncProto{Return: &btf.Void{}, Params: []btf.FuncParam{
				{Name: "lock", Type: lockPointer},
				{Name: "flags__irq_flag", Type: flagsPointer},
			}},
		},
	}
}

func (channels *channelCompilation) sourcePackagePath(global *types.Var) string {
	if global != nil && global.Pkg() != nil {
		return global.Pkg().Path()
	}
	return ""
}

func (channels *channelCompilation) canonicalIdentity(global *types.Var) string {
	if global == nil || global.Pkg() == nil {
		return ""
	}

	owner := global.Pkg().Path()
	file, offset := "", 0
	if source := channels.sources[global.Pkg()]; source != nil && source.Fset != nil {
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
	return sourceError(declaration.pkg.Fset, declaration.object.Pos(), "ruraq: "+message)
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

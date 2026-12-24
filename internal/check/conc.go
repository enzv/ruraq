// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Concurrency model
//
// eBPF invocations cannot suspend or run a Go scheduler. [sync.WaitGroup.Wait],
// blocking channel operations, [time.Sleep], and general goroutine lifecycles are
// rejected. Bounded asynchronous calls and timer callbacks lower to persistent kernel
// workqueue or timer resources with fixed-size captured arguments.
//
// # Bounded go statements
//
// In XDP and TC entries, go lowers a restricted subset of Go statements to persistent
// bpf_wq work items. Each static launch site owns 16 reusable work items coordinated
// by an internal CMPXCHG state machine. Targets must be statically known direct calls
// or function literals with no receiver, no type parameters, no variadic parameters, no
// results, and at most five argument registers. Arguments and read-only captures must be
// boolean or integer scalars.
//
// Implementation restriction: if all 16 items are occupied or workqueue submission
// fails, the entry returns XDP_DROP or TC_ACT_SHOT without canceling earlier accepted
// work. Callbacks may start before the entry returns, and the entry never waits for
// completion.
//
// # Timers
//
// [time.AfterFunc] lowers to kernel bpf_timer helpers in XDP and TC entries when given
// a constant duration, a statically known capture-free zero-argument callback, and a
// discarded *time.Timer result.
//
// Implementation restriction: each [time.AfterFunc] call site allocates a 16-slot
// timer map; exhaustion or helper failure returns XDP_DROP or TC_ACT_SHOT.
// [time.Timer.Stop], [time.Timer.Reset], channel-based timers, and [time.Sleep] are
// rejected.
//
// # Buffered channels and select
//
// Package-level buffered channels (chan T) initialized with make lower to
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
// Persistent queues, ring buffers, and perf event streams are declared using native
// Go channels at package scope with make and a positive constant capacity. Native Go
// tests use ordinary buffered channels.
//
// A send-only chan<- T lowers to BPF_MAP_TYPE_RINGBUF; its capacity counts events and
// the compiler rounds the storage to the required page size. A bidirectional chan T
// lowers to a bounded FIFO map with a kernel spin lock, to BPF_MAP_TYPE_QUEUE with
// //ruraq:map queue, or to BPF_MAP_TYPE_PERF_EVENT_ARRAY with //ruraq:map perf.
//
// Use nonblocking select statements with default for BPF sends and receives. The
// compiler lowers a ring-buffer send to reserve, write, and submit operations. The
// compiler rejects ring-buffer receives. The kernel cannot block a BPF invocation on a
// full or empty resource.
//
//	var events chan<- DropEvent = make(chan DropEvent, 64)
//
//	func emit(event DropEvent) {
//		select {
//		case events <- event:
//		default:
//		}
//	}
package check

import (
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
	Global       *types.Var
	identityKey  string
	Identity     uint64
	Capacity     uint32
	Element      types.Type
	ElementSize  int
	ElementAlign int
	MapResource  mapResource
}

// localChannelResource describes one invocation-owned buffered channel. Its
// queue state lives in a verifier-visible stack region and never crosses the
// entry invocation that created it.
type localChannelResource struct {
	IrMake       *InstructionIR
	IrFunction   *FunctionIR
	Identity     uint64
	Capacity     uint32 // Maximum proven capacity; determines the stack backing size.
	Minimum      uint32
	Dynamic      bool
	Element      types.Type
	ElementSize  int
	ElementAlign int
}

type channelResolution struct {
	Resource *channelResource
	Local    *localChannelResource
	Nil      bool
	Ok       bool
}

type channelSelect struct {
	Cases      []channelCase
	hasDefault bool
}

type channelCase struct {
	Channel      channelResolution
	State        SelectStateIR
	Value        types.Type
	CaseIndex    int
	ReceiveIndex int
}

type channelCompilation struct {
	moduleIR         *ModuleIR
	sourcePath       string
	ByGlobal         map[*types.Var]*channelResource
	ByLocalIR        map[*InstructionIR]*localChannelResource
	SelectsIR        map[*InstructionIR]channelSelect
	RangeReceivesIR  map[*InstructionIR]channelResolution
	ReadySendsIR     map[*InstructionIR]channelResolution
	PanicSendsIR     map[*InstructionIR]channelResolution
	ReadyReceivesIR  map[*InstructionIR]channelResolution
	LengthsIR        map[*InstructionIR]channelResolution
	CloseOpsIR       map[*InstructionIR]channelResolution
	ClosedReceivesIR map[*InstructionIR]channelResolution
	decls            map[*types.Var]channelDeclaration
	mutations        map[*types.Var]channelMutation
	indexedPackages  map[*types.Package]bool
	sources          sourcePackageMap
	functionsIR      []*FunctionIR
	resolving        map[*types.Var]bool
	resolved         map[*types.Var]channelResolution
	resolutionErrors map[*types.Var]error
	usedNames        map[string]*types.Var
	DiagnosticMap    *mapResource
	DiagnosticIDsIR  map[*InstructionIR]uint32
	diagnosticSites  map[uint32]string
}

func channelIdentityDescriptionIR(function *FunctionIR, id ValueID, channels *channelCompilation) string {
	if function == nil {
		return "unknown channel operand"
	}
	resolution := channels.ResolveIR(function, id)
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
	wanted := channels.ResolveIR(function, value)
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
			candidate := channels.resolveGlobal(object, make(map[*types.Var]bool))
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
	wanted := channels.ResolveIR(function, value)
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Operation != IROpSelect || instruction.Select == nil || !instruction.Select.Blocking {
				continue
			}
			for _, state := range instruction.Select.States {
				if state.Chan == value {
					return instruction
				}
				candidate := channels.ResolveIR(function, state.Chan)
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
		ByGlobal:         make(map[*types.Var]*channelResource),
		ByLocalIR:        make(map[*InstructionIR]*localChannelResource),
		SelectsIR:        make(map[*InstructionIR]channelSelect),
		RangeReceivesIR:  make(map[*InstructionIR]channelResolution),
		ReadySendsIR:     make(map[*InstructionIR]channelResolution),
		PanicSendsIR:     make(map[*InstructionIR]channelResolution),
		ReadyReceivesIR:  make(map[*InstructionIR]channelResolution),
		LengthsIR:        make(map[*InstructionIR]channelResolution),
		CloseOpsIR:       make(map[*InstructionIR]channelResolution),
		ClosedReceivesIR: make(map[*InstructionIR]channelResolution),
		decls:            make(map[*types.Var]channelDeclaration),
		mutations:        make(map[*types.Var]channelMutation),
		indexedPackages:  make(map[*types.Package]bool),
		sources:          packageSources,
		resolving:        make(map[*types.Var]bool),
		resolved:         make(map[*types.Var]channelResolution),
		resolutionErrors: make(map[*types.Var]error),
		usedNames:        make(map[string]*types.Var),
		DiagnosticIDsIR:  make(map[*InstructionIR]uint32),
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
		for _, function := range result.functionsIR {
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
		identity := channelIdentity(resolution.Resource.identityKey)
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
	for global := range result.resolved {
		result.resolved[global] = canonical(result.resolved[global])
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
			ChannelDiagnosticSites: maps.Clone(result.diagnosticSites),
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
					if persistent.HandlesIR(instruction) {
						continue
					}
					selection := channelSelect{hasDefault: true, Cases: make([]channelCase, 0, len(instruction.Select.States))}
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

func (channels *channelCompilation) validateLocalChannelCloses() error {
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
func (channels *channelCompilation) validateClosedLocalChannelReceives() error {
	closeByChannel := make(map[*localChannelResource]*InstructionIR, len(channels.CloseOpsIR))
	for call, resolution := range channels.CloseOpsIR {
		if resolution.Local != nil {
			closeByChannel[resolution.Local] = call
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
								resolution = channels.ResolveIR(function, receive.Args[0])
							}
							if resolution.Local != nil {
								closeCall = closeByChannel[resolution.Local]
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
							"send", function, instruction.Args[0], channels,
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
							"receive", function, instruction.Args[0], channels,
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
					channels.decls[object] = channelDeclaration{object: object, initializer: initializer, pkg: pkg}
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

func (channels *channelCompilation) ResolveIR(function *FunctionIR, value ValueID) channelResolution {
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
		resolution := channels.ResolveIR(edge.Caller, edge.Arguments[index])
		if resolution.Ok && resolution.Local != nil {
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
		return channelResolution{Nil: true, Ok: true}, nil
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
		return channelResolution{Resource: resource, Ok: true}, nil
	case *ast.Ident, *ast.SelectorExpr:
		object := channelGlobalObject(declaration.pkg, initializer)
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
		if analysis == nil || analysis.IrFunction != function {
			return nil, FormatError("local buffered channel capacity has no range analysis")
		}
		capacityRange := analysis.RangeBeforeIR(irMake, capacityValue.ID)
		if capacityRange.Min == nil || capacityRange.Max == nil {
			return nil, FormatError("local buffered channel capacity has no flow-state proof")
		}
		if capacityRange.Min == nil || capacityRange.Max == nil || !capacityRange.Min.IsInt64() || !capacityRange.Max.IsInt64() {
			return nil, FormatError("local buffered channel capacity must have a statically proven positive bounded integer range")
		}
		if capacityRange.Min.Sign() == 0 && capacityRange.Max.Sign() == 0 {
			return nil, FormatError("make chan without a positive buffer capacity is unbuffered and unsupported")
		}
		minimum, capacity = capacityRange.Min.Int64(), capacityRange.Max.Int64()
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

func (channels *channelCompilation) resourceFor(source *channelResource) (*channelResource, error) {
	if source == nil || source.Global == nil {
		return nil, FormatError("ruraq: channel allocation has no static package identity")
	}
	resource := *source
	resource.Global = source.Global
	if resource.identityKey == "" {
		return nil, FormatError("ruraq: channel %s has no canonical allocation identity", channelGlobalName(resource.Global))
	}
	name := generatedChannelMapName(resource.identityKey)
	if previous := channels.usedNames[name]; previous != nil && previous != resource.Global {
		pkg := channels.sources[resource.Global.Pkg()]
		return nil, sourceError(pkg.Fset, resource.Global.Pos(), fmt.Sprintf("generated channel map name %q collides with %s", name, channelGlobalName(previous)))
	}
	channels.usedNames[name] = resource.Global
	resource.MapResource.Name = name
	resource.MapResource.Kind = ebpf.Array
	resource.MapResource.ChannelIdentity = resource.identityKey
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
		identityKey:  identityKey,
		Capacity:     capacity,
		Element:      element,
		ElementSize:  elementSize,
		ElementAlign: elementAlign,
		MapResource:  mapResource,
	}, nil
}

func channelKfuncBTFTypes(channels *channelCompilation) []btf.Type {
	if channels == nil || len(channels.ByGlobal) == 0 {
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


const (
	// MaxWorkqueueItems is the maximum workqueue item slots in one callback map.
	MaxWorkqueueItems  = 16
	asyncWorkItemCount = MaxWorkqueueItems
	asyncStateOffset   = 16
	asyncPayloadOffset = 24

	asyncStateUninitialized = 0
	asyncStateInitializing  = 1
	asyncStateIdle          = 2
	asyncStateBusy          = 3
	asyncStateDead          = 4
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

type asyncArgument struct {
	ValueID ValueID
	Typ     types.Type
	Offset  int16
	Capture bool
}

type asyncSiteKind uint8

const (
	asyncWorkqueueSite asyncSiteKind = iota
	asyncTimerSite
)

type asyncSite struct {
	Kind                  asyncSiteKind
	launchIR              *InstructionIR
	timerCallIR           *InstructionIR
	ParentIR              *FunctionIR
	TargetIR              *FunctionIR
	CallbackArgumentCount int
	DelayNanos            int64
	MapName               string
	CallbackSymbol        string
	Arguments             []asyncArgument
	MapResource           mapResource
	mapSpec               *ebpf.MapSpec
	ValueType             *btf.Struct
	ValueSize             int
}

func (site *asyncSite) Position() token.Pos {
	if site == nil {
		return token.NoPos
	}
	if site.launchIR != nil {
		return site.launchIR.Position
	}
	if site.timerCallIR != nil {
		return site.timerCallIR.Position
	}
	return token.NoPos
}

type asyncCompilation struct {
	Sites              []*asyncSite
	ByLaunchIR         map[*InstructionIR]*asyncSite
	ByTimerCallIR      map[*InstructionIR]*asyncSite
	CapturedValues     map[*ValueIR]struct{}
	FailureFunctionsIR map[*FunctionIR]bool
}

// compileAsyncSitesIR plans asynchronous launches from the canonical module IR.
func compileAsyncSitesIR(module *ModuleIR, packageSources sourcePackageMap, ruraqPackagePath string, programType ebpf.ProgramType, resources map[string]mapResource, mapSpecs map[string]*ebpf.MapSpec) (*asyncCompilation, error) {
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
					launchIR:              instruction,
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
		timerCallIR:    call,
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

func validateAsyncBTFABIIR(module *ModuleIR, entry *FunctionIR, packageSources sourcePackageMap, sourcePackagePath string) error {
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
	site.mapSpec = &ebpf.MapSpec{
		Name:       site.MapName,
		Type:       ebpf.Array,
		KeySize:    4,
		ValueSize:  uint32(site.ValueSize),
		MaxEntries: asyncWorkItemCount,
		Key:        keyType,
		Value:      valueType,
	}
	resources[site.MapName] = resource
	mapSpecs[site.MapName] = site.mapSpec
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

func asyncCallbackMetadata(site *asyncSite) *btf.Func {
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

func asyncKfuncBTFTypes(async *asyncCompilation) []btf.Type {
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
	for _, function := range workqueueKfuncMetadata() {
		types = append(types, function)
	}
	return types
}

func workqueueKfuncMetadata() []*btf.Func {
	intType := &btf.Int{Name: "int", Size: 4, Encoding: btf.Signed}
	uintType := &btf.Int{Name: "unsigned int", Size: 4, Encoding: btf.Unsigned}
	uint64Type := &btf.Int{Name: "unsigned long long", Size: 8, Encoding: btf.Unsigned}
	wqType := &btf.Struct{Name: bpfWQCallbackStruct, Size: 16, Members: []btf.Member{{
		Name: "__opaque", Type: &btf.Array{Index: intType, Type: uint64Type, Nelems: 2}, Offset: 0,
	}}}
	voidPointer := &btf.Pointer{Target: &btf.Void{}}
	callbackProto := &btf.FuncProto{
		Return: intType,
		Params: []btf.FuncParam{
			{Name: "map", Type: voidPointer},
			{Name: "key", Type: &btf.Pointer{Target: intType}},
			{Name: "value", Type: voidPointer},
		},
	}
	return []*btf.Func{
		{Name: bpfWQInitKfunc, Linkage: btf.ExternFunc, Type: &btf.FuncProto{Return: intType, Params: []btf.FuncParam{
			{Name: "wq", Type: &btf.Pointer{Target: wqType}},
			{Name: "p__const_map", Type: voidPointer},
			{Name: "flags", Type: uintType},
		}}},
		{Name: bpfWQSetCallbackKfunc, Linkage: btf.ExternFunc, Type: &btf.FuncProto{Return: intType, Params: []btf.FuncParam{
			{Name: "wq", Type: &btf.Pointer{Target: wqType}},
			{Name: "callback_fn", Type: &btf.Pointer{Target: callbackProto}},
			{Name: "flags", Type: uintType},
		}}},
		{Name: bpfWQStartKfunc, Linkage: btf.ExternFunc, Type: &btf.FuncProto{Return: intType, Params: []btf.FuncParam{
			{Name: "wq", Type: &btf.Pointer{Target: wqType}},
			{Name: "flags", Type: uintType},
		}}},
		// The older implementation symbol exposes the injected argument in
		// BTF. Linux 7.3 strips it from the public callback prototype.
		{Name: bpfWQSetCallbackImpl, Linkage: btf.ExternFunc, Type: &btf.FuncProto{Return: intType, Params: []btf.FuncParam{
			{Name: "wq", Type: &btf.Pointer{Target: wqType}},
			{Name: "callback_fn", Type: &btf.Pointer{Target: callbackProto}},
			{Name: "flags", Type: uintType},
			{Name: "aux", Type: voidPointer},
		}}},
	}
}

type asyncKfuncIDs struct {
	Init            btf.TypeID
	SetCallback     btf.TypeID
	setCallbackName string
	Start           btf.TypeID
}

func resolveAsyncKfuncIDs(kernelTypes *btf.Spec) (asyncKfuncIDs, error) {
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
	return asyncKfuncIDs{Init: initID, SetCallback: setCallbackID, setCallbackName: setCallbackName, Start: startID}, nil
}

func resolveTimeOperationExternal(function *ExternalFunc) (string, bool) {
	if function == nil || function.PkgPath != "time" {
		return "", false
	}
	name := function.Name
	if function.Object != nil {
		name = function.Object.Name()
	}
	signature := function.Signature
	if signature == nil {
		return "", false
	}
	if receiver := signature.Recv(); receiver != nil {
		typ := types.Unalias(receiver.Type())
		if pointer, ok := typ.(*types.Pointer); ok {
			typ = types.Unalias(pointer.Elem())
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
			switch name {
			case "Stop", "Reset":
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
	default:
		return "", false
	}
}

func isTimeAfterFuncExternal(function *ExternalFunc) bool {
	return function != nil && function.PkgPath == "time" && function.Name == "AfterFunc"
}

// Exported concurrency (channels, select, workqueues, timers) API for root package internal.
type (
	ChannelCompilation   = channelCompilation
	ChannelResource      = channelResource
	LocalChannelResource = localChannelResource
	ChannelSelect        = channelSelect
	ChannelCase          = channelCase
	ChannelResolution    = channelResolution
	AsyncCompilation     = asyncCompilation
	AsyncSite            = asyncSite
	AsyncKfuncIDs        = asyncKfuncIDs
)

const (
	AsyncWorkItemCount         = asyncWorkItemCount
	AsyncStateOffset           = asyncStateOffset
	AsyncStateUninitialized    = asyncStateUninitialized
	AsyncStateInitializing     = asyncStateInitializing
	AsyncStateIdle             = asyncStateIdle
	AsyncStateBusy             = asyncStateBusy
	AsyncStateDead             = asyncStateDead
	AsyncTimerSite             = asyncTimerSite
	BPFResLockKfunc            = bpfResLockKfunc
	BPFResUnlockKfunc          = bpfResUnlockKfunc
	BPFWQInitKfunc             = bpfWQInitKfunc
	BPFWQSetCallbackKfunc      = bpfWQSetCallbackKfunc
	BPFWQSetCallbackImpl       = bpfWQSetCallbackImpl
	BPFWQStartKfunc            = bpfWQStartKfunc
	ChannelHeadOffset          = channelHeadOffset
	ChannelTailOffset          = channelTailOffset
	ChannelCountOffset         = channelCountOffset
	ChannelSlotsOffset         = channelSlotsOffset
	LocalChannelClosedOffset   = localChannelClosedOffset
	LocalChannelCapacityOffset = localChannelCapacityOffset
	LocalChannelSlotsOffset    = localChannelSlotsOffset
	MaxChannelBufferBytes      = maxChannelBufferBytes
	MaxChannelDiagnostics      = maxChannelDiagnostics
	ChannelDiagnosticsMap      = channelDiagnosticsMap
	ChannelMapReadOnlyUser     = channelMapReadOnlyUser
	BPFResSpinLockTypeName     = bpfResSpinLockTypeName
	AsyncMapNamePrefix         = asyncMapNamePrefix
	AsyncPayloadOffset         = asyncPayloadOffset
)

func CompileChannelsIR(module *ModuleIR, packageSources sourcePackageMap, ruraqPackagePath string, programType ebpf.ProgramType, resources map[string]mapResource, mapSpecs map[string]*ebpf.MapSpec, analyses map[*FunctionIR]*functionAnalysis, persistent *persistentResourcePlan) (*channelCompilation, error) {
	return compileChannelsIR(module, packageSources, ruraqPackagePath, programType, resources, mapSpecs, analyses, persistent)
}
func CompileAsyncSitesIR(module *ModuleIR, packageSources sourcePackageMap, ruraqPackagePath string, programType ebpf.ProgramType, resources map[string]mapResource, mapSpecs map[string]*ebpf.MapSpec) (*asyncCompilation, error) {
	return compileAsyncSitesIR(module, packageSources, ruraqPackagePath, programType, resources, mapSpecs)
}
func IsChannelType(typ types.Type) bool { return isChannelType(typ) }
func ChannelResolutionCapacity(resolution channelResolution) uint32 {
	return channelResolutionCapacity(resolution)
}
func ChannelResolutionElement(resolution channelResolution) (types.Type, int, int) {
	return channelResolutionElement(resolution)
}
func SelectionHasBufferedChannel(selection channelSelect) bool {
	return selectionHasBufferedChannel(selection)
}
func SelectionHasPersistentChannel(selection channelSelect) bool {
	return selectionHasPersistentChannel(selection)
}
func ChannelKfuncBTFTypes(channels *channelCompilation) []btf.Type {
	return channelKfuncBTFTypes(channels)
}
func ValidateAsyncBTFABIIR(module *ModuleIR, entry *FunctionIR, packageSources sourcePackageMap, sourcePackagePath string) error {
	return validateAsyncBTFABIIR(module, entry, packageSources, sourcePackagePath)
}
func AsyncKfuncBTFTypes(async *asyncCompilation) []btf.Type { return asyncKfuncBTFTypes(async) }
func AsyncCallbackMetadata(site *asyncSite) *btf.Func       { return asyncCallbackMetadata(site) }
func WorkqueueKfuncMetadata() []*btf.Func                   { return workqueueKfuncMetadata() }
func ResolveAsyncKfuncIDs(kernelTypes *btf.Spec) (asyncKfuncIDs, error) {
	return resolveAsyncKfuncIDs(kernelTypes)
}
func AsyncQualifiedFunction(function *FunctionIR) string { return asyncQualifiedFunction(function) }
func AsyncLaunchTargetIR(parent *FunctionIR, call *CallCommonIR) (*FunctionIR, *InstructionIR, error) {
	return asyncLaunchTargetIR(parent, call)
}
func AsyncClosureBindings(closure *InstructionIR) []ValueID { return asyncClosureBindings(closure) }
func SupportedAsyncClosureIR(parent *FunctionIR, closure *InstructionIR, target *FunctionIR) bool {
	return supportedAsyncClosureIR(parent, closure, target)
}
func AsyncStaticFunctionArgument(parent *FunctionIR, id ValueID) (*FunctionIR, *InstructionIR, bool) {
	return asyncStaticFunctionArgument(parent, id)
}
func IsTimeAfterFuncCallIR(function *FunctionIR, call *CallCommonIR) bool {
	return isTimeAfterFuncCallIR(function, call)
}
func ResolveTimeOperationExternal(function *ExternalFunc) (string, bool) {
	return resolveTimeOperationExternal(function)
}
func IsTimeAfterFuncExternal(function *ExternalFunc) bool { return isTimeAfterFuncExternal(function) }

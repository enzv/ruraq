// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"sort"

	"ruraq.dev/internal/diag"
	"ruraq.dev/internal/isa"
)

// Value is a value owned by a single function in Module. IDs are dense
// within that function and can index Func.Values directly.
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

// IsConst reports whether v is a compile-time constant value.
func (v *Value) IsConst() bool { return v != nil && v.Kind == ValConst }

// IsNil reports whether v is a typed nil constant.
func (v *Value) IsNil() bool {
	return v != nil && v.Kind == ValConst && v.Const == nil
}

// Int64 returns the signed 64-bit integer value of a constant Value.
func (v *Value) Int64() int64 {
	if v == nil || v.Const == nil {
		return 0
	}
	value, _ := constant.Int64Val(constant.ToInt(v.Const))
	return value
}

// Uint64 returns the unsigned 64-bit integer value of a constant Value.
func (v *Value) Uint64() uint64 {
	if v == nil || v.Const == nil {
		return 0
	}
	value, _ := constant.Uint64Val(constant.ToInt(v.Const))
	return value
}

// Float64 returns the float64 value of a constant Value.
func (v *Value) Float64() float64 {
	if v == nil || v.Const == nil {
		return 0
	}
	value, _ := constant.Float64Val(constant.ToFloat(v.Const))
	return value
}

// Complex128 returns the complex128 value of a constant Value.
func (v *Value) Complex128() complex128 {
	if v == nil || v.Const == nil {
		return 0
	}
	realPart, _ := constant.Float64Val(constant.ToFloat(constant.Real(v.Const)))
	imagPart, _ := constant.Float64Val(constant.ToFloat(constant.Imag(v.Const)))
	return complex(realPart, imagPart)
}

// String formats v for diagnostics and MIR dumps.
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

// Func records one reachable function and its function-local values,
// blocks, calls, and compiler analyses.
type Func struct {
	ID         int
	Name       string
	RelName    string
	PkgPath    string
	Signature  *types.Signature
	Object     *types.Func
	Pos        token.Pos
	Synthetic  string
	Origin     *Func
	OriginExt  *ExternalFunc
	TypeArgs   []types.Type
	TypeParams *types.TypeParamList
	Parent     *Func
	Syntax     ast.Node
	Params     []ValueID
	FreeVars   []ValueID
	Values     []*Value
	Blocks     []*Block
	Recover    *Block
	Source     *SourcePackage
	Calls      []*CallEdge
	Effects    EffectSummary

	BoundedRecursionIR map[*Inst]BoundedRecursiveCall
}

// QualifiedName returns the package-qualified display name of fn.
func (fn *Func) QualifiedName() string {
	if fn == nil {
		return "<unknown function>"
	}
	name := fn.Name
	if name == "" {
		name = fn.RelName
	}
	if fn.PkgPath == "" {
		return name
	}
	return fn.PkgPath + "." + name
}

// Value returns the value with id, or nil if id is outside fn.
func (fn *Func) Value(id ValueID) *Value {
	if fn == nil || id == NoValue || int(id) >= len(fn.Values) {
		return nil
	}
	return fn.Values[id]
}

// NewConst adds a function-local constant to fn and returns its identifier.
func (fn *Func) NewConst(value constant.Value, typ types.Type) ValueID {
	if fn == nil {
		return NoValue
	}
	if len(fn.Values) == 0 {
		fn.Values = []*Value{nil}
	}
	id := ValueID(len(fn.Values))
	fn.Values = append(fn.Values, &Value{
		ID:       id,
		Kind:     ValConst,
		Type:     typ,
		Const:    value,
		Function: fn,
	})
	return id
}

// DomPreorder returns the dominator tree in deterministic preorder.
func (fn *Func) DomPreorder() []*Block {
	if fn == nil || len(fn.Blocks) == 0 {
		return nil
	}
	var result []*Block
	seen := make(map[*Block]struct{}, len(fn.Blocks))
	var visit func(*Block)
	visit = func(block *Block) {
		if block == nil {
			return
		}
		if _, duplicate := seen[block]; duplicate {
			return
		}
		seen[block] = struct{}{}
		result = append(result, block)
		for _, child := range block.Dominees {
			visit(child)
		}
	}
	visit(fn.Blocks[0])
	return result
}

// Block records a function's control-flow edges and dominator relationships.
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

// Dominates reports whether b dominates other in the function's CFG.
func (b *Block) Dominates(other *Block) bool {
	return b != nil && other != nil && b.Function == other.Function &&
		b.domPre <= other.domPre && other.domPost <= b.domPost
}

// SetDomInterval sets the dominator tree DFS entry/exit timestamps on b.
func (b *Block) SetDomInterval(pre, post int) {
	if b != nil {
		b.domPre = pre
		b.domPost = post
	}
}

// DomPre returns the dominator tree DFS entry timestamp.
func (b *Block) DomPre() int {
	if b == nil {
		return 0
	}
	return b.domPre
}

// DomPost returns the dominator tree DFS exit timestamp.
func (b *Block) DomPost() int {
	if b == nil {
		return 0
	}
	return b.domPost
}

// Inst records an operation, ordered ValueID operands, typed
// operation data, and memory annotations for one source instruction.
type Inst struct {
	ID       ValueID
	Args     []ValueID
	Token    token.Token
	CommaOk  bool
	FieldIdx int
	Heap     bool
	ChanDir  types.ChanDir
	IsString bool
	Asserted types.Type
	Call     *CallCommon
	PhiEdges []PhiEdge
	Select   *SelectData
	Targets  []*Block

	Operation Op
	Type      types.Type
	Position  token.Pos
	Block     *Block
	Reads     []MemoryRef
	Writes    []MemoryRef
}

// VerifyModule checks structural, SSA, dominator, call-graph, memory-region,
// effect, and escape invariants for module.
func VerifyModule(module *Module) error {
	if module == nil || module.Entry == nil || len(module.Functions) == 0 {
		return rejectIR("module has no entry function")
	}
	if module.Functions[0] != module.Entry {
		return rejectIR("entry function is not first in deterministic function order")
	}
	proofs := indexModuleProofs(module.Proofs)

	functions := make(map[*Func]struct{}, len(module.Functions))
	moduleEdges := make(map[*CallEdge]int, len(module.CallEdges))
	for _, edge := range module.CallEdges {
		if edge == nil {
			return rejectIR("module contains a nil call edge")
		}
		moduleEdges[edge]++
	}
	for _, function := range module.Functions {
		if function == nil {
			return rejectIR("module contains a nil function")
		}
		if _, exists := functions[function]; exists {
			return rejectIR("module contains a duplicate function")
		}
		functions[function] = struct{}{}
	}
	for _, function := range module.Functions {
		if err := verifyFunction(module, function, functions, proofs); err != nil {
			return err
		}
		if err := verifyFunctionSealed(function); err != nil {
			return err
		}
		if err := verifyFunctionEffectProofs(function, proofs); err != nil {
			return err
		}
		if err := verifyFunctionEscapeProofs(module, function, proofs); err != nil {
			return err
		}
	}
	functionEdges := make(map[*CallEdge]int, len(module.CallEdges))
	for _, function := range module.Functions {
		for _, edge := range function.Calls {
			if edge == nil {
				return rejectIR("function contains a nil call edge")
			}
			functionEdges[edge]++
		}
	}
	for _, edge := range module.CallEdges {
		if edge.Caller == nil || edge.CallSite == nil {
			return rejectIR("module contains an incomplete call edge")
		}
		if moduleEdges[edge] != 1 || functionEdges[edge] != 1 {
			return rejectIR("call edge is missing from or duplicated in its owning function")
		}
		if _, ok := functions[edge.Caller]; !ok {
			return rejectIR("call edge caller is outside the module")
		}
		if edge.Callee != nil {
			if _, ok := functions[edge.Callee]; !ok || edge.External {
				return rejectIR("internal call edge has inconsistent target classification")
			}
		} else if !edge.External {
			return rejectIR("unresolved call edge is not marked external")
		}
		if edge.CallSite.Block == nil || edge.CallSite.Block.Function != edge.Caller {
			return rejectIR("call edge site is outside its caller")
		}
		if !isCallOp(edge.CallSite.Operation) || !containsInst(edge.CallSite.Block.Instructions, edge.CallSite) {
			return rejectIR("call edge site is not a call instruction in its caller")
		}
		for _, id := range edge.Arguments {
			if edge.Caller.Value(id) == nil {
				return rejectIR("call edge argument refers outside its caller")
			}
		}
		for _, id := range edge.Captures {
			if edge.Caller.Value(id) == nil {
				return rejectIR("call edge capture refers outside its caller")
			}
		}
		if edge.FunctionParameter != nil && (edge.FunctionParameter.Function != edge.Caller || edge.FunctionParameter.Kind != ValParam) {
			return rejectIR("callback call edge parameter is outside its caller")
		}
	}
	for edge := range functionEdges {
		if moduleEdges[edge] != 1 {
			return rejectIR("function call edge is absent from the module call list")
		}
	}
	return nil
}

// Verify runs lightweight SSA dominance and CFG consistency checks across m.
func (m *Module) Verify() error {
	if m == nil {
		return diag.Errorf("ruraq: nil ModuleIR")
	}
	var errs []error
	for _, fn := range m.Functions {
		if err := fn.Verify(); err != nil {
			errs = append(errs, err)
		}
	}
	return errors.Join(errs...)
}

// Verify runs lightweight SSA dominance and CFG consistency checks on fn.
func (fn *Func) Verify() error {
	if fn == nil || len(fn.Blocks) == 0 {
		return nil
	}
	var errs []error
	defBlock := make(map[ValueID]*Block, len(fn.Values))
	for _, v := range fn.Values {
		if v != nil && v.Def != nil {
			defBlock[v.ID] = v.Def.Block
		}
	}

	for idx, blk := range fn.Blocks {
		if blk.Function != fn || blk.Index != idx {
			errs = append(errs, diag.Errorf("%s: block[%d] metadata mismatch", fn.Name, idx))
		}
		for _, succ := range blk.Successors {
			if !slices.Contains(succ.Predecessors, blk) {
				errs = append(errs, diag.Errorf("%s: block %d -> %d missing predecessor back-edge", fn.Name, blk.Index, succ.Index))
			}
		}
		seenNonPhi := false
		for _, inst := range blk.Instructions {
			if inst.Block != blk {
				errs = append(errs, diag.Errorf("%s: inst %d block pointer mismatch", fn.Name, inst.ID))
			}
			if inst.Operation == OpPhi {
				if seenNonPhi {
					errs = append(errs, diag.Errorf("%s: block %d has Phi after non-Phi instruction", fn.Name, blk.Index))
				}
				if len(inst.PhiEdges) != len(blk.Predecessors) {
					errs = append(errs, diag.Errorf("%s: block %d Phi has %d edges, want %d predecessors", fn.Name, blk.Index, len(inst.PhiEdges), len(blk.Predecessors)))
				}
				continue
			}
			seenNonPhi = true
			for _, arg := range inst.Args {
				if defBlk := defBlock[arg]; defBlk != nil && !defBlk.Dominates(blk) {
					errs = append(errs, diag.Errorf("%s: value %d in block %d does not dominate use in block %d", fn.Name, arg, defBlk.Index, blk.Index))
				}
			}
		}
	}
	return errors.Join(errs...)
}

type moduleProofIndex struct {
	memory  map[memoryProofKey]struct{}
	escapes map[escapeProofKey]struct{}
}

type memoryProofKey struct {
	rule       ProofKind
	function   string
	position   token.Pos
	origin     *Value
	accessMode MemoryAccessMode
	hasAccess  bool
	access     MemoryAccess
}

type escapeProofKey struct {
	function string
	position token.Pos
	origin   *Value
	subject  string
	reason   string
}

func indexModuleProofs(proofs []ProofWitness) moduleProofIndex {
	index := moduleProofIndex{
		memory:  make(map[memoryProofKey]struct{}, len(proofs)),
		escapes: make(map[escapeProofKey]struct{}),
	}
	for _, proof := range proofs {
		switch proof.Rule {
		case ProofMemoryUnknown:
			index.memory[memoryProofKey{
				rule: proof.Rule, function: proof.Function, position: proof.Position,
				origin: proof.Origin, accessMode: proof.AccessMode,
			}] = struct{}{}
		case ProofMemoryRegion, ProofMemoryRange, ProofPointerClass:
			index.memory[memoryProofKey{
				rule: proof.Rule, function: proof.Function, position: proof.Position,
				origin: proof.Origin, accessMode: proof.AccessMode,
				hasAccess: proof.HasMemoryAccess, access: proof.MemoryAccess,
			}] = struct{}{}
		case ProofEscapeAnalysis:
			index.escapes[escapeProofKey{
				function: proof.Function, position: proof.Position, origin: proof.Origin,
				subject: proof.Subject, reason: proof.Reason,
			}] = struct{}{}
		}
	}
	return index
}

func isCallOp(operation Op) bool {
	return operation == OpCall || operation == OpGo || operation == OpDefer
}

func containsInst(instructions []*Inst, target *Inst) bool {
	return slices.Contains(instructions, target)
}

func containsBlock(blocks []*Block, candidate *Block) bool {
	return slices.Contains(blocks, candidate)
}

func verifyFunctionEscapeProofs(module *Module, function *Func, proofs moduleProofIndex) error {
	if len(module.EscapeSummaries) == 0 {
		return nil
	}
	summary, ok := module.EscapeSummaries[function]
	if !ok {
		return rejectIR("function is missing its escape summary")
	}
	for index := range summary.Parameters {
		if index < 0 || index >= len(function.Params) {
			return rejectIR("escape summary refers to a nonexistent parameter")
		}
	}
	for index := range summary.Captures {
		if index < 0 || index >= len(function.FreeVars) {
			return rejectIR("escape summary refers to a nonexistent closure capture")
		}
	}
	for region := range summary.Regions {
		found := false
		for fact := range summary.Facts {
			if fact.Region == region {
				found = true
				break
			}
		}
		if !found {
			return rejectIR("escape region has no source-value provenance")
		}
	}
	for index := range summary.Parameters {
		if !escapeSummaryHasFormalFact(summary, RegionBorrowed, index) {
			return rejectIR("escaped parameter has no source-value provenance")
		}
	}
	for index := range summary.Captures {
		if !escapeSummaryHasFormalFact(summary, RegionCaptured, index) {
			return rejectIR("escaped closure capture has no source-value provenance")
		}
	}
	for fact := range summary.Facts {
		origin := "<unknown>"
		if fact.Origin != nil {
			origin = fact.Origin.String()
		}
		subject := fmt.Sprintf("%s rooted at %s crosses a lifetime boundary", origin, MemoryRegionOwnerName(fact.Region))
		_, found := proofs.escapes[escapeProofKey{
			function: function.QualifiedName(), position: fact.Position, origin: fact.Origin,
			subject: subject, reason: fact.Reason,
		}]
		if !found || fact.Origin == nil {
			return rejectIR("escape fact lacks a source-located lifetime witness")
		}
	}
	return nil
}

func escapeSummaryHasFormalFact(summary EscapeSummary, kind RegionKind, index int) bool {
	for fact := range summary.Facts {
		if fact.Region.Kind != kind {
			continue
		}
		if kind == RegionBorrowed && fact.Region.ParameterIndex == index || kind == RegionCaptured && fact.Region.CaptureIndex == index {
			return true
		}
	}
	return false
}

func verifyFunction(module *Module, function *Func, moduleFunctions map[*Func]struct{}, proofs moduleProofIndex) error {
	blocks := make(map[*Block]struct{}, len(function.Blocks))
	for index, block := range function.Blocks {
		if block == nil || block.Index != index || block.Function != function {
			return rejectIR("function block order or identity is invalid")
		}
		if _, exists := blocks[block]; exists {
			return rejectIR("function contains a duplicate basic block")
		}
		blocks[block] = struct{}{}
		for _, instruction := range block.Instructions {
			if instruction == nil || instruction.Block != block {
				return rejectIR("IR instruction order or parent block is invalid")
			}
			if err := verifyInstructionMemoryAnnotations(module, function, instruction); err != nil {
				return err
			}
			for _, operandID := range instruction.Args {
				if operandID == NoValue {
					continue
				}
				operand := function.Value(operandID)
				if operand == nil || operand.Type == nil {
					return rejectIR("instruction has a nil or untyped operand")
				}
			}
			if err := verifyMemoryRefs(instruction.Reads); err != nil {
				return err
			}
			if err := verifyMemoryRefs(instruction.Writes); err != nil {
				return err
			}
			if err := verifyMemoryRefProofs(proofs, function, instruction, instruction.Reads, MemoryRead); err != nil {
				return err
			}
			if err := verifyMemoryRefProofs(proofs, function, instruction, instruction.Writes, MemoryWrite); err != nil {
				return err
			}
		}
	}
	for _, block := range function.Blocks {
		for _, instruction := range block.Instructions {
			switch instruction.Operation {
			case OpIf:
				if len(instruction.Targets) != 2 ||
					!(len(block.Successors) == 2 && instruction.Targets[0] == block.Successors[0] && instruction.Targets[1] == block.Successors[1]) &&
						!(len(block.Successors) == 1 && instruction.Targets[0] == block.Successors[0] && instruction.Targets[1] == block.Successors[0]) {
					return rejectIR("if instruction targets do not match its two CFG successors")
				}
			case OpJump:
				if len(instruction.Targets) != 1 || len(block.Successors) != 1 || instruction.Targets[0] != block.Successors[0] {
					return rejectIR("jump instruction target does not match its CFG successor")
				}
			default:
				if len(instruction.Targets) != 0 {
					return rejectIR("non-branch instruction contains control-flow targets")
				}
			}
		}
		for _, successor := range block.Successors {
			if _, exists := blocks[successor]; successor == nil || !exists || successor.Function != function || !containsBlock(successor.Predecessors, block) {
				return rejectIR("CFG successor and predecessor lists disagree")
			}
		}
		for _, predecessor := range block.Predecessors {
			if _, exists := blocks[predecessor]; predecessor == nil || !exists || predecessor.Function != function || !containsBlock(predecessor.Successors, block) {
				return rejectIR("CFG predecessor and successor lists disagree")
			}
		}
	}
	for _, edge := range function.Calls {
		if edge == nil {
			return rejectIR("function contains a nil call edge")
		}
		if edge.Caller != function {
			return rejectIR("function call edge has a different caller")
		}
		if edge.Callee != nil {
			if _, ok := moduleFunctions[edge.Callee]; !ok {
				return rejectIR("call edge target is outside the reachable function set")
			}
		}
		for _, id := range edge.Arguments {
			if function.Value(id) == nil {
				return rejectIR("call edge argument refers outside its caller")
			}
		}
		for _, id := range edge.Captures {
			if function.Value(id) == nil {
				return rejectIR("call edge capture refers outside its caller")
			}
		}
	}
	return nil
}

func verifyFunctionSealed(function *Func) error {
	if function == nil || len(function.Values) == 0 || function.Values[0] != nil {
		return rejectIR("function value table must reserve ValueID 0 for NoValue")
	}
	blocks := make(map[*Block]struct{}, len(function.Blocks))
	instructionOrder := make(map[*Inst]int)
	for _, block := range function.Blocks {
		if block == nil || block.Function != function {
			return rejectIR("block has no owning function")
		}
		blocks[block] = struct{}{}
		for index, instruction := range block.Instructions {
			if instruction == nil || instruction.Block != block {
				return rejectIR("instruction has no owning block")
			}
			if _, duplicate := instructionOrder[instruction]; duplicate {
				return rejectIR("instruction appears in multiple block positions")
			}
			instructionOrder[instruction] = index
		}
	}
	for index, value := range function.Values {
		if index == 0 {
			continue
		}
		if value == nil || value.Function != function || value.ID != ValueID(index) || value.Kind == ValInvalid {
			return rejectIR("function value table has an invalid or non-dense ValueID")
		}
		if value.Kind == ValInstr {
			if value.Def == nil || value.Def.ID != value.ID || value.Def.Block == nil || value.Def.Block.Function != function {
				return rejectIR("instruction value has no matching definition")
			}
			if _, present := instructionOrder[value.Def]; !present {
				return rejectIR("instruction value definition is absent from its block")
			}
		} else if value.Def != nil {
			return rejectIR("non-instruction value has an instruction definition")
		}
		switch value.Kind {
		case ValParam:
			if value.Index < 0 || value.Index >= len(function.Params) || function.Params[value.Index] != value.ID {
				return rejectIR("parameter value has an invalid function index")
			}
		case ValFreeVar:
			if value.Index < 0 || value.Index >= len(function.FreeVars) || function.FreeVars[value.Index] != value.ID {
				return rejectIR("free variable value has an invalid function index")
			}
		case ValConst:
			if value.Type == nil {
				return rejectIR("constant value has no Go type")
			}
		case ValGlobal:
			if value.Global == nil {
				return rejectIR("global value has no global descriptor")
			}
		case ValFunc:
			if value.Callee == nil && value.ExtFunc == nil {
				return rejectIR("function value has no function descriptor")
			}
		}
		seenUsers := make(map[*Inst]struct{}, len(value.Users))
		for _, user := range value.Users {
			if user == nil || user.Block == nil || user.Block.Function != function {
				return rejectIR("value use refers outside its owning function")
			}
			if _, duplicate := seenUsers[user]; duplicate {
				return rejectIR("value use list contains a duplicate instruction")
			}
			seenUsers[user] = struct{}{}
			if !slices.Contains(user.Args, value.ID) {
				return rejectIR("value user edge is not represented by an instruction argument")
			}
		}
	}
	for _, block := range function.Blocks {
		if block == nil || block.Function != function {
			return rejectIR("block has no owning function")
		}
		for _, instruction := range block.Instructions {
			if instruction == nil || instruction.Operation == OpUnknown {
				return rejectIR("instruction is missing a supported operation")
			}
			if instruction.ID != NoValue {
				value := function.Value(instruction.ID)
				if value == nil || value.Def != instruction || !SameType(value.Type, instruction.Type) {
					return rejectIR("instruction result ID does not match its value definition")
				}
			}
			for _, arg := range instruction.Args {
				if arg == NoValue {
					continue
				}
				value := function.Value(arg)
				if value == nil {
					return rejectIR("instruction argument refers to an unknown ValueID")
				}
				if !slices.Contains(value.Users, instruction) {
					return rejectIR("instruction argument has no matching value user edge")
				}
			}
			if instruction.Operation != OpPhi {
				for _, arg := range instruction.Args {
					if arg == NoValue {
						continue
					}
					if !valueAvailableAtInstruction(function.Value(arg), instruction, instructionOrder) {
						return rejectIR("instruction operand is not defined along every path to its use")
					}
				}
			}
			if instruction.Operation == OpPhi {
				if len(instruction.PhiEdges) != len(block.Predecessors) {
					return rejectIR("phi edge count differs from block predecessor count")
				}
				if len(instruction.Args) != len(instruction.PhiEdges) {
					return rejectIR("phi operand count differs from its incoming edge count")
				}
				for index, edge := range instruction.PhiEdges {
					value := function.Value(edge.Value)
					if edge.Pred != block.Predecessors[index] || value == nil || instruction.Args[index] != edge.Value {
						return rejectIR("phi edge does not match its predecessor or value")
					}
					if !SameType(value.Type, instruction.Type) || !valueAvailableAtBlockEnd(value, edge.Pred, instructionOrder) {
						return rejectIR("phi operand has an incompatible type or is unavailable on its incoming edge")
					}
				}
			}
			for _, target := range instruction.Targets {
				if target == nil || target.Function != function || !containsBlock(block.Successors, target) {
					return rejectIR("control-flow target is not a successor of its block")
				}
			}
		}
	}
	domPreorder := function.DomPreorder()
	if len(domPreorder) != len(function.Blocks) {
		return rejectIR("dominator tree does not cover every function block")
	}
	if len(function.Blocks) != 0 && domPreorder[0] != function.Blocks[0] {
		return rejectIR("dominator preorder does not start at the entry block")
	}
	preorderBlocks := make(map[*Block]struct{}, len(domPreorder))
	domineeParents := make(map[*Block]int, len(function.Blocks))
	preIntervals := make(map[int]*Block, len(function.Blocks))
	postIntervals := make(map[int]*Block, len(function.Blocks))
	for _, block := range domPreorder {
		if _, exists := blocks[block]; !exists {
			return rejectIR("dominator preorder contains a block outside its function")
		}
		if _, duplicate := preorderBlocks[block]; duplicate {
			return rejectIR("dominator preorder contains a duplicate block")
		}
		preorderBlocks[block] = struct{}{}
	}
	if len(function.Blocks) != 0 && function.Blocks[0].Idom != nil {
		return rejectIR("entry block has an immediate dominator")
	}
	for index, block := range function.Blocks {
		if block.domPre <= 0 || block.domPost <= block.domPre {
			return rejectIR("dominator interval is invalid")
		}
		if previous := preIntervals[block.domPre]; previous != nil && previous != block {
			return rejectIR("dominator preorder intervals overlap at an entry timestamp")
		}
		if previous := postIntervals[block.domPost]; previous != nil && previous != block {
			return rejectIR("dominator preorder intervals overlap at an exit timestamp")
		}
		preIntervals[block.domPre] = block
		postIntervals[block.domPost] = block
		if index != 0 && (block.Idom == nil || block.Idom.Function != function || !block.Idom.Dominates(block)) {
			return rejectIR("non-entry block has no valid immediate dominator")
		}
		children := make(map[*Block]struct{}, len(block.Dominees))
		for _, child := range block.Dominees {
			if child == nil || child.Function != function || child.Idom != block {
				return rejectIR("dominator parent and child lists disagree")
			}
			if _, duplicate := children[child]; duplicate {
				return rejectIR("dominator child is listed more than once")
			}
			children[child] = struct{}{}
			if block.domPre >= child.domPre || child.domPost >= block.domPost {
				return rejectIR("dominator child interval is outside its parent")
			}
			domineeParents[child]++
		}
		childrenByPreorder := append([]*Block(nil), block.Dominees...)
		sort.Slice(childrenByPreorder, func(i, j int) bool {
			return childrenByPreorder[i].domPre < childrenByPreorder[j].domPre
		})
		for childIndex := 1; childIndex < len(childrenByPreorder); childIndex++ {
			if childrenByPreorder[childIndex-1].domPost >= childrenByPreorder[childIndex].domPre {
				return rejectIR("sibling dominator intervals overlap")
			}
		}
	}
	for index, block := range function.Blocks {
		if index == 0 {
			if domineeCount := domineeParents[block]; domineeCount != 0 {
				return rejectIR("entry block is listed as a dominator child")
			}
		} else if domineeParents[block] != 1 {
			return rejectIR("non-entry block is not listed exactly once under its immediate dominator")
		}
	}
	return nil
}

func valueAvailableAtInstruction(value *Value, use *Inst, order map[*Inst]int) bool {
	if value == nil || use == nil || use.Block == nil || value.Function != use.Block.Function {
		return false
	}
	if value.Kind != ValInstr {
		return true
	}
	definition := value.Def
	if definition == nil || definition.Block == nil {
		return false
	}
	if definition.Block == use.Block {
		definitionIndex, defined := order[definition]
		useIndex, used := order[use]
		return defined && used && definitionIndex < useIndex
	}
	return definition.Block.Dominates(use.Block)
}

func valueAvailableAtBlockEnd(value *Value, block *Block, order map[*Inst]int) bool {
	if value == nil || block == nil || value.Function != block.Function {
		return false
	}
	if value.Kind != ValInstr {
		return true
	}
	definition := value.Def
	if definition == nil || definition.Block == nil {
		return false
	}
	if definition.Block == block {
		_, defined := order[definition]
		return defined
	}
	return definition.Block.Dominates(block)
}

func verifyInstructionMemoryAnnotations(module *Module, function *Func, instruction *Inst) error {
	expectedReads, expectedWrites := InstructionMemoryOperands(instruction)
	if err := verifyMemoryOperandReferences(module, function, expectedReads, instruction.Reads); err != nil {
		return &diag.Error{Message: fmt.Sprintf("%v: read annotation for %v", err, instruction), Cause: err}
	}
	if err := verifyMemoryOperandReferences(module, function, expectedWrites, instruction.Writes); err != nil {
		return &diag.Error{Message: fmt.Sprintf("%v: write annotation for %v", err, instruction), Cause: err}
	}
	return nil
}

func verifyMemoryOperandReferences(module *Module, function *Func, values []ValueID, references []MemoryRef) error {
	if len(values) != len(references) {
		return rejectIR(fmt.Sprintf("memory instruction has %d IR operands but %d typed region references", len(values), len(references)))
	}
	resolver := RegionResolver{Module: module}
	if function.Source != nil {
		resolver.Sizes = function.Source.TypesSizes
	}
	for index, value := range values {
		got := references[index]
		want := resolver.Reference(function, value)
		if !equalMemoryRef(got, want) {
			return rejectIR(fmt.Sprintf("memory operand %d lost or fabricated its typed region metadata", index))
		}
	}
	return nil
}

func equalMemoryRef(left, right MemoryRef) bool {
	if left.Origin != right.Origin || left.PointerClass != right.PointerClass ||
		!SameType(left.Type, right.Type) || !SameType(left.ValueType, right.ValueType) ||
		left.Size != right.Size || left.Range != right.Range || left.Alignment != right.Alignment ||
		left.Lifetime != right.Lifetime || left.Mutable != right.Mutable || left.Nullable != right.Nullable ||
		left.Unknown != right.Unknown || len(left.Regions) != len(right.Regions) {
		return false
	}
	for index := range left.Regions {
		if left.Regions[index] != right.Regions[index] {
			return false
		}
	}
	return true
}

func verifyMemoryRefProofs(proofs moduleProofIndex, function *Func, instruction *Inst, refs []MemoryRef, mode MemoryAccessMode) error {
	functionName := function.QualifiedName()
	for _, ref := range refs {
		origin := MemoryRefOriginValue(ref)
		if ref.Unknown || len(ref.Regions) == 0 {
			_, found := proofs.memory[memoryProofKey{
				rule: ProofMemoryUnknown, function: functionName, position: instruction.Position,
				origin: origin, accessMode: mode,
			}]
			if !found {
				return rejectIR("unknown memory reference has no explicit conservative-alias witness")
			}
			continue
		}
		for _, region := range ref.Regions {
			access := MemoryAccess{Region: region, Range: ref.Range}
			for _, rule := range []ProofKind{ProofMemoryRegion, ProofMemoryRange} {
				_, found := proofs.memory[memoryProofKey{
					rule: rule, function: functionName, position: instruction.Position,
					origin: origin, accessMode: mode, hasAccess: true, access: access,
				}]
				if !found {
					return rejectIR("memory reference lacks its region or range witness")
				}
			}
			if ref.PointerClass != isa.VerifierScalar && ref.PointerClass != isa.VerifierUnknownPointer {
				_, found := proofs.memory[memoryProofKey{
					rule: ProofPointerClass, function: functionName, position: instruction.Position,
					origin: origin, accessMode: mode, hasAccess: true, access: access,
				}]
				if !found {
					return rejectIR("memory reference lacks its pointer-class witness")
				}
			}
		}
	}
	return nil
}

func verifyFunctionEffectProofs(function *Func, proofs moduleProofIndex) error {
	functionName := function.QualifiedName()
	for _, effects := range []struct {
		mode     MemoryAccessMode
		accesses map[MemoryAccess]struct{}
	}{
		{mode: MemoryRead, accesses: function.Effects.ReadAccesses},
		{mode: MemoryWrite, accesses: function.Effects.WriteAccesses},
	} {
		for access := range effects.accesses {
			for _, rule := range []ProofKind{ProofMemoryRegion, ProofMemoryRange} {
				_, found := proofs.memory[memoryProofKey{
					rule: rule, function: functionName, position: function.Pos,
					origin: MemoryRegionOwnerValue(access.Region), accessMode: effects.mode,
					hasAccess: true, access: access,
				}]
				if !found {
					return rejectIR("function effect lacks its region or range witness")
				}
			}
		}
	}
	return nil
}

func verifyMemoryRefs(refs []MemoryRef) error {
	for _, ref := range refs {
		if ref.Size < 0 {
			return rejectIR("memory reference has a negative access size")
		}
		if ref.Alignment < 0 {
			return rejectIR("memory reference has a negative alignment")
		}
		if ref.Range.SizeKnown && ref.Range.Size < 0 {
			return rejectIR("memory reference has a negative byte range")
		}
		if ref.Unknown && len(ref.Regions) != 0 {
			return rejectIR("memory reference is both unknown and given a closed region set")
		}
		if ref.ValueType != nil {
			_, isPointer := types.Unalias(ref.ValueType).Underlying().(*types.Pointer)
			_, isSlice := types.Unalias(ref.ValueType).Underlying().(*types.Slice)
			basic, isBasic := types.Unalias(ref.ValueType).Underlying().(*types.Basic)
			isString := isBasic && basic.Kind() == types.String
			if (isPointer || isSlice || isString) && ref.PointerClass == isa.VerifierScalar {
				return rejectIR("pointer-typed memory reference lost its verifier pointer class")
			}
		}
		if ref.Mutable && len(ref.Regions) == 0 {
			return rejectIR("unknown memory reference is marked mutable")
		}
		for _, region := range ref.Regions {
			if region.Kind == RegionUnknown || region.Owner == nil && region.Global == nil {
				return rejectIR("memory region has no stable SSA identity")
			}
		}
	}
	return nil
}

func rejectIR(message string) error {
	return diag.Errorf("ruraq: compiler IR invariant failed: %s", message)
}

// IsCallOperation reports whether operation is a direct, deferred, or
// asynchronous call instruction.
func IsCallOperation(operation Op) bool {
	return operation == OpCall || operation == OpGo || operation == OpDefer
}

// RangeFuncIteratorStopsOnFalse proves that an iterator returns along every
// path where a yield call returns false. Unsupported boolean transformations,
// callback reuse, and cyclic false paths are rejected.
func RangeFuncIteratorStopsOnFalse(plan FunctionParameterPlan) bool {
	if plan.Parameter == nil || plan.Parameter.Function == nil || len(plan.Calls) == 0 {
		return false
	}
	function := plan.Parameter.Function
	callBlocks := make(map[*Block]bool, len(plan.Calls))
	for _, call := range plan.Calls {
		if call == nil || call.Block == nil || !IsBool(call.Type) || call.ID == NoValue {
			return false
		}
		callBlocks[call.Block] = true
	}
	for _, call := range plan.Calls {
		value := function.Value(call.ID)
		if value == nil || len(value.Users) == 0 {
			return false
		}
		falseSuccessors := make([]*Block, 0, 1)
		for _, user := range value.Users {
			if user == nil {
				return false
			}
			switch user.Operation {
			case OpIf:
				if len(user.Args) == 1 && user.Args[0] == call.ID && len(user.Targets) == 2 {
					falseSuccessors = append(falseSuccessors, user.Targets[1])
				} else {
					return false
				}
			case OpUnOp:
				if user.Token != token.NOT || len(user.Args) != 1 || user.Args[0] != call.ID || user.ID == NoValue {
					return false
				}
				negated := function.Value(user.ID)
				if negated == nil || len(negated.Users) == 0 {
					return false
				}
				for _, condition := range negated.Users {
					if condition == nil || condition.Operation != OpIf || len(condition.Args) != 1 ||
						condition.Args[0] != user.ID || len(condition.Targets) != 2 {
						return false
					}
					falseSuccessors = append(falseSuccessors, condition.Targets[0])
				}
			default:
				return false
			}
		}
		if len(falseSuccessors) != 1 || !allPathsReturnBeforeCallback(falseSuccessors[0], callBlocks, make(map[*Block]bool), make(map[*Block]bool)) {
			return false
		}
	}
	return true
}

func allPathsReturnBeforeCallback(block *Block, callbackBlocks, visiting, complete map[*Block]bool) bool {
	if block == nil || callbackBlocks[block] || visiting[block] {
		return false
	}
	if complete[block] {
		return true
	}
	visiting[block] = true
	defer delete(visiting, block)
	if len(block.Instructions) == 0 {
		return false
	}
	if block.Instructions[len(block.Instructions)-1].Operation == OpReturn {
		complete[block] = true
		return true
	}
	if len(block.Successors) == 0 {
		return false
	}
	for _, successor := range block.Successors {
		if !allPathsReturnBeforeCallback(successor, callbackBlocks, visiting, complete) {
			return false
		}
	}
	complete[block] = true
	return true
}

// ReplaceValueUses rewrites every use of oldID in fn to newID.
func ReplaceValueUses(fn *Func, oldID, newID ValueID) {
	if fn == nil || oldID == NoValue || newID == NoValue || oldID == newID {
		return
	}
	for _, block := range fn.Blocks {
		for _, inst := range block.Instructions {
			for i, arg := range inst.Args {
				if arg == oldID {
					inst.Args[i] = newID
				}
			}
			for i := range inst.PhiEdges {
				if inst.PhiEdges[i].Value == oldID {
					inst.PhiEdges[i].Value = newID
				}
			}
			if inst.Call != nil {
				if inst.Call.Value == oldID {
					inst.Call.Value = newID
				}
				for i, arg := range inst.Call.Args {
					if arg == oldID {
						inst.Call.Args[i] = newID
					}
				}
			}
			if inst.Select != nil {
				for i := range inst.Select.States {
					if inst.Select.States[i].Chan == oldID {
						inst.Select.States[i].Chan = newID
					}
					if inst.Select.States[i].Send == oldID {
						inst.Select.States[i].Send = newID
					}
				}
			}
		}
	}
}

// RebuildValueUsers recomputes every Value.Users slice in fn from its instructions.
func RebuildValueUsers(fn *Func) {
	if fn == nil {
		return
	}
	for _, v := range fn.Values {
		if v != nil {
			v.Users = v.Users[:0]
		}
	}
	addUser := func(id ValueID, inst *Inst) {
		if id == NoValue {
			return
		}
		v := fn.Value(id)
		if v == nil {
			return
		}
		for _, existing := range v.Users {
			if existing == inst {
				return
			}
		}
		v.Users = append(v.Users, inst)
	}
	for _, block := range fn.Blocks {
		for _, inst := range block.Instructions {
			for _, arg := range inst.Args {
				addUser(arg, inst)
			}
			for _, edge := range inst.PhiEdges {
				addUser(edge.Value, inst)
			}
			if inst.Call != nil {
				addUser(inst.Call.Value, inst)
				for _, arg := range inst.Call.Args {
					addUser(arg, inst)
				}
			}
			if inst.Select != nil {
				for _, state := range inst.Select.States {
					addUser(state.Chan, inst)
					addUser(state.Send, inst)
				}
			}
		}
	}
}

// RemoveCallEdgesForSites deletes call edges whose CallSite is in sites from fn and module.
func RemoveCallEdgesForSites(module *Module, fn *Func, sites map[*Inst]bool) {
	if module == nil || fn == nil || len(sites) == 0 {
		return
	}
	removedEdges := make(map[*CallEdge]bool)
	keptFn := fn.Calls[:0]
	for _, edge := range fn.Calls {
		if edge != nil && sites[edge.CallSite] {
			removedEdges[edge] = true
			continue
		}
		keptFn = append(keptFn, edge)
	}
	fn.Calls = keptFn
	if len(removedEdges) > 0 {
		keptMod := module.CallEdges[:0]
		for _, edge := range module.CallEdges {
			if removedEdges[edge] {
				continue
			}
			keptMod = append(keptMod, edge)
		}
		module.CallEdges = keptMod
	}
}

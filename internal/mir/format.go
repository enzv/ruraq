// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"fmt"
	"strings"
)

// String returns the canonical mnemonic for op.
func (op Op) String() string {
	switch op {
	case OpUnknown:
		return "unknown"
	case OpAlloc:
		return "alloc"
	case OpPhi:
		return "phi"
	case OpCall:
		return "call"
	case OpGo:
		return "go"
	case OpDefer:
		return "defer"
	case OpRunDefers:
		return "rundefers"
	case OpStore:
		return "store"
	case OpUnOp:
		return "unop"
	case OpBinOp:
		return "binop"
	case OpConvert:
		return "convert"
	case OpChangeType:
		return "changetype"
	case OpField:
		return "field"
	case OpFieldAddr:
		return "fieldaddr"
	case OpIndex:
		return "index"
	case OpIndexAddr:
		return "indexaddr"
	case OpSlice:
		return "slice"
	case OpMakeSlice:
		return "makeslice"
	case OpMakeMap:
		return "makemap"
	case OpMakeChan:
		return "makechan"
	case OpMakeClosure:
		return "makeclosure"
	case OpSend:
		return "send"
	case OpSelect:
		return "select"
	case OpLookup:
		return "lookup"
	case OpMapUpdate:
		return "mapupdate"
	case OpRange:
		return "range"
	case OpNext:
		return "next"
	case OpIf:
		return "if"
	case OpJump:
		return "jump"
	case OpReturn:
		return "return"
	case OpPanic:
		return "panic"
	case OpExtract:
		return "extract"
	case OpChangeInterface:
		return "changeinterface"
	case OpMakeInterface:
		return "makeinterface"
	case OpTypeAssert:
		return "typeassert"
	case OpTypeSwitch:
		return "typeswitch"
	case OpMultiConvert:
		return "multiconvert"
	case OpSliceToArrayPointer:
		return "slicetoarrayptr"
	default:
		return fmt.Sprintf("op(%d)", op)
	}
}

// FormatModule returns a deterministic human-readable representation of m.
func FormatModule(m *Module) string {
	if m == nil {
		return "<nil module>"
	}
	var b strings.Builder
	for i, fn := range m.Functions {
		if i > 0 {
			b.WriteByte('\n')
		}
		b.WriteString(FormatFunc(fn))
	}
	return b.String()
}

// String formats m using FormatModule.
func (m *Module) String() string { return FormatModule(m) }

// FormatFunc returns a deterministic human-readable representation of fn.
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
			fmt.Fprintf(&b, "%s %v", v.String(), v.Type)
		} else {
			fmt.Fprintf(&b, "v%d", pid)
		}
	}
	b.WriteString(") {\n")
	for _, blk := range fn.Blocks {
		if blk == nil {
			continue
		}
		fmt.Fprintf(&b, "b%d:\n", blk.Index)
		for _, inst := range blk.Instructions {
			if inst == nil {
				continue
			}
			b.WriteString("  ")
			b.WriteString(formatInst(fn, inst))
			b.WriteByte('\n')
		}
	}
	b.WriteString("}\n")
	return b.String()
}

// String formats fn using FormatFunc.
func (fn *Func) String() string { return FormatFunc(fn) }

// String formats blk as its block label.
func (blk *Block) String() string {
	if blk == nil {
		return "<nil block>"
	}
	return fmt.Sprintf("b%d", blk.Index)
}

// String formats inst deterministically for diagnostics and MIR dumps.
func (inst *Inst) String() string {
	if inst == nil {
		return "<nil inst>"
	}
	var fn *Func
	if inst.Block != nil {
		fn = inst.Block.Function
	}
	return formatInst(fn, inst)
}

func formatInst(fn *Func, inst *Inst) string {
	var b strings.Builder
	if inst.ID != NoValue {
		if fn != nil {
			if v := fn.Value(inst.ID); v != nil {
				b.WriteString(v.String())
			} else {
				fmt.Fprintf(&b, "v%d", inst.ID)
			}
		} else {
			fmt.Fprintf(&b, "v%d", inst.ID)
		}
		b.WriteString(" = ")
	}
	b.WriteString(inst.Operation.String())
	if inst.Token != 0 {
		fmt.Fprintf(&b, " %s", inst.Token.String())
	}
	if inst.Operation == OpPhi && len(inst.PhiEdges) > 0 {
		b.WriteByte(' ')
		for i, edge := range inst.PhiEdges {
			if i > 0 {
				b.WriteString(", ")
			}
			pred := "<nil>"
			if edge.Pred != nil {
				pred = fmt.Sprintf("b%d", edge.Pred.Index)
			}
			fmt.Fprintf(&b, "[%s: %s]", pred, formatValueRef(fn, edge.Value))
		}
	} else if len(inst.Args) > 0 {
		b.WriteByte(' ')
		for i, arg := range inst.Args {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(formatValueRef(fn, arg))
		}
	}
	if len(inst.Targets) > 0 {
		b.WriteString(" -> ")
		for i, tgt := range inst.Targets {
			if i > 0 {
				b.WriteString(", ")
			}
			if tgt != nil {
				fmt.Fprintf(&b, "b%d", tgt.Index)
			} else {
				b.WriteString("<nil>")
			}
		}
	}
	return b.String()
}

func formatValueRef(fn *Func, id ValueID) string {
	if id == NoValue {
		return "_"
	}
	if fn != nil {
		if v := fn.Value(id); v != nil {
			return v.String()
		}
	}
	return fmt.Sprintf("v%d", id)
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package check implements static resource budget validation and
// interprocedural effect summaries over middle-end IR descriptors.
package check

import "ruraq.dev/internal/diag"

const (
	// MaxCallDepth is the maximum subprogram call depth accepted by the compiler.
	MaxCallDepth = 8
	// MaxFunctions is the maximum number of functions in one compiled call graph.
	MaxFunctions = 256
)

// ReentrancyClass classifies whether a compiled program's scratch storage is
// isolated per invocation or shared across concurrent invocations.
type ReentrancyClass uint8

const (
	ReentrancyPerInvocation ReentrancyClass = iota
	ReentrancySharedState
)

// FunctionBudget is the target-facing resource contract for one source
// function. Static reservations are known before lowering; measured fields are
// filled from emitted code and checked against the same limits.
type FunctionBudget struct {
	StackLimit               int
	InstructionLimit         int
	CallDepthLimit           int
	CallDepth                int
	ReservedGeneralRegisters int
	CommittedStackBytes      int
	RepeatedDeferBytes       int
	MeasuredStackBytes       int
	MeasuredInstructionCount int
	Measured                 bool
}

// Validate checks that the function's static reservations, call depth, and
// measured codegen usage satisfy its planned resource limits.
func (b FunctionBudget) Validate(name string) error {
	if name == "" {
		name = "<anonymous>"
	}
	if b.StackLimit < 0 {
		return diag.Errorf("ruraq: %s has negative stack limit %d", name, b.StackLimit)
	}
	if b.InstructionLimit < 0 {
		return diag.Errorf("ruraq: %s has negative instruction limit %d", name, b.InstructionLimit)
	}
	if b.CallDepthLimit < 0 {
		return diag.Errorf("ruraq: %s has negative call depth limit %d", name, b.CallDepthLimit)
	}
	if b.CallDepth < 0 {
		return diag.Errorf("ruraq: %s has negative call depth %d", name, b.CallDepth)
	}
	if b.CommittedStackBytes < 0 {
		return diag.Errorf("ruraq: %s has negative committed stack use %d", name, b.CommittedStackBytes)
	}
	if b.MeasuredStackBytes < 0 {
		return diag.Errorf("ruraq: %s has negative measured stack use %d", name, b.MeasuredStackBytes)
	}
	if b.MeasuredInstructionCount < 0 {
		return diag.Errorf("ruraq: %s has negative measured instruction count %d", name, b.MeasuredInstructionCount)
	}

	callDepthLimit := b.CallDepthLimit
	if callDepthLimit == 0 {
		callDepthLimit = MaxCallDepth
	}
	if b.CallDepth > callDepthLimit {
		return diag.Errorf("ruraq: %s call depth %d exceeds planned limit %d", name, b.CallDepth, callDepthLimit)
	}

	if b.StackLimit > 0 {
		if b.CommittedStackBytes > b.StackLimit {
			return diag.Errorf("ruraq: %s committed stack use %d exceeds planned limit %d", name, b.CommittedStackBytes, b.StackLimit)
		}
		if b.MeasuredStackBytes > b.StackLimit {
			return diag.Errorf("ruraq: %s measured stack use %d exceeds planned limit %d", name, b.MeasuredStackBytes, b.StackLimit)
		}
	}
	if b.Measured && b.MeasuredStackBytes < b.CommittedStackBytes {
		return diag.Errorf("ruraq: %s measured stack use %d is below committed reservation %d", name, b.MeasuredStackBytes, b.CommittedStackBytes)
	}

	if b.InstructionLimit > 0 && b.MeasuredInstructionCount > b.InstructionLimit {
		return diag.Errorf("ruraq: %s measured instruction use %d exceeds planned limit %d", name, b.MeasuredInstructionCount, b.InstructionLimit)
	}

	return nil
}

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"go/types"
	"strings"
)

// ErrorOutcome is a bitset of possible internal error representations produced
// by an operation or reaching a Go error value.
type ErrorOutcome uint8

const (
	// ErrorOutcomeNil represents a nil error interface (internal value 0).
	ErrorOutcomeNil ErrorOutcome = 1 << iota
	// ErrorOutcomeBoundedErrno represents a tagged Linux errno in [1, 4095].
	ErrorOutcomeBoundedErrno
	// ErrorOutcomeBoxedZero represents a boxed syscall.Errno(0).
	ErrorOutcomeBoxedZero
	// ErrorOutcomeSentinel represents an internal non-errno sentinel error.
	ErrorOutcomeSentinel
	// ErrorOutcomeUnknown represents an unproven or unsupported error value.
	ErrorOutcomeUnknown

	// ErrorOutcomeEntryPermitted is the set of error outcomes representable in
	// an errno-returning BPF hook ABI.
	ErrorOutcomeEntryPermitted = ErrorOutcomeNil | ErrorOutcomeBoundedErrno | ErrorOutcomeBoxedZero
)

// MaxLinuxErrno is the maximum Linux errno magnitude representable in kernel
// negative-errno return conventions (MAX_ERRNO).
const MaxLinuxErrno = 4095

// ErrorResultContract declares the possible error representations of one
// specific zero-based Go result of a resolved external operation.
type ErrorResultContract struct {
	ResultCount int
	ResultIndex int
	Outcomes    ErrorOutcome
	Producer    string
	Sentinel    string
}

// ResolveErrorResultContract returns the audited error-result contract for an
// external function when its lowered implementation constructs a known set of
// internal error representations. A missing contract means unknown.
func ResolveErrorResultContract(fn *ExternalFunc, pkgPath string) (ErrorResultContract, bool) {
	if fn == nil || fn.Signature == nil {
		return ErrorResultContract{}, false
	}
	sig := fn.Signature
	results := sig.Results()
	if results == nil || results.Len() == 0 {
		return ErrorResultContract{}, false
	}
	name := baseSymbolName(fn.Name)
	pkg := fn.PkgPath
	if pkg == "" && fn.Origin != nil {
		pkg = fn.Origin.PkgPath
		if name == "" {
			name = baseSymbolName(fn.Origin.Name)
		}
	}
	recv := sig.Recv()

	// net package operations.
	if pkg == "net" {
		if recv == nil {
			if name == "DialUDP" && sig.Params().Len() == 3 && results.Len() == 2 &&
				isStringBasic(sig.Params().At(0).Type()) &&
				isNamedPtr(results.At(0).Type(), "net", "UDPConn") &&
				isUniverseError(results.At(1).Type()) {
				return ErrorResultContract{
					ResultCount: 2,
					ResultIndex: 1,
					Outcomes:    ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
					Producer:    "net.DialUDP",
				}, true
			}
			return ErrorResultContract{}, false
		}
		if isNamedPtr(recv.Type(), "net", "UDPConn") || isNamedPtr(recv.Type(), "net", "conn") {
			switch name {
			case "Write":
				if sig.Params().Len() == 1 && results.Len() == 2 && isUniverseError(results.At(1).Type()) {
					return ErrorResultContract{
						ResultCount: 2,
						ResultIndex: 1,
						Outcomes:    ErrorOutcomeNil | ErrorOutcomeBoundedErrno | ErrorOutcomeSentinel,
						Producer:    "UDPConn.Write",
						Sentinel:    "io.ErrShortWrite",
					}, true
				}
			case "WriteToUDPAddrPort":
				if sig.Params().Len() == 2 && results.Len() == 2 && isUniverseError(results.At(1).Type()) {
					return ErrorResultContract{
						ResultCount: 2,
						ResultIndex: 1,
						Outcomes:    ErrorOutcomeNil | ErrorOutcomeBoundedErrno | ErrorOutcomeSentinel,
						Producer:    "UDPConn.WriteToUDPAddrPort",
						Sentinel:    "io.ErrShortWrite",
					}, true
				}
			}
		}
		return ErrorResultContract{}, false
	}

	if pkgPath == "" || pkg != pkgPath {
		return ErrorResultContract{}, false
	}

	// ruraq package-level functions.
	if recv == nil {
		switch name {
		case "ProbeReadUser":
			if sig.Params().Len() == 1 && results.Len() == 2 &&
				isUintptrBasic(sig.Params().At(0).Type()) &&
				isUniverseError(results.At(1).Type()) {
				return ErrorResultContract{
					ResultCount: 2,
					ResultIndex: 1,
					Outcomes:    ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
					Producer:    "ruraq.ProbeReadUser",
				}, true
			}
		case "ProbeReadKernel":
			if sig.Params().Len() == 1 && results.Len() == 2 &&
				isUintptrBasic(sig.Params().At(0).Type()) &&
				isUniverseError(results.At(1).Type()) {
				return ErrorResultContract{
					ResultCount: 2,
					ResultIndex: 1,
					Outcomes:    ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
					Producer:    "ruraq.ProbeReadKernel",
				}, true
			}
		}
		return ErrorResultContract{}, false
	}

	// ruraq receiver methods.
	recvName, ok := namedTypeInPkg(recv.Type(), pkgPath)
	if !ok {
		return ErrorResultContract{}, false
	}
	switch recvName {
	case "Task":
		switch name {
		case "Comm":
			if sig.Params().Len() == 0 && results.Len() == 2 && isUniverseError(results.At(1).Type()) {
				return ErrorResultContract{
					ResultCount: 2,
					ResultIndex: 1,
					Outcomes:    ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
					Producer:    "Task.Comm",
				}, true
			}
		case "ReadUser":
			if sig.Params().Len() == 2 && results.Len() == 1 && isUniverseError(results.At(0).Type()) {
				return ErrorResultContract{
					ResultCount: 1,
					ResultIndex: 0,
					Outcomes:    ErrorOutcomeNil | ErrorOutcomeSentinel,
					Producer:    "Task.ReadUser",
					Sentinel:    "unavailable",
				}, true
			}
		case "Signal", "SignalGroup", "Schedule":
			if sig.Params().Len() == 1 && results.Len() == 1 && isUniverseError(results.At(0).Type()) {
				return ErrorResultContract{
					ResultCount: 1,
					ResultIndex: 0,
					Outcomes:    ErrorOutcomeNil | ErrorOutcomeSentinel,
					Producer:    "Task." + name,
					Sentinel:    "unavailable",
				}, true
			}
		}
	case "XDP":
		switch name {
		case "AdjustHead", "AdjustTail":
			if sig.Params().Len() == 1 && results.Len() == 1 && isUniverseError(results.At(0).Type()) {
				return ErrorResultContract{
					ResultCount: 1,
					ResultIndex: 0,
					Outcomes:    ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
					Producer:    "XDP." + name,
				}, true
			}
		}
	case "SockOps", "socketOptions":
		switch name {
		case "SockOpt", "SetSockOpt":
			if sig.Params().Len() == 3 && results.Len() == 1 && isUniverseError(results.At(0).Type()) {
				return ErrorResultContract{
					ResultCount: 1,
					ResultIndex: 0,
					Outcomes:    ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
					Producer:    "SockOps." + name,
				}, true
			}
		}
	case "BinaryParameters", "Netfilter":
		if name == "ReadAt" && sig.Params().Len() == 2 && results.Len() == 2 && isUniverseError(results.At(1).Type()) {
			return ErrorResultContract{
				ResultCount: 2,
				ResultIndex: 1,
				Outcomes:    ErrorOutcomeNil | ErrorOutcomeBoundedErrno | ErrorOutcomeSentinel,
				Producer:    recvName + ".ReadAt",
				Sentinel:    "io.EOF",
			}, true
		}
	}
	return ErrorResultContract{}, false
}

func baseSymbolName(name string) string {
	if idx := strings.IndexByte(name, '['); idx >= 0 {
		return name[:idx]
	}
	return name
}

func isUniverseError(typ types.Type) bool {
	if typ == nil {
		return false
	}
	errObj := types.Universe.Lookup("error")
	return errObj != nil && types.Identical(types.Unalias(typ), errObj.Type())
}

func isStringBasic(typ types.Type) bool {
	if typ == nil {
		return false
	}
	b, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && b.Kind() == types.String
}

func isUintptrBasic(typ types.Type) bool {
	if typ == nil {
		return false
	}
	b, ok := types.Unalias(typ).Underlying().(*types.Basic)
	return ok && b.Kind() == types.Uintptr
}

func isNamedPtr(typ types.Type, pkgPath, name string) bool {
	if typ == nil {
		return false
	}
	ptr, ok := types.Unalias(typ).(*types.Pointer)
	if !ok {
		return false
	}
	got, ok := namedTypeInPkg(ptr.Elem(), pkgPath)
	return ok && got == name
}

func namedTypeInPkg(typ types.Type, pkgPath string) (string, bool) {
	if typ == nil {
		return "", false
	}
	t := types.Unalias(typ)
	if ptr, ok := t.(*types.Pointer); ok {
		t = types.Unalias(ptr.Elem())
	}
	named, ok := t.(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != pkgPath {
		return "", false
	}
	return named.Obj().Name(), true
}

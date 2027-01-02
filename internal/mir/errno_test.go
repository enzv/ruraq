// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package mir

import (
	"go/token"
	"go/types"
	"testing"
)

func TestResolveErrorResultContract(t *testing.T) {
	const pkgPath = "ruraq.dev"
	errType := types.Universe.Lookup("error").Type()
	netPkg := types.NewPackage("net", "net")
	ruraqPkg := types.NewPackage(pkgPath, "ruraq")

	mkNamed := func(pkg *types.Package, name string) *types.Named {
		obj := types.NewTypeName(token.NoPos, pkg, name, nil)
		return types.NewNamed(obj, types.NewStruct(nil, nil), nil)
	}
	udpConn := types.NewPointer(mkNamed(netPkg, "UDPConn"))
	udpAddr := types.NewPointer(mkNamed(netPkg, "UDPAddr"))
	taskPtr := types.NewPointer(mkNamed(ruraqPkg, "Task"))
	xdpPtr := types.NewPointer(mkNamed(ruraqPkg, "XDP"))
	sockOpsPtr := types.NewPointer(mkNamed(ruraqPkg, "SockOps"))
	binParamsPtr := types.NewPointer(mkNamed(ruraqPkg, "BinaryParameters"))

	param := func(typ types.Type) *types.Var { return types.NewVar(token.NoPos, nil, "", typ) }
	tuple := func(ts ...types.Type) *types.Tuple {
		vars := make([]*types.Var, len(ts))
		for i, typ := range ts {
			vars[i] = param(typ)
		}
		return types.NewTuple(vars...)
	}

	cases := []struct {
		name     string
		ext      *ExternalFunc
		wantOK   bool
		wantIdx  int
		wantCnt  int
		wantOut  ErrorOutcome
		wantSent string
	}{
		{
			name: "DialUDP",
			ext: &ExternalFunc{
				PkgPath: "net", Name: "DialUDP",
				Signature: types.NewSignatureType(nil, nil, nil,
					tuple(types.Typ[types.String], udpAddr, udpAddr),
					tuple(udpConn, errType), false),
			},
			wantOK: true, wantCnt: 2, wantIdx: 1, wantOut: ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
		},
		{
			name: "DialUDPWrongResultLayoutRejected",
			ext: &ExternalFunc{
				PkgPath: "net", Name: "DialUDP",
				Signature: types.NewSignatureType(nil, nil, nil,
					tuple(types.Typ[types.String], udpAddr, udpAddr),
					tuple(errType, udpConn), false),
			},
			wantOK: false,
		},
		{
			name: "ProbeReadUserInstantiated",
			ext: &ExternalFunc{
				PkgPath: pkgPath, Name: "ProbeReadUser[uint64]",
				Signature: types.NewSignatureType(nil, nil, nil,
					tuple(types.Typ[types.Uintptr]),
					tuple(types.Typ[types.Uint64], errType), false),
			},
			wantOK: true, wantCnt: 2, wantIdx: 1, wantOut: ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
		},
		{
			name: "ProbeReadKernelInstantiated",
			ext: &ExternalFunc{
				PkgPath: pkgPath, Name: "ProbeReadKernel[uint32]",
				Signature: types.NewSignatureType(nil, nil, nil,
					tuple(types.Typ[types.Uintptr]),
					tuple(types.Typ[types.Uint32], errType), false),
			},
			wantOK: true, wantCnt: 2, wantIdx: 1, wantOut: ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
		},
		{
			name: "TaskComm",
			ext: &ExternalFunc{
				PkgPath: pkgPath, Name: "Comm",
				Signature: types.NewSignatureType(param(taskPtr), nil, nil,
					nil, tuple(types.NewArray(types.Typ[types.Byte], 16), errType), false),
			},
			wantOK: true, wantCnt: 2, wantIdx: 1, wantOut: ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
		},
		{
			name: "XDPAdjustHeadScalarResult0",
			ext: &ExternalFunc{
				PkgPath: pkgPath, Name: "AdjustHead",
				Signature: types.NewSignatureType(param(xdpPtr), nil, nil,
					tuple(types.Typ[types.Int32]), tuple(errType), false),
			},
			wantOK: true, wantCnt: 1, wantIdx: 0, wantOut: ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
		},
		{
			name: "SockOpsSetSockOptScalarResult0",
			ext: &ExternalFunc{
				PkgPath: pkgPath, Name: "SetSockOpt",
				Signature: types.NewSignatureType(param(sockOpsPtr), nil, nil,
					tuple(types.Typ[types.Int32], types.Typ[types.Int32], types.NewSlice(types.Typ[types.Byte])),
					tuple(errType), false),
			},
			wantOK: true, wantCnt: 1, wantIdx: 0, wantOut: ErrorOutcomeNil | ErrorOutcomeBoundedErrno,
		},
		{
			name: "UDPConnWriteHasShortWriteSentinel",
			ext: &ExternalFunc{
				PkgPath: "net", Name: "Write",
				Signature: types.NewSignatureType(param(udpConn), nil, nil,
					tuple(types.NewSlice(types.Typ[types.Byte])),
					tuple(types.Typ[types.Int], errType), false),
			},
			wantOK: true, wantCnt: 2, wantIdx: 1,
			wantOut: ErrorOutcomeNil | ErrorOutcomeBoundedErrno | ErrorOutcomeSentinel, wantSent: "io.ErrShortWrite",
		},
		{
			name: "PromotedNetConnWriteHasShortWriteSentinel",
			ext: &ExternalFunc{
				PkgPath: "net", Name: "Write",
				Signature: types.NewSignatureType(param(types.NewPointer(types.NewNamed(
					types.NewTypeName(token.NoPos, netPkg, "conn", nil), types.NewStruct(nil, nil), nil,
				))), nil, nil,
					tuple(types.NewSlice(types.Typ[types.Byte])),
					tuple(types.Typ[types.Int], errType), false),
			},
			wantOK: true, wantCnt: 2, wantIdx: 1,
			wantOut: ErrorOutcomeNil | ErrorOutcomeBoundedErrno | ErrorOutcomeSentinel, wantSent: "io.ErrShortWrite",
		},
		{
			name: "BinaryParametersReadAtHasEOFSentinel",
			ext: &ExternalFunc{
				PkgPath: pkgPath, Name: "ReadAt",
				Signature: types.NewSignatureType(param(binParamsPtr), nil, nil,
					tuple(types.NewSlice(types.Typ[types.Byte]), types.Typ[types.Int64]),
					tuple(types.Typ[types.Int], errType), false),
			},
			wantOK: true, wantCnt: 2, wantIdx: 1,
			wantOut: ErrorOutcomeNil | ErrorOutcomeBoundedErrno | ErrorOutcomeSentinel, wantSent: "io.EOF",
		},
		{
			name: "TaskReadUserHasUnavailableSentinel",
			ext: &ExternalFunc{
				PkgPath: pkgPath, Name: "ReadUser",
				Signature: types.NewSignatureType(param(taskPtr), nil, nil,
					tuple(types.NewSlice(types.Typ[types.Byte]), types.Typ[types.Uintptr]),
					tuple(errType), false),
			},
			wantOK: true, wantCnt: 1, wantIdx: 0,
			wantOut: ErrorOutcomeNil | ErrorOutcomeSentinel, wantSent: "unavailable",
		},
		{
			name: "UnknownFunctionHasNoContract",
			ext: &ExternalFunc{
				PkgPath: "os", Name: "Open",
				Signature: types.NewSignatureType(nil, nil, nil,
					tuple(types.Typ[types.String]), tuple(types.Typ[types.Int], errType), false),
			},
			wantOK: false,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := ResolveErrorResultContract(tc.ext, pkgPath)
			if ok != tc.wantOK {
				t.Fatalf("ResolveErrorResultContract() ok=%v, want %v (got=%+v)", ok, tc.wantOK, got)
			}
			if !ok {
				return
			}
			if got.ResultCount != tc.wantCnt || got.ResultIndex != tc.wantIdx || got.Outcomes != tc.wantOut || got.Sentinel != tc.wantSent {
				t.Fatalf("got %+v, want cnt=%d idx=%d out=%#x sent=%q", got, tc.wantCnt, tc.wantIdx, tc.wantOut, tc.wantSent)
			}
		})
	}
}

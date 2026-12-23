// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build .
//go:generate go tool ruraq build -kernel-btf extend.bpf.o ./plugin

import (
	"syscall"

	"ruraq.dev"
)

//ruraq:export policy_verdict
func PolicyVerdict(mode int32) int32 {
	if mode == 0 {
		return int32(ruraq.Drop)
	}
	return int32(ruraq.Pass)
}

// Classify delegates its verdict to the exported PolicyVerdict subfunction.
func Classify(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 1 {
		return ruraq.Drop
	}
	if PolicyVerdict(0) == int32(ruraq.Pass) {
		return ruraq.Pass
	}
	return ruraq.Drop
}

//ruraq:section fmod_ret/security_socket_create
func OverrideKernelReturn(family, sockType, protocol, kern int32) error {
	if kern == 0 && family == 42 && sockType == 0 && protocol == 0 {
		return syscall.EPERM
	}
	return nil
}

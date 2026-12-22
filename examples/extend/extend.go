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
		return int32(ruraq.XDPDrop)
	}
	return int32(ruraq.XDPPass)
}

// Classify delegates its verdict to the exported PolicyVerdict subfunction.
func Classify(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 1 {
		return ruraq.XDPDrop
	}
	return ruraq.XDPAction(PolicyVerdict(0))
}

//ruraq:section fmod_ret/security_socket_create
func OverrideKernelReturn(family, sockType, protocol, kern int32) error {
	if kern == 0 && family == 42 && sockType == 0 && protocol == 0 {
		return syscall.EPERM
	}
	return nil
}

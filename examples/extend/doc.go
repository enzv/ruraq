// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Building a modular XDP tail-call pipeline with live freplace hot-patching and fmod_ret chaos injection
//
// Replacing a running XDP pipeline normally requires detaching the hook and
// losing live state. Combining a [N]func(*ruraq.XDP) ruraq.Verdict tail-call
// program array (BPF_MAP_TYPE_PROG_ARRAY) with BPF extensions (freplace) lets
// an entry stage dispatch into an L4/L7 inspector whose exported subfunction
// can be hot-patched live with read-only //go:embed signatures, then reverted
// simply by closing the extension link. An fmod_ret program in the same
// package demonstrates targeted kernel error injection.
//
// # Tail-call pipeline and exported policy hook
//
// IngressEntry validates Ethernet and IPv4/IPv6 headers, tallies per-CPU
// protocol counters, and tail-calls stages[0] (InspectL4L7). InspectL4L7
// extracts TCP flags, destination port, and a 4-byte L7 signature before
// calling the //ruraq:export EvaluatePayload subfunction.
//
// snippet extend.go:stages
// snippet extend.go:IngressEntry
// snippet extend.go:InspectL4L7
// snippet extend.go:EvaluatePayload
//
// # Targeted socket fault injection with fmod_ret
//
// OverrideSocketCreate intercepts security_socket_create and injects the
// configured syscall.Errno for matching user-space PID and socket type when
// ChaosRule.Enabled is set.
//
// snippet extend.go:ChaosRule
// snippet extend.go:OverrideSocketCreate
//
// # Compiling an independent freplace hot-patch plugin
//
// The plugin subpackage embeds amplification signatures in .rodata with
// //go:embed and overrides EvaluatePayload via freplace/EvaluatePayload live
// without detaching XDP.
//
// snippet plugin/plugin.go:blockedSignatures
// snippet plugin/plugin.go:EvaluatePayloadHotPatch
//
// # Wiring stages and hot-patching at runtime
//
// User space registers InspectL4L7 into stages[0], attaches IngressEntry, and
// dynamically binds EvaluatePayloadHotPatch onto EvaluatePayload until
// SIGINT or SIGTERM.
//
// snippet main.go:run
package main

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Hot-patching live eBPF programs with freplace and fmod_ret
//
// Replacing a running eBPF program normally means detaching and
// reattaching the hook. BPF extensions (freplace) let you swap a single
// exported subfunction inside a live program without detaching it or
// recreating maps. When the extension link closes, execution reverts to
// the original body.
//
// # Exporting a replaceable subfunction
//
// The //ruraq:export directive marks PolicyVerdict with GlobalFunc
// linkage in the base ELF's BTF so an extension can bind to its exact
// signature.
//
// snippet extend.go:PolicyVerdict
//
// # Calling the exported symbol from the entry point
//
// Classify invokes PolicyVerdict like any normal Go function. By default
// the base implementation rejects packets whose mode argument is zero.
//
// snippet extend.go:Classify
//
// # Modifying kernel return values with fmod_ret
//
// A //ruraq:section fmod_ret/<fn> program intercepts an error-injectable
// kernel function and returns nil or a syscall.Errno to override its
// return value.
//
// snippet extend.go:OverrideKernelReturn
//
// # Compiling an independent freplace plugin
//
// The plugin subpackage lives in its own directory so it builds into a
// separate ELF referencing the base object's BTF. Its //ruraq:section
// directive targets policy_verdict directly.
//
// snippet plugin/plugin.go:AllowAll
//
// # Swapping behavior at runtime
//
// The loader loads both ELFs, attaches AllowAll onto Classify via
// link.AttachFreplace, and keeps the override active until SIGINT or
// SIGTERM.
//
// snippet main.go:run
package main

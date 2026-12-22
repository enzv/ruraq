// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package main implements the ruraq compiler command.
//
// Usage
//
//	go tool ruraq <command> [arguments]

// Usage: ruraq <command> [arguments]
//
// Commands:
//
//	build      compile Go packages into BPF objects
//	list       list BPF entries in Go packages
//	inspect    inspect programs, maps, and metadata in a BPF object
//	verify     verify a BPF entry against the running kernel or reference BTF
//
// Use "ruraq help <command>" for more information.
// BUILD
//
// Usage: ruraq build [flags] [packages]
//
// Build compiles Go packages into BPF ELF objects and generates package-native
// zbpf.go integration. BTF and supported CO-RE relocations are enabled by default.
//
// The output option selects an ELF file or output directory. Use -split to emit
// one object per selected entry, or -elf-only to omit generated Go bindings.
// Use -check to verify that generated artifacts match the files on disk. Use -v to
// print compiled entries and enable Info logs, or -debug to enable phase logs.
//
// Go build tags are passed with -tags. Use -entry to select an entry function,
// -license to set the BPF license, and -kernel-btf to provide reference BTF.
//
//	-check
//	  	verify generated artifacts match disk without writing
//	-debug string
//	  	enable Debug logs: all or load,mir,analyze,lower,regalloc,emit,verify (default: RURAQ_DEBUG)
//	-elf-only
//	  	emit raw ELF objects only without generating zbpf.go
//	-entry string
//	  	select an eBPF entry function
//	-kernel-btf string
//	  	override default kernel BTF (/sys/kernel/btf/vmlinux) with a file or directory
//	-license string
//	  	eBPF program license (default "GPL")
//	-log-format string
//	  	log format: text or json (default "text")
//	-o string
//	  	output ELF file or directory
//	-split
//	  	emit one ELF object per selected entry
//	-tags string
//	  	comma-separated Go build tags
//	-v	enable Info logs (build also prints compiled entries and outputs)
//
// LIST
//
// Usage: ruraq list [-json] [-tags list] [packages]
//
// List packages and their supported eBPF entry signatures. With -json, write one
// go list-style JSON object per package.
//
//	-debug string
//	  	enable Debug logs: all or load,mir,analyze,lower,regalloc,emit,verify (default: RURAQ_DEBUG)
//	-json
//	  	write one go list-style JSON object per package
//	-log-format string
//	  	log format: text or json (default "text")
//	-tags string
//	  	comma-separated Go build tags
//	-v	enable Info logs (build also prints compiled entries and outputs)
//
// INSPECT
//
// Usage: ruraq inspect [-json] object.o
//
// Inspect parses a BPF ELF object and reports its programs, maps, BTF digest,
// and static requirements. Use -json for machine-readable output.
//
//	-debug string
//	  	enable Debug logs: all or load,mir,analyze,lower,regalloc,emit,verify (default: RURAQ_DEBUG)
//	-json
//	  	write the static inspection result as JSON
//	-log-format string
//	  	log format: text or json (default "text")
//	-v	enable Info logs (build also prints compiled entries and outputs)
//
// VERIFY
//
// Usage: ruraq verify [-entry name] [-kernel-btf path] object.o
//
// Verify checks one BPF ELF entry against the running kernel (using
// cilium/ebpf/features and an isolated verifier load) or validates its BTF and
// kfunc requirements offline against a reference vmlinux.btf when -kernel-btf is
// set. Use -entry when the object contains more than one entry.
//
//	-debug string
//	  	enable Debug logs: all or load,mir,analyze,lower,regalloc,emit,verify (default: RURAQ_DEBUG)
//	-entry string
//	  	BPF entry to verify (optional when the object contains one entry)
//	-kernel-btf string
//	  	validate BTF and kfunc requirements offline against a BTF file or directory containing vmlinux.btf
//	-log-format string
//	  	log format: text or json (default "text")
//	-v	enable Info logs (build also prints compiled entries and outputs)
package main

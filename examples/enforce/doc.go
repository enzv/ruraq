// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Enforcing binary integrity and mmap policy with BPF LSM and SHA-256
//
// Combining a sleepable [ruraq.BinaryParameters] exec hook with an mmap LSM
// gate lets a single Go package inspect executable headers directly from the
// kernel, hash them with a compact FIPS 180-4 SHA-256 implementation inside
// the 512-byte eBPF stack budget, match ELF magic bytes, propagate per-task
// trust tiers through map[*ruraq.Task]V (BPF_MAP_TYPE_TASK_STORAGE), and
// stream structured audit alerts over a send-only channel (BPF_MAP_TYPE_RINGBUF).
//
// # Digest policy, task storage, and audit ring buffer
//
// digestPolicy maps 32-byte SHA-256 header digests to trust tiers, taskTrust
// binds the active tier to each kernel task_struct, and alerts streams
// AuditAlert records without blocking.
//
// snippet enforce.go:AuditAlert
// snippet enforce.go:digestPolicy
// snippet enforce.go:taskTrust
// snippet enforce.go:alerts
//
// # Verifying executable headers on exec
//
// VerifyBinary reads the first 64 bytes of the target binary via
// BinaryParameters.ReadAt, classifies ELF executables versus scripts using
// elfMagic, hashes the header with FIPS 180-4 SHA-256 (matching
// crypto/sha256.Sum256 in user space), denies blocked digests with
// syscall.EPERM, and records the trust tier on the current task.
//
// snippet enforce.go:VerifyBinary
//
// # Enforcing per-task mmap restrictions
//
// GuardMmap respects prior LSM verdicts, denies low/null mappings below
// 65536, enforces upper-address bounds for restricted tasks, and emits an
// AuditAlert on every rejection.
//
// snippet enforce.go:GuardMmap
//
// # Loading policy and streaming alerts from user space
//
// User space optionally hashes a target executable into DigestPolicy, attaches
// both LSM hooks, and prints AuditAlert records until shutdown.
//
// snippet main.go:run
package main

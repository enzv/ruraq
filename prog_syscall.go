// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

// Syscall identifies the opaque context parameter of a sleepable BPF
// syscall program. The compiler does not expose fields on this context; use it
// for programs that need a sleepable execution context and run through
// BPF_PROG_RUN.
type Syscall struct{ taskContext }

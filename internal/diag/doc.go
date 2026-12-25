// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package diag defines structured compiler diagnostics, rejection categories,
// source-position formatting, and phase-filtered logging for Ruraq.
//
// Compiler failures are represented as [*Error] values carrying a pipeline
// [Phase], a stable diagnostic code, an optional source position, a reachable
// call chain ([Call]), and a wrapped cause. [Specs] returns the canonical list
// of rejection categories reported by semantic validation and build tooling.
//
// [FormatBuild] and [ShortPath] render source-anchored diagnostics for CLI
// output without discarding underlying unwrap chains. [NewLogger] builds
// isolated log/slog loggers with optional phase filtering and JSON output.
//
// Package boundary: internal/diag has zero dependencies on any other
// ruraq.dev/internal package (enforced by depguard), allowing every compiler
// stage to emit uniform diagnostics without introducing import cycles.
package diag

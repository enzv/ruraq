//go:build mkdoc

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// mkalldocs regenerates doc.go from the CLI command and topic help entries.
package main

import (
	"bytes"
	"fmt"
	"go/format"
	"os"
)

func main() {
	if err := generateDoc(); err != nil {
		fmt.Fprintln(os.Stderr, "mkalldocs:", err)
		os.Exit(1)
	}
}

func generateDoc() error {
	var out bytes.Buffer
	if err := writeDocumentation(&out); err != nil {
		return fmt.Errorf("write documentation: %w", err)
	}
	formatted, err := format.Source(out.Bytes())
	if err != nil {
		return fmt.Errorf("format doc.go: %w", err)
	}
	existing, err := os.ReadFile("doc.go")
	if err == nil && bytes.Equal(existing, formatted) {
		return nil
	}
	if err := os.WriteFile("doc.go", formatted, 0o644); err != nil {
		return fmt.Errorf("write doc.go: %w", err)
	}
	return nil
}

//go:build ignore

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// mkalldocs regenerates doc.go from "ruraq help documentation".
package main

import (
	"bytes"
	"fmt"
	"go/format"
	"os"
	"os/exec"
)

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, "mkalldocs:", err)
		os.Exit(1)
	}
}

func run() error {
	cmd := exec.Command("go", "run", ".", "help", "documentation")
	var out, errBuf bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &errBuf
	if err := cmd.Run(); err != nil {
		return fmt.Errorf("run ruraq help documentation: %w\n%s", err, errBuf.String())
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

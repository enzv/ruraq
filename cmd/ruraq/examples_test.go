// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

func TestGenerateExamplesValidation(t *testing.T) {
	cmd := exec.Command("go", "run", "mkalldocs.go")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go run mkalldocs.go failed: %v\n%s", err, out)
	}

	examplesPath := filepath.Join("..", "..", "www", "data", "docs", "examples.json")
	raw, err := os.ReadFile(examplesPath)
	if err != nil {
		t.Fatalf("read %s: %v", examplesPath, err)
	}
	var examples map[string]struct {
		Slug              string `json:"slug"`
		Title             string `json:"title"`
		TotalInstructions int    `json:"totalInstructions"`
		Blocks            []any  `json:"blocks"`
		Files             []any  `json:"files"`
	}
	if err := json.Unmarshal(raw, &examples); err != nil {
		t.Fatalf("unmarshal %s: %v", examplesPath, err)
	}
	for _, want := range []string{
		"balance", "redirect", "enforce", "trace", "profile",
		"measure", "isolate", "steer",
		"offload", "share", "schedule",
		"rewrite", "dissect", "audit",
		"extend", "forward",
	} {
		ex, ok := examples[want]
		if !ok {
			t.Errorf("examples.json missing %q", want)
			continue
		}
		if ex.Title == "" || ex.TotalInstructions == 0 || len(ex.Blocks) == 0 || len(ex.Files) < 2 {
			t.Errorf("example %q incomplete: %+v", want, ex)
		}
	}
}

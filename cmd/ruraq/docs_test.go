// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"go/doc/comment"
	"go/format"
	"os"
	"strings"
	"testing"
	"unicode"
)

func TestCmdDocsUpToDate(t *testing.T) {
	var buf bytes.Buffer
	if err := writeDocumentation(&buf); err != nil {
		t.Fatalf("writeDocumentation: %v", err)
	}
	want, err := format.Source(buf.Bytes())
	if err != nil {
		t.Fatalf("format.Source: %v", err)
	}
	got, err := os.ReadFile("doc.go")
	if err != nil {
		t.Fatalf("read doc.go: %v", err)
	}
	if !bytes.Equal(got, want) {
		t.Fatalf("cmd/ruraq/doc.go is out of date; run `go generate ./cmd/ruraq`")
	}
}

func TestHelpEntriesValid(t *testing.T) {
	seen := make(map[string]bool)
	for _, entry := range allHelpEntries() {
		if entry.Name == "" {
			t.Fatal("help entry has empty Name")
		}
		if seen[entry.Name] {
			t.Errorf("duplicate help entry name %q", entry.Name)
		}
		seen[entry.Name] = true

		if entry.Short == "" {
			t.Errorf("%s: Short is empty", entry.Name)
		}
		if strings.Contains(entry.Short, "\n") {
			t.Errorf("%s: Short must be a single line: %q", entry.Name, entry.Short)
		}
		if r := []rune(entry.Short)[0]; unicode.IsUpper(r) {
			t.Errorf("%s: Short must start with lowercase: %q", entry.Name, entry.Short)
		}
		if strings.HasSuffix(entry.Short, ".") {
			t.Errorf("%s: Short must not end with a period: %q", entry.Name, entry.Short)
		}
		if strings.Contains(entry.Long, "`") {
			t.Errorf("%s: Long must not contain raw backticks", entry.Name)
		}
		parsed := new(comment.Parser).Parse(entry.Long)
		if parsed == nil || len(parsed.Content) == 0 {
			t.Errorf("%s: Long parsed to empty comment doc", entry.Name)
		}
	}

	expectedTopics := []string{"directives", "maps", "environment", "restrictions", "stdlib", "btf"}
	for _, topic := range expectedTopics {
		var stdout, stderr bytes.Buffer
		if err := run([]string{"help", topic}, &stdout, &stderr); err != nil {
			t.Errorf("ruraq help %s failed: %v", topic, err)
			continue
		}
		if strings.TrimSpace(stdout.String()) == "" {
			t.Errorf("ruraq help %s produced empty output", topic)
		}
		if stderr.Len() != 0 {
			t.Errorf("ruraq help %s wrote to stderr: %q", topic, stderr.String())
		}
	}

	var stdout, stderr bytes.Buffer
	if err := run([]string{"help", "nonexistent-topic"}, &stdout, &stderr); err == nil {
		t.Fatal("ruraq help nonexistent-topic succeeded, want error")
	} else if !strings.Contains(err.Error(), "unknown help topic") {
		t.Errorf("ruraq help nonexistent-topic error = %q, want unknown help topic", err)
	}
}

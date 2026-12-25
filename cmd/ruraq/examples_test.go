// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"testing"
)

func TestExamplesStructureAndHygiene(t *testing.T) {
	examplesDir := filepath.Join("..", "..", "examples")
	pagesDir := filepath.Join("..", "..", "www", "content", "examples")
	verbPattern := regexp.MustCompile(`^[a-z]+$`)

	expected := []string{
		"audit", "balance", "dissect", "enforce", "extend",
		"forward", "isolate", "measure", "offload", "profile",
		"redirect", "rewrite", "schedule", "share", "steer", "trace",
	}

	entries, err := os.ReadDir(examplesDir)
	if err != nil {
		t.Fatalf("read %s: %v", examplesDir, err)
	}
	found := make(map[string]bool, len(entries))
	for _, entry := range entries {
		if !entry.IsDir() || strings.HasPrefix(entry.Name(), ".") {
			continue
		}
		found[entry.Name()] = true
	}

	for _, verb := range expected {
		if !found[verb] {
			t.Errorf("missing expected example directory examples/%s", verb)
		}
	}

	verbs := make([]string, 0, len(found))
	for verb := range found {
		verbs = append(verbs, verb)
	}
	sort.Strings(verbs)

	fset := token.NewFileSet()
	for _, verb := range verbs {
		if !verbPattern.MatchString(verb) {
			t.Errorf("examples/%s: directory name must match ^[a-z]+$", verb)
			continue
		}
		dir := filepath.Join(examplesDir, verb)

		docPath := filepath.Join(dir, "doc.go")
		docFile, err := parser.ParseFile(fset, docPath, nil, parser.ParseComments|parser.PackageClauseOnly)
		if err != nil {
			t.Errorf("examples/%s: parse doc.go: %v", verb, err)
		} else if docFile.Doc == nil || strings.TrimSpace(docFile.Doc.Text()) == "" {
			t.Errorf("examples/%s: doc.go has empty package doc comment", verb)
		}

		for _, req := range []string{verb + ".go", "main.go"} {
			if _, err := os.Stat(filepath.Join(dir, req)); err != nil {
				t.Errorf("examples/%s: missing required file %s: %v", verb, req, err)
			}
		}

		pagePath := filepath.Join(pagesDir, verb+".md")
		if _, err := os.Stat(pagePath); err != nil {
			t.Errorf("examples/%s: missing site page %s: %v", verb, pagePath, err)
		}

		goFiles, err := filepath.Glob(filepath.Join(dir, "*.go"))
		if err != nil {
			t.Errorf("examples/%s: glob Go files: %v", verb, err)
			continue
		}
		sort.Strings(goFiles)
		for _, path := range goFiles {
			base := filepath.Base(path)
			if base == "zbpf.go" {
				continue
			}
			f, err := parser.ParseFile(fset, path, nil, parser.ParseComments)
			if err != nil {
				t.Errorf("%s: parse failed: %v", path, err)
				continue
			}
			for _, imp := range f.Imports {
				importPath, err := strconv.Unquote(imp.Path.Value)
				if err != nil {
					continue
				}
				if importPath == "unsafe" || importPath == "C" {
					t.Errorf("%s: forbidden import %q", path, importPath)
					continue
				}
				firstSeg := importPath
				if slash := strings.IndexByte(firstSeg, '/'); slash >= 0 {
					firstSeg = firstSeg[:slash]
				}
				if strings.Contains(firstSeg, ".") {
					allowed := importPath == "ruraq.dev" ||
						strings.HasPrefix(importPath, "ruraq.dev/") ||
						importPath == "github.com/cilium/ebpf" ||
						strings.HasPrefix(importPath, "github.com/cilium/ebpf/") ||
						importPath == "golang.org/x/sys/unix"
					if !allowed {
						t.Errorf("%s: disallowed external import %q", path, importPath)
					}
				}
			}
			if !strings.HasSuffix(base, "_test.go") {
				ast.Inspect(f, func(n ast.Node) bool {
					call, ok := n.(*ast.CallExpr)
					if !ok {
						return true
					}
					if id, ok := call.Fun.(*ast.Ident); ok && id.Name == "panic" {
						t.Errorf("%s: panic() is forbidden in non-test example code", path)
						return false
					}
					return true
				})
			}
		}
	}
}

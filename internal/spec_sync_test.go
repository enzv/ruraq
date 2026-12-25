// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package internal

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"ruraq.dev/internal/diag"
)

func TestSpecCoversRejectionCategories(t *testing.T) {
	t.Parallel()

	specPath := filepath.Join("..", "www", "content", "ref", "spec.md")
	specBytes, err := os.ReadFile(specPath)
	if err != nil {
		t.Fatalf("read %s: %v", specPath, err)
	}
	specText := string(specBytes)

	specs := diag.Specs()
	if len(specs) == 0 {
		t.Fatal("diag.Specs() returned no rejection categories")
	}
	for _, spec := range specs {
		if !strings.Contains(specText, spec.Category) {
			t.Errorf("rejection category %q (code %q) missing from %s", spec.Category, spec.Code, specPath)
		}
	}
}

func TestSpecCoversDirectives(t *testing.T) {
	t.Parallel()

	directives := parseRecognizedDirectives(t, filepath.Join("loader", "directive.go"))
	if len(directives) == 0 {
		t.Fatal("extracted zero recognized //ruraq:* directives from internal/loader/directive.go")
	}

	targets := []string{
		filepath.Join("..", "www", "content", "ref", "spec.md"),
		filepath.Join("..", "cmd", "ruraq", "topics.go"),
	}
	for _, targetPath := range targets {
		data, err := os.ReadFile(targetPath)
		if err != nil {
			t.Fatalf("read %s: %v", targetPath, err)
		}
		text := string(data)
		for _, name := range directives {
			directive := "//ruraq:" + name
			if !strings.Contains(text, directive) {
				t.Errorf("directive %q missing from %s", directive, targetPath)
			}
		}
	}
}

func parseRecognizedDirectives(t *testing.T, directiveFile string) []string {
	t.Helper()

	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, directiveFile, nil, 0)
	if err != nil {
		t.Fatalf("parse %s: %v", directiveFile, err)
	}

	var parseFn *ast.FuncDecl
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if ok && fn.Recv == nil && fn.Name.Name == "ParseRawDirectives" {
			parseFn = fn
			break
		}
	}
	if parseFn == nil || parseFn.Body == nil {
		t.Fatalf("ParseRawDirectives not found in %s", directiveFile)
	}

	seen := make(map[string]struct{})
	ast.Inspect(parseFn.Body, func(node ast.Node) bool {
		bin, ok := node.(*ast.BinaryExpr)
		if !ok || bin.Op != token.EQL {
			return true
		}
		if name, ok := matchDirectiveNameComparison(bin.X, bin.Y); ok {
			seen[name] = struct{}{}
		} else if name, ok := matchDirectiveNameComparison(bin.Y, bin.X); ok {
			seen[name] = struct{}{}
		}
		return true
	})

	directives := make([]string, 0, len(seen))
	for name := range seen {
		directives = append(directives, name)
	}
	slices.Sort(directives)
	return directives
}

func matchDirectiveNameComparison(lhs, rhs ast.Expr) (string, bool) {
	sel, ok := lhs.(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Name" {
		return "", false
	}
	ident, ok := sel.X.(*ast.Ident)
	if !ok || ident.Name != "dir" {
		return "", false
	}
	lit, ok := rhs.(*ast.BasicLit)
	if !ok || lit.Kind != token.STRING {
		return "", false
	}
	val, err := strconv.Unquote(lit.Value)
	if err != nil || val == "" {
		return "", false
	}
	return val, true
}

func TestSpecCoversProgramTypes(t *testing.T) {
	t.Parallel()

	sourceFiles := []string{
		filepath.Join("..", "packet.go"),
		filepath.Join("..", "socket.go"),
		filepath.Join("..", "trace.go"),
	}

	var programTypes []string
	for _, srcPath := range sourceFiles {
		typesInFile := parseExportedStructTypes(t, srcPath)
		if len(typesInFile) == 0 {
			t.Fatalf("no exported struct types found in %s", srcPath)
		}
		programTypes = append(programTypes, typesInFile...)
	}

	targets := []string{
		filepath.Join("..", "doc.go"),
		filepath.Join("..", "www", "content", "ref", "spec.md"),
	}
	for _, targetPath := range targets {
		data, err := os.ReadFile(targetPath)
		if err != nil {
			t.Fatalf("read %s: %v", targetPath, err)
		}
		text := string(data)
		for _, typ := range programTypes {
			if !strings.Contains(text, typ) {
				t.Errorf("program context type %q missing from %s", typ, targetPath)
			}
		}
	}
}

func parseExportedStructTypes(t *testing.T, srcPath string) []string {
	t.Helper()

	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, srcPath, nil, 0)
	if err != nil {
		t.Fatalf("parse %s: %v", srcPath, err)
	}

	var names []string
	for _, decl := range file.Decls {
		gen, ok := decl.(*ast.GenDecl)
		if !ok || gen.Tok != token.TYPE {
			continue
		}
		for _, spec := range gen.Specs {
			ts, ok := spec.(*ast.TypeSpec)
			if !ok || !ast.IsExported(ts.Name.Name) {
				continue
			}
			if _, isStruct := ts.Type.(*ast.StructType); isStruct {
				names = append(names, ts.Name.Name)
			}
		}
	}
	return names
}

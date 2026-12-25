// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq_test

import (
	"fmt"
	"go/ast"
	"go/doc/comment"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	compiler "ruraq.dev/internal"
)

type mdGoBlock struct {
	sourcePath string
	startLine  int
	group      string
	file       string
	reject     string
	nocheck    bool
	code       string
}

func TestMarkdownDocsCompile(t *testing.T) {
	root, err := filepath.Abs(".")
	if err != nil {
		t.Fatalf("resolve repo root: %v", err)
	}
	contentDir := filepath.Join(root, "www", "content")
	blocks, err := extractMarkdownGoBlocks(contentDir)
	if err != nil {
		t.Fatalf("extract markdown Go blocks: %v", err)
	}
	if len(blocks) == 0 {
		t.Fatalf("no Go code blocks found under %s", contentDir)
	}

	tmpRoot := t.TempDir()
	writeTempModule(t, tmpRoot, root)

	groups := make(map[string][]mdGoBlock)
	standaloneIdx := 0
	for _, blk := range blocks {
		if blk.nocheck {
			continue
		}
		if blk.group != "" {
			groups[blk.group] = append(groups[blk.group], blk)
			continue
		}

		rel, relErr := filepath.Rel(root, blk.sourcePath)
		if relErr != nil {
			rel = blk.sourcePath
		}
		trimmed := strings.TrimSpace(blk.code)
		if strings.HasPrefix(trimmed, "package ") {
			dir := filepath.Join(tmpRoot, fmt.Sprintf("block-%d", standaloneIdx))
			standaloneIdx++
			if err := os.MkdirAll(dir, 0o755); err != nil {
				t.Fatalf("mkdir %s: %v", dir, err)
			}
			if err := os.WriteFile(filepath.Join(dir, "doc.go"), []byte(blk.code), 0o600); err != nil {
				t.Fatalf("write block %s:%d: %v", rel, blk.startLine, err)
			}
			_, compileErr := compiler.CompilePackageELFs(dir, []string{"."}, "", &compiler.Options{
				License:    "GPL",
				EnableCORE: true,
			})
			if blk.reject != "" {
				if compileErr == nil {
					t.Errorf("%s:%d: expected compile error containing %q, got nil", rel, blk.startLine, blk.reject)
				} else if !strings.Contains(compileErr.Error(), blk.reject) {
					t.Errorf("%s:%d: compile error %q does not contain %q", rel, blk.startLine, compileErr.Error(), blk.reject)
				}
				continue
			}
			if compileErr != nil {
				t.Errorf("%s:%d: compile failed: %v", rel, blk.startLine, compileErr)
			}
			continue
		}

		fset := token.NewFileSet()
		if _, parseErr := parser.ParseFile(fset, rel, "package snippet\n"+blk.code, 0); parseErr != nil {
			t.Errorf("%s:%d: invalid Go snippet: %v", rel, blk.startLine, parseErr)
		}
	}

	groupNames := make([]string, 0, len(groups))
	for name := range groups {
		groupNames = append(groupNames, name)
	}
	sort.Strings(groupNames)

	for _, name := range groupNames {
		groupBlocks := groups[name]
		groupDir := filepath.Join(tmpRoot, "group-"+name)
		if err := os.MkdirAll(groupDir, 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", groupDir, err)
		}
		var locations []string
		seenFiles := make(map[string]bool, len(groupBlocks))
		overlay := make(map[string][]byte)
		for i, blk := range groupBlocks {
			rel, relErr := filepath.Rel(root, blk.sourcePath)
			if relErr != nil {
				rel = blk.sourcePath
			}
			locations = append(locations, fmt.Sprintf("%s:%d", rel, blk.startLine))
			fname := blk.file
			if fname == "" {
				fname = fmt.Sprintf("file%d.go", i)
			}
			if seenFiles[fname] {
				t.Fatalf("%s:%d: duplicate file %q in group %q", rel, blk.startLine, fname, name)
			}
			seenFiles[fname] = true
			dstPath := filepath.Join(groupDir, fname)
			if err := os.WriteFile(dstPath, []byte(blk.code), 0o600); err != nil {
				t.Fatalf("write %s: %v", dstPath, err)
			}
			f, parseErr := parser.ParseFile(token.NewFileSet(), dstPath, blk.code, 0)
			if parseErr != nil {
				t.Errorf("%s:%d: invalid Go source in group %q: %v", rel, blk.startLine, name, parseErr)
				continue
			}
			if !strings.Contains(blk.code, `"ruraq.dev"`) && (strings.Contains(blk.code, "BPFObjects") || strings.Contains(blk.code, "LoadBPF")) {
				overlay[dstPath] = []byte("package " + f.Name.Name + "\n")
			}
		}
		objs, compileErr := compiler.CompilePackageELFs(groupDir, []string{"."}, "", &compiler.Options{
			License:    "GPL",
			EnableBTF:  true,
			EnableCORE: true,
			Overlay:    overlay,
		})
		if compileErr != nil {
			t.Errorf("markdown group %q (%s): compile failed: %v", name, strings.Join(locations, ", "), compileErr)
			continue
		}
		if len(objs) == 0 {
			t.Errorf("markdown group %q (%s): compiled 0 BPF objects", name, strings.Join(locations, ", "))
		}
	}
}

func writeTempModule(t *testing.T, tmpRoot, repoRoot string) {
	t.Helper()
	rawMod, err := os.ReadFile(filepath.Join(repoRoot, "go.mod"))
	if err != nil {
		t.Fatalf("read go.mod: %v", err)
	}
	var out strings.Builder
	for _, line := range strings.Split(string(rawMod), "\n") {
		trimmed := strings.TrimSpace(line)
		switch {
		case strings.HasPrefix(trimmed, "module "):
			out.WriteString("module example.com/doccheck\n")
		case strings.HasPrefix(trimmed, "tool "):
			continue
		default:
			out.WriteString(line)
			out.WriteByte('\n')
		}
	}
	out.WriteString("\nrequire ruraq.dev v0.0.0\n")
	fmt.Fprintf(&out, "replace ruraq.dev => %s\n", filepath.ToSlash(repoRoot))
	if err := os.WriteFile(filepath.Join(tmpRoot, "go.mod"), []byte(out.String()), 0o600); err != nil {
		t.Fatalf("write temp go.mod: %v", err)
	}
	rawSum, err := os.ReadFile(filepath.Join(repoRoot, "go.sum"))
	if err != nil {
		t.Fatalf("read go.sum: %v", err)
	}
	if err := os.WriteFile(filepath.Join(tmpRoot, "go.sum"), rawSum, 0o600); err != nil {
		t.Fatalf("write temp go.sum: %v", err)
	}
}

func extractMarkdownGoBlocks(contentDir string) ([]mdGoBlock, error) {
	var blocks []mdGoBlock
	err := filepath.WalkDir(contentDir, func(path string, entry fs.DirEntry, err error) error {
		if err != nil || entry.IsDir() || !strings.HasSuffix(path, ".md") {
			return err
		}
		raw, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		lines := strings.Split(strings.ReplaceAll(string(raw), "\r\n", "\n"), "\n")
		var (
			inFence    bool
			fenceTicks int
			isGo       bool
			cur        mdGoBlock
			buf        strings.Builder
		)
		for i, line := range lines {
			trimmed := strings.TrimSpace(line)
			if !inFence {
				ticks := countLeadingBackticks(trimmed)
				if ticks < 3 {
					continue
				}
				inFence = true
				fenceTicks = ticks
				info := strings.TrimSpace(trimmed[ticks:])
				if info == "go" || strings.HasPrefix(info, "go ") || strings.HasPrefix(info, "go{") {
					isGo = true
					group, file, reject, nocheck := parseFenceAttrs(info)
					cur = mdGoBlock{
						sourcePath: path,
						startLine:  i + 1,
						group:      group,
						file:       file,
						reject:     reject,
						nocheck:    nocheck,
					}
					buf.Reset()
				} else {
					isGo = false
				}
				continue
			}

			if isClosingFence(trimmed, fenceTicks) {
				if isGo {
					cur.code = buf.String()
					blocks = append(blocks, cur)
				}
				inFence = false
				isGo = false
				fenceTicks = 0
				continue
			}

			if isGo {
				buf.WriteString(line)
				buf.WriteByte('\n')
			}
		}
		return nil
	})
	return blocks, err
}

func countLeadingBackticks(s string) int {
	n := 0
	for n < len(s) && s[n] == '`' {
		n++
	}
	return n
}

func isClosingFence(trimmed string, minTicks int) bool {
	if len(trimmed) < minTicks {
		return false
	}
	for i := 0; i < len(trimmed); i++ {
		if trimmed[i] != '`' {
			return false
		}
	}
	return true
}

func parseFenceAttrs(info string) (group, file, reject string, nocheck bool) {
	open := strings.IndexByte(info, '{')
	closeIdx := strings.LastIndexByte(info, '}')
	if open < 0 || closeIdx <= open {
		return "", "", "", false
	}
	body := strings.TrimSpace(info[open+1 : closeIdx])
	for len(body) > 0 {
		body = strings.TrimSpace(body)
		if body == "" {
			break
		}
		sep := strings.IndexAny(body, " \t=")
		if sep < 0 {
			if body == "nocheck" {
				nocheck = true
			}
			break
		}
		key := body[:sep]
		if body[sep] != '=' {
			if key == "nocheck" {
				nocheck = true
			}
			body = body[sep+1:]
			continue
		}
		body = body[sep+1:]
		var val string
		if len(body) > 0 && body[0] == '"' {
			end := strings.IndexByte(body[1:], '"')
			if end < 0 {
				break
			}
			val = body[1 : 1+end]
			body = body[2+end:]
		} else {
			end := strings.IndexAny(body, " \t")
			if end < 0 {
				val = body
				body = ""
			} else {
				val = body[:end]
				body = body[end+1:]
			}
		}
		switch key {
		case "group":
			group = val
		case "file":
			file = val
		case "reject":
			reject = val
		case "nocheck":
			nocheck = val != "false"
		}
	}
	return group, file, reject, nocheck
}

func TestRootDocsValid(t *testing.T) {
	fset := token.NewFileSet()
	symbols := make(map[string]bool)
	methodSymbols := make(map[string]map[string]bool)
	embeddedTypes := make(map[string][]string)

	matches, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatalf("glob root Go files: %v", err)
	}
	sort.Strings(matches)

	var files []*ast.File
	var sawDocGo bool
	for _, name := range matches {
		if strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, name, nil, parser.ParseComments)
		if err != nil {
			t.Fatalf("parse %s: %v", name, err)
		}
		if name == "doc.go" {
			sawDocGo = true
			if file.Doc == nil || strings.TrimSpace(file.Doc.Text()) == "" {
				t.Errorf("doc.go: missing package documentation comment")
			} else {
				for _, group := range file.Comments {
					if group == file.Doc || group.Pos() >= file.Package {
						continue
					}
					text := strings.TrimSpace(group.Text())
					if strings.HasPrefix(text, "SPDX-License-Identifier:") {
						continue
					}
					t.Errorf("%s: detached package comment precedes package doc in doc.go", fset.Position(group.Pos()))
				}
			}
		}
		files = append(files, file)
		for _, decl := range file.Decls {
			switch decl := decl.(type) {
			case *ast.FuncDecl:
				if !decl.Name.IsExported() {
					continue
				}
				if decl.Doc == nil {
					t.Errorf("%s: exported function %s has no Go doc comment", fset.Position(decl.Pos()), decl.Name.Name)
				}
				if decl.Recv == nil {
					symbols[decl.Name.Name] = true
				} else if recv := docReceiverName(decl.Recv); recv != "" {
					if methodSymbols[recv] == nil {
						methodSymbols[recv] = make(map[string]bool)
					}
					methodSymbols[recv][decl.Name.Name] = true
				}
			case *ast.GenDecl:
				for _, spec := range decl.Specs {
					switch spec := spec.(type) {
					case *ast.TypeSpec:
						if structure, ok := spec.Type.(*ast.StructType); ok {
							for _, field := range structure.Fields.List {
								if len(field.Names) == 0 {
									if embedded := docEmbeddedTypeName(field.Type); embedded != "" {
										embeddedTypes[spec.Name.Name] = append(embeddedTypes[spec.Name.Name], embedded)
									}
								}
							}
						}
						if spec.Name.IsExported() {
							symbols[spec.Name.Name] = true
							if spec.Doc == nil && decl.Doc == nil {
								t.Errorf("%s: exported type %s has no Go doc comment", fset.Position(spec.Pos()), spec.Name.Name)
							}
						}
					case *ast.ValueSpec:
						for _, ident := range spec.Names {
							if ident.IsExported() {
								symbols[ident.Name] = true
								if spec.Doc == nil && decl.Doc == nil {
									t.Errorf("%s: exported value %s has no Go doc comment", fset.Position(ident.Pos()), ident.Name)
								}
							}
						}
					}
				}
			}
		}
	}
	if !sawDocGo {
		t.Fatal("missing root doc.go")
	}

	var hasMethod func(receiver, name string, seen map[string]bool) bool
	hasMethod = func(receiver, name string, seen map[string]bool) bool {
		if seen[receiver] {
			return false
		}
		seen[receiver] = true
		if methodSymbols[receiver][name] {
			return true
		}
		for _, embedded := range embeddedTypes[receiver] {
			if hasMethod(embedded, name, seen) {
				return true
			}
		}
		return false
	}

	missingLinks := make(map[string]bool)
	docParser := comment.Parser{
		LookupPackage: docTestPackagePath,
		LookupSym: func(receiver, name string) bool {
			var ok bool
			if receiver == "" {
				ok = symbols[name]
			} else {
				ok = hasMethod(receiver, name, make(map[string]bool))
			}
			if !ok {
				missingLinks[receiver+"."+name] = true
			}
			return ok
		},
	}

	for _, file := range files {
		comments := []*ast.CommentGroup{file.Doc}
		for _, decl := range file.Decls {
			switch decl := decl.(type) {
			case *ast.FuncDecl:
				comments = append(comments, decl.Doc)
			case *ast.GenDecl:
				comments = append(comments, decl.Doc)
				for _, spec := range decl.Specs {
					switch spec := spec.(type) {
					case *ast.TypeSpec:
						comments = append(comments, spec.Doc)
					case *ast.ValueSpec:
						comments = append(comments, spec.Doc)
					}
				}
			}
		}
		for _, group := range comments {
			if group != nil {
				docParser.Parse(group.Text())
			}
		}
	}

	if len(missingLinks) > 0 {
		links := make([]string, 0, len(missingLinks))
		for link := range missingLinks {
			links = append(links, link)
		}
		sort.Strings(links)
		t.Errorf("unresolved root Go doc links: %s", strings.Join(links, ", "))
	}
}

func docTestPackagePath(name string) (string, bool) {
	switch name {
	case "atomic":
		return "sync/atomic", true
	case "bytes":
		return "bytes", true
	case "ebpf":
		return "github.com/cilium/ebpf", true
	case "errors":
		return "errors", true
	case "io":
		return "io", true
	case "net":
		return "net", true
	case "netip":
		return "net/netip", true
	case "ruraq":
		return "ruraq.dev", true
	case "os":
		return "os", true
	case "rand":
		return "math/rand/v2", true
	case "runtime":
		return "runtime", true
	case "slog":
		return "log/slog", true
	case "sync":
		return "sync", true
	case "syscall":
		return "syscall", true
	case "time":
		return "time", true
	case "unix":
		return "golang.org/x/sys/unix", true
	default:
		return "", false
	}
}

func docReceiverName(field *ast.FieldList) string {
	if field == nil || len(field.List) == 0 {
		return ""
	}
	return docEmbeddedTypeName(field.List[0].Type)
}

func docEmbeddedTypeName(expr ast.Expr) string {
	switch expr := expr.(type) {
	case *ast.Ident:
		return expr.Name
	case *ast.StarExpr:
		return docEmbeddedTypeName(expr.X)
	case *ast.SelectorExpr:
		return expr.Sel.Name
	case *ast.IndexExpr:
		return docEmbeddedTypeName(expr.X)
	case *ast.IndexListExpr:
		return docEmbeddedTypeName(expr.X)
	default:
		return ""
	}
}

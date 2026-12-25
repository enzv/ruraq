// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/doc"
	"go/doc/comment"
	"go/parser"
	"go/token"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strconv"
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

	matches, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatalf("glob root Go files: %v", err)
	}
	slices.Sort(matches)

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
			case *ast.GenDecl:
				for _, spec := range decl.Specs {
					switch spec := spec.(type) {
					case *ast.TypeSpec:
						if spec.Name.IsExported() && spec.Doc == nil && decl.Doc == nil {
							t.Errorf("%s: exported type %s has no Go doc comment", fset.Position(spec.Pos()), spec.Name.Name)
						}
					case *ast.ValueSpec:
						for _, ident := range spec.Names {
							if ident.IsExported() && spec.Doc == nil && decl.Doc == nil {
								t.Errorf("%s: exported value %s has no Go doc comment", fset.Position(ident.Pos()), ident.Name)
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

	rootPkg, err := doc.NewFromFiles(fset, files, "ruraq.dev", doc.PreserveAST|doc.AllMethods)
	if err != nil {
		t.Fatalf("build root go/doc package: %v", err)
	}
	checkPackageDocLinks(t, "root", rootPkg, files, nil)

	entries, err := os.ReadDir("examples")
	if err != nil {
		t.Fatalf("read examples dir: %v", err)
	}
	rootLookupSym := rootPkg.Parser().LookupSym
	for _, entry := range entries {
		if !entry.IsDir() {
			continue
		}
		verb := entry.Name()
		dir := filepath.Join("examples", verb)
		exMatches, err := filepath.Glob(filepath.Join(dir, "*.go"))
		if err != nil {
			t.Fatalf("glob %s: %v", dir, err)
		}
		slices.Sort(exMatches)

		exFset := token.NewFileSet()
		var exFiles []*ast.File
		var hasDocGo bool
		for _, path := range exMatches {
			base := filepath.Base(path)
			if base == "zbpf.go" || strings.HasSuffix(base, "_test.go") {
				continue
			}
			if base == "doc.go" {
				hasDocGo = true
			}
			file, err := parser.ParseFile(exFset, path, nil, parser.ParseComments)
			if err != nil {
				t.Fatalf("parse %s: %v", path, err)
			}
			exFiles = append(exFiles, file)
		}
		if !hasDocGo {
			t.Errorf("%s: missing doc.go", dir)
			continue
		}
		exPkg, err := doc.NewFromFiles(exFset, exFiles, "ruraq.dev/examples/"+verb, doc.PreserveAST|doc.AllDecls)
		if err != nil {
			t.Fatalf("build go/doc package for %s: %v", dir, err)
		}
		checkPackageDocLinks(t, dir, exPkg, exFiles, rootLookupSym)
	}
}

func checkPackageDocLinks(t *testing.T, label string, pkg *doc.Package, files []*ast.File, rootLookupSym func(recv, name string) bool) {
	t.Helper()

	missingLinks := make(map[string]bool)
	p := pkg.Parser()
	origLookupSym := p.LookupSym
	p.LookupSym = func(recv, name string) bool {
		if origLookupSym(recv, name) {
			return true
		}
		if recv != "" {
			missingLinks[recv+"."+name] = true
		} else {
			missingLinks[name] = true
		}
		return false
	}
	origLookupPkg := p.LookupPackage
	p.LookupPackage = func(name string) (string, bool) {
		if importPath, ok := origLookupPkg(name); ok {
			return importPath, true
		}
		if importPath, ok := comment.DefaultLookupPackage(name); ok {
			return importPath, true
		}
		missingLinks[name] = true
		return "", false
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
			if group == nil {
				continue
			}
			parsed := p.Parse(group.Text())
			if rootLookupSym != nil {
				collectBrokenRootDocLinks(parsed, rootLookupSym, missingLinks)
			}
		}
	}

	if len(missingLinks) > 0 {
		links := make([]string, 0, len(missingLinks))
		for link := range missingLinks {
			links = append(links, link)
		}
		slices.Sort(links)
		t.Errorf("%s: unresolved Go doc links: %s", label, strings.Join(links, ", "))
	}
}

func collectBrokenRootDocLinks(d *comment.Doc, rootLookupSym func(recv, name string) bool, missing map[string]bool) {
	var walkTexts func([]comment.Text)
	walkTexts = func(texts []comment.Text) {
		for _, txt := range texts {
			switch txt := txt.(type) {
			case *comment.DocLink:
				if txt.ImportPath == "ruraq.dev" && txt.Name != "" {
					if !rootLookupSym(txt.Recv, txt.Name) {
						if txt.Recv != "" {
							missing["ruraq."+txt.Recv+"."+txt.Name] = true
						} else {
							missing["ruraq."+txt.Name] = true
						}
					}
				}
			case *comment.Link:
				walkTexts(txt.Text)
			}
		}
	}
	var walkBlocks func([]comment.Block)
	walkBlocks = func(blocks []comment.Block) {
		for _, blk := range blocks {
			switch blk := blk.(type) {
			case *comment.Paragraph:
				walkTexts(blk.Text)
			case *comment.Heading:
				walkTexts(blk.Text)
			case *comment.List:
				for _, item := range blk.Items {
					walkBlocks(item.Content)
				}
			}
		}
	}
	walkBlocks(d.Content)
}

func TestSPDXHeaders(t *testing.T) {
	const (
		apacheSPDX     = "// SPDX-License-Identifier: Apache-2.0"
		dualBPFSPDX    = "// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)"
		copyrightLine  = "// Copyright Authors of Ruraq"
		buildTagPrefix = "//go:build "
	)

	skipDirs := map[string]bool{
		".git":       true,
		".build":     true,
		".artifacts": true,
		"dist":       true,
		"www/public": true,
	}

	if err := filepath.WalkDir(".", func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel := strings.TrimPrefix(filepath.ToSlash(p), "./")
		if d.IsDir() {
			if skipDirs[rel] {
				return filepath.SkipDir
			}
			return nil
		}
		if !d.Type().IsRegular() || !strings.HasSuffix(d.Name(), ".go") || d.Name() == "zbpf.go" {
			return nil
		}

		wantLicense := apacheSPDX
		if isDualLicenseTestdata(rel) {
			wantLicense = dualBPFSPDX
		}

		header, err := readHeaderBytes(p, 512)
		if err != nil {
			t.Errorf("read %s: %v", rel, err)
			return nil
		}

		lines := strings.Split(header, "\n")
		idx := 0
		if len(lines) > 0 && strings.HasPrefix(lines[0], buildTagPrefix) {
			idx = 2
		}
		if len(lines) < idx+2 || lines[idx] != wantLicense || lines[idx+1] != copyrightLine {
			t.Errorf("invalid SPDX header in %s", rel)
		}
		return nil
	}); err != nil {
		t.Fatalf("walk repository: %v", err)
	}

	for _, name := range []string{
		"LICENSE",
		"LICENSE-GPL-2.0-only",
		"LICENSE-BSD-2-Clause",
		"LICENSE-CC-BY-4.0",
	} {
		info, err := os.Stat(name)
		if err != nil {
			t.Errorf("required license file %s: %v", name, err)
			continue
		}
		if !info.Mode().IsRegular() {
			t.Errorf("required license file %s is not a regular file", name)
		}
	}

	if err := filepath.WalkDir("www", func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() || !d.Type().IsRegular() {
			return nil
		}
		rel := strings.TrimPrefix(filepath.ToSlash(p), "./")
		if strings.HasSuffix(d.Name(), ".go") && rel != "www/gendoc.go" {
			t.Errorf("unexpected Go file under www/: %s", rel)
		}
		return nil
	}); err != nil {
		t.Fatalf("walk www: %v", err)
	}
}

func isDualLicenseTestdata(rel string) bool {
	for _, pattern := range []string{
		"internal/testdata/*.go",
		"internal/*/testdata/*.go",
		"cmd/*/testdata/*.go",
	} {
		if matched, err := path.Match(pattern, rel); err == nil && matched {
			return true
		}
	}
	return false
}

func readHeaderBytes(filename string, limit int) (string, error) {
	f, err := os.Open(filename)
	if err != nil {
		return "", err
	}
	defer f.Close()

	buf := make([]byte, limit)
	n, err := io.ReadFull(f, buf)
	if err != nil && !errors.Is(err, io.EOF) && !errors.Is(err, io.ErrUnexpectedEOF) {
		return "", err
	}
	return string(buf[:n]), nil
}

func TestSpecCoversRejectionCategories(t *testing.T) {
	t.Parallel()

	specPath := filepath.Join("www", "content", "ref", "spec.md")
	specBytes, err := os.ReadFile(specPath)
	if err != nil {
		t.Fatalf("read %s: %v", specPath, err)
	}
	specText := string(specBytes)

	specs := compiler.Diagnostics()
	if len(specs) == 0 {
		t.Fatal("compiler.Diagnostics() returned no rejection categories")
	}
	for _, spec := range specs {
		if !strings.Contains(specText, spec.Category) {
			t.Errorf("rejection category %q (code %q) missing from %s", spec.Category, spec.Code, specPath)
		}
	}
}

func TestSpecCoversDirectives(t *testing.T) {
	t.Parallel()

	directives := parseRecognizedDirectives(t, filepath.Join("internal", "loader", "directive.go"))
	if len(directives) == 0 {
		t.Fatal("extracted zero recognized //ruraq:* directives from internal/loader/directive.go")
	}
	if got := compiler.Directives(); !slices.Equal(got, directives) {
		t.Errorf("compiler.Directives() = %v, want %v (from internal/loader/directive.go)", got, directives)
	}

	targets := []string{
		filepath.Join("www", "content", "ref", "spec.md"),
		filepath.Join("cmd", "ruraq", "topics.go"),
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
		"packet.go",
		"socket.go",
		"trace.go",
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
		"doc.go",
		filepath.Join("www", "content", "ref", "spec.md"),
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

func TestSpecCoversStdlibContracts(t *testing.T) {
	specBytes, err := os.ReadFile(filepath.Join("www", "content", "ref", "spec.md"))
	if err != nil {
		t.Fatalf("read spec.md: %v", err)
	}
	spec := string(specBytes)

	const sectionHeading = "## Standard library lowering {#Standard_library_lowering}"
	start := strings.Index(spec, sectionHeading)
	if start < 0 {
		t.Fatalf("spec.md missing heading %q", sectionHeading)
	}
	section := spec[start:]
	if next := strings.Index(section[len(sectionHeading):], "\n## "); next >= 0 {
		section = section[:len(sectionHeading)+next]
	}

	if !strings.Contains(section, "CallResolveOrdinaryBody") {
		t.Errorf("spec.md Standard library lowering section must document CallResolveOrdinaryBody reachability")
	}
	if !strings.Contains(section, "/ref/stdlib/") {
		t.Errorf("spec.md Standard library lowering section must link to /ref/stdlib/")
	}

	contracts := parseExactCallContracts(t, filepath.Join("internal", "mir", "module.go"))
	if len(contracts) == 0 {
		t.Fatal("parsed 0 ExactCallContract constants from internal/mir/module.go")
	}

	// Internal compiler plumbing and non-stdlib contracts excluded from the
	// user-facing stdlib lowering table.
	excluded := map[string]bool{
		"ExactContractNone":              true,
		"ExactContractCompilerIntrinsic": true,
		"ExactContractBoolToUint8":       true,
		"ExactContractEnvTelemetry":      true,
		"ExactContractByteAlgLeaf":       true,
		"ExactContractPtraceRegsPC":      true,
	}

	// Contracts documented in the Standard library lowering section of spec.md.
	stdlibSectionContracts := map[string][]string{
		"ExactContractSemanticOp":        {"sync/atomic", "sync.Mutex", "time.AfterFunc"},
		"ExactContractMathRandV2":        {"math/rand/v2"},
		"ExactContractTimeStdlib":        {"time", "time.Now"},
		"ExactContractTaskIdentity":      {"os.Getpid"},
		"ExactContractSlog":              {"log/slog"},
		"ExactContractContextBackground": {"context.Background"},
		"ExactContractWriteString":       {"io.WriteString"},
		"ExactContractErrorsIs":          {"errors.Is"},
		"ExactContractFNV":               {"hash/fnv"},
		"ExactContractNetip":             {"net/netip"},
		"ExactContractRuntimeCallers":    {"runtime.Callers"},
	}

	// User-facing contracts documented elsewhere in spec.md.
	otherSpecContracts := map[string][]string{
		"ExactContractUnsafe":        {"unsafe.Sizeof", "unsafe.Alignof", "unsafe.Offsetof"},
		"ExactContractMathFloatBits": {"math.Float32bits", "math.Float64bits"},
		"ExactContractNetUDPAddr":    {"net.DialUDP"},
	}

	for _, name := range contracts {
		if excluded[name] {
			continue
		}
		if tokens, ok := stdlibSectionContracts[name]; ok {
			for _, tok := range tokens {
				if !strings.Contains(section, tok) {
					t.Errorf("spec.md Standard library lowering section missing token %q for %s", tok, name)
				}
			}
			continue
		}
		if tokens, ok := otherSpecContracts[name]; ok {
			for _, tok := range tokens {
				if !strings.Contains(spec, tok) {
					t.Errorf("spec.md missing token %q for %s", tok, name)
				}
			}
			continue
		}
		t.Errorf("unclassified ExactCallContract %s in internal/mir/module.go: document it in www/content/ref/spec.md or add it to the excluded plumbing list", name)
	}
}

func parseExactCallContracts(t *testing.T, path string) []string {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, path, nil, 0)
	if err != nil {
		t.Fatalf("parse %s: %v", path, err)
	}
	var names []string
	for _, decl := range file.Decls {
		gen, ok := decl.(*ast.GenDecl)
		if !ok || gen.Tok != token.CONST {
			continue
		}
		for _, spec := range gen.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for _, ident := range vs.Names {
				if strings.HasPrefix(ident.Name, "ExactContract") {
					names = append(names, ident.Name)
				}
			}
		}
	}
	return names
}

var (
	makefileGOOSGOARCHRe  = regexp.MustCompile(`\bGOOS=([a-z0-9]+)\s+GOARCH=([a-z0-9]+)\b`)
	makefileLinuxArchesRe = regexp.MustCompile(`(?m)^LINUX_GOARCHES\s*:?=\s*(.+)$`)
)

func TestInstallCoversCrossTargets(t *testing.T) {
	makefileBytes, err := os.ReadFile("Makefile")
	if err != nil {
		t.Fatalf("read Makefile: %v", err)
	}
	makefile := string(makefileBytes)

	installBytes, err := os.ReadFile(filepath.Join("www", "content", "doc", "install.md"))
	if err != nil {
		t.Fatalf("read install.md: %v", err)
	}
	installDoc := string(installBytes)

	targets := make(map[string]bool)

	explicitMatches := makefileGOOSGOARCHRe.FindAllStringSubmatch(makefile, -1)
	if len(explicitMatches) == 0 {
		t.Fatal("no explicit GOOS=<os> GOARCH=<arch> pairs found in Makefile")
	}
	for _, m := range explicitMatches {
		targets[m[1]+"/"+m[2]] = true
	}

	linuxArchMatch := makefileLinuxArchesRe.FindStringSubmatch(makefile)
	if len(linuxArchMatch) < 2 {
		t.Fatal("LINUX_GOARCHES definition not found in Makefile")
	}
	linuxArches := strings.Fields(linuxArchMatch[1])
	if len(linuxArches) == 0 {
		t.Fatal("LINUX_GOARCHES in Makefile is empty")
	}
	for _, arch := range linuxArches {
		targets["linux/"+arch] = true
	}

	sortedTargets := make([]string, 0, len(targets))
	for target := range targets {
		sortedTargets = append(sortedTargets, target)
	}
	sort.Strings(sortedTargets)

	for _, target := range sortedTargets {
		if !strings.Contains(installDoc, target) {
			t.Errorf("www/content/doc/install.md missing cross-build target %q declared in Makefile", target)
		}
	}
}

func TestStdlibAuditParser(t *testing.T) {
	t.Run("valid stream", func(t *testing.T) {
		lines := strings.Join([]string{
			`{"Time":"2026-12-24T10:00:00Z","Action":"run","Package":"ruraq.dev/internal","Test":"TestStdlibAudit"}`,
			`{"Time":"2026-12-24T10:00:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.pkg","Value":"time"}`,
			`{"Time":"2026-12-24T10:00:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.symbol","Value":"Now"}`,
			`{"Time":"2026-12-24T10:00:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.mode","Value":"contract"}`,
			`{"Time":"2026-12-24T10:00:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.status","Value":"verified"}`,
			`{"Time":"2026-12-24T10:00:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.insns","Value":"12"}`,
			`{"Time":"2026-12-24T10:00:01Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now"}`,
			`{"Time":"2026-12-24T10:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Varint","Key":"stdlib.pkg","Value":"encoding/binary"}`,
			`{"Time":"2026-12-24T10:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Varint","Key":"stdlib.symbol","Value":"Varint"}`,
			`{"Time":"2026-12-24T10:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Varint","Key":"stdlib.mode","Value":"ssa"}`,
			`{"Time":"2026-12-24T10:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Varint","Key":"stdlib.status","Value":"compiled"}`,
			`{"Time":"2026-12-24T10:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Varint","Key":"stdlib.insns","Value":"42"}`,
			`{"Time":"2026-12-24T10:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Varint","Key":"stdlib.reason","Value":"no_kernel"}`,
			`{"Time":"2026-12-24T10:00:02Z","Action":"skip","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Varint"}`,
			`{"Time":"2026-12-24T10:00:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Append","Key":"stdlib.pkg","Value":"encoding/binary"}`,
			`{"Time":"2026-12-24T10:00:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Append","Key":"stdlib.symbol","Value":"Append"}`,
			`{"Time":"2026-12-24T10:00:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Append","Key":"stdlib.mode","Value":"ssa"}`,
			`{"Time":"2026-12-24T10:00:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Append","Key":"stdlib.status","Value":"gap"}`,
			`{"Time":"2026-12-24T10:00:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Append","Key":"stdlib.reason","Value":"bounds_proof"}`,
			`{"Time":"2026-12-24T10:00:03Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/encoding/binary/Append"}`,
			`{"Time":"2026-12-24T10:00:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/os/Open","Key":"stdlib.pkg","Value":"os"}`,
			`{"Time":"2026-12-24T10:00:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/os/Open","Key":"stdlib.symbol","Value":"Open"}`,
			`{"Time":"2026-12-24T10:00:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/os/Open","Key":"stdlib.mode","Value":"contract"}`,
			`{"Time":"2026-12-24T10:00:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/os/Open","Key":"stdlib.status","Value":"unsupported"}`,
			`{"Time":"2026-12-24T10:00:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/os/Open","Key":"stdlib.reason","Value":"signature"}`,
			`{"Time":"2026-12-24T10:00:04Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/os/Open"}`,
			`{"Time":"2026-12-24T10:00:05Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"stdlib.go_version","Value":"go1.27.4"}`,
			`{"Time":"2026-12-24T10:00:05Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"stdlib.kernel_enabled","Value":"true"}`,
			`{"Time":"2026-12-24T10:00:05Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"stdlib.kernel_release","Value":"7.3.8"}`,
			`{"Time":"2026-12-24T10:00:05Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"build.commit","Value":"abcdef0123456789"}`,
			`{"Time":"2026-12-24T10:00:05Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit"}`,
		}, "\n") + "\n"

		inFile := filepath.Join(t.TempDir(), "stdlib.jsonl")
		if err := os.WriteFile(inFile, []byte(lines), 0o600); err != nil {
			t.Fatalf("write fixture: %v", err)
		}

		cmd := exec.Command("go", "run", filepath.Join("www", "gendoc.go"), "-parse-stdlib", inFile)
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("gendoc -parse-stdlib failed: %v\n%s", err, out)
		}

		var got struct {
			Available     bool   `json:"available"`
			GoVersion     string `json:"goVersion"`
			KernelEnabled bool   `json:"kernelEnabled"`
			KernelRelease string `json:"kernelRelease"`
			Commit        string `json:"commit"`
			RawPath       string `json:"rawPath"`
			Summary       struct {
				TotalPackages      int `json:"totalPackages"`
				SupportedPackages  int `json:"supportedPackages"`
				PartialPackages    int `json:"partialPackages"`
				TotalSymbols       int `json:"totalSymbols"`
				VerifiedSymbols    int `json:"verifiedSymbols"`
				CompiledSymbols    int `json:"compiledSymbols"`
				GapSymbols         int `json:"gapSymbols"`
				UnsupportedSymbols int `json:"unsupportedSymbols"`
			} `json:"summary"`
			Packages []struct {
				Path    string `json:"path"`
				Mode    string `json:"mode"`
				Status  string `json:"status"`
				Symbols []struct {
					Name         string `json:"name"`
					Status       string `json:"status"`
					Instructions int    `json:"instructions"`
					Reason       string `json:"reason"`
				} `json:"symbols"`
			} `json:"packages"`
		}
		if err := json.Unmarshal(out, &got); err != nil {
			t.Fatalf("unmarshal parsed stdlib JSON: %v\n%s", err, out)
		}

		if !got.Available || got.GoVersion != "go1.27.4" || !got.KernelEnabled || got.KernelRelease != "7.3.8" || got.Commit != "abcdef0123456789" || got.RawPath != "data/stdlib.jsonl" {
			t.Fatalf("unexpected top-level metadata: %+v", got)
		}
		if got.Summary.TotalPackages != 3 || got.Summary.SupportedPackages != 1 || got.Summary.PartialPackages != 1 ||
			got.Summary.TotalSymbols != 4 || got.Summary.VerifiedSymbols != 1 || got.Summary.CompiledSymbols != 1 ||
			got.Summary.GapSymbols != 1 || got.Summary.UnsupportedSymbols != 1 {
			t.Fatalf("unexpected summary counts: %+v", got.Summary)
		}
		if len(got.Packages) != 3 || got.Packages[0].Path != "encoding/binary" || got.Packages[1].Path != "os" || got.Packages[2].Path != "time" {
			t.Fatalf("packages not deterministically sorted: %+v", got.Packages)
		}
		if got.Packages[0].Status != "partial" || got.Packages[1].Status != "unsupported" || got.Packages[2].Status != "verified" {
			t.Fatalf("unexpected package statuses: %+v", got.Packages)
		}
		ebSyms := got.Packages[0].Symbols
		if len(ebSyms) != 2 || ebSyms[0].Name != "Append" || ebSyms[0].Reason != "bounds_proof" || ebSyms[1].Name != "Varint" || ebSyms[1].Reason != "" || ebSyms[1].Instructions != 42 {
			t.Fatalf("unexpected encoding/binary symbols: %+v", ebSyms)
		}
	})

	t.Run("multi-kernel directory merge", func(t *testing.T) {
		dir := t.TempDir()

		k515 := strings.Join([]string{
			`{"Time":"2026-12-25T08:00:00Z","Action":"run","Package":"ruraq.dev/internal","Test":"TestStdlibAudit"}`,
			`{"Time":"2026-12-25T08:00:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.pkg","Value":"time"}`,
			`{"Time":"2026-12-25T08:00:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.symbol","Value":"Now"}`,
			`{"Time":"2026-12-25T08:00:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.mode","Value":"contract"}`,
			`{"Time":"2026-12-25T08:00:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.outcome","Value":"verified"}`,
			`{"Time":"2026-12-25T08:00:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.insns","Value":"12"}`,
			`{"Time":"2026-12-25T08:00:01Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now"}`,
			`{"Time":"2026-12-25T08:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since","Key":"stdlib.pkg","Value":"time"}`,
			`{"Time":"2026-12-25T08:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since","Key":"stdlib.symbol","Value":"Since"}`,
			`{"Time":"2026-12-25T08:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since","Key":"stdlib.mode","Value":"contract"}`,
			`{"Time":"2026-12-25T08:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since","Key":"stdlib.outcome","Value":"compiled_only"}`,
			`{"Time":"2026-12-25T08:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since","Key":"stdlib.reason","Value":"kernel_unsupported"}`,
			`{"Time":"2026-12-25T08:00:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since","Key":"stdlib.insns","Value":"18"}`,
			`{"Time":"2026-12-25T08:00:02Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since"}`,
			`{"Time":"2026-12-25T08:00:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until","Key":"stdlib.pkg","Value":"time"}`,
			`{"Time":"2026-12-25T08:00:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until","Key":"stdlib.symbol","Value":"Until"}`,
			`{"Time":"2026-12-25T08:00:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until","Key":"stdlib.mode","Value":"contract"}`,
			`{"Time":"2026-12-25T08:00:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until","Key":"stdlib.outcome","Value":"compiled_only"}`,
			`{"Time":"2026-12-25T08:00:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until","Key":"stdlib.reason","Value":"verifier_rejected"}`,
			`{"Time":"2026-12-25T08:00:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until","Key":"stdlib.insns","Value":"24"}`,
			`{"Time":"2026-12-25T08:00:03Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until"}`,
			`{"Time":"2026-12-25T08:00:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"stdlib.go_version","Value":"go1.27.5"}`,
			`{"Time":"2026-12-25T08:00:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"stdlib.kernel_enabled","Value":"true"}`,
			`{"Time":"2026-12-25T08:00:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"stdlib.kernel_release","Value":"5.15.221"}`,
			`{"Time":"2026-12-25T08:00:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"build.commit","Value":"abcdef0123456789"}`,
			`{"Time":"2026-12-25T08:00:04Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit"}`,
		}, "\n") + "\n"

		k74 := strings.Join([]string{
			`{"Time":"2026-12-25T08:01:00Z","Action":"run","Package":"ruraq.dev/internal","Test":"TestStdlibAudit"}`,
			`{"Time":"2026-12-25T08:01:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.pkg","Value":"time"}`,
			`{"Time":"2026-12-25T08:01:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.symbol","Value":"Now"}`,
			`{"Time":"2026-12-25T08:01:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.mode","Value":"contract"}`,
			`{"Time":"2026-12-25T08:01:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.outcome","Value":"verified"}`,
			`{"Time":"2026-12-25T08:01:01Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now","Key":"stdlib.insns","Value":"12"}`,
			`{"Time":"2026-12-25T08:01:01Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Now"}`,
			`{"Time":"2026-12-25T08:01:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since","Key":"stdlib.pkg","Value":"time"}`,
			`{"Time":"2026-12-25T08:01:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since","Key":"stdlib.symbol","Value":"Since"}`,
			`{"Time":"2026-12-25T08:01:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since","Key":"stdlib.mode","Value":"contract"}`,
			`{"Time":"2026-12-25T08:01:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since","Key":"stdlib.outcome","Value":"verified"}`,
			`{"Time":"2026-12-25T08:01:02Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since","Key":"stdlib.insns","Value":"20"}`,
			`{"Time":"2026-12-25T08:01:02Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Since"}`,
			`{"Time":"2026-12-25T08:01:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until","Key":"stdlib.pkg","Value":"time"}`,
			`{"Time":"2026-12-25T08:01:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until","Key":"stdlib.symbol","Value":"Until"}`,
			`{"Time":"2026-12-25T08:01:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until","Key":"stdlib.mode","Value":"contract"}`,
			`{"Time":"2026-12-25T08:01:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until","Key":"stdlib.outcome","Value":"verified"}`,
			`{"Time":"2026-12-25T08:01:03Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until","Key":"stdlib.insns","Value":"24"}`,
			`{"Time":"2026-12-25T08:01:03Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit/time/Until"}`,
			`{"Time":"2026-12-25T08:01:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"stdlib.go_version","Value":"go1.27.5"}`,
			`{"Time":"2026-12-25T08:01:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"stdlib.kernel_enabled","Value":"true"}`,
			`{"Time":"2026-12-25T08:01:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"stdlib.kernel_release","Value":"7.4.0"}`,
			`{"Time":"2026-12-25T08:01:04Z","Action":"attr","Package":"ruraq.dev/internal","Test":"TestStdlibAudit","Key":"build.commit","Value":"abcdef0123456789"}`,
			`{"Time":"2026-12-25T08:01:04Z","Action":"pass","Package":"ruraq.dev/internal","Test":"TestStdlibAudit"}`,
		}, "\n") + "\n"

		if err := os.WriteFile(filepath.Join(dir, "7.4.jsonl"), []byte(k74), 0o600); err != nil {
			t.Fatalf("write 7.4 fixture: %v", err)
		}
		if err := os.WriteFile(filepath.Join(dir, "5.15.221.jsonl"), []byte(k515), 0o600); err != nil {
			t.Fatalf("write 5.15.221 fixture: %v", err)
		}

		cmd := exec.Command("go", "run", filepath.Join("www", "gendoc.go"), "-parse-stdlib", dir)
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("gendoc -parse-stdlib %s failed: %v\n%s", dir, err, out)
		}

		var got struct {
			Available     bool   `json:"available"`
			GoVersion     string `json:"goVersion"`
			KernelEnabled bool   `json:"kernelEnabled"`
			Kernels       []struct {
				Version         string `json:"version"`
				Short           string `json:"short"`
				RawPath         string `json:"rawPath"`
				VerifiedSymbols int    `json:"verifiedSymbols"`
			} `json:"kernels"`
			Summary struct {
				TotalPackages   int `json:"totalPackages"`
				PartialPackages int `json:"partialPackages"`
				TotalSymbols    int `json:"totalSymbols"`
				VerifiedSymbols int `json:"verifiedSymbols"`
				GapSymbols      int `json:"gapSymbols"`
			} `json:"summary"`
			Packages []struct {
				Path           string         `json:"path"`
				Status         string         `json:"status"`
				Verified       int            `json:"verified"`
				Gaps           int            `json:"gaps"`
				KernelVerified map[string]int `json:"kernelVerified"`
				Symbols        []struct {
					Name         string            `json:"name"`
					Status       string            `json:"status"`
					Instructions int               `json:"instructions"`
					Reason       string            `json:"reason"`
					Kernels      map[string]string `json:"kernels"`
				} `json:"symbols"`
			} `json:"packages"`
		}
		if err := json.Unmarshal(out, &got); err != nil {
			t.Fatalf("unmarshal merged stdlib JSON: %v\n%s", err, out)
		}

		if !got.Available || !got.KernelEnabled || got.GoVersion != "go1.27.5" {
			t.Fatalf("unexpected merged metadata: %+v", got)
		}
		if len(got.Kernels) != 2 ||
			got.Kernels[0].Version != "5.15.221" || got.Kernels[0].Short != "5.15" || got.Kernels[0].VerifiedSymbols != 1 ||
			got.Kernels[1].Version != "7.4" || got.Kernels[1].Short != "7.4" || got.Kernels[1].VerifiedSymbols != 3 {
			t.Fatalf("unexpected merged kernels: %+v", got.Kernels)
		}
		if len(got.Packages) != 1 || got.Packages[0].Path != "time" || got.Packages[0].Status != "partial" {
			t.Fatalf("unexpected merged packages: %+v", got.Packages)
		}
		pkg := got.Packages[0]
		if pkg.KernelVerified["5.15.221"] != 1 || pkg.KernelVerified["7.4"] != 3 {
			t.Fatalf("unexpected kernelVerified counts: %+v", pkg.KernelVerified)
		}
		if len(pkg.Symbols) != 3 {
			t.Fatalf("expected 3 merged symbols, got %+v", pkg.Symbols)
		}

		byName := make(map[string]struct {
			status  string
			reason  string
			insns   int
			kernels map[string]string
		}, len(pkg.Symbols))
		for _, sym := range pkg.Symbols {
			byName[sym.Name] = struct {
				status  string
				reason  string
				insns   int
				kernels map[string]string
			}{
				status:  sym.Status,
				reason:  sym.Reason,
				insns:   sym.Instructions,
				kernels: sym.Kernels,
			}
		}

		if s := byName["Now"]; s.status != "verified" || s.kernels["5.15.221"] != "verified" || s.kernels["7.4"] != "verified" {
			t.Errorf("Now: unexpected merged symbol %+v", s)
		}
		if s := byName["Since"]; s.status != "verified" || s.kernels["5.15.221"] != "compiled" || s.kernels["7.4"] != "verified" || s.insns != 20 {
			t.Errorf("Since (kernel_unsupported on 5.15 + verified on 7.4): unexpected merged symbol %+v", s)
		}
		if s := byName["Until"]; s.status != "gap" || s.reason != "verifier_rejected" || s.kernels["5.15.221"] != "gap" || s.kernels["7.4"] != "verified" {
			t.Errorf("Until (verifier_rejected on 5.15 + verified on 7.4): unexpected merged symbol %+v", s)
		}
	})

	t.Run("corrupt json rejected", func(t *testing.T) {
		badFile := filepath.Join(t.TempDir(), "corrupt.jsonl")
		if err := os.WriteFile(badFile, []byte("{not valid json\n"), 0o600); err != nil {
			t.Fatalf("write corrupt fixture: %v", err)
		}
		cmd := exec.Command("go", "run", filepath.Join("www", "gendoc.go"), "-parse-stdlib", badFile)
		if out, err := cmd.CombinedOutput(); err == nil {
			t.Fatalf("expected error for corrupt JSONL, got success:\n%s", out)
		}
	})
}

var (
	workflowJobHeaderRe    = regexp.MustCompile(`(?m)^  ([a-zA-Z0-9_-]+):\s*$`)
	legacyStdlibAuditJobRe = regexp.MustCompile(`(?m)^\s*stdlib-audit:\s*$`)
)

func TestToolchainLongevityInvariants(t *testing.T) {
	t.Parallel()

	goModBytes, err := os.ReadFile("go.mod")
	if err != nil {
		t.Fatalf("read go.mod: %v", err)
	}
	goMod := string(goModBytes)
	for i, line := range strings.Split(goMod, "\n") {
		if strings.HasPrefix(strings.TrimSpace(line), "toolchain ") {
			t.Errorf("go.mod:%d: must not contain a pinned toolchain directive: %s", i+1, strings.TrimSpace(line))
		}
	}

	for _, path := range []string{filepath.Join("internal", "loader", "loader.go"), "go.mod"} {
		data, readErr := os.ReadFile(path)
		if readErr != nil {
			t.Fatalf("read %s: %v", path, readErr)
		}
		if strings.Contains(string(data), "gcexportdata") {
			t.Errorf("%s must not reference gcexportdata", path)
		}
	}

	workflows, err := filepath.Glob(filepath.Join(".github", "workflows", "*.yml"))
	if err != nil {
		t.Fatalf("glob workflows: %v", err)
	}
	if len(workflows) == 0 {
		t.Fatal("no workflow files found under .github/workflows/*.yml")
	}
	slices.Sort(workflows)
	for _, wf := range workflows {
		data, readErr := os.ReadFile(wf)
		if readErr != nil {
			t.Fatalf("read %s: %v", wf, readErr)
		}
		text := string(data)
		if strings.Contains(text, "go-version: '^") || strings.Contains(text, `go-version: "^`) {
			t.Errorf("%s must not pin go-version with a caret range", wf)
		}
	}

	for _, wf := range []string{
		filepath.Join(".github", "workflows", "ci.yml"),
		filepath.Join(".github", "workflows", "cd.yml"),
	} {
		data, readErr := os.ReadFile(wf)
		if readErr != nil {
			t.Fatalf("read %s: %v", wf, readErr)
		}
		block, ok := extractWorkflowJobBlock(string(data), "forward-go")
		if !ok {
			t.Errorf("%s missing forward-go job", wf)
			continue
		}
		if !strings.Contains(block, "go-version: 'stable'") {
			t.Errorf("%s forward-go job must configure go-version: 'stable'", wf)
		}
	}

	ciKernelsPath := filepath.Join(".github", "workflows", "ci-kernels.yml")
	ciKernelsBytes, err := os.ReadFile(ciKernelsPath)
	if err != nil {
		t.Fatalf("read %s: %v", ciKernelsPath, err)
	}
	if legacyStdlibAuditJobRe.Match(ciKernelsBytes) {
		t.Errorf("%s must not define legacy stdlib-audit job", ciKernelsPath)
	}
}

func extractWorkflowJobBlock(yamlText, jobName string) (string, bool) {
	matches := workflowJobHeaderRe.FindAllStringSubmatchIndex(yamlText, -1)
	for i, m := range matches {
		name := yamlText[m[2]:m[3]]
		if name != jobName {
			continue
		}
		start := m[0]
		end := len(yamlText)
		if i+1 < len(matches) {
			end = matches[i+1][0]
		}
		return yamlText[start:end], true
	}
	return "", false
}

var (
	mdPkgGoDevInternalRe = regexp.MustCompile(`https://pkg\.go\.dev/ruraq\.dev/internal\b`)
	mdPkgGoDevRootSymRe  = regexp.MustCompile(`https://pkg\.go\.dev/ruraq\.dev/?#([A-Za-z0-9_.]+)`)
)

func TestMarkdownPublicAPILinksValid(t *testing.T) {
	fset := token.NewFileSet()
	matches, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatalf("glob root Go files: %v", err)
	}
	slices.Sort(matches)

	var files []*ast.File
	for _, name := range matches {
		if strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, parseErr := parser.ParseFile(fset, name, nil, parser.ParseComments)
		if parseErr != nil {
			t.Fatalf("parse %s: %v", name, parseErr)
		}
		files = append(files, file)
	}
	rootPkg, err := doc.NewFromFiles(fset, files, "ruraq.dev", doc.PreserveAST|doc.AllMethods)
	if err != nil {
		t.Fatalf("build root go/doc package: %v", err)
	}
	lookupSym := rootPkg.Parser().LookupSym

	contentDir := filepath.Join("www", "content")
	walkErr := filepath.WalkDir(contentDir, func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() || !strings.HasSuffix(d.Name(), ".md") {
			return err
		}
		raw, readErr := os.ReadFile(path)
		if readErr != nil {
			return readErr
		}
		for i, line := range strings.Split(string(raw), "\n") {
			if mdPkgGoDevInternalRe.MatchString(line) {
				t.Errorf("%s:%d: public markdown links to ruraq.dev/internal", path, i+1)
			}
			for _, m := range mdPkgGoDevRootSymRe.FindAllStringSubmatch(line, -1) {
				sym := m[1]
				recv, name, hasDot := strings.Cut(sym, ".")
				var ok bool
				if hasDot {
					ok = lookupSym(recv, name)
				} else {
					ok = lookupSym("", sym)
				}
				if !ok {
					t.Errorf("%s:%d: broken pkg.go.dev/ruraq.dev symbol link #%s", path, i+1, sym)
				}
			}
		}
		return nil
	})
	if walkErr != nil {
		t.Fatalf("walk %s: %v", contentDir, walkErr)
	}

	blocks, err := extractMarkdownGoBlocks(contentDir)
	if err != nil {
		t.Fatalf("extract markdown Go blocks: %v", err)
	}
	for _, blk := range blocks {
		if blk.nocheck {
			continue
		}
		src := blk.code
		if !strings.HasPrefix(strings.TrimSpace(src), "package ") {
			src = "package snippet\n" + src
		}
		file, parseErr := parser.ParseFile(token.NewFileSet(), blk.sourcePath, src, 0)
		if parseErr != nil {
			continue
		}
		ast.Inspect(file, func(n ast.Node) bool {
			sel, ok := n.(*ast.SelectorExpr)
			if !ok {
				return true
			}
			id, ok := sel.X.(*ast.Ident)
			if !ok || id.Name != "ruraq" || !sel.Sel.IsExported() {
				return true
			}
			if !lookupSym("", sel.Sel.Name) {
				t.Errorf("%s:%d: Go snippet references nonexistent ruraq.%s", blk.sourcePath, blk.startLine, sel.Sel.Name)
			}
			return true
		})
	}
}

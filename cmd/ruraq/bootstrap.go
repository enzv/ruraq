// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Bootstrap and package loading
//
// Because zbpf.go lives in the same package as the BPF source declarations,
// regenerating a package handles missing or stale embedded ELFs via a build-scoped
// overlay: during package loading, ruraq-generated zbpf.go files are overlaid with
// //go:embed directives stripped so existing declarations remain type-checkable
// without requiring the embedded ELF to exist on disk.
//
// Generate once before referencing LoadBPF, BPFSpecs, or BPFObjects from non-test files
// in the same package, and commit generated artifacts when distributing modules.
// Unrelated generated files in the package are never overwritten or excluded.
package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

// parseOwnedGeneratedGo checks whether goFilePath is an ruraq-generated zbpf.go
// and returns the relative paths referenced by its //go:embed directives.
func parseOwnedGeneratedGo(goFilePath string) (embedPaths []string, owned bool, err error) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, goFilePath, nil, parser.ParseComments)
	if err != nil {
		return nil, false, err
	}
	if !ast.IsGenerated(file) {
		return nil, false, nil
	}

	hasHeader := false
	for _, group := range file.Comments {
		if group.Pos() < file.Package {
			for _, comment := range group.List {
				if strings.TrimSpace(comment.Text) == generatedGoHeader {
					hasHeader = true
				}
			}
		}
		for _, comment := range group.List {
			if p, ok := strings.CutPrefix(strings.TrimSpace(comment.Text), "//go:embed "); ok {
				p = strings.TrimSpace(p)
				if p != "" {
					embedPaths = append(embedPaths, p)
				}
			}
		}
	}
	if !hasHeader {
		return nil, false, nil
	}
	return embedPaths, true, nil
}

// buildBootstrapOverlay strips //go:embed directives from existing ruraq-owned
// zbpf.go files so package loading succeeds even when embedded ELF artifacts
// are missing or stale.
func buildBootstrapOverlay(workingDir string, patterns []string) (map[string][]byte, error) {
	dirs, err := candidateLocalPackageDirs(workingDir, patterns)
	if err != nil {
		return nil, err
	}
	overlay := make(map[string][]byte)
	for _, dir := range dirs {
		// Stub out pure userspace main.go loaders that reference generated
		// BPFObjects/LoadBPF* (including from sibling plugin subpackages)
		// without importing ruraq.dev so `go generate` succeeds cleanly even
		// on a fresh checkout or partial regeneration.
		mainPath := filepath.Join(dir, "main.go")
		if stub, ok := bootstrapMissingGeneratedMain(mainPath); ok {
			overlay[mainPath] = stub
		}
		goFilePath := filepath.Join(dir, generatedGoFileName)
		info, statErr := os.Lstat(goFilePath)
		if statErr != nil || info.IsDir() || info.Mode()&os.ModeSymlink != 0 {
			continue
		}
		_, owned, parseErr := parseOwnedGeneratedGo(goFilePath)
		if parseErr != nil || !owned {
			continue
		}
		stub, stubErr := bootstrapEBPFGoFile(goFilePath)
		if stubErr != nil {
			return nil, stubErr
		}
		if stub != nil {
			overlay[goFilePath] = stub
		}
	}
	if len(overlay) == 0 {
		return nil, nil
	}
	return overlay, nil
}

func candidateLocalPackageDirs(workingDir string, patterns []string) ([]string, error) {
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	seen := make(map[string]bool)
	var dirs []string
	addDir := func(d string) {
		abs, err := filepath.Abs(d)
		if err != nil {
			return
		}
		if !seen[abs] {
			seen[abs] = true
			dirs = append(dirs, abs)
		}
	}

	for _, pattern := range patterns {
		if filepath.Ext(pattern) == ".go" {
			continue
		}
		recursive := strings.HasSuffix(pattern, "/...") || pattern == "..."
		base := pattern
		if recursive {
			base = strings.TrimSuffix(base, "/...")
			if base == "..." || base == "" {
				base = "."
			}
		}
		if !filepath.IsAbs(base) && !strings.HasPrefix(base, ".") {
			if _, err := os.Stat(filepath.Join(workingDir, base)); err != nil {
				continue
			}
		}
		target := base
		if !filepath.IsAbs(target) {
			target = filepath.Join(workingDir, target)
		}
		info, err := os.Stat(target)
		if err != nil || !info.IsDir() {
			continue
		}
		if !recursive {
			addDir(target)
			continue
		}
		_ = filepath.WalkDir(target, func(p string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				return nil
			}
			if !d.IsDir() {
				return nil
			}
			name := d.Name()
			if p != target && (strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_") || name == "testdata" || name == "vendor") {
				return filepath.SkipDir
			}
			addDir(p)
			return nil
		})
	}
	sort.Strings(dirs)
	return dirs, nil
}

// bootstrapMissingGeneratedMain returns a minimal package stub when main.go is
// a pure userspace loader referencing generated BPFObjects/LoadBPF* symbols
// before zbpf.go has been generated on a fresh checkout.
func bootstrapMissingGeneratedMain(mainPath string) ([]byte, bool) {
	raw, err := os.ReadFile(mainPath)
	if err != nil {
		return nil, false
	}
	text := string(raw)
	if strings.Contains(text, `"ruraq.dev"`) {
		return nil, false
	}
	if !strings.Contains(text, "BPFObjects") && !strings.Contains(text, "LoadBPF") {
		return nil, false
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, mainPath, raw, 0)
	if err != nil || file.Name == nil {
		return nil, false
	}
	return []byte("package " + file.Name.Name + "\n"), true
}

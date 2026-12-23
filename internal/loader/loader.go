// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package loader provides Go package loading configuration and //go:embed
// directive resolution helpers used by the Ruraq compiler frontend.
package loader

import (
	"go/ast"
	"go/parser"
	"go/token"
	"sort"
	"strings"

	"golang.org/x/tools/go/packages"
)

// LoadMode is the standard go/packages load mode requested by Ruraq.
const LoadMode = packages.NeedName |
	packages.NeedFiles |
	packages.NeedCompiledGoFiles |
	packages.NeedImports |
	packages.NeedDeps |
	packages.NeedTypes |
	packages.NeedSyntax |
	packages.NeedTypesInfo |
	packages.NeedTypesSizes |
	packages.NeedEmbedFiles |
	packages.NeedEmbedPatterns

// NormalizeBuildTags returns a deterministically sorted, deduplicated slice of
// non-empty build tags. The input slice is not modified.
func NormalizeBuildTags(tags []string) []string {
	if len(tags) == 0 {
		return nil
	}
	cleaned := make([]string, 0, len(tags))
	for _, tag := range tags {
		tag = strings.TrimSpace(tag)
		if tag == "" {
			continue
		}
		cleaned = append(cleaned, tag)
	}
	if len(cleaned) == 0 {
		return nil
	}
	sort.Strings(cleaned)
	unique := cleaned[:0]
	for _, tag := range cleaned {
		if len(unique) == 0 || unique[len(unique)-1] != tag {
			unique = append(unique, tag)
		}
	}
	return unique
}

// PackageConfig constructs the standard go/packages.Config for loading Go
// packages from dir with normalized build tags and an optional file overlay.
func PackageConfig(dir string, tags []string, overlay map[string][]byte) *packages.Config {
	cfg := &packages.Config{
		Mode:    LoadMode,
		Dir:     dir,
		Tests:   false,
		Overlay: overlay,
		ParseFile: func(fset *token.FileSet, filename string, source []byte) (*ast.File, error) {
			return parser.ParseFile(fset, filename, source, parser.AllErrors|parser.ParseComments|parser.SkipObjectResolution)
		},
	}
	if normalized := NormalizeBuildTags(tags); len(normalized) != 0 {
		cfg.BuildFlags = []string{"-tags=" + strings.Join(normalized, ",")}
	}
	return cfg
}

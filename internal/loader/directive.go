// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loader

import (
	"crypto/sha256"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path"
	"path/filepath"
	"sort"
	"strconv"
	"strings"

	"ruraq.dev/internal/diag"
)

// EmbedKind classifies the target Go variable type of a //go:embed directive.
type EmbedKind uint8

const (
	EmbedNone EmbedKind = iota
	EmbedString
	EmbedBytes
	EmbedFS
)

// EmbedEntry describes one file or synthesized directory matched by //go:embed.
type EmbedEntry struct {
	Name string   // forward-slash path relative to package directory; trailing "/" for synthesized dirs
	Data []byte   // nil for synthesized directories
	Hash [16]byte // truncated sha256.Sum256(data); zero for directories
}

// EmbedVarPlan binds one package variable to its resolved //go:embed entries.
type EmbedVarPlan struct {
	Obj     *types.Var
	Kind    EmbedKind
	Entries []EmbedEntry // len == 1 for EmbedString/EmbedBytes; EmbedFileLess-sorted for EmbedFS
}

// SplitEmbedPath splits an embed.FS path into directory, element, and isDir,
// matching upstream src/embed/embed.go's split().
func SplitEmbedPath(name string) (dir, elem string, isDir bool) {
	if len(name) > 0 && name[len(name)-1] == '/' {
		isDir = true
		name = name[:len(name)-1]
	}
	i := strings.LastIndexByte(name, '/')
	if i < 0 {
		return ".", name, isDir
	}
	return name[:i], name[i+1:], isDir
}

// EmbedFileLess orders embed.FS entries in directory-grouped order matching
// upstream src/embed/embed.go so lookup() and readDir() binary search work.
func EmbedFileLess(x, y string) bool {
	xd, xe, _ := SplitEmbedPath(x)
	yd, ye, _ := SplitEmbedPath(y)
	return xd < yd || (xd == yd && xe < ye)
}

// ValidateEmbedPattern validates one //go:embed pattern according to Go's
// embed specification.
func ValidateEmbedPattern(pat string) error {
	_, _, err := validateEmbedPattern(pat)
	return err
}

// ParsePackageEmbeds extracts per-*types.Var //go:embed directives from a
// package's ASTs, enforcing Go specification rules and resolving matched files
// directly from each file's package directory.
func ParsePackageEmbeds(files []*ast.File, fset *token.FileSet, info *types.Info) (map[*types.Var]EmbedVarPlan, error) {
	if len(files) == 0 || fset == nil || info == nil {
		return nil, nil
	}
	ordered := make([]*ast.File, len(files))
	copy(ordered, files)
	sort.SliceStable(ordered, func(i, j int) bool {
		if ordered[i] == nil || ordered[j] == nil {
			return ordered[i] != nil
		}
		return fset.Position(ordered[i].Pos()).Filename < fset.Position(ordered[j].Pos()).Filename
	})

	var result map[*types.Var]EmbedVarPlan
	for _, file := range ordered {
		if file == nil || len(file.Comments) == 0 {
			continue
		}
		filePos := fset.Position(file.Pos())
		pkgDir := filepath.Dir(filePos.Filename)
		importsEmbed := fileImportsEmbed(file)

		for declIdx, decl := range file.Decls {
			gen, ok := decl.(*ast.GenDecl)
			if !ok || gen.Tok != token.VAR {
				continue
			}
			prevEnd := file.Name.End()
			if declIdx > 0 {
				prevEnd = file.Decls[declIdx-1].End()
			}
			if gen.Lparen == token.NoPos {
				directives, dirPos := collectEmbedDirectivesBetween(file, fset, prevEnd, gen.Pos())
				if len(directives) == 0 {
					continue
				}
				if !importsEmbed {
					return nil, embedSourceError(fset, dirPos, `//go:embed requires importing "embed"`)
				}
				if len(gen.Specs) != 1 {
					return nil, embedSourceError(fset, dirPos, "//go:embed cannot apply to multiple vars")
				}
				vs, ok := gen.Specs[0].(*ast.ValueSpec)
				if !ok {
					return nil, embedSourceError(fset, dirPos, "//go:embed must apply to a var declaration")
				}
				plan, err := buildEmbedVarPlan(fset, info, pkgDir, vs, directives, dirPos)
				if err != nil {
					return nil, err
				}
				if result == nil {
					result = make(map[*types.Var]EmbedVarPlan)
				}
				result[plan.Obj] = plan
				continue
			}

			// Grouped var ( ... ) declaration.
			if headerDirs, headerPos := collectEmbedDirectivesBetween(file, fset, prevEnd, gen.Pos()); len(headerDirs) > 0 {
				return nil, embedSourceError(fset, headerPos, "//go:embed cannot apply to a var block")
			}
			for specIdx, spec := range gen.Specs {
				vs, ok := spec.(*ast.ValueSpec)
				if !ok {
					continue
				}
				specPrevEnd := gen.Lparen
				if specIdx > 0 {
					specPrevEnd = gen.Specs[specIdx-1].End()
				}
				directives, dirPos := collectEmbedDirectivesBetween(file, fset, specPrevEnd, vs.Pos())
				if len(directives) == 0 {
					continue
				}
				if !importsEmbed {
					return nil, embedSourceError(fset, dirPos, `//go:embed requires importing "embed"`)
				}
				plan, err := buildEmbedVarPlan(fset, info, pkgDir, vs, directives, dirPos)
				if err != nil {
					return nil, err
				}
				if result == nil {
					result = make(map[*types.Var]EmbedVarPlan)
				}
				result[plan.Obj] = plan
			}
		}
	}
	return result, nil
}

func embedSourceError(fset *token.FileSet, pos token.Pos, message string) error {
	err := &diag.Error{
		Pos:       pos,
		Operation: "ruraq",
		Message:   message,
		Phase:     diag.Load,
		Code:      "invalid-directive",
	}
	if pos != token.NoPos && fset != nil {
		err.Position = fset.Position(pos)
	}
	return err
}

func fileImportsEmbed(file *ast.File) bool {
	for _, imp := range file.Imports {
		if imp == nil || imp.Path == nil {
			continue
		}
		if unquoted, err := strconv.Unquote(imp.Path.Value); err == nil && unquoted == "embed" {
			return true
		}
	}
	return false
}

func isGoEmbedComment(text string) bool {
	if !strings.HasPrefix(text, "//go:embed") {
		return false
	}
	if len(text) == len("//go:embed") {
		return true
	}
	next := text[len("//go:embed")]
	return next == ' ' || next == '\t'
}

// collectEmbedDirectivesBetween returns all //go:embed comment lines appearing
// between afterPos and targetPos with only blank lines and // line comments
// intervening (rejecting /* */ block comments between directive and var).
func collectEmbedDirectivesBetween(file *ast.File, fset *token.FileSet, afterPos, targetPos token.Pos) ([]string, token.Pos) {
	if file == nil || fset == nil || !targetPos.IsValid() {
		return nil, token.NoPos
	}
	var dirs []string
	var firstPos token.Pos
	afterLine := 0
	if afterPos.IsValid() {
		afterLine = fset.Position(afterPos).Line
	}
	targetLine := fset.Position(targetPos).Line
	for _, cg := range file.Comments {
		if cg == nil {
			continue
		}
		for _, c := range cg.List {
			if c == nil || c.Pos() <= afterPos || c.End() > targetPos {
				continue
			}
			cLine := fset.Position(c.Pos()).Line
			if cLine <= afterLine || cLine >= targetLine {
				continue
			}
			if strings.HasPrefix(c.Text, "/*") {
				// A block comment between a directive and the var breaks attachment.
				dirs = nil
				firstPos = token.NoPos
				continue
			}
			if isGoEmbedComment(c.Text) {
				if !firstPos.IsValid() {
					firstPos = c.Pos()
				}
				dirs = append(dirs, c.Text)
			}
		}
	}
	return dirs, firstPos
}

func buildEmbedVarPlan(fset *token.FileSet, info *types.Info, pkgDir string, vs *ast.ValueSpec, directives []string, dirPos token.Pos) (EmbedVarPlan, error) {
	if len(vs.Names) != 1 {
		return EmbedVarPlan{}, embedSourceError(fset, dirPos, "//go:embed cannot apply to multiple vars")
	}
	if len(vs.Values) != 0 {
		return EmbedVarPlan{}, embedSourceError(fset, dirPos, "//go:embed cannot apply to var with initializer")
	}
	obj, ok := info.Defs[vs.Names[0]].(*types.Var)
	if !ok || obj == nil {
		return EmbedVarPlan{}, embedSourceError(fset, dirPos, "//go:embed target is not a package variable")
	}
	kind := classifyEmbedVarKind(obj.Type())
	if kind == EmbedNone {
		return EmbedVarPlan{}, embedSourceError(fset, dirPos, diag.Errorf("//go:embed cannot apply to var of type %s", obj.Type()).Error())
	}
	var patterns []string
	for _, line := range directives {
		linePats, err := parseEmbedDirectivePatterns(line)
		if err != nil {
			return EmbedVarPlan{}, embedSourceError(fset, dirPos, err.Error())
		}
		patterns = append(patterns, linePats...)
	}
	entries, err := resolveEmbedPatterns(pkgDir, patterns, kind)
	if err != nil {
		return EmbedVarPlan{}, embedSourceError(fset, dirPos, err.Error())
	}
	return EmbedVarPlan{
		Obj:     obj,
		Kind:    kind,
		Entries: entries,
	}, nil
}

func isEmbedFSType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "embed" && named.Obj().Name() == "FS"
}

func classifyEmbedVarKind(typ types.Type) EmbedKind {
	if typ == nil {
		return EmbedNone
	}
	if isEmbedFSType(typ) {
		return EmbedFS
	}
	if basic, ok := typ.Underlying().(*types.Basic); ok && basic.Info()&types.IsString != 0 {
		return EmbedString
	}
	if slice, ok := typ.Underlying().(*types.Slice); ok {
		if basic, ok := slice.Elem().Underlying().(*types.Basic); ok && basic.Kind() == types.Uint8 {
			return EmbedBytes
		}
	}
	return EmbedNone
}

func parseEmbedDirectivePatterns(line string) ([]string, error) {
	rest := strings.TrimSpace(strings.TrimPrefix(line, "//go:embed"))
	if rest == "" {
		return nil, diag.Errorf("invalid //go:embed directive: missing pattern")
	}
	var pats []string
	for len(rest) > 0 {
		rest = strings.TrimLeft(rest, " \t")
		if len(rest) == 0 {
			break
		}
		switch rest[0] {
		case '"':
			end := 1
			escaped := false
			for end < len(rest) {
				if escaped {
					escaped = false
					end++
					continue
				}
				if rest[end] == '\\' {
					escaped = true
					end++
					continue
				}
				if rest[end] == '"' {
					end++
					break
				}
				end++
			}
			unq, err := strconv.Unquote(rest[:end])
			if err != nil {
				return nil, diag.Errorf("invalid quoted //go:embed pattern: %v", err)
			}
			pats = append(pats, unq)
			rest = rest[end:]
		case '`':
			end := strings.IndexByte(rest[1:], '`')
			if end < 0 {
				return nil, diag.Errorf("unterminated raw //go:embed pattern")
			}
			pats = append(pats, rest[1:1+end])
			rest = rest[2+end:]
		default:
			end := 0
			for end < len(rest) && rest[end] != ' ' && rest[end] != '\t' {
				if rest[end] == '"' || rest[end] == '`' {
					return nil, diag.Errorf("unexpected quote in //go:embed pattern %q", rest)
				}
				end++
			}
			pats = append(pats, rest[:end])
			rest = rest[end:]
		}
	}
	if len(pats) == 0 {
		return nil, diag.Errorf("invalid //go:embed directive: missing pattern")
	}
	return pats, nil
}

func validateEmbedPattern(raw string) (pat string, includeHidden bool, err error) {
	pat = raw
	if strings.HasPrefix(pat, "all:") {
		includeHidden = true
		pat = pat[len("all:"):]
	}
	if pat == "" {
		return "", false, diag.Errorf("pattern %s: empty embed pattern", raw)
	}
	if strings.HasPrefix(pat, "/") || strings.HasSuffix(pat, "/") {
		return "", false, diag.Errorf("pattern %s: invalid pattern syntax", raw)
	}
	if strings.ContainsRune(pat, '\\') {
		return "", false, diag.Errorf("pattern %s: invalid pattern syntax", raw)
	}
	for _, seg := range strings.Split(pat, "/") {
		if seg == "" || seg == "." || seg == ".." {
			return "", false, diag.Errorf("pattern %s: invalid pattern syntax", raw)
		}
		if seg == ".git" || seg == "vendor" {
			return "", false, diag.Errorf("pattern %s: cannot embed %s", raw, seg)
		}
	}
	if _, matchErr := path.Match(pat, ""); matchErr != nil {
		return "", false, diag.Errorf("pattern %s: %v", raw, matchErr)
	}
	return pat, includeHidden, nil
}

func validateEmbedRelPath(pkgDir, rel string) error {
	if rel == "" || strings.HasPrefix(rel, "/") || strings.HasPrefix(rel, "..") {
		return diag.Errorf("invalid embed path %q", rel)
	}
	parts := strings.Split(rel, "/")
	cur := pkgDir
	for i, part := range parts {
		if part == "" || part == "." || part == ".." {
			return diag.Errorf("invalid embed path %q", rel)
		}
		if part == ".git" || part == "vendor" {
			return diag.Errorf("cannot embed %s in %q", part, rel)
		}
		cur = filepath.Join(cur, part)
		fi, err := os.Lstat(cur)
		if err != nil {
			return err
		}
		if fi.Mode()&os.ModeSymlink != 0 {
			return diag.Errorf("cannot embed irregular file %s (symlink)", rel)
		}
		if fi.IsDir() && i < len(parts) {
			if _, modErr := os.Lstat(filepath.Join(cur, "go.mod")); modErr == nil {
				return diag.Errorf("cannot embed directory %s: contains nested go.mod", rel)
			}
		}
	}
	return nil
}

func resolveEmbedPatterns(pkgDir string, patterns []string, kind EmbedKind) ([]EmbedEntry, error) {
	byName := make(map[string]EmbedEntry)
	for _, raw := range patterns {
		pat, includeHidden, err := validateEmbedPattern(raw)
		if err != nil {
			return nil, err
		}
		matches, err := filepath.Glob(filepath.Join(pkgDir, filepath.FromSlash(pat)))
		if err != nil {
			return nil, diag.Errorf("pattern %s: %v", raw, err)
		}
		sort.Strings(matches)
		matchedFiles := 0
		for _, abs := range matches {
			relOS, err := filepath.Rel(pkgDir, abs)
			if err != nil {
				return nil, diag.Errorf("pattern %s: %v", raw, err)
			}
			rel := filepath.ToSlash(relOS)
			if err := validateEmbedRelPath(pkgDir, rel); err != nil {
				return nil, diag.Errorf("pattern %s: %v", raw, err)
			}
			fi, err := os.Lstat(abs)
			if err != nil {
				return nil, diag.Errorf("pattern %s: %v", raw, err)
			}
			if fi.Mode().IsRegular() {
				data, err := os.ReadFile(abs)
				if err != nil {
					return nil, diag.Errorf("pattern %s: %v", raw, err)
				}
				sum := sha256.Sum256(data)
				var h [16]byte
				copy(h[:], sum[:16])
				byName[rel] = EmbedEntry{Name: rel, Data: data, Hash: h}
				matchedFiles++
				continue
			}
			if fi.IsDir() {
				if kind != EmbedFS {
					return nil, diag.Errorf("pattern %s: cannot embed directory %s into non-embed.FS variable", raw, rel)
				}
				n, err := walkEmbedDir(pkgDir, rel, includeHidden, byName)
				if err != nil {
					return nil, diag.Errorf("pattern %s: %v", raw, err)
				}
				matchedFiles += n
				continue
			}
			return nil, diag.Errorf("pattern %s: cannot embed irregular file %s", raw, rel)
		}
		if matchedFiles == 0 {
			return nil, diag.Errorf("pattern %s: no matching files found", raw)
		}
	}
	if len(byName) == 0 {
		return nil, diag.Errorf("//go:embed matched no files")
	}
	if kind == EmbedString || kind == EmbedBytes {
		if len(byName) != 1 {
			return nil, diag.Errorf("//go:embed matched %d files; string and []byte require exactly 1 file", len(byName))
		}
		for _, e := range byName {
			if e.Data == nil {
				return nil, diag.Errorf("//go:embed matched directory %s; string and []byte require a regular file", e.Name)
			}
			return []EmbedEntry{e}, nil
		}
	}
	// Synthesize missing ancestor directories (never "./") for embed.FS.
	var names []string
	for name := range byName {
		names = append(names, name)
	}
	for _, name := range names {
		dir := path.Dir(name)
		for dir != "." && dir != "/" {
			dirKey := dir + "/"
			if _, exists := byName[dirKey]; !exists {
				byName[dirKey] = EmbedEntry{Name: dirKey}
			}
			dir = path.Dir(dir)
		}
	}
	entries := make([]EmbedEntry, 0, len(byName))
	for _, e := range byName {
		entries = append(entries, e)
	}
	sort.Slice(entries, func(i, j int) bool {
		return EmbedFileLess(entries[i].Name, entries[j].Name)
	})
	return entries, nil
}

func walkEmbedDir(pkgDir, relDir string, includeHidden bool, byName map[string]EmbedEntry) (int, error) {
	absDir := filepath.Join(pkgDir, filepath.FromSlash(relDir))
	if _, modErr := os.Lstat(filepath.Join(absDir, "go.mod")); modErr == nil {
		return 0, diag.Errorf("cannot embed directory %s: contains nested go.mod", relDir)
	}
	dirEntries, err := os.ReadDir(absDir)
	if err != nil {
		return 0, err
	}
	count := 0
	for _, de := range dirEntries {
		name := de.Name()
		if name == ".git" || name == "vendor" {
			continue
		}
		if !includeHidden && (strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_")) {
			continue
		}
		childRel := relDir + "/" + name
		childAbs := filepath.Join(absDir, name)
		fi, err := os.Lstat(childAbs)
		if err != nil {
			return 0, err
		}
		if fi.Mode()&os.ModeSymlink != 0 {
			return 0, diag.Errorf("cannot embed irregular file %s (symlink)", childRel)
		}
		if fi.IsDir() {
			n, err := walkEmbedDir(pkgDir, childRel, includeHidden, byName)
			if err != nil {
				return 0, err
			}
			count += n
			continue
		}
		if !fi.Mode().IsRegular() {
			return 0, diag.Errorf("cannot embed irregular file %s", childRel)
		}
		data, err := os.ReadFile(childAbs)
		if err != nil {
			return 0, err
		}
		sum := sha256.Sum256(data)
		var h [16]byte
		copy(h[:], sum[:16])
		byName[childRel] = EmbedEntry{Name: childRel, Data: data, Hash: h}
		count++
	}
	return count, nil
}

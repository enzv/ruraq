// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package loader

import (
	"crypto/sha256"
	"errors"
	"fmt"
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
	"ruraq.dev/internal/mir"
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
type EmbedEntry = mir.EmbedEntry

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

// StructOpsTableBinding records a //ruraq:structopstable directive on a
// package-level variable declaration.
type StructOpsTableBinding struct {
	VarObj  *types.Var
	BTFType string
	Decl    *ast.ValueSpec
	Pos     token.Pos
}

// SectionDirective records a raw //ruraq:section directive attached to a function.
type SectionDirective struct {
	Func    *types.Func
	Section string
	Pos     token.Pos
}

// ExportDirective records a raw //ruraq:export directive attached to a function.
type ExportDirective struct {
	Func   *types.Func
	Symbol string
	Pos    token.Pos
}

// KfuncDirective records a raw //ruraq:kfunc directive attached to a function.
type KfuncDirective struct {
	Func    *types.Func
	Decl    *ast.FuncDecl
	Symbol  string
	ArgPos  token.Pos
	Pos     token.Pos
}

// RawDirectives holds all syntax- and type-validated //ruraq:* directives
// extracted from a Go package's ASTs before contract resolution.
type RawDirectives struct {
	Sections        []SectionDirective
	Exports         map[*types.Func]ExportDirective
	Kfuncs          []KfuncDirective
	StructOpsTables map[string]StructOpsTableBinding
	MapDirectives   map[*types.Var]mir.MapDirectiveBinding
}

// IsValidDirectiveName reports whether name is a syntactically valid //ruraq:<name>.
func IsValidDirectiveName(name string) bool {
	if name == "" {
		return false
	}
	for index := 0; index < len(name); index++ {
		c := name[index]
		if index == 0 {
			if c < 'a' || c > 'z' {
				return false
			}
			continue
		}
		if (c < 'a' || c > 'z') && (c < '0' || c > '9') {
			return false
		}
	}
	return true
}

// ValidateDirectiveToken validates one directive argument token.
func ValidateDirectiveToken(arg string, allowWildcard, allowPath bool) error {
	if arg == "" {
		return diag.Errorf("directive argument must not be empty")
	}
	if len(arg) > 256 {
		return diag.Errorf("directive argument exceeds maximum length")
	}
	if strings.ContainsAny(arg, "\x00\r\n") {
		return diag.Errorf("directive argument contains invalid control character")
	}
	if !allowPath && strings.ContainsRune(arg, '/') {
		return diag.Errorf("directive argument %q must not contain '/'", arg)
	}
	if !allowWildcard && strings.ContainsAny(arg, "*?[]") {
		return diag.Errorf("directive argument %q must not contain wildcards", arg)
	}
	return nil
}

// IsValidKfuncSymbol reports whether symbol is a valid C identifier for a kernel kfunc.
func IsValidKfuncSymbol(symbol string) bool {
	if symbol == "" {
		return false
	}
	for i := 0; i < len(symbol); i++ {
		c := symbol[i]
		isLetter := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
		isDigit := c >= '0' && c <= '9'
		if i == 0 && !isLetter {
			return false
		}
		if !isLetter && !isDigit {
			return false
		}
	}
	return true
}

// IsCanonicalIntrinsicStubBody reports whether body is a single
// panic(errIntrinsic) or panic("ruraq: ...") statement.
func IsCanonicalIntrinsicStubBody(body *ast.BlockStmt) bool {
	if body == nil || len(body.List) != 1 {
		return false
	}
	exprStmt, ok := body.List[0].(*ast.ExprStmt)
	if !ok {
		return false
	}
	call, ok := exprStmt.X.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return false
	}
	ident, ok := call.Fun.(*ast.Ident)
	if !ok || ident.Name != "panic" {
		return false
	}
	if argIdent, ok := call.Args[0].(*ast.Ident); ok && argIdent.Name == "errIntrinsic" {
		return true
	}
	lit, ok := call.Args[0].(*ast.BasicLit)
	if !ok || lit.Kind != token.STRING {
		return false
	}
	return strings.HasPrefix(lit.Value, `"ruraq: `)
}

func directiveSourceError(fset *token.FileSet, pos token.Pos, message string) error {
	err := &diag.Error{Pos: pos, Operation: "ruraq", Message: message}
	if pos != token.NoPos && fset != nil {
		err.Position = fset.Position(pos)
	}
	return err
}

func wrapDirectiveSourceError(fset *token.FileSet, pos token.Pos, cause error) error {
	if cause == nil {
		return nil
	}
	var diagErr *diag.Error
	if errors.As(cause, &diagErr) {
		if diagErr.Pos == token.NoPos && pos != token.NoPos {
			diagErr.Pos = pos
		}
		if diagErr.Position.Filename == "" && pos != token.NoPos && fset != nil {
			diagErr.Position = fset.Position(pos)
		}
		return diagErr
	}
	err := &diag.Error{Pos: pos, Operation: "ruraq", Message: cause.Error(), Cause: cause}
	if pos != token.NoPos && fset != nil {
		err.Position = fset.Position(pos)
	}
	return err
}

func isEmptyStructType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	st, ok := types.Unalias(typ).Underlying().(*types.Struct)
	return ok && st.NumFields() == 0
}

func isNetInterfaceType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net" && named.Obj().Name() == "Interface"
}

func isNetConnType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net" && named.Obj().Name() == "Conn"
}

func isNetipPrefixType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	named, ok := types.Unalias(typ).(*types.Named)
	return ok && named.Obj() != nil && named.Obj().Pkg() != nil &&
		named.Obj().Pkg().Path() == "net/netip" && named.Obj().Name() == "Prefix"
}

func isKernelTaskPointerType(typ types.Type, ruraqPackagePath string) bool {
	return mir.IsNamedPointerType(typ, ruraqPackagePath, "Task")
}

// ParseRawDirectives parses all //ruraq:* AST directives from a package's files.
func ParseRawDirectives(files []*ast.File, fset *token.FileSet, typesInfo *types.Info, pkgTypes *types.Package, sourcePackagePath string) (RawDirectives, error) {
	result := RawDirectives{
		Exports:         make(map[*types.Func]ExportDirective),
		StructOpsTables: make(map[string]StructOpsTableBinding),
		MapDirectives:   make(map[*types.Var]mir.MapDirectiveBinding),
	}
	if fset == nil || typesInfo == nil {
		return result, nil
	}

	seenSections := make(map[*types.Func]bool)
	seenExports := make(map[string]token.Pos)
	seenKfuncs := make(map[string]*types.Func)
	seenKfuncFuncs := make(map[*types.Func]bool)

	for _, file := range files {
		filename := fset.Position(file.Pos()).Filename
		if filepath.Base(filename) == "zbpf.go" {
			continue
		}
		docOwners := make(map[*ast.CommentGroup]ast.Decl)
		varSpecOwners := make(map[*ast.CommentGroup]*ast.ValueSpec)
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Doc != nil {
					docOwners[d.Doc] = d
				}
			case *ast.GenDecl:
				if d.Doc != nil {
					docOwners[d.Doc] = d
				}
				if d.Tok == token.VAR && d.Lparen.IsValid() {
					for _, spec := range d.Specs {
						if vs, ok := spec.(*ast.ValueSpec); ok && vs.Doc != nil {
							varSpecOwners[vs.Doc] = vs
						}
					}
				}
			}
		}

		for _, group := range file.Comments {
			for _, comment := range group.List {
				text := comment.Text
				dir, ok := ast.ParseDirective(comment.Slash, text)
				if !ok {
					if strings.HasPrefix(text, "//ruraq:") {
						return result, directiveSourceError(fset, comment.Slash, "malformed ruraq directive")
					}
					continue
				}
				if dir.Tool != "ruraq" {
					continue
				}
				if !IsValidDirectiveName(dir.Name) {
					return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("unknown ruraq directive %q", dir.Name))
				}
				args, err := dir.ParseArgs()
				if err != nil {
					return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("malformed ruraq:%s directive: %v", dir.Name, err))
				}

				if dir.Name == "map" {
					binding, err := parseMapDirective(fset, typesInfo, pkgTypes, group, comment.Slash, args, docOwners, varSpecOwners, sourcePackagePath)
					if err != nil {
						return result, err
					}
					if _, exists := result.MapDirectives[binding.VarObj]; exists {
						return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("duplicate ruraq:map directive on %s", binding.VarObj.Name()))
					}
					result.MapDirectives[binding.VarObj] = binding
					continue
				}

				owner, attached := docOwners[group]
				if !attached {
					return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("ruraq:%s directive must immediately precede a package-level declaration", dir.Name))
				}

				if dir.Name == "structopstable" {
					genDecl, isGen := owner.(*ast.GenDecl)
					if !isGen || genDecl.Tok != token.VAR || len(genDecl.Specs) != 1 {
						return result, directiveSourceError(fset, comment.Slash, "ruraq:structopstable must precede a single package-level var declaration")
					}
					valueSpec, isVal := genDecl.Specs[0].(*ast.ValueSpec)
					if !isVal || len(valueSpec.Names) != 1 || valueSpec.Names[0].Name == "_" {
						return result, directiveSourceError(fset, comment.Slash, "ruraq:structopstable must precede a single named package-level var declaration")
					}
					if len(args) != 1 {
						return result, directiveSourceError(fset, comment.Slash, "ruraq:structopstable requires exactly one BTF struct type name")
					}
					if err := ValidateDirectiveToken(args[0].Arg, false, false); err != nil {
						return result, wrapDirectiveSourceError(fset, args[0].Pos, err)
					}
					varObj, ok := typesInfo.Defs[valueSpec.Names[0]].(*types.Var)
					if !ok {
						return result, directiveSourceError(fset, valueSpec.Pos(), "ruraq:structopstable target is not a package variable")
					}
					if _, exists := result.StructOpsTables[varObj.Name()]; exists {
						return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("duplicate ruraq:structopstable directive on %s", varObj.Name()))
					}
					result.StructOpsTables[varObj.Name()] = StructOpsTableBinding{
						VarObj:  varObj,
						BTFType: args[0].Arg,
						Decl:    valueSpec,
						Pos:     comment.Slash,
					}
					continue
				}

				if dir.Name == "section" {
					if len(args) != 1 {
						return result, wrapDirectiveSourceError(fset, comment.Slash,
							diag.Errorf("//ruraq:section requires exactly one ELF section name"))
					}
					funcDecl, isFunc := owner.(*ast.FuncDecl)
					if !isFunc {
						return result, wrapDirectiveSourceError(fset, comment.Slash,
							diag.Errorf("//ruraq:section may only be applied to function declarations"))
					}
					if funcDecl.Recv != nil || funcDecl.Body == nil || funcDecl.Type.TypeParams != nil && funcDecl.Type.TypeParams.NumFields() != 0 {
						return result, wrapDirectiveSourceError(fset, comment.Slash,
							diag.Errorf("//ruraq:section must precede a non-generic package-level function with a body"))
					}
					funcObj, ok := typesInfo.Defs[funcDecl.Name].(*types.Func)
					if !ok || funcObj.Pkg() != pkgTypes {
						return result, wrapDirectiveSourceError(fset, funcDecl.Pos(),
							diag.Errorf("//ruraq:section target is not a package-level function"))
					}
					if seenSections[funcObj] {
						return result, wrapDirectiveSourceError(fset, comment.Slash,
							diag.Errorf("multiple //ruraq:section directives on %s", funcObj.Name()))
					}
					if _, exists := result.Exports[funcObj]; exists {
						return result, wrapDirectiveSourceError(fset, comment.Slash,
							diag.Errorf("%s cannot have both ruraq:export and an execution contract", funcObj.Name()))
					}
					seenSections[funcObj] = true
					result.Sections = append(result.Sections, SectionDirective{
						Func:    funcObj,
						Section: args[0].Arg,
						Pos:     comment.Slash,
					})
					continue
				}

				funcDecl, isFunc := owner.(*ast.FuncDecl)
				if !isFunc || funcDecl.Recv != nil || funcDecl.Body == nil || (funcDecl.Type.TypeParams != nil && funcDecl.Type.TypeParams.NumFields() != 0) {
					return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("ruraq:%s must precede a non-generic package-level function with a body", dir.Name))
				}
				funcObj, ok := typesInfo.Defs[funcDecl.Name].(*types.Func)
				if !ok || funcObj.Pkg() != pkgTypes {
					return result, directiveSourceError(fset, funcDecl.Pos(), fmt.Sprintf("ruraq:%s target is not a package-level function", dir.Name))
				}

				if dir.Name == "kfunc" {
					if len(args) != 1 {
						return result, directiveSourceError(fset, comment.Slash, "ruraq:kfunc requires exactly one external kernel symbol")
					}
					symbol := args[0].Arg
					if err := ValidateDirectiveToken(symbol, false, false); err != nil {
						return result, wrapDirectiveSourceError(fset, args[0].Pos, err)
					}
					if !IsValidKfuncSymbol(symbol) {
						return result, directiveSourceError(fset, args[0].Pos, fmt.Sprintf("ruraq:kfunc %q is not a valid kernel symbol identifier", symbol))
					}
					sig, _ := funcObj.Type().(*types.Signature)
					if sig == nil || sig.Variadic() {
						return result, directiveSourceError(fset, funcDecl.Pos(), fmt.Sprintf("ruraq:kfunc %s must have a non-variadic signature", funcObj.Name()))
					}
					if !IsCanonicalIntrinsicStubBody(funcDecl.Body) {
						return result, directiveSourceError(fset, funcDecl.Body.Pos(), fmt.Sprintf("ruraq:kfunc %s must have a canonical intrinsic panic stub body", funcObj.Name()))
					}
					if seenSections[funcObj] {
						return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("%s cannot have both an execution contract and ruraq:kfunc", funcObj.Name()))
					}
					if _, hasExport := result.Exports[funcObj]; hasExport {
						return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("%s cannot have both ruraq:export and ruraq:kfunc", funcObj.Name()))
					}
					if seenKfuncFuncs[funcObj] {
						return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("duplicate ruraq:kfunc directive on %s", funcObj.Name()))
					}
					if prev, dupSym := seenKfuncs[symbol]; dupSym && prev != funcObj {
						return result, directiveSourceError(fset, args[0].Pos, fmt.Sprintf("ruraq:kfunc %s is already bound to %s", symbol, prev.Name()))
					}
					seenKfuncs[symbol] = funcObj
					seenKfuncFuncs[funcObj] = true
					result.Kfuncs = append(result.Kfuncs, KfuncDirective{
						Func:   funcObj,
						Decl:   funcDecl,
						Symbol: symbol,
						ArgPos: args[0].Pos,
						Pos:    comment.Slash,
					})
					continue
				}

				if dir.Name == "export" {
					if seenKfuncFuncs[funcObj] {
						return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("%s cannot have both ruraq:kfunc and ruraq:export", funcObj.Name()))
					}
					if len(args) > 1 {
						return result, directiveSourceError(fset, comment.Slash, "ruraq:export accepts at most one symbol name")
					}
					symbol := funcObj.Name()
					symbolPos := comment.Slash
					if len(args) == 1 {
						symbol = args[0].Arg
						symbolPos = args[0].Pos
					}
					if err := ValidateDirectiveToken(symbol, false, false); err != nil {
						return result, wrapDirectiveSourceError(fset, symbolPos, err)
					}
					if !IsValidKfuncSymbol(symbol) {
						return result, directiveSourceError(fset, symbolPos, fmt.Sprintf("ruraq:export %q is not a valid BPF symbol identifier", symbol))
					}
					if seenSections[funcObj] {
						return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("%s cannot have both an execution contract and ruraq:export", funcObj.Name()))
					}
					if _, dup := result.Exports[funcObj]; dup {
						return result, directiveSourceError(fset, comment.Slash, fmt.Sprintf("duplicate ruraq:export directive on %s", funcObj.Name()))
					}
					if _, dupSym := seenExports[symbol]; dupSym {
						return result, directiveSourceError(fset, symbolPos, fmt.Sprintf("duplicate exported BPF symbol %q", symbol))
					}
					seenExports[symbol] = symbolPos
					result.Exports[funcObj] = ExportDirective{Func: funcObj, Symbol: symbol, Pos: comment.Slash}
					continue
				}

				return result, wrapDirectiveSourceError(fset, comment.Slash,
					diag.Errorf("unknown ruraq directive %q", dir.Name))
			}
		}
	}

	return result, nil
}

func parseMapDirective(
	fset *token.FileSet,
	typesInfo *types.Info,
	pkgTypes *types.Package,
	group *ast.CommentGroup,
	pos token.Pos,
	args []ast.DirectiveArg,
	docOwners map[*ast.CommentGroup]ast.Decl,
	varSpecOwners map[*ast.CommentGroup]*ast.ValueSpec,
	ruraqPackagePath string,
) (mir.MapDirectiveBinding, error) {
	var valueSpec *ast.ValueSpec
	if vs, ok := varSpecOwners[group]; ok {
		valueSpec = vs
	} else if owner, attached := docOwners[group]; attached {
		genDecl, isGen := owner.(*ast.GenDecl)
		if !isGen || genDecl.Tok != token.VAR || genDecl.Lparen.IsValid() || len(genDecl.Specs) != 1 {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map must immediately precede a single package-level var declaration")
		}
		vs, isVal := genDecl.Specs[0].(*ast.ValueSpec)
		if !isVal {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map must immediately precede a single package-level var declaration")
		}
		valueSpec = vs
	} else {
		return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map must immediately precede a single package-level var declaration")
	}
	if len(valueSpec.Names) != 1 || valueSpec.Names[0].Name == "_" {
		return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map must immediately precede a single named package-level var declaration")
	}
	varObj, ok := typesInfo.Defs[valueSpec.Names[0]].(*types.Var)
	if !ok || varObj.Pkg() != pkgTypes {
		return mir.MapDirectiveBinding{}, directiveSourceError(fset, valueSpec.Pos(), "ruraq:map target is not a package-level variable")
	}
	if len(args) == 0 {
		return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map requires a comma-separated option list (lru, percpu, queue, perf, bloom, pin)")
	}
	rawParts := make([]string, 0, len(args))
	for index, arg := range args {
		if arg.Arg == "" {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map requires a comma-separated option list (lru, percpu, queue, perf, bloom, pin)")
		}
		if index > 0 && !strings.HasSuffix(args[index-1].Arg, ",") && !strings.HasPrefix(arg.Arg, ",") {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map requires a comma-separated option list (lru, percpu, queue, perf, bloom, pin)")
		}
		rawParts = append(rawParts, arg.Arg)
	}
	binding := mir.MapDirectiveBinding{VarObj: varObj, Pos: pos}
	for _, tokenStr := range strings.Split(strings.Join(rawParts, ""), ",") {
		switch {
		case tokenStr == "lru":
			if binding.LRU {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map contains duplicate option \"lru\"")
			}
			binding.LRU = true
		case tokenStr == "percpu":
			if binding.PerCPU {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map contains duplicate option \"percpu\"")
			}
			binding.PerCPU = true
		case tokenStr == "queue":
			if binding.Queue {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map contains duplicate option \"queue\"")
			}
			binding.Queue = true
		case tokenStr == "perf":
			if binding.Perf {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map contains duplicate option \"perf\"")
			}
			binding.Perf = true
		case tokenStr == "bloom":
			if binding.Bloom {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map contains duplicate option \"bloom\"")
			}
			binding.Bloom = true
		case tokenStr == "pin":
			if binding.Pin {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map contains duplicate option \"pin\"")
			}
			binding.Pin = true
		case strings.HasPrefix(tokenStr, "max="):
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map max=<N> is not supported; declare capacity in Go syntax with make(..., N) or [N]T")
		default:
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, fmt.Sprintf("ruraq:map unknown or unsupported option %q", tokenStr))
		}
	}

	hasVariant := binding.LRU || binding.PerCPU || binding.Queue || binding.Perf || binding.Bloom

	// Validate option compatibility against the variable's declared Go type.
	typ := types.Unalias(varObj.Type())
	switch u := typ.(type) {
	case *types.Map:
		if binding.Queue || binding.Perf {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map queue and perf are only valid on channel declarations")
		}
		if binding.Bloom {
			if binding.LRU || binding.PerCPU {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map bloom cannot be combined with lru or percpu")
			}
			if !isEmptyStructType(u.Elem()) {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map bloom requires a set map type map[V]struct{}")
			}
		}
		if hasVariant {
			if isKernelTaskPointerType(u.Key(), ruraqPackagePath) {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map options are not supported on task storage maps")
			}
			if isNetipPrefixType(u.Key()) {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map options are not supported on LPM trie maps")
			}
			if isNetInterfaceType(u.Elem()) || isNetConnType(u.Elem()) {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map options are not supported on redirection maps")
			}
			if _, isInnerMap := types.Unalias(u.Elem()).(*types.Map); isInnerMap {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map options are not supported on hash-of-maps")
			}
		}
	case *types.Array:
		if u.Len() <= 0 {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map requires a positive-length array")
		}
		if binding.LRU || binding.Queue || binding.Perf || binding.Bloom {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map only percpu is supported on array maps")
		}
		elem := types.Unalias(u.Elem())
		isSpecialArray := false
		if _, isSig := elem.(*types.Signature); isSig {
			isSpecialArray = true
			if hasVariant {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map options are not supported on program arrays")
			}
		}
		if _, isMap := elem.(*types.Map); isMap {
			isSpecialArray = true
			if hasVariant {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map options are not supported on array-of-maps")
			}
		}
		if isNetInterfaceType(elem) || isNetConnType(elem) {
			isSpecialArray = true
			if hasVariant {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map options are not supported on redirection arrays")
			}
		}
		if !isSpecialArray && len(valueSpec.Values) != 0 {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map cannot be applied to initialized array variables")
		}
	case *types.Chan:
		if binding.LRU || binding.PerCPU || binding.Bloom {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map lru, percpu, and bloom are not supported on channels")
		}
		if binding.Queue && binding.Perf {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map queue and perf cannot be combined")
		}
		if u.Dir() == types.RecvOnly {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map cannot be used on receive-only channels")
		}
	case *types.Slice:
		if !isStackMakeSliceValueSpec(valueSpec, typesInfo) {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, fmt.Sprintf("ruraq:map is only valid on native Go map, array, or channel declarations (got %s)", varObj.Type()))
		}
		if hasVariant {
			return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, "ruraq:map options are not supported on stack maps")
		}
	default:
		if named, ok := typ.(*types.Named); ok && isNamedRuraqMapType(named, ruraqPackagePath) {
			if hasVariant {
				return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, fmt.Sprintf("ruraq:map options are not supported on %s maps", named.Obj().Name()))
			}
			return binding, nil
		}
		return mir.MapDirectiveBinding{}, directiveSourceError(fset, pos, fmt.Sprintf("ruraq:map is only valid on native Go map, array, or channel declarations (got %s)", varObj.Type()))
	}
	return binding, nil
}

func isNamedRuraqMapType(named *types.Named, ruraqPackagePath string) bool {
	if named == nil || named.Obj() == nil || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != ruraqPackagePath {
		return false
	}
	switch named.Obj().Name() {
	case "CPUMap", "XSKMap", "Arena", "Kptr":
		return true
	default:
		return false
	}
}

func isStackMakeSliceValueSpec(vs *ast.ValueSpec, info *types.Info) bool {
	if vs == nil || info == nil || len(vs.Values) != 1 {
		return false
	}
	call, ok := ast.Unparen(vs.Values[0]).(*ast.CallExpr)
	if !ok || len(call.Args) != 3 {
		return false
	}
	id, ok := call.Fun.(*ast.Ident)
	if !ok || info.Uses[id] != types.Universe.Lookup("make") {
		return false
	}
	lenVal := info.Types[call.Args[1]].Value
	capVal := info.Types[call.Args[2]].Value
	if lenVal == nil || capVal == nil {
		return false
	}
	return lenVal.ExactString() == "0" && capVal.ExactString() != "0" && !strings.HasPrefix(capVal.ExactString(), "-")
}

// CollectPackageMapDirectives extracts all //ruraq:map directives from a package's ASTs.
func CollectPackageMapDirectives(files []*ast.File, fset *token.FileSet, typesInfo *types.Info, pkgTypes *types.Package, ruraqPackagePath string) (map[*types.Var]mir.MapDirectiveBinding, error) {
	result := make(map[*types.Var]mir.MapDirectiveBinding)
	if fset == nil || typesInfo == nil {
		return result, nil
	}
	for _, file := range files {
		filename := fset.Position(file.Pos()).Filename
		if filepath.Base(filename) == "zbpf.go" {
			continue
		}
		docOwners := make(map[*ast.CommentGroup]ast.Decl)
		varSpecOwners := make(map[*ast.CommentGroup]*ast.ValueSpec)
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Doc != nil {
					docOwners[d.Doc] = d
				}
			case *ast.GenDecl:
				if d.Doc != nil {
					docOwners[d.Doc] = d
				}
				if d.Tok == token.VAR && d.Lparen.IsValid() {
					for _, spec := range d.Specs {
						if vs, ok := spec.(*ast.ValueSpec); ok && vs.Doc != nil {
							varSpecOwners[vs.Doc] = vs
						}
					}
				}
			}
		}
		for _, group := range file.Comments {
			for _, comment := range group.List {
				dir, ok := ast.ParseDirective(comment.Slash, comment.Text)
				if !ok || dir.Tool != "ruraq" || dir.Name != "map" {
					continue
				}
				args, err := dir.ParseArgs()
				if err != nil {
					return nil, directiveSourceError(fset, comment.Slash, fmt.Sprintf("malformed ruraq:map directive: %v", err))
				}
				binding, err := parseMapDirective(fset, typesInfo, pkgTypes, group, comment.Slash, args, docOwners, varSpecOwners, ruraqPackagePath)
				if err != nil {
					return nil, err
				}
				if _, exists := result[binding.VarObj]; exists {
					return nil, directiveSourceError(fset, comment.Slash, fmt.Sprintf("duplicate ruraq:map directive on %s", binding.VarObj.Name()))
				}
				result[binding.VarObj] = binding
			}
		}
	}
	return result, nil
}

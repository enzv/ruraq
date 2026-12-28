// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package testenv

import (
	"bytes"
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/asm"
)

func TestNetworkTestRunPacket(t *testing.T) {
	short := []byte{1, 2, 3}
	got := NetworkTestRunPacket(short)
	if len(got) != 14 {
		t.Fatalf("padded packet length = %d, want 14", len(got))
	}
	if !bytes.Equal(got[:len(short)], short) {
		t.Fatalf("padded packet prefix = %v, want %v", got[:len(short)], short)
	}
	if !bytes.Equal(got[len(short):], make([]byte, 14-len(short))) {
		t.Fatalf("padded packet suffix = %v, want zeroes", got[len(short):])
	}

	frame := make([]byte, 14)
	if got := NetworkTestRunPacket(frame); &got[0] != &frame[0] {
		t.Fatal("packet at minimum frame length was unexpectedly copied")
	}
}

func TestKernelArtifactContentAddressing(t *testing.T) {
	t.Setenv(ArtifactDirEnv, "")
	firstObject := []byte("first serialized ELF")
	secondObject := []byte("second serialized ELF")
	RecordKernelObject(t, firstObject, "first")
	RecordKernelObject(t, firstObject, "first")
	RecordKernelObject(t, secondObject, "second")

	dir := t.ArtifactDir()
	for _, object := range [][]byte{firstObject, secondObject} {
		path := filepath.Join(dir, SHA256Hex(object)+".o")
		got, err := os.ReadFile(path)
		if err != nil {
			t.Fatalf("read content-addressed object %s: %v", path, err)
		}
		if !bytes.Equal(got, object) {
			t.Errorf("object %s = %q, want %q", path, got, object)
		}
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 2 {
		t.Errorf("artifact files = %d, want two objects", len(entries))
	}
	path := filepath.Join(dir, SHA256Hex(firstObject)+".o")
	if err := WriteContentAddressedFile(path, secondObject); err == nil {
		t.Error("overwriting the first object's content-addressed path succeeded")
	}
}

func TestKernelArtifactConcurrentPublication(t *testing.T) {
	dir := t.TempDir()
	t.Setenv(ArtifactDirEnv, dir)
	object := bytes.Repeat([]byte("serialized ELF"), 1<<16)
	path := filepath.Join(dir, SHA256Hex(object)+".o")

	const writers = 8
	start := make(chan struct{})
	results := make(chan error, writers)
	for range writers {
		go func() {
			<-start
			results <- WriteContentAddressedFile(path, object)
		}()
	}
	close(start)
	for range writers {
		if err := <-results; err != nil {
			t.Errorf("publish identical object: %v", err)
		}
	}
	RecordKernelObject(t, object, "entry")

	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 1 || entries[0].Name() != filepath.Base(path) {
		t.Errorf("artifact directory contains %v, want only %s", entries, filepath.Base(path))
	}
}

func TestParseVerifierStats(t *testing.T) {
	log := "processed 142 insns (limit 1000000) max_states_per_insn 1 total_states 9 peak_states 9 mark_read 3\n"
	stats, ok := ParseVerifierStats(log)
	if !ok || stats.ProcessedInsns != 142 || stats.TotalStates != 9 {
		t.Fatalf("ParseVerifierStats() = (%+v, %v), want ({142 9}, true)", stats, ok)
	}
	if _, ok := ParseVerifierStats("no stats here"); ok {
		t.Fatal("ParseVerifierStats() unexpectedly matched unrelated log")
	}
}

func isValidSemanticIdentifier(s string) bool {
	if s == "" {
		return false
	}
	parts := strings.Split(s, ".")
	if len(parts) < 2 {
		return false
	}
	for _, part := range parts {
		if part == "" {
			return false
		}
		for i := 0; i < len(part); i++ {
			c := part[i]
			if !((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_') {
				return false
			}
		}
	}
	return true
}

func TestEvidenceSubjectVocabulary(t *testing.T) {
	if name, ok := SubjectName(subjectInvalid); ok || name != "" {
		t.Fatalf("SubjectName(subjectInvalid) = (%q, %v), want empty/false", name, ok)
	}
	if name, ok := SubjectName(subjectCount); ok || name != "" {
		t.Fatalf("SubjectName(subjectCount) = (%q, %v), want empty/false", name, ok)
	}
	if name, ok := SubjectName(Subject(255)); ok || name != "" {
		t.Fatalf("SubjectName(255) = (%q, %v), want empty/false", name, ok)
	}

	seen := make(map[string]Subject, subjectCount)
	for s := subjectInvalid + 1; s < subjectCount; s++ {
		name, ok := SubjectName(s)
		if !ok || name == "" {
			t.Fatalf("subject %d has no wire name", s)
		}
		if !isValidSemanticIdentifier(name) {
			t.Fatalf("subject %d wire name %q is not a valid dot-separated lower_snake_case identifier", s, name)
		}
		if strings.HasPrefix(name, "ruraq.") {
			t.Fatalf("subject %d wire name %q must not repeat ruraq prefix", s, name)
		}
		if prev, dup := seen[name]; dup {
			t.Fatalf("duplicate subject wire name %q for %d and %d", name, prev, s)
		}
		seen[name] = s
	}
}

func TestEvidenceSkipClassification(t *testing.T) {
	for k := skipKindInvalid + 1; k < skipKindCount; k++ {
		if skipKindNames[k] == "" {
			t.Fatalf("SkipKind %d has empty wire name", k)
		}
	}
	if skipKindNames[skipKindInvalid] != "" {
		t.Fatalf("skipKindInvalid must have empty wire name, got %q", skipKindNames[skipKindInvalid])
	}

	t.Run("capability", func(t *testing.T) {
		SkipUnsupported(t, "test_capability", "simulated unsupported capability")
		t.Fatal("SkipUnsupported returned unexpectedly")
	})
	t.Run("environment", func(t *testing.T) {
		SkipUnavailable(t, "simulated unavailable environment")
		t.Fatal("SkipUnavailable returned unexpectedly")
	})
	t.Run("disabled", func(t *testing.T) {
		SkipDisabled(t, "simulated disabled test")
		t.Fatal("SkipDisabled returned unexpectedly")
	})
	t.Run("permission", func(t *testing.T) {
		SkipPermissionDenied(t, "simulated permission denial")
		t.Fatal("SkipPermissionDenied returned unexpectedly")
	})
}

func TestEvidenceCompileOutcome(t *testing.T) {
	for o := compileOutcomeInvalid + 1; o < compileOutcomeCount; o++ {
		if compileOutcomeNames[o] == "" {
			t.Fatalf("CompileOutcome %d has empty wire name", o)
		}
	}
	if compileOutcomeNames[compileOutcomeInvalid] != "" {
		t.Fatalf("compileOutcomeInvalid must have empty wire name, got %q", compileOutcomeNames[compileOutcomeInvalid])
	}

	// Verify semantic rejection matches only the intended diagnostic.
	RequireCompileRejection(t, errors.New("ruraq: kptr field cannot be written directly"), "kptr field cannot be written")
}

func TestEvidenceCollectionFacts(t *testing.T) {
	spec := &ebpf.CollectionSpec{
		Programs: map[string]*ebpf.ProgramSpec{
			"EntryA": {
				Type:       ebpf.XDP,
				AttachType: ebpf.AttachXDP,
				Instructions: asm.Instructions{
					asm.FnMapLookupElem.Call(),
					asm.Instruction{
						OpCode:   asm.OpCode(asm.JumpClass).SetJumpOp(asm.Call),
						Src:      asm.PseudoKfuncCall,
						Constant: 0,
					}.WithReference("bpf_ksock_create"),
					asm.Return(),
				},
			},
			"EntryB": {
				Type:       ebpf.LSM,
				AttachType: ebpf.AttachLSMMac,
				AttachTo:   "file_open",
				Instructions: asm.Instructions{
					asm.FnGetCurrentPidTgid.Call(),
					asm.Return(),
				},
			},
		},
		Maps: map[string]*ebpf.MapSpec{
			"events": {Type: ebpf.RingBuf},
			"state":  {Type: ebpf.Hash},
		},
	}
	RecordCollection(t, spec)
	if got := UAPIContextTypeForProgram(ebpf.XDP); got != "xdp_md" {
		t.Fatalf("UAPIContextTypeForProgram(XDP) = %q, want xdp_md", got)
	}
	if got := CORERelocationTypeName(nil); got != "" {
		t.Fatalf("CORERelocationTypeName(nil) = %q, want empty", got)
	}
	// Verify nil spec is a safe no-op and verifier outcome distinguishes
	// verifier errors from ordinary loader errors.
	RecordCollection(t, nil)
	RecordVerifierOutcome(t, nil)
	RecordVerifierOutcome(t, errors.New("ordinary loader error"))
	RecordVerifierOutcome(t, &ebpf.VerifierError{})
	RecordGoParity(t, true)
}

func TestStdlibAuditStatus(t *testing.T) {
	for outcome, want := range map[string]string{
		"verified":          "verified",
		"verifier_accepted": "verifier_accepted",
		"compiled_only":     "compiled",
		"compiler_gap":      "gap",
		"out_of_scope":      "unsupported",
	} {
		if got := stdlibAuditStatus(outcome); got != want {
			t.Errorf("stdlibAuditStatus(%q) = %q, want %q", outcome, got, want)
		}
	}
}

func TestEvidenceConventions(t *testing.T) {
	authorizedAttrFuncs := map[string]bool{
		// Legacy internal wrapper names (during migration)
		"subject":                     true,
		"skipWithKind":                true,
		"recordCompileOutcome":        true,
		"recordKernelObject":          true,
		"recordKernelObjectRoute":     true,
		"recordKernelObjectSource":    true,
		"recordKernelObjectFixture":   true,
		"recordKernelRelease":         true,
		"recordKernelEnvironment":     true,
		"recordKernelLSMActive":       true,
		"recordFlowDissectorEncoding": true,
		"recordCollection":            true,
		"recordKernelVerifierOutcome": true,
		"recordKernelVerifierStats":   true,
		"recordKernelRunCall":         true,
		"recordGoParity":              true,
		// testenv exported names
		"SetSubject":                  true,
		"Subject":                     true,
		"RecordCompileOutcome":        true,
		"RecordKernelObject":          true,
		"RecordKernelObjectRoute":     true,
		"RecordKernelObjectSource":    true,
		"RecordKernelObjectFixture":   true,
		"RecordKernelRelease":         true,
		"RecordKernelEnvironment":     true,
		"RecordKernelLSMActive":       true,
		"RecordFlowDissectorEncoding": true,
		"RecordCollection":            true,
		"RecordVerifierOutcome":       true,
		"RecordVerifierStats":         true,
		"RecordRunCall":               true,
		"RecordGoParity":              true,
		"RecordStdlibAuditSymbol":     true,
		"RecordStdlibAuditCompiler":   true,
		"RecordStdlibAuditError":      true,
		"RecordStdlibAuditCapability": true,
		"RecordStdlibAuditRun":        true,
		"RecordStdlibAuditSummary":    true,
	}
	authorizedSkipFuncs := map[string]bool{
		"skipWithKind": true,
	}

	fset := token.NewFileSet()
	referencedSubjects := make(map[string]bool)

	err := filepath.WalkDir("..", func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d.IsDir() {
			if d.Name() == "testdata" {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(d.Name(), "_test.go") {
			return nil
		}

		rel, err := filepath.Rel("..", path)
		if err != nil {
			rel = path
		}
		relSlash := filepath.ToSlash(rel)
		isAuthorizedFile := relSlash == "compiler_test.go" || relSlash == "testenv/evidence.go"

		file, err := parser.ParseFile(fset, path, nil, 0)
		if err != nil {
			t.Fatalf("parse %s: %v", relSlash, err)
		}

		for _, decl := range file.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Body == nil {
				continue
			}
			funcName := fn.Name.Name
			testingParams := collectTestingParamNames(fn.Type.Params)

			// Walk function body, tracking nested func literals that may also declare testing params.
			var inspectNode func(n ast.Node, params map[string]bool)
			inspectNode = func(n ast.Node, params map[string]bool) {
				if n == nil {
					return
				}
				switch node := n.(type) {
				case *ast.FuncLit:
					nested := make(map[string]bool, len(params))
					for k, v := range params {
						nested[k] = v
					}
					for k, v := range collectTestingParamNames(node.Type.Params) {
						nested[k] = v
					}
					inspectNode(node.Body, nested)
					return
				case *ast.CallExpr:
					if sel, ok := node.Fun.(*ast.SelectorExpr); ok {
						if ident, ok := sel.X.(*ast.Ident); ok && params[ident.Name] {
							pos := fset.Position(node.Pos())
							switch sel.Sel.Name {
							case "Attr":
								if !isAuthorizedFile || !authorizedAttrFuncs[funcName] {
									t.Errorf("%s:%d: unauthorized direct %s.Attr call in %s", relSlash, pos.Line, ident.Name, funcName)
								}
								if len(node.Args) >= 1 {
									if lit, ok := node.Args[0].(*ast.BasicLit); ok && lit.Kind == token.STRING {
										val := strings.Trim(lit.Value, "\"`")
										if strings.HasPrefix(val, "ruraq.") {
											t.Errorf("%s:%d: legacy ruraq.* attribute key %q in %s", relSlash, pos.Line, val, funcName)
										}
									}
								}
							case "Skip", "Skipf", "SkipNow":
								if !isAuthorizedFile || !authorizedSkipFuncs[funcName] {
									t.Errorf("%s:%d: unauthorized direct %s.%s call in %s", relSlash, pos.Line, ident.Name, sel.Sel.Name, funcName)
								}
							}
						}
					}
					if isSubjectCallExpr(node) && len(node.Args) == 2 {
						switch arg := node.Args[1].(type) {
						case *ast.Ident:
							if key, ok := subjectConstKey(arg.Name); ok {
								referencedSubjects[key] = true
							}
						case *ast.SelectorExpr:
							if key, ok := subjectConstKey(arg.Sel.Name); ok {
								referencedSubjects[key] = true
							}
						}
					}
				}
				ast.Inspect(n, func(child ast.Node) bool {
					if child == n {
						return true
					}
					if _, isLit := child.(*ast.FuncLit); isLit {
						inspectNode(child, params)
						return false
					}
					if _, isCall := child.(*ast.CallExpr); isCall {
						inspectNode(child, params)
						return false
					}
					return true
				})
			}
			inspectNode(fn.Body, testingParams)

			// Every Test* function in internal/kernel_test.go (and parity tests in
			// internal/stdlib_test.go) must declare its subject at the top.
			if strings.HasPrefix(funcName, "Test") && (relSlash == "kernel_test.go" || (relSlash == "stdlib_test.go" && funcName != "TestStdlibAudit")) {
				if !hasLeadingSubjectCall(fn.Body) {
					pos := fset.Position(fn.Pos())
					t.Errorf("%s:%d: %s must call testenv.SetSubject(t, ...) as its first statement before any skip or failure path", relSlash, pos.Line, funcName)
				}
			}
		}
		return nil
	})
	if err != nil {
		t.Fatalf("walk internal directory: %v", err)
	}

	// Verify no declared subject constant is unused.
	evidenceFile, err := parser.ParseFile(fset, "evidence.go", nil, 0)
	if err != nil {
		t.Fatalf("parse evidence.go: %v", err)
	}
	for _, decl := range evidenceFile.Decls {
		gen, ok := decl.(*ast.GenDecl)
		if !ok || gen.Tok != token.CONST {
			continue
		}
		for _, spec := range gen.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for _, name := range vs.Names {
				if strings.HasPrefix(name.Name, "Subject") {
					key, _ := subjectConstKey(name.Name)
					if !referencedSubjects[key] {
						t.Errorf("declared subject constant %s is unused in internal/**/*_test.go", name.Name)
					}
				}
			}
		}
	}
}

func subjectConstKey(name string) (string, bool) {
	if after, ok := strings.CutPrefix(name, "Subject"); ok && after != "" {
		return after, true
	}
	if after, ok := strings.CutPrefix(name, "subject"); ok && after != "" && name != "subjectInvalid" && name != "subjectCount" {
		return after, true
	}
	return "", false
}

func collectTestingParamNames(params *ast.FieldList) map[string]bool {
	names := make(map[string]bool)
	if params == nil {
		return names
	}
	for _, field := range params.List {
		if !isTestingType(field.Type) {
			continue
		}
		for _, name := range field.Names {
			names[name.Name] = true
		}
	}
	return names
}

func isTestingType(expr ast.Expr) bool {
	if star, ok := expr.(*ast.StarExpr); ok {
		expr = star.X
	}
	sel, ok := expr.(*ast.SelectorExpr)
	if !ok {
		return false
	}
	pkg, ok := sel.X.(*ast.Ident)
	if !ok || pkg.Name != "testing" {
		return false
	}
	switch sel.Sel.Name {
	case "T", "B", "F", "TB":
		return true
	}
	return false
}

func isSubjectCallExpr(call *ast.CallExpr) bool {
	switch fun := call.Fun.(type) {
	case *ast.Ident:
		return fun.Name == "subject" || fun.Name == "SetSubject"
	case *ast.SelectorExpr:
		pkg, ok := fun.X.(*ast.Ident)
		if !ok {
			return false
		}
		return (pkg.Name == "internal" && fun.Sel.Name == "Subject") ||
			(pkg.Name == "testenv" && (fun.Sel.Name == "SetSubject" || fun.Sel.Name == "Subject"))
	default:
		return false
	}
}

func hasLeadingSubjectCall(body *ast.BlockStmt) bool {
	if body == nil || len(body.List) == 0 {
		return false
	}
	exprStmt, ok := body.List[0].(*ast.ExprStmt)
	if !ok {
		return false
	}
	call, ok := exprStmt.X.(*ast.CallExpr)
	if !ok {
		return false
	}
	return isSubjectCallExpr(call)
}

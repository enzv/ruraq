//go:build ignore

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// mkalldocs generates documentation from Go sources.
package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/doc/comment"
	"go/format"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"

	compiler "ruraq.dev/internal"
)

const modulePath = "ruraq.dev"

func docPackagePath(name string) (string, bool) {
	paths := map[string]string{
		"atomic":  "sync/atomic",
		"bytes":   "bytes",
		"ebpf":    "github.com/cilium/ebpf",
		"errors":  "errors",
		"io":      "io",
		"net":     "net",
		"netip":   "net/netip",
		"ruraq":   modulePath,
		"os":      "os",
		"rand":    "math/rand/v2",
		"runtime": "runtime",
		"slog":    "log/slog",
		"sync":    "sync",
		"syscall": "syscall",
		"time":    "time",
		"unix":    "golang.org/x/sys/unix",
	}
	path, ok := paths[name]
	return path, ok
}

type specSource struct {
	File           string
	Headings       []string
	PromoteHeading bool
}

type specSection struct {
	ID      string       `json:"id"`
	Title   string       `json:"title"`
	Sources []specSource `json:"-"`
}

type renderedSpecSection struct {
	ID    string `json:"id"`
	Title string `json:"title"`
	Body  string `json:"body"`
}

type specTOCEntry struct {
	ID    string `json:"id"`
	Title string `json:"title"`
	Level int    `json:"level"`
}

type specLimit struct {
	Key         string `json:"key"`
	Name        string `json:"name"`
	Value       int    `json:"value"`
	Unit        string `json:"unit,omitempty"`
	Description string `json:"description"`
}

var specSections = []specSection{
	{
		ID:    "Introduction",
		Title: "Introduction",
		Sources: []specSource{
			{File: "internal/doc.go", Headings: []string{"Introduction"}, PromoteHeading: true},
		},
	},
	{
		ID:    "Notation_and_conventions",
		Title: "Notation and conventions",
		Sources: []specSource{
			{File: "internal/doc.go", Headings: []string{"Notation and conventions"}, PromoteHeading: true},
		},
	},
	{
		ID:    "Compilation_model_and_diagnostics",
		Title: "Compilation model and diagnostics",
		Sources: []specSource{
			{File: "internal/compiler.go", Headings: []string{"Compilation model and reachability"}},
			{File: "internal/diag/diag.go"},
		},
	},
	{
		ID:    "Entry_points_and_execution_contracts",
		Title: "Entry points and execution contracts",
		Sources: []specSource{
			{
				File: "internal/compiler.go",
				Headings: []string{
					"Entry points and execution contracts",
					"Common entry contracts",
					"Raw syscall tracepoints",
					"BTF trampolines, extensions, LSM hooks, and struct_ops",
				},
				PromoteHeading: true,
			},
		},
	},
	{
		ID:    "Types_and_representation",
		Title: "Types and representation",
		Sources: []specSource{
			{
				File: "internal/check/semantic.go",
				Headings: []string{
					"Booleans and integers",
					"Floating-point values",
					"Arrays and structs",
					"Closed Go error and address subsets",
				},
			},
		},
	},
	{
		ID:    "Memory_regions_and_lifetimes",
		Title: "Memory regions and lifetimes",
		Sources: []specSource{
			{File: "internal/mir/region.go", PromoteHeading: true},
		},
	},
	{
		ID:    "Safety_proofs_and_static_analysis",
		Title: "Safety proofs and static analysis",
		Sources: []specSource{
			{File: "internal/check/analyzer.go", PromoteHeading: true},
		},
	},
	{
		ID:    "Expressions_operators_and_builtins",
		Title: "Expressions, operators, and built-ins",
		Sources: []specSource{
			{File: "internal/check/semantic.go", Headings: []string{"Operators and shifts"}},
			{File: "internal/bpf/builtin.go", Headings: []string{"Built-in functions"}},
		},
	},
	{
		ID:    "Statements_and_control_flow",
		Title: "Statements and control flow",
		Sources: []specSource{
			{File: "internal/check/loops.go"},
			{File: "internal/check/inline.go"},
			{File: "internal/bpf/unwind.go"},
		},
	},
	{
		ID:    "Standard_library_lowering",
		Title: "Standard library lowering",
		Sources: []specSource{
			{
				File:           "internal/bpf/builtin.go",
				Headings:       []string{"Standard library lowering", "Structured logging with log/slog"},
				PromoteHeading: true,
			},
		},
	},
	{
		ID:    "Variables_globals_and_maps",
		Title: "Variables, globals, and maps",
		Sources: []specSource{
			{File: "internal/loader/staticinit.go"},
			{File: "internal/check/mapplan.go"},
			{File: "internal/bpf/map.go"},
		},
	},
	{
		ID:    "Concurrency_timers_atomics_and_spin_locks",
		Title: "Concurrency, timers, atomics, and spin locks",
		Sources: []specSource{
			{File: "internal/check/conc.go"},
			{File: "internal/bpf/atomic.go"},
		},
	},
	{
		ID:    "Kernel_object_ownership_and_arenas",
		Title: "Kernel object ownership and arenas",
		Sources: []specSource{
			{File: "internal/check/kptr.go"},
		},
	},
	{
		ID:    "Calls_and_subprogram_ABI",
		Title: "Calls and subprogram ABI",
		Sources: []specSource{
			{File: "internal/loader/mirgen.go"},
			{File: "internal/mir/abi.go"},
		},
	},
	{
		ID:    "Target_BPF_ISA_ELF_and_BTF_CORE",
		Title: "Target BPF ISA, ELF, and BTF/CO-RE",
		Sources: []specSource{
			{File: "internal/mir/module.go"},
			{File: "internal/bpf/regalloc.go"},
			{File: "internal/obj/elf.go"},
			{File: "internal/obj/btf.go"},
		},
	},
	{
		ID:    "Kernel_helpers_and_kfuncs",
		Title: "Kernel helpers and kfuncs",
		Sources: []specSource{
			{File: "internal/bpf/intrinsic.go", PromoteHeading: true},
		},
	},
	{
		ID:    "Packages_and_Go_interoperability",
		Title: "Packages, artifacts, and Go interoperability",
		Sources: []specSource{
			{File: "cmd/ruraq/artifacts.go"},
			{File: "cmd/ruraq/bindings.go"},
			{File: "cmd/ruraq/bootstrap.go"},
		},
	},
	{
		ID:    "Implementation_restrictions",
		Title: "Implementation restrictions",
		Sources: []specSource{
			{File: "internal/check/budget.go", PromoteHeading: true},
		},
	},
}

func main() {
	if len(os.Args) > 1 && os.Args[1] == "-check-markdown" {
		cmdDir, err := os.Getwd()
		if err != nil {
			fmt.Fprintln(os.Stderr, "mkalldocs:", err)
			os.Exit(1)
		}
		root := filepath.Clean(filepath.Join(cmdDir, "../.."))
		if err := validateMarkdownGoBlocks(root, filepath.Join(root, "www")); err != nil {
			fmt.Fprintln(os.Stderr, "mkalldocs:", err)
			os.Exit(1)
		}
		return
	}
	if err := generate(); err != nil {
		fmt.Fprintln(os.Stderr, "mkalldocs:", err)
		os.Exit(1)
	}
}

func generate() error {
	cmdDir, err := os.Getwd()
	if err != nil {
		return err
	}
	root := filepath.Clean(filepath.Join(cmdDir, "../.."))
	www := filepath.Join(root, "www")
	dataDir := filepath.Join(www, "data", "docs")
	if err := os.MkdirAll(dataDir, 0o755); err != nil {
		return err
	}

	cli, err := generateCLI(cmdDir)
	if err != nil {
		return err
	}
	if err := validateRootDocs(root); err != nil {
		return err
	}
	sections, toc, err := renderSpecSections(root)
	if err != nil {
		return err
	}
	toc = append(toc,
		specTOCEntry{ID: "appendix", Title: "Appendix", Level: 2},
		specTOCEntry{ID: "diagnostics", Title: "Diagnostics", Level: 3},
	)
	contracts := compiler.ProgramContracts()
	kernelCalls := compiler.KernelCalls()
	diagnostics := compiler.Diagnostics()
	examples, err := extractExamples(root, www)
	if err != nil {
		return err
	}
	if err := validateMarkdownGoBlocks(root, www); err != nil {
		return err
	}
	if err := validateRefTableReferences(www); err != nil {
		return err
	}
	if err := validateNoGoInWWW(www); err != nil {
		return err
	}
	limits := []specLimit{
		{Key: "maxStackBytes", Name: "Stack frame size", Value: compiler.MaxStackBytes, Unit: "bytes", Description: "Maximum stack frame per BPF function"},
		{Key: "maxProgramInstructions", Name: "Program instructions", Value: compiler.MaxProgramInstructions, Unit: "insns", Description: "Maximum emitted BPF instructions per entry"},
		{Key: "maxCallDepth", Name: "Call depth", Value: compiler.MaxCallDepth, Unit: "frames", Description: "Maximum static subprogram call depth"},
		{Key: "maxFunctions", Name: "Reachable functions", Value: compiler.MaxFunctions, Unit: "functions", Description: "Maximum compiled subprograms per object"},
		{Key: "maxRecursionDepth", Name: "Recursion specializations", Value: compiler.MaxRecursionDepth, Unit: "steps", Description: "Maximum bounded recursion specialization depth"},
		{Key: "maxWorkqueueItems", Name: "Workqueue items", Value: compiler.MaxWorkqueueItems, Unit: "items", Description: "Maximum static asynchronous workqueue items"},
	}
	for name, data := range map[string]any{
		"spec.json":         map[string]any{"toc": toc, "sections": sections, "limits": limits},
		"contracts.json":    contracts,
		"kernel_calls.json": kernelCalls,
		"diagnostics.json":  diagnostics,
		"examples.json":     examples,
		"cli.json":          cli,
	} {
		if err := writeJSON(filepath.Join(dataDir, name), data); err != nil {
			return err
		}
	}
	return nil
}

func generateCLI(cmdDir string) (map[string]any, error) {
	usage, err := runHelp(cmdDir)
	if err != nil {
		return nil, err
	}
	commands := make([]map[string]string, 0, 4)
	var doc bytes.Buffer
	doc.WriteString("// SPDX-License-Identifier: Apache-2.0\n// Copyright Authors of Ruraq\n\n// Package main implements the ruraq compiler command.\n//\n// Usage\n//\n//\tgo tool ruraq <command> [arguments]\n\n")
	appendDocLines(&doc, usage)
	for _, name := range []string{"build", "list", "inspect", "verify"} {
		help, err := runHelp(cmdDir, name)
		if err != nil {
			return nil, err
		}
		commands = append(commands, map[string]string{"name": name, "help": help})
		doc.WriteString("// " + strings.ToUpper(name) + "\n//\n")
		appendDocLines(&doc, help)
	}
	doc.WriteString("package main\n")
	formatted, err := format.Source(doc.Bytes())
	if err != nil {
		return nil, fmt.Errorf("format generated CLI documentation: %w", err)
	}
	if err := writeIfChanged(filepath.Join(cmdDir, "doc.go"), formatted); err != nil {
		return nil, err
	}
	return map[string]any{"usage": usage, "commands": commands}, nil
}

func runHelp(dir string, command ...string) (string, error) {
	args := []string{"run", ".", "help"}
	args = append(args, command...)
	cmd := exec.Command("go", args...)
	cmd.Dir = dir
	var output bytes.Buffer
	cmd.Stdout = &output
	cmd.Stderr = &output
	if err := cmd.Run(); err != nil {
		return "", fmt.Errorf("run ruraq help %s: %w\n%s", strings.Join(command, " "), err, output.String())
	}
	return strings.TrimSpace(output.String()), nil
}

func appendDocLines(dst *bytes.Buffer, text string) {
	for _, line := range strings.Split(strings.TrimSpace(text), "\n") {
		if line == "" {
			dst.WriteString("//\n")
		} else {
			dst.WriteString("// " + line + "\n")
		}
	}
}

func validateRootDocs(root string) error {
	fset := token.NewFileSet()
	symbols := make(map[string]bool)
	methodSymbols := make(map[string]map[string]bool)
	embeddedTypes := make(map[string][]string)
	var failures []string
	requireDoc := func(position token.Position, kind, name string) {
		failures = append(failures, fmt.Sprintf("%s: exported %s %s has no Go doc comment", position, kind, name))
	}
	matches, err := filepath.Glob(filepath.Join(root, "*.go"))
	if err != nil {
		return err
	}
	sort.Strings(matches)
	var typeFiles []string
	for _, path := range matches {
		if strings.HasSuffix(path, "_test.go") {
			continue
		}
		typeFiles = append(typeFiles, filepath.Base(path))
	}
	files := make([]*ast.File, 0, len(typeFiles))
	for _, name := range typeFiles {
		file, err := parser.ParseFile(fset, filepath.Join(root, name), nil, parser.ParseComments)
		if err != nil {
			return err
		}
		if name == "doc.go" {
			if file.Doc == nil {
				failures = append(failures, "doc.go: missing package documentation comment")
			} else {
				for _, group := range file.Comments {
					if group == file.Doc || group.Pos() >= file.Package {
						continue
					}
					text := strings.TrimSpace(group.Text())
					if strings.HasPrefix(text, "SPDX-License-Identifier:") {
						continue
					}
					failures = append(failures, fmt.Sprintf("%s: detached package comment precedes package doc in doc.go", fset.Position(group.Pos())))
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
					requireDoc(fset.Position(decl.Pos()), "function", decl.Name.Name)
				}
				if decl.Recv == nil {
					symbols[decl.Name.Name] = true
				} else if receiver := receiverName(decl.Recv); receiver != "" {
					if methodSymbols[receiver] == nil {
						methodSymbols[receiver] = make(map[string]bool)
					}
					methodSymbols[receiver][decl.Name.Name] = true
				}
			case *ast.GenDecl:
				for _, spec := range decl.Specs {
					switch spec := spec.(type) {
					case *ast.TypeSpec:
						if structure, ok := spec.Type.(*ast.StructType); ok {
							for _, field := range structure.Fields.List {
								if len(field.Names) == 0 {
									if embedded := embeddedTypeName(field.Type); embedded != "" {
										embeddedTypes[spec.Name.Name] = append(embeddedTypes[spec.Name.Name], embedded)
									}
								}
							}
						}
						if spec.Name.IsExported() {
							symbols[spec.Name.Name] = true
							if spec.Doc == nil && decl.Doc == nil {
								requireDoc(fset.Position(spec.Pos()), "type", spec.Name.Name)
							}
						}
					case *ast.ValueSpec:
						for _, name := range spec.Names {
							if name.IsExported() {
								symbols[name.Name] = true
								if spec.Doc == nil && decl.Doc == nil {
									requireDoc(fset.Position(name.Pos()), "value", name.Name)
								}
							}
						}
					}
				}
			}
		}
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
	lookup := func(receiver, name string) bool {
		if receiver == "" {
			return symbols[name]
		}
		return hasMethod(receiver, name, make(map[string]bool))
	}
	missingLinks := make(map[string]bool)
	docParser := comment.Parser{
		LookupPackage: docPackagePath,
		LookupSym: func(receiver, name string) bool {
			ok := lookup(receiver, name)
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
		failures = append(failures, "unresolved root Go doc links: "+strings.Join(links, ", "))
	}
	if len(failures) > 0 {
		return errors.New(strings.Join(failures, "\n"))
	}
	return nil
}

func receiverName(field *ast.FieldList) string {
	if field == nil || len(field.List) == 0 {
		return ""
	}
	return embeddedTypeName(field.List[0].Type)
}

func embeddedTypeName(expression ast.Expr) string {
	switch expression := expression.(type) {
	case *ast.Ident:
		return expression.Name
	case *ast.StarExpr:
		return embeddedTypeName(expression.X)
	case *ast.SelectorExpr:
		return expression.Sel.Name
	case *ast.IndexExpr:
		return embeddedTypeName(expression.X)
	case *ast.IndexListExpr:
		return embeddedTypeName(expression.X)
	default:
		return ""
	}
}

type headingSlice struct {
	title  string
	blocks []comment.Block
}

func renderSpecSections(root string) ([]renderedSpecSection, []specTOCEntry, error) {
	internalSymbols := make(map[string]bool)
	internalMethods := make(map[string]map[string]bool)
	pkgDirs := []string{
		filepath.Join(root, "internal"),
		filepath.Join(root, "internal", "diag"),
		filepath.Join(root, "internal", "isa"),
		filepath.Join(root, "internal", "obj"),
		filepath.Join(root, "internal", "mir"),
		filepath.Join(root, "internal", "loader"),
		filepath.Join(root, "internal", "check"),
		filepath.Join(root, "internal", "bpf"),
	}
	for _, dir := range pkgDirs {
		if info, statErr := os.Stat(dir); statErr != nil || !info.IsDir() {
			continue
		}
		syms, meths, err := collectPackageSymbols(dir)
		if err != nil {
			return nil, nil, err
		}
		for name := range syms {
			internalSymbols[name] = true
		}
		for recv, mset := range meths {
			if internalMethods[recv] == nil {
				internalMethods[recv] = make(map[string]bool)
			}
			for m := range mset {
				internalMethods[recv][m] = true
			}
		}
	}
	docParser := comment.Parser{
		LookupPackage: docPackagePath,
		LookupSym: func(receiver, name string) bool {
			if receiver == "" {
				return internalSymbols[name]
			}
			return internalMethods[receiver][name]
		},
	}
	usedH3IDs := make(map[string]int)
	headingIDs := make(map[*comment.Heading]string)
	printer := comment.Printer{
		HeadingLevel: 3,
		DocLinkURL:   specDocLinkURL,
		HeadingID: func(h *comment.Heading) string {
			if id, ok := headingIDs[h]; ok {
				return id
			}
			return specAnchorID(headingText(h))
		},
	}

	// Parse and validate every referenced file once.
	parsedDocs := make(map[string]*comment.Doc)
	fileHeadings := make(map[string][]headingSlice)
	claimedHeadings := make(map[string]map[string]bool)

	for _, section := range specSections {
		for _, src := range section.Sources {
			if _, ok := parsedDocs[src.File]; ok {
				continue
			}
			path := filepath.Join(root, filepath.FromSlash(src.File))
			file, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.ParseComments|parser.PackageClauseOnly)
			if err != nil {
				return nil, nil, err
			}
			if file.Doc == nil {
				return nil, nil, fmt.Errorf("%s has no package documentation", src.File)
			}
			parsed := docParser.Parse(file.Doc.Text())
			if err := lintSpecDoc(src.File, parsed); err != nil {
				return nil, nil, err
			}
			parsedDocs[src.File] = parsed
			fileHeadings[src.File] = splitDocByHeading(parsed)
			claimedHeadings[src.File] = make(map[string]bool)
		}
	}

	sections := make([]renderedSpecSection, 0, len(specSections))
	toc := make([]specTOCEntry, 0, len(specSections)*3)

	for _, section := range specSections {
		toc = append(toc, specTOCEntry{ID: section.ID, Title: section.Title, Level: 2})
		var bodyParts []string

		for _, src := range section.Sources {
			slices := fileHeadings[src.File]
			var selected []headingSlice
			if len(src.Headings) == 0 {
				for _, s := range slices {
					if claimedHeadings[src.File][s.title] {
						return nil, nil, fmt.Errorf("%s: heading %q claimed more than once", src.File, s.title)
					}
					claimedHeadings[src.File][s.title] = true
					selected = append(selected, s)
				}
			} else {
				byTitle := make(map[string]headingSlice, len(slices))
				for _, s := range slices {
					byTitle[s.title] = s
				}
				for _, want := range src.Headings {
					s, ok := byTitle[want]
					if !ok {
						return nil, nil, fmt.Errorf("%s: heading %q not found", src.File, want)
					}
					if claimedHeadings[src.File][want] {
						return nil, nil, fmt.Errorf("%s: heading %q claimed more than once", src.File, want)
					}
					claimedHeadings[src.File][want] = true
					selected = append(selected, s)
				}
			}

			var blocks []comment.Block
			for i, s := range selected {
				promote := src.PromoteHeading && i == 0 && len(s.blocks) > 0
				if promote {
					blocks = append(blocks, s.blocks[1:]...)
				} else {
					blocks = append(blocks, s.blocks...)
					slug := uniqueSlug(specAnchorID(s.title), usedH3IDs)
					if h, ok := s.blocks[0].(*comment.Heading); ok {
						headingIDs[h] = slug
					}
					toc = append(toc, specTOCEntry{ID: slug, Title: s.title, Level: 3})
				}
			}

			subDoc := &comment.Doc{Content: blocks}
			rendered := strings.TrimSpace(string(printer.Markdown(subDoc)))
			for _, line := range strings.Split(rendered, "\n") {
				if strings.HasPrefix(line, "### ") && strings.Contains(line, `\[`) {
					return nil, nil, fmt.Errorf("%s: heading contains escaped bracket: %s", src.File, line)
				}
			}
			if rendered != "" {
				bodyParts = append(bodyParts, rendered)
			}
		}

		sections = append(sections, renderedSpecSection{
			ID:    section.ID,
			Title: section.Title,
			Body:  strings.Join(bodyParts, "\n\n"),
		})
		if section.ID == "Entry_points_and_execution_contracts" {
			toc = append(toc,
				specTOCEntry{ID: "Program_contracts", Title: "Program contracts", Level: 3},
			)
		}
		if section.ID == "Kernel_helpers_and_kfuncs" {
			toc = append(toc,
				specTOCEntry{ID: "Linux_BPF_helpers", Title: "Linux BPF helpers", Level: 3},
				specTOCEntry{ID: "Kernel_kfuncs", Title: "Kernel kfuncs", Level: 3},
			)
		}
	}

	// Ensure every heading in every referenced file was claimed.
	for file, slices := range fileHeadings {
		for _, s := range slices {
			if !claimedHeadings[file][s.title] {
				return nil, nil, fmt.Errorf("%s: heading %q is not assigned to any spec section", file, s.title)
			}
		}
	}

	return sections, toc, nil
}

func lintSpecDoc(file string, parsed *comment.Doc) error {
	if len(parsed.Content) == 0 {
		return fmt.Errorf("%s: package documentation is empty", file)
	}
	if _, ok := parsed.Content[0].(*comment.Heading); !ok {
		return fmt.Errorf("%s: spec file must begin with a heading", file)
	}
	for i, block := range parsed.Content {
		heading, isHeading := block.(*comment.Heading)
		if !isHeading {
			continue
		}
		if i+1 >= len(parsed.Content) {
			return fmt.Errorf("%s: empty trailing heading %q", file, headingText(heading))
		}
		if next, ok := parsed.Content[i+1].(*comment.Heading); ok {
			return fmt.Errorf("%s: empty consecutive headings %q followed by %q", file, headingText(heading), headingText(next))
		}
	}
	return nil
}

func splitDocByHeading(parsed *comment.Doc) []headingSlice {
	var slices []headingSlice
	for _, block := range parsed.Content {
		if h, ok := block.(*comment.Heading); ok {
			slices = append(slices, headingSlice{
				title:  headingText(h),
				blocks: []comment.Block{block},
			})
			continue
		}
		if len(slices) > 0 {
			slices[len(slices)-1].blocks = append(slices[len(slices)-1].blocks, block)
		}
	}
	return slices
}

func headingText(h *comment.Heading) string {
	var b strings.Builder
	for _, part := range h.Text {
		switch p := part.(type) {
		case comment.Plain:
			b.WriteString(string(p))
		case comment.Italic:
			b.WriteString(string(p))
		case *comment.Link:
			for _, t := range p.Text {
				if plain, ok := t.(comment.Plain); ok {
					b.WriteString(string(plain))
				}
			}
		case *comment.DocLink:
			for _, t := range p.Text {
				if plain, ok := t.(comment.Plain); ok {
					b.WriteString(string(plain))
				}
			}
		}
	}
	return strings.TrimSpace(b.String())
}

func specAnchorID(s string) string {
	var b strings.Builder
	prevUnderscore := false
	for _, r := range s {
		switch {
		case (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_':
			b.WriteRune(r)
			prevUnderscore = r == '_'
		case r == ' ' || r == '-' || r == '/':
			if !prevUnderscore && b.Len() > 0 {
				b.WriteByte('_')
				prevUnderscore = true
			}
		}
	}
	return strings.TrimRight(b.String(), "_")
}

func uniqueSlug(base string, seen map[string]int) string {
	n := seen[base]
	seen[base] = n + 1
	if n == 0 {
		return base
	}
	return fmt.Sprintf("%s-%d", base, n)
}

func validateRefTableReferences(www string) error {
	required := map[string]bool{
		"spec":        false,
		"diagnostics": false,
		"cli":         false,
	}
	err := filepath.WalkDir(filepath.Join(www, "content"), func(path string, entry fs.DirEntry, err error) error {
		if err != nil || entry.IsDir() || !strings.HasSuffix(path, ".md") {
			return err
		}
		contents, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		text := string(contents)
		for offset := 0; ; {
			start := strings.Index(text[offset:], `{{< ref-table "`)
			if start < 0 {
				break
			}
			start += offset + len(`{{< ref-table "`)
			end := strings.IndexByte(text[start:], '"')
			if end < 0 {
				return fmt.Errorf("%s: malformed ref-table shortcode", path)
			}
			name := text[start : start+end]
			if _, ok := required[name]; ok {
				required[name] = true
			}
			offset = start + end + 1
		}
		return nil
	})
	if err != nil {
		return err
	}
	var missing []string
	for name, used := range required {
		if !used {
			missing = append(missing, name)
		}
	}
	if len(missing) > 0 {
		sort.Strings(missing)
		return fmt.Errorf("orphan ref-table datasets not referenced in www/content: %s", strings.Join(missing, ", "))
	}
	return nil
}

func specDocLinkURL(link *comment.DocLink) string {
	if link.ImportPath == "" {
		fragment := link.Name
		if link.Recv != "" {
			fragment = link.Recv + "." + link.Name
		}
		return "https://pkg.go.dev/" + modulePath + "/internal#" + fragment
	}
	return link.DefaultURL("https://pkg.go.dev/")
}

func collectPackageSymbols(dir string) (map[string]bool, map[string]map[string]bool, error) {
	paths, err := filepath.Glob(filepath.Join(dir, "*.go"))
	if err != nil {
		return nil, nil, err
	}
	symbols := make(map[string]bool)
	methods := make(map[string]map[string]bool)
	fset := token.NewFileSet()
	for _, path := range paths {
		if strings.HasSuffix(path, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, path, nil, parser.ParseComments)
		if err != nil {
			return nil, nil, err
		}
		for _, declaration := range file.Decls {
			switch declaration := declaration.(type) {
			case *ast.FuncDecl:
				if !declaration.Name.IsExported() {
					continue
				}
				if declaration.Recv == nil {
					symbols[declaration.Name.Name] = true
					continue
				}
				receiver := receiverName(declaration.Recv)
				if receiver == "" {
					continue
				}
				if methods[receiver] == nil {
					methods[receiver] = make(map[string]bool)
				}
				methods[receiver][declaration.Name.Name] = true
			case *ast.GenDecl:
				for _, spec := range declaration.Specs {
					switch spec := spec.(type) {
					case *ast.TypeSpec:
						if spec.Name.IsExported() {
							symbols[spec.Name.Name] = true
						}
					case *ast.ValueSpec:
						for _, name := range spec.Names {
							if name.IsExported() {
								symbols[name.Name] = true
							}
						}
					}
				}
			}
		}
	}
	return symbols, methods, nil
}

func sourceDeclaration(fset *token.FileSet, contents []byte, declaration ast.Decl) (string, error) {
	start := declaration.Pos()
	if function, ok := declaration.(*ast.FuncDecl); ok && function.Doc != nil {
		start = function.Doc.Pos()
	} else if general, ok := declaration.(*ast.GenDecl); ok && general.Doc != nil {
		start = general.Doc.Pos()
	}
	file := fset.File(start)
	if file == nil {
		return "", errors.New("example declaration has no source file")
	}
	startOffset := file.Offset(start)
	endOffset := file.Offset(declaration.End())
	if startOffset < 0 || endOffset < startOffset || endOffset > len(contents) {
		return "", errors.New("example declaration has invalid source offsets")
	}
	formatted, err := format.Source(contents[startOffset:endOffset])
	if err != nil {
		return "", err
	}
	return string(formatted), nil
}

func validateNoGoInWWW(www string) error {
	return filepath.WalkDir(www, func(path string, entry fs.DirEntry, err error) error {
		if err != nil || entry.IsDir() {
			return err
		}
		if strings.HasSuffix(path, ".go") {
			return fmt.Errorf("www must not contain Go source: %s", path)
		}
		return nil
	})
}

func writeJSON(path string, value any) error {
	contents, err := json.MarshalIndent(value, "", "  ")
	if err != nil {
		return err
	}
	contents = append(contents, '\n')
	return writeIfChanged(path, contents)
}

func writeIfChanged(path string, contents []byte) error {
	old, err := os.ReadFile(path)
	if err == nil && bytes.Equal(old, contents) {
		return nil
	}
	if err != nil && !errors.Is(err, os.ErrNotExist) {
		return err
	}
	return os.WriteFile(path, contents, 0o644)
}

type exampleBlock struct {
	Kind   string `json:"kind"`
	HTML   string `json:"html,omitempty"`
	File   string `json:"file,omitempty"`
	Symbol string `json:"symbol,omitempty"`
	Code   string `json:"code,omitempty"`
}

type exampleFile struct {
	Name string `json:"name"`
	Code string `json:"code"`
}

type exampleProgram struct {
	Name         string `json:"name"`
	Type         string `json:"type"`
	Section      string `json:"section"`
	Instructions int    `json:"instructions"`
}

type exampleInfo struct {
	Slug              string           `json:"slug"`
	Title             string           `json:"title"`
	Summary           string           `json:"summary"`
	Programs          []exampleProgram `json:"programs"`
	Maps              []string         `json:"maps"`
	Features          []string         `json:"features"`
	TotalInstructions int              `json:"totalInstructions"`
	VerifiedKernels   []string         `json:"verifiedKernels,omitempty"`
	Blocks            []exampleBlock   `json:"blocks"`
	Files             []exampleFile    `json:"files"`
}

var exampleVerbPattern = regexp.MustCompile(`^[a-z]+$`)

func extractExamples(root, www string) (map[string]exampleInfo, error) {
	examplesDir := filepath.Join(root, "examples")
	entries, err := os.ReadDir(examplesDir)
	if errors.Is(err, os.ErrNotExist) {
		return map[string]exampleInfo{}, nil
	}
	if err != nil {
		return nil, err
	}

	var verbs []string
	for _, entry := range entries {
		if !entry.IsDir() || strings.HasPrefix(entry.Name(), ".") {
			continue
		}
		verbs = append(verbs, entry.Name())
	}
	sort.Strings(verbs)

	result := make(map[string]exampleInfo, len(verbs))
	featureMatrix := make(map[string]map[string]bool, len(verbs))
	for _, verb := range verbs {
		if !exampleVerbPattern.MatchString(verb) {
			return nil, fmt.Errorf("examples/%s: directory name must match ^[a-z]+$", verb)
		}
		dir := filepath.Join(examplesDir, verb)
		if err := validateExampleDirHygiene(verb, dir, www); err != nil {
			return nil, err
		}
		example, feats, err := buildExampleInfo(root, www, verb, dir)
		if err != nil {
			return nil, fmt.Errorf("extract example %s: %w", verb, err)
		}
		result[verb] = example
		featureMatrix[verb] = feats
	}

	if err := validateExampleOrthogonality(verbs, featureMatrix); err != nil {
		return nil, err
	}
	return result, nil
}

func validateExampleDirHygiene(verb, dir, www string) error {
	files, err := filepath.Glob(filepath.Join(dir, "*.go"))
	if err != nil {
		return err
	}
	fset := token.NewFileSet()
	for _, path := range files {
		base := filepath.Base(path)
		if base == "zbpf.go" {
			continue
		}
		f, err := parser.ParseFile(fset, path, nil, parser.ParseComments)
		if err != nil {
			return fmt.Errorf("parse %s: %w", path, err)
		}
		for _, imp := range f.Imports {
			importPath, err := strconv.Unquote(imp.Path.Value)
			if err != nil {
				continue
			}
			if importPath == "unsafe" || importPath == "C" {
				return fmt.Errorf("%s: forbidden import %q", path, importPath)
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
					return fmt.Errorf("%s: disallowed external import %q", path, importPath)
				}
			}
		}
		if !strings.HasSuffix(base, "_test.go") {
			var panicFound bool
			ast.Inspect(f, func(n ast.Node) bool {
				call, ok := n.(*ast.CallExpr)
				if !ok {
					return true
				}
				if id, ok := call.Fun.(*ast.Ident); ok && id.Name == "panic" {
					panicFound = true
					return false
				}
				return true
			})
			if panicFound {
				return fmt.Errorf("%s: panic() is forbidden in non-test example code", path)
			}
		}
	}
	pagePath := filepath.Join(www, "content", "examples", verb+".md")
	if _, err := os.Stat(pagePath); err != nil {
		return fmt.Errorf("examples/%s: missing site page %s", verb, pagePath)
	}
	return nil
}

func validateExampleOrthogonality(verbs []string, features map[string]map[string]bool) error {
	if len(verbs) < 2 {
		return nil
	}
	for _, verb := range verbs {
		own := features[verb]
		if len(own) == 0 {
			return fmt.Errorf("examples/%s: compiled package has no BPF features", verb)
		}
		others := make(map[string]bool)
		for _, other := range verbs {
			if other == verb {
				continue
			}
			for feat := range features[other] {
				others[feat] = true
			}
		}
		unique := false
		for feat := range own {
			if !others[feat] {
				unique = true
				break
			}
		}
		if !unique {
			ownList := make([]string, 0, len(own))
			for f := range own {
				ownList = append(ownList, f)
			}
			sort.Strings(ownList)
			return fmt.Errorf("examples/%s: not orthogonal (features %v are a subset of other examples)", verb, ownList)
		}
	}
	return nil
}

func buildExampleInfo(root, www, verb, dir string) (exampleInfo, map[string]bool, error) {
	docPath := filepath.Join(dir, "doc.go")
	fset := token.NewFileSet()
	docAST, err := parser.ParseFile(fset, docPath, nil, parser.ParseComments)
	if err != nil {
		return exampleInfo{}, nil, fmt.Errorf("parse %s: %w", docPath, err)
	}
	if docAST.Doc == nil || strings.TrimSpace(docAST.Doc.Text()) == "" {
		return exampleInfo{}, nil, fmt.Errorf("%s has no package doc comment", docPath)
	}

	rawDoc := docAST.Doc.Text()
	docParser := comment.Parser{
		LookupPackage: docPackagePath,
	}
	parsed := docParser.Parse(rawDoc)
	printer := &comment.Printer{
		DocLinkURL: func(link *comment.DocLink) string {
			base := "https://pkg.go.dev/" + link.ImportPath
			if link.Name == "" {
				return base
			}
			if link.Recv != "" {
				return base + "#" + link.Recv + "." + link.Name
			}
			return base + "#" + link.Name
		},
	}

	title := verb
	summary := ""
	var blocks []exampleBlock
	firstPara := true
	for _, blk := range parsed.Content {
		if p, ok := blk.(*comment.Paragraph); ok {
			var rawPara strings.Builder
			for _, t := range p.Text {
				if pl, ok := t.(comment.Plain); ok {
					rawPara.WriteString(string(pl))
				}
			}
			plain := strings.TrimSpace(rawPara.String())
			lines := strings.Split(plain, "\n")
			allSnippets := len(lines) > 0
			for _, ln := range lines {
				if !strings.HasPrefix(strings.TrimSpace(ln), "snippet ") {
					allSnippets = false
					break
				}
			}
			if allSnippets {
				// Group consecutive snippets from the same file into one clean code block.
				type snippetItem struct {
					file   string
					symbol string
					code   string
				}
				var items []snippetItem
				for _, ln := range lines {
					ref := strings.TrimSpace(strings.TrimPrefix(strings.TrimSpace(ln), "snippet "))
					fileName, sym, ok := strings.Cut(ref, ":")
					if !ok || fileName == "" || sym == "" {
						return exampleInfo{}, nil, fmt.Errorf("%s: malformed snippet directive %q", docPath, ln)
					}
					code, err := extractExampleSnippet(filepath.Join(dir, fileName), sym)
					if err != nil {
						return exampleInfo{}, nil, fmt.Errorf("%s: snippet %s: %w", docPath, ref, err)
					}
					items = append(items, snippetItem{file: fileName, symbol: sym, code: code})
				}
				for i := 0; i < len(items); {
					j := i + 1
					var syms []string
					var parts []string
					syms = append(syms, items[i].symbol)
					parts = append(parts, items[i].code)
					for j < len(items) && items[j].file == items[i].file {
						syms = append(syms, items[j].symbol)
						parts = append(parts, items[j].code)
						j++
					}
					blocks = append(blocks, exampleBlock{
						Kind:   "code",
						File:   items[i].file,
						Symbol: strings.Join(syms, ", "),
						Code:   strings.Join(parts, "\n\n"),
					})
					i = j
				}
				continue
			}
			renderedPlain := strings.TrimSpace(string(printer.Text(&comment.Doc{Content: []comment.Block{p}})))
			if firstPara {
				firstPara = false
				if len(strings.Split(renderedPlain, "\n")) == 1 && !strings.HasSuffix(renderedPlain, ".") {
					title = renderedPlain
					continue
				}
			}
			if summary == "" {
				summary = strings.ReplaceAll(renderedPlain, "\n", " ")
			}
		}
		html := strings.TrimSpace(string(printer.HTML(&comment.Doc{Content: []comment.Block{blk}})))
		if html != "" {
			blocks = append(blocks, exampleBlock{Kind: "html", HTML: html})
		}
	}

	// Complete source files (<verb>.go, main_test.go, and main.go, excluding generated zbpf.go).
	var files []exampleFile
	for _, name := range []string{verb + ".go", "main_test.go", "main.go"} {
		p := filepath.Join(dir, name)
		raw, err := os.ReadFile(p)
		if err != nil {
			if name == "main_test.go" && errors.Is(err, os.ErrNotExist) {
				continue
			}
			return exampleInfo{}, nil, fmt.Errorf("read %s: %w", p, err)
		}
		formatted, err := format.Source(raw)
		if err != nil {
			return exampleInfo{}, nil, fmt.Errorf("format %s: %w", p, err)
		}
		files = append(files, exampleFile{Name: name, Code: stripSPDXHeader(string(formatted))})
	}

	// Compile ELF to infer factual programs, sections, maps, and instruction counts.
	objs, err := compiler.CompilePackageELFs(dir, []string{"."}, "", &compiler.Options{
		License:    "GPL",
		EnableBTF:  true,
		EnableCORE: true,
	})
	if err != nil {
		return exampleInfo{}, nil, fmt.Errorf("compile %s: %w", dir, err)
	}
	// If the example includes a freplace plugin subpackage, compile it against the base ELF's BTF.
	pluginDir := filepath.Join(dir, "plugin")
	if info, statErr := os.Stat(pluginDir); statErr == nil && info.IsDir() {
		pluginSrc := filepath.Join(pluginDir, "plugin.go")
		if raw, readErr := os.ReadFile(pluginSrc); readErr == nil {
			if formatted, fmtErr := format.Source(raw); fmtErr == nil {
				files = append(files, exampleFile{Name: "plugin/plugin.go", Code: strings.TrimSpace(string(formatted))})
			}
		}
		if len(objs) > 0 {
			baseBTF, btfErr := btf.LoadSpecFromReader(bytes.NewReader(objs[0].Object))
			if btfErr != nil {
				return exampleInfo{}, nil, fmt.Errorf("load base BTF for %s/plugin: %w", verb, btfErr)
			}
			pluginObjs, plugErr := compiler.CompilePackageELFs(pluginDir, []string{"."}, "", &compiler.Options{
				License:    "GPL",
				EnableBTF:  true,
				EnableCORE: true,
				KernelBTF:  baseBTF,
			})
			if plugErr != nil {
				return exampleInfo{}, nil, fmt.Errorf("compile %s/plugin: %w", dir, plugErr)
			}
			objs = append(objs, pluginObjs...)
		}
	}
	var programs []exampleProgram
	mapSet := make(map[string]bool)
	orthoFeats := make(map[string]bool)
	totalInsns := 0
	for _, obj := range objs {
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj.Object))
		if err != nil {
			return exampleInfo{}, nil, fmt.Errorf("parse ELF %s: %w", verb, err)
		}
		for name, prog := range spec.Programs {
			n := len(prog.Instructions)
			totalInsns += n
			programs = append(programs, exampleProgram{
				Name:         name,
				Type:         prog.Type.String(),
				Section:      prog.SectionName,
				Instructions: n,
			})
			orthoFeats["prog:"+prog.Type.String()] = true
		}
		for name, m := range spec.Maps {
			if strings.HasPrefix(name, ".") {
				continue
			}
			mapSet[m.Type.String()] = true
			orthoFeats["map:"+m.Type.String()] = true
		}
	}
	if len(programs) >= 2 {
		orthoFeats["multi-prog"] = true
	}
	sort.Slice(programs, func(i, j int) bool {
		return programs[i].Name < programs[j].Name
	})
	maps := make([]string, 0, len(mapSet))
	for m := range mapSet {
		maps = append(maps, m)
	}
	sort.Strings(maps)

	// Detect high-level features from <verb>.go AST.
	featSet := detectExampleFeatures(filepath.Join(dir, verb+".go"), len(programs))
	features := make([]string, 0, len(featSet))
	for f := range featSet {
		features = append(features, f)
		orthoFeats["feat:"+f] = true
	}
	sort.Strings(features)

	verified := detectVerifiedKernels(www, "ruraq.dev/examples/"+verb)

	return exampleInfo{
		Slug:              verb,
		Title:             title,
		Summary:           summary,
		Programs:          programs,
		Maps:              maps,
		Features:          features,
		TotalInstructions: totalInsns,
		VerifiedKernels:   verified,
		Blocks:            blocks,
		Files:             files,
	}, orthoFeats, nil
}

var nolintCommentPattern = regexp.MustCompile(`(?m)[ \t]*//\s*nolint:[^\n]*`)

func stripNolintComments(src string) string {
	return nolintCommentPattern.ReplaceAllString(src, "")
}

func stripSPDXHeader(src string) string {
	src = stripNolintComments(src)
	lines := strings.Split(strings.TrimSpace(src), "\n")
	i := 0
	for i < len(lines) && (strings.HasPrefix(lines[i], "// SPDX-License-Identifier:") || strings.HasPrefix(lines[i], "// Copyright ")) {
		i++
	}
	for i < len(lines) && strings.TrimSpace(lines[i]) == "" {
		i++
	}
	return strings.Join(lines[i:], "\n")
}

func extractExampleSnippet(path, symbol string) (string, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, path, raw, parser.ParseComments)
	if err != nil {
		return "", err
	}
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			if d.Name.Name == symbol {
				out, err := sourceDeclaration(fset, raw, d)
				if err != nil {
					return "", err
				}
				return stripNolintComments(out), nil
			}
		case *ast.GenDecl:
			for _, spec := range d.Specs {
				matched := false
				switch s := spec.(type) {
				case *ast.TypeSpec:
					matched = s.Name.Name == symbol
				case *ast.ValueSpec:
					for _, name := range s.Names {
						if name.Name == symbol {
							matched = true
							break
						}
					}
				}
				if matched {
					if len(d.Specs) == 1 {
						return sourceDeclaration(fset, raw, d)
					}
					var buf bytes.Buffer
					if err := format.Node(&buf, fset, spec); err != nil {
						return "", err
					}
					snippet := fmt.Sprintf("%s %s", d.Tok.String(), strings.TrimSpace(buf.String()))
					formatted, err := format.Source([]byte(snippet))
					if err != nil {
						return strings.TrimSpace(snippet), nil
					}
					return strings.TrimSpace(string(formatted)), nil
				}
			}
		}
	}
	return "", fmt.Errorf("symbol %q not found in %s", symbol, path)
}

func detectExampleFeatures(kernelSrc string, progCount int) map[string]bool {
	feats := make(map[string]bool)
	if progCount >= 2 {
		feats["multi-prog"] = true
	}
	raw, err := os.ReadFile(kernelSrc)
	if err != nil {
		return feats
	}
	if f, parseErr := parser.ParseFile(token.NewFileSet(), kernelSrc, raw, parser.ImportsOnly); parseErr == nil {
		for _, imp := range f.Imports {
			importPath, unquoteErr := strconv.Unquote(imp.Path.Value)
			if unquoteErr != nil {
				continue
			}
			switch importPath {
			case "math/rand/v2", "strings", "net/textproto", "unicode", "unicode/utf8":
				feats[importPath] = true
			}
		}
	}
	text := string(raw)
	if strings.Contains(text, "CompareAndSwapUint32") || strings.Contains(text, "AndUint32") ||
		strings.Contains(text, ".CompareAndSwap(") || strings.Contains(text, ".And(") {
		feats["atomic-cas"] = true
	}
	if strings.Contains(text, `"log/slog"`) {
		feats["slog"] = true
	}
	if strings.Contains(text, "KernelType") || strings.Contains(text, "FieldExists") {
		feats["CO-RE"] = true
	}
	if strings.Contains(text, "FieldExists") {
		feats["field-exists"] = true
	}
	if strings.Contains(text, "fentry/") && strings.Contains(text, "fexit/") {
		feats["fentry-fexit"] = true
	}
	if strings.Contains(text, "ProbeReadUser") || strings.Contains(text, "ProbeReadKernel") {
		feats["probe-read"] = true
	}
	if strings.Contains(text, "time.AfterFunc") {
		feats["timers"] = true
	}
	if strings.Contains(text, "sync.Mutex") {
		feats["spin-lock"] = true
	}
	if strings.Contains(text, "raw_tp/sys_exit") {
		feats["raw_tp_syscalls"] = true
	}
	if strings.Contains(text, "make(chan ") || strings.Contains(text, "<-") {
		feats["channels"] = true
	}
	if strings.Contains(text, "//ruraq:map queue") || strings.Contains(text, "make([]") {
		feats["queue-stack"] = true
	}
	if strings.Contains(text, "ruraq.Arena") {
		feats["arena"] = true
	}
	if strings.Contains(text, "atomic.Pointer[") {
		feats["kptr"] = true
	}
	if strings.Contains(text, "ruraq:structopstable") || strings.Contains(text, "ruraq:struct_ops") {
		feats["struct_ops"] = true
	}
	if strings.Contains(text, "\tgo ") {
		feats["bpf_wq"] = true
	}
	if strings.Contains(text, "]map[") {
		feats["map-in-map"] = true
	}
	if strings.Contains(text, "]func(*ruraq.") {
		feats["tail-call"] = true
	}
	if strings.Contains(text, "*ruraq.BinaryParameters") || strings.Contains(text, `"crypto/sha256"`) {
		feats["binary-reader"] = true
	}
	if strings.Contains(text, "//go:embed") {
		feats["rodata-embed"] = true
	}
	if strings.Contains(text, "maps.All(") || strings.Contains(text, "maps.Keys(") || strings.Contains(text, "maps.Values(") {
		feats["for-each-map"] = true
	}
	if strings.Contains(text, "net.DialUDP(") {
		feats["ksock"] = true
	}
	if strings.Contains(text, "chan<- ") {
		feats["ringbuf"] = true
	}
	if strings.Contains(text, "//ruraq:export") {
		feats["freplace"] = true
	}
	if strings.Contains(text, "fmod_ret/") {
		feats["fmod_ret"] = true
	}
	if strings.Contains(text, "lwt_seg6local") {
		feats["srv6"] = true
	}
	if strings.Contains(text, "ruraq.ReusePort") {
		feats["reuseport"] = true
	}
	return feats
}

func detectVerifiedKernels(www, pkgPath string) []string {
	matches, err := filepath.Glob(filepath.Join(www, "static", "data", "kernels", "*.jsonl"))
	if err != nil || len(matches) == 0 {
		return nil
	}
	sort.Strings(matches)
	var verified []string
	for _, path := range matches {
		raw, err := os.ReadFile(path)
		if err != nil {
			continue
		}
		passed := false
		failed := false
		for _, line := range bytes.Split(raw, []byte("\n")) {
			if len(line) == 0 || !bytes.Contains(line, []byte(pkgPath)) {
				continue
			}
			var ev struct {
				Action  string `json:"Action"`
				Package string `json:"Package"`
				Test    string `json:"Test"`
			}
			if json.Unmarshal(line, &ev) != nil || ev.Package != pkgPath {
				continue
			}
			if ev.Action == "fail" {
				failed = true
			}
			if strings.HasPrefix(ev.Test, "TestKernel_") && ev.Action == "pass" {
				passed = true
			}
		}
		if passed && !failed {
			ver := strings.TrimSuffix(filepath.Base(path), ".jsonl")
			verified = append(verified, ver)
		}
	}
	sort.Slice(verified, func(i, j int) bool {
		return kernelVersionLess(verified[i], verified[j])
	})
	return verified
}

func kernelVersionLess(a, b string) bool {
	parse := func(v string) (int, int) {
		head, _, _ := strings.Cut(v, "-")
		parts := strings.Split(head, ".")
		var maj, min int
		if len(parts) > 0 {
			maj, _ = strconv.Atoi(parts[0])
		}
		if len(parts) > 1 {
			min, _ = strconv.Atoi(parts[1])
		}
		return maj, min
	}
	aMaj, aMin := parse(a)
	bMaj, bMin := parse(b)
	if aMaj != bMaj {
		return aMaj < bMaj
	}
	if aMin != bMin {
		return aMin < bMin
	}
	return a < b
}

type mdGoBlock struct {
	sourcePath string
	startLine  int
	group      string
	file       string
	reject     string
	nocheck    bool
	code       string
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

func validateMarkdownGoBlocks(root, www string) error {
	blocks, err := extractMarkdownGoBlocks(filepath.Join(www, "content"))
	if err != nil {
		return err
	}
	tmpRoot, err := os.MkdirTemp(filepath.Join(root, "cmd", "ruraq"), ".doccheck-*")
	if err != nil {
		return err
	}
	defer func() { _ = os.RemoveAll(tmpRoot) }()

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
				return err
			}
			if err := os.WriteFile(filepath.Join(dir, "doc.go"), []byte(blk.code), 0o600); err != nil {
				return err
			}
			_, compileErr := compiler.CompilePackageELFs(dir, []string{"."}, "", &compiler.Options{
				License:    "GPL",
				EnableCORE: true,
			})
			if blk.reject != "" {
				if compileErr == nil {
					return fmt.Errorf("%s:%d: expected compile error containing %q, got nil", rel, blk.startLine, blk.reject)
				}
				if !strings.Contains(compileErr.Error(), blk.reject) {
					return fmt.Errorf("%s:%d: compile error %q does not contain %q", rel, blk.startLine, compileErr.Error(), blk.reject)
				}
				continue
			}
			if compileErr != nil {
				return fmt.Errorf("%s:%d: compile failed: %w", rel, blk.startLine, compileErr)
			}
			continue
		}

		fset := token.NewFileSet()
		if _, parseErr := parser.ParseFile(fset, rel, "package snippet\n"+blk.code, 0); parseErr != nil {
			return fmt.Errorf("%s:%d: invalid Go snippet: %w", rel, blk.startLine, parseErr)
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
			return err
		}
		var locations []string
		seenFiles := make(map[string]bool, len(groupBlocks))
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
				return fmt.Errorf("%s:%d: duplicate file %q in group %q", rel, blk.startLine, fname, name)
			}
			seenFiles[fname] = true
			if err := os.WriteFile(filepath.Join(groupDir, fname), []byte(blk.code), 0o600); err != nil {
				return err
			}
		}
		locDesc := strings.Join(locations, ", ")
		for _, args := range [][]string{
			{"tool", "ruraq", "build", "."},
			{"test", "-buildvcs=false", "-c", "-o", os.DevNull, "."},
			{"build", "-buildvcs=false", "-o", os.DevNull, "."},
		} {
			cmd := exec.Command("go", args...)
			cmd.Dir = groupDir
			if out, err := cmd.CombinedOutput(); err != nil {
				return fmt.Errorf("markdown group %q (%s): go %s failed: %w\n%s", name, locDesc, strings.Join(args, " "), err, out)
			}
		}
	}
	return nil
}

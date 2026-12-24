// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// # Generated Go contract (zbpf.go)
//
// Both grouped and split plans emit a single go/format-formatted file named zbpf.go in
// the package root. For each planned ELF, ruraq parses the canonical ELF for its exact
// program, map, and variable symbols and delegates scaffolding to the pinned
// github.com/cilium/ebpf/cmd/bpf2go/gen.Generate generator without passing BTF types
// for regeneration. Existing Go declarations remain the source of truth for application
// types; the ELF is never reconstructed or rewritten, and no C compiler or kernel
// syscall is invoked during generation.
//
// Grouped mode uses the stem BPF; split mode combines all selected entries into the
// same zbpf.go using stem BPF<Entry> for each entry:
//
//	// Grouped mode (stem: BPF)
//	func LoadBPF() (*ebpf.CollectionSpec, error)
//	func LoadBPFObjects(obj any, opts *ebpf.CollectionOptions) error
//	type BPFSpecs struct { /* Programs, Maps, Variables */ }
//	type BPFObjects struct { /* Programs, Maps, Variables */ }
//
//	// Split mode (stem: BPF<Entry>, repeated per selected entry)
//	func LoadBPF<Entry>() (*ebpf.CollectionSpec, error)
//	func LoadBPF<Entry>Objects(obj any, opts *ebpf.CollectionOptions) error
//	type BPF<Entry>Specs struct { /* Programs, Maps, Variables */ }
//	type BPF<Entry>Objects struct { /* Programs, Maps, Variables */ }
//
// Each compiled ELF uses standard Linux BPF ELF sections (libbpf/cilium/ebpf
// program sections, .BTF, .BTF.ext, .maps, .data, .rodata, and .bss). Generated
// zbpf.go files emit standard github.com/cilium/ebpf/cmd/bpf2go/gen declarations
// (LoadBPF, LoadBPFObjects, BPFSpecs, BPFObjects, BPFPrograms, BPFMaps, and
// BPFVariables), leaving attachment to the consumer with github.com/cilium/ebpf/link.
//
// Generated bindings obey four contract guarantees:
//
//  1. Exact byte preservation. ELF sections, BTF, CO-RE relocations, and special
//     instruction encodings are preserved byte for byte without re-encoding.
//  2. Zero runtime registration. zbpf.go contains no init registration, no syscalls,
//     and no mutable descriptor state. Because it uses the pinned bpf2go generator,
//     generated packages depend on github.com/cilium/ebpf; loader-independent output
//     can emit raw ELF objects without zbpf.go.
//  3. Identifier collision checks. Every generated package-scope declaration, method,
//     and normalized struct field is checked against both other generated declarations
//     and the package's source declarations; collisions produce a diagnostic error.
//  4. Mode API boundary. Switching a package between grouped mode (BPF) and split mode
//     (BPF<Entry>) changes its exported Go API.
//
// Implementation restriction: managed zbpf.go generation relies on the pinned bpf2go
// generator, which is unavailable on Windows hosts; only raw ELF output is supported on
// Windows.
//
// # Consuming generated artifacts
//
// Consumers load embedded specifications and assign handles directly through the
// generated bpf2go API:
//
//	spec, err := filter.LoadBPF()
//	if err != nil {
//		return err
//	}
//	var objects filter.BPFObjects
//	if err := spec.LoadAndAssign(&objects, nil); err != nil {
//		return err
//	}
//	defer objects.Close()
//
// In split mode, consumers call filter.LoadBPFIngress() or filter.LoadBPFEgress(). The
// consumer owns verifier error handling, attachment, map pinning, and file descriptor
// lifecycle. Go source selection follows the active GOOS, GOARCH, build tags, and
// toolchain settings while the BPF backend targets Linux 64-bit little-endian (bpfel);
// committing zbpf.go and its embedded .bpf.o files inside a Go module allows downstream
// consumers to import and build the package without invoking the compiler.
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"unicode"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/cmd/bpf2go/gen"
	compiler "ruraq.dev/internal"
)

// renderEBPFGoBindings delegates scaffolding to the pinned upstream bpf2go
// generator. The canonical ELF is parsed for symbol inventory, never rewritten.
func renderEBPFGoBindings(pkgName string, mode artifactMode, artifacts []plannedArtifact) ([]byte, error) {
	imports := make(map[string]bool)
	var decls bytes.Buffer
	slogBindingsRendered := make(map[string]bool)
	for _, a := range artifacts {
		if strings.IndexFunc(a.embedPath, unicode.IsSpace) >= 0 {
			return nil, fmt.Errorf("ruraq: bpf2go bindings do not support whitespace in embed path %q", a.embedPath)
		}
		spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(a.elf))
		if err != nil {
			return nil, fmt.Errorf("ruraq: parse %q for ebpf-go bindings: %w (use -elf-only for raw ELF output)", a.embedPath, err)
		}
		slogSites, err := compiler.ParseSlogSites(a.elf)
		if err != nil {
			return nil, fmt.Errorf("ruraq: parse slog note in %q: %w", a.embedPath, err)
		}
		stem := "BPF"
		if mode == artifactModeSplit {
			stem += a.entry
		}
		var output bytes.Buffer
		err = gen.Generate(gen.GenerateArgs{
			Package: pkgName, Stem: stem, ObjectFile: a.embedPath,
			Programs: bindingKeys(spec.Programs), Maps: bindingKeys(spec.Maps), Variables: bindingKeys(spec.Variables),
			// The original Go declarations are the source of truth; no BTF-to-Go type generation.
			Output: &output,
		})
		if err != nil {
			return nil, fmt.Errorf("ruraq: bpf2go generate %q: %w", a.embedPath, err)
		}
		src := output.Bytes()
		fs := token.NewFileSet()
		f, err := parser.ParseFile(fs, a.embedPath+".go", src, parser.ParseComments)
		if err != nil {
			return nil, fmt.Errorf("ruraq: parse upstream generated bindings: %w", err)
		}
		if f.Name.Name != pkgName {
			return nil, fmt.Errorf("ruraq: unexpected upstream generated package %q", f.Name.Name)
		}
		for _, imp := range f.Imports {
			name := ""
			if imp.Name != nil {
				name = imp.Name.Name + " "
			}
			imports[name+imp.Path.Value] = true
		}
		hasEmbed := false
		hasSlog := len(slogSites) != 0
		mapFields := make(map[string]string)
		variableFields := make(map[string]string)
		for _, d := range f.Decls {
			gd, isGen := d.(*ast.GenDecl)
			if hasSlog && isGen && gd.Tok == token.TYPE {
				for _, s := range gd.Specs {
					ts, ok := s.(*ast.TypeSpec)
					if !ok {
						continue
					}
					st, ok := ts.Type.(*ast.StructType)
					if !ok {
						continue
					}
					fieldTarget := map[string]map[string]string{
						stem + "Maps":      mapFields,
						stem + "Variables": variableFields,
					}
					target := fieldTarget[ts.Name.Name]
					if target == nil {
						continue
					}
					for _, field := range st.Fields.List {
						if len(field.Names) == 1 && field.Tag != nil {
							if tagStr, unqErr := strconv.Unquote(field.Tag.Value); unqErr == nil {
								if sym := reflect.StructTag(tagStr).Get("ebpf"); sym != "" {
									target[sym] = field.Names[0].Name
								}
							}
						}
					}
				}
			}
			if isGen && gd.Tok == token.VAR && gd.Doc != nil {
				for _, c := range gd.Doc.List {
					if c.Text == "//go:embed "+a.embedPath {
						if hasEmbed || len(gd.Specs) != 1 {
							return nil, fmt.Errorf("ruraq: unexpected upstream embedding for %q", a.embedPath)
						}
						if vs, ok := gd.Specs[0].(*ast.ValueSpec); ok && len(vs.Names) == 1 {
							hasEmbed = true
						}
					}
				}
			}
		}
		if !hasEmbed {
			return nil, fmt.Errorf("ruraq: upstream generator did not emit expected embed for %q", a.embedPath)
		}
		logReaderType := slogLogReaderTypeName(stem)
		if hasSlog {
			for _, imp := range []string{
				`"context"`, `"encoding/binary"`, `"errors"`, `"fmt"`, `"io"`, `"iter"`,
				`"log/slog"`, `"net/netip"`, `"os"`, `"runtime"`, `"sync"`, `"time"`,
				`"github.com/cilium/ebpf/ringbuf"`, `"golang.org/x/sys/unix"`,
			} {
				imports[imp] = true
			}
			for _, site := range slogSites {
				for _, field := range site.Fields {
					if field.Kind == "errno" {
						imports[`"syscall"`] = true
					}
				}
			}
		}
		loadObjectsName := "Load" + stem + "Objects"
		for _, d := range f.Decls {
			gd, isGen := d.(*ast.GenDecl)
			if isGen && gd.Tok == token.IMPORT {
				continue
			}
			start := d.Pos()
			var doc *ast.CommentGroup
			switch decl := d.(type) {
			case *ast.FuncDecl:
				doc = decl.Doc
			case *ast.GenDecl:
				doc = decl.Doc
			}
			if doc != nil {
				start = doc.Pos()
			}
			chunk := string(src[fs.Position(start).Offset:fs.Position(d.End()).Offset])
			if hasSlog {
				if isSlogObjectsType(d, stem) {
					var rewriteErr error
					chunk, rewriteErr = addSlogObjectsField(fs, d, stem, logReaderType)
					if rewriteErr != nil {
						return nil, rewriteErr
					}
				}
				if isSlogObjectsClose(d, stem) {
					var rewriteErr error
					chunk, rewriteErr = addSlogClose(fs, d)
					if rewriteErr != nil {
						return nil, rewriteErr
					}
				}
				if fn, isFn := d.(*ast.FuncDecl); isFn && fn.Recv == nil && fn.Name.Name == loadObjectsName {
					const targetStmt = "return spec.LoadAndAssign(obj, opts)"
					if strings.Contains(chunk, targetStmt) {
						replacement := fmt.Sprintf("return load%sObjectsWithLogs(spec, obj, opts)", stem)
						chunk = strings.Replace(chunk, targetStmt, replacement, 1)
					}
				}
			}
			decls.WriteString(chunk)
			decls.WriteString("\n\n")
		}
		if hasSlog && !slogBindingsRendered[stem] {
			if mapFields[".ruraq.slog"] == "" || variableFields["ruraq_slog_dropped"] == "" {
				return nil, fmt.Errorf("ruraq: bpf2go bindings are missing the slog ring buffer or drop counter")
			}
			adapters, err := renderSlogBindingAdapters(stem, logReaderType, mapFields[".ruraq.slog"], variableFields["ruraq_slog_dropped"], slogSites)
			if err != nil {
				return nil, err
			}
			decls.Write(adapters)
			slogBindingsRendered[stem] = true
		}
	}
	var buf bytes.Buffer
	fmt.Fprintln(&buf, generatedGoHeader)
	fmt.Fprintf(&buf, "\npackage %s\n\nimport (\n", pkgName)
	for _, imp := range bindingKeys(imports) {
		fmt.Fprintln(&buf, imp)
	}
	fmt.Fprintln(&buf, ")")
	buf.Write(decls.Bytes())
	return format.Source(buf.Bytes())
}

func slogLogReaderTypeName(stem string) string {
	if stem == "BPF" {
		return "LogReader"
	}
	return stem + "LogReader"
}

func isSlogObjectsType(decl ast.Decl, stem string) bool {
	genDecl, ok := decl.(*ast.GenDecl)
	if !ok || genDecl.Tok != token.TYPE {
		return false
	}
	for _, spec := range genDecl.Specs {
		if typeSpec, ok := spec.(*ast.TypeSpec); ok && typeSpec.Name.Name == stem+"Objects" {
			return true
		}
	}
	return false
}

func isSlogObjectsClose(decl ast.Decl, stem string) bool {
	function, ok := decl.(*ast.FuncDecl)
	if !ok || function.Name.Name != "Close" || function.Recv == nil || len(function.Recv.List) != 1 {
		return false
	}
	receiver := function.Recv.List[0].Type
	if pointer, ok := receiver.(*ast.StarExpr); ok {
		receiver = pointer.X
	}
	name, ok := receiver.(*ast.Ident)
	return ok && name.Name == stem+"Objects"
}

func addSlogObjectsField(fset *token.FileSet, decl ast.Decl, stem, logReaderType string) (string, error) {
	genDecl, ok := decl.(*ast.GenDecl)
	if !ok {
		return "", fmt.Errorf("ruraq: generated slog object declaration is not a type")
	}
	for _, spec := range genDecl.Specs {
		typeSpec, ok := spec.(*ast.TypeSpec)
		if !ok || typeSpec.Name.Name != stem+"Objects" {
			continue
		}
		structure, ok := typeSpec.Type.(*ast.StructType)
		if !ok {
			return "", fmt.Errorf("ruraq: generated %sObjects is not a struct", stem)
		}
		structure.Fields.List = append(structure.Fields.List, &ast.Field{
			Names: []*ast.Ident{ast.NewIdent("Logs")},
			Type:  &ast.StarExpr{X: ast.NewIdent(logReaderType)},
		})
		var output bytes.Buffer
		if err := format.Node(&output, fset, genDecl); err != nil {
			return "", fmt.Errorf("ruraq: format generated slog object field: %w", err)
		}
		return output.String(), nil
	}
	return "", fmt.Errorf("ruraq: generated %sObjects declaration is missing", stem)
}

func addSlogClose(fset *token.FileSet, decl ast.Decl) (string, error) {
	function, ok := decl.(*ast.FuncDecl)
	if !ok || len(function.Recv.List) != 1 || len(function.Recv.List[0].Names) != 1 {
		return "", fmt.Errorf("ruraq: generated slog Close receiver is invalid")
	}
	receiver := function.Recv.List[0].Names[0].Name
	logs := &ast.SelectorExpr{X: ast.NewIdent(receiver), Sel: ast.NewIdent("Logs")}
	closeCall := &ast.CallExpr{Fun: &ast.SelectorExpr{X: logs, Sel: ast.NewIdent("Close")}}
	closeErr := ast.NewIdent("ruraqSlogCloseErr")
	if len(function.Body.List) == 0 {
		return "", fmt.Errorf("ruraq: generated slog Close body is empty")
	}
	last, ok := function.Body.List[len(function.Body.List)-1].(*ast.ReturnStmt)
	if !ok || len(last.Results) != 1 {
		return "", fmt.Errorf("ruraq: generated slog Close does not return one error")
	}
	last.Results[0] = &ast.CallExpr{
		Fun:  &ast.SelectorExpr{X: ast.NewIdent("errors"), Sel: ast.NewIdent("Join")},
		Args: []ast.Expr{closeErr, last.Results[0]},
	}
	closeErrDecl := &ast.DeclStmt{Decl: &ast.GenDecl{
		Tok: token.VAR,
		Specs: []ast.Spec{&ast.ValueSpec{
			Names: []*ast.Ident{closeErr},
			Type:  ast.NewIdent("error"),
		}},
	}}
	closeErrAssign := &ast.AssignStmt{
		Lhs: []ast.Expr{ast.NewIdent(closeErr.Name)}, Tok: token.ASSIGN,
		Rhs: []ast.Expr{closeCall},
	}
	closeIf := &ast.IfStmt{
		Cond: &ast.BinaryExpr{X: logs, Op: token.NEQ, Y: ast.NewIdent("nil")},
		Body: &ast.BlockStmt{List: []ast.Stmt{closeErrAssign}},
	}
	function.Body.List = append([]ast.Stmt{closeErrDecl, closeIf}, function.Body.List...)
	var output bytes.Buffer
	if err := format.Node(&output, fset, function); err != nil {
		return "", fmt.Errorf("ruraq: format generated slog Close method: %w", err)
	}
	return output.String(), nil
}

func renderSlogBindingAdapters(stem, logReaderType, ringField, droppedField string, sites []compiler.SlogSite) ([]byte, error) {
	if len(sites) == 0 {
		return nil, nil
	}
	sites = append([]compiler.SlogSite(nil), sites...)
	sort.Slice(sites, func(i, j int) bool { return sites[i].ID < sites[j].ID })
	for index := 1; index < len(sites); index++ {
		if sites[index-1].ID == sites[index].ID {
			return nil, fmt.Errorf("ruraq: duplicate slog schema ID %d in bindings", sites[index].ID)
		}
	}
	prefix := stem
	newReaderName := "New" + stem + "LogReader"
	if stem == "BPF" {
		newReaderName = "NewLogReader"
	}
	var out bytes.Buffer
	fmt.Fprintf(&out, "type %s struct {\n\trd *ringbuf.Reader\n\tdropped *ebpf.Variable\n\twallBase time.Time\n\tmonoBase int64\n}\n\n", logReaderType)

	fmt.Fprintf(&out, "func %s(m *ebpf.Map, dropped *ebpf.Variable) (*%s, error) {\n", newReaderName, logReaderType)
	fmt.Fprintln(&out, "\tif m == nil { return nil, fmt.Errorf(\"nil slog ring buffer map\") }")
	fmt.Fprintln(&out, "\trd, err := ringbuf.NewReader(m)\n\tif err != nil { return nil, err }")
	fmt.Fprintln(&out, "\tvar mono unix.Timespec\n\tif err := unix.ClockGettime(unix.CLOCK_MONOTONIC, &mono); err != nil { _ = rd.Close(); return nil, err }")
	fmt.Fprintf(&out, "\treturn &%s{rd: rd, dropped: dropped, wallBase: time.Now(), monoBase: mono.Nano()}, nil\n}\n\n", logReaderType)
	fmt.Fprintf(&out, "func (r *%s) Close() error { if r == nil || r.rd == nil { return nil }; return r.rd.Close() }\n", logReaderType)
	fmt.Fprintf(&out, "var _ io.Closer = (*%s)(nil)\n\n", logReaderType)
	fmt.Fprintf(&out, "func (r *%s) Dropped() uint64 { if r == nil || r.dropped == nil { return 0 }; var n uint64; _ = r.dropped.Get(&n); return n }\n\n", logReaderType)

	fmt.Fprintf(&out, "func (r *%s) All(ctx context.Context) iter.Seq2[slog.Record, error] {\n", logReaderType)
	fmt.Fprintln(&out, "\treturn func(yield func(slog.Record, error) bool) {")
	fmt.Fprintln(&out, "\t\tif r == nil || r.rd == nil { yield(slog.Record{}, errors.New(\"slog reader is closed\")); return }")
	fmt.Fprintln(&out, "\t\tif ctx == nil { yield(slog.Record{}, errors.New(\"nil slog reader context\")); return }")
	fmt.Fprintln(&out, "\t\tfor ctx.Err() == nil {")
	fmt.Fprintln(&out, "\t\t\tr.rd.SetDeadline(time.Now().Add(100 * time.Millisecond))")
	fmt.Fprintln(&out, "\t\t\tsample, err := r.rd.Read()")
	fmt.Fprintln(&out, "\t\t\tif errors.Is(err, os.ErrDeadlineExceeded) { continue }")
	fmt.Fprintln(&out, "\t\t\tif err != nil { if errors.Is(err, ringbuf.ErrClosed) || ctx.Err() != nil { return }; yield(slog.Record{}, err); return }")
	fmt.Fprintln(&out, "\t\t\trecord, err := r.decode(sample.RawSample)")
	fmt.Fprintln(&out, "\t\t\tif err != nil { if !yield(slog.Record{}, err) { return }; continue }")
	fmt.Fprintln(&out, "\t\t\tif !yield(record, nil) { return }")
	fmt.Fprintln(&out, "\t\t}")
	fmt.Fprint(&out, "\t}\n}\n\n")
	fmt.Fprintf(&out, "func (r *%s) Copy(ctx context.Context, handler slog.Handler) error {\n", logReaderType)
	fmt.Fprintln(&out, "\tif handler == nil { return errors.New(\"nil slog handler\") }")
	fmt.Fprint(&out, "\tvar result error\n\tfor record, err := range r.All(ctx) {\n\t\tif err != nil { result = err; break }\n\t\tif !handler.Enabled(ctx, record.Level) { continue }\n\t\tif err := handler.Handle(ctx, record); err != nil { result = err; break }\n\t}\n\treturn result\n}\n\n")
	fmt.Fprintf(&out, "func (r *%s) decode(data []byte) (slog.Record, error) {\n", logReaderType)
	fmt.Fprintf(&out, "\tif len(data) < 16 { return slog.Record{}, fmt.Errorf(\"short slog record: %%d bytes\", len(data)) }\n")
	fmt.Fprintln(&out, "\tsiteID := binary.LittleEndian.Uint16(data[8:10])")
	fmt.Fprintln(&out, "\tmono := int64(binary.LittleEndian.Uint64(data[0:8]))")
	fmt.Fprintln(&out, "\twhen := r.wallBase.Add(time.Duration(mono - r.monoBase))")
	fmt.Fprintln(&out, "\tswitch siteID {")
	for _, site := range sites {
		fmt.Fprintf(&out, "\tcase %d:\n", site.ID)
		fmt.Fprintf(&out, "\t\tif len(data) < %d { return slog.Record{}, fmt.Errorf(\"short slog record for site %d\") }\n", site.RecordSize, site.ID)
		fmt.Fprintf(&out, "\t\trecord := slog.NewRecord(when, slog.Level(%d), %s, %sSlogPC%d())\n", site.Level, strconv.Quote(site.Message), prefix, site.ID)
		for _, field := range site.Fields {
			expression, err := slogAttributeExpression(field, prefix)
			if err != nil {
				return nil, err
			}
			fmt.Fprintf(&out, "\t\trecord.AddAttrs(%s)\n", expression)
		}
		fmt.Fprintln(&out, "\t\treturn record, nil")
	}
	fmt.Fprintf(&out, "\tdefault: return slog.Record{}, fmt.Errorf(\"unknown slog site ID %%d\", siteID)\n\t}\n}\n\n")
	fmt.Fprintf(&out, "func %sSlogUnsigned(data []byte, offset, size int) uint64 { switch size { case 1: return uint64(data[offset]); case 2: return uint64(binary.LittleEndian.Uint16(data[offset:offset+2])); case 4: return uint64(binary.LittleEndian.Uint32(data[offset:offset+4])); default: return binary.LittleEndian.Uint64(data[offset:offset+8]) } }\n", prefix)
	fmt.Fprintf(&out, "func %sSlogSigned(data []byte, offset, size int) int64 { switch size { case 1: return int64(int8(data[offset])); case 2: return int64(int16(binary.LittleEndian.Uint16(data[offset:offset+2]))); case 4: return int64(int32(binary.LittleEndian.Uint32(data[offset:offset+4]))); default: return int64(binary.LittleEndian.Uint64(data[offset:offset+8])) } }\n", prefix)
	fmt.Fprintf(&out, "func %sSlogAddr(data []byte, offset int) netip.Addr { var raw [16]byte; copy(raw[:], data[offset:offset+16]); if data[offset+16] == 4 { var v4 [4]byte; copy(v4[:], raw[:4]); return netip.AddrFrom4(v4) }; return netip.AddrFrom16(raw) }\n", prefix)
	fmt.Fprintf(&out, "func %sSlogCommString(data []byte) string { for i, b := range data { if b == 0 { return string(data[:i]) } }; return string(data) }\n", prefix)
	fmt.Fprintf(&out, "func %sSlogString(data []byte, offset, maximum int) string { if offset < 0 || offset+2 > len(data) { return \"\" }; n := int(binary.LittleEndian.Uint16(data[offset:offset+2])); if n > maximum { n = maximum }; start := offset+2; if n < 0 || start+n > len(data) { return \"\" }; return string(data[start:start+n]) }\n", prefix)
	for _, site := range sites {
		if strings.ContainsAny(site.File, "\r\n") {
			return nil, fmt.Errorf("ruraq: slog source path for site %d contains a line break", site.ID)
		}
		fmt.Fprintf(&out, "var %sSlogPC%dOnce sync.Once\nvar %sSlogPC%dValue uintptr\n", prefix, site.ID, prefix, site.ID)
		fmt.Fprintf(&out, "func %sSlogPC%d() uintptr { %sSlogPC%dOnce.Do(func() { var pcs [1]uintptr\n//line %s:%d\nruntime.Callers(1, pcs[:]) /*line zbpf.go:1*/\n%sSlogPC%dValue = pcs[0] }); return %sSlogPC%dValue }\n", prefix, site.ID, prefix, site.ID, filepath.ToSlash(site.File), site.Line, prefix, site.ID, prefix, site.ID)
	}
	fmt.Fprintf(&out, "func load%sObjectsWithLogs(spec *ebpf.CollectionSpec, obj any, opts *ebpf.CollectionOptions) error {\n", stem)
	fmt.Fprintf(&out, "\tloaded, ok := obj.(*%sObjects)\n", stem)
	fmt.Fprintln(&out, "\tif !ok { return spec.LoadAndAssign(obj, opts) }")
	fmt.Fprintf(&out, "\ttarget := struct {\n\t\t*%sPrograms\n\t\t*%sMaps\n\t\t*%sVariables\n\t}{&loaded.%sPrograms, &loaded.%sMaps, &loaded.%sVariables}\n", stem, stem, stem, stem, stem, stem)
	fmt.Fprintln(&out, "\tif err := spec.LoadAndAssign(&target, opts); err != nil { return err }")
	fmt.Fprintf(&out, "\tlogs, err := %s(loaded.%s, loaded.%s)\n\tif err != nil { _ = loaded.Close(); return err }\n\tloaded.Logs = logs\n\treturn nil\n}\n\n", newReaderName, ringField, droppedField)
	return out.Bytes(), nil
}

func slogAttributeExpression(field compiler.SlogField, prefix string) (string, error) {
	offset := int(field.Offset)
	key := strconv.Quote(field.Key)
	var expression string
	switch field.Kind {
	case "bool":
		expression = fmt.Sprintf("slog.Bool(%s, data[%d] != 0)", key, offset)
	case "int64":
		expression = fmt.Sprintf("slog.Int64(%s, %sSlogSigned(data, %d, %d))", key, prefix, offset, field.Size)
	case "uint64":
		expression = fmt.Sprintf("slog.Uint64(%s, %sSlogUnsigned(data, %d, %d))", key, prefix, offset, field.Size)
	case "duration":
		expression = fmt.Sprintf("slog.Duration(%s, time.Duration(%sSlogSigned(data, %d, 8)))", key, prefix, offset)
	case "errno":
		expression = fmt.Sprintf("slog.String(%s, syscall.Errno(%sSlogSigned(data, %d, 4)).Error())", key, prefix, offset)
	case "comm":
		expression = fmt.Sprintf("slog.String(%s, %sSlogCommString(data[%d:%d]))", key, prefix, offset, offset+16)
	case "addr":
		expression = fmt.Sprintf("slog.Any(%s, %sSlogAddr(data, %d))", key, prefix, offset)
	case "addrport":
		expression = fmt.Sprintf("slog.Any(%s, netip.AddrPortFrom(%sSlogAddr(data, %d), binary.LittleEndian.Uint16(data[%d:%d])))", key, prefix, offset, offset+18, offset+20)
	case "string":
		expression = fmt.Sprintf("slog.String(%s, %sSlogString(data, %d, %d))", key, prefix, offset, field.Size)
	default:
		return "", fmt.Errorf("ruraq: unsupported slog binding field kind %q", field.Kind)
	}
	for index := len(field.GroupPath) - 1; index >= 0; index-- {
		expression = fmt.Sprintf("slog.Group(%s, %s)", strconv.Quote(field.GroupPath[index]), expression)
	}
	return expression, nil
}

func bindingKeys[V any](m map[string]V) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

// generatedTopLevelNames checks actual declarations, including names emitted by
// upstream generators. Do not maintain a second list of bpf2go identifiers.
func generatedTopLevelNames(source []byte) (map[string]bool, error) {
	file, err := parser.ParseFile(token.NewFileSet(), generatedGoFileName, source, 0)
	if err != nil {
		return nil, err
	}
	names := make(map[string]bool)
	structFields := make(map[string]map[string]bool)
	methods := make(map[string]map[string]bool)
	add := func(name string) error {
		if name == "_" {
			return nil
		}
		if names[name] {
			return fmt.Errorf("ruraq: generated identifier %q collides with another generated declaration", name)
		}
		names[name] = true
		return nil
	}
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			if d.Recv == nil {
				if err := add(d.Name.Name); err != nil {
					return nil, err
				}
			} else if len(d.Recv.List) == 1 {
				recv := d.Recv.List[0].Type
				if ptr, ok := recv.(*ast.StarExpr); ok {
					recv = ptr.X
				}
				if id, ok := recv.(*ast.Ident); ok {
					if methods[id.Name] == nil {
						methods[id.Name] = make(map[string]bool)
					}
					if methods[id.Name][d.Name.Name] {
						return nil, fmt.Errorf("ruraq: generated method %s.%s collides", id.Name, d.Name.Name)
					}
					methods[id.Name][d.Name.Name] = true
				}
			}
		case *ast.GenDecl:
			for _, spec := range d.Specs {
				switch s := spec.(type) {
				case *ast.ValueSpec:
					for _, n := range s.Names {
						if err := add(n.Name); err != nil {
							return nil, err
						}
					}
				case *ast.TypeSpec:
					if err := add(s.Name.Name); err != nil {
						return nil, err
					}
					// bpf2go normalizes ELF names. Distinct ELF names may
					// normalize to the same field in one generated struct.
					if st, ok := s.Type.(*ast.StructType); ok {
						fields := make(map[string]bool)
						structFields[s.Name.Name] = fields
						for _, f := range st.Fields.List {
							for _, n := range f.Names {
								if fields[n.Name] {
									return nil, fmt.Errorf("ruraq: generated field %s.%s collides after identifier normalization", s.Name.Name, n.Name)
								}
								fields[n.Name] = true
							}
						}
					}
				}
			}
		}
	}
	for receiver, names := range methods {
		for name := range names {
			if structFields[receiver][name] {
				return nil, fmt.Errorf("ruraq: generated method %s.%s collides with field", receiver, name)
			}
		}
	}
	return names, nil
}

// bootstrapEBPFGoFile keeps the previous binding declarations available for
// type checking while removing dependencies on missing embedded artifacts.
// The overlay is never published and does not run generated functions.
func bootstrapEBPFGoFile(filename string) ([]byte, error) {
	src, err := os.ReadFile(filename)
	if err != nil {
		return nil, err
	}
	var out bytes.Buffer
	for _, line := range strings.SplitAfter(string(src), "\n") {
		if strings.HasPrefix(strings.TrimSpace(line), "//go:embed ") {
			continue
		}
		out.WriteString(line)
	}
	return out.Bytes(), nil
}

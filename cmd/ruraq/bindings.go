// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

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
	"text/template"
	"unicode"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/cmd/bpf2go/gen"

	compiler "ruraq.dev/internal"
)

type bindingsFileModel struct {
	Header  string
	Package string
	Imports []string
	Decls   []string
}

type slogAdapterModel struct {
	Stem          string
	Prefix        string
	LogReaderType string
	NewReaderName string
	RingField     string
	DroppedField  string
	Sites         []slogSiteModel
}

type slogSiteModel struct {
	ID         uint16
	RecordSize int
	Level      int
	Message    string
	File       string
	Line       int
	AttrExprs  []string
}

var bindingsFileTmpl = template.Must(template.New("bindingsFile").Parse(`{{.Header}}

package {{.Package}}

import (
{{- range .Imports}}
	{{.}}
{{- end}}
)
{{range .Decls}}
{{.}}
{{end}}`))

var slogAdapterTmpl = template.Must(template.New("slogAdapter").Parse(`type {{.LogReaderType}} struct {
	rd       *ringbuf.Reader
	dropped  *ebpf.Variable
	wallBase time.Time
	monoBase int64
}

func {{.NewReaderName}}(m *ebpf.Map, dropped *ebpf.Variable) (*{{.LogReaderType}}, error) {
	if m == nil {
		return nil, fmt.Errorf("nil slog ring buffer map")
	}
	rd, err := ringbuf.NewReader(m)
	if err != nil {
		return nil, err
	}
	var mono unix.Timespec
	if err := unix.ClockGettime(unix.CLOCK_MONOTONIC, &mono); err != nil {
		_ = rd.Close()
		return nil, err
	}
	return &{{.LogReaderType}}{rd: rd, dropped: dropped, wallBase: time.Now(), monoBase: mono.Nano()}, nil
}

func (r *{{.LogReaderType}}) Close() error {
	if r == nil || r.rd == nil {
		return nil
	}
	return r.rd.Close()
}

var _ io.Closer = (*{{.LogReaderType}})(nil)

func (r *{{.LogReaderType}}) Dropped() uint64 {
	if r == nil || r.dropped == nil {
		return 0
	}
	var n uint64
	_ = r.dropped.Get(&n)
	return n
}

func (r *{{.LogReaderType}}) All(ctx context.Context) iter.Seq2[slog.Record, error] {
	return func(yield func(slog.Record, error) bool) {
		if r == nil || r.rd == nil {
			yield(slog.Record{}, errors.New("slog reader is closed"))
			return
		}
		if ctx == nil {
			yield(slog.Record{}, errors.New("nil slog reader context"))
			return
		}
		for ctx.Err() == nil {
			r.rd.SetDeadline(time.Now().Add(100 * time.Millisecond))
			sample, err := r.rd.Read()
			if errors.Is(err, os.ErrDeadlineExceeded) {
				continue
			}
			if err != nil {
				if errors.Is(err, ringbuf.ErrClosed) || ctx.Err() != nil {
					return
				}
				yield(slog.Record{}, err)
				return
			}
			record, err := r.decode(sample.RawSample)
			if err != nil {
				if !yield(slog.Record{}, err) {
					return
				}
				continue
			}
			if !yield(record, nil) {
				return
			}
		}
	}
}

func (r *{{.LogReaderType}}) Copy(ctx context.Context, handler slog.Handler) error {
	if handler == nil {
		return errors.New("nil slog handler")
	}
	var result error
	for record, err := range r.All(ctx) {
		if err != nil {
			result = err
			break
		}
		if !handler.Enabled(ctx, record.Level) {
			continue
		}
		if err := handler.Handle(ctx, record); err != nil {
			result = err
			break
		}
	}
	return result
}

func (r *{{.LogReaderType}}) decode(data []byte) (slog.Record, error) {
	if len(data) < 16 {
		return slog.Record{}, fmt.Errorf("short slog record: %d bytes", len(data))
	}
	siteID := binary.LittleEndian.Uint16(data[8:10])
	mono := int64(binary.LittleEndian.Uint64(data[0:8]))
	when := r.wallBase.Add(time.Duration(mono - r.monoBase))
	switch siteID {
{{- range .Sites}}
	case {{.ID}}:
		if len(data) < {{.RecordSize}} {
			return slog.Record{}, fmt.Errorf("short slog record for site {{.ID}}")
		}
		record := slog.NewRecord(when, slog.Level({{.Level}}), {{.Message}}, {{$.Prefix}}SlogPC{{.ID}}())
{{- range .AttrExprs}}
		record.AddAttrs({{.}})
{{- end}}
		return record, nil
{{- end}}
	default:
		return slog.Record{}, fmt.Errorf("unknown slog site ID %d", siteID)
	}
}

func {{.Prefix}}SlogUnsigned(data []byte, offset, size int) uint64 {
	switch size {
	case 1:
		return uint64(data[offset])
	case 2:
		return uint64(binary.LittleEndian.Uint16(data[offset : offset+2]))
	case 4:
		return uint64(binary.LittleEndian.Uint32(data[offset : offset+4]))
	default:
		return binary.LittleEndian.Uint64(data[offset : offset+8])
	}
}

func {{.Prefix}}SlogSigned(data []byte, offset, size int) int64 {
	switch size {
	case 1:
		return int64(int8(data[offset]))
	case 2:
		return int64(int16(binary.LittleEndian.Uint16(data[offset : offset+2])))
	case 4:
		return int64(int32(binary.LittleEndian.Uint32(data[offset : offset+4])))
	default:
		return int64(binary.LittleEndian.Uint64(data[offset : offset+8]))
	}
}

func {{.Prefix}}SlogAddr(data []byte, offset int) netip.Addr {
	var raw [16]byte
	copy(raw[:], data[offset:offset+16])
	if data[offset+16] == 4 {
		var v4 [4]byte
		copy(v4[:], raw[:4])
		return netip.AddrFrom4(v4)
	}
	return netip.AddrFrom16(raw)
}

func {{.Prefix}}SlogCommString(data []byte) string {
	for i, b := range data {
		if b == 0 {
			return string(data[:i])
		}
	}
	return string(data)
}

func {{.Prefix}}SlogString(data []byte, offset, maximum int) string {
	if offset < 0 || offset+2 > len(data) {
		return ""
	}
	n := int(binary.LittleEndian.Uint16(data[offset : offset+2]))
	if n > maximum {
		n = maximum
	}
	start := offset + 2
	if n < 0 || start+n > len(data) {
		return ""
	}
	return string(data[start : start+n])
}
{{range .Sites}}
var {{$.Prefix}}SlogPC{{.ID}}Once sync.Once
var {{$.Prefix}}SlogPC{{.ID}}Value uintptr

func {{$.Prefix}}SlogPC{{.ID}}() uintptr {
	{{$.Prefix}}SlogPC{{.ID}}Once.Do(func() {
		var pcs [1]uintptr
//line {{.File}}:{{.Line}}
		runtime.Callers(1, pcs[:]) /*line zbpf.go:1*/
		{{$.Prefix}}SlogPC{{.ID}}Value = pcs[0]
	})
	return {{$.Prefix}}SlogPC{{.ID}}Value
}
{{end}}
func load{{.Stem}}ObjectsWithLogs(spec *ebpf.CollectionSpec, obj any, opts *ebpf.CollectionOptions) error {
	loaded, ok := obj.(*{{.Stem}}Objects)
	if !ok {
		return spec.LoadAndAssign(obj, opts)
	}
	target := struct {
		*{{.Stem}}Programs
		*{{.Stem}}Maps
		*{{.Stem}}Variables
	}{&loaded.{{.Stem}}Programs, &loaded.{{.Stem}}Maps, &loaded.{{.Stem}}Variables}
	if err := spec.LoadAndAssign(&target, opts); err != nil {
		return err
	}
	logs, err := {{.NewReaderName}}(loaded.{{.RingField}}, loaded.{{.DroppedField}})
	if err != nil {
		_ = loaded.Close()
		return err
	}
	loaded.Logs = logs
	return nil
}
`))

// renderEBPFGoBindings delegates scaffolding to the pinned upstream bpf2go
// generator. The canonical ELF is parsed for symbol inventory, never rewritten.
func renderEBPFGoBindings(pkgName string, mode artifactMode, artifacts []plannedArtifact) ([]byte, error) {
	imports := make(map[string]bool)
	var decls []string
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
			decls = append(decls, chunk)
		}
		if hasSlog && !slogBindingsRendered[stem] {
			if mapFields[".ruraq.slog"] == "" || variableFields["ruraq_slog_dropped"] == "" {
				return nil, fmt.Errorf("ruraq: bpf2go bindings are missing the slog ring buffer or drop counter")
			}
			adapters, err := renderSlogBindingAdapters(stem, logReaderType, mapFields[".ruraq.slog"], variableFields["ruraq_slog_dropped"], slogSites)
			if err != nil {
				return nil, err
			}
			decls = append(decls, string(adapters))
			slogBindingsRendered[stem] = true
		}
	}
	var buf bytes.Buffer
	if err := bindingsFileTmpl.Execute(&buf, bindingsFileModel{
		Header:  generatedGoHeader,
		Package: pkgName,
		Imports: bindingKeys(imports),
		Decls:   decls,
	}); err != nil {
		return nil, fmt.Errorf("ruraq: render generated bindings: %w", err)
	}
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
	newReaderName := "New" + stem + "LogReader"
	if stem == "BPF" {
		newReaderName = "NewLogReader"
	}
	siteModels := make([]slogSiteModel, 0, len(sites))
	for _, site := range sites {
		if strings.ContainsAny(site.File, "\r\n") {
			return nil, fmt.Errorf("ruraq: slog source path for site %d contains a line break", site.ID)
		}
		attrExprs := make([]string, 0, len(site.Fields))
		for _, field := range site.Fields {
			expression, err := slogAttributeExpression(field, stem)
			if err != nil {
				return nil, err
			}
			attrExprs = append(attrExprs, expression)
		}
		siteModels = append(siteModels, slogSiteModel{
			ID:         site.ID,
			RecordSize: int(site.RecordSize),
			Level:      int(site.Level),
			Message:    strconv.Quote(site.Message),
			File:       filepath.ToSlash(site.File),
			Line:       site.Line,
			AttrExprs:  attrExprs,
		})
	}
	var out bytes.Buffer
	if err := slogAdapterTmpl.Execute(&out, slogAdapterModel{
		Stem:          stem,
		Prefix:        stem,
		LogReaderType: logReaderType,
		NewReaderName: newReaderName,
		RingField:     ringField,
		DroppedField:  droppedField,
		Sites:         siteModels,
	}); err != nil {
		return nil, fmt.Errorf("ruraq: render slog binding adapters: %w", err)
	}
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

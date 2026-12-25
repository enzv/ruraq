// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

//go:build !mkdoc

package main

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/build"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"log/slog"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"runtime/pprof"
	"runtime/trace"
	"strings"
	"sync"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/unitchecker"
	"golang.org/x/tools/go/gcexportdata" //nolint:depguard // unitchecker vetx requires gcimporter IExportData/IImportData via gcexportdata.Read/Write

	compiler "ruraq.dev/internal"
)

//go:generate go run -tags=mkdoc .

func main() {
	args, stopDiag, diagErr := startProcessDiagnostics(os.Args[1:])
	if diagErr != nil {
		compiler.NewLogger(os.Stderr, slog.LevelWarn, false).Error(diagErr.Error(), "diagnostic", diagErr)
		os.Exit(1)
	}
	os.Args = append([]string{os.Args[0]}, args...)

	if len(args) > 0 && (args[0] == "-flags" || args[0] == "-V=full" || strings.HasSuffix(args[len(args)-1], ".cfg")) {
		if cfgPath, jsonOut, ok := parseFastVetArgs(args); ok && tryFastNonBPFVetUnit(cfgPath, jsonOut) {
			stopDiag()
			return
		}
		a := *compiler.Analyzer
		origRun := a.Run
		a.Run = func(pass *analysis.Pass) (any, error) {
			defer stopDiag()
			return origRun(pass)
		}
		unitchecker.Main(&a)
		stopDiag()
		return
	}
	logger, err := runInDirWithLogger("", args, os.Stdout, os.Stderr)
	stopDiag()
	if err != nil {
		logger.Error(err.Error(), "diagnostic", err)
		os.Exit(1)
	}
}

const vetxMagic = "vetx"

type vetUnitConfig struct {
	ID                        string            `json:"ID"`
	Dir                       string            `json:"Dir"`
	ImportPath                string            `json:"ImportPath"`
	GoVersion                 string            `json:"GoVersion"`
	GoFiles                   []string          `json:"GoFiles"`
	NonGoFiles                []string          `json:"NonGoFiles"`
	IgnoredFiles              []string          `json:"IgnoredFiles"`
	ImportMap                 map[string]string `json:"ImportMap"`
	PackageFile               map[string]string `json:"PackageFile"`
	PackageVetx               map[string]string `json:"PackageVetx"`
	VetxOnly                  bool              `json:"VetxOnly"`
	VetxOutput                string            `json:"VetxOutput"`
	Stdout                    string            `json:"Stdout"`
	SucceedOnTypecheckFailure bool              `json:"SucceedOnTypecheckFailure"`
}

type vetImporterFunc func(path string) (*types.Package, error)

func (f vetImporterFunc) Import(path string) (*types.Package, error) { return f(path) }

func parseFastVetArgs(args []string) (cfgPath string, jsonOut, ok bool) {
	switch len(args) {
	case 1:
		if strings.HasSuffix(args[0], ".cfg") {
			return args[0], false, true
		}
	case 2:
		if (args[0] == "-json" || args[0] == "-json=true") && strings.HasSuffix(args[1], ".cfg") {
			return args[1], true, true
		}
		if args[0] == "-json=false" && strings.HasSuffix(args[1], ".cfg") {
			return args[1], false, true
		}
	}
	return "", false, false
}

// isVetTestLeaf reports whether cfg describes a non-VetxOnly [*.test] leaf unit
// that cannot be imported by any downstream vet action. External test packages
// (*_test) are always leaves; internal test variants are leaves whenever the
// package directory contains no sibling *_test.go files outside cfg.
func isVetTestLeaf(cfg *vetUnitConfig) bool {
	if cfg.VetxOnly || !strings.HasSuffix(cfg.ID, ".test]") {
		return false
	}
	if strings.HasSuffix(cfg.ImportPath, "_test") {
		return true
	}
	dir := cfg.Dir
	if dir == "" && len(cfg.GoFiles) > 0 {
		dir = filepath.Dir(cfg.GoFiles[0])
	}
	if dir == "" {
		return false
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return false
	}
	inUnit := make(map[string]bool, len(cfg.GoFiles)+len(cfg.IgnoredFiles))
	for _, f := range cfg.GoFiles {
		inUnit[filepath.Base(f)] = true
	}
	for _, f := range cfg.IgnoredFiles {
		inUnit[filepath.Base(f)] = true
	}
	for _, e := range entries {
		if e.IsDir() {
			continue
		}
		name := e.Name()
		if strings.HasSuffix(name, "_test.go") && !inUnit[name] {
			return false
		}
	}
	return true
}

// tryFastNonBPFVetUnit handles a go vet unitchecker invocation for packages
// that neither import ruraq.dev nor contain //ruraq: directives. For leaf
// [*.test] units it emits an empty completed package without parsing GoFiles
// or reading PackageVetx. For importable units it skips function-body
// typechecking, CFG/SSA construction, and analyzer execution, exporting only
// package-level types in unitchecker's vetx format when VetxOutput is
// requested. Any unexpected error returns false to fall back to
// unitchecker.Main.
func tryFastNonBPFVetUnit(cfgPath string, jsonOut bool) bool {
	raw, err := os.ReadFile(cfgPath) //nolint:gosec // cfgPath is the go vet unitchecker config path
	if err != nil {
		return false
	}
	var cfg vetUnitConfig
	if err := json.Unmarshal(raw, &cfg); err != nil || len(cfg.GoFiles) == 0 {
		return false
	}
	relevant, err := vetUnitMayUseRuraq(&cfg)
	if err != nil || relevant {
		return false
	}

	if cfg.VetxOutput != "" {
		var writeErr error
		if isVetTestLeaf(&cfg) {
			writeErr = writeEmptyFastVetxOutput(&cfg)
		} else {
			writeErr = writeFastVetxOutput(&cfg)
		}
		if writeErr != nil {
			return false
		}
	}
	var stdoutData []byte
	if jsonOut {
		stdoutData = []byte("{}\n")
	}
	if cfg.Stdout != "" {
		if err := os.WriteFile(cfg.Stdout, stdoutData, 0o600); err != nil {
			return false
		}
	} else if len(stdoutData) > 0 {
		if _, err := os.Stdout.Write(stdoutData); err != nil {
			return false
		}
	}
	return true
}

func vetUnitMayUseRuraq(cfg *vetUnitConfig) (bool, error) {
	if cfg.ImportPath == "ruraq.dev" {
		return true, nil
	}
	for k, v := range cfg.ImportMap {
		if k == "ruraq.dev" || v == "ruraq.dev" {
			return true, nil
		}
	}
	if _, ok := cfg.PackageVetx["ruraq.dev"]; ok {
		return true, nil
	}
	for _, f := range cfg.GoFiles {
		hasDir, err := fileHasRuraqDirective(f)
		if err != nil {
			return false, err
		}
		if hasDir {
			return true, nil
		}
	}
	return false, nil
}

func readVetxTypes(filename string) ([]byte, error) {
	data, err := os.ReadFile(filename)
	if err != nil {
		return nil, err
	}
	if len(data) < 12 || string(data[:4]) != vetxMagic {
		return nil, fmt.Errorf("invalid vetx header in %s", filename)
	}
	typesLen := binary.LittleEndian.Uint32(data[4:8])
	factsLen := binary.LittleEndian.Uint32(data[8:12])
	if uint64(12)+uint64(typesLen)+uint64(factsLen) > uint64(len(data)) {
		return nil, fmt.Errorf("truncated vetx file %s", filename)
	}
	return data[12 : 12+typesLen], nil
}

func writeEmptyFastVetxOutput(cfg *vetUnitConfig) error {
	fset := token.NewFileSet()
	pkg := types.NewPackage(cfg.ImportPath, "test")
	pkg.MarkComplete()
	return writeVetxPackage(cfg.VetxOutput, fset, pkg)
}

func writeFastVetxOutput(cfg *vetUnitConfig) error {
	fset := token.NewFileSet()
	files := make([]*ast.File, 0, len(cfg.GoFiles))
	for _, name := range cfg.GoFiles {
		f, err := parser.ParseFile(fset, name, nil, parser.SkipObjectResolution)
		if err != nil {
			return err
		}
		for _, decl := range f.Decls {
			if fd, ok := decl.(*ast.FuncDecl); ok && fd.Body != nil {
				fd.Body.List = nil
			}
		}
		files = append(files, f)
	}

	imports := make(map[string]*types.Package)
	importer := vetImporterFunc(func(importPath string) (*types.Package, error) {
		pkgPath, ok := cfg.ImportMap[importPath]
		if !ok {
			return nil, fmt.Errorf("unresolved import %q", importPath)
		}
		if pkgPath == "unsafe" {
			return types.Unsafe, nil
		}
		if pkg, ok := imports[pkgPath]; ok && pkg.Complete() {
			return pkg, nil
		}
		vetxFile, ok := cfg.PackageVetx[pkgPath]
		if !ok {
			return nil, fmt.Errorf("missing vetx file for %q", pkgPath)
		}
		typesData, err := readVetxTypes(vetxFile)
		if err != nil {
			return nil, err
		}
		prefixed := make([]byte, 1+len(typesData))
		prefixed[0] = 'i'
		copy(prefixed[1:], typesData)
		return gcexportdata.Read(bytes.NewReader(prefixed), fset, imports, pkgPath)
	})

	tc := &types.Config{
		Importer:         importer,
		Sizes:            types.SizesFor("gc", build.Default.GOARCH),
		GoVersion:        cfg.GoVersion,
		IgnoreFuncBodies: true,
		FakeImportC:      true,
	}
	pkg, err := tc.Check(cfg.ImportPath, fset, files, nil)
	if err != nil {
		return err
	}
	return writeVetxPackage(cfg.VetxOutput, fset, pkg)
}

func writeVetxPackage(outPath string, fset *token.FileSet, pkg *types.Package) error {
	var exportBuf bytes.Buffer
	if err := gcexportdata.Write(&exportBuf, fset, pkg); err != nil {
		return err
	}
	exported := exportBuf.Bytes()
	if len(exported) == 0 || exported[0] != 'i' {
		return errors.New("unexpected gcexportdata format")
	}
	typesData := exported[1:]
	if len(typesData) > math.MaxUint32 {
		return errors.New("export data exceeds uint32 length")
	}

	out := make([]byte, 12+len(typesData))
	copy(out[0:4], vetxMagic)
	binary.LittleEndian.PutUint32(out[4:8], uint32(len(typesData)))
	binary.LittleEndian.PutUint32(out[8:12], 0)
	copy(out[12:], typesData)
	return os.WriteFile(outPath, out, 0o600)
}

// startProcessDiagnostics consumes leading internal profile flags before a
// subcommand or unitchecker invocation and returns the remaining arguments plus
// an idempotent stop function that flushes and closes any active profiles.
func startProcessDiagnostics(args []string) ([]string, func(), error) {
	var (
		cpuPath   string
		memPath   string
		tracePath string
	)
	i := 0
	for i < len(args) {
		arg := args[i]
		if arg == "-cpuprofile" {
			if i+1 >= len(args) || args[i+1] == "" {
				return nil, nil, compiler.FormatError("ruraq: flag %s requires a file path", arg)
			}
			cpuPath = args[i+1]
			i += 2
			continue
		}
		if val, ok := strings.CutPrefix(arg, "-cpuprofile="); ok {
			if val == "" {
				return nil, nil, compiler.FormatError("ruraq: flag -cpuprofile requires a file path")
			}
			cpuPath = val
			i++
			continue
		}
		if arg == "-memprofile" {
			if i+1 >= len(args) || args[i+1] == "" {
				return nil, nil, compiler.FormatError("ruraq: flag %s requires a file path", arg)
			}
			memPath = args[i+1]
			i += 2
			continue
		}
		if val, ok := strings.CutPrefix(arg, "-memprofile="); ok {
			if val == "" {
				return nil, nil, compiler.FormatError("ruraq: flag -memprofile requires a file path")
			}
			memPath = val
			i++
			continue
		}
		if arg == "-traceprofile" {
			if i+1 >= len(args) || args[i+1] == "" {
				return nil, nil, compiler.FormatError("ruraq: flag %s requires a file path", arg)
			}
			tracePath = args[i+1]
			i += 2
			continue
		}
		if val, ok := strings.CutPrefix(arg, "-traceprofile="); ok {
			if val == "" {
				return nil, nil, compiler.FormatError("ruraq: flag -traceprofile requires a file path")
			}
			tracePath = val
			i++
			continue
		}
		break
	}
	if i == 0 {
		return args, func() {}, nil
	}

	var (
		cpuFile      *os.File
		cpuStarted   bool
		memFile      *os.File
		traceFile    *os.File
		traceStarted bool
	)
	cleanup := func() {
		if traceStarted {
			trace.Stop()
			traceStarted = false
		}
		if traceFile != nil {
			_ = traceFile.Close()
			traceFile = nil
		}
		if memFile != nil {
			_ = memFile.Close()
			memFile = nil
		}
		if cpuStarted {
			pprof.StopCPUProfile()
			cpuStarted = false
		}
		if cpuFile != nil {
			_ = cpuFile.Close()
			cpuFile = nil
		}
	}

	if cpuPath != "" {
		f, err := os.Create(cpuPath) //nolint:gosec // cpuPath is explicitly specified by the CLI caller
		if err != nil {
			cleanup()
			return nil, nil, compiler.WrapError("ruraq: create cpu profile", err)
		}
		cpuFile = f
		if err := pprof.StartCPUProfile(cpuFile); err != nil {
			cleanup()
			return nil, nil, compiler.WrapError("ruraq: start cpu profile", err)
		}
		cpuStarted = true
	}
	if tracePath != "" {
		f, err := os.Create(tracePath) //nolint:gosec // tracePath is explicitly specified by the CLI caller
		if err != nil {
			cleanup()
			return nil, nil, compiler.WrapError("ruraq: create trace profile", err)
		}
		traceFile = f
		if err := trace.Start(traceFile); err != nil {
			cleanup()
			return nil, nil, compiler.WrapError("ruraq: start trace profile", err)
		}
		traceStarted = true
	}
	if memPath != "" {
		f, err := os.Create(memPath) //nolint:gosec // memPath is explicitly specified by the CLI caller
		if err != nil {
			cleanup()
			return nil, nil, compiler.WrapError("ruraq: create memory profile", err)
		}
		memFile = f
	}

	var once sync.Once
	stop := func() {
		once.Do(func() {
			if cpuStarted {
				pprof.StopCPUProfile()
			}
			if cpuFile != nil {
				_ = cpuFile.Close()
			}
			if memFile != nil {
				runtime.GC()
				if heap := pprof.Lookup("heap"); heap != nil {
					_ = heap.WriteTo(memFile, 0)
				}
				_ = memFile.Close()
			}
			if traceStarted {
				trace.Stop()
			}
			if traceFile != nil {
				_ = traceFile.Close()
			}
		})
	}
	return args[i:], stop, nil
}

func run(args []string, stdout, stderr io.Writer) error {
	return runInDir("", args, stdout, stderr)
}

func runInDir(dir string, args []string, stdout, stderr io.Writer) error {
	_, err := runInDirWithLogger(dir, args, stdout, stderr)
	return err
}

func runInDirWithLogger(dir string, args []string, stdout, stderr io.Writer) (*slog.Logger, error) {
	logger := cliLoggerFromArgs(args, stderr)
	if len(args) == 0 {
		_ = writeUsage(stderr)
		return logger, errors.New("ruraq: expected a subcommand")
	}
	switch args[0] {
	case "-h", "--help":
		return logger, writeUsage(stdout)
	case "help":
		return logger, runHelp(args[1:], stdout)
	case "build":
		err := runBuildWithLogger(dir, args[1:], stdout, stderr, &logger)
		return logger, err
	case "list":
		err := runListWithLogger(dir, args[1:], stdout, stderr, &logger)
		return logger, err
	case "inspect":
		err := runInspectWithLogger(dir, args[1:], stdout, stderr, &logger)
		return logger, err
	case "verify":
		err := runVerifyWithLogger(dir, args[1:], stdout, stderr, &logger)
		return logger, err
	default:
		_ = writeUsage(stderr)
		return logger, compiler.FormatError("ruraq: unknown command %q", args[0])
	}
}

func runHelp(args []string, stdout io.Writer) error {
	if len(args) == 0 {
		return writeUsage(stdout)
	}
	if len(args) > 1 {
		return errors.New("ruraq help: usage: ruraq help [command | topic]")
	}
	return writeHelp(stdout, args[0])
}

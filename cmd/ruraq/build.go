// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"errors"
	"flag"
	"fmt"
	"io"
	"log/slog"
	"os"
	"path"
	"path/filepath"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"sync/atomic"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
	"ruraq.dev"
	compiler "ruraq.dev/internal"
	"ruraq.dev/internal/loader"
)

// buildCompileCount tracks full compiler invocations for tests verifying cache hits.
var buildCompileCount atomic.Int64

// buildPackageLoadCount tracks go/packages loads across the build pipeline for
// tests verifying closure reuse on cache misses.
var buildPackageLoadCount atomic.Int64

type cliLoggingOptions struct {
	verbose   bool
	debug     string
	debugSet  bool
	logFormat string
}

func addLoggingFlags(flags *flag.FlagSet, opts *cliLoggingOptions) {
	flags.BoolVar(&opts.verbose, "v", false, "enable Info logs (build also prints compiled entries and outputs)")
	flags.StringVar(&opts.debug, "debug", "", "enable Debug logs: all or load,mir,analyze,lower,regalloc,emit,verify (default: RURAQ_DEBUG)")
	flags.StringVar(&opts.logFormat, "log-format", "text", "log format: text or json")
}

func configureCLILogger(opts cliLoggingOptions, stderr io.Writer, debugWasSet bool) (*slog.Logger, error) {
	if !debugWasSet {
		opts.debug = os.Getenv("RURAQ_DEBUG")
	}
	level := slog.LevelWarn
	if opts.verbose {
		level = slog.LevelInfo
	}
	var phases []compiler.Phase
	if opts.debug != "" {
		level = slog.LevelDebug
		if opts.debug != "all" {
			for _, name := range strings.Split(opts.debug, ",") {
				name = strings.TrimSpace(name)
				phase, ok := cliPhase(name)
				if !ok {
					return nil, compiler.FormatError("ruraq: unknown debug phase %q", name)
				}
				phases = append(phases, phase)
			}
		}
	}
	jsonFormat := false
	switch opts.logFormat {
	case "", "text":
	case "json":
		jsonFormat = true
	default:
		return nil, compiler.FormatError("ruraq: unknown log format %q (want text or json)", opts.logFormat)
	}
	return compiler.NewLogger(stderr, level, jsonFormat, phases...), nil
}

func cliPhase(name string) (compiler.Phase, bool) {
	switch name {
	case "load":
		return compiler.PhaseLoad, true
	case "mir":
		return compiler.PhaseMIR, true
	case "analyze":
		return compiler.PhaseAnalyze, true
	case "lower":
		return compiler.PhaseLower, true
	case "regalloc":
		return compiler.PhaseRegalloc, true
	case "emit":
		return compiler.PhaseEmit, true
	case "verify":
		return compiler.PhaseVerify, true
	default:
		return "", false
	}
}

// cliLoggerFromArgs provides the error boundary with the requested format even
// when a subcommand fails while parsing its flags. The command parser replaces
// it with the same logger after validating its options.
func cliLoggerFromArgs(args []string, stderr io.Writer) *slog.Logger {
	opts := cliLoggingOptions{logFormat: "text"}
	debugWasSet := false
	for i := 1; i < len(args); i++ {
		arg := args[i]
		if arg == "--" {
			break
		}
		name, value, hasValue := strings.Cut(strings.TrimLeft(arg, "-"), "=")
		switch name {
		case "v":
			opts.verbose = !hasValue || value == "true"
		case "debug":
			debugWasSet = true
			if hasValue {
				opts.debug = value
			} else if i+1 < len(args) {
				i++
				opts.debug = args[i]
			}
		case "log-format":
			if hasValue {
				opts.logFormat = value
			} else if i+1 < len(args) {
				i++
				opts.logFormat = args[i]
			}
		}
	}
	logger, err := configureCLILogger(opts, stderr, debugWasSet)
	if err != nil {
		return compiler.NewLogger(stderr, slog.LevelWarn, false)
	}
	return logger
}

func flagSetWasSet(flags *flag.FlagSet, wanted string) bool {
	set := false
	flags.Visit(func(f *flag.Flag) {
		if f.Name == wanted {
			set = true
		}
	})
	return set
}

func resolveWorkingDir(dir string) (string, error) {
	if dir == "" {
		wd, err := os.Getwd()
		if err != nil {
			return "", compiler.WrapError("ruraq: get working directory", err)
		}
		return wd, nil
	}
	abs, err := filepath.Abs(dir)
	if err != nil {
		return "", compiler.WrapError("ruraq: resolve working directory", err)
	}
	return abs, nil
}

func newCompiler() *compiler.Compiler {
	return compiler.NewCompiler(reflect.TypeOf(ruraq.Tracepoint{}).PkgPath())
}

func newCompilerWithLogger(logger *slog.Logger) *compiler.Compiler {
	c := newCompiler()
	c.SetLogger(logger)
	return c
}

type buildOptions struct {
	cliLoggingOptions
	output        string
	entry         string
	license       string
	tags          string
	kernelBTFPath string
	forceRebuild  bool
	split         bool
	elfOnly       bool
	check         bool
	patterns      []string
}

var buildCommandDoc = helpEntry{
	Name:      "build",
	UsageLine: "ruraq build [flags] [packages]",
	Short:     "compile Go packages into BPF objects",
	Long: `Build compiles Go packages into BPF ELF objects and generates package-native
zbpf.go integration. BTF and supported CO-RE relocations are enabled by default.

The output option selects an ELF file or output directory. Use -split to emit
one object per selected entry, or -elf-only to omit generated Go bindings.
Use -check to verify that generated artifacts match the files on disk, or -a to
force rebuilding packages that are already cached. Use -v to print compiled
entries and enable Info logs, or -debug to enable phase logs.

Go build tags are passed with -tags. Use -entry to select an entry function,
-license to set the BPF license, and -kernel-btf to provide reference BTF.

When running go vet -vettool=$(go tool -n ruraq) across large monorepos,
scoping the command to datapath package subtrees (for example
./pkg/datapath/...) or persisting GOCACHE in CI avoids redundant cmd/go
vet-action overhead on unrelated packages.
`,
}

func newBuildFlagSet(opts *buildOptions, output io.Writer) *flag.FlagSet {
	flags := flag.NewFlagSet("ruraq build", flag.ContinueOnError)
	flags.SetOutput(output)
	flags.Usage = func() { commandUsage(output, buildCommandDoc, flags) }
	flags.BoolVar(&opts.forceRebuild, "a", false, "force rebuilding of packages that are already up-to-date")
	flags.StringVar(&opts.output, "o", "", "output ELF file or directory")
	flags.StringVar(&opts.entry, "entry", "", "select an eBPF entry function")
	flags.StringVar(&opts.license, "license", "GPL", "eBPF program license")
	flags.StringVar(&opts.tags, "tags", "", "comma-separated Go build tags")
	flags.StringVar(&opts.kernelBTFPath, "kernel-btf", "", "override default kernel BTF (/sys/kernel/btf/vmlinux) with a file or directory")
	flags.BoolVar(&opts.split, "split", false, "emit one ELF object per selected entry")
	flags.BoolVar(&opts.elfOnly, "elf-only", false, "emit raw ELF objects only without generating zbpf.go")
	flags.BoolVar(&opts.check, "check", false, "verify generated artifacts match disk without writing")
	addLoggingFlags(flags, &opts.cliLoggingOptions)
	return flags
}

func parseBuildOptions(args []string, helpOut io.Writer) (buildOptions, bool, error) {
	var opts buildOptions
	flags := newBuildFlagSet(&opts, helpOut)

	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return buildOptions{}, true, nil
		}
		return buildOptions{}, false, err
	}
	opts.debugSet = flagSetWasSet(flags, "debug")
	if opts.check && opts.elfOnly {
		return buildOptions{}, false, errors.New("ruraq: -check cannot be combined with -elf-only")
	}
	opts.patterns = flags.Args()
	if len(opts.patterns) == 0 {
		opts.patterns = []string{"."}
	}
	return opts, false, nil
}

func runBuildWithLogger(dir string, args []string, stdout, stderr io.Writer, loggerOut **slog.Logger) error {
	opts, helpShown, err := parseBuildOptions(args, stderr)
	if loggerOut != nil {
		*loggerOut = cliLoggerFromArgs(append([]string{"build"}, args...), stderr)
	}
	if err != nil {
		return err
	}
	if helpShown {
		return nil
	}
	logger, err := configureCLILogger(opts.cliLoggingOptions, stderr, opts.debugSet)
	if err != nil {
		return err
	}
	if loggerOut != nil {
		*loggerOut = logger
	}

	workingDir, err := resolveWorkingDir(dir)
	if err != nil {
		return err
	}
	buildTags, err := parseBuildTags(opts.tags)
	if err != nil {
		return err
	}
	options := &compiler.Options{
		Logger:     logger,
		BuildTags:  buildTags,
		License:    opts.license,
		EnableBTF:  true,
		EnableCORE: true,
	}

	if opts.elfOnly {
		return runBuildELFOnly(workingDir, opts, options, stderr, logger)
	}
	return runBuildGenerated(workingDir, opts, options, stderr, logger)
}

func populateKernelBTF(workingDir, kernelBTFPath string, options *compiler.Options) error {
	if kernelBTFPath == "" {
		return nil
	}
	kernelBTF, err := loadReferenceKernelBTF(kernelBTFPath, workingDir)
	if err != nil {
		return err
	}
	options.KernelBTF = kernelBTF
	return nil
}

func missPatternsAndDirs(workingDir string, missPkgs []*loader.DiscoveredPackage, fallbackPatterns []string) (patterns, dirs []string, usedFallback bool) {
	seenPatterns := make(map[string]bool, len(missPkgs))
	patterns = make([]string, 0, len(missPkgs))
	dirs = make([]string, 0, len(missPkgs))
	for _, pkg := range missPkgs {
		p := packagePatternForDiscovered(workingDir, pkg)
		if p == "" {
			return fallbackPatterns, nil, true
		}
		if !seenPatterns[p] {
			seenPatterns[p] = true
			patterns = append(patterns, p)
		}
		if pkg != nil && pkg.Dir != "" {
			dirs = append(dirs, pkg.Dir)
		}
	}
	return patterns, dirs, false
}

func runBuildGenerated(workingDir string, opts buildOptions, options *compiler.Options, stderr io.Writer, logger *slog.Logger) error {
	if allGoFiles(opts.patterns) {
		return errors.New("ruraq: generated mode requires Go packages, not individual .go files; use -elf-only for file-list compilation")
	}
	multiplePackageRequest := isMultiplePackageRequest(opts.patterns)
	if opts.output != "" && multiplePackageRequest {
		return errors.New("ruraq: -o cannot be used with multi-package generated builds")
	}

	mode := artifactModeGrouped
	if opts.split {
		mode = artifactModeSplit
	}

	comp := newCompilerWithLogger(logger)
	defer comp.ReleaseSSA()
	defer func() { buildPackageLoadCount.Add(int64(comp.PackageLoadCount())) }()

	disc, discovered, err := discoverBuildTargets(comp, workingDir, opts, options.BuildTags, true)
	if err != nil {
		return err
	}

	var plans []packagePlan
	cachedPlanPaths := make(map[string]bool)
	var emptyOwned []emptyOwnedPackage
	var missPkgs []*loader.DiscoveredPackage
	var missPatterns []string
	var missDirs []string
	useFallbackOverlay := !discovered
	missKeys := make(map[string]string)

	if discovered {
		if len(disc.candidates) == 0 && len(disc.uncachedTargets) == 0 && len(disc.emptyOwned) == 0 {
			if opts.entry != "" {
				return compiler.FormatError("ruraq: entry %q not found in the selected Go packages", opts.entry)
			}
			if multiplePackageRequest {
				return nil
			}
			return errors.New("ruraq: no supported eBPF entry found in the selected Go package")
		}

		emptyOwned = append(emptyOwned, disc.emptyOwned...)
		for i := range disc.candidates {
			cand := &disc.candidates[i]
			if disc.cacheDir != "" && cand.cacheKey != "" && !opts.forceRebuild {
				if entries, ok := readCacheTar(disc.cacheDir, cand.cacheKey); ok {
					plan, handled, planErr := planCachedGeneratedPackage(cand.pkg, opts, entries)
					if planErr != nil {
						return planErr
					}
					if handled {
						plans = append(plans, plan)
						cachedPlanPaths[plan.packagePath] = true
						continue
					}
				}
			}
			missPkgs = append(missPkgs, cand.pkg)
			if cand.cacheKey != "" {
				missKeys[cand.pkg.ImportPath] = cand.cacheKey
			}
		}
		missPkgs = append(missPkgs, disc.uncachedTargets...)
		if len(missPkgs) > 0 {
			missPatterns, missDirs, useFallbackOverlay = missPatternsAndDirs(workingDir, missPkgs, opts.patterns)
		}
	} else {
		missPatterns = opts.patterns
	}

	type freshCacheWrite struct {
		key     string
		entries []cacheEntry
	}
	var freshCacheWrites []freshCacheWrite

	if len(missPatterns) > 0 {
		if err := populateKernelBTF(workingDir, opts.kernelBTFPath, options); err != nil {
			return err
		}

		var pkgs []compiler.CompiledPackage
		if subsetDirs, ok := closureCoversPackages(disc.closure, missPkgs); ok {
			buildCompileCount.Add(1)
			pkgs, err = comp.CompileClosureSubset(disc.closure, subsetDirs, opts.entry, opts.split, options)
		} else {
			var overlay map[string][]byte
			if useFallbackOverlay {
				overlay, err = buildBootstrapOverlay(workingDir, missPatterns)
			} else {
				overlay, err = buildBootstrapOverlayForDirs(missDirs)
			}
			if err != nil {
				return err
			}
			options.Overlay = overlay

			buildCompileCount.Add(1)
			pkgs, err = comp.CompilePackages(workingDir, missPatterns, opts.entry, opts.split, options)
		}
		if err != nil {
			return compiler.FormatBuildError(workingDir, err)
		}

		for _, pkg := range pkgs {
			if pkg.Library {
				return compiler.FormatError("ruraq: package %s contains only //ruraq:export functions; linkable BPF library objects require -elf-only", pkg.PackagePath)
			}
			if len(pkg.Objects) == 0 {
				owned, ownedErr := findEmptyOwnedPackage(pkg.PackagePath, pkg.PackageDir)
				if ownedErr != nil {
					return ownedErr
				}
				if owned != nil {
					emptyOwned = append(emptyOwned, *owned)
				}
				continue
			}

			entries := make([]compiledEntry, 0, len(pkg.Objects))
			for _, obj := range pkg.Objects {
				entries = append(entries, compiledEntry{
					entry:  obj.Entry,
					object: obj.Object,
				})
			}
			plan, planErr := planPackageArtifacts(packagePlanInput{
				packagePath:  pkg.PackagePath,
				packageName:  pkg.PackageName,
				packageDir:   pkg.PackageDir,
				isMainModule: pkg.IsMainModule,
				mode:         mode,
				output:       opts.output,
				entries:      entries,
			})
			if planErr != nil {
				return planErr
			}
			plans = append(plans, plan)
			if disc.cacheDir != "" {
				if key := missKeys[pkg.PackagePath]; key != "" {
					if cacheEntries := generatedCacheEntriesForPackage(pkg, plan, opts.output, mode); len(cacheEntries) > 0 {
						freshCacheWrites = append(freshCacheWrites, freshCacheWrite{
							key:     key,
							entries: cacheEntries,
						})
					}
				}
			}
		}
	}

	sort.Slice(plans, func(i, j int) bool {
		return plans[i].packagePath < plans[j].packagePath
	})
	sort.Slice(emptyOwned, func(i, j int) bool {
		return emptyOwned[i].packagePath < emptyOwned[j].packagePath
	})

	// Validate explicit entry selection before reporting or touching any
	// previously managed packages so a mistyped -entry never triggers cleanup.
	if opts.entry != "" && len(plans) == 0 {
		return compiler.FormatError("ruraq: entry %q not found in the selected Go packages", opts.entry)
	}
	if len(plans) == 0 && len(emptyOwned) == 0 {
		if multiplePackageRequest {
			return nil
		}
		return errors.New("ruraq: no supported eBPF entry found in the selected Go package")
	}

	writeFreshCaches := func() {
		if disc.cacheDir == "" || len(emptyOwned) != 0 {
			return
		}
		for _, w := range freshCacheWrites {
			_ = writeCacheTar(disc.cacheDir, w.key, w.entries)
		}
	}

	if opts.check {
		if err := checkPackagePlans(plans, emptyOwned); err != nil {
			return err
		}
		writeFreshCaches()
		if opts.verbose {
			for _, plan := range plans {
				suffix := ""
				if cachedPlanPaths[plan.packagePath] {
					suffix = " (cached)"
				}
				_, _ = fmt.Fprintf(stderr, "ruraq: checked %s (%d artifacts, %s)%s\n", plan.packagePath, len(plan.artifacts), generatedGoFileName, suffix)
			}
		}
		return nil
	}

	if err := publishPackagePlans(plans, emptyOwned); err != nil {
		return err
	}
	writeFreshCaches()
	if opts.verbose {
		for _, plan := range plans {
			suffix := ""
			if cachedPlanPaths[plan.packagePath] {
				suffix = " (cached)"
			}
			for _, a := range plan.artifacts {
				_, _ = fmt.Fprintf(stderr, "ruraq: wrote %s (%s)%s\n", a.absPath, plan.packagePath, suffix)
			}
			_, _ = fmt.Fprintf(stderr, "ruraq: wrote %s (%s)%s\n", plan.goFilePath, plan.packagePath, suffix)
		}
	}
	return nil
}

func planCachedGeneratedPackage(target *loader.DiscoveredPackage, opts buildOptions, entries []cacheEntry) (packagePlan, bool, error) {
	if target == nil || target.Dir == "" || target.Name == "" || target.Module == nil || !target.Module.Main {
		return packagePlan{}, false, nil
	}
	var goSource []byte
	var hasGoSource bool
	var elfEntries []cacheEntry
	for _, e := range entries {
		if e.name == generatedGoFileName {
			goSource = e.data
			hasGoSource = true
			continue
		}
		if err := verifyReadableELF(e.data, e.name); err != nil {
			return packagePlan{}, false, nil
		}
		elfEntries = append(elfEntries, e)
	}
	if !hasGoSource || len(elfEntries) == 0 || (!opts.split && len(elfEntries) != 1) {
		return packagePlan{}, false, nil
	}

	mode := artifactModeGrouped
	if opts.split {
		mode = artifactModeSplit
	}

	if opts.output == "" {
		absDir, err := filepath.Abs(target.Dir)
		if err != nil {
			return packagePlan{}, true, fmt.Errorf("ruraq: resolve package directory %q: %w", target.Dir, err)
		}
		goFilePath := filepath.Join(absDir, generatedGoFileName)
		prevEmbeds, err := checkExistingGeneratedGoFile(goFilePath)
		if err != nil {
			return packagePlan{}, true, err
		}
		sourceFiles, err := packageGoSourceSet(absDir)
		if err != nil {
			return packagePlan{}, true, err
		}
		artifacts := make([]plannedArtifact, 0, len(elfEntries))
		for _, e := range elfEntries {
			absPath, embedPath, err := validateEmbedOutputPath(absDir, e.name, sourceFiles)
			if err != nil {
				return packagePlan{}, true, err
			}
			artifacts = append(artifacts, plannedArtifact{
				embedPath: embedPath,
				absPath:   absPath,
				elf:       e.data,
			})
		}
		if err := checkGeneratedIdentifierCollisions(absDir, goFilePath, goSource); err != nil {
			return packagePlan{}, true, err
		}
		return packagePlan{
			packagePath:        target.ImportPath,
			packageName:        target.Name,
			packageDir:         absDir,
			mode:               mode,
			artifacts:          artifacts,
			goFilePath:         goFilePath,
			goSource:           goSource,
			previousEmbedPaths: prevEmbeds,
		}, true, nil
	}

	compiled := make([]compiledEntry, 0, len(elfEntries))
	for _, e := range elfEntries {
		entryName := ""
		if opts.split {
			spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(e.data))
			if err != nil || len(spec.Programs) != 1 {
				return packagePlan{}, false, nil
			}
			for name := range spec.Programs {
				entryName = name
			}
		}
		compiled = append(compiled, compiledEntry{entry: entryName, object: e.data})
	}
	plan, err := planPackageArtifacts(packagePlanInput{
		packagePath:  target.ImportPath,
		packageName:  target.Name,
		packageDir:   target.Dir,
		isMainModule: true,
		mode:         mode,
		output:       opts.output,
		entries:      compiled,
	})
	if err != nil {
		return packagePlan{}, true, err
	}
	return plan, true, nil
}

func generatedCacheEntriesForPackage(pkg compiler.CompiledPackage, plan packagePlan, output string, mode artifactMode) []cacheEntry {
	if output == "" {
		entries := make([]cacheEntry, 0, len(plan.artifacts)+1)
		for _, a := range plan.artifacts {
			entries = append(entries, cacheEntry{name: a.embedPath, data: a.elf})
		}
		entries = append(entries, cacheEntry{name: generatedGoFileName, data: plan.goSource})
		return entries
	}
	var artifacts []plannedArtifact
	if mode == artifactModeGrouped {
		if len(pkg.Objects) != 1 {
			return nil
		}
		name := defaultGroupedELFName(pkg.PackagePath, pkg.PackageName)
		artifacts = []plannedArtifact{{
			id:        "default",
			entry:     pkg.Objects[0].Entry,
			embedPath: name,
			elf:       pkg.Objects[0].Object,
		}}
	} else {
		objs := append([]compiler.PackageObject(nil), pkg.Objects...)
		sort.Slice(objs, func(i, j int) bool { return objs[i].Entry < objs[j].Entry })
		for _, obj := range objs {
			name := strings.ToLower(obj.Entry) + ".bpf.o"
			artifacts = append(artifacts, plannedArtifact{
				id:        obj.Entry,
				entry:     obj.Entry,
				embedPath: name,
				elf:       obj.Object,
			})
		}
	}
	goSrc, err := renderEBPFGoBindings(pkg.PackageName, mode, artifacts)
	if err != nil {
		return nil
	}
	entries := make([]cacheEntry, 0, len(artifacts)+1)
	for _, a := range artifacts {
		entries = append(entries, cacheEntry{name: a.embedPath, data: a.elf})
	}
	entries = append(entries, cacheEntry{name: generatedGoFileName, data: goSrc})
	return entries
}

type elfOnlyCacheWrite struct {
	key     string
	entries []cacheEntry
}

type cachedELFOutput struct {
	pkgPath string
	name    string
	data    []byte
}

func elfOnlyCacheEntries(objects []compiler.PackageObject, split bool, patterns []string) []cacheEntry {
	if split {
		entries := make([]cacheEntry, 0, len(objects))
		for _, obj := range objects {
			entries = append(entries, cacheEntry{name: strings.ToLower(obj.Entry) + ".o", data: obj.Object})
		}
		return entries
	}
	if len(objects) == 1 {
		return []cacheEntry{{name: defaultObjectName(objects[0], patterns), data: objects[0].Object}}
	}
	return nil
}

func validateCachedELFOnlyEntries(entries []cacheEntry, split bool) bool {
	if len(entries) == 0 || (!split && len(entries) != 1) {
		return false
	}
	for _, e := range entries {
		if err := verifyReadableELF(e.data, e.name); err != nil {
			return false
		}
	}
	return true
}

func runBuildELFOnly(workingDir string, opts buildOptions, options *compiler.Options, stderr io.Writer, logger *slog.Logger) error {
	multiplePackageRequest := isMultiplePackageRequest(opts.patterns)
	if opts.output == "" && multiplePackageRequest {
		return errors.New("ruraq: multi-package -elf-only builds require an explicit output directory (-o dir/)")
	}

	comp := newCompilerWithLogger(logger)
	defer comp.ReleaseSSA()
	defer func() { buildPackageLoadCount.Add(int64(comp.PackageLoadCount())) }()

	if allGoFiles(opts.patterns) {
		return runBuildELFOnlySingleTarget(comp, workingDir, opts, options, stderr)
	}

	disc, discovered, err := discoverBuildTargets(comp, workingDir, opts, options.BuildTags, false)
	if err != nil {
		return err
	}
	if !discovered {
		return compileAndWriteELFOnlySingle(comp, nil, workingDir, opts, options, buildCacheKey{}, false, stderr)
	}
	if len(disc.candidates) == 0 && len(disc.uncachedTargets) == 0 {
		if opts.entry != "" {
			return compiler.FormatError("ruraq: entry %q not found in the selected Go packages", opts.entry)
		}
		return errors.New("ruraq: no supported eBPF entry found in the selected Go package")
	}

	if !multiplePackageRequest {
		if len(disc.candidates) == 1 && len(disc.uncachedTargets) == 0 {
			cand := &disc.candidates[0]
			if disc.cacheDir != "" && cand.cacheKey != "" && !opts.forceRebuild {
				if entries, ok := readCacheTar(disc.cacheDir, cand.cacheKey); ok {
					if handled, applyErr := applyCachedELFOnlyBuild(workingDir, cand.pkg, opts, entries, stderr); handled {
						return applyErr
					}
				}
			}
			key := buildCacheKey{dir: disc.cacheDir, key: cand.cacheKey, target: cand.pkg}
			var closure *loader.LoadedClosure
			if _, ok := closureCoversPackages(disc.closure, []*loader.DiscoveredPackage{cand.pkg}); ok {
				closure = disc.closure
			}
			return compileAndWriteELFOnlySingle(comp, closure, workingDir, opts, options, key, disc.cacheDir != "" && cand.cacheKey != "", stderr)
		}
		var closure *loader.LoadedClosure
		if len(disc.candidates) == 0 {
			if _, ok := closureCoversPackages(disc.closure, disc.uncachedTargets); ok {
				closure = disc.closure
			}
		}
		return compileAndWriteELFOnlySingle(comp, closure, workingDir, opts, options, buildCacheKey{}, false, stderr)
	}

	return runBuildELFOnlyMulti(comp, workingDir, opts, options, disc, stderr)
}

func runBuildELFOnlySingleTarget(comp *compiler.Compiler, workingDir string, opts buildOptions, options *compiler.Options, stderr io.Writer) error {
	cacheKey, closure, hasCacheKey := loadFileListClosure(comp, workingDir, opts, options.BuildTags)
	if hasCacheKey && !opts.forceRebuild {
		if entries, ok := readCacheTar(cacheKey.dir, cacheKey.key); ok {
			if handled, err := applyCachedELFOnlyBuild(workingDir, cacheKey.target, opts, entries, stderr); handled {
				return err
			}
		}
	}
	return compileAndWriteELFOnlySingle(comp, closure, workingDir, opts, options, cacheKey, hasCacheKey, stderr)
}

func compileAndWriteELFOnlySingle(comp *compiler.Compiler, closure *loader.LoadedClosure, workingDir string, opts buildOptions, options *compiler.Options, cacheKey buildCacheKey, hasCacheKey bool, stderr io.Writer) error {
	if err := populateKernelBTF(workingDir, opts.kernelBTFPath, options); err != nil {
		return err
	}

	buildCompileCount.Add(1)
	var pkgs []compiler.CompiledPackage
	var err error
	if closure != nil {
		pkgs, err = comp.CompileClosureSubset(closure, nil, opts.entry, opts.split, options)
	} else {
		pkgs, err = comp.CompilePackages(workingDir, opts.patterns, opts.entry, opts.split, options)
	}
	if err != nil {
		return compiler.FormatBuildError(workingDir, err)
	}
	var objects []compiler.PackageObject
	for _, pkg := range pkgs {
		objects = append(objects, pkg.Objects...)
	}

	if len(objects) == 0 {
		if opts.entry != "" {
			return compiler.FormatError("ruraq: entry %q not found in the selected Go packages", opts.entry)
		}
		return errors.New("ruraq: no supported eBPF entry found in the selected Go package")
	}

	storeELFOnlyCache := func() {
		if !hasCacheKey || len(pkgs) != 1 {
			return
		}
		if entries := elfOnlyCacheEntries(objects, opts.split, opts.patterns); len(entries) > 0 {
			_ = writeCacheTar(cacheKey.dir, cacheKey.key, entries)
		}
	}

	if opts.split {
		if err := writeSplitELFOnly(workingDir, opts.output, objects, opts.verbose, stderr); err != nil {
			return err
		}
		storeELFOnlyCache()
		return nil
	}

	if opts.output == "" {
		if len(objects) != 1 {
			return ambiguousEntriesError(objects)
		}
		name := defaultObjectName(objects[0], opts.patterns)
		outputPath := filepath.Join(workingDir, name)
		if err := checkNotOwnedByManagedInventory(outputPath); err != nil {
			return err
		}
		if err := writeFileAtomic(outputPath, objects[0].Object); err != nil {
			return compiler.WrapError(fmt.Sprintf("ruraq: write output %q", outputPath), err)
		}
		storeELFOnlyCache()
		if opts.verbose {
			printCompiledPackage(stderr, objects[0], outputPath)
		}
		return nil
	}

	outputPath := opts.output
	if !filepath.IsAbs(outputPath) {
		outputPath = filepath.Join(workingDir, outputPath)
	}
	outputPath, err = filepath.Abs(outputPath)
	if err != nil {
		return compiler.WrapError("ruraq: resolve output path", err)
	}
	isDirectory, err := outputIsDirectory(outputPath, opts.output)
	if err != nil {
		return err
	}
	if !isDirectory {
		if len(objects) != 1 {
			return compiler.FormatError("ruraq: -o %q selects one file for %d package objects; select one package or an output directory", opts.output, len(objects))
		}
		if err := checkNotOwnedByManagedInventory(outputPath); err != nil {
			return err
		}
		if err := writeFileAtomic(outputPath, objects[0].Object); err != nil {
			return compiler.WrapError(fmt.Sprintf("ruraq: write output %q", outputPath), err)
		}
		storeELFOnlyCache()
		if opts.verbose {
			printCompiledPackage(stderr, objects[0], outputPath)
		}
		return nil
	}

	files, err := packageOutputFiles(outputPath, objects, opts.patterns)
	if err != nil {
		return err
	}
	for _, file := range files {
		if err := checkNotOwnedByManagedInventory(file.path); err != nil {
			return err
		}
	}
	if err := os.MkdirAll(outputPath, 0o755); err != nil {
		return compiler.WrapError(fmt.Sprintf("ruraq: create output directory %q", outputPath), err)
	}
	for _, file := range files {
		if err := writeFileAtomic(file.path, file.object.Object); err != nil {
			return compiler.WrapError(fmt.Sprintf("ruraq: write output %q", file.path), err)
		}
		if opts.verbose {
			printCompiledPackage(stderr, file.object, file.path)
		}
	}
	storeELFOnlyCache()
	return nil
}

func runBuildELFOnlyMulti(comp *compiler.Compiler, workingDir string, opts buildOptions, options *compiler.Options, disc buildDiscovery, stderr io.Writer) error {
	var cachedOutputs []cachedELFOutput
	var missPkgs []*loader.DiscoveredPackage
	missKeys := make(map[string]string)

	for i := range disc.candidates {
		cand := &disc.candidates[i]
		if disc.cacheDir != "" && cand.cacheKey != "" && !opts.forceRebuild {
			if entries, ok := readCacheTar(disc.cacheDir, cand.cacheKey); ok && validateCachedELFOnlyEntries(entries, opts.split) {
				for _, e := range entries {
					cachedOutputs = append(cachedOutputs, cachedELFOutput{
						pkgPath: cand.pkg.ImportPath,
						name:    e.name,
						data:    e.data,
					})
				}
				continue
			}
		}
		missPkgs = append(missPkgs, cand.pkg)
		if cand.cacheKey != "" {
			missKeys[cand.pkg.ImportPath] = cand.cacheKey
		}
	}
	missPkgs = append(missPkgs, disc.uncachedTargets...)

	var freshObjects []compiler.PackageObject
	var freshCacheWrites []elfOnlyCacheWrite

	if len(missPkgs) > 0 {
		if err := populateKernelBTF(workingDir, opts.kernelBTFPath, options); err != nil {
			return err
		}
		var pkgs []compiler.CompiledPackage
		var err error
		if subsetDirs, ok := closureCoversPackages(disc.closure, missPkgs); ok {
			buildCompileCount.Add(1)
			pkgs, err = comp.CompileClosureSubset(disc.closure, subsetDirs, opts.entry, opts.split, options)
		} else {
			missPatterns, _, _ := missPatternsAndDirs(workingDir, missPkgs, opts.patterns)
			buildCompileCount.Add(1)
			pkgs, err = comp.CompilePackages(workingDir, missPatterns, opts.entry, opts.split, options)
		}
		if err != nil {
			return compiler.FormatBuildError(workingDir, err)
		}
		for _, pkg := range pkgs {
			if len(pkg.Objects) == 0 {
				continue
			}
			freshObjects = append(freshObjects, pkg.Objects...)
			if disc.cacheDir != "" {
				if key := missKeys[pkg.PackagePath]; key != "" {
					if entries := elfOnlyCacheEntries(pkg.Objects, opts.split, nil); len(entries) > 0 {
						freshCacheWrites = append(freshCacheWrites, elfOnlyCacheWrite{
							key:     key,
							entries: entries,
						})
					}
				}
			}
		}
	}

	if len(cachedOutputs) == 0 && len(freshObjects) == 0 {
		if opts.entry != "" {
			return compiler.FormatError("ruraq: entry %q not found in the selected Go packages", opts.entry)
		}
		return errors.New("ruraq: no supported eBPF entry found in the selected Go package")
	}

	outputPath := opts.output
	if !filepath.IsAbs(outputPath) {
		outputPath = filepath.Join(workingDir, outputPath)
	}
	outputPath, err := filepath.Abs(outputPath)
	if err != nil {
		return compiler.WrapError("ruraq: resolve output path", err)
	}
	isDirectory, err := outputIsDirectory(outputPath, opts.output)
	if err != nil {
		return err
	}

	storeFreshCaches := func() {
		if disc.cacheDir == "" {
			return
		}
		for _, w := range freshCacheWrites {
			_ = writeCacheTar(disc.cacheDir, w.key, w.entries)
		}
	}

	if opts.split {
		if !isDirectory {
			return compiler.FormatError("ruraq: -split -o %q must select a directory, not a file", opts.output)
		}
		type plannedSplit struct {
			path    string
			pkgPath string
			cached  bool
			data    []byte
			object  compiler.PackageObject
		}
		var planned []plannedSplit
		used := make(map[string]string, len(cachedOutputs)+len(freshObjects))
		sort.Slice(cachedOutputs, func(i, j int) bool {
			if cachedOutputs[i].pkgPath != cachedOutputs[j].pkgPath {
				return cachedOutputs[i].pkgPath < cachedOutputs[j].pkgPath
			}
			return cachedOutputs[i].name < cachedOutputs[j].name
		})
		for _, c := range cachedOutputs {
			dst := filepath.Join(outputPath, c.name)
			key := strings.ToLower(dst)
			label := c.pkgPath + "." + strings.TrimSuffix(c.name, ".o")
			if prev, exists := used[key]; exists {
				return compiler.FormatError("ruraq: entries %s and %s both map to output %q", prev, label, dst)
			}
			used[key] = label
			if err := checkNotOwnedByManagedInventory(dst); err != nil {
				return err
			}
			planned = append(planned, plannedSplit{path: dst, pkgPath: c.pkgPath, cached: true, data: c.data})
		}
		for _, obj := range freshObjects {
			dst := filepath.Join(outputPath, strings.ToLower(obj.Entry)+".o")
			key := strings.ToLower(dst)
			if prev, exists := used[key]; exists {
				return compiler.FormatError("ruraq: entries %s and %s.%s both map to output %q", prev, obj.PackagePath, obj.Entry, dst)
			}
			used[key] = obj.PackagePath + "." + obj.Entry
			if err := checkNotOwnedByManagedInventory(dst); err != nil {
				return err
			}
			planned = append(planned, plannedSplit{path: dst, pkgPath: obj.PackagePath, object: obj})
		}
		if err := os.MkdirAll(outputPath, 0o755); err != nil {
			return compiler.WrapError(fmt.Sprintf("ruraq: create output directory %q", outputPath), err)
		}
		for _, p := range planned {
			if p.cached {
				if err := writeFileIfChanged(p.path, p.data); err != nil {
					return compiler.WrapError(fmt.Sprintf("ruraq: write output %q", p.path), err)
				}
				if opts.verbose {
					_, _ = fmt.Fprintf(stderr, "ruraq: wrote %s (%s) (cached)\n", p.path, p.pkgPath)
				}
				continue
			}
			if err := writeFileAtomic(p.path, p.object.Object); err != nil {
				return compiler.WrapError(fmt.Sprintf("ruraq: write output %q", p.path), err)
			}
			if opts.verbose {
				printCompiledPackage(stderr, p.object, p.path)
			}
		}
		storeFreshCaches()
		return nil
	}

	if !isDirectory {
		total := len(cachedOutputs) + len(freshObjects)
		if total != 1 {
			return compiler.FormatError("ruraq: -o %q selects one file for %d package objects; select one package or an output directory", opts.output, total)
		}
		if err := checkNotOwnedByManagedInventory(outputPath); err != nil {
			return err
		}
		if len(cachedOutputs) == 1 {
			if err := writeFileIfChanged(outputPath, cachedOutputs[0].data); err != nil {
				return compiler.WrapError(fmt.Sprintf("ruraq: write output %q", outputPath), err)
			}
			if opts.verbose {
				_, _ = fmt.Fprintf(stderr, "ruraq: wrote %s (%s) (cached)\n", outputPath, cachedOutputs[0].pkgPath)
			}
			return nil
		}
		if err := writeFileAtomic(outputPath, freshObjects[0].Object); err != nil {
			return compiler.WrapError(fmt.Sprintf("ruraq: write output %q", outputPath), err)
		}
		storeFreshCaches()
		if opts.verbose {
			printCompiledPackage(stderr, freshObjects[0], outputPath)
		}
		return nil
	}

	freshFiles, err := packageOutputFiles(outputPath, freshObjects, opts.patterns)
	if err != nil {
		return err
	}
	type plannedFile struct {
		path    string
		pkgPath string
		cached  bool
		data    []byte
		object  compiler.PackageObject
	}
	sort.Slice(cachedOutputs, func(i, j int) bool {
		return cachedOutputs[i].pkgPath < cachedOutputs[j].pkgPath
	})
	used := make(map[string]string, len(cachedOutputs)+len(freshFiles))
	planned := make([]plannedFile, 0, len(cachedOutputs)+len(freshFiles))
	for _, c := range cachedOutputs {
		dst := filepath.Join(outputPath, c.name)
		if prev, exists := used[dst]; exists {
			return compiler.FormatError("ruraq: packages %s and %s both map to output %q", prev, c.pkgPath, dst)
		}
		used[dst] = c.pkgPath
		planned = append(planned, plannedFile{path: dst, pkgPath: c.pkgPath, cached: true, data: c.data})
	}
	for _, file := range freshFiles {
		if prev, exists := used[file.path]; exists {
			return compiler.FormatError("ruraq: packages %s and %s both map to output %q", prev, file.object.PackagePath, file.path)
		}
		used[file.path] = file.object.PackagePath
		planned = append(planned, plannedFile{path: file.path, pkgPath: file.object.PackagePath, object: file.object})
	}
	sort.Slice(planned, func(i, j int) bool {
		return planned[i].pkgPath < planned[j].pkgPath
	})
	for _, p := range planned {
		if err := checkNotOwnedByManagedInventory(p.path); err != nil {
			return err
		}
	}
	if err := os.MkdirAll(outputPath, 0o755); err != nil {
		return compiler.WrapError(fmt.Sprintf("ruraq: create output directory %q", outputPath), err)
	}
	for _, p := range planned {
		if p.cached {
			if err := writeFileIfChanged(p.path, p.data); err != nil {
				return compiler.WrapError(fmt.Sprintf("ruraq: write output %q", p.path), err)
			}
			if opts.verbose {
				_, _ = fmt.Fprintf(stderr, "ruraq: wrote %s (%s) (cached)\n", p.path, p.pkgPath)
			}
			continue
		}
		if err := writeFileAtomic(p.path, p.object.Object); err != nil {
			return compiler.WrapError(fmt.Sprintf("ruraq: write output %q", p.path), err)
		}
		if opts.verbose {
			printCompiledPackage(stderr, p.object, p.path)
		}
	}
	storeFreshCaches()
	return nil
}

func applyCachedELFOnlyBuild(workingDir string, target *loader.DiscoveredPackage, opts buildOptions, entries []cacheEntry, stderr io.Writer) (bool, error) {
	if len(entries) == 0 || (!opts.split && len(entries) != 1) {
		return false, nil
	}
	for _, e := range entries {
		if err := verifyReadableELF(e.data, e.name); err != nil {
			return false, nil
		}
	}
	pkgPath := ""
	if target != nil {
		pkgPath = target.ImportPath
	}

	if opts.split {
		targetDir := workingDir
		if opts.output != "" {
			resolved := opts.output
			if !filepath.IsAbs(resolved) {
				resolved = filepath.Join(workingDir, resolved)
			}
			var err error
			resolved, err = filepath.Abs(resolved)
			if err != nil {
				return true, compiler.WrapError("ruraq: resolve output path", err)
			}
			isDir, err := outputIsDirectory(resolved, opts.output)
			if err != nil {
				return true, err
			}
			if !isDir {
				return true, compiler.FormatError("ruraq: -split -o %q must select a directory, not a file", opts.output)
			}
			targetDir = resolved
		}
		for _, e := range entries {
			if err := checkNotOwnedByManagedInventory(filepath.Join(targetDir, e.name)); err != nil {
				return true, err
			}
		}
		if opts.output != "" {
			if err := os.MkdirAll(targetDir, 0o755); err != nil {
				return true, compiler.WrapError(fmt.Sprintf("ruraq: create output directory %q", targetDir), err)
			}
		}
		for _, e := range entries {
			dst := filepath.Join(targetDir, e.name)
			if err := writeFileIfChanged(dst, e.data); err != nil {
				return true, compiler.WrapError(fmt.Sprintf("ruraq: write output %q", dst), err)
			}
			if opts.verbose {
				_, _ = fmt.Fprintf(stderr, "ruraq: wrote %s (%s) (cached)\n", dst, pkgPath)
			}
		}
		return true, nil
	}

	entry := entries[0]
	defaultName := entry.name
	if allGoFiles(opts.patterns) {
		defaultName = strings.TrimSuffix(filepath.Base(opts.patterns[0]), filepath.Ext(opts.patterns[0])) + ".o"
	}

	var dst string
	var makeDir string
	if opts.output == "" {
		dst = filepath.Join(workingDir, defaultName)
	} else {
		outputPath := opts.output
		if !filepath.IsAbs(outputPath) {
			outputPath = filepath.Join(workingDir, outputPath)
		}
		var err error
		outputPath, err = filepath.Abs(outputPath)
		if err != nil {
			return true, compiler.WrapError("ruraq: resolve output path", err)
		}
		isDir, err := outputIsDirectory(outputPath, opts.output)
		if err != nil {
			return true, err
		}
		if isDir {
			makeDir = outputPath
			dst = filepath.Join(outputPath, defaultName)
		} else {
			dst = outputPath
		}
	}

	if err := checkNotOwnedByManagedInventory(dst); err != nil {
		return true, err
	}
	if makeDir != "" {
		if err := os.MkdirAll(makeDir, 0o755); err != nil {
			return true, compiler.WrapError(fmt.Sprintf("ruraq: create output directory %q", makeDir), err)
		}
	}
	if err := writeFileIfChanged(dst, entry.data); err != nil {
		return true, compiler.WrapError(fmt.Sprintf("ruraq: write output %q", dst), err)
	}
	if opts.verbose {
		_, _ = fmt.Fprintf(stderr, "ruraq: wrote %s (%s) (cached)\n", dst, pkgPath)
	}
	return true, nil
}

func writeSplitELFOnly(workingDir, output string, objects []compiler.PackageObject, verbose bool, stderr io.Writer) error {
	targetDir := workingDir
	if output != "" {
		resolved := output
		if !filepath.IsAbs(resolved) {
			resolved = filepath.Join(workingDir, resolved)
		}
		var err error
		resolved, err = filepath.Abs(resolved)
		if err != nil {
			return compiler.WrapError("ruraq: resolve output path", err)
		}
		isDir, err := outputIsDirectory(resolved, output)
		if err != nil {
			return err
		}
		if !isDir {
			return compiler.FormatError("ruraq: -split -o %q must select a directory, not a file", output)
		}
		targetDir = resolved
	}

	used := make(map[string]string, len(objects))
	files := make([]outputFile, 0, len(objects))
	for _, object := range objects {
		name := strings.ToLower(object.Entry) + ".o"
		dst := filepath.Join(targetDir, name)
		key := strings.ToLower(dst)
		if prev, exists := used[key]; exists {
			return compiler.FormatError("ruraq: entries %s and %s.%s both map to output %q", prev, object.PackagePath, object.Entry, dst)
		}
		used[key] = object.PackagePath + "." + object.Entry
		if err := checkNotOwnedByManagedInventory(dst); err != nil {
			return err
		}
		files = append(files, outputFile{path: dst, object: object})
	}
	if output != "" {
		if err := os.MkdirAll(targetDir, 0o755); err != nil {
			return compiler.WrapError(fmt.Sprintf("ruraq: create output directory %q", targetDir), err)
		}
	}
	for _, file := range files {
		if err := writeFileAtomic(file.path, file.object.Object); err != nil {
			return compiler.WrapError(fmt.Sprintf("ruraq: write output %q", file.path), err)
		}
		if verbose {
			printCompiledPackage(stderr, file.object, file.path)
		}
	}
	return nil
}

func printCompiledPackage(w io.Writer, object compiler.PackageObject, output string) {
	for _, program := range object.Programs {
		kind := compiler.ProgramTypeName(program.ProgramType)
		if object.Library {
			kind = "export"
		}
		_, _ = fmt.Fprintf(w, "ruraq: compiled %s.%s (%s) to %s\n", object.PackagePath, program.Entry, kind, output)
	}
}

func loadReferenceKernelBTF(rawPath, workingDir string) (*btf.Spec, error) {
	kernelPath := rawPath
	if !filepath.IsAbs(kernelPath) {
		kernelPath = filepath.Join(workingDir, kernelPath)
	}
	info, statErr := os.Stat(kernelPath)
	if statErr != nil {
		return nil, compiler.WrapError("ruraq: load reference kernel BTF", statErr)
	}
	if info.IsDir() {
		kernelPath = filepath.Join(kernelPath, "vmlinux.btf")
		if vmlinuxInfo, err := os.Stat(kernelPath); err != nil || vmlinuxInfo.IsDir() {
			return nil, compiler.FormatError("ruraq: reference BTF directory %q must contain vmlinux.btf", rawPath)
		}
	}
	spec, err := btf.LoadSpec(kernelPath)
	if err != nil {
		return nil, compiler.WrapError("ruraq: load reference kernel BTF", err)
	}
	return spec, nil
}

func parseBuildTags(value string) ([]string, error) {
	if value == "" {
		return nil, nil
	}
	var tags []string
	for _, tag := range strings.Split(value, ",") {
		tag = strings.TrimSpace(tag)
		if tag == "" {
			return nil, errors.New("ruraq: -tags must contain comma-separated non-empty tags")
		}
		tags = append(tags, tag)
	}
	return tags, nil
}

func isMultiplePackageRequest(patterns []string) bool {
	if len(patterns) > 1 {
		for _, pattern := range patterns {
			if filepath.Ext(pattern) != ".go" {
				return true
			}
		}
	}
	for _, pattern := range patterns {
		if strings.Contains(pattern, "...") {
			return true
		}
	}
	return false
}

func outputIsDirectory(path, requested string) (bool, error) {
	info, err := os.Stat(path)
	if err == nil {
		if !info.IsDir() {
			return false, nil
		}
		return true, nil
	}
	if !errors.Is(err, os.ErrNotExist) {
		return false, compiler.WrapError(fmt.Sprintf("ruraq: inspect output %q", requested), err)
	}
	return strings.HasSuffix(requested, "/") || strings.HasSuffix(requested, "\\"), nil
}

type outputFile struct {
	path   string
	object compiler.PackageObject
}

func packageOutputFiles(directory string, objects []compiler.PackageObject, patterns []string) ([]outputFile, error) {
	byPackage := make(map[string][]compiler.PackageObject)
	for _, object := range objects {
		byPackage[object.PackagePath] = append(byPackage[object.PackagePath], object)
	}
	packagePaths := make([]string, 0, len(byPackage))
	for packagePath := range byPackage {
		packagePaths = append(packagePaths, packagePath)
	}
	sort.Strings(packagePaths)
	files := make([]outputFile, 0, len(objects))
	used := make(map[string]string, len(objects))
	for _, packagePath := range packagePaths {
		entries := byPackage[packagePath]
		if len(entries) != 1 {
			return nil, ambiguousEntriesError(entries)
		}
		name := defaultObjectName(entries[0], patterns)
		output := filepath.Join(directory, name)
		if previous, ok := used[output]; ok {
			return nil, compiler.FormatError("ruraq: packages %s and %s both map to output %q", previous, packagePath, output)
		}
		used[output] = packagePath
		files = append(files, outputFile{path: output, object: entries[0]})
	}
	return files, nil
}

func defaultObjectName(object compiler.PackageObject, patterns []string) string {
	if len(patterns) != 0 && allGoFiles(patterns) {
		return strings.TrimSuffix(filepath.Base(patterns[0]), filepath.Ext(patterns[0])) + ".o"
	}
	name := path.Base(object.PackagePath)
	if isMajorVersionPath(name) {
		name = path.Base(path.Dir(object.PackagePath))
	}
	if name == "." || name == "/" || name == "" {
		name = object.PackageName
	}
	return name + ".o"
}

func allGoFiles(patterns []string) bool {
	if len(patterns) == 0 {
		return false
	}
	for _, pattern := range patterns {
		if filepath.Ext(pattern) != ".go" {
			return false
		}
	}
	return true
}

func isMajorVersionPath(name string) bool {
	if len(name) < 2 || name[0] != 'v' {
		return false
	}
	major, err := strconv.Atoi(name[1:])
	return err == nil && major >= 2
}

func ambiguousEntriesError(objects []compiler.PackageObject) error {
	var lines []string
	for _, object := range objects {
		lines = append(lines, fmt.Sprintf("    %s (%s)", object.Entry, compiler.ProgramTypeName(object.ProgramType)))
	}
	sort.Strings(lines)
	return compiler.FormatError("ruraq: multiple eBPF entry functions were selected:\n%s\nselect one with -entry", strings.Join(lines, "\n"))
}

func writeFileAtomic(path string, contents []byte) error {
	directory := filepath.Dir(path)
	file, err := os.CreateTemp(directory, ".ruraq-*.tmp")
	if err != nil {
		return err
	}
	temporaryPath := file.Name()
	defer func() { _ = os.Remove(temporaryPath) }()

	if _, err := file.Write(contents); err != nil {
		_ = file.Close()
		return err
	}
	if err := file.Sync(); err != nil {
		_ = file.Close()
		return err
	}
	if err := file.Chmod(0o644); err != nil {
		_ = file.Close()
		return err
	}
	if err := file.Close(); err != nil {
		return err
	}
	return os.Rename(temporaryPath, path)
}

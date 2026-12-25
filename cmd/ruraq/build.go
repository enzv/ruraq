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
	"sort"
	"strconv"
	"strings"
	"sync/atomic"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
	compiler "ruraq.dev/internal"
)

// buildCompileCount tracks full compiler invocations for tests verifying cache hits.
var buildCompileCount atomic.Int64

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

func runBuildGenerated(workingDir string, opts buildOptions, options *compiler.Options, stderr io.Writer, logger *slog.Logger) error {
	if allGoFiles(opts.patterns) {
		return errors.New("ruraq: generated mode requires Go packages, not individual .go files; use -elf-only for file-list compilation")
	}
	multiplePackageRequest := isMultiplePackageRequest(opts.patterns)
	if opts.output != "" && multiplePackageRequest {
		return errors.New("ruraq: -o cannot be used with multi-package generated builds")
	}

	cacheKey, hasCacheKey := computeBuildCacheKey(workingDir, opts, options.BuildTags)
	if hasCacheKey && !opts.forceRebuild {
		if entries, ok := readCacheTar(cacheKey.dir, cacheKey.key); ok {
			if handled, err := applyCachedGeneratedBuild(cacheKey.target, opts, entries, stderr); handled {
				return err
			}
		}
	}

	if err := populateKernelBTF(workingDir, opts.kernelBTFPath, options); err != nil {
		return err
	}

	overlay, err := buildBootstrapOverlay(workingDir, opts.patterns)
	if err != nil {
		return err
	}
	options.Overlay = overlay

	buildCompileCount.Add(1)
	pkgs, err := newCompilerWithLogger(logger).CompilePackages(workingDir, opts.patterns, opts.entry, opts.split, options)
	if err != nil {
		return compiler.FormatBuildError(workingDir, err)
	}

	mode := artifactModeGrouped
	if opts.split {
		mode = artifactModeSplit
	}

	var plans []packagePlan
	var emptyOwned []emptyOwnedPackage
	for _, pkg := range pkgs {
		if pkg.Library {
			return compiler.FormatError("ruraq: package %s contains only //ruraq:export functions; linkable BPF library objects require -elf-only", pkg.PackagePath)
		}
		if len(pkg.Objects) == 0 {
			owned, err := findEmptyOwnedPackage(pkg.PackagePath, pkg.PackageDir)
			if err != nil {
				return err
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
		plan, err := planPackageArtifacts(packagePlanInput{
			packagePath:  pkg.PackagePath,
			packageName:  pkg.PackageName,
			packageDir:   pkg.PackageDir,
			isMainModule: pkg.IsMainModule,
			mode:         mode,
			output:       opts.output,
			entries:      entries,
		})
		if err != nil {
			return err
		}
		plans = append(plans, plan)
	}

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

	if opts.check {
		if err := checkPackagePlans(plans, emptyOwned); err != nil {
			return err
		}
		if hasCacheKey && len(plans) == 1 && len(emptyOwned) == 0 {
			if entries := generatedCacheEntries(pkgs, plans[0], opts.output, mode); len(entries) > 0 {
				_ = writeCacheTar(cacheKey.dir, cacheKey.key, entries)
			}
		}
		if opts.verbose {
			for _, plan := range plans {
				_, _ = fmt.Fprintf(stderr, "ruraq: checked %s (%d artifacts, %s)\n", plan.packagePath, len(plan.artifacts), generatedGoFileName)
			}
		}
		return nil
	}

	if err := publishPackagePlans(plans, emptyOwned); err != nil {
		return err
	}
	if hasCacheKey && len(plans) == 1 && len(emptyOwned) == 0 {
		if entries := generatedCacheEntries(pkgs, plans[0], opts.output, mode); len(entries) > 0 {
			_ = writeCacheTar(cacheKey.dir, cacheKey.key, entries)
		}
	}
	if opts.verbose {
		for _, plan := range plans {
			for _, a := range plan.artifacts {
				_, _ = fmt.Fprintf(stderr, "ruraq: wrote %s (%s)\n", a.absPath, plan.packagePath)
			}
			_, _ = fmt.Fprintf(stderr, "ruraq: wrote %s (%s)\n", plan.goFilePath, plan.packagePath)
		}
	}
	return nil
}

func applyCachedGeneratedBuild(target *listPackage, opts buildOptions, entries []cacheEntry, stderr io.Writer) (bool, error) {
	if target == nil || target.Dir == "" || target.Name == "" || target.Module == nil || !target.Module.Main {
		return false, nil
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
			return false, nil
		}
		elfEntries = append(elfEntries, e)
	}
	if !hasGoSource || len(elfEntries) == 0 || (!opts.split && len(elfEntries) != 1) {
		return false, nil
	}

	mode := artifactModeGrouped
	if opts.split {
		mode = artifactModeSplit
	}

	var plan packagePlan
	if opts.output == "" {
		absDir, err := filepath.Abs(target.Dir)
		if err != nil {
			return true, fmt.Errorf("ruraq: resolve package directory %q: %w", target.Dir, err)
		}
		goFilePath := filepath.Join(absDir, generatedGoFileName)
		prevEmbeds, err := checkExistingGeneratedGoFile(goFilePath)
		if err != nil {
			return true, err
		}
		sourceFiles, err := packageGoSourceSet(absDir)
		if err != nil {
			return true, err
		}
		artifacts := make([]plannedArtifact, 0, len(elfEntries))
		for _, e := range elfEntries {
			absPath, embedPath, err := validateEmbedOutputPath(absDir, e.name, sourceFiles)
			if err != nil {
				return true, err
			}
			artifacts = append(artifacts, plannedArtifact{
				embedPath: embedPath,
				absPath:   absPath,
				elf:       e.data,
			})
		}
		if err := checkGeneratedIdentifierCollisions(absDir, goFilePath, goSource); err != nil {
			return true, err
		}
		plan = packagePlan{
			packagePath:        target.ImportPath,
			packageName:        target.Name,
			packageDir:         absDir,
			mode:               mode,
			artifacts:          artifacts,
			goFilePath:         goFilePath,
			goSource:           goSource,
			previousEmbedPaths: prevEmbeds,
		}
	} else {
		compiled := make([]compiledEntry, 0, len(elfEntries))
		for _, e := range elfEntries {
			entryName := ""
			if opts.split {
				spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(e.data))
				if err != nil || len(spec.Programs) != 1 {
					return false, nil
				}
				for name := range spec.Programs {
					entryName = name
				}
			}
			compiled = append(compiled, compiledEntry{entry: entryName, object: e.data})
		}
		var err error
		plan, err = planPackageArtifacts(packagePlanInput{
			packagePath:  target.ImportPath,
			packageName:  target.Name,
			packageDir:   target.Dir,
			isMainModule: true,
			mode:         mode,
			output:       opts.output,
			entries:      compiled,
		})
		if err != nil {
			return true, err
		}
	}

	if opts.check {
		if err := checkPackagePlans([]packagePlan{plan}, nil); err != nil {
			return true, err
		}
		if opts.verbose {
			_, _ = fmt.Fprintf(stderr, "ruraq: checked %s (%d artifacts, %s) (cached)\n", plan.packagePath, len(plan.artifacts), generatedGoFileName)
		}
		return true, nil
	}

	if err := publishPackagePlans([]packagePlan{plan}, nil); err != nil {
		return true, err
	}
	if opts.verbose {
		for _, a := range plan.artifacts {
			_, _ = fmt.Fprintf(stderr, "ruraq: wrote %s (%s) (cached)\n", a.absPath, plan.packagePath)
		}
		_, _ = fmt.Fprintf(stderr, "ruraq: wrote %s (%s) (cached)\n", plan.goFilePath, plan.packagePath)
	}
	return true, nil
}

func generatedCacheEntries(pkgs []compiler.CompiledPackage, plan packagePlan, output string, mode artifactMode) []cacheEntry {
	if output == "" {
		entries := make([]cacheEntry, 0, len(plan.artifacts)+1)
		for _, a := range plan.artifacts {
			entries = append(entries, cacheEntry{name: a.embedPath, data: a.elf})
		}
		entries = append(entries, cacheEntry{name: generatedGoFileName, data: plan.goSource})
		return entries
	}
	var pkg *compiler.CompiledPackage
	for i := range pkgs {
		if len(pkgs[i].Objects) > 0 {
			pkg = &pkgs[i]
			break
		}
	}
	if pkg == nil {
		return nil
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

func runBuildELFOnly(workingDir string, opts buildOptions, options *compiler.Options, stderr io.Writer, logger *slog.Logger) error {
	multiplePackageRequest := isMultiplePackageRequest(opts.patterns)
	if opts.output == "" && multiplePackageRequest {
		return errors.New("ruraq: multi-package -elf-only builds require an explicit output directory (-o dir/)")
	}

	cacheKey, hasCacheKey := computeBuildCacheKey(workingDir, opts, options.BuildTags)
	if hasCacheKey && !opts.forceRebuild {
		if entries, ok := readCacheTar(cacheKey.dir, cacheKey.key); ok {
			if handled, err := applyCachedELFOnlyBuild(workingDir, cacheKey.target, opts, entries, stderr); handled {
				return err
			}
		}
	}

	if err := populateKernelBTF(workingDir, opts.kernelBTFPath, options); err != nil {
		return err
	}

	buildCompileCount.Add(1)
	pkgs, err := newCompilerWithLogger(logger).CompilePackages(workingDir, opts.patterns, opts.entry, opts.split, options)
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
		var entries []cacheEntry
		if opts.split {
			for _, obj := range objects {
				entries = append(entries, cacheEntry{name: strings.ToLower(obj.Entry) + ".o", data: obj.Object})
			}
		} else if len(objects) == 1 {
			entries = []cacheEntry{{name: defaultObjectName(objects[0], opts.patterns), data: objects[0].Object}}
		}
		if len(entries) > 0 {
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

func applyCachedELFOnlyBuild(workingDir string, target *listPackage, opts buildOptions, entries []cacheEntry, stderr io.Writer) (bool, error) {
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

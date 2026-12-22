// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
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

	"github.com/cilium/ebpf/btf"
	compiler "ruraq.dev/internal"
)

type buildOptions struct {
	cliLoggingOptions
	output        string
	entry         string
	license       string
	tags          string
	kernelBTFPath string
	split         bool
	elfOnly       bool
	check         bool
	patterns      []string
}

var buildCommandDoc = commandDoc{
	Name:      "build",
	UsageLine: "ruraq build [flags] [packages]",
	Short:     "compile Go packages into BPF objects",
	Long: `Build compiles Go packages into BPF ELF objects and generates package-native
zbpf.go integration. BTF and supported CO-RE relocations are enabled by default.

The output option selects an ELF file or output directory. Use -split to emit
one object per selected entry, or -elf-only to omit generated Go bindings.
Use -check to verify that generated artifacts match the files on disk. Use -v
to print compiled entries and enable Info logs, or -debug to enable phase logs.

Go build tags are passed with -tags. Use -entry to select an entry function,
-license to set the BPF license, and -kernel-btf to provide reference BTF.
`,
}

func newBuildFlagSet(opts *buildOptions, output io.Writer) *flag.FlagSet {
	flags := flag.NewFlagSet("ruraq build", flag.ContinueOnError)
	flags.SetOutput(output)
	flags.Usage = func() { commandUsage(output, buildCommandDoc, flags) }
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
	var kernelBTF *btf.Spec
	if opts.kernelBTFPath != "" {
		kernelBTF, err = loadReferenceKernelBTF(opts.kernelBTFPath, workingDir)
		if err != nil {
			return err
		}
	}
	options := &compiler.Options{
		Logger:     logger,
		BuildTags:  buildTags,
		License:    opts.license,
		EnableBTF:  true,
		EnableCORE: true,
		KernelBTF:  kernelBTF,
	}

	if opts.elfOnly {
		return runBuildELFOnly(workingDir, opts, options, stderr, logger)
	}
	return runBuildGenerated(workingDir, opts, options, stderr, logger)
}

func runBuildGenerated(workingDir string, opts buildOptions, options *compiler.Options, stderr io.Writer, logger *slog.Logger) error {
	if allGoFiles(opts.patterns) {
		return errors.New("ruraq: generated mode requires Go packages, not individual .go files; use -elf-only for file-list compilation")
	}
	multiplePackageRequest := isMultiplePackageRequest(opts.patterns)
	if opts.output != "" && multiplePackageRequest {
		return errors.New("ruraq: -o cannot be used with multi-package generated builds")
	}

	overlay, err := buildBootstrapOverlay(workingDir, opts.patterns)
	if err != nil {
		return err
	}
	options.Overlay = overlay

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

func runBuildELFOnly(workingDir string, opts buildOptions, options *compiler.Options, stderr io.Writer, logger *slog.Logger) error {
	multiplePackageRequest := isMultiplePackageRequest(opts.patterns)
	if opts.output == "" && multiplePackageRequest {
		return errors.New("ruraq: multi-package -elf-only builds require an explicit output directory (-o dir/)")
	}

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

	if opts.split {
		return writeSplitELFOnly(workingDir, opts.output, objects, opts.verbose, stderr)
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
	return nil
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
		_, _ = fmt.Fprintf(w, "ruraq: compiled %s.%s (%s) to %s\n", object.PackagePath, program.Entry, compiler.ProgramTypeName(program.ProgramType), output)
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

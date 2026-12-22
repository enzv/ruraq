// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"log/slog"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
	compiler "ruraq.dev/internal"
)

var verifyCommandDoc = commandDoc{
	Name:      "verify",
	UsageLine: "ruraq verify [-entry name] [-kernel-btf path] object.o",
	Short:     "verify a BPF entry against the running kernel or reference BTF",
	Long:      "Verify checks one BPF ELF entry against the running kernel (using cilium/ebpf/features and an isolated verifier load) or validates its BTF and kfunc requirements offline against a reference vmlinux.btf when -kernel-btf is set. Use -entry when the object contains more than one entry.",
}

func newVerifyFlagSet(entry, kernelBTFPath *string, output io.Writer, logging ...*cliLoggingOptions) *flag.FlagSet {
	flags := flag.NewFlagSet("ruraq verify", flag.ContinueOnError)
	flags.SetOutput(output)
	flags.Usage = func() { commandUsage(output, verifyCommandDoc, flags) }
	flags.StringVar(entry, "entry", "", "BPF entry to verify (optional when the object contains one entry)")
	flags.StringVar(kernelBTFPath, "kernel-btf", "", "validate BTF and kfunc requirements offline against a BTF file or directory containing vmlinux.btf")
	if len(logging) > 0 && logging[0] != nil {
		addLoggingFlags(flags, logging[0])
	}
	return flags
}

func runVerifyWithLogger(dir string, args []string, stdout, stderr io.Writer, loggerOut **slog.Logger) error {
	started := time.Now()

	var entry string
	var kernelBTFPath string
	var logging cliLoggingOptions
	flags := newVerifyFlagSet(&entry, &kernelBTFPath, stderr, &logging)
	if err := flags.Parse(args); err != nil {
		if loggerOut != nil {
			*loggerOut = cliLoggerFromArgs(append([]string{"verify"}, args...), stderr)
		}
		if errors.Is(err, flag.ErrHelp) {
			return nil
		}
		return err
	}
	logging.debugSet = flagSetWasSet(flags, "debug")
	logger, err := configureCLILogger(logging, stderr, logging.debugSet)
	if err != nil {
		return err
	}
	if loggerOut != nil {
		*loggerOut = logger
	}
	if flags.NArg() != 1 {
		return errors.New("ruraq verify: usage: ruraq verify [-entry name] [-kernel-btf path] object.o")
	}

	workingDir, err := resolveWorkingDir(dir)
	if err != nil {
		return err
	}
	objectArg := flags.Arg(0)
	objectPath := objectArg
	if !filepath.IsAbs(objectPath) {
		objectPath = filepath.Join(workingDir, objectPath)
	}
	contents, err := os.ReadFile(objectPath)
	if err != nil {
		return compiler.WrapError(fmt.Sprintf("ruraq verify: read %q", objectArg), err)
	}
	if entry == "" {
		entry, err = inferSingleVerifyEntry(contents, objectArg)
		if err != nil {
			return err
		}
	}
	var kernelBTF *btf.Spec
	if kernelBTFPath != "" {
		kernelBTF, err = loadReferenceKernelBTF(kernelBTFPath, workingDir)
		if err != nil {
			return err
		}
	}
	result, err := compiler.VerifyObject(contents, entry, kernelBTF)
	if err != nil {
		return err
	}
	if logger.Enabled(context.Background(), slog.LevelInfo) {
		logger.With("phase", string(compiler.PhaseVerify)).Info("object verified", "entry", result.Entry, "mode", result.Mode, "duration_ms", time.Since(started).Milliseconds())
	}
	if err := writeHumanVerification(stdout, result); err != nil {
		return compiler.WrapError("ruraq verify: write result", err)
	}
	return nil
}

func inferSingleVerifyEntry(object []byte, objectName string) (string, error) {
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		return "", compiler.WrapError("ruraq verify: parse ELF", err)
	}
	names := make([]string, 0, len(spec.Programs))
	for name := range spec.Programs {
		names = append(names, name)
	}
	sort.Strings(names)
	switch len(names) {
	case 0:
		return "", compiler.FormatError("ruraq verify: %q contains no BPF programs", objectName)
	case 1:
		return names[0], nil
	default:
		return "", compiler.FormatError("ruraq verify: %q contains multiple entries (%s); select one with -entry", objectName, strings.Join(names, ", "))
	}
}

func writeHumanVerification(w io.Writer, result *compiler.VerifyResult) error {
	status := "isolated kernel load succeeded (not attached or executed)"
	if result.Mode == "btf" {
		status = "offline BTF and kfunc check succeeded"
	}
	_, err := fmt.Fprintf(w, "Entry         %s (%s)\nMode          %s\nRequirements  %d\nVerification  %s\n",
		result.Entry, result.ProgramType, result.Mode, len(result.Requirements), status)
	return err
}

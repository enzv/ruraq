// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"errors"
	"flag"
	"io"
	"log/slog"
	"os"
	"path/filepath"
	"reflect"
	"strings"

	"golang.org/x/tools/go/analysis/unitchecker"

	"ruraq.dev"
	compiler "ruraq.dev/internal"
)

//go:generate go run mkalldocs.go

func main() {
	if args := os.Args[1:]; len(args) > 0 && (args[0] == "-flags" || args[0] == "-V=full" || strings.HasSuffix(args[len(args)-1], ".cfg")) {
		unitchecker.Main(compiler.Analyzer)
		return
	}
	logger, err := runInDirWithLogger("", os.Args[1:], os.Stdout, os.Stderr)
	if err != nil {
		logger.Error(err.Error(), "diagnostic", err)
		os.Exit(1)
	}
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

func runHelp(args []string, stdout io.Writer) error {
	if len(args) == 0 {
		return writeUsage(stdout)
	}
	if len(args) > 1 {
		return errors.New("ruraq help: usage: ruraq help [command | topic]")
	}
	return writeHelp(stdout, args[0])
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

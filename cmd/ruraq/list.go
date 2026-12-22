// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"log/slog"

	compiler "ruraq.dev/internal"
)

var listCommandDoc = commandDoc{
	Name:      "list",
	UsageLine: "ruraq list [-json] [-tags list] [packages]",
	Short:     "list BPF entries in Go packages",
	Long:      "List packages and their supported eBPF entry signatures. With -json, write one go list-style JSON object per package.",
}

func newListFlagSet(jsonOutput *bool, tags *string, output io.Writer, logging ...*cliLoggingOptions) *flag.FlagSet {
	flags := flag.NewFlagSet("ruraq list", flag.ContinueOnError)
	flags.SetOutput(output)
	flags.Usage = func() { commandUsage(output, listCommandDoc, flags) }
	flags.BoolVar(jsonOutput, "json", false, "write one go list-style JSON object per package")
	flags.StringVar(tags, "tags", "", "comma-separated Go build tags")
	if len(logging) > 0 && logging[0] != nil {
		addLoggingFlags(flags, logging[0])
	}
	return flags
}

func runListWithLogger(dir string, args []string, stdout, stderr io.Writer, loggerOut **slog.Logger) error {
	var jsonOutput bool
	var tags string
	var logging cliLoggingOptions
	flags := newListFlagSet(&jsonOutput, &tags, stderr, &logging)
	if err := flags.Parse(args); err != nil {
		if loggerOut != nil {
			*loggerOut = cliLoggerFromArgs(append([]string{"list"}, args...), stderr)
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

	buildTags, err := parseBuildTags(tags)
	if err != nil {
		return err
	}
	workingDir, err := resolveWorkingDir(dir)
	if err != nil {
		return err
	}
	patterns := flags.Args()
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	overlay, err := buildBootstrapOverlay(workingDir, patterns)
	if err != nil {
		return err
	}
	packages, err := newCompilerWithLogger(logger).ListPackagesWithOverlay(workingDir, patterns, buildTags, overlay)
	if err != nil {
		return err
	}
	if jsonOutput {
		encoder := json.NewEncoder(stdout)
		encoder.SetIndent("", "  ")
		for _, pkg := range packages {
			if err := encoder.Encode(pkg); err != nil {
				return compiler.WrapError("ruraq: write package list", err)
			}
		}
		return nil
	}
	for _, pkg := range packages {
		for _, program := range pkg.Programs {
			label := program.Contract
			if label == "" {
				label = program.Type
			}
			var err error
			if program.Target != "" {
				_, err = fmt.Fprintf(stdout, "%s.%s %s %s\n", pkg.ImportPath, program.Name, label, program.Target)
			} else {
				_, err = fmt.Fprintf(stdout, "%s.%s %s\n", pkg.ImportPath, program.Name, label)
			}
			if err != nil {
				return compiler.WrapError("ruraq: write package list", err)
			}
		}
	}
	return nil
}

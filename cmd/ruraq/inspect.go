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
	"os"
	"path/filepath"
	"sort"

	compiler "ruraq.dev/internal"
)

var inspectCommandDoc = commandDoc{
	Name:      "inspect",
	UsageLine: "ruraq inspect [-json] object.o",
	Short:     "inspect programs, maps, and metadata in a BPF object",
	Long:      "Inspect parses a BPF ELF object and reports its programs, maps, BTF digest, and static requirements. Use -json for machine-readable output.",
}

func newInspectFlagSet(jsonOutput *bool, output io.Writer, logging ...*cliLoggingOptions) *flag.FlagSet {
	flags := flag.NewFlagSet("ruraq inspect", flag.ContinueOnError)
	flags.SetOutput(output)
	flags.Usage = func() { commandUsage(output, inspectCommandDoc, flags) }
	flags.BoolVar(jsonOutput, "json", false, "write the static inspection result as JSON")
	if len(logging) > 0 && logging[0] != nil {
		addLoggingFlags(flags, logging[0])
	}
	return flags
}

func runInspectWithLogger(dir string, args []string, stdout, stderr io.Writer, loggerOut **slog.Logger) error {
	var jsonOutput bool
	var logging cliLoggingOptions
	flags := newInspectFlagSet(&jsonOutput, stderr, &logging)
	if err := flags.Parse(args); err != nil {
		if loggerOut != nil {
			*loggerOut = cliLoggerFromArgs(append([]string{"inspect"}, args...), stderr)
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
		return errors.New("ruraq inspect: usage: ruraq inspect [-json] object.o")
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
	object, err := os.ReadFile(objectPath)
	if err != nil {
		return compiler.WrapError(fmt.Sprintf("ruraq inspect: read %q", objectArg), err)
	}
	inspection, err := compiler.InspectELF(object)
	if err != nil {
		return err
	}
	if jsonOutput {
		encoder := json.NewEncoder(stdout)
		encoder.SetIndent("", "  ")
		if err := encoder.Encode(inspection); err != nil {
			return compiler.WrapError("ruraq inspect: write result", err)
		}
		return nil
	}
	if err := writeHumanInspection(stdout, objectArg, inspection); err != nil {
		return compiler.WrapError("ruraq inspect: write result", err)
	}
	return nil
}

func writeHumanInspection(w io.Writer, objectName string, inspection compiler.ELFInspection) error {
	if _, err := fmt.Fprintf(w, "Object    %s\n", objectName); err != nil {
		return err
	}
	if _, err := fmt.Fprintf(w, "SHA256    %s\n", inspection.ELFSHA256); err != nil {
		return err
	}
	if inspection.BTFSHA256 != "" {
		if _, err := fmt.Fprintf(w, "BTF       %s\n", inspection.BTFSHA256); err != nil {
			return err
		}
	}
	if len(inspection.Programs) > 0 {
		if _, err := fmt.Fprintln(w, "Programs"); err != nil {
			return err
		}
		for _, prog := range inspection.Programs {
			if _, err := fmt.Fprintf(w, "    %-24s %-16s section=%s instructions=%d\n", prog.Name, prog.ProgramType, prog.Section, prog.Instructions); err != nil {
				return err
			}
		}
	}
	if len(inspection.Maps) > 0 {
		if _, err := fmt.Fprintln(w, "Maps"); err != nil {
			return err
		}
		for _, m := range inspection.Maps {
			if _, err := fmt.Fprintf(w, "    %-24s %-16s key=%dB value=%dB max=%d\n", m.Name, m.Type, m.KeySize, m.ValueSize, m.MaxEntries); err != nil {
				return err
			}
		}
	}
	reqSet := make(map[string]bool)
	for _, prog := range inspection.Programs {
		for _, req := range prog.Capabilities {
			label := req.Kind
			if req.Name != "" {
				label += ": " + req.Name
			}
			reqSet[label] = true
		}
	}
	if len(reqSet) > 0 {
		reqs := make([]string, 0, len(reqSet))
		for label := range reqSet {
			reqs = append(reqs, label)
		}
		sort.Strings(reqs)
		if _, err := fmt.Fprintln(w, "Requirements"); err != nil {
			return err
		}
		for _, req := range reqs {
			if _, err := fmt.Fprintf(w, "    %s\n", req); err != nil {
				return err
			}
		}
	}
	return nil
}

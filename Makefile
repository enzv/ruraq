SHELL = /bin/sh
srcdir = .

GO ?= go
GOFLAGS ?= -buildvcs=false
export GOFLAGS
HUGO ?= hugo
GOLANGCI_LINT ?= golangci-lint
GOVULNCHECK ?= govulncheck
ACTIONLINT ?= actionlint
DEADCODE_TOOL ?= golang.org/x/tools/cmd/deadcode@v0.53.0

# The VM targets require Linux utilities and Vimto.
FLOCK ?= flock
FLOCKFLAGS ?= -n
TIMEOUT ?= timeout
TIMEOUTFLAGS ?= -s INT -k 15s
VIMTO ?= vimto
VIMTOFLAGS ?= -sudo -smp 2 -memory size=2G
VM_NICE ?= nice -n 10
KERNEL_JOBS ?= 2
KERNEL_TEST_PARALLEL ?= 2
KERNEL ?= 7.3
KERNEL_VERSIONS := 5.15.221 6.1.194 6.6.164 6.12.121 6.18.67 7.3.8
KERNEL_EXPERIMENTAL_VERSIONS := 7.4-rc6
KERNEL_REGISTRY := ghcr.io/cilium/ci-kernels
VERSION ?= $(shell git describe --tags --abbrev=0 2>/dev/null || echo devel)
LINUX_GOARCHES := 386 amd64 arm arm64 loong64 mips mips64 mips64le mipsle ppc64 ppc64le riscv64 s390x
BENCHSTAT ?= 0
BENCHTIME ?= 1s
BENCHCOUNT ?= 10

selected_kernels = $(filter $(KERNEL).% $(KERNEL)-% $(KERNEL),$(KERNEL_VERSIONS) $(KERNEL_EXPERIMENTAL_VERSIONS))
lock_vm = exec 9< "$(CURDIR)"; \
	$(FLOCK) $(FLOCKFLAGS) 9 || { printf '%s\n' '$(1)' >&2; exit 1; }

# Vimto shares the launcher's directory even when the source has no Git metadata.
make_vm_launcher = launcher=$$(mktemp "$$output/.run-test.XXXXXXXX"); \
	printf '%s\n' '\#!/bin/sh' 'exec "$$@"' > "$$launcher"; \
	chmod +x "$$launcher"

vm_test = env GOTMPDIR="$$output" RURAQ_KERNEL_TESTS=1 RURAQ_KERNEL_RELEASE="$$version" \
	RURAQ_KERNEL_IMAGE_REF="$(KERNEL_REGISTRY):$$version" \
	$(TIMEOUT) $(TIMEOUTFLAGS) 30m $(GO) test -timeout=30m \
	-exec "$(VIMTO) $(VIMTOFLAGS) -kernel $(KERNEL_REGISTRY):$$version exec -- \"$$launcher\""

program = ruraq
go_sources = $(1) $(wildcard $(1)/*.go) \
	$(foreach dir,$(patsubst %/,%,$(wildcard $(1)/*/)),$(call go_sources,$(dir)))
sources = $(srcdir) $(srcdir)/Makefile $(srcdir)/go.mod $(srcdir)/go.sum \
	$(wildcard $(srcdir)/*.go) $(call go_sources,$(srcdir)/cmd) \
	$(call go_sources,$(srcdir)/internal)

.SUFFIXES:
.DELETE_ON_ERROR:
.PHONY: all build check check-spdx lint lint-actions vuln cross deadcode test stdlib-audit kernel kernel-experimental profile benchmark print-kernels release clean-dist stage-evidence site clean

all: build

build: $(program)

$(program): $(sources)
	cd "$(srcdir)" && $(GO) build -o "$(abspath $@)" ./cmd/ruraq
	touch "$@"

check: check-spdx
	cd "$(srcdir)" && $(GO) mod verify
	cd "$(srcdir)" && $(GO) mod tidy -diff
	cd "$(srcdir)" && $(GO) generate ./examples/...
	cd "$(srcdir)" && $(GO) generate ./cmd/ruraq
	cd "$(srcdir)" && $(GO) run www/gendoc.go
	cd "$(srcdir)" && if git rev-parse --git-dir >/dev/null 2>&1; then git diff --exit-code -- cmd/ruraq/doc.go www/content/doc/cmd.md; fi
	cd "$(srcdir)" && $(GO) vet ./...
	cd "$(srcdir)" && $(GO) vet -vettool="$$($(GO) tool -n ruraq)" ./...

lint:
	cd "$(srcdir)" && $(GOLANGCI_LINT) run ./...

lint-actions:
	cd "$(srcdir)" && $(ACTIONLINT) -shellcheck shellcheck .github/workflows/*.yml

vuln:
	cd "$(srcdir)" && $(GOVULNCHECK) ./...

cross:
	cd "$(srcdir)" && $(GO) generate ./examples/...
	cd "$(srcdir)" && GOOS=linux GOARCH=amd64 $(GO) build -o /dev/null ./cmd/ruraq
	cd "$(srcdir)" && GOOS=linux GOARCH=arm64 $(GO) build -o /dev/null ./cmd/ruraq
	cd "$(srcdir)" && GOOS=linux GOARCH=amd64 $(GO) build ./examples/...
	cd "$(srcdir)" && GOOS=linux GOARCH=arm64 $(GO) build ./examples/...

check-spdx:
	@set -eu; \
	find . -type f -name '*.go' -not -name 'zbpf.go' -not -path './.git/*' -not -path './.build/*' -not -path './.artifacts/*' -not -path './www/public/*' -print | sort | while IFS= read -r file; do \
		license='// SPDX-License-Identifier: Apache-2.0'; \
		case "$$file" in ./internal/testdata/*.go|./internal/*/testdata/*.go|./cmd/*/testdata/*.go) license='// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)' ;; esac; \
		line=1; \
		case "$$(sed -n '1p' "$$file")" in '//go:build '*) line=3 ;; esac; \
		actual_license=$$(sed -n "$${line}p" "$$file"); \
		actual_copyright=$$(sed -n "$$(($$line + 1))p" "$$file"); \
		if [ "$$actual_license" != "$$license" ] || [ "$$actual_copyright" != '// Copyright Authors of Ruraq' ]; then \
			printf 'invalid SPDX header in %s\n' "$$file" >&2; exit 1; \
		fi; \
	done; \
	test -f LICENSE; test -f LICENSE-GPL-2.0-only; \
	test -f LICENSE-BSD-2-Clause; test -f LICENSE-CC-BY-4.0; \
	test -z "$$(find www -type f -name '*.go' -not -path 'www/gendoc.go' -print -quit)"

deadcode:
	cd "$(srcdir)" && GOWORK=off $(GO) run $(DEADCODE_TOOL) -filter='^ruraq[.]dev(/|$$)' ./...
	cd "$(srcdir)" && GOWORK=off $(GO) run $(DEADCODE_TOOL) -test -filter='^ruraq[.]dev(/|$$)' ./...

test:
	cd "$(srcdir)" && $(GO) generate ./examples/...
	cd "$(srcdir)" && $(GO) test ./...

stdlib-audit:
	@mkdir -p "$(srcdir)/.artifacts"
	cd "$(srcdir)" && RURAQ_STDLIB_AUDIT=1 $(GO) test -json -run '^TestStdlibAudit$$' ./internal > .artifacts/stdlib-audit.jsonl
	@printf 'Stdlib audit: %s\n' "$(abspath $(srcdir)/.artifacts/stdlib-audit.jsonl)"

kernel kernel-experimental profile:
	@set -eu; \
	versions="$(KERNEL_VERSIONS)"; \
	experimental="$(KERNEL_EXPERIMENTAL_VERSIONS)"; \
	if [ "$@" = kernel-experimental ]; then \
		versions=""; \
		if [ -n "$(KERNEL_ONLY)" ]; then \
			found=; \
			for candidate in $$experimental; do if [ "$$candidate" = "$(KERNEL_ONLY)" ]; then found=yes; fi; done; \
			if [ -z "$$found" ]; then printf 'Unknown experimental kernel %s\n' "$(KERNEL_ONLY)" >&2; exit 1; fi; \
			experimental="$(KERNEL_ONLY)"; \
		fi; \
	elif [ "$@" = kernel ] && [ -n "$(KERNEL_ONLY)" ]; then \
		found=; \
		for candidate in $$versions; do if [ "$$candidate" = "$(KERNEL_ONLY)" ]; then found=yes; fi; done; \
		if [ -z "$$found" ]; then printf 'Unknown mandatory kernel %s\n' "$(KERNEL_ONLY)" >&2; exit 1; fi; \
		versions="$(KERNEL_ONLY)"; \
		experimental=""; \
	elif [ "$@" = profile ]; then \
		versions="$(selected_kernels)"; \
		experimental=""; \
		if [ -z "$$versions" ]; then printf 'Unknown kernel %s\n' "$(KERNEL)" >&2; exit 1; fi; \
		export RURAQ_VM_PROFILES=1; \
	fi; \
	export GOTOOLCHAIN=local CGO_ENABLED=0; \
	$(call lock_vm,Could not lock .artifacts); \
	output="$(CURDIR)/.artifacts"; \
	mkdir -p "$$output"; \
	printf 'Kernel evidence: %s\n' "$$output"; \
	cd "$(srcdir)"; \
	$(GO) generate ./examples/...; \
	$(GO) tool ruraq build -elf-only -entry CoreTaskPortability \
		-o "$$output/core.o" \
		./internal/testdata/core_task_portability.go; \
	if [ "$@" = profile ]; then \
		status=0; \
		runner=; \
		launcher=; \
		trap 'exit 130' INT TERM; \
		trap 'if [ -n "$$runner" ]; then kill -INT "$$runner" 2>/dev/null || :; wait "$$runner" || :; fi; \
			if [ -n "$$launcher" ]; then rm -f "$$launcher"; fi' 0; \
		$(make_vm_launcher); \
		export RURAQ_ARTIFACT_DIR="$$output"; \
		for version in $$versions; do \
			log="$$output/$$version.profile.jsonl"; \
			printf 'Linux %s: %s\n' "$$version" "$$log"; \
			$(vm_test) -count=1 -json \
				-cpuprofile="$$output/$$version.cpu.pprof" \
				-trace="$$output/$$version.trace.out" -o "$$output/$$version.test" \
				-run '^TestKernel_' ./internal > "$$log" & \
			runner=$$!; \
			if wait "$$runner"; then \
				printf 'Linux %s passed\n' "$$version"; \
			else \
				printf 'Linux %s failed (status %s)\n' "$$version" "$$?" >&2; status=1; \
			fi; \
			runner=; \
		done; \
		exit "$$status"; \
	fi; \
	bins="$$output/testbins"; \
	cache="$$output/elf-cache"; \
	rm -rf "$$bins"; \
	mkdir -p "$$bins" "$$cache"; \
	: > "$$bins/manifest.txt"; \
	idx=0; \
	for pkg in $$($(GO) list -f '{{if or .TestGoFiles .XTestGoFiles}}{{.ImportPath}}{{end}}' ./internal/... ./examples/...); do \
		dir=$$($(GO) list -f '{{.Dir}}' "$$pkg"); \
		idx=$$((idx + 1)); \
		printf '%s %s %s\n' "$$idx" "$$pkg" "$$dir" >> "$$bins/manifest.txt"; \
	done; \
	xargs -P "$$(nproc 2>/dev/null || echo 4)" -n 3 sh -c ' \
		bins="$$1"; go_bin="$$2"; idx="$$3"; pkg="$$4"; dir="$$5"; \
		"$$go_bin" test -c -o "$$bins/$$idx.test" "$$pkg" \
	' _ "$$bins" "$(GO)" < "$$bins/manifest.txt"; \
	printf '%s\n' \
		'#!/bin/sh' \
		'set -u' \
		'bins="$$1"; parallel="$$2"; suite_rc=0' \
		'while read -r idx pkg dir; do' \
		'	[ -n "$$idx" ] || continue' \
		'	printf "\n@@RURAQ_PKG_START %s@@\n" "$$pkg"' \
		'	(cd "$$dir" && "$$bins/$$idx.test" -test.v -test.count=1 -test.run "^TestKernel_" -test.parallel "$$parallel" 2>&1)' \
		'	rc=$$?' \
		'	if [ "$$rc" -ne 0 ]; then suite_rc=1; fi' \
		'	printf "\n@@RURAQ_PKG_END %s %d@@\n" "$$pkg" "$$rc"' \
		'done < "$$bins/manifest.txt"' \
		'exit "$$suite_rc"' > "$$bins/run-suite.sh"; \
	chmod +x "$$bins/run-suite.sh"; \
	printf '%s\n' \
		'#!/bin/sh' \
		'set -eu' \
		'go_bin="$$1"; raw="$$2"; tmp="$$raw.pkg"' \
		'cr=$$(printf "\r")' \
		'pkg=""' \
		'flush_pkg() {' \
		'	if [ -n "$$pkg" ] && [ -f "$$tmp" ]; then' \
		'		"$$go_bin" tool test2json -t -p "$$pkg" < "$$tmp"' \
		'		rm -f "$$tmp"' \
		'	fi' \
		'}' \
		'while IFS= read -r line; do' \
		'	line=$${line%"$$cr"}' \
		'	case "$$line" in' \
		'		*"@@RURAQ_PKG_START "*"@@"*)' \
		'			flush_pkg' \
		'			pkg=$${line#*"@@RURAQ_PKG_START "}' \
		'			pkg=$${pkg%%"@@"*}' \
		'			: > "$$tmp"' \
		'			;;' \
		'		*"@@RURAQ_PKG_END "*"@@"*)' \
		'			flush_pkg' \
		'			pkg=""' \
		'			;;' \
		'		*)' \
		'			if [ -n "$$pkg" ]; then printf "%s\n" "$$line" >> "$$tmp"; fi' \
		'			;;' \
		'	esac' \
		'done < "$$raw"' \
		'flush_pkg' > "$$bins/raw2jsonl.sh"; \
	chmod +x "$$bins/raw2jsonl.sh"; \
	export RURAQ_ARTIFACT_DIR="$$output" RURAQ_ELF_CACHE_DIR="$$cache"; \
	run_one_kernel() { \
		ver="$$1"; kind="$$2"; \
		raw="$$output/$$ver.raw"; \
		log="$$output/$$ver.jsonl"; \
		printf 'Linux %s (%s): %s\n' "$$ver" "$$kind" "$$log"; \
		rc=0; \
		env GOTMPDIR="$$output" RURAQ_KERNEL_TESTS=1 RURAQ_KERNEL_RELEASE="$$ver" \
			RURAQ_KERNEL_IMAGE_REF="$(KERNEL_REGISTRY):$$ver" \
			$(VM_NICE) $(TIMEOUT) $(TIMEOUTFLAGS) 15m \
			$(VIMTO) $(VIMTOFLAGS) -kernel "$(KERNEL_REGISTRY):$$ver" \
			exec -- "$$bins/run-suite.sh" "$$bins" "$(KERNEL_TEST_PARALLEL)" < /dev/null > "$$raw" || rc=$$?; \
		"$$bins/raw2jsonl.sh" "$(GO)" "$$raw" > "$$log"; \
		rm -f "$$raw"; \
		if ! grep -q '"Package":"ruraq.dev/internal"' "$$log"; then \
			printf 'Linux %s (%s) missing ruraq.dev/internal evidence in %s\n' "$$ver" "$$kind" "$$log" >&2; \
			rc=1; \
		fi; \
		if [ "$$rc" -eq 0 ]; then \
			printf 'Linux %s (%s) passed\n' "$$ver" "$$kind"; \
		else \
			printf 'Linux %s (%s) failed (status %s)\n' "$$ver" "$$kind" "$$rc" >&2; \
		fi; \
		return "$$rc"; \
	}; \
	jobs="$(KERNEL_JOBS)"; \
	pids=""; active=0; status=0; \
	trap 'for p in $$pids; do kill -INT "$$p" 2>/dev/null || :; done; wait; exit 130' INT TERM; \
	for ver in $$versions; do \
		run_one_kernel "$$ver" mandatory & \
		pids="$$pids $$!"; active=$$((active + 1)); \
		if [ "$$active" -ge "$$jobs" ]; then \
			set -- $$pids; first=$$1; shift; pids="$$*"; \
			wait "$$first" || status=1; \
			active=$$((active - 1)); \
		fi; \
	done; \
	for p in $$pids; do wait "$$p" || status=1; done; \
	for ver in $$experimental; do \
		run_one_kernel "$$ver" experimental || :; \
	done; \
	exit "$$status"

benchmark:
	@set -eu; \
	case "$(BENCHSTAT)" in \
		0) ;; \
		1) command -v benchstat >/dev/null 2>&1 || { \
			printf 'BENCHSTAT=1 requires benchstat on PATH\n' >&2; exit 1; }; ;; \
		*) printf 'BENCHSTAT must be 0 or 1, got "%s"\n' "$(BENCHSTAT)" >&2; exit 1 ;; \
	esac; \
	case "$(KERNEL)" in \
		*[!0-9.]*) printf 'Unknown kernel %s\n' "$(KERNEL)" >&2; exit 1 ;; \
	esac; \
	version="$(selected_kernels)"; \
	case "$$version" in \
		'') printf 'Unknown kernel %s\n' "$(KERNEL)" >&2; exit 1 ;; \
		*' '*) printf 'Ambiguous kernel %s matches %s\n' "$(KERNEL)" "$$version" >&2; exit 1 ;; \
	esac; \
	if ! [ "$(BENCHCOUNT)" -gt 0 ] 2>/dev/null; then \
		printf 'BENCHCOUNT must be a positive integer, got "%s"\n' "$(BENCHCOUNT)" >&2; exit 1; \
	fi; \
	$(call lock_vm,Could not lock benchmark environment); \
	output=; \
	runner=; \
	runner_signal=TERM; \
	trap 'exit 130' INT TERM; \
	trap 'if [ -n "$$runner" ]; then kill -$$runner_signal "$$runner" 2>/dev/null || :; wait "$$runner" || :; fi; \
		if [ -n "$$output" ]; then rm -rf "$$output"; fi' 0; \
	output=$$(mktemp -d "$(CURDIR)/.benchmark.XXXXXXXX"); \
	cd "$(srcdir)"; \
	metadata() { \
		printf '%s\n' "$$@"; \
		if [ "$(BENCHSTAT)" = 1 ]; then printf '%s\n' "$$@" >> "$$output/results"; fi; \
	}; \
	run_benchmark() { \
		if [ "$(BENCHSTAT)" = 1 ]; then "$$@" > "$$output/sample" & else "$$@" & fi; \
		runner=$$!; \
		status=0; \
		wait "$$runner" || status=$$?; \
		runner=; \
		if [ "$(BENCHSTAT)" = 1 ]; then \
			cat "$$output/sample"; \
			if [ "$$status" -eq 0 ]; then cat "$$output/sample" >> "$$output/results"; fi; \
		fi; \
		return "$$status"; \
	}; \
	metadata 'kernel-release: host'; \
	for unit in instructions/prog bpf-slots/prog code-B/prog instructions/batch bpf-slots/batch; do \
		metadata "Unit $$unit assume=exact better=lower"; \
	done; \
	for unit in elf-B/object btf-B/object btf-ext-B/object reg-moves/prog fp-loads/prog fp-stores/prog \
		stack-frame-B/prog max-frame-B/prog normalize-requests/prog normalizations/prog \
		normalize-insns/prog normalize-insns-elided/prog ssa-stack-values/prog scalar-spill-values/prog scalar-spill-slots/prog \
		objects/batch package-loads/batch reg-moves/batch stack-loads/batch stack-stores/batch stack-bytes/batch \
		max-function-stack/batch normalize-requests/batch normalizations/batch normalize-insns/batch \
		normalize-insns-elided/batch ssa-stack-values/batch scalar-spill-values/batch scalar-spill-slots/batch; do \
		metadata "Unit $$unit assume=exact"; \
	done; \
	printf 'Measuring BPF code generation\n' >&2; \
	run_benchmark $(GO) test ./internal -run '^$$' \
		-bench '^BenchmarkCompileObjects$$/^codegen$$' -benchtime=1x -count=1 -cpu=1; \
	printf 'Benchmarking compiler on host\n' >&2; \
	run_benchmark $(GO) test ./internal -run '^$$' \
		-bench '^BenchmarkCompileObjects$$/^(fresh-compiler-per-entry|new-compiler-per-batch|prepared-frontend)$$' \
		-benchtime="$(BENCHTIME)" -count="$(BENCHCOUNT)" -cpu=1 -benchmem; \
	printf 'Benchmarking BPF on Linux %s\n' "$$version" >&2; \
	metadata "kernel-release: $$version"; \
	$(make_vm_launcher); \
	export GOTOOLCHAIN=local CGO_ENABLED=0; \
	unset RURAQ_ARTIFACT_DIR RURAQ_VM_PROFILES; \
	runner_signal=INT; \
	run_benchmark $(vm_test) ./internal -run '^$$' -bench '^BenchmarkKernel_' \
		-benchtime="$(BENCHTIME)" -count="$(BENCHCOUNT)" -cpu=1; \
	if [ "$(BENCHSTAT)" = 1 ]; then benchstat "current=$$output/results" >&2; fi

print-kernels:
	@printf '%s\n%s\n' "$(KERNEL_VERSIONS)" "$(KERNEL_EXPERIMENTAL_VERSIONS)"

release:
	@set -eu; \
	version="$(VERSION)"; \
	case "$$version" in *[!A-Za-z0-9._+-]*) printf 'Invalid VERSION %s\n' "$$version" >&2; exit 1 ;; esac; \
	mkdir -p dist; \
	artifacts=; \
	for goarch in $(LINUX_GOARCHES); do \
		name="ruraq-$$version-linux-$$goarch"; \
		printf 'Building dist/%s\n' "$$name"; \
		CGO_ENABLED=0 GOOS=linux GOARCH="$$goarch" $(GO) build \
			-trimpath -buildvcs=false -ldflags='-s -w -buildid=' -o "dist/$$name" ./cmd/ruraq; \
		artifacts="$$artifacts $$name"; \
	done; \
	: > dist/SHA256SUMS; \
	for artifact in $$artifacts; do (cd dist && sha256sum "$$artifact") >> dist/SHA256SUMS; done

clean-dist:
	rm -rf dist

stage-evidence:
	@set -eu; \
	dst="$(CURDIR)/www/static/data/kernels"; \
	rm -rf "$$dst"; \
	mkdir -p "$$dst"; \
	for version in $(KERNEL_VERSIONS) $(KERNEL_EXPERIMENTAL_VERSIONS); do \
		src="$(CURDIR)/.artifacts/$$version.jsonl"; \
		if [ -f "$$src" ]; then \
			cp "$$src" "$$dst/$$version.jsonl"; \
		fi; \
	done

site: stage-evidence
	cd "$(srcdir)" && $(GO) generate ./examples/...
	cd "$(srcdir)" && $(GO) generate ./cmd/ruraq
	cd "$(srcdir)" && $(GO) run www/gendoc.go
	HUGO_PARAMS_KERNELVERSIONS="$(KERNEL_VERSIONS)" \
	HUGO_PARAMS_KERNELEXPERIMENTALVERSIONS="$(KERNEL_EXPERIMENTAL_VERSIONS)" \
	$(HUGO) --source www $(if $(wildcard .git),--enableGitInfo,)

clean:
	rm -f "$(program)"
	rm -rf .build www/static/data/kernels
	if test -d .artifacts; then $(FLOCK) $(FLOCKFLAGS) . rm -rf .artifacts; fi

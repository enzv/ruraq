SHELL = /bin/sh
srcdir = .

GO ?= go
GOFLAGS ?= -buildvcs=false
export GOFLAGS
GO_TOOL = $(GO) tool -modfile=tools.mod

HUGO ?= hugo
HUGO_FLAGS ?=

# Benchmark options.
BENCH_COUNT ?= 6
BENCH_FILTER ?= ^BenchmarkSweet/
BASELINE ?= 0
PROFILE ?= 0
PERF ?= 0
SWEET ?= 0
SWEET_CACHE ?= $(HOME)/.cache/ruraq-sweet
BENCH_PKGS ?= ./cmd/ruraq

# Test / kernel audit options.
AUDIT ?= 0
RACE ?= 0
STDLIB_AUDIT ?= 1
EXPERIMENTAL ?= 0
REQUIRE_STDLIB ?= 0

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
KERNEL_VERSIONS := 5.15.221 6.1.194 6.6.164 6.12.121 6.18.67 7.4
KERNEL_EXPERIMENTAL_VERSIONS :=
KERNEL_REGISTRY := ghcr.io/cilium/ci-kernels
VERSION ?= $(shell git describe --tags --abbrev=0 2>/dev/null || echo devel)
LINUX_GOARCHES := 386 amd64 arm arm64 loong64 mips mips64 mips64le mipsle ppc64 ppc64le riscv64 s390x

lock_vm = exec 9< "$(CURDIR)"; \
	$(FLOCK) $(FLOCKFLAGS) 9 || { printf '%s\n' '$(1)' >&2; exit 1; }

program = ruraq
go_sources = $(1) $(wildcard $(1)/*.go) \
	$(foreach dir,$(patsubst %/,%,$(wildcard $(1)/*/)),$(call go_sources,$(dir)))
sources = $(srcdir) $(srcdir)/Makefile $(srcdir)/go.mod $(srcdir)/go.sum \
	$(wildcard $(srcdir)/*.go) $(call go_sources,$(srcdir)/cmd) \
	$(call go_sources,$(srcdir)/internal)

.SUFFIXES:
.DELETE_ON_ERROR:
.PHONY: build test check bench kernel site clean release _print-kernels _stage-evidence

build: $(program)

$(program): $(sources)
	cd "$(srcdir)" && $(GO) build -o "$(abspath $@)" ./cmd/ruraq
	touch "$@"

ifeq ($(AUDIT),1)
test:
	mkdir -p "$(CURDIR)/.artifacts"
	cd "$(srcdir)" && RURAQ_STDLIB_AUDIT=1 $(GO) test -count=1 -json -run '^TestStdlibAudit$$' ./internal > .artifacts/stdlib-audit.jsonl
	@printf 'Stdlib audit: %s\n' "$(abspath $(srcdir)/.artifacts/stdlib-audit.jsonl)"
else
test:
	cd "$(srcdir)" && $(GO) generate ./examples/...
	cd "$(srcdir)" && $(if $(filter 1,$(RACE)),CGO_ENABLED=1 ,)$(GO) test $(if $(filter 1,$(RACE)),-race -timeout=40m ,)./...
endif

fmt:
	cd "$(srcdir)" && $(GO_TOOL) golangci-lint fmt ./...

check:
	@command -v shellcheck >/dev/null 2>&1 || { printf 'missing required tool: shellcheck\n' >&2; exit 1; }
	cd "$(srcdir)" && $(GO) mod verify
	cd "$(srcdir)" && $(GO) mod tidy -diff
	cd "$(srcdir)" && $(GO) generate ./examples/...
	cd "$(srcdir)" && $(GO) generate ./cmd/ruraq
	cd "$(srcdir)" && $(GO) run www/gendoc.go
	cd "$(srcdir)" && if git rev-parse --git-dir >/dev/null 2>&1; then git diff --exit-code -- cmd/ruraq/doc.go www/content/doc/cmd.md; fi
	cd "$(srcdir)" && $(GO) test ./...
	cd "$(srcdir)" && $(GO) vet ./...
	cd "$(srcdir)" && $(GO) vet -vettool="$$($(GO) tool -n ruraq)" ./...
	cd "$(srcdir)" && $(GO_TOOL) golangci-lint config verify
	cd "$(srcdir)" && $(GO_TOOL) golangci-lint fmt --diff ./...
	cd "$(srcdir)" && $(GO_TOOL) golangci-lint run ./...
	cd "$(srcdir)" && ! grep -nE '(^|[{;[:space:]])([[:alnum:]_]+[[:space:]]*,[[:space:]]*)?_[[:space:]]*=' internal/testdata/*.go | grep -vE '^[[:alnum:]_./-]+:[0-9]+:[[:space:]]*//|recover\(\)'
	cd "$(srcdir)" && $(GO_TOOL) actionlint -shellcheck shellcheck .github/workflows/*.yml
	cd "$(srcdir)" && GOWORK=off $(GO_TOOL) deadcode -filter='^ruraq[.]dev(/|$$)' ./...
	cd "$(srcdir)" && GOWORK=off $(GO_TOOL) deadcode -test -filter='^ruraq[.]dev(/|$$)' ./...
	cd "$(srcdir)" && $(GO_TOOL) govulncheck ./...
	cd "$(srcdir)" && GOOS=linux GOARCH=amd64 $(GO) build -o /dev/null ./cmd/ruraq
	cd "$(srcdir)" && GOOS=linux GOARCH=arm64 $(GO) build -o /dev/null ./cmd/ruraq
	cd "$(srcdir)" && GOOS=linux GOARCH=amd64 $(GO) build ./examples/...
	cd "$(srcdir)" && GOOS=linux GOARCH=arm64 $(GO) build ./examples/...

bench:
	cd "$(srcdir)" && $(GO) generate ./examples/...
	cd "$(srcdir)" && RURAQ_SWEET="$(SWEET)" RURAQ_SWEET_CACHE="$(SWEET_CACHE)" \
		RURAQ_SWEET_PERF="$(PERF)" \
		$(if $(filter 1,$(PROFILE)),RURAQ_SWEET_PROFILE_DIR="$(abspath $(srcdir))",) \
		$(GO) test -timeout=60m -run='^$$' -bench='$(BENCH_FILTER)' -benchmem \
		-count=$(BENCH_COUNT) $(BENCH_PKGS) > bench.new
	@cat "$(srcdir)/bench.new"
	@set -eu; \
	cd "$(srcdir)"; \
	if [ "$(BASELINE)" = "1" ]; then \
		mv bench.new bench.old; \
		printf 'Saved benchmark baseline to bench.old\n'; \
	elif [ -f bench.old ]; then \
		$(GO_TOOL) benchstat bench.old bench.new; \
	else \
		printf 'No bench.old baseline found; run "make bench BASELINE=1" to create one.\n'; \
	fi

kernel:
	@set -eu; \
	if [ "$(AUDIT)" = "1" ]; then \
		output="$(CURDIR)/.artifacts"; \
		mkdir -p "$$output"; \
		if [ -n "$(KERNEL_ONLY)" ]; then \
			found=; \
			for candidate in $(KERNEL_VERSIONS) $(KERNEL_EXPERIMENTAL_VERSIONS); do \
				if [ "$$candidate" = "$(KERNEL_ONLY)" ]; then found=yes; fi; \
			done; \
			if [ -z "$$found" ]; then printf 'Unknown kernel %s\n' "$(KERNEL_ONLY)" >&2; exit 1; fi; \
			export GOTOOLCHAIN=local CGO_ENABLED=0; \
			$(call lock_vm,Could not lock .artifacts); \
			cd "$(srcdir)"; \
			dir=$$($(GO) list -f '{{.Dir}}' ./internal); \
			$(GO) test -c -o "$$output/stdlib.test" ./internal; \
			raw="$$output/stdlib-$(KERNEL_ONLY).raw"; \
			tmp="$$output/stdlib-$(KERNEL_ONLY).clean"; \
			log="$$output/stdlib-$(KERNEL_ONLY).jsonl"; \
			cache="$$output/elf-cache"; \
			mkdir -p "$$cache"; \
			if [ ! -f "$$cache/stdlib.ready" ]; then \
				printf 'Precompiling stdlib audit probes on host...\n'; \
				(RURAQ_STDLIB_AUDIT=1 RURAQ_ELF_CACHE_DIR="$$cache" $(GO) test -count=1 -run '^TestStdlibAudit$$' ./internal >/dev/null); \
				touch "$$cache/stdlib.ready"; \
			fi; \
			printf '%s\n' \
				'#!/bin/sh' \
				'set -u' \
				'dir="$$1"; bin="$$2"; parallel="$$3"' \
				'printf "\n@@RURAQ_STDLIB_START@@\n"' \
				'(cd "$$dir" && "$$bin" -test.v -test.count=1 -test.run "^TestStdlibAudit$$" -test.parallel "$$parallel" 2>&1)' \
				'rc=$$?' \
				'printf "\n@@RURAQ_STDLIB_END %d@@\n" "$$rc"' \
				'exit "$$rc"' > "$$output/run-stdlib.sh"; \
			chmod +x "$$output/run-stdlib.sh"; \
			rc=0; \
			env GOTMPDIR="$$output" RURAQ_ARTIFACT_DIR="$$output" RURAQ_ELF_CACHE_DIR="$$cache" \
				RURAQ_STDLIB_AUDIT=1 RURAQ_STDLIB_CACHE_ONLY=1 RURAQ_KERNEL_TESTS=1 RURAQ_KERNEL_RELEASE="$(KERNEL_ONLY)" \
				RURAQ_KERNEL_IMAGE_REF="$(KERNEL_REGISTRY):$(KERNEL_ONLY)" \
				$(VM_NICE) $(TIMEOUT) $(TIMEOUTFLAGS) 30m \
				$(VIMTO) $(VIMTOFLAGS) -kernel "$(KERNEL_REGISTRY):$(KERNEL_ONLY)" \
				exec -- "$$output/run-stdlib.sh" "$$dir" "$$output/stdlib.test" "$(KERNEL_TEST_PARALLEL)" < /dev/null > "$$raw" || rc=$$?; \
			cr=$$(printf '\r'); \
			capturing=0; \
			: > "$$tmp"; \
			while IFS= read -r line; do \
				line=$${line%"$$cr"}; \
				case "$$line" in \
					*"@@RURAQ_STDLIB_START@@"*) capturing=1 ;; \
					*"@@RURAQ_STDLIB_END "*"@@"*) capturing=0 ;; \
					*) if [ "$$capturing" = "1" ]; then printf '%s\n' "$$line" >> "$$tmp"; fi ;; \
				esac; \
			done < "$$raw"; \
			$(GO) tool test2json -t -p ruraq.dev/internal < "$$tmp" > "$$log"; \
			rm -f "$$raw" "$$tmp" "$$output/run-stdlib.sh"; \
			if ! grep -q '"Test":"TestStdlibAudit"' "$$log"; then \
				printf 'Stdlib audit missing TestStdlibAudit evidence in %s\n' "$$log" >&2; \
				rc=1; \
			fi; \
			printf 'Stdlib audit (%s): %s\n' "$(KERNEL_ONLY)" "$$log"; \
			exit "$$rc"; \
		fi; \
		cd "$(srcdir)"; \
		RURAQ_STDLIB_AUDIT=1 $(GO) test -count=1 -json -run '^TestStdlibAudit$$' ./internal > "$$output/stdlib-audit.jsonl"; \
		printf 'Stdlib audit: %s\n' "$$output/stdlib-audit.jsonl"; \
		exit 0; \
	fi; \
	versions="$(KERNEL_VERSIONS)"; \
	experimental="$(KERNEL_EXPERIMENTAL_VERSIONS)"; \
	if [ "$(EXPERIMENTAL)" = "1" ]; then \
		versions=""; \
		if [ -n "$(KERNEL_ONLY)" ]; then \
			found=; \
			for candidate in $$experimental; do if [ "$$candidate" = "$(KERNEL_ONLY)" ]; then found=yes; fi; done; \
			if [ -z "$$found" ]; then printf 'Unknown experimental kernel %s\n' "$(KERNEL_ONLY)" >&2; exit 1; fi; \
			experimental="$(KERNEL_ONLY)"; \
		fi; \
	elif [ -n "$(KERNEL_ONLY)" ]; then \
		found=; \
		for candidate in $$versions; do if [ "$$candidate" = "$(KERNEL_ONLY)" ]; then found=yes; fi; done; \
		if [ -z "$$found" ]; then printf 'Unknown mandatory kernel %s\n' "$(KERNEL_ONLY)" >&2; exit 1; fi; \
		versions="$(KERNEL_ONLY)"; \
		experimental=""; \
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
		./internal/testdata/objects.go; \
	bins="$$output/testbins"; \
	cache="$$output/elf-cache"; \
	rm -rf "$$bins"; \
	mkdir -p "$$bins" "$$cache"; \
	: > "$$bins/manifest.txt"; \
	idx=0; \
	for pkg in $$($(GO) list -f '{{if or .TestGoFiles .XTestGoFiles}}{{.ImportPath}}{{end}}' ./internal ./examples/...); do \
		dir=$$($(GO) list -f '{{.Dir}}' "$$pkg"); \
		idx=$$((idx + 1)); \
		printf '%s %s %s\n' "$$idx" "$$pkg" "$$dir" >> "$$bins/manifest.txt"; \
	done; \
	sed -n 's/^func \(Test[A-Za-z0-9]*\)(.*/\1/p' internal/kernel_test.go internal/stdlib_test.go | grep -v '^TestStdlibAudit$$' | paste -sd '|' - > "$$bins/internal.run"; \
	xargs -P "$$(nproc 2>/dev/null || echo 4)" -n 3 sh -c ' \
		bins="$$1"; go_bin="$$2"; idx="$$3"; pkg="$$4"; dir="$$5"; \
		"$$go_bin" test -c -o "$$bins/$$idx.test" "$$pkg" \
	' _ "$$bins" "$(GO)" < "$$bins/manifest.txt"; \
	if [ "$(STDLIB_AUDIT)" = "1" ] && [ ! -f "$$cache/stdlib.ready" ]; then \
		printf 'Precompiling stdlib audit probes on host...\n'; \
		(RURAQ_STDLIB_AUDIT=1 RURAQ_ELF_CACHE_DIR="$$cache" $(GO) test -count=1 -run '^TestStdlibAudit$$' ./internal >/dev/null); \
		touch "$$cache/stdlib.ready"; \
	fi; \
	printf '%s\n' \
		'#!/bin/sh' \
		'set -u' \
		'bins="$$1"; parallel="$$2"; suite_rc=0' \
		'internal_bin=""; internal_dir=""' \
		'internal_run=$$(cat "$$bins/internal.run")' \
		'while read -r idx pkg dir; do' \
		'	[ -n "$$idx" ] || continue' \
		'	printf "\n@@RURAQ_PKG_START %s@@\n" "$$pkg"' \
		'	if [ "$$pkg" = "ruraq.dev/internal" ]; then' \
		'		internal_bin="$$bins/$$idx.test"' \
		'		internal_dir="$$dir"' \
		'		(cd "$$dir" && GOMEMLIMIT=1200MiB "$$bins/$$idx.test" -test.v -test.count=1 -test.run "^($$internal_run)$$" -test.parallel "$$parallel" 2>&1)' \
		'	else' \
		'		(cd "$$dir" && GOMEMLIMIT=1200MiB "$$bins/$$idx.test" -test.v -test.count=1 -test.parallel "$$parallel" 2>&1)' \
		'	fi' \
		'	rc=$$?' \
		'	if [ "$$rc" -ne 0 ]; then suite_rc=1; fi' \
		'	printf "\n@@RURAQ_PKG_END %s %d@@\n" "$$pkg" "$$rc"' \
		'done < "$$bins/manifest.txt"' \
		'if [ "$${RURAQ_RUN_STDLIB:-0}" = "1" ] && [ -n "$$internal_bin" ]; then' \
		'	printf "\n@@RURAQ_STDLIB_START@@\n"' \
		'	(cd "$$internal_dir" && RURAQ_STDLIB_AUDIT=1 RURAQ_STDLIB_CACHE_ONLY=1 "$$internal_bin" -test.v -test.count=1 -test.run "^TestStdlibAudit$$" -test.parallel "$$parallel" 2>&1)' \
		'	stdlib_rc=$$?' \
		'	printf "\n@@RURAQ_STDLIB_END %d@@\n" "$$stdlib_rc"' \
		'	if [ "$$stdlib_rc" -ne 0 ]; then suite_rc="$$stdlib_rc"; fi' \
		'fi' \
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
		'		*"@@RURAQ_PKG_END "*"@@"*|*"@@RURAQ_STDLIB_START@@"*)' \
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
			RURAQ_RUN_STDLIB="$(STDLIB_AUDIT)" \
			$(VM_NICE) $(TIMEOUT) $(TIMEOUTFLAGS) 15m \
			$(VIMTO) $(VIMTOFLAGS) -kernel "$(KERNEL_REGISTRY):$$ver" \
			exec -- "$$bins/run-suite.sh" "$$bins" "$(KERNEL_TEST_PARALLEL)" < /dev/null > "$$raw" || rc=$$?; \
		"$$bins/raw2jsonl.sh" "$(GO)" "$$raw" > "$$log"; \
		if [ "$(STDLIB_AUDIT)" = "1" ]; then \
			stdlib_tmp="$$output/stdlib-$$ver.clean"; \
			stdlib_log="$$output/stdlib-$$ver.jsonl"; \
			cr=$$(printf '\r'); \
			capturing=0; \
			: > "$$stdlib_tmp"; \
			while IFS= read -r line; do \
				line=$${line%"$$cr"}; \
				case "$$line" in \
					*"@@RURAQ_STDLIB_START@@"*) capturing=1 ;; \
					*"@@RURAQ_STDLIB_END "*"@@"*) capturing=0 ;; \
					*) if [ "$$capturing" = "1" ]; then printf '%s\n' "$$line" >> "$$stdlib_tmp"; fi ;; \
				esac; \
			done < "$$raw"; \
			$(GO) tool test2json -t -p ruraq.dev/internal < "$$stdlib_tmp" > "$$stdlib_log"; \
			rm -f "$$stdlib_tmp"; \
			if ! grep -q '"Test":"TestStdlibAudit"' "$$stdlib_log"; then \
				printf 'Linux %s (%s) missing TestStdlibAudit evidence in %s\n' "$$ver" "$$kind" "$$stdlib_log" >&2; \
				if [ "$$kind" = "mandatory" ]; then rc=1; fi; \
			fi; \
		fi; \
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

_print-kernels:
	@printf '%s\n%s\n' "$(KERNEL_VERSIONS)" "$(KERNEL_EXPERIMENTAL_VERSIONS)"

_stage-evidence:
	@set -eu; \
	dst="$(CURDIR)/www/static/data/kernels"; \
	stdlib_dir="$(CURDIR)/www/static/data/stdlib"; \
	stdlib_dst="$(CURDIR)/www/static/data/stdlib.jsonl"; \
	rm -rf "$$dst" "$$stdlib_dir" "$$stdlib_dst"; \
	mkdir -p "$$dst"; \
	staged_stdlib=0; \
	for version in $(KERNEL_VERSIONS) $(KERNEL_EXPERIMENTAL_VERSIONS); do \
		case "$$version" in \
			[0-9]*) \
				case "$$version" in \
					*.profile) continue ;; \
				esac; \
				src="$(CURDIR)/.artifacts/$$version.jsonl"; \
				if [ -f "$$src" ]; then \
					cp "$$src" "$$dst/$$version.jsonl"; \
				fi; \
				stdlib_ver_src="$(CURDIR)/.artifacts/stdlib-$$version.jsonl"; \
				if [ -f "$$stdlib_ver_src" ]; then \
					mkdir -p "$$stdlib_dir"; \
					cp "$$stdlib_ver_src" "$$stdlib_dir/$$version.jsonl"; \
					staged_stdlib=1; \
				fi; \
				;; \
		esac; \
	done; \
	stdlib_src="$(CURDIR)/.artifacts/stdlib-audit.jsonl"; \
	if [ "$$staged_stdlib" = "0" ] && [ -f "$$stdlib_src" ]; then \
		cp "$$stdlib_src" "$$stdlib_dst"; \
	fi

site: _stage-evidence
	@command -v "$(HUGO)" >/dev/null 2>&1 || { printf 'missing required tool: %s\n' "$(HUGO)" >&2; exit 1; }
	cd "$(srcdir)" && $(GO) generate ./examples/...
	cd "$(srcdir)" && $(GO) generate ./cmd/ruraq
	cd "$(srcdir)" && $(GO) run www/gendoc.go $(if $(filter 1,$(REQUIRE_STDLIB)),-require-stdlib,)
	$(if $(strip $(HUGO_FLAGS)),,rm -rf "$(srcdir)/www/public")
	HUGO_PARAMS_KERNELVERSIONS="$(KERNEL_VERSIONS)" \
	HUGO_PARAMS_KERNELEXPERIMENTALVERSIONS="$(KERNEL_EXPERIMENTAL_VERSIONS)" \
	$(HUGO) --source www $(if $(wildcard .git),--enableGitInfo,) $(HUGO_FLAGS)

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

clean:
	rm -f "$(program)" bench.old bench.new *.pprof trace.out perf.data www/static/data/stdlib.jsonl
	rm -rf dist .build www/static/data/kernels www/static/data/stdlib www/public www/resources
	if test -d .artifacts; then $(FLOCK) $(FLOCKFLAGS) . rm -rf .artifacts; fi

// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

// Package testenv provides test-only kernel environment checks, ELF caching,
// Cilium eBPF loading/BPF_PROG_RUN helpers, and structured test evidence
// recording. It has no dependency on any compiler package.
package testenv

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/btf"
	"github.com/cilium/ebpf/ringbuf"
	"golang.org/x/sys/unix"
)

const (
	// KernelTestsEnv enables Linux BPF kernel verification tests when set to "1".
	KernelTestsEnv = "RURAQ_KERNEL_TESTS"
	// KernelVMProfilesEnv enables kernel VM phase profiling logs when set to "1".
	KernelVMProfilesEnv = "RURAQ_VM_PROFILES"
	// KernelELFCacheEnv specifies the directory used to cache compiled kernel test ELFs.
	KernelELFCacheEnv = "RURAQ_ELF_CACHE_DIR"
	// StdlibCacheOnlyEnv disables on-demand compilation in TestStdlibAudit
	// when set to "1", requiring every probe and curated fixture to hit
	// RURAQ_ELF_CACHE_DIR.
	StdlibCacheOnlyEnv = "RURAQ_STDLIB_CACHE_ONLY"
	// ArtifactDirEnv overrides the directory where content-addressed test ELF artifacts are saved.
	ArtifactDirEnv = "RURAQ_ARTIFACT_DIR"
)

const (
	XDPDrop    = 1
	XDPPass    = 2
	TCOK       = 0
	TCShot     = 2
	TCRedirect = 7
)

// KernelEnabled reports whether Linux BPF kernel verification tests are enabled.
func KernelEnabled() bool {
	return os.Getenv(KernelTestsEnv) == "1"
}

// RequireKernel skips the test unless RURAQ_KERNEL_TESTS=1 is set.
func RequireKernel(t testing.TB) {
	t.Helper()
	if !KernelEnabled() {
		SkipDisabled(t, "set RURAQ_KERNEL_TESTS=1 to run Linux BPF kernel verification tests")
	}
}

// VMProfilesEnabled reports whether kernel VM profiling logs are enabled.
func VMProfilesEnabled() bool {
	return os.Getenv(KernelVMProfilesEnv) == "1"
}

// StdlibCacheOnly reports whether TestStdlibAudit requires precompiled cache
// entries in RURAQ_ELF_CACHE_DIR instead of compiling on demand.
func StdlibCacheOnly() bool {
	return os.Getenv(StdlibCacheOnlyEnv) == "1"
}

// KernelRelease returns the running kernel's uname release string.
func KernelRelease() (string, error) {
	var uts unix.Utsname
	if err := unix.Uname(&uts); err != nil {
		return "", fmt.Errorf("read kernel release: %w", err)
	}
	return unix.ByteSliceToString(uts.Release[:]), nil
}

// KernelVersion parses the major and minor version numbers from the running
// kernel's uname release string.
func KernelVersion() (major, minor int, err error) {
	release, err := KernelRelease()
	if err != nil {
		return 0, 0, err
	}
	parts := strings.SplitN(release, ".", 3)
	if len(parts) < 2 {
		return 0, 0, fmt.Errorf("parse kernel release %q: missing minor version", release)
	}
	major, err = strconv.Atoi(parts[0])
	if err != nil {
		return 0, 0, fmt.Errorf("parse kernel major version from %q: %w", release, err)
	}
	minorStr := parts[1]
	for i := 0; i < len(minorStr); i++ {
		if minorStr[i] < '0' || minorStr[i] > '9' {
			minorStr = minorStr[:i]
			break
		}
	}
	minor, err = strconv.Atoi(minorStr)
	if err != nil {
		return 0, 0, fmt.Errorf("parse kernel minor version from %q: %w", release, err)
	}
	return major, minor, nil
}

// KernelBTF loads and caches the running kernel's /sys/kernel/btf/vmlinux spec.
var KernelBTF = sync.OnceValues(btf.LoadKernelSpec)

// SHA256Hex returns the lowercase hexadecimal SHA-256 digest of contents.
func SHA256Hex(contents []byte) string {
	sum := sha256.Sum256(contents)
	return hex.EncodeToString(sum[:])
}

// ArtifactNeedsNativeKernelBTF reports whether the compiled ELF layout or BTF
// relocations depend on the running kernel's /sys/kernel/btf/vmlinux.
func ArtifactNeedsNativeKernelBTF(source string, kind ebpf.ProgramType, section string, hasKernelBTF bool) bool {
	if hasKernelBTF {
		return true
	}
	switch kind {
	case ebpf.Tracing, ebpf.LSM, ebpf.StructOps, ebpf.Extension:
		return true
	}
	cleanSrc := filepath.ToSlash(filepath.Clean(source))
	for _, btfDep := range []string{"channels.go", "async.go", "objects.go"} {
		if strings.HasSuffix(cleanSrc, "/"+btfDep) || cleanSrc == btfDep {
			return true
		}
	}
	if section != "" {
		for _, prefix := range []string{
			"fentry", "fexit", "fmod_ret", "freplace", "lsm", "struct_ops", "iter/", "tp_btf/",
		} {
			if strings.HasPrefix(section, prefix) {
				return true
			}
		}
	}
	return false
}

// ELFCacheKey computes a deterministic cache key for a compiled test ELF object.
func ELFCacheKey(source, entry string, kind ebpf.ProgramType, license, section string, enableBTF, enableCORE bool) string {
	payload := fmt.Sprintf("v1\x00%s\x00%s\x00%d\x00%s\x00%s\x00%t\x00%t",
		filepath.ToSlash(filepath.Clean(source)),
		entry,
		kind,
		license,
		section,
		enableBTF,
		enableCORE,
	)
	return SHA256Hex([]byte(payload))
}

// ReadCachedELF reads a cached ELF object by key from RURAQ_ELF_CACHE_DIR.
func ReadCachedELF(key string) ([]byte, bool) {
	cacheDir := os.Getenv(KernelELFCacheEnv)
	if cacheDir == "" {
		return nil, false
	}
	path := filepath.Join(cacheDir, key+".o")
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, false
	}
	return data, true
}

// WriteCachedELF writes an ELF object by key to RURAQ_ELF_CACHE_DIR.
func WriteCachedELF(key string, object []byte) error {
	cacheDir := os.Getenv(KernelELFCacheEnv)
	if cacheDir == "" {
		return nil
	}
	path := filepath.Join(cacheDir, key+".o")
	return WriteContentAddressedFile(path, object)
}

// ReadCachedCompileError reads a cached plain UTF-8 compile error message by
// key from RURAQ_ELF_CACHE_DIR.
func ReadCachedCompileError(key string) (string, bool) {
	cacheDir := os.Getenv(KernelELFCacheEnv)
	if cacheDir == "" {
		return "", false
	}
	path := filepath.Join(cacheDir, key+".err")
	data, err := os.ReadFile(path)
	if err != nil {
		return "", false
	}
	return string(data), true
}

// WriteCachedCompileError atomically writes a plain UTF-8 compile error message
// by key to RURAQ_ELF_CACHE_DIR.
func WriteCachedCompileError(key, errMsg string) error {
	cacheDir := os.Getenv(KernelELFCacheEnv)
	if cacheDir == "" {
		return nil
	}
	path := filepath.Join(cacheDir, key+".err")
	file, err := os.CreateTemp(cacheDir, ".err-*")
	if err != nil {
		return fmt.Errorf("create temporary file for cached compile error %q: %w", path, err)
	}
	tmpPath := file.Name()
	cleanup := true
	defer func() {
		if cleanup {
			_ = os.Remove(tmpPath)
		}
	}()
	if _, err := file.WriteString(errMsg); err != nil {
		_ = file.Close()
		return fmt.Errorf("write cached compile error %q: %w", path, err)
	}
	if err := file.Close(); err != nil {
		return fmt.Errorf("close cached compile error %q: %w", path, err)
	}
	if err := os.Rename(tmpPath, path); err != nil {
		return fmt.Errorf("publish cached compile error %q: %w", path, err)
	}
	cleanup = false
	return nil
}

// KernelCompilePath resolves an internal/testdata/... relative source path
// from a test running inside the internal package directory.
func KernelCompilePath(source string) string {
	if filepath.IsAbs(source) {
		return source
	}
	clean := filepath.ToSlash(filepath.Clean(source))
	if strings.HasPrefix(clean, "internal/testdata/") {
		return filepath.Join("..", filepath.FromSlash(clean))
	}
	return source
}

// RepositoryRoot locates the nearest parent directory containing go.mod.
func RepositoryRoot() (string, error) {
	directory, err := os.Getwd()
	if err != nil {
		return "", fmt.Errorf("get working directory: %w", err)
	}
	for {
		if info, err := os.Stat(filepath.Join(directory, "go.mod")); err == nil && !info.IsDir() {
			return directory, nil
		} else if err != nil && !errors.Is(err, os.ErrNotExist) {
			return "", fmt.Errorf("inspect module file in %q: %w", directory, err)
		}
		parent := filepath.Dir(directory)
		if parent == directory {
			break
		}
		directory = parent
	}
	return "", errors.New("could not find repository go.mod")
}

// WriteContentAddressedFile atomically publishes contents to path without
// overwriting a concurrent writer's file, verifying byte equality on collision.
func WriteContentAddressedFile(path string, contents []byte) error {
	file, err := os.CreateTemp(filepath.Dir(path), ".artifact-*")
	if err != nil {
		return fmt.Errorf("create temporary file for content-addressed object %q: %w", path, err)
	}
	defer os.Remove(file.Name())
	if _, err := file.Write(contents); err != nil {
		_ = file.Close()
		return fmt.Errorf("write content-addressed object %q: %w", path, err)
	}
	if err := file.Close(); err != nil {
		return fmt.Errorf("close content-addressed object %q: %w", path, err)
	}

	// Publish the complete file without replacing a concurrent writer's file.
	if err := os.Link(file.Name(), path); err == nil {
		return nil
	} else if !errors.Is(err, os.ErrExist) {
		return fmt.Errorf("publish content-addressed object %q: %w", path, err)
	}
	info, err := os.Lstat(path)
	if err != nil {
		return fmt.Errorf("stat existing content-addressed object %q: %w", path, err)
	}
	if !info.Mode().IsRegular() {
		return fmt.Errorf("existing content-addressed object %q is not a regular file", path)
	}
	existing, err := os.ReadFile(path)
	if err != nil {
		return fmt.Errorf("read existing content-addressed object %q: %w", path, err)
	}
	if !bytes.Equal(existing, contents) {
		return fmt.Errorf("existing content-addressed object %q does not match its digest", path)
	}
	return nil
}

// NetworkTestRunPacket pads data to the 14-byte minimum Ethernet frame length
// required by BPF_PROG_TEST_RUN for XDP and TC programs.
func NetworkTestRunPacket(data []byte) []byte {
	const minFrameLength = 14
	if len(data) >= minFrameLength {
		return data
	}
	packet := make([]byte, minFrameLength)
	copy(packet, data)
	return packet
}

// XDPPacketWords encodes little-endian uint32 words into an XDP test packet.
func XDPPacketWords(words ...uint32) []byte {
	packet := make([]byte, len(words)*4)
	for index, word := range words {
		binary.LittleEndian.PutUint32(packet[index*4:], word)
	}
	return NetworkTestRunPacket(packet)
}

// KernelTraceEvent is the 16-byte ringbuf record layout used by kernel tracepoint tests.
type KernelTraceEvent struct {
	PID   uint32
	Kind  uint32
	Value uint64
}

// ReadSingleKernelTraceEvent reads from reader until exactly one event matching
// want.PID is observed and verifies it equals want.
func ReadSingleKernelTraceEvent(t *testing.T, reader *ringbuf.Reader, want KernelTraceEvent) {
	t.Helper()

	reader.SetDeadline(time.Now().Add(3 * time.Second))
	matched := 0
	for {
		record, err := reader.Read()
		if err != nil {
			if errors.Is(err, os.ErrDeadlineExceeded) {
				break
			}
			t.Fatalf("read tracepoint event: %v", err)
		}
		if len(record.RawSample) != 16 {
			t.Fatalf("tracepoint event size = %d, want 16", len(record.RawSample))
		}
		got := KernelTraceEvent{
			PID:   binary.NativeEndian.Uint32(record.RawSample[:4]),
			Kind:  binary.NativeEndian.Uint32(record.RawSample[4:8]),
			Value: binary.NativeEndian.Uint64(record.RawSample[8:16]),
		}
		if got.PID != want.PID {
			continue
		}
		matched++
		if got != want {
			t.Fatalf("tracepoint event = %+v, want %+v", got, want)
		}
		if matched > 1 {
			t.Fatalf("tracepoint emitted multiple events for pid %d; want exactly one", want.PID)
		}
		reader.SetDeadline(time.Now().Add(50 * time.Millisecond))
	}
	if matched != 1 {
		t.Fatalf("matching tracepoint event count = %d, want exactly one event %+v", matched, want)
	}
}

// FormatKernelLoadError formats an eBPF load error, expanding any verifier log.
func FormatKernelLoadError(err error) string {
	var verifierError *ebpf.VerifierError
	if errors.As(err, &verifierError) {
		return fmt.Sprintf("%v\n%s", err, strings.Join(verifierError.Log, "\n"))
	}
	return fmt.Sprintf("%+v", err)
}

// LoadCollectionFromELF parses object through Cilium, records collection facts,
// loads the collection into the kernel, records verifier outcome/stats, and
// registers collection.Close on cleanupOwner (or t).
func LoadCollectionFromELF(t *testing.T, entry string, object []byte, loading ebpf.ProgramOptions, cleanupOwner ...*testing.T) (*ebpf.Collection, error) {
	t.Helper()
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(object))
	if err != nil {
		return nil, fmt.Errorf("parse %s ELF through Cilium: %w", entry, err)
	}
	RecordCollection(t, spec)
	loading.LogLevel |= ebpf.LogLevelStats
	loadStarted := time.Now()
	collection, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{Programs: loading})
	LogKernelPhase(t, "load", entry, time.Since(loadStarted))
	RecordVerifierOutcome(t, err)
	if err != nil {
		return nil, fmt.Errorf("load kernel collection for %s:\n%s: %w", entry, FormatKernelLoadError(err), err)
	}
	owner := t
	if len(cleanupOwner) != 0 && cleanupOwner[0] != nil {
		owner = cleanupOwner[0]
	}
	owner.Cleanup(collection.Close)
	RecordVerifierStats(t, entry, collection.Programs[entry])
	return collection, nil
}

// VerifyXDPObject parses and loads obj into the kernel verifier, recording
// verifier outcome and stats, and immediately closes the collection.
func VerifyXDPObject(t *testing.T, obj []byte, entry string) error {
	t.Helper()
	spec, err := ebpf.LoadCollectionSpecFromReader(bytes.NewReader(obj))
	if err != nil {
		return fmt.Errorf("parse %s ELF through Cilium: %w", entry, err)
	}
	col, err := ebpf.NewCollectionWithOptions(spec, ebpf.CollectionOptions{
		Programs: ebpf.ProgramOptions{LogLevel: ebpf.LogLevelStats},
	})
	RecordVerifierOutcome(t, err)
	if err != nil {
		return err
	}
	defer col.Close()
	RecordVerifierStats(t, entry, col.Programs[entry])
	return nil
}

// VerifierStats holds parsed verifier instruction and state counts.
type VerifierStats struct {
	ProcessedInsns int
	TotalStates    int
}

// ParseVerifierStats extracts processed instruction and total state counts from
// a Linux BPF verifier log.
func ParseVerifierStats(log string) (VerifierStats, bool) {
	var stats VerifierStats
	var found bool
	for line := range strings.SplitSeq(log, "\n") {
		if after, ok := strings.CutPrefix(strings.TrimSpace(line), "processed "); ok {
			if _, err := fmt.Sscanf(after, "%d insns", &stats.ProcessedInsns); err == nil {
				found = true
			}
		}
		if _, after, ok := strings.Cut(line, "total_states "); ok {
			_, _ = fmt.Sscanf(after, "%d", &stats.TotalStates)
		}
	}
	return stats, found
}

// LogKernelPhase logs timing for a kernel test phase when RURAQ_VM_PROFILES=1.
func LogKernelPhase(t *testing.T, phase, entry string, elapsed time.Duration) {
	t.Helper()
	if VMProfilesEnabled() {
		t.Logf("profile phase=%s entry=%s elapsed=%s", phase, entry, elapsed)
	}
}

// ProgramTest executes program with packet via BPF_PROG_TEST_RUN and records run evidence.
func ProgramTest(t *testing.T, program *ebpf.Program, packet []byte) (uint32, []byte, error) {
	t.Helper()
	started := time.Now()
	result, output, err := program.Test(packet)
	LogKernelPhase(t, "run", t.Name(), time.Since(started))
	RecordRunCall(t, err)
	return result, output, err
}

// ProgramResult executes an XDP program that writes a native-endian uint32
// result into bytes [0:4] and returns XDP_PASS, verifying the rest of the
// packet is unmodified.
func ProgramResult(t *testing.T, program *ebpf.Program, packet []byte) (uint32, error) {
	t.Helper()
	if len(packet) < 4 {
		return 0, fmt.Errorf("XDP result packet length = %d, want at least 4", len(packet))
	}
	input := bytes.Clone(packet)
	action, output, err := ProgramTest(t, program, packet)
	if err != nil {
		return 0, err
	}
	if action != uint32(XDPPass) {
		return 0, fmt.Errorf("XDP action = %d, want pass (%d)", action, XDPPass)
	}
	if len(output) != len(input) {
		return 0, fmt.Errorf("XDP output packet length = %d, want %d", len(output), len(input))
	}
	result := binary.NativeEndian.Uint32(output[:4])
	want := bytes.Clone(input)
	binary.NativeEndian.PutUint32(want[:4], result)
	if !bytes.Equal(output, want) {
		return 0, fmt.Errorf("XDP output packet = %x, want input packet with result at bytes [0:4] = %x", output, want)
	}
	return result, nil
}

// ProgramRun executes program via BPF_PROG_RUN with options and records run evidence.
func ProgramRun(t *testing.T, program *ebpf.Program, options *ebpf.RunOptions) (uint32, error) {
	t.Helper()
	started := time.Now()
	result, err := program.Run(options)
	LogKernelPhase(t, "run", t.Name(), time.Since(started))
	RecordRunCall(t, err)
	return result, err
}

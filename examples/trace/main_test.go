// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
	"golang.org/x/sys/unix"
)

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"AuditOpenAt", "EnterOpen", "ExitOpen"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"watchedPIDs", "inFlightStart", "openStats"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestTrace(t *testing.T) {
	t.Run("go", func(t *testing.T) {
		if isWriteIntent(0) {
			t.Error("isWriteIntent(O_RDONLY) = true, want false")
		}
		if !isWriteIntent(openFlagWrOnly) || !isWriteIntent(openFlagRdWr) || !isWriteIntent(openFlagCreat) {
			t.Error("expected write intent for WRONLY, RDWR, and CREAT")
		}

		if !isRegularFile(inodeModeRegular | 0o644) {
			t.Error("expected regular file mode 0100644 to match")
		}
		if isExecutableFile(inodeModeRegular | 0o644) {
			t.Error("expected 0100644 not to match executable")
		}
		if !isExecutableFile(inodeModeRegular | 0o755) {
			t.Error("expected 0100755 to match executable regular file")
		}
		if isRegularFile(0o040755) || isExecutableFile(0o040755) {
			t.Error("expected directory mode 0040755 not to match regular file")
		}
	})

	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) ||
			(errors.Is(err, syscall.EINVAL) && strings.HasPrefix(os.Getenv("RURAQ_KERNEL_RELEASE"), "5.15")) {
			t.Skipf("BloomFilter requires Linux 5.16+: %v", err)
		}
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	selfPID := uint32(os.Getpid())
	if err := objs.WatchedPIDs.Put(nil, selfPID); err != nil {
		t.Fatalf("WatchedPIDs.Put(%d): %v", selfPID, err)
	}

	openAtLink, err := link.AttachTracing(link.TracingOptions{Program: objs.AuditOpenAt})
	if err != nil {
		t.Fatalf("AttachTracing(AuditOpenAt): %v", err)
	}
	defer func() { _ = openAtLink.Close() }()

	enterLink, err := link.AttachTracing(link.TracingOptions{Program: objs.EnterOpen})
	if err != nil {
		t.Fatalf("AttachTracing(EnterOpen): %v", err)
	}
	defer func() { _ = enterLink.Close() }()

	exitLink, err := link.AttachTracing(link.TracingOptions{Program: objs.ExitOpen})
	if err != nil {
		t.Fatalf("AttachTracing(ExitOpen): %v", err)
	}
	defer func() { _ = exitLink.Close() }()

	// 1. Create an executable regular file on /tmp (avoiding 9pfs atomic_open
	// mounts that bypass vfs_open in Linux 7.4+), then open it read-write via
	// openat2 so vfs_open observes write intent on an existing regular file.
	probeDir, err := os.MkdirTemp("/tmp", "ruraq-trace-*")
	if err != nil {
		probeDir = t.TempDir()
	} else {
		t.Cleanup(func() { _ = os.RemoveAll(probeDir) })
	}
	probePath := filepath.Join(probeDir, "probe.sh")
	if err := os.WriteFile(probePath, []byte("#!/bin/sh\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	rwFD, err := unix.Openat2(unix.AT_FDCWD, probePath, &unix.OpenHow{
		Flags: unix.O_RDWR,
	})
	if err != nil {
		t.Fatalf("Openat2(O_RDWR): %v", err)
	}
	_ = unix.Close(rwFD)

	// 2. Trigger a read-only openat2 call on the created executable.
	fd, err := unix.Openat2(unix.AT_FDCWD, probePath, &unix.OpenHow{
		Flags:   unix.O_RDONLY,
		Resolve: unix.RESOLVE_NO_SYMLINKS,
	})
	if err == nil {
		_ = unix.Close(fd)
	}

	// 3. Trigger a denied openat2 call (O_CREAT|O_DIRECTORY returns -EINVAL).
	_, _ = unix.Openat2(unix.AT_FDCWD, probePath, &unix.OpenHow{
		Flags: unix.O_CREAT | unix.O_DIRECTORY,
		Mode:  0o600,
	})

	var vals []OpenStats
	if err := objs.OpenStats.Lookup(selfPID, &vals); err != nil {
		t.Fatalf("OpenStats.Lookup(%d): %v", selfPID, err)
	}
	st := sumOpenStats(vals)
	if st.Syscalls < 3 || st.Entered < 2 || st.Granted < 2 {
		t.Fatalf("OpenStats for PID %d = %+v, want Syscalls>=3 Entered>=2 Granted>=2", selfPID, st)
	}
	if st.WriteAttempts < 1 || st.RegularFiles < 1 || st.ExecFiles < 1 {
		t.Fatalf("OpenStats for PID %d = %+v, want WriteAttempts>=1 RegularFiles>=1 ExecFiles>=1", selfPID, st)
	}
}

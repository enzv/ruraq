// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
	"github.com/cilium/ebpf/ringbuf"
)

func bpfLSMAvailable() bool {
	data, err := os.ReadFile("/sys/kernel/security/lsm")
	if err != nil {
		return false
	}
	for _, entry := range strings.Split(strings.TrimSpace(string(data)), ",") {
		if entry == "bpf" {
			return true
		}
	}
	return false
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"VerifyBinary", "GuardMmap"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	for _, name := range []string{"digestPolicy", "taskTrust", "alerts", ".rodata"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestNative_Enforce(t *testing.T) {
	var elfHdr [64]byte
	copy(elfHdr[:], []byte("\x7fELF\x02\x01\x01\x00"))
	if got := classifyHeader(&elfHdr, 64); got != binaryKindELF {
		t.Fatalf("classifyHeader(ELF) = %d, want %d", got, binaryKindELF)
	}

	var scriptHdr [64]byte
	copy(scriptHdr[:], []byte("#!/bin/sh\necho hi\n"))
	if got := classifyHeader(&scriptHdr, 18); got != binaryKindScript {
		t.Fatalf("classifyHeader(script) = %d, want %d", got, binaryKindScript)
	}

	var otherHdr [64]byte
	copy(otherHdr[:], []byte("DATA"))
	if got := classifyHeader(&otherHdr, 4); got != binaryKindOther {
		t.Fatalf("classifyHeader(other) = %d, want %d", got, binaryKindOther)
	}

	hashBuf := elfHdr
	hashHeader(&hashBuf)
	var gotDigest [32]byte
	copy(gotDigest[:], hashBuf[:32])
	if want := sha256.Sum256(elfHdr[:]); gotDigest != want {
		t.Fatalf("hashHeader(ELF) = %x, want %x", gotDigest, want)
	}

	if got := checkMmapPolicy(4096, policyAllow); got != alertMmapNullPage {
		t.Fatalf("checkMmapPolicy(4096, allow) = %d, want %d", got, alertMmapNullPage)
	}
	if got := checkMmapPolicy(0x100000, policyAllow); got != 0 {
		t.Fatalf("checkMmapPolicy(0x100000, allow) = %d, want 0", got)
	}
	if got := checkMmapPolicy(maxRestrictedMmapAddr+4096, policyRestrict); got != alertMmapRestricted {
		t.Fatalf("checkMmapPolicy(high, restrict) = %d, want %d", got, alertMmapRestricted)
	}
}

func copyExecutable(t *testing.T) string {
	t.Helper()
	srcPath := "/bin/true"
	if _, err := os.Stat(srcPath); err != nil {
		exe, exeErr := os.Executable()
		if exeErr != nil {
			t.Fatalf("locate executable: %v", exeErr)
		}
		srcPath = exe
	}
	src, err := os.Open(srcPath)
	if err != nil {
		t.Fatalf("open %s: %v", srcPath, err)
	}
	defer func() { _ = src.Close() }()

	dstPath := filepath.Join(t.TempDir(), "blocked-target")
	dst, err := os.OpenFile(dstPath, os.O_CREATE|os.O_WRONLY|os.O_TRUNC, 0o755)
	if err != nil {
		t.Fatalf("create %s: %v", dstPath, err)
	}
	if _, err := io.Copy(dst, src); err != nil {
		_ = dst.Close()
		t.Fatalf("copy executable: %v", err)
	}
	if err := dst.Close(); err != nil {
		t.Fatalf("close %s: %v", dstPath, err)
	}
	return dstPath
}

func TestKernel_Enforce(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}
	if !bpfLSMAvailable() {
		t.Skip("kernel lacks CONFIG_LSM=bpf")
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		if errors.Is(err, ebpf.ErrNotSupported) || strings.Contains(err.Error(), "bpf_dynptr_from_file") || strings.Contains(err.Error(), "not supported") {
			t.Skipf("kernel lacks sleepable LSM dynptr_from_file support: %v", err)
		}
		t.Fatalf("LoadBPFObjects(): %v", err)
	}
	defer func() { _ = objs.Close() }()

	targetBin := copyExecutable(t)
	wantDigest, err := headerDigestFromFile(targetBin)
	if err != nil {
		t.Fatalf("headerDigestFromFile(): %v", err)
	}
	if err := objs.DigestPolicy.Put(wantDigest, policyDeny); err != nil {
		t.Fatalf("DigestPolicy.Put(): %v", err)
	}

	rd, err := ringbuf.NewReader(objs.Alerts)
	if err != nil {
		t.Fatalf("ringbuf.NewReader(): %v", err)
	}
	defer func() { _ = rd.Close() }()

	bprmLink, err := link.AttachLSM(link.LSMOptions{Program: objs.VerifyBinary})
	if err != nil {
		t.Fatalf("AttachLSM(VerifyBinary): %v", err)
	}
	defer func() { _ = bprmLink.Close() }()

	mmapLink, err := link.AttachLSM(link.LSMOptions{Program: objs.GuardMmap})
	if err != nil {
		t.Fatalf("AttachLSM(GuardMmap): %v", err)
	}
	defer func() { _ = mmapLink.Close() }()

	err = exec.Command(targetBin).Run()
	if !errors.Is(err, syscall.EPERM) {
		t.Fatalf("exec(%s) = %v, want EPERM", targetBin, err)
	}

	rd.SetDeadline(time.Now().Add(2 * time.Second))
	for {
		rec, err := rd.Read()
		if err != nil {
			t.Fatalf("read AuditAlert from ringbuf: %v", err)
		}
		var ev AuditAlert
		if err := binary.Read(bytes.NewReader(rec.RawSample), binary.LittleEndian, &ev); err != nil {
			t.Fatalf("decode AuditAlert: %v", err)
		}
		if ev.Reason == alertExecDenied && ev.Digest == wantDigest {
			if ev.Kind != binaryKindELF {
				t.Fatalf("AuditAlert.Kind = %d, want %d (ELF)", ev.Kind, binaryKindELF)
			}
			return
		}
	}
}

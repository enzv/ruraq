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
	for _, name := range []string{"digestPolicy", "commPolicy", "taskTrust", "alerts", ".rodata"} {
		if spec.Maps[name] == nil {
			t.Fatalf("spec missing map %q", name)
		}
	}
}

func TestNormalizeComm(t *testing.T) {
	cases := []struct {
		name string
		raw  [16]byte
		want string
	}{
		{
			name: "lowercase_with_suffix",
			raw:  func() (b [16]byte) { copy(b[:], "curl.bin"); return b }(),
			want: "curl",
		},
		{
			name: "mixed_case_with_suffix",
			raw:  func() (b [16]byte) { copy(b[:], "Worker.bin"); return b }(),
			want: "worker",
		},
		{
			name: "uppercase_with_uppercase_suffix",
			raw:  func() (b [16]byte) { copy(b[:], "AGENT.BIN"); return b }(),
			want: "agent",
		},
		{
			name: "mixed_case_with_mixed_suffix",
			raw:  func() (b [16]byte) { copy(b[:], "Helper.BiN"); return b }(),
			want: "helper",
		},
		{
			name: "uppercase_without_suffix",
			raw:  func() (b [16]byte) { copy(b[:], "CURL"); return b }(),
			want: "curl",
		},
		{
			name: "mixed_case_without_suffix",
			raw:  func() (b [16]byte) { copy(b[:], "Blocked-Target"); return b }(),
			want: "blocked-target",
		},
		{
			name: "lowercase_without_suffix",
			raw:  func() (b [16]byte) { copy(b[:], "daemon"); return b }(),
			want: "daemon",
		},
		{
			name: "suffix_in_middle_preserved",
			raw:  func() (b [16]byte) { copy(b[:], "MY.BIN.SH"); return b }(),
			want: "my.bin.sh",
		},
		{
			name: "suffix_only_becomes_empty",
			raw:  func() (b [16]byte) { copy(b[:], ".BIN"); return b }(),
			want: "",
		},
		{
			name: "full_16_bytes_with_suffix",
			raw:  [16]byte{'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I', 'J', 'K', 'L', '.', 'B', 'I', 'N'},
			want: "abcdefghijkl",
		},
		{
			name: "trailing_bytes_after_nul_cleared",
			raw:  [16]byte{'A', 'P', 'P', '.', 'B', 'I', 'N', 0, 'X', 'Y', 'Z'},
			want: "app",
		},
		{
			name: "empty",
			raw:  [16]byte{},
			want: "",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			alertScratch[0].Comm = tc.raw
			normalizeAlertComm()
			got := alertScratch[0].Comm
			var wantBuf [16]byte
			copy(wantBuf[:], tc.want)
			if got != wantBuf {
				t.Fatalf("normalizeAlertComm(%q) = %q (%x), want %q (%x)",
					formatComm(tc.raw), formatComm(got), got, tc.want, wantBuf)
			}
		})
	}

	// Verify normalized comm lookup matches across case and suffix variants.
	key := normalizeCommName("Worker.BIN")
	commPolicy[key] = policyRestrict
	t.Cleanup(func() { delete(commPolicy, key) })

	for _, variant := range []string{"worker", "WORKER", "Worker.bin", "worker.BIN"} {
		var raw [16]byte
		copy(raw[:], variant)
		alertScratch[0].Comm = raw
		normalizeAlertComm()
		if got := lookupCommPolicy(); got != policyRestrict {
			t.Fatalf("lookupCommPolicy(%q) = %d, want %d", variant, got, policyRestrict)
		}
	}

	alertScratch[0].Comm = [16]byte{}
	copy(alertScratch[0].Comm[:], "Other.bin")
	normalizeAlertComm()
	if got := lookupCommPolicy(); got != policyAllow {
		t.Fatalf("lookupCommPolicy(Other.bin) = %d, want %d", got, policyAllow)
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

func TestEnforce(t *testing.T) {
	t.Run("go", func(t *testing.T) {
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
		if got := checkMmapPolicy(maxRestrictedMmapAddr+4096, policyDeny); got != alertMmapRestricted {
			t.Fatalf("checkMmapPolicy(high, deny) = %d, want %d", got, alertMmapRestricted)
		}
	})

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

	proc, err := os.StartProcess(targetBin, []string{targetBin}, &os.ProcAttr{
		Files: []*os.File{os.Stdin, os.Stdout, os.Stderr},
	})
	if err == nil {
		_, _ = proc.Wait()
	}
	if !errors.Is(err, syscall.EPERM) {
		t.Fatalf("StartProcess(%s) = %v, want EPERM", targetBin, err)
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
			comm := formatComm(ev.Comm)
			if comm != strings.ToLower(comm) || strings.HasSuffix(comm, commBinSuffix) {
				t.Fatalf("AuditAlert.Comm = %q, want lowercased without %q suffix", comm, commBinSuffix)
			}
			return
		}
	}
}

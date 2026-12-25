// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/signal"
	"syscall"

	"github.com/cilium/ebpf/link"
	"github.com/cilium/ebpf/ringbuf"
)

func headerDigestFromFile(path string) ([32]byte, error) {
	f, err := os.Open(path)
	if err != nil {
		return [32]byte{}, err
	}
	defer func() { _ = f.Close() }()

	var hdr [64]byte
	_, err = io.ReadFull(f, hdr[:])
	if err != nil && !errors.Is(err, io.EOF) && !errors.Is(err, io.ErrUnexpectedEOF) {
		return [32]byte{}, err
	}
	return sha256.Sum256(hdr[:]), nil
}

func formatComm(comm [16]byte) string {
	if idx := bytes.IndexByte(comm[:], 0); idx >= 0 {
		return string(comm[:idx])
	}
	return string(comm[:])
}

func normalizeCommName(name string) [16]byte {
	var raw [16]byte
	copy(raw[:], name)
	alertScratch[0].Comm = raw
	normalizeAlertComm()
	return alertScratch[0].Comm
}

func run(ctx context.Context, denyPath, denyComm string) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if denyPath != "" {
		digest, err := headerDigestFromFile(denyPath)
		if err != nil {
			return fmt.Errorf("hash %s: %w", denyPath, err)
		}
		if err := objs.DigestPolicy.Put(digest, policyDeny); err != nil {
			return fmt.Errorf("insert denied digest: %w", err)
		}
	}
	if denyComm != "" {
		key := normalizeCommName(denyComm)
		if err := objs.CommPolicy.Put(key, policyDeny); err != nil {
			return fmt.Errorf("insert denied comm: %w", err)
		}
	}

	bprmLink, err := link.AttachLSM(link.LSMOptions{
		Program: objs.VerifyBinary,
	})
	if err != nil {
		return fmt.Errorf("attach lsm.s/bprm_check_security: %w", err)
	}
	defer func() { _ = bprmLink.Close() }()

	mmapLink, err := link.AttachLSM(link.LSMOptions{
		Program: objs.GuardMmap,
	})
	if err != nil {
		return fmt.Errorf("attach lsm/mmap_addr: %w", err)
	}
	defer func() { _ = mmapLink.Close() }()

	rd, err := ringbuf.NewReader(objs.Alerts)
	if err != nil {
		return fmt.Errorf("open alerts ring buffer: %w", err)
	}
	defer func() { _ = rd.Close() }()

	go func() {
		<-ctx.Done()
		_ = rd.Close()
	}()

	for {
		rec, err := rd.Read()
		if err != nil {
			if errors.Is(err, ringbuf.ErrClosed) || ctx.Err() != nil {
				return nil
			}
			return fmt.Errorf("read ring buffer: %w", err)
		}
		var ev AuditAlert
		if err := binary.Read(bytes.NewReader(rec.RawSample), binary.LittleEndian, &ev); err != nil {
			continue
		}
		fmt.Printf("blocked reason=%d pid=%d comm=%q kind=%d addr=%#x digest=%s\n",
			ev.Reason, ev.PID, formatComm(ev.Comm), ev.Kind, ev.Addr, hex.EncodeToString(ev.Digest[:]))
	}
}

func main() {
	denyBin := flag.String("deny-bin", "", "optional executable path whose 64-byte header digest is blocked")
	denyComm := flag.String("deny-comm", "", "optional task comm name (normalized) whose execution is blocked")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *denyBin, *denyComm)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "enforce: %v\n", err)
		os.Exit(1)
	}
}

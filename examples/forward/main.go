// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"flag"
	"fmt"
	"os"
	"os/signal"
	"path/filepath"
	"syscall"

	"golang.org/x/sys/unix"
)

func sumMetric(objs *BPFObjects, idx uint32) (uint64, error) {
	var perCPU []uint64
	if err := objs.Metrics.Lookup(idx, &perCPU); err != nil {
		return 0, err
	}
	var total uint64
	for _, n := range perCPU {
		total += n
	}
	return total, nil
}

func run(ctx context.Context, port int, pinDir string) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if pinDir != "" {
		if err := objs.Seg6Gate.Pin(filepath.Join(pinDir, "seg6_gate")); err != nil {
			return fmt.Errorf("pin Seg6Gate: %w", err)
		}
		if err := objs.TunnelIn.Pin(filepath.Join(pinDir, "tunnel_in")); err != nil {
			return fmt.Errorf("pin TunnelIn: %w", err)
		}
	}

	fd, err := unix.Socket(unix.AF_INET, unix.SOCK_DGRAM, 0)
	if err != nil {
		return fmt.Errorf("open UDP socket: %w", err)
	}
	defer func() { _ = unix.Close(fd) }()

	if err := unix.SetsockoptInt(fd, unix.SOL_SOCKET, unix.SO_REUSEPORT, 1); err != nil {
		return fmt.Errorf("enable SO_REUSEPORT: %w", err)
	}
	if err := unix.Bind(fd, &unix.SockaddrInet4{Port: port}); err != nil {
		return fmt.Errorf("bind UDP :%d: %w", port, err)
	}
	if err := unix.SetsockoptInt(fd, unix.SOL_SOCKET, unix.SO_ATTACH_REUSEPORT_EBPF, objs.SelectSocket.FD()); err != nil {
		return fmt.Errorf("attach sk_reuseport: %w", err)
	}

	<-ctx.Done()

	seg6OK, _ := sumMetric(&objs, countSeg6OK)
	tunnelOK, _ := sumMetric(&objs, countTunnelOK)
	reuseOK, _ := sumMetric(&objs, countReuseOK)
	fmt.Printf("seg6_ok=%d tunnel_ok=%d reuse_ok=%d\n", seg6OK, tunnelOK, reuseOK)
	return nil
}

func main() {
	port := flag.Int("port", 9999, "UDP port for SO_REUSEPORT attachment")
	pinDir := flag.String("pin-dir", "", "optional bpffs directory to pin LWT programs")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *port, *pinDir)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "forward: %v\n", err)
		os.Exit(1)
	}
}

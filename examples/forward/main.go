// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"flag"
	"fmt"
	"net/netip"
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

func parseUSIDBlock(addrStr string) ([4]byte, error) {
	addr, err := netip.ParseAddr(addrStr)
	if err != nil || !addr.Is6() {
		return [4]byte{}, fmt.Errorf("invalid IPv6 uSID prefix %q", addrStr)
	}
	raw := addr.As16()
	return [4]byte{raw[0], raw[1], raw[2], raw[3]}, nil
}

func run(ctx context.Context, port int, pinDir, usidAddr string, minLen, maxLen uint) error {
	block, err := parseUSIDBlock(usidAddr)
	if err != nil {
		return err
	}
	if minLen > maxLen && maxLen != 0 {
		return fmt.Errorf("min-len %d exceeds max-len %d", minLen, maxLen)
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if err := objs.LocalUSID.Put(uint32(0), USIDPrefix{Block: block, Enabled: 1}); err != nil {
		return fmt.Errorf("configure local uSID block: %w", err)
	}
	if err := objs.QuicConfig.Put(uint32(0), QUICConfig{MinLen: uint32(minLen), MaxLen: uint32(maxLen), Enabled: 1}); err != nil {
		return fmt.Errorf("configure QUIC datagram window: %w", err)
	}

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
	usid := flag.String("usid", "fc00::", "IPv6 address carrying the local 32-bit uSID block")
	minLen := flag.Uint("min-len", quicMinDatagram, "minimum accepted UDP+QUIC datagram size in bytes")
	maxLen := flag.Uint("max-len", quicMaxDatagram, "maximum accepted UDP+QUIC datagram size in bytes")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *port, *pinDir, *usid, *minLen, *maxLen)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "forward: %v\n", err)
		os.Exit(1)
	}
}

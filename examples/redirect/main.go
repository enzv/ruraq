// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"log/slog"
	"net"
	"os"
	"os/signal"
	"syscall"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
)

func sumMeshStat(objs *BPFObjects, idx uint32) (uint64, error) {
	var perCPU []uint64
	if err := objs.MeshStats.Lookup(idx, &perCPU); err != nil {
		return 0, err
	}
	var total uint64
	for _, n := range perCPU {
		total += n
	}
	return total, nil
}

func run(ctx context.Context, ifaceName, cgroupPath string, denyPort, meshPort, gatewayIf uint) error {
	iface, err := net.InterfaceByName(ifaceName)
	if err != nil {
		return fmt.Errorf("lookup interface %q: %w", ifaceName, err)
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if denyPort > 0 && denyPort <= 65535 {
		if err := objs.PolicyPorts.Put(uint16(denyPort), uint8(1)); err != nil {
			return fmt.Errorf("configure policy port %d: %w", denyPort, err)
		}
	}
	if meshPort > 0 && meshPort <= 65535 {
		cfg := MeshConfig{
			MeshPort:       uint16(meshPort),
			TargetSlot:     1,
			GatewayIfIndex: uint32(gatewayIf),
		}
		if err := objs.MeshConfig.Put(uint32(0), cfg); err != nil {
			return fmt.Errorf("configure mesh port %d: %w", meshPort, err)
		}
	}

	tcLink, err := link.AttachTCX(link.TCXOptions{
		Interface: iface.Index,
		Program:   objs.FilterIngress,
		Attach:    ebpf.AttachTCXIngress,
	})
	if err != nil {
		return fmt.Errorf("attach TCX ingress to %s: %w", ifaceName, err)
	}
	defer func() { _ = tcLink.Close() }()

	cgLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupSockOps,
		Program: objs.TrackSocket,
	})
	if err != nil {
		return fmt.Errorf("attach SockOps to %s: %w", cgroupPath, err)
	}
	defer func() { _ = cgLink.Close() }()

	if err := link.RawAttachProgram(link.RawAttachProgramOptions{
		Target:  objs.LocalSockets.FD(),
		Program: objs.RedirectMessage,
		Attach:  ebpf.AttachSkMsgVerdict,
	}); err != nil {
		return fmt.Errorf("attach SocketMessage verdict to sockmap: %w", err)
	}
	defer func() {
		_ = link.RawDetachProgram(link.RawDetachProgramOptions{
			Target:  objs.LocalSockets.FD(),
			Program: objs.RedirectMessage,
			Attach:  ebpf.AttachSkMsgVerdict,
		})
	}()

	if objs.Logs != nil {
		if err := objs.Logs.Copy(ctx, slog.Default().Handler()); err != nil && !errors.Is(err, context.Canceled) {
			return fmt.Errorf("read kernel logs: %w", err)
		}
		return nil
	}

	<-ctx.Done()
	return nil
}

func main() {
	iface := flag.String("iface", "lo", "network interface for TCX ingress")
	cgroup := flag.String("cgroup", "/sys/fs/cgroup", "cgroup v2 path for SockOps")
	denyPort := flag.Uint("deny-port", 0, "optional TCP/UDP destination port to drop")
	meshPort := flag.Uint("mesh-port", 15001, "internal service-mesh port to guard")
	gatewayIf := flag.Uint("gateway-ifindex", 0, "optional gateway interface index for TCX redirect")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *iface, *cgroup, *denyPort, *meshPort, *gatewayIf)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "redirect: %v\n", err)
		os.Exit(1)
	}
}

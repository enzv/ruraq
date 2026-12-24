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
	"strings"
	"syscall"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
)

func installGeneration(outer *ebpf.Map, innerSpec *ebpf.MapSpec, genSlot uint32, vip netip.AddrPort, backends []netip.AddrPort) (*ebpf.Map, error) {
	spec := innerSpec.Copy()
	spec.MaxEntries = 64
	inner, err := ebpf.NewMap(spec)
	if err != nil {
		return nil, fmt.Errorf("create inner generation %d map: %w", genSlot, err)
	}
	vipIP := vip.Addr().As4()
	for i, target := range backends {
		key := VIPSlot{
			IPv4: vipIP,
			Port: vip.Port(),
			Slot: uint16(i),
		}
		val := Backend{
			IPv4: target.Addr().As4(),
			Port: target.Port(),
		}
		if err := inner.Put(key, val); err != nil {
			_ = inner.Close()
			return nil, fmt.Errorf("populate generation %d slot %d: %w", genSlot, i, err)
		}
	}
	if err := outer.Put(genSlot, uint32(inner.FD())); err != nil {
		_ = inner.Close()
		return nil, fmt.Errorf("install generation %d map: %w", genSlot, err)
	}
	return inner, nil
}

func parseBackends(csv string) ([]netip.AddrPort, error) {
	parts := strings.Split(csv, ",")
	out := make([]netip.AddrPort, 0, len(parts))
	for _, raw := range parts {
		trimmed := strings.TrimSpace(raw)
		if trimmed == "" {
			continue
		}
		ap, err := netip.ParseAddrPort(trimmed)
		if err != nil || !ap.Addr().Is4() {
			return nil, fmt.Errorf("invalid IPv4 backend %q", trimmed)
		}
		out = append(out, ap)
	}
	if len(out) == 0 {
		return nil, fmt.Errorf("at least one backend is required")
	}
	return out, nil
}

func run(ctx context.Context, cgroupPath, vipStr, backendsCSV string, allowBindPort uint) error {
	vip, err := netip.ParseAddrPort(vipStr)
	if err != nil || !vip.Addr().Is4() {
		return fmt.Errorf("invalid IPv4 VIP %q", vipStr)
	}
	backends, err := parseBackends(backendsCSV)
	if err != nil {
		return err
	}

	spec, err := LoadBPF()
	if err != nil {
		return fmt.Errorf("load BPF spec: %w", err)
	}
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	blue, err := installGeneration(objs.Generations, spec.Maps["generations"].InnerMap, 0, vip, backends)
	if err != nil {
		return err
	}
	defer func() { _ = blue.Close() }()

	vipKey := VIPKey{IPv4: vip.Addr().As4(), Port: vip.Port()}
	if err := objs.ServiceReplicas.Put(vipKey, uint32(len(backends))); err != nil {
		return fmt.Errorf("set replica count: %w", err)
	}
	if err := objs.ActiveGen.Put(uint32(0), uint32(0)); err != nil {
		return fmt.Errorf("set active generation: %w", err)
	}
	if allowBindPort > 0 && allowBindPort < 1024 {
		if err := objs.BindAllowlist.Put(uint16(allowBindPort), uint8(1)); err != nil {
			return fmt.Errorf("allow privileged bind port %d: %w", allowBindPort, err)
		}
	}

	connLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupInet4Connect,
		Program: objs.Connect4,
	})
	if err != nil {
		return fmt.Errorf("attach cgroup/connect4: %w", err)
	}
	defer func() { _ = connLink.Close() }()

	sendLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupUDP4Sendmsg,
		Program: objs.SendMsg4,
	})
	if err != nil {
		return fmt.Errorf("attach cgroup/sendmsg4: %w", err)
	}
	defer func() { _ = sendLink.Close() }()

	bindLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupInet4Bind,
		Program: objs.Bind4,
	})
	if err != nil {
		return fmt.Errorf("attach cgroup/bind4: %w", err)
	}
	defer func() { _ = bindLink.Close() }()

	<-ctx.Done()
	return nil
}

func main() {
	cgroup := flag.String("cgroup", "/sys/fs/cgroup", "cgroup v2 directory path")
	vip := flag.String("vip", "127.0.0.2:8080", "virtual IPv4 service addr:port to rewrite")
	backends := flag.String("backends", "127.0.0.1:9090", "comma-separated IPv4 backend addr:port list")
	allowBind := flag.Uint("allow-bind-port", 443, "privileged port (< 1024) permitted via BypassCap")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *cgroup, *vip, *backends, *allowBind)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "rewrite: %v\n", err)
		os.Exit(1)
	}
}

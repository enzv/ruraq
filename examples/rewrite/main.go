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
	"syscall"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
)

func installRouteTable(outer *ebpf.Map, innerSpec *ebpf.MapSpec, servicePort uint16, target netip.AddrPort) (*ebpf.Map, error) {
	inner, err := ebpf.NewMap(innerSpec)
	if err != nil {
		return nil, fmt.Errorf("create inner route map: %w", err)
	}
	val := Backend{
		IPv4: target.Addr().As4(),
		Port: target.Port(),
	}
	if err := inner.Put(uint32(servicePort), val); err != nil {
		_ = inner.Close()
		return nil, fmt.Errorf("populate inner route map: %w", err)
	}
	if err := outer.Put(uint32(0), uint32(inner.FD())); err != nil {
		_ = inner.Close()
		return nil, fmt.Errorf("install inner route map in outer slot 0: %w", err)
	}
	return inner, nil
}

func run(ctx context.Context, cgroupPath string, servicePort uint16, backendStr string) error {
	target, err := netip.ParseAddrPort(backendStr)
	if err != nil || !target.Addr().Is4() {
		return fmt.Errorf("invalid IPv4 backend %q", backendStr)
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

	inner, err := installRouteTable(objs.Routes, spec.Maps["routes"].InnerMap, servicePort, target)
	if err != nil {
		return err
	}
	defer func() { _ = inner.Close() }()

	connLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupInet4Connect,
		Program: objs.Connect4,
	})
	if err != nil {
		return fmt.Errorf("attach cgroup/connect4: %w", err)
	}
	defer func() { _ = connLink.Close() }()

	sockLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupSockOps,
		Program: objs.TrackEstablished,
	})
	if err != nil {
		return fmt.Errorf("attach sockops: %w", err)
	}
	defer func() { _ = sockLink.Close() }()

	<-ctx.Done()
	return nil
}

func main() {
	cgroup := flag.String("cgroup", "/sys/fs/cgroup", "cgroup v2 directory path")
	port := flag.Uint("port", 8080, "virtual service port to rewrite")
	backend := flag.String("backend", "127.0.0.1:9090", "target IPv4 backend addr:port")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *cgroup, uint16(*port), *backend)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "rewrite: %v\n", err)
		os.Exit(1)
	}
}

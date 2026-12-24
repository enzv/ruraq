// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"flag"
	"fmt"
	"os"
	"os/signal"
	"syscall"
	"time"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
)

func run(ctx context.Context, cgroupPath string, cfg IsolateConfig) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if err := objs.IsolateConfig.Put(uint32(0), cfg); err != nil {
		return fmt.Errorf("configure isolate thresholds: %w", err)
	}

	devLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupDevice,
		Program: objs.GuardDevice,
	})
	if err != nil {
		return fmt.Errorf("attach cgroup/dev: %w", err)
	}
	defer func() { _ = devLink.Close() }()

	sysctlLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupSysctl,
		Program: objs.GuardSysctl,
	})
	if err != nil {
		return fmt.Errorf("attach cgroup/sysctl: %w", err)
	}
	defer func() { _ = sysctlLink.Close() }()

	sockoptLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupSetsockopt,
		Program: objs.GuardSockOpt,
	})
	if err != nil {
		return fmt.Errorf("attach cgroup/setsockopt: %w", err)
	}
	defer func() { _ = sockoptLink.Close() }()

	egressLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupInetEgress,
		Program: objs.ShapeEgress,
	})
	if err != nil {
		return fmt.Errorf("attach cgroup_skb/egress: %w", err)
	}
	defer func() { _ = egressLink.Close() }()

	ingressLink, err := link.AttachCgroup(link.CgroupOptions{
		Path:    cgroupPath,
		Attach:  ebpf.AttachCGroupInetIngress,
		Program: objs.GuardIngress,
	})
	if err != nil {
		return fmt.Errorf("attach cgroup_skb/ingress: %w", err)
	}
	defer func() { _ = ingressLink.Close() }()

	<-ctx.Done()
	return nil
}

func main() {
	cgroup := flag.String("cgroup", "/sys/fs/cgroup", "cgroup v2 directory path")
	maxSndBuf := flag.Uint("max-sndbuf", uint(defaultMaxSndBuf), "maximum allowed SO_SNDBUF in bytes")
	softLimit := flag.Uint64("soft-limit", defaultSoftLimit, "egress ECN soft limit in bytes per window")
	hardLimit := flag.Uint64("hard-limit", defaultHardLimit, "egress drop hard limit in bytes per window")
	window := flag.Duration("window", time.Second, "egress sliding window duration")
	denyIngress := flag.Bool("deny-ingress", false, "deny ingress packets inside the cgroup")
	flag.Parse()

	var denyFlag uint32
	if *denyIngress {
		denyFlag = 1
	}
	cfg := IsolateConfig{
		MaxSndBuf:      uint32(*maxSndBuf),
		DenyIngress:    denyFlag,
		SoftLimitBytes: *softLimit,
		HardLimitBytes: *hardLimit,
		WindowNanos:    uint64(window.Nanoseconds()),
	}

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *cgroup, cfg)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "isolate: %v\n", err)
		os.Exit(1)
	}
}

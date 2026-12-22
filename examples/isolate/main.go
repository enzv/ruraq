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

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
)

func run(ctx context.Context, cgroupPath string, denySockOpt, denyIngress bool) error {
	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if denySockOpt {
		if err := objs.PolicyFlags.Put(policyDenySockOpt, uint8(1)); err != nil {
			return fmt.Errorf("enable sockopt policy: %w", err)
		}
	}
	if denyIngress {
		if err := objs.PolicyFlags.Put(policyDenyIngress, uint8(1)); err != nil {
			return fmt.Errorf("enable ingress policy: %w", err)
		}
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
	denySockOpt := flag.Bool("deny-sockopt", false, "deny setsockopt calls inside the cgroup")
	denyIngress := flag.Bool("deny-ingress", false, "deny ingress packets inside the cgroup")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *cgroup, *denySockOpt, *denyIngress)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "isolate: %v\n", err)
		os.Exit(1)
	}
}

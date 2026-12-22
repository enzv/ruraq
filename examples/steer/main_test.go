// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"errors"
	"os"
	"strings"
	"syscall"
	"testing"

	"github.com/cilium/ebpf"
	"github.com/cilium/ebpf/link"
)

func kernelSupportsNetfilter() bool {
	rel := os.Getenv("RURAQ_KERNEL_RELEASE")
	return !strings.HasPrefix(rel, "5.15") && !strings.HasPrefix(rel, "6.1") && !strings.HasPrefix(rel, "6.6")
}

func TestLoadSpec(t *testing.T) {
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	for _, name := range []string{"FilterNetfilter", "LookupSocket"} {
		if spec.Programs[name] == nil {
			t.Fatalf("spec missing program %q", name)
		}
	}
	if spec.Maps["portTable"] == nil {
		t.Fatal("spec missing map portTable")
	}
}

func TestKernel_Steer(t *testing.T) {
	if os.Geteuid() != 0 {
		t.Skip("requires root")
	}

	nsFile, err := os.Open("/proc/self/ns/net")
	if err != nil {
		t.Fatalf("open /proc/self/ns/net: %v", err)
	}
	defer func() { _ = nsFile.Close() }()

	if kernelSupportsNetfilter() {
		var objs BPFObjects
		if err := LoadBPFObjects(&objs, nil); err != nil {
			t.Fatalf("LoadBPFObjects(): %v", err)
		}
		defer func() { _ = objs.Close() }()

		if err := objs.PortTable.Put(uint16(9000), portStatsValue{Blocked: 1}); err != nil {
			t.Fatalf("PortTable.Put(9000): %v", err)
		}

		skLink, err := link.AttachNetNs(int(nsFile.Fd()), objs.LookupSocket)
		if err != nil {
			t.Fatalf("AttachNetNs(LookupSocket): %v", err)
		}
		defer func() { _ = skLink.Close() }()

		nfLink, err := link.AttachNetfilter(link.NetfilterOptions{
			Program:        objs.FilterNetfilter,
			ProtocolFamily: link.NetfilterProtoIPv4,
			Hook:           link.NetfilterInetLocalIn,
			Priority:       10,
		})
		if err != nil {
			if errors.Is(err, syscall.EOPNOTSUPP) || errors.Is(err, ebpf.ErrNotSupported) {
				return
			}
			t.Fatalf("AttachNetfilter(FilterNetfilter): %v", err)
		}
		defer func() { _ = nfLink.Close() }()
		return
	}

	// Kernels < 6.4 lack BPF_PROG_TYPE_NETFILTER; still verify LookupSocket + bpf_spin_lock.
	spec, err := LoadBPF()
	if err != nil {
		t.Fatalf("LoadBPF(): %v", err)
	}
	delete(spec.Programs, "FilterNetfilter")
	coll, err := ebpf.NewCollection(spec)
	if err != nil {
		t.Fatalf("ebpf.NewCollection(LookupSocket): %v", err)
	}
	defer coll.Close()

	if err := coll.Maps["portTable"].Put(uint16(9000), portStatsValue{Blocked: 1}); err != nil {
		t.Fatalf("portTable.Put(9000): %v", err)
	}
	skLink, err := link.AttachNetNs(int(nsFile.Fd()), coll.Programs["LookupSocket"])
	if err != nil {
		t.Fatalf("AttachNetNs(LookupSocket): %v", err)
	}
	defer func() { _ = skLink.Close() }()
}

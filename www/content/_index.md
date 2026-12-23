---
title: "ruraq"
description: "Compile plain Go directly to the eBPF ISA (RFC 9669). There is no C, no clang, no LLVM, and no second type system."
---

```go {group="hero" file="xdp.go"}
package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"ruraq.dev"
)

type DropEvent struct {
	Protocol uint16
}

var (
	seen                  = make(map[uint16]uint64, 64)
	drops chan<- DropEvent = make(chan DropEvent, 64)
)

func classify(pkt []byte) (protocol uint16, allow bool) {
	if len(pkt) < 14 {
		return 0, false
	}
	protocol = binary.BigEndian.Uint16(pkt[12:14])
	return protocol, protocol == 0x0800
}

func DropNonIPv4(p *ruraq.XDP) ruraq.XDPAction {
	protocol, allow := classify(p.Bytes())
	seen[protocol]++
	if allow {
		return ruraq.XDPPass
	}
	select {
	case drops <- DropEvent{Protocol: protocol}:
	default:
	}
	return ruraq.XDPDrop
}
```

```go {group="hero" file="xdp_test.go"}
package main

import "testing"

func TestClassify(t *testing.T) {
	pkt := make([]byte, 14)
	pkt[12], pkt[13] = 0x08, 0x00
	if proto, allow := classify(pkt); proto != 0x0800 || !allow {
		t.Fatalf("classify(IPv4) = (%#x, %v), want (0x0800, true)", proto, allow)
	}

	pkt[12], pkt[13] = 0x86, 0xdd
	if proto, allow := classify(pkt); proto != 0x86dd || allow {
		t.Fatalf("classify(IPv6) = (%#x, %v), want (0x86dd, false)", proto, allow)
	}
}
```

```go {group="hero" file="main.go"}
package main

import (
	"log"
	"net"

	"github.com/cilium/ebpf/link"
)

func main() {
	iface, err := net.InterfaceByName("eth0")
	if err != nil {
		log.Fatal(err)
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		log.Fatal(err)
	}
	defer objs.Close()

	attached, err := link.AttachXDP(link.XDPOptions{
		Program:   objs.DropNonIPv4,
		Interface: iface.Index,
	})
	if err != nil {
		log.Fatal(err)
	}
	defer attached.Close()
}
```

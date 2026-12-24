// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"context"
	"flag"
	"fmt"
	"hash/fnv"
	"net"
	"net/netip"
	"os"
	"os/signal"
	"strings"
	"syscall"

	"github.com/cilium/ebpf/link"
)

type lpmKey struct {
	PrefixLen uint32
	Addr      [16]byte
}

func makeLPMKey(prefix netip.Prefix) (lpmKey, error) {
	if !prefix.IsValid() {
		return lpmKey{}, fmt.Errorf("invalid CIDR prefix %q", prefix)
	}
	bits := prefix.Bits()
	if prefix.Addr().Is4() {
		bits += 96
	}
	return lpmKey{
		PrefixLen: uint32(bits),
		Addr:      prefix.Addr().As16(),
	}, nil
}

func maglevHash(seed string, name string) uint64 {
	h := fnv.New64a()
	_, _ = h.Write([]byte(seed))
	_, _ = h.Write([]byte{0})
	_, _ = h.Write([]byte(name))
	return h.Sum64()
}

// buildMaglevTable computes the Maglev consistent-hashing lookup table of
// prime length tableSize over the provided backend identifiers.
func buildMaglevTable(names []string, tableSize int) []uint16 {
	n := len(names)
	table := make([]uint16, tableSize)
	if n == 0 || tableSize <= 0 {
		return table
	}
	offset := make([]int, n)
	skip := make([]int, n)
	next := make([]int, n)
	for i, name := range names {
		offset[i] = int(maglevHash("offset", name) % uint64(tableSize))
		skip[i] = int(maglevHash("skip", name)%uint64(tableSize-1)) + 1
	}

	const empty = -1
	assigned := make([]int, tableSize)
	for i := range assigned {
		assigned[i] = empty
	}

	filled := 0
	for filled < tableSize {
		for i := range n {
			c := (offset[i] + next[i]*skip[i]) % tableSize
			for assigned[c] != empty {
				next[i]++
				c = (offset[i] + next[i]*skip[i]) % tableSize
			}
			assigned[c] = i
			next[i]++
			filled++
			if filled == tableSize {
				break
			}
		}
	}
	for i, idx := range assigned {
		table[i] = uint16(idx)
	}
	return table
}

func parseIPv4(raw string) ([4]byte, error) {
	addr, err := netip.ParseAddr(strings.TrimSpace(raw))
	if err != nil || !addr.Is4() {
		return [4]byte{}, fmt.Errorf("invalid IPv4 address %q", raw)
	}
	return addr.As4(), nil
}

func run(ctx context.Context, ifaceName, vipStr, encapSrcStr, backendsCSV, blockCIDR, redirectIface string) error {
	iface, err := net.InterfaceByName(ifaceName)
	if err != nil {
		return fmt.Errorf("lookup interface %q: %w", ifaceName, err)
	}
	vip, err := parseIPv4(vipStr)
	if err != nil {
		return err
	}
	encapSrc, err := parseIPv4(encapSrcStr)
	if err != nil {
		return err
	}

	var objs BPFObjects
	if err := LoadBPFObjects(&objs, nil); err != nil {
		return fmt.Errorf("load BPF objects: %w", err)
	}
	defer func() { _ = objs.Close() }()

	if err := objs.VipConfig.Put(uint32(0), VIPConfig{VIP: vip, EncapSrc: encapSrc}); err != nil {
		return fmt.Errorf("set VIP config: %w", err)
	}

	var names []string
	for raw := range strings.SplitSeq(backendsCSV, ",") {
		raw = strings.TrimSpace(raw)
		if raw == "" {
			continue
		}
		if len(names) >= maxBackends {
			return fmt.Errorf("too many backends (max %d)", maxBackends)
		}
		realIP, err := parseIPv4(raw)
		if err != nil {
			return err
		}
		idx := uint32(len(names))
		if err := objs.Backends.Put(idx, Backend{RealIP: realIP, PortSlot: 0}); err != nil {
			return fmt.Errorf("insert backend %d: %w", idx, err)
		}
		names = append(names, raw)
	}
	if len(names) == 0 {
		return fmt.Errorf("at least one backend IP is required")
	}

	table := buildMaglevTable(names, maglevTableSize)
	for slot, backendIdx := range table {
		if err := objs.MaglevRing.Put(uint32(slot), backendIdx); err != nil {
			return fmt.Errorf("populate maglev slot %d: %w", slot, err)
		}
	}

	if blockCIDR != "" {
		prefix, err := netip.ParsePrefix(blockCIDR)
		if err != nil {
			return fmt.Errorf("parse block CIDR %q: %w", blockCIDR, err)
		}
		key, err := makeLPMKey(prefix)
		if err != nil {
			return err
		}
		if err := objs.AclPrefixes.Put(key, uint8(1)); err != nil {
			return fmt.Errorf("insert ACL prefix: %w", err)
		}
	}

	if redirectIface != "" {
		outIface, err := net.InterfaceByName(redirectIface)
		if err != nil {
			return fmt.Errorf("lookup redirect interface %q: %w", redirectIface, err)
		}
		if err := objs.TxPorts.Put(uint32(0), uint32(outIface.Index)); err != nil {
			return fmt.Errorf("configure DevMap port 0: %w", err)
		}
	}

	l, err := link.AttachXDP(link.XDPOptions{
		Program:   objs.Balance,
		Interface: iface.Index,
	})
	if err != nil {
		return fmt.Errorf("attach XDP to %s: %w", ifaceName, err)
	}
	defer func() { _ = l.Close() }()

	<-ctx.Done()
	return nil
}

func main() {
	iface := flag.String("iface", "lo", "network interface to attach XDP program")
	vip := flag.String("vip", "10.0.0.1", "virtual IPv4 address to balance")
	encapSrc := flag.String("encap-src", "10.0.0.254", "outer source IPv4 address for IPIP DSR")
	backendsCSV := flag.String("backends", "10.10.0.1,10.10.0.2,10.10.0.3", "comma-separated real backend IPv4 addresses")
	block := flag.String("block", "192.0.2.0/24", "IPv4 CIDR prefix to drop via LPM ACL")
	redirect := flag.String("redirect-iface", "", "optional egress interface for DevMap redirect (falls back to XDP_TX)")
	flag.Parse()

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	err := run(ctx, *iface, *vip, *encapSrc, *backendsCSV, *block, *redirect)
	stop()
	if err != nil {
		fmt.Fprintf(os.Stderr, "balance: %v\n", err)
		os.Exit(1)
	}
}

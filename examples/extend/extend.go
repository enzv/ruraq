// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build .
//go:generate go tool ruraq build -kernel-btf extend.bpf.o ./plugin

import (
	"encoding/binary"
	"os"
	"syscall"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

const (
	protoOther   uint32 = 0
	protoIPv4TCP uint32 = 1
	protoIPv4UDP uint32 = 2
	protoIPv6    uint32 = 3

	tcpFlagFIN uint32 = 0x01
	tcpFlagSYN uint32 = 0x02

	actionPass int32 = 0
	actionDrop int32 = 1
)

// ChaosRule configures targeted fmod_ret socket creation fault injection.
type ChaosRule struct {
	TargetPID uint32
	SockType  int32
	Errno     int32
	Enabled   uint32
}

var (
	stages [2]func(*ruraq.XDP) ruraq.Verdict
	//ruraq:map percpu
	protoCounts [4]uint64
	chaosConfig [1]ChaosRule
)

//ruraq:export evaluate_payload
func EvaluatePayload(protoAndFlags, _, _ uint32) int32 {
	proto := protoAndFlags & 0xff
	flags := (protoAndFlags >> 8) & 0xff
	if proto == unix.IPPROTO_TCP {
		if flags&(tcpFlagSYN|tcpFlagFIN) == (tcpFlagSYN | tcpFlagFIN) {
			return actionDrop
		}
		if flags == 0 {
			return actionDrop
		}
	}
	return actionPass
}

// IngressEntry validates Ethernet and IP headers, updates per-CPU protocol
// counters, and tail-calls stages[0] (InspectL4L7).
func IngressEntry(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 14 {
		protoCounts[protoOther]++
		return ruraq.Pass
	}
	etherType := binary.BigEndian.Uint16(pkt[12:14])
	switch etherType {
	case 0x0800:
		if len(pkt) < 34 {
			protoCounts[protoOther]++
			return ruraq.Pass
		}
		switch pkt[23] {
		case unix.IPPROTO_TCP:
			protoCounts[protoIPv4TCP]++
		case unix.IPPROTO_UDP:
			protoCounts[protoIPv4UDP]++
		default:
			protoCounts[protoOther]++
			return ruraq.Pass
		}
	case 0x86dd:
		if len(pkt) < 54 {
			protoCounts[protoOther]++
			return ruraq.Pass
		}
		protoCounts[protoIPv6]++
	default:
		protoCounts[protoOther]++
		return ruraq.Pass
	}

	if next := stages[0]; next != nil {
		next(x)
	}
	return ruraq.Pass
}

func extractL4L7(pkt []byte) (protoAndFlags, dstPort, sig uint32, ok bool) {
	if len(pkt) < 14 {
		return 0, 0, 0, false
	}
	switch binary.BigEndian.Uint16(pkt[12:14]) {
	case 0x0800:
		if len(pkt) < 34 || (pkt[14]&0x0f) != 5 {
			return 0, 0, 0, false
		}
		proto := uint32(pkt[23])
		if proto == unix.IPPROTO_TCP {
			if len(pkt) < 54 {
				return 0, 0, 0, false
			}
			dstPort = uint32(binary.BigEndian.Uint16(pkt[36:38]))
			flags := uint32(pkt[47])
			if len(pkt) >= 58 {
				sig = binary.BigEndian.Uint32(pkt[54:58])
			}
			return proto | (flags << 8), dstPort, sig, true
		}
		if proto == unix.IPPROTO_UDP {
			if len(pkt) < 42 {
				return 0, 0, 0, false
			}
			dstPort = uint32(binary.BigEndian.Uint16(pkt[36:38]))
			if len(pkt) >= 46 {
				sig = binary.BigEndian.Uint32(pkt[42:46])
			}
			return proto, dstPort, sig, true
		}
	case 0x86dd:
		if len(pkt) < 54 {
			return 0, 0, 0, false
		}
		proto := uint32(pkt[20])
		if proto == unix.IPPROTO_TCP {
			if len(pkt) < 74 {
				return 0, 0, 0, false
			}
			dstPort = uint32(binary.BigEndian.Uint16(pkt[56:58]))
			flags := uint32(pkt[67])
			if len(pkt) >= 78 {
				sig = binary.BigEndian.Uint32(pkt[74:78])
			}
			return proto | (flags << 8), dstPort, sig, true
		}
		if proto == unix.IPPROTO_UDP {
			if len(pkt) < 62 {
				return 0, 0, 0, false
			}
			dstPort = uint32(binary.BigEndian.Uint16(pkt[56:58]))
			if len(pkt) >= 66 {
				sig = binary.BigEndian.Uint32(pkt[62:66])
			}
			return proto, dstPort, sig, true
		}
	}
	return 0, 0, 0, false
}

// InspectL4L7 extracts transport flags, destination port, and a 4-byte L7
// payload signature, then delegates the verdict to the replaceable
// EvaluatePayload subfunction.
func InspectL4L7(x *ruraq.XDP) ruraq.Verdict {
	protoAndFlags, dstPort, sig, ok := extractL4L7(x.Bytes())
	if !ok {
		return ruraq.Pass
	}
	if EvaluatePayload(protoAndFlags, dstPort, sig) == actionDrop {
		return ruraq.Drop
	}
	return ruraq.Pass
}

//ruraq:section fmod_ret/security_socket_create
func OverrideSocketCreate(_ int32, sockType int32, _ int32, kern int32) error {
	if kern != 0 {
		return nil
	}
	rule := chaosConfig[0]
	if rule.Enabled == 0 {
		return nil
	}
	if rule.TargetPID != 0 && rule.TargetPID != uint32(os.Getpid()) {
		return nil
	}
	if rule.SockType != 0 && rule.SockType != sockType {
		return nil
	}
	if rule.Errno > 0 {
		return syscall.Errno(rule.Errno)
	}
	return syscall.EPERM
}

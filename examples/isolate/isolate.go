// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"sync/atomic"
	"time"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

const (
	defaultMaxSndBuf    uint32 = 262144
	defaultSoftLimit    uint64 = 1024 * 1024
	defaultHardLimit    uint64 = 2 * 1024 * 1024
	defaultWindowNanos  uint64 = uint64(time.Second)
	counterDeviceAllow  uint32 = 0
	counterDeviceDeny   uint32 = 1
	counterSysctlDeny   uint32 = 2
	counterSockOptDeny  uint32 = 3
	counterSockOptClamp uint32 = 4
	counterEgressPass   uint32 = 5
	counterEgressCN     uint32 = 6
	counterEgressDrop   uint32 = 7
	counterIngressDeny  uint32 = 8
)

// IsolateConfig holds runtime hardening thresholds loaded by user space.
type IsolateConfig struct {
	SoftLimitBytes uint64
	HardLimitBytes uint64
	WindowNanos    uint64
	MaxSndBuf      uint32
	DenyIngress    uint32
}

var (
	isolateConfig [1]IsolateConfig
	windowStart   = make(map[uint32]time.Time, 1)
	windowBytes   atomic.Uint64
	//ruraq:map percpu
	hookCounters [9]uint64
)

func isDeviceAllowed(minor uint32) bool {
	switch minor {
	case 1, 2, 4, 11, 229:
		// /dev/mem, /dev/kmem, /dev/port, /dev/kmsg, /dev/fuse
		return false
	default:
		// Safe pseudo-devices (/dev/null, /dev/zero, /dev/full, /dev/random, /dev/urandom) pass.
		return true
	}
}

func isSockOptDenied(level, option int32) bool {
	if level == unix.SOL_SOCKET && (option == unix.SO_MARK || option == unix.SO_BINDTODEVICE) {
		return true
	}
	if level == unix.IPPROTO_IP && option == unix.IP_HDRINCL {
		return true
	}
	return false
}

func clampSndBufValue(requested, limit uint32) (uint32, bool) {
	if limit == 0 {
		limit = defaultMaxSndBuf
	}
	if requested > limit {
		return limit, true
	}
	return requested, false
}

func hasECNHeader(verIHL, dscpECN byte) bool {
	switch verIHL >> 4 {
	case 4:
		return (dscpECN & 0x03) != 0
	case 6:
		return ((dscpECN >> 4) & 0x03) != 0
	default:
		return false
	}
}

// GuardDevice rejects dangerous character device minors and permits safe
// pseudo-devices inside the attached cgroup v2 hierarchy.
func GuardDevice(dev *ruraq.CgroupDevice) bool {
	if !isDeviceAllowed(dev.Minor()) {
		hookCounters[counterDeviceDeny]++
		return false
	}
	hookCounters[counterDeviceAllow]++
	return true
}

// GuardSysctl rejects partial lseek-based sysctl writes at non-zero offsets.
func GuardSysctl(sc *ruraq.Sysctl) bool {
	if sc.Position() != 0 {
		hookCounters[counterSysctlDeny]++
		return false
	}
	return true
}

//ruraq:section cgroup/setsockopt
func GuardSockOpt(opt *ruraq.SockOpt) bool {
	level := opt.Level()
	option := opt.Option()
	if isSockOptDenied(level, option) {
		hookCounters[counterSockOptDeny]++
		return false
	}
	if level == unix.SOL_SOCKET && option == unix.SO_SNDBUF {
		raw := opt.Bytes()
		if len(raw) >= 4 {
			requested := binary.LittleEndian.Uint32(raw[:4])
			clamped, changed := clampSndBufValue(requested, isolateConfig[0].MaxSndBuf)
			if changed {
				var buf [4]byte
				binary.LittleEndian.PutUint32(buf[:], clamped)
				if err := opt.SetBytes(buf[:]); err != nil {
					hookCounters[counterSockOptDeny]++
					return false
				}
				hookCounters[counterSockOptClamp]++
			}
		}
	}
	return true
}

//ruraq:section cgroup_skb/egress
func ShapeEgress(skb *ruraq.CgroupSKB) ruraq.Verdict {
	pkt := skb.Bytes()
	cfg := isolateConfig[0]

	softLimit := cfg.SoftLimitBytes
	if softLimit == 0 {
		softLimit = defaultSoftLimit
	}
	hardLimit := cfg.HardLimitBytes
	if hardLimit == 0 {
		hardLimit = defaultHardLimit
	}
	windowNs := cfg.WindowNanos
	if windowNs == 0 {
		windowNs = defaultWindowNanos
	}

	now := time.Now()
	start, ok := windowStart[0]
	if !ok || now.Sub(start) >= time.Duration(windowNs) {
		windowStart[0] = now
		windowBytes.Store(0)
	}

	total := windowBytes.Add(uint64(len(pkt)))
	if total > hardLimit {
		hookCounters[counterEgressDrop]++
		return ruraq.Drop
	}
	if total > softLimit && len(pkt) >= 20 && hasECNHeader(pkt[0], pkt[1]) {
		skb.ReportCongestion()
		hookCounters[counterEgressCN]++
		return ruraq.Pass
	}
	hookCounters[counterEgressPass]++
	return ruraq.Pass
}

//ruraq:section cgroup_skb/ingress
func GuardIngress(_ *ruraq.CgroupSKB) ruraq.Verdict {
	if isolateConfig[0].DenyIngress != 0 {
		hookCounters[counterIngressDeny]++
		return ruraq.Drop
	}
	return ruraq.Pass
}

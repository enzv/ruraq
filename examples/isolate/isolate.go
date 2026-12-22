// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"ruraq.dev"
)

const (
	policyDenyDevices uint32 = 0
	policyDenySysctl  uint32 = 1
	policyDenySockOpt uint32 = 2
	policyDenyIngress uint32 = 3
)

var (
	policyFlags = make(ruraq.HashMap[uint32, uint8], 16)
	denyCounts  = make(ruraq.PerCPUArray[uint64], 4)
)

func isDenied(key uint32) bool {
	if v := policyFlags.Lookup(key); v != nil && *v != 0 {
		if c := denyCounts.Lookup(key); c != nil {
			denyCounts.Update(key, *c+1)
		}
		return true
	}
	return false
}

// GuardDevice enforces device access policy on the attached cgroup.
func GuardDevice(c *ruraq.CgroupDevice) bool {
	_ = c.Minor()
	return !isDenied(policyDenyDevices)
}

// GuardSysctl enforces sysctl access policy on the attached cgroup.
func GuardSysctl(s *ruraq.Sysctl) bool {
	_ = s.Position()
	return !isDenied(policyDenySysctl)
}

//ruraq:section cgroup/setsockopt
func GuardSockOpt(s *ruraq.SockOpt) bool {
	_ = s.Level()
	_ = s.Option()
	return !isDenied(policyDenySockOpt)
}

// GuardIngress enforces ingress packet policy on the attached cgroup.
func GuardIngress(p *ruraq.CgroupSKB) bool {
	_ = p.Bytes()
	return !isDenied(policyDenyIngress)
}

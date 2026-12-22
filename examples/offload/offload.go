// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

//go:generate go tool ruraq build

import (
	"encoding/binary"
	"log/slog"
	"sync/atomic"
	"time"

	"ruraq.dev"
)

const (
	ethHeaderLen  = 14
	ipv4HeaderMin = 20
	udpHeaderLen  = 8
	etherTypeIPv4 = 0x0800
	ipProtoUDP    = 17
	watchPort     = 9000
	coolingWindow = 25 * time.Millisecond
)

// Alert carries summary fields for one matching UDP packet.
type Alert struct {
	SrcIP  uint32
	Length uint32
}

// Summary records consolidated workqueue drain counters.
type Summary struct {
	Drained   uint64
	LastSrcIP uint32
	LastLen   uint32
}

var (
	alerts   = make(ruraq.Channel[Alert], 16)
	stats    = make(ruraq.Array[Summary], 1)
	enqueued atomic.Uint64
	dropped  atomic.Uint64
	drained  atomic.Uint64
	cooling  atomic.Bool
	resets   atomic.Uint64
)

func resetWindow() {
	cooling.Store(false)
	resets.Add(1)
}

func drainAlerts() {
	for range 4 {
		select {
		case item := <-alerts:
			total := drained.Add(1)
			stats.Update(0, Summary{
				Drained:   total,
				LastSrcIP: item.SrcIP,
				LastLen:   item.Length,
			})
		default:
			return
		}
	}
}

// Inspect buffers matching UDP packets on watchPort and offloads draining to a
// kernel workqueue with a cooling timer window.
func Inspect(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < ethHeaderLen+ipv4HeaderMin+udpHeaderLen {
		return ruraq.XDPPass
	}
	if binary.BigEndian.Uint16(pkt[12:14]) != etherTypeIPv4 {
		return ruraq.XDPPass
	}
	if pkt[ethHeaderLen+9] != ipProtoUDP {
		return ruraq.XDPPass
	}
	if pkt[ethHeaderLen]&0x0f != 5 {
		return ruraq.XDPPass
	}
	dstPort := binary.BigEndian.Uint16(pkt[36:38])
	if dstPort != watchPort {
		return ruraq.XDPPass
	}

	item := Alert{
		SrcIP:  binary.BigEndian.Uint32(pkt[ethHeaderLen+12 : ethHeaderLen+16]),
		Length: uint32(len(pkt)),
	}
	select {
	case alerts <- item:
		enqueued.Add(1)
		if cooling.CompareAndSwap(false, true) {
			go drainAlerts()
			time.AfterFunc(coolingWindow, resetWindow)
		}
	default:
		dropped.Add(1)
		slog.Warn("alert queue saturated", "src_ip", item.SrcIP, "len", item.Length)
	}
	return ruraq.XDPPass
}

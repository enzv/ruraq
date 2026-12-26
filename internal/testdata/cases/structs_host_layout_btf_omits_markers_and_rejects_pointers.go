// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package main

import (
	"structs"

	"ruraq.dev"
)

type WireEvent struct {
	_   structs.HostLayout
	_   [0]func()
	Src uint32
	Dst uint32
}

type BadWireEvent struct {
	_   structs.HostLayout
	Ptr *uint32
}

var events = make(map[uint32]WireEvent, 8)
var badEvents = make(map[uint32]BadWireEvent, 8)

func GoodHostLayout(x *ruraq.XDP) ruraq.Verdict {
	pkt := x.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}
	events[1] = WireEvent{Src: uint32(pkt[0]), Dst: uint32(pkt[1])}
	return ruraq.Pass
}

func BadHostLayout(_ *ruraq.XDP) ruraq.Verdict {
	var v uint32
	badEvents[1] = BadWireEvent{Ptr: &v}
	return ruraq.Pass
}

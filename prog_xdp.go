// SPDX-License-Identifier: Apache-2.0
// Copyright Authors of Ruraq

package ruraq

import (
	"bytes"
	"io"
	"syscall"
)

// XDP identifies the context parameter of an XDP program. The context
// is opaque; use its packet read methods to access data with bounds checks.
type XDP struct{ xdpPacket }

// XDPAction is the verdict of an XDP program.
type XDPAction uint32

const (
	// XDPAborted reports an XDP program error.
	XDPAborted XDPAction = 0
	// XDPDrop discards the packet.
	XDPDrop XDPAction = 1
	// XDPPass passes the packet to the network stack.
	XDPPass XDPAction = 2
	// XDPTx transmits the packet from the receiving interface.
	XDPTx XDPAction = 3
	// XDPRedirect redirects the packet to a configured target.
	XDPRedirect XDPAction = 4
)

type xdpPacket struct {
	// Data is the host-side packet buffer used by tests and native examples.
	// The compiler replaces Bytes with the packet pointers from the BPF context.
	Data []byte
}

// Bytes returns the linear packet bytes. Reacquire them after either resize operation.
func (p *xdpPacket) Bytes() []byte { return p.Data }

// AdjustHead moves the start by delta bytes and invalidates previous packet views.
func (p *xdpPacket) AdjustHead(delta int32) error {
	if delta < 0 || int64(delta) > int64(len(p.Data)) {
		return syscall.EINVAL
	}
	p.Data = p.Data[delta:]
	return nil
}

// AdjustTail moves the end by delta bytes and invalidates previous packet views.
func (p *xdpPacket) AdjustTail(delta int32) error {
	length := int64(len(p.Data)) + int64(delta)
	if length < 0 || length > int64(cap(p.Data)) {
		return syscall.EINVAL
	}
	p.Data = p.Data[:int(length)]
	return nil
}

type fragmentReader struct{ data []byte }

// ReadAt reads from the packet's linear test buffer.
func (r *fragmentReader) ReadAt(dst []byte, offset int64) (int, error) {
	return bytes.NewReader(r.data).ReadAt(dst, offset)
}

// Packet exposes the full packet, including non-linear fragments. Programs
// using it are compiled with XDP fragment support.
func (p *XDP) Packet() io.ReaderAt { return &fragmentReader{data: p.Data} }

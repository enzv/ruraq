// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"math"

	"ruraq.dev"
)

func Complex64Add(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[12:16])))
	right := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[16:20])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[20:24])))
	result := left + right
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(real(result)))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(imag(result)))
	return ruraq.XDPPass
}

func Complex64Subtract(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[12:16])))
	right := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[16:20])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[20:24])))
	result := left - right
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(real(result)))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(imag(result)))
	return ruraq.XDPPass
}

func Complex64Multiply(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[12:16])))
	right := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[16:20])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[20:24])))
	result := left * right
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(real(result)))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(imag(result)))
	return ruraq.XDPPass
}

func Complex64Divide(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	left := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[8:12])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[12:16])))
	right := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[16:20])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[20:24])))
	result := left / right
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(real(result)))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(imag(result)))
	return ruraq.XDPPass
}

func Complex128Add(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 40 {
		return ruraq.XDPDrop
	}

	left := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24])))
	right := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[32:40])))
	result := left + right
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(real(result)))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(imag(result)))
	return ruraq.XDPPass
}

func Complex128Subtract(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 40 {
		return ruraq.XDPDrop
	}

	left := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24])))
	right := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[32:40])))
	result := left - right
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(real(result)))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(imag(result)))
	return ruraq.XDPPass
}

func Complex128Multiply(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 40 {
		return ruraq.XDPDrop
	}

	left := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24])))
	right := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[32:40])))
	result := left * right
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(real(result)))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(imag(result)))
	return ruraq.XDPPass
}

func Complex128Divide(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 40 {
		return ruraq.XDPDrop
	}

	left := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[8:16])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24])))
	right := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[32:40])))
	result := left / right
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(real(result)))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(imag(result)))
	return ruraq.XDPPass
}

func Complex64To128(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 24 {
		return ruraq.XDPDrop
	}

	value := complex(math.Float32frombits(binary.LittleEndian.Uint32(pkt[16:20])), math.Float32frombits(binary.LittleEndian.Uint32(pkt[20:24])))
	converted := complex128(value)
	binary.LittleEndian.PutUint64(pkt[0:8], math.Float64bits(real(converted)))
	binary.LittleEndian.PutUint64(pkt[8:16], math.Float64bits(imag(converted)))
	return ruraq.XDPPass
}

func Complex128To64(ctx *ruraq.XDP) ruraq.XDPAction {
	pkt := ctx.Bytes()
	if len(pkt) < 32 {
		return ruraq.XDPDrop
	}

	value := complex(math.Float64frombits(binary.LittleEndian.Uint64(pkt[16:24])), math.Float64frombits(binary.LittleEndian.Uint64(pkt[24:32])))
	converted := complex64(value)
	binary.LittleEndian.PutUint32(pkt[0:4], math.Float32bits(real(converted)))
	binary.LittleEndian.PutUint32(pkt[4:8], math.Float32bits(imag(converted)))
	return ruraq.XDPPass
}

// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import "encoding/binary"
import "ruraq.dev"

type RangePair struct {
	X uint8
	Y uint32
}

func StructCopy(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	source := RangePair{X: uint8(binary.LittleEndian.Uint32(pkt[4:8])), Y: binary.LittleEndian.Uint32(pkt[8:12])}
	copy := source
	source.X = uint8(binary.LittleEndian.Uint32(pkt[12:16]))
	packetResult := uint32(copy.X)*10 + copy.Y
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func StructArgument(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	source := RangePair{X: uint8(binary.LittleEndian.Uint32(pkt[4:8])), Y: binary.LittleEndian.Uint32(pkt[8:12])}
	result := adjustRangePair(source, uint8(binary.LittleEndian.Uint32(pkt[12:16])))
	packetResult := result + uint32(source.X)
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func adjustRangePair(value RangePair, replacement uint8) uint32 {
	value.X = replacement
	return uint32(value.X)*10 + value.Y
}

func StructResult(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	value := makeRangePair(uint8(binary.LittleEndian.Uint32(pkt[4:8])), binary.LittleEndian.Uint32(pkt[8:12]))
	packetResult := uint32(value.X)*10 + value.Y
	binary.LittleEndian.PutUint32(pkt[0:4], packetResult)
	return ruraq.Pass
}

func makeRangePair(first uint8, second uint32) RangePair {
	return RangePair{X: first, Y: second}
}

type selectorLeaf struct {
	Value uint32
}

type selectorMiddle struct {
	selectorLeaf
	Version uint32
}

type selectorRoot struct {
	selectorMiddle
	Extra uint32
}

type selectorShadowRoot struct {
	selectorLeaf
	Value uint32
}

func PromotedSelectorNestedValue(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 16 {
		return ruraq.Drop
	}

	var record selectorRoot
	record.selectorMiddle.selectorLeaf.Value = binary.LittleEndian.Uint32(pkt[0:4])
	record.selectorMiddle.Version = binary.LittleEndian.Uint32(pkt[4:8])
	record.Extra = binary.LittleEndian.Uint32(pkt[8:12])
	result := record.Value*10000 + record.Version*100 + record.Extra
	binary.LittleEndian.PutUint32(pkt[12:16], result)
	return ruraq.Pass
}

func PromotedSelectorShallowShadow(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 12 {
		return ruraq.Drop
	}

	var record selectorShadowRoot
	record.selectorLeaf.Value = binary.LittleEndian.Uint32(pkt[0:4])
	record.Value = binary.LittleEndian.Uint32(pkt[4:8])
	result := record.selectorLeaf.Value + record.Value
	binary.LittleEndian.PutUint32(pkt[8:12], result)
	return ruraq.Pass
}

type keyedFieldLeaf struct {
	Value uint32
}

type keyedFieldOuter struct {
	keyedFieldLeaf
}

func PromotedFieldKey(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := keyedFieldOuter{Value: binary.LittleEndian.Uint32(pkt[0:4])}
	binary.LittleEndian.PutUint32(pkt[4:8], value.Value)
	return ruraq.Pass
}

type keyedFieldMiddle struct {
	keyedFieldLeaf
}

type keyedFieldRoot struct {
	keyedFieldMiddle
}

func PromotedFieldKeyNested(ctx *ruraq.XDP) ruraq.Verdict {
	pkt := ctx.Bytes()
	if len(pkt) < 8 {
		return ruraq.Drop
	}

	value := keyedFieldRoot{Value: binary.LittleEndian.Uint32(pkt[0:4])}
	binary.LittleEndian.PutUint32(pkt[4:8], value.Value)
	return ruraq.Pass
}

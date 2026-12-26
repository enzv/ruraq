// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"os"

	"ruraq.dev"
)

var RuntimeChannel = make(chan int32, 1)

func semanticNoop() {}

func CurrentPID() uint32 {
	return 7
}

func SameNameAsIntrinsic(ctx *ruraq.Tracepoint) {
	_ = int32(CurrentPID())
}

func unrelatedGoroutine() {
	go semanticNoop()
}

func ReachableEntryOnly(ctx *ruraq.Tracepoint) {
}

func ConstantDeadGoroutine(ctx *ruraq.Tracepoint) {
	if false {
		for {
			go semanticNoop()
		}
	}
}

func ConstantComparisonDeadGoroutine(ctx *ruraq.Tracepoint) {
	if 2 < 1 {
		go semanticNoop()
	}
}

func ReachableGoroutine(ctx *ruraq.Tracepoint) {
	go semanticNoop()
}

func ReachableChannelSend(ctx *ruraq.Tracepoint) {
	channel := make(chan int32, 1)
	channel <- 1
}

func ReachableChannelReceive(ctx *ruraq.Tracepoint) {
	channel := make(chan int32, 1)
	_ = <-channel
}

func ReachableSelect(ctx *ruraq.Tracepoint) {
	select {
	case <-RuntimeChannel:
	}
}

func ReachablePanic(ctx *ruraq.Tracepoint) {
	panic("unavailable in eBPF")
}

func ReachableRecover(ctx *ruraq.Tracepoint) {
	_ = recover()
}

func ReachablePrint(ctx *ruraq.Tracepoint) {
	print("pid", uint32(os.Getpid()), 1, 2, 3)
}

func ReachablePrintln(ctx *ruraq.Tracepoint) {
	println(true)
}

func ReachableDynamicInterface(ctx *ruraq.Tracepoint) {
	var value any = uint32(1)
	_, ok := value.(string)
	if ok {
		return
	}
}

func ReachableDefer(ctx *ruraq.Tracepoint) {
	defer semanticNoop()
}

func mutualFirst(value uint32) uint32 {
	if value == 0 {
		return 0
	}
	return mutualSecond(value - 1)
}

func mutualSecond(value uint32) uint32 {
	return mutualFirst(value)
}

func ReachableMutualRecursion(ctx *ruraq.Tracepoint) {
	_ = int32(mutualFirst(1))
}

func ContextDereference(ctx *ruraq.Tracepoint) {
	copy := *ctx
	_ = copy
}

func DynamicPrintk(ctx *ruraq.Tracepoint) {
	buf := [2]byte{'a', byte(os.Getpid())}
	print(string(buf[:]))
}

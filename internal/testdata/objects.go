// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"net"
	"net/netip"
	"os"
	"sync/atomic"
	"syscall"

	"ruraq.dev"
)

var TaskPID [1]uint32
var KernelSocketDestination = netip.MustParseAddrPort("127.0.0.1:53")

func KernelSocketLeak(_ *ruraq.Syscall) error {
	socket, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(KernelSocketDestination))
	if err != nil {
		return err
	}
	if socket == nil {
		return nil
	}
	return nil
}

func KernelSocketDoubleClose(_ *ruraq.Syscall) error {
	socket, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(KernelSocketDestination))
	if err != nil {
		return err
	}
	if socket == nil {
		return nil
	}
	_ = socket.Close()
	_ = socket.Close()
	return nil
}

func TaskAcquireRelease(_ *ruraq.Syscall) error {
	task := ruraq.CurrentTask().Acquire()
	if task == nil {
		return syscall.EIO
	}
	_, _ = task.Comm()
	task.Close()
	TaskPID[0] = uint32(os.Getpid())
	return nil
}

func TaskReleaseBorrowed(_ *ruraq.Syscall) error {
	ruraq.CurrentTask().Close()
	return syscall.EIO
}

func TaskAcquireLeak(_ *ruraq.Syscall) error {
	task := ruraq.CurrentTask().Acquire()
	if task == nil {
		return syscall.EIO
	}
	_, _ = task.Comm()
	return nil
}

func TaskDoubleRelease(_ *ruraq.Syscall) error {
	task := ruraq.CurrentTask().Acquire()
	if task == nil {
		return syscall.EIO
	}
	task.Close()
	task.Close()
	return nil
}

func TaskReadReleased(_ *ruraq.Syscall) error {
	task := ruraq.CurrentTask().Acquire()
	if task == nil {
		return syscall.EIO
	}
	task.Close()
	_, _ = task.Comm()
	return nil
}

func TaskReleaseUnchecked(_ *ruraq.Syscall) error {
	task := ruraq.CurrentTask().Acquire()
	task.Close()
	return nil
}

type ArenaRecord struct {
	Value uint32
	Tag   uint16
	_     uint16
}

type TaggedKernelTask struct {
	_      ruraq.KernelType `btf:"task_struct"`
	TGID   int32           `btf:"tgid"`
	Parent int32           `btf:"real_parent.tgid"`
}

type TaggedKernelSocket struct {
	_           ruraq.KernelType `btf:"sock"`
	Destination uint32          `btf:"__sk_common.skc_daddr"`
}

type TaggedKernelUnion struct {
	_    ruraq.KernelType `btf:"task_struct"`
	TGID int32           `btf:"tgid"`
}

func KernelProjectionPointerRead(task *TaggedKernelTask) {
	if task == nil {
		return
	}
	_ = task.Parent
}

func KernelProjectionInlineRead(sock *TaggedKernelSocket) {
	if sock == nil {
		return
	}
	_ = sock.Destination
}

func KernelProjectionUnionRead(task *TaggedKernelUnion) {
	if task == nil {
		return
	}
	_ = task.TGID
}

func kernelProjectionValue(task TaggedKernelTask) int32 {
	return task.TGID
}

func KernelProjectionByValueEntry(_ *ruraq.Tracepoint) {
	_ = kernelProjectionValue(TaggedKernelTask{})
}

func KernelProjectionFieldExists(_ *ruraq.Syscall) error {
	if ruraq.FieldExists[TaggedKernelTask]("real_parent.tgid") {
		return syscall.EIO
	}
	return nil
}

type ArenaLargeRecord struct {
	Data [1025]uint32
}

var ArenaRecords = ruraq.Arena{MaxPages: 16, MapExtra: 0x1_0000_0000}

var ArenaOther = ruraq.Arena{MaxPages: 8, MapExtra: 0x2_0000_0000}

var ArenaTooMany = ruraq.Arena{MaxPages: 65537, MapExtra: 0x3_0000_0000}

var ArenaBadExtra = ruraq.Arena{MaxPages: 2, MapExtra: 0x1000}

var ArenaCrossExtra = ruraq.Arena{MaxPages: 2, MapExtra: 0xffff0000}

var ArenaEscaped *ArenaRecord

var ArenaRequestedPages uint32

func ArenaAllocateRelease(_ *ruraq.Syscall) error {
	record := ArenaRecords.Alloc[ArenaRecord]()
	if record == nil {
		return syscall.EIO
	}
	record.Value = 0x12345678
	value := record.Value
	ArenaRecords.Free(record)
	if value == 0x12345678 {
		return nil
	}
	return syscall.EIO
}

func ArenaDeferredRelease(_ *ruraq.Syscall) error {
	record := ArenaRecords.Alloc[ArenaRecord]()
	if record == nil {
		return syscall.EIO
	}
	defer ArenaRecords.Free(record)
	record.Value = 0x12345678
	if record.Value == 0x12345678 {
		return nil
	}
	return syscall.EIO
}

func ArenaAllocPagesLarge(_ *ruraq.Syscall) error {
	record := ArenaRecords.AllocPages[ArenaLargeRecord](2)
	if record == nil {
		return syscall.ENOMEM
	}
	defer ArenaRecords.Free(record)
	return nil
}

func ArenaAllocLargeRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.Alloc[ArenaLargeRecord]()
	if record == nil {
		return syscall.ENOMEM
	}
	defer ArenaRecords.Free(record)
	return nil
}

func ArenaDeferredDoubleReleaseRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.Alloc[ArenaRecord]()
	if record == nil {
		return syscall.EIO
	}
	defer ArenaRecords.Free(record)
	defer ArenaRecords.Free(record)
	return nil
}

func ArenaDeferredAndManualReleaseRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.Alloc[ArenaRecord]()
	if record == nil {
		return syscall.EIO
	}
	defer ArenaRecords.Free(record)
	ArenaRecords.Free(record)
	return nil
}

func ArenaLeakRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.AllocPages[ArenaRecord](1)
	if record == nil {
		return syscall.EIO
	}
	return nil
}

func ArenaDoubleFreeRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.AllocPages[ArenaRecord](1)
	if record == nil {
		return syscall.EIO
	}
	ArenaRecords.Free(record)
	ArenaRecords.Free(record)
	return nil
}

func ArenaUseAfterFreeRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.AllocPages[ArenaRecord](1)
	if record == nil {
		return syscall.EIO
	}
	ArenaRecords.Free(record)
	if record.Value == 1 {
		return nil
	}
	return syscall.EIO
}

func ArenaDerivedPointerUseAfterFreeRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.AllocPages[ArenaRecord](1)
	if record == nil {
		return syscall.EIO
	}
	field := &record.Value
	ArenaRecords.Free(record)
	if *field == 1 {
		return nil
	}
	return syscall.EIO
}

func ArenaEscapeRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.AllocPages[ArenaRecord](1)
	if record == nil {
		return syscall.EIO
	}
	ArenaEscaped = record
	ArenaRecords.Free(record)
	return nil
}

func ArenaWrongMapRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.AllocPages[ArenaRecord](1)
	if record == nil {
		return syscall.EIO
	}
	ArenaOther.Free(record)
	return nil
}

func ArenaDynamicPageCountRejected(_ *ruraq.Syscall) error {
	pages := ArenaRequestedPages
	record := ArenaRecords.AllocPages[ArenaRecord](pages)
	if record == nil {
		return syscall.EIO
	}
	ArenaRecords.Free(record)
	return nil
}

func ArenaTooManyPagesRejected(_ *ruraq.Syscall) error {
	record := ArenaTooMany.AllocPages[ArenaRecord](1)
	if record == nil {
		return syscall.EIO
	}
	ArenaTooMany.Free(record)
	return nil
}

func ArenaBadMapExtraRejected(_ *ruraq.Syscall) error {
	record := ArenaBadExtra.AllocPages[ArenaRecord](1)
	if record == nil {
		return syscall.EIO
	}
	ArenaBadExtra.Free(record)
	return nil
}

func ArenaCrossMapExtraRejected(_ *ruraq.Syscall) error {
	record := ArenaCrossExtra.AllocPages[ArenaRecord](1)
	if record == nil {
		return syscall.EIO
	}
	ArenaCrossExtra.Free(record)
	return nil
}

type KptrNode struct {
	Value uint32
}

type KptrRoot struct {
	Next   atomic.Pointer[KptrNode]
	Backup atomic.Pointer[KptrNode]
	Epoch  uint32
}

var KptrRoots [4]KptrRoot

var KptrEscaped *KptrNode
var OpaqueKernelSocket atomic.Pointer[net.UDPConn]

func KptrSet(_ *ruraq.Syscall) error {
	root := &KptrRoots[0]
	root.Next.Store(&KptrNode{Value: 42})
	return nil
}

func KptrClear(_ *ruraq.Syscall) error {
	root := &KptrRoots[0]
	root.Next.Store(nil)
	return nil
}

func KptrSetAndClear(_ *ruraq.Syscall) error {
	root := &KptrRoots[0]
	root.Next.Store(&KptrNode{Value: 42})
	root.Next.Store(nil)
	return nil
}

func KptrLocalSlotRejected(_ *ruraq.Syscall) error {
	var slot atomic.Pointer[KptrNode]
	slot.Store(&KptrNode{Value: 1})
	return nil
}

func KptrSetOpaqueKernelSocketRejected(_ *ruraq.Syscall) error {
	OpaqueKernelSocket.Store(&net.UDPConn{})
	return nil
}

func KptrMapUpdateRejected(_ *ruraq.Syscall) error {
	KptrRoots[0] = KptrRoot{}
	return nil
}

func TaskDeferredClose(_ *ruraq.Syscall) error {
	task := ruraq.CurrentTask().Acquire()
	if task == nil {
		return syscall.EIO
	}
	defer task.Close()
	_, _ = task.Comm()
	return nil
}

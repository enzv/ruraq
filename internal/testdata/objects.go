// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package fixtures

import (
	"encoding/binary"
	"errors"
	"io"
	"net"
	"net/netip"
	"os"
	"sync/atomic"
	"syscall"
	"unsafe"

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
	socket.Close()
	socket.Close()
	return nil
}

func TaskAcquireRelease(_ *ruraq.Syscall) error {
	task := ruraq.TaskFromVPID(1)
	if task == nil {
		return nil
	}
	comm, err := task.Comm()
	if err != nil || len(comm) == 0 {
		return syscall.EIO
	}
	TaskPID[0] = uint32(os.Getpid())
	return nil
}

var autoTaskSlot atomic.Pointer[ruraq.Task]

func TaskInferredKptrStore(_ *ruraq.Syscall, task *ruraq.Task) error {
	autoTaskSlot.Store(task)
	return nil
}

func TaskAutoReleaseEarlyReturn(_ *ruraq.Syscall) error {
	task := ruraq.TaskFromVPID(1)
	if task == nil {
		return nil
	}
	if TaskPID[0] == 1 {
		return nil
	}
	comm, err := task.Comm()
	if err != nil || len(comm) == 0 {
		return syscall.EIO
	}
	return nil
}

func TaskAutoReleaseLoop(_ *ruraq.Syscall) error {
	for i := int32(1); i <= 2; i++ {
		task := ruraq.TaskFromVPID(i)
		if task == nil {
			continue
		}
		if comm, err := task.Comm(); err == nil && comm[0] != 0 {
			TaskPID[0] = uint32(i)
			break
		}
	}
	return nil
}

func TaskAutoReleaseConditionalTransfer(_ *ruraq.Syscall) error {
	task := ruraq.TaskFromVPID(1)
	if task == nil {
		return nil
	}
	if TaskPID[0] == 1 {
		autoTaskSlot.Store(task)
		return nil
	}
	if comm, err := task.Comm(); err == nil && comm[0] != 0 {
		TaskPID[0] = 2
	}
	return nil
}

func TaskUncheckedDeref(_ *ruraq.Syscall) error {
	task := ruraq.TaskFromVPID(1)
	if comm, err := task.Comm(); err == nil && comm[0] == 0 {
		return nil
	}
	return nil
}

func TaskUseAfterTransfer(_ *ruraq.Syscall) error {
	task := ruraq.TaskFromVPID(1)
	if task == nil {
		return nil
	}
	autoTaskSlot.Store(task)
	if comm, err := task.Comm(); err == nil && comm[0] == 0 {
		return nil
	}
	return nil
}

type ArenaRecord struct {
	Value uint32
	Tag   uint16
	_     uint16
}

type TaggedKernelTask struct {
	_      ruraq.KernelType `btf:"task_struct"`
	TGID   int32            `btf:"tgid"`
	Parent int32            `btf:"real_parent.tgid"`
}

type TaggedKernelSocket struct {
	_           ruraq.KernelType `btf:"sock"`
	Destination uint32           `btf:"__sk_common.skc_daddr"`
}

type TaggedKernelUnion struct {
	_    ruraq.KernelType `btf:"task_struct"`
	TGID int32            `btf:"tgid"`
}

func KernelProjectionPointerRead(task *TaggedKernelTask) {
	if task == nil {
		return
	}
	if task.Parent == 0 {
		return
	}
}

func KernelProjectionInlineRead(sock *TaggedKernelSocket) {
	if sock == nil {
		return
	}
	if sock.Destination == 0 {
		return
	}
}

func KernelProjectionUnionRead(task *TaggedKernelUnion) {
	if task == nil {
		return
	}
	if task.TGID == 0 {
		return
	}
}

func kernelProjectionValue(task TaggedKernelTask) int32 {
	return task.TGID
}

func KernelProjectionByValueEntry(_ *ruraq.Tracepoint) {
	if kernelProjectionValue(TaggedKernelTask{}) == 0 {
		return
	}
}

func KernelProjectionFieldExists(_ *ruraq.Syscall) error {
	if ruraq.FieldExists[TaggedKernelTask]("real_parent.tgid") {
		return syscall.EIO
	}
	return nil
}

func KernelProjectionTypeMatches(_ *ruraq.Syscall) error {
	if ruraq.TypeMatches[TaggedKernelTask]() {
		return syscall.EIO
	}
	return nil
}

type ArenaLargeRecord struct {
	Data [1025]uint32
}

var ArenaRecords = ruraq.Arena{MaxPages: 16, MapExtra: 0x1_0000_0000}

var ArenaDefault = ruraq.Arena{MaxPages: 8}

var ArenaSinglePage = ruraq.Arena{MaxPages: 1}

var ArenaOther = ruraq.Arena{MaxPages: 8, MapExtra: 0x2_0000_0000}

var ArenaTooMany = ruraq.Arena{MaxPages: 65537, MapExtra: 0x3_0000_0000}

var ArenaBadExtra = ruraq.Arena{MaxPages: 2, MapExtra: 0x1000}

var ArenaCrossExtra = ruraq.Arena{MaxPages: 2, MapExtra: 0xffff0000}

var ArenaEscaped *ArenaRecord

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

func ArenaAllocLarge(_ *ruraq.Syscall) error {
	record := ArenaRecords.Alloc[ArenaLargeRecord]()
	if record == nil {
		return syscall.ENOMEM
	}
	defer ArenaRecords.Free(record)
	return nil
}

func ArenaDefaultMapExtra(_ *ruraq.Syscall) error {
	record := ArenaDefault.Alloc[ArenaRecord]()
	if record == nil {
		return syscall.ENOMEM
	}
	defer ArenaDefault.Free(record)
	return nil
}

func ArenaAllocLargeRejected(_ *ruraq.Syscall) error {
	record := ArenaSinglePage.Alloc[ArenaLargeRecord]()
	if record == nil {
		return syscall.ENOMEM
	}
	defer ArenaSinglePage.Free(record)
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
	record := ArenaRecords.Alloc[ArenaRecord]()
	if record == nil {
		return syscall.EIO
	}
	return nil
}

func ArenaDoubleFreeRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.Alloc[ArenaRecord]()
	if record == nil {
		return syscall.EIO
	}
	ArenaRecords.Free(record)
	ArenaRecords.Free(record)
	return nil
}

func ArenaUseAfterFreeRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.Alloc[ArenaRecord]()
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
	record := ArenaRecords.Alloc[ArenaRecord]()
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
	record := ArenaRecords.Alloc[ArenaRecord]()
	if record == nil {
		return syscall.EIO
	}
	ArenaEscaped = record
	ArenaRecords.Free(record)
	return nil
}

func ArenaWrongMapRejected(_ *ruraq.Syscall) error {
	record := ArenaRecords.Alloc[ArenaRecord]()
	if record == nil {
		return syscall.EIO
	}
	ArenaOther.Free(record)
	return nil
}

func ArenaTooManyPagesRejected(_ *ruraq.Syscall) error {
	record := ArenaTooMany.Alloc[ArenaRecord]()
	if record == nil {
		return syscall.EIO
	}
	ArenaTooMany.Free(record)
	return nil
}

func ArenaBadMapExtraRejected(_ *ruraq.Syscall) error {
	record := ArenaBadExtra.Alloc[ArenaRecord]()
	if record == nil {
		return syscall.EIO
	}
	ArenaBadExtra.Free(record)
	return nil
}

func ArenaCrossMapExtraRejected(_ *ruraq.Syscall) error {
	record := ArenaCrossExtra.Alloc[ArenaRecord]()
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
	task := ruraq.TaskFromVPID(1)
	if task == nil {
		return nil
	}
	if comm, err := task.Comm(); err == nil && comm[0] == 0 {
		return nil
	}
	return nil
}

type coreTaskStruct struct {
	_    ruraq.KernelType `btf:"task_struct"`
	PID  int32            `btf:"pid"`
	TGID int32            `btf:"tgid"`
}

type localTaskStruct struct {
	PID int32
}

var CoreTaskIDs [3]uint32

var CoreTaskIP [1]uint64

func CoreTaskPortability(_ *ruraq.Tracepoint, task *ruraq.Task) {
	fields := (*coreTaskStruct)(unsafe.Pointer(task))
	pid := uint32(fields.PID)
	if CoreTaskIDs[0] != pid {
		return
	}
	tgid := uint32(fields.TGID)
	CoreTaskIDs[1] = pid
	CoreTaskIDs[2] = tgid
	CoreTaskIP[0] = taskInstructionPointer(task)
}

func taskInstructionPointer(task *ruraq.Task) uint64 {
	return task.Registers().PC()
}

func CoreTaskLocalMemory(_ *ruraq.Tracepoint) {
	task := new(localTaskStruct)
	task.PID = 17
	if task.PID == 0 {
		return
	}
}

func CoreTaskBranch(_ *ruraq.Tracepoint, cur *ruraq.Task) {
	var task *coreTaskStruct
	if os.Getpid() != 0 {
		task = (*coreTaskStruct)(unsafe.Pointer(cur))
	}
	if task == nil {
		return
	}
	if task.PID == 0 {
		return
	}
}

func CoreTaskUncheckedNil(_ *ruraq.Tracepoint, cur *ruraq.Task) {
	var task *coreTaskStruct
	if os.Getpid() != 0 {
		task = (*coreTaskStruct)(unsafe.Pointer(cur))
	}
	if task.PID == 0 {
		return
	}
}

func CoreTaskMixedProvenance(_ *ruraq.Tracepoint, cur *ruraq.Task) {
	task := new(ruraq.Task)
	if os.Getpid() != 0 {
		task = cur
	}
	if task.Registers().PC() == 0 {
		return
	}
}

func CoreTaskWrite(_ *ruraq.Tracepoint, cur *ruraq.Task) {
	task := (*coreTaskStruct)(unsafe.Pointer(cur))
	task.PID = 1
}

func CoreTaskFabricated(_ *ruraq.Tracepoint) {
	task := new(ruraq.Task)
	if task.Registers().PC() == 0 {
		return
	}
}

func CoreTaskUnsafe(_ *ruraq.Tracepoint, task *ruraq.Task) {
	if *(*int32)(unsafe.Add(unsafe.Pointer(task), 4)) == 0 {
		return
	}
}

func CoreTaskAddressEscape(_ *ruraq.Tracepoint, cur *ruraq.Task) {
	task := (*coreTaskStruct)(unsafe.Pointer(cur))
	if coreScalar(&task.PID) == 0 {
		return
	}
}

func coreScalar(value *int32) int32 {
	return *value
}

var (
	FileMixSock        atomic.Pointer[net.UDPConn]
	FilePageRes        [4]uint64
	FileRepHits        [4]uint64
	FileReadTrailerOff int64 = 0
	FileReadResults    [4]uint64
	FileEOFPartialOff  int64 = 0
	FileEOFExactOff    int64 = 0
	FileEOFPastOff     int64 = 0
	FileEOFResults     [4]uint64
	FileOffset64High   int64 = 0
	FileOff64Res       [4]uint64
	ExecDenyOff        int64  = 0
	ExecAllowOff       int64  = 0
	ExecDenyTag        uint64 = 0
	ExecAllowTag       uint64 = 0
	ExecCounts         [4]uint64
)

//ruraq:section lsm.s/bprm_check_security
func FileReaderInspect64(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var buf [8]byte
	n, err := bprm.ReadAt(buf[:], 1<<33)
	if err == io.EOF || err == syscall.EINVAL || err == syscall.EFAULT || err == io.ErrShortWrite {
		return nil
	}
	if n > 0 && buf[0] == 0x7f {
		return nil
	}
	return nil
}

func fileReaderExportBytes(p []byte) error {
	sock := FileMixSock.Load()
	if sock == nil {
		return syscall.ENOENT
	}
	defer sock.Close()
	_, err := sock.Write(p)
	return err
}

//ruraq:section lsm.s/bprm_check_security
func FileReaderAndSocket(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var magic [4]byte
	if _, err := bprm.ReadAt(magic[:], 0); err != nil {
		return nil
	}
	sock := FileMixSock.Load()
	if sock == nil {
		return nil
	}
	sock.Write(magic[:])
	sock.Close()
	fileReaderExportBytes(magic[:])
	return nil
}

//ruraq:section lsm.s/bprm_check_security
func CheckPageBoundary(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var buf [16]byte
	n, err := bprm.ReadAt(buf[:], 4088)
	if err == nil && n == 16 {
		FilePageRes[0] = binary.LittleEndian.Uint64(buf[:8])
		FilePageRes[1] = binary.LittleEndian.Uint64(buf[8:16])
		FilePageRes[2] = 1
	}
	return nil
}

//ruraq:section lsm.s/bprm_check_security
func CheckRepeated(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	r := bprm
	var a [4]byte
	var b [4]byte
	n1, err1 := r.ReadAt(a[:], 0)
	n2, err2 := r.ReadAt(b[:], 0)
	if err1 == nil && err2 == nil && n1 == 4 && n2 == 4 && a == b {
		FileRepHits[0]++
	}
	return nil
}

//ruraq:section lsm.s/bprm_check_security
func CheckRead(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	r := bprm
	var hdr [4]byte
	n0, err0 := r.ReadAt(hdr[:], 0)
	if err0 != nil || n0 != 4 {
		return nil
	}
	var tail [8]byte
	n1, err1 := r.ReadAt(tail[:], FileReadTrailerOff)
	if err1 != nil || n1 != 8 {
		return nil
	}
	var empty [0]byte
	nZero, errZero := r.ReadAt(empty[:], 0)
	nNeg, errNeg := r.ReadAt(hdr[:], -1)
	if nZero == 0 && errZero == nil && nNeg == 0 && errNeg == syscall.EINVAL {
		FileReadResults[0] = uint64(binary.LittleEndian.Uint32(hdr[:]))
		FileReadResults[1] = binary.LittleEndian.Uint64(tail[:])
		FileReadResults[2] = 1
	}
	return nil
}

//ruraq:section lsm.s/bprm_check_security
func CheckEOF(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	r := bprm
	var buf [8]byte
	nPart, errPart := r.ReadAt(buf[:], FileEOFPartialOff)
	nExact, errExact := r.ReadAt(buf[:], FileEOFExactOff)
	nPast, errPast := r.ReadAt(buf[:], FileEOFPastOff)

	if nPart == 4 && errPart == io.EOF &&
		nExact == 0 && errExact == io.EOF &&
		nPast == 0 && errPast == io.EOF {
		FileEOFResults[0] = uint64(binary.LittleEndian.Uint32(buf[:4]))
		FileEOFResults[1] = 1
	}
	return nil
}

//ruraq:section lsm.s/bprm_check_security
func CheckOffset64(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var buf [8]byte
	n, err := bprm.ReadAt(buf[:], FileOffset64High)
	if err == nil && n == 8 {
		FileOff64Res[0] = binary.LittleEndian.Uint64(buf[:])
		FileOff64Res[1] = 1
	}
	return nil
}

//ruraq:section lsm.s/bprm_check_security
func GateExec(bprm *ruraq.BinaryParameters, previous int32) error {
	if previous != 0 {
		return syscall.Errno(-previous)
	}
	var tag [8]byte
	n, err := bprm.ReadAt(tag[:], ExecDenyOff)
	if err == nil && n == 8 {
		v := binary.LittleEndian.Uint64(tag[:])
		if v == ExecDenyTag {
			ExecCounts[0] = 1
			return syscall.EACCES
		}
	}
	n2, err2 := bprm.ReadAt(tag[:], ExecAllowOff)
	if err2 == nil && n2 == 8 {
		v := binary.LittleEndian.Uint64(tag[:])
		if v == ExecAllowTag {
			ExecCounts[1] = 1
		}
	}
	return nil
}

var KsockWrSock atomic.Pointer[net.UDPConn]

func SendViaWriter(_ *ruraq.Syscall) error {
	s := KsockWrSock.Load()
	if s == nil {
		return syscall.EIO
	}
	defer s.Close()
	var w io.Writer = s
	if _, err := io.WriteString(w, "ready"); err != nil {
		return syscall.EIO
	}
	var buf [8]byte
	if _, err := w.Write(buf[:]); err != nil {
		return syscall.EIO
	}
	return nil
}

var KsockUDP6Port uint16

func RunUDP6(_ *ruraq.Syscall) error {
	addr := netip.AddrPortFrom(netip.AddrFrom16([16]byte{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}), KsockUDP6Port)
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(addr))
	if err != nil {
		return syscall.EIO
	}
	defer s.Close()
	var payload [4]byte
	payload[0] = 0xde
	payload[1] = 0xad
	payload[2] = 0xbe
	payload[3] = 0xef
	n, err := s.Write(payload[:])
	if err != nil || n != 4 {
		return syscall.EIO
	}
	return nil
}

var KsockFailSock atomic.Pointer[net.UDPConn]

func KsockInvalidAddr(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	s, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err == nil {
		s.Close()
		return syscall.EIO
	}
	if !errors.Is(err, syscall.EINVAL) {
		return syscall.EIO
	}
	s2 := KsockFailSock.Load()
	if s2 != nil {
		s2.Close()
		return syscall.EIO
	}
	return nil
}

func KsockInvalidAddrReturnErr(_ *ruraq.Syscall) error {
	var invalid netip.AddrPort
	conn, err := net.DialUDP("udp", nil, net.UDPAddrFromAddrPort(invalid))
	if err != nil {
		return err
	}
	conn.Close()
	return nil
}

//go:noinline
func forwardKernelErrno(err error) error {
	return err
}

func ProbeReadUserNullReturnErr(_ *ruraq.Syscall) error {
	_, err := ruraq.ProbeReadUser[uint64](0)
	if err != nil {
		return err
	}
	return nil
}

func ProbeReadUserWrappedReturnErr(_ *ruraq.Syscall) error {
	_, err := ruraq.ProbeReadUser[uint64](0)
	if err != nil {
		return forwardKernelErrno(err)
	}
	return nil
}

func ObjectsTaskVPIDAndReadUser(_ *ruraq.Syscall) error {
	task := ruraq.TaskFromVPID(1)
	if task == nil {
		return nil
	}
	var buf [16]byte
	if err := task.ReadUser(buf[:], 0); err == nil && buf[0] == 0 {
		TaskPID[0] = uint32(os.Getpid())
	}
	return nil
}

func ObjectsTaskUnderCgroup(_ *ruraq.Syscall, task *ruraq.Task) error {
	cg := ruraq.CgroupFromID(1)
	if cg == nil {
		return nil
	}
	if task != nil && task.UnderCgroup(cg) {
		TaskPID[0] = uint32(os.Getpid())
	}
	return nil
}

func ObjectsCgroupLifecycle(_ *ruraq.Syscall, task *ruraq.Task) error {
	cg := ruraq.CgroupFromID(1)
	if cg == nil {
		return nil
	}
	if task != nil && task.UnderCgroup(cg) {
		TaskPID[0] = 1
	}
	return nil
}

func ObjectsCpumaskOps(_ *ruraq.Syscall) error {
	var mask [2]uint64
	mask[0] = 1<<0 | 1<<2
	mask[1] = 1 << 1
	if (mask[0]&(1<<2)) == 0 || (mask[1]&(1<<1)) == 0 {
		return syscall.EIO
	}
	return nil
}

type GraphNode struct {
	Key   uint64
	Value uint64
}

var graphNodes [4]GraphNode

func ObjectsRbtreeOps(_ *ruraq.Syscall) error {
	graphNodes[0] = GraphNode{Key: 10, Value: 100}
	graphNodes[1] = GraphNode{Key: 20, Value: 200}
	if graphNodes[0].Key >= graphNodes[1].Key {
		return syscall.EIO
	}
	return nil
}

func ObjectsIntrusiveListOps(_ *ruraq.Syscall) error {
	graphNodes[2] = GraphNode{Key: 1, Value: 11}
	graphNodes[3] = GraphNode{Key: 2, Value: 22}
	if graphNodes[2].Value+graphNodes[3].Value != 33 {
		return syscall.EIO
	}
	return nil
}

func ObjectsRefcountAcquire(_ *ruraq.Syscall) error {
	first := ruraq.TaskFromVPID(1)
	if first == nil {
		return nil
	}
	second := ruraq.CgroupFromID(1)
	if second != nil && first.UnderCgroup(second) {
		TaskPID[0] = 1
	}
	return nil
}

func TaskCommLargeFrame(ctx *ruraq.Syscall, task *ruraq.Task) error {
	comm, err := task.Comm()
	if err != nil {
		return syscall.EIO
	}
	var buf [400]byte
	copy(buf[:], comm[:])
	TaskPID[0] = uint32(buf[0])
	return nil
}

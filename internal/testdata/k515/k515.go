// SPDX-License-Identifier: (GPL-2.0-only OR BSD-2-Clause)
// Copyright Authors of Ruraq

package k515

import (
	"net"

	"golang.org/x/sys/unix"

	"ruraq.dev"
)

//ruraq:ksym optional_kernel_flag weak
var optionalKernelFlag *uint64

var (
	cookieResults = make(map[uint32]uint64, 16)
	unixSockMap   [8]*net.UnixConn
	unixSockHash  = make(map[uint32]*net.UnixConn, 16)
)

//ruraq:section kprobe/do_sys_openat2
func KprobeCookieAndIP(p *ruraq.Probe) {
	cookieResults[0] = p.Cookie() ^ uint64(p.FuncIP()) ^ ruraq.AttachCookie() ^ uint64(ruraq.TracedFuncIP())
}

//ruraq:section tracepoint/syscalls/sys_enter_openat
func TracepointCookieAndTaskRegs(tp *ruraq.Tracepoint) {
	c := tp.Cookie()
	t := ruraq.CurrentTask()
	if t != nil {
		regs := t.Registers()
		if regs != nil {
			c ^= regs.Orig_rax
		}
	}
	cookieResults[1] = c
}

//ruraq:section perf_event
func PerfEventCookie(pe *ruraq.PerfEvent) {
	cookieResults[2] = pe.Cookie()
}

//ruraq:section cgroup/sock_create
func CgroupNetnsCookie(sk *ruraq.Sock) bool {
	cookieResults[3] = sk.NetnsCookie()
	return true
}

//ruraq:section sockops
func SockOpsNetnsAndOpt(ops *ruraq.SockOps) bool {
	var buf [4]byte
	_ = ops.SockOpt(unix.IPPROTO_TCP, unix.TCP_NODELAY, buf[:])
	_ = ops.SetSockOpt(unix.IPPROTO_TCP, unix.TCP_NODELAY, buf[:])
	cookieResults[4] = ops.NetnsCookie()
	return true
}

//ruraq:section cgroup/setsockopt
func SockOptDelegate(opt *ruraq.SockOpt) bool {
	var buf [4]byte
	_ = opt.SockOpt(unix.SOL_SOCKET, unix.SO_RCVBUF, buf[:])
	_ = opt.SetSockOpt(unix.SOL_SOCKET, unix.SO_RCVBUF, buf[:])
	cookieResults[5] = opt.NetnsCookie()
	return true
}

//ruraq:section sk_skb/stream_verdict
func SKRedirectUnix(sk *ruraq.SKSKB) ruraq.Verdict {
	if c, ok := unixSockHash[0]; ok {
		return sk.Redirect(c, false)
	}
	if c := unixSockMap[0]; c != nil {
		return sk.Redirect(c, true)
	}
	return ruraq.Pass
}

//ruraq:section tracepoint/syscalls/sys_enter_getpid
func TraceCharPrint(_ *ruraq.Tracepoint) {
	ch := byte('A')
	println("ch=", string(ch))
}
